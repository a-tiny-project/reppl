const std = @import("std");
const gpu_abi = @import("gpu_abi");
const sys = @import("sys");

const gpu_core = @import("gpu_core");
const contract = gpu_core.contract;
const common = @import("common.zig");

const runtime_mod = common.runtime_mod;
const direct_mod = common.direct_mod;
const raster_mod = common.raster_mod;
const foundation = common.foundation;
const metal = common.metal;
const Allocator = common.Allocator;
const BackendObjectId = common.BackendObjectId;
const State = common.State;
const DirtyRect = common.DirtyRect;
const SurfacePresentationStats = common.SurfacePresentationStats;
const BinaryArchiveStats = common.BinaryArchiveStats;
const PipelinedFrameRequest = common.PipelinedFrameRequest;
const PipelinedFrameResult = common.PipelinedFrameResult;
const MetalEvent = common.MetalEvent;
const MetalPipeline = common.MetalPipeline;
const MetalBindings = common.MetalBindings;
const BundleRun = common.BundleRun;
const ReplayPass = common.ReplayPass;
const MetalSurface = common.MetalSurface;
const MetalFrame = common.MetalFrame;
const Targets = common.Targets;

fn queryCapabilities(ptr: *anyopaque) contract.BackendError!contract.BackendCapabilities {
    const state: *State = @ptrCast(@alignCast(ptr));
    var caps = common.staticCapabilities(state.runtime.ptr() != null);
    if (state.runtime.ptr()) |rt| caps.memory.max_storage_binding_bytes = rt.max_storage_binding_bytes;
    return caps;
}

fn loadArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact) contract.BackendError!contract.LoadedArtifact {
    if (artifact.backend != .metal) return error.CapabilityMismatch;
    if (artifact.entry_name.len == 0) return error.InvalidArtifact;
    if (!common.isLoadableArtifactFormat(artifact.format)) return error.UnsupportedArtifactFormat;
    if (artifact.argument_count > runtime_mod.max_kernel_arguments) return error.KernelArgumentLimitExceeded;

    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);
    const kernel = switch (artifact.format) {
        .metal_msl => switch (artifact.payload) {
            .text => |source| if (source.len == 0)
                return error.InvalidArtifact
            else
                rt.loadMsl(
                    source,
                    artifact.entry_name,
                    artifact.argument_count,
                ) catch |err| return mapRuntimeError(err),
            else => return error.InvalidArtifact,
        },
        .metal_metallib => switch (artifact.payload) {
            .bytes => |bytes| if (bytes.len == 0)
                return error.InvalidArtifact
            else
                rt.loadMetallib(
                    bytes,
                    artifact.entry_name,
                    artifact.argument_count,
                ) catch |err| return mapRuntimeError(err),
            else => return error.InvalidArtifact,
        },
        .metal_agx => return error.UnsupportedArtifactFormat,
        else => unreachable,
    };
    errdefer {
        var owned = kernel;
        owned.deinit();
    }

    const id = try state.putObject(.{ .loaded_artifact = .{
        .kernel = kernel,
        .format = artifact.format,
    } });
    return .{
        .id = id,
        .backend = .metal,
        .format = artifact.format,
    };
}

fn allocateBuffer(ptr: *anyopaque, request: contract.BufferAllocation) contract.BackendError!contract.BufferHandle {
    if (request.byte_size == 0) return error.InvalidBuffer;
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);

    const buffer = rt.allocBuffer(request.byte_size) catch |err| return mapRuntimeError(err);
    errdefer {
        var owned = buffer;
        owned.deinit();
    }

    const id = try state.putObject(.{ .buffer = buffer });
    return .{
        .id = id,
        .backend = .metal,
        .byte_size = request.byte_size,
        .ownership = .backend,
    };
}

fn createStream(ptr: *anyopaque, _: contract.StreamAllocation) contract.BackendError!contract.StreamHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);
    const stream = rt.createStream() catch |err| return mapRuntimeError(err);
    errdefer rt.destroyStream(stream);

    const id = try state.putObject(.{ .stream = .{ .native = stream } });
    return .{
        .id = id,
        .backend = .metal,
    };
}

fn createEvent(ptr: *anyopaque, _: contract.EventAllocation) contract.BackendError!contract.EventHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);
    const event = rt.createEvent() catch |err| return mapRuntimeError(err);
    errdefer rt.destroyEvent(event);

    const id = try state.putObject(.{ .event = .{ .native = event } });
    return .{
        .id = id,
        .backend = .metal,
    };
}

fn writeBuffer(ptr: *anyopaque, request: contract.BufferWriteRequest) contract.BackendError!void {
    if (request.stream != null) return error.UnsupportedOperation;
    if (request.handle.backend != .metal) return error.InvalidBuffer;
    const state: *State = @ptrCast(@alignCast(ptr));
    _ = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const buffer = try state.getBuffer(request.handle);
    if (request.bytes.len > buffer.byte_size) return error.InvalidBuffer;
    buffer.write(request.bytes) catch |err| return mapRuntimeError(err);
}

fn fillBuffer(ptr: *anyopaque, request: contract.BufferFillRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const byte_size = try request.byteSize();
    const byte: u8 = @truncate(request.pattern);
    if (request.pattern == @as(u32, byte) * 0x01010101) {
        const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
        const buffer = try state.getBuffer(request.handle);
        if (request.handle.byte_size != buffer.byte_size) return error.InvalidBuffer;
        const stream = if (request.stream) |s| (try state.getStream(s)).native orelse return error.InvalidStream else null;
        return rt.fillBuffer(buffer, byte_size, byte, stream) catch |err| mapRuntimeError(err);
    }
    const bytes = try mapBuffer(state, request.handle);
    try synchronize(ptr, if (request.stream) |s| .{ .scope = .stream, .stream = s } else .{ .scope = .default_stream });
    @memset(std.mem.bytesAsSlice(u32, bytes[0..byte_size]), request.pattern);
}

fn readBuffer(ptr: *anyopaque, request: contract.BufferReadRequest) contract.BackendError!void {
    if (request.byte_offset != 0) return error.UnsupportedOperation;
    if (request.handle.backend != .metal) return error.InvalidBuffer;
    const state: *State = @ptrCast(@alignCast(ptr));
    _ = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const buffer = try state.getBuffer(request.handle);
    if (request.bytes.len < buffer.byte_size) return error.ReadBufferDestinationTooSmall;
    if (request.bytes.len > buffer.byte_size) return error.InvalidBuffer;
    buffer.read(request.bytes) catch |err| return mapRuntimeError(err);
}

fn launch(ptr: *anyopaque, request: contract.LaunchRequest) contract.BackendError!void {
    if (request.artifact.backend != .metal) return error.CapabilityMismatch;
    if (!common.isLoadableArtifactFormat(request.artifact.format)) return error.UnsupportedArtifactFormat;

    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const loaded_handle = request.loaded_artifact orelse return error.InvalidArtifact;
    const loaded = try state.getLoaded(loaded_handle);
    const argument_count = request.buffers.len + request.scalar_arguments.len;
    if (argument_count != @as(usize, @intCast(loaded.argument_count))) {
        return error.LaunchArgumentMismatch;
    }
    std.debug.assert(argument_count <= runtime_mod.max_kernel_arguments);

    var buffers: [runtime_mod.max_kernel_arguments]*runtime_mod.DeviceBuffer = undefined;
    for (request.buffers, 0..) |binding, i| {
        if (binding.handle.backend != .metal or binding.ownership != .backend) {
            return error.InvalidBuffer;
        }
        const buffer = try state.getBuffer(binding.handle);
        if (binding.byte_size > buffer.byte_size or binding.handle.byte_size != buffer.byte_size) {
            return error.InvalidBuffer;
        }
        buffers[i] = buffer;
    }
    var scalars: [runtime_mod.max_kernel_arguments]runtime_mod.ScalarArgument = undefined;
    for (request.scalar_arguments, 0..) |arg, i| {
        scalars[i] = common.lowerScalarArgument(arg);
    }

    const stream = if (request.stream) |stream_handle|
        try state.getStream(stream_handle)
    else
        null;
    if (request.wait_events.len > runtime_mod.max_wait_events) return error.LaunchArgumentMismatch;
    var wait_events: [runtime_mod.max_wait_events]*runtime_mod.Event = undefined;
    for (request.wait_events, 0..) |event_handle, i| {
        const event = try state.getEvent(event_handle);
        if (!event.recorded) return error.InvalidEvent;
        wait_events[i] = event.native orelse return error.InvalidEvent;
    }
    const signal_event = if (request.signal_event) |event_handle|
        try state.getEvent(event_handle)
    else
        null;

    rt.launch(
        loaded,
        buffers[0..request.buffers.len],
        scalars[0..request.scalar_arguments.len],
        if (stream) |value| value.native orelse return error.InvalidStream else null,
        wait_events[0..request.wait_events.len],
        if (signal_event) |event| event.native orelse return error.InvalidEvent else null,
        request.geometry.grid,
        request.geometry.threadgroup,
    ) catch |err| return mapRuntimeError(err);

    if (signal_event) |event| event.recorded = true;
}

fn recordSequence(ptr: *anyopaque, request: contract.SequenceRecordRequest) contract.BackendError!contract.SequenceHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);
    _ = rt.defaultStream() catch |err|
        return contract.refuseRecordReservation(request, common.sequenceRequirements, "default_stream", mapRuntimeError(err));
    const capacity = request.capacity;
    const dispatches = state.allocator.alloc(runtime_mod.SequenceDispatch, capacity.dispatches) catch
        return contract.refuseSequenceBytes(request, common.sequenceRequirements);
    errdefer state.allocator.free(dispatches);
    const buffers = state.allocator.alloc(runtime_mod.DeviceBuffer, capacity.arguments) catch
        return contract.refuseSequenceBytes(request, common.sequenceRequirements);
    errdefer state.allocator.free(buffers);
    const scalars = state.allocator.alloc(runtime_mod.ScalarArgument, capacity.arguments) catch
        return contract.refuseSequenceBytes(request, common.sequenceRequirements);
    errdefer state.allocator.free(scalars);
    var buffers_used: usize = 0;
    var scalars_used: usize = 0;
    for (request.dispatches, 0..) |dispatch, index| {
        if (request.failure) |failure| failure.* = .{ .stage = .record, .dispatch_index = index, .dispatch_name = dispatch.name };
        const launch_request = dispatch.launch;
        const kernel = try state.getLoaded(launch_request.loaded_artifact orelse return error.InvalidArtifact);
        const count = launch_request.buffers.len + launch_request.scalar_arguments.len;
        if (count != kernel.argument_count) return error.LaunchArgumentMismatch;
        const dispatch_buffers = buffers[buffers_used..][0..launch_request.buffers.len];
        buffers_used += launch_request.buffers.len;
        for (launch_request.buffers, dispatch_buffers) |binding, *slot| {
            if (binding.ownership != .backend) return error.InvalidBuffer;
            const buffer = try state.getBuffer(binding.handle);
            if (binding.byte_size > buffer.byte_size or binding.handle.byte_size != buffer.byte_size) return error.InvalidBuffer;
            slot.* = buffer.*;
        }
        const dispatch_scalars = scalars[scalars_used..][0..launch_request.scalar_arguments.len];
        scalars_used += launch_request.scalar_arguments.len;
        for (launch_request.scalar_arguments, dispatch_scalars) |scalar, *slot| slot.* = common.lowerScalarArgument(scalar);
        dispatches[index] = .{
            .kernel = kernel.*,
            .buffers = dispatch_buffers,
            .scalars = dispatch_scalars,
            .grid = launch_request.geometry.grid,
            .threadgroup = launch_request.geometry.threadgroup,
        };
    }
    const id = state.putObject(.{ .sequence = .{
        .rt = rt,
        .allocator = state.allocator,
        .dispatches = dispatches,
        .buffers = buffers,
        .scalars = scalars,
        .count = @intCast(request.dispatches.len),
    } }) catch |err|
        return contract.refuseRecordReservation(request, common.sequenceRequirements, "object_table", err);
    return .{ .id = id, .backend = .metal };
}

fn submitSequence(ptr: *anyopaque, request: contract.SequenceSubmitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const object = state.objects.getPtr(request.sequence.id) orelse return error.InvalidArtifact;
    const sequence = switch (object.*) {
        .sequence => |*value| value,
        else => return error.InvalidArtifact,
    };
    if (request.wait_events.len > runtime_mod.max_wait_events) return error.LaunchArgumentMismatch;
    var waits: [runtime_mod.max_wait_events]*runtime_mod.Event = undefined;
    for (request.wait_events, 0..) |handle, index| {
        const event = try state.getEvent(handle);
        if (!event.recorded) return error.InvalidEvent;
        waits[index] = event.native orelse return error.InvalidEvent;
    }
    const stream = if (request.stream) |handle| try state.getStream(handle) else null;
    const signal = if (request.signal_event) |handle| try state.getEvent(handle) else null;
    if (request.scalar_patches.len != 0) {
        const dispatches = sequence.dispatches[0..sequence.count];
        for (request.scalar_patches) |patch| {
            if (patch.dispatch_index >= dispatches.len) {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = patch.dispatch_index };
                return error.LaunchArgumentMismatch;
            }
            const d = dispatches[patch.dispatch_index];
            if (patch.scalar_index >= d.scalars.len) {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = patch.dispatch_index };
                return error.LaunchArgumentMismatch;
            }
            const replacement = common.lowerScalarArgument(patch.value);
            if (d.scalars[patch.scalar_index].tag != replacement.tag) {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = patch.dispatch_index };
                return error.LaunchArgumentMismatch;
            }
        }
        const base_addr = @intFromPtr(sequence.scalars.ptr);
        for (request.scalar_patches) |patch| {
            const d = dispatches[patch.dispatch_index];
            const d_addr = @intFromPtr(d.scalars.ptr);
            const idx = (d_addr - base_addr) / @sizeOf(runtime_mod.ScalarArgument) + patch.scalar_index;
            sequence.scalars[idx] = common.lowerScalarArgument(patch.value);
        }
    }
    var failed_index: ?usize = null;
    sequence.rt.launchSequence(
        sequence.dispatches[0..sequence.count],
        if (stream) |value| value.native orelse return error.InvalidStream else null,
        waits[0..request.wait_events.len],
        if (signal) |event| event.native orelse return error.InvalidEvent else null,
        &failed_index,
    ) catch |err| {
        if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = failed_index };
        return mapRuntimeError(err);
    };
    if (signal) |event| event.recorded = true;
}

fn synchronize(ptr: *anyopaque, request: contract.SyncRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    switch (request.scope) {
        .default_stream => {
            const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
            const stream = rt.defaultStream() catch |err| return mapRuntimeError(err);
            stream.synchronize() catch |err| return mapRuntimeError(err);
        },
        .device => {
            const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
            return rt.synchronize() catch |err| mapRuntimeError(err);
        },
        .stream => {
            _ = state.runtime.ptr() orelse return error.RuntimeUnavailable;
            const stream = try state.getStream(request.stream.?);
            if (stream.native) |native_stream| {
                native_stream.synchronize() catch |err| return mapRuntimeError(err);
            }
        },
        .event => {
            _ = state.runtime.ptr() orelse return error.RuntimeUnavailable;
            const event = try state.getEvent(request.event.?);
            if (!event.recorded) return error.InvalidEvent;
            if (event.native) |native_event| {
                native_event.synchronize() catch |err| return mapRuntimeError(err);
            }
        },
    }
}

fn queryStream(_: *anyopaque, _: contract.StreamQueryRequest) contract.BackendError!bool {
    return error.UnsupportedOperation;
}

fn queryEvent(ptr: *anyopaque, request: contract.EventQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    _ = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const event = try state.getEvent(request.event);
    if (event.native) |native_event| {
        return native_event.query() catch |err| return mapRuntimeError(err);
    }
    return event.recorded;
}

fn recordEvent(ptr: *anyopaque, request: contract.EventRecordRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    _ = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const stream = try state.getStream(request.stream);
    const event = try state.getEvent(request.event);
    if (stream.native) |native_stream| {
        const native_event = event.native orelse return error.InvalidEvent;
        native_event.record(native_stream) catch |err| return mapRuntimeError(err);
    }
    event.recorded = true;
}

fn allocateTexture(ptr: *anyopaque, request: contract.TextureAllocation) contract.BackendError!contract.TextureHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = try state.ensureFrameworkRuntime();
    if (request.sample_count != 1 or request.extent.depth != 1) return error.CapabilityMismatch;
    if (request.usage.present or request.usage.storage) return error.CapabilityMismatch;
    const depth = request.format.isDepth();
    if (depth and request.usage.color_attachment) return error.CapabilityMismatch;
    if (!depth and request.usage.depth_attachment) return error.CapabilityMismatch;
    try state.ensureObjectCapacity(1);
    var usage: metal.TextureUsage = 0;
    if (request.usage.sampled) usage |= metal.texture_usage_shader_read;
    if (request.usage.color_attachment or request.usage.depth_attachment) usage |= metal.texture_usage_render_target;
    var native = raster_mod.Texture.create(
        rt,
        common.pixelFormat(request.format),
        request.extent.width,
        request.extent.height,
        request.format.texelBytes(),
        usage,
        request.mip_levels,
    ) catch |err| return mapRuntimeError(err);
    errdefer native.deinit();
    var texture = contract.TextureHandle{
        .id = 0,
        .backend = .metal,
        .extent = request.extent,
        .format = request.format,
        .usage = request.usage,
        .sample_count = 1,
        .ownership = .backend,
        .mip_levels = request.mip_levels,
    };
    texture.id = try state.putObject(.{ .texture = .{ .handle = texture, .native = native } });
    state.objects.getPtr(texture.id).?.texture.handle.id = texture.id;
    return texture;
}

fn destroyTexture(ptr: *anyopaque, handle: contract.TextureHandle) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const texture = try state.getTexture(handle);
    if (texture.lent) return error.SurfaceAlreadyAcquired;
    var object = state.objects.remove(handle.id).?;
    common.deinitObject(state, &object);
}

fn writeTexture(ptr: *anyopaque, request: contract.TextureWriteRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const texture = try state.getTexture(request.texture);
    const native = &texture.native;
    const level = request.mip_level;
    if (level >= native.levels) return error.InvalidTexture;
    raster_mod.transferTexture(rt, native.texture, native.levelSize(level), level, native.texel_bytes, .{ .write = request.bytes }) catch |err| {
        return mapRuntimeError(err);
    };
}

fn readTexture(ptr: *anyopaque, request: contract.TextureReadRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const texture = try state.getTexture(request.texture);
    const native = &texture.native;
    const level = request.mip_level;
    if (level >= native.levels) return error.InvalidTexture;
    raster_mod.transferTexture(rt, native.texture, native.levelSize(level), level, native.texel_bytes, .{ .read = request.bytes }) catch |err| {
        return mapRuntimeError(err);
    };
}

fn loadRenderArtifact(ptr: *anyopaque, artifact: *const contract.RenderArtifact) contract.BackendError!contract.LoadedRenderArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (artifact.backend != .metal) return error.CapabilityMismatch;
    const library: runtime_mod.LibrarySource = switch (artifact.format) {
        .metal_msl => switch (artifact.payload) {
            .text => |text| .{ .msl = text },
            else => return error.InvalidRenderArtifact,
        },
        .metal_metallib => switch (artifact.payload) {
            .bytes => |bytes| .{ .metallib = bytes },
            else => return error.InvalidRenderArtifact,
        },
        else => return error.UnsupportedArtifactFormat,
    };
    const rt = try state.ensureFrameworkRuntime();
    if (artifact.vertex_layouts.len > common.max_vertex_buffers) return error.CapabilityMismatch;
    if (artifact.bindings.len > common.max_bindings) return error.CapabilityMismatch;
    if (artifact.push_constant_bytes > common.max_push_constant_bytes) return error.CapabilityMismatch;
    try state.ensureObjectCapacity(1);

    var object: MetalPipeline = .{
        .state = undefined,
        .depth_state = null,
        .bias = if (artifact.depth) |depth| depth.bias else .{},
        .cull = switch (artifact.cull) {
            .none => .none,
            .back => .back,
            .front => .front,
        },
        .primitive = metalPrimitive(artifact.topology),
        .loaded = undefined,
        .layouts = undefined,
        .bindings = undefined,
        .indirect = for (artifact.bindings) |binding| {
            if (binding.kind == .sampled_texture) break false;
        } else true,
    };
    var layouts: [common.max_vertex_buffers]raster_mod.VertexLayout = undefined;
    var attributes: [common.max_vertex_attributes]raster_mod.VertexAttribute = undefined;
    var attribute_count: usize = 0;
    var used_buffers: u32 = 0;
    for (artifact.vertex_layouts, 0..) |layout, index| {
        if (layout.binding >= common.max_vertex_buffers) return error.CapabilityMismatch;
        const bit = @as(u32, 1) << @intCast(layout.binding);
        if (used_buffers & bit != 0) return error.InvalidRenderArtifact;
        used_buffers |= bit;
        const per_instance = layout.step_mode == .instance;
        layouts[index] = .{ .buffer_index = layout.binding, .stride = layout.stride, .per_instance = per_instance };
        object.layouts[index] = .{ .binding = layout.binding, .stride = layout.stride, .per_instance = per_instance };
        const start: usize = layout.attribute_start;
        const count: usize = layout.attribute_count;
        if (start > artifact.vertex_attributes.len or count > artifact.vertex_attributes.len - start) return error.InvalidRenderArtifact;
        for (artifact.vertex_attributes[start..][0..count]) |attribute| {
            if (attribute_count == common.max_vertex_attributes) return error.CapabilityMismatch;
            if (attribute.location >= common.max_attribute_location) return error.CapabilityMismatch;
            attributes[attribute_count] = .{
                .location = attribute.location,
                .format = vertexFormat(attribute.format),
                .offset = attribute.offset,
                .buffer_index = layout.binding,
            };
            attribute_count += 1;
        }
    }
    var used_bindings: u32 = 0;
    for (artifact.bindings, 0..) |binding, index| {
        if (binding.group != 0) return error.CapabilityMismatch;
        const limit: u32 = switch (binding.kind) {
            .uniform_buffer => gpu_abi.metal.max_uniform_bindings,
            .sampled_texture => gpu_abi.metal.max_texture_bindings,
            .storage_buffer, .storage_texture => return error.CapabilityMismatch,
        };
        if (binding.binding >= limit) return error.CapabilityMismatch;
        const bit = @as(u32, 1) << @intCast(binding.binding);
        if (used_bindings & bit != 0) return error.InvalidRenderArtifact;
        used_bindings |= bit;
        object.bindings[index] = binding;
    }
    if (artifact.depth) |depth| {
        if (depth.format != .depth32_float) return error.CapabilityMismatch;
    }

    object.state = raster_mod.createPipelineState(rt, .{
        .library = library,
        .vertex_entry = artifact.vertex_entry_name,
        .fragment_entry = artifact.fragment_entry_name,
        .color_format = common.pixelFormat(artifact.target_format),
        .blend = metalBlend(artifact.blend_mode),
        .depth_format = if (artifact.depth != null) .depth32_float else null,
        .layouts = layouts[0..artifact.vertex_layouts.len],
        .attributes = attributes[0..attribute_count],
        .indirect = object.indirect,
    }) catch |err| return mapRuntimeError(err);
    errdefer common.releaseNative(object.state);
    if (artifact.depth) |depth| {
        object.depth_state = raster_mod.createDepthState(rt, metalCompare(depth.compare), depth.write) catch |err| {
            return mapRuntimeError(err);
        };
    }
    errdefer if (object.depth_state) |depth_state| common.releaseNative(depth_state);

    const id = try state.putObject(.{ .render_pipeline = object });
    const loaded = contract.LoadedRenderArtifact.describing(artifact, id);
    state.objects.getPtr(id).?.render_pipeline.loaded = loaded;
    return loaded;
}

fn createRenderBindings(ptr: *anyopaque, request: contract.RenderBindingsRequest) contract.BackendError!contract.RenderBindings {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);
    const pipeline = try state.getRenderPipeline(request.pipeline);
    const count: usize = pipeline.loaded.binding_count;
    if (request.resources.len != count) return error.RenderArgumentMismatch;
    var set = MetalBindings{ .pipeline_id = request.pipeline.id, .entries = undefined, .count = @intCast(count) };
    for (request.resources, pipeline.bindings[0..count], set.entries[0..count]) |resource, binding, *entry| {
        if (std.meta.activeTag(resource) != binding.kind) return error.RenderArgumentMismatch;
        entry.* = .{ .binding = binding.binding, .resource = switch (resource) {
            .uniform_buffer => |buffer_handle| .{ .uniform = (try state.getBuffer(buffer_handle)).buffer },
            .sampled_texture => |sampled| blk: {
                const texture = try state.getTexture(sampled.texture);
                if (!texture.handle.usage.sampled) return error.InvalidTexture;
                const sampler = rt.mipSampler(.{
                    .filter = switch (sampled.sampler.filter) {
                        .nearest => .nearest,
                        .linear => .linear,
                    },
                    .address = switch (sampled.sampler.address) {
                        .clamp_to_edge => .clamp_to_edge,
                        .repeat => .repeat,
                    },
                    .mip = switch (sampled.sampler.mip_filter) {
                        .none => .not_mipmapped,
                        .nearest => .nearest,
                        .linear => .linear,
                    },
                    .anisotropy = sampled.sampler.max_anisotropy,
                }) catch |err| return mapRuntimeError(err);
                break :blk .{ .texture = .{ .texture = texture.native.texture, .sampler = sampler } };
            },
            .storage_buffer, .storage_texture => return error.CapabilityMismatch,
        } };
    }
    const id = try state.putObject(.{ .render_bindings = set });
    return .{ .id = id, .backend = .metal, .pipeline = request.pipeline.id };
}

fn render(ptr: *anyopaque, request: contract.RenderRequest) contract.BackendError!void {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const stream = try state.nativeStream(request.stream);
    var wait_storage: [common.max_wait_events]*runtime_mod.Event = undefined;
    const waits = try state.nativeWaits(request.wait_events, &wait_storage);
    const signal = try state.nativeSignal(request.signal_event);
    const targets = try passTargets(state, request.pass);

    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    var submission = raster_mod.Submission.begin(rt, stream, waits) catch |err| return mapRenderError(err);
    const encoder = try beginPass(submission.command_buffer, targets);
    var sink = EncoderSink{ .encoder = encoder };
    recordDraws(state, request.pass, &sink) catch |err| {
        metal.endRenderEncoding(encoder);
        return err;
    };
    metal.endRenderEncoding(encoder);
    submission.finish(if (signal) |event| event.native.? else null) catch |err| return mapRenderError(err);
    if (signal) |event| event.recorded = true;
}

fn recordRenderBundle(ptr: *anyopaque, pass: contract.RenderPass) contract.BackendError!contract.RenderBundle {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);
    const draw_count: u32 = @intCast(pass.draws.len);
    const targets = try passTargets(state, pass);
    const indirect = for (pass.draws) |draw| {
        if (!(try state.getRenderPipeline(draw.pipeline)).indirect) break false;
    } else true;
    if (!indirect) {
        var check = CheckSink{};
        try recordDraws(state, pass, &check);
        var replay = ReplayPass.init(state.allocator, pass) catch return error.OutOfMemory;
        errdefer replay.deinit(state.allocator);
        const id = try state.putObject(.{ .render_bundle = .{
            .replay = replay,
            .commands = null,
            .push = null,
            .targets = targets,
            .runs = &.{},
            .resources = &.{},
            .draw_count = draw_count,
        } });
        return .{ .id = id, .backend = .metal, .draw_count = draw_count };
    }

    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    const commands = if (draw_count == 0) null else raster_mod.createIndirectCommands(rt, draw_count) catch |err| {
        return mapRenderError(err);
    };
    errdefer if (commands) |owned| common.releaseNative(owned);
    var push_bytes: usize = 0;
    for (pass.draws) |draw| {
        if (draw.push_constants.len != 0) push_bytes = @as(usize, draw_count) * common.push_stride;
    }
    const push = if (push_bytes == 0) null else raster_mod.createSharedBuffer(rt, push_bytes) catch |err| {
        return mapRenderError(err);
    };
    errdefer if (push) |owned| common.releaseNative(owned);

    var max_resources: usize = if (push != null) 1 else 0;
    for (pass.draws) |draw| {
        max_resources += draw.vertex_buffers.len;
        if (draw.bindings != null) max_resources += common.max_bindings;
        if (draw.index_buffer != null) max_resources += 1;
    }

    const push_contents: ?[*]u8 = if (push) |buffer|
        @ptrCast(metal.bufferContents(buffer) orelse return error.RenderFailed)
    else
        null;
    var runs_list = std.ArrayList(BundleRun).initCapacity(state.allocator, pass.draws.len) catch return error.OutOfMemory;
    const resources_list = std.ArrayList(metal.Buffer).initCapacity(state.allocator, max_resources) catch {
        runs_list.deinit(state.allocator);
        return error.OutOfMemory;
    };

    var sink = BundleSink{
        .allocator = state.allocator,
        .commands = commands,
        .push = push,
        .push_contents = push_contents,
        .runs = runs_list,
        .resources = resources_list,
    };
    defer sink.deinit();
    if (push) |buffer| sink.addResource(buffer);
    try recordDraws(state, pass, &sink);

    const runs = sink.runs.toOwnedSlice(state.allocator) catch return error.OutOfMemory;
    errdefer state.allocator.free(runs);
    const resources = state.allocator.dupe(metal.Buffer, sink.resources.items) catch return error.OutOfMemory;
    errdefer state.allocator.free(resources);
    const id = try state.putObject(.{ .render_bundle = .{
        .commands = commands,
        .push = push,
        .targets = targets,
        .runs = runs,
        .resources = resources,
        .draw_count = draw_count,
    } });
    return .{ .id = id, .backend = .metal, .draw_count = draw_count };
}

fn submitRenderBundle(ptr: *anyopaque, request: contract.RenderBundleSubmit) contract.BackendError!void {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const bundle = try state.getRenderBundle(request.bundle);
    const stream = try state.nativeStream(request.stream);
    var wait_storage: [common.max_wait_events]*runtime_mod.Event = undefined;
    const waits = try state.nativeWaits(request.wait_events, &wait_storage);
    const signal = try state.nativeSignal(request.signal_event);

    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    var submission = raster_mod.Submission.begin(rt, stream, waits) catch |err| return mapRenderError(err);
    const encoder = try beginPass(submission.command_buffer, bundle.targets);
    if (bundle.replay) |replay| {
        var sink = EncoderSink{ .encoder = encoder };
        recordDraws(state, replay.pass, &sink) catch |err| {
            metal.endRenderEncoding(encoder);
            return err;
        };
    }
    metal.useResources(encoder, bundle.resources);
    for (bundle.runs) |run| {
        setEncoderState(encoder, run.depth_state, run.bias, run.cull);
        for (run.bindings.slice()) |entry| switch (entry.resource) {
            .uniform => {},
            .texture => |bound| {
                metal.setVertexTexture(encoder, bound.texture, bound.sampler, entry.binding);
                metal.setFragmentTexture(encoder, bound.texture, bound.sampler, entry.binding);
            },
        };
        metal.executeCommands(encoder, bundle.commands.?, .{ .location = run.start, .length = run.count });
    }
    metal.endRenderEncoding(encoder);
    submission.finish(if (signal) |event| event.native.? else null) catch |err| return mapRenderError(err);
    if (signal) |event| event.recorded = true;
}

fn passTargets(state: *State, pass: contract.RenderPass) contract.BackendError!Targets {
    const color = try state.getTexture(pass.color.view.texture);
    const depth = if (pass.depth) |attachment| try state.getTexture(attachment.view.texture) else null;
    const clear: contract.SurfaceClearColor = switch (pass.color.load) {
        .load => .{},
        .clear => |value| value,
    };
    return .{
        .color = color.native.texture,
        .color_load = switch (pass.color.load) {
            .load => .load,
            .clear => .clear,
        },
        .clear = .{ .red = clear.r, .green = clear.g, .blue = clear.b, .alpha = clear.a },
        .depth = if (depth) |target| target.native.texture else null,
        .depth_load = if (pass.depth) |attachment| switch (attachment.load) {
            .load => .load,
            .clear => .clear,
        } else .dont_care,
        .clear_depth = if (pass.depth) |attachment| switch (attachment.load) {
            .load => 1,
            .clear => |value| value,
        } else 1,
        .viewport = .{
            .origin_x = pass.viewport.x,
            .origin_y = pass.viewport.y,
            .width = pass.viewport.width,
            .height = pass.viewport.height,
            .znear = pass.viewport.min_depth,
            .zfar = pass.viewport.max_depth,
        },
        .scissor = .{
            .x = pass.scissor.x,
            .y = pass.scissor.y,
            .width = pass.scissor.width,
            .height = pass.scissor.height,
        },
    };
}

fn beginPass(command_buffer: metal.CommandBuffer, targets: Targets) contract.BackendError!metal.RenderCommandEncoder {
    const descriptor = metal.renderPassDescriptor() orelse return error.RenderFailed;
    metal.setColorAttachment(descriptor, targets.color, targets.color_load, targets.clear);
    if (targets.depth) |depth| metal.setDepthAttachment(descriptor, depth, targets.depth_load, targets.clear_depth);
    const encoder = metal.renderCommandEncoder(command_buffer, descriptor) orelse return error.RenderFailed;
    metal.setViewport(encoder, targets.viewport);
    metal.setScissorRect(encoder, targets.scissor);
    metal.setFrontFacingWinding(encoder, .counter_clockwise);
    return encoder;
}

fn setEncoderState(encoder: metal.RenderCommandEncoder, depth_state: ?metal.DepthStencilState, bias: contract.RenderDepthBias, cull: metal.CullMode) void {
    metal.setDepthStencilState(encoder, depth_state);
    metal.setDepthBias(encoder, bias.constant, bias.slope, bias.clamp);
    metal.setCullMode(encoder, cull);
}

const DrawCall = struct {
    draw: contract.RenderDraw,
    primitive: metal.PrimitiveType,
    index: ?struct { buffer: metal.Buffer, offset: u64, format: metal.IndexType },
};

const EncoderSink = struct {
    encoder: metal.RenderCommandEncoder,

    fn setPipeline(self: *EncoderSink, pipeline: *const MetalPipeline) void {
        metal.setRenderPipelineState(self.encoder, pipeline.state);
        setEncoderState(self.encoder, pipeline.depth_state, pipeline.bias, pipeline.cull);
    }

    fn setBindings(self: *EncoderSink, bindings: *const MetalBindings) void {
        for (bindings.slice()) |entry| switch (entry.resource) {
            .uniform => |buffer| {
                const index = gpu_abi.metal.uniform_buffer_base + entry.binding;
                metal.setVertexBuffer(self.encoder, buffer, 0, index);
                metal.setFragmentBuffer(self.encoder, buffer, 0, index);
            },
            .texture => |bound| {
                metal.setVertexTexture(self.encoder, bound.texture, bound.sampler, entry.binding);
                metal.setFragmentTexture(self.encoder, bound.texture, bound.sampler, entry.binding);
            },
        };
    }

    fn setVertexBuffer(self: *EncoderSink, binding: u32, buffer: metal.Buffer, offset: u64) error{OutOfMemory}!void {
        metal.setVertexBuffer(self.encoder, buffer, offset, binding);
    }

    fn issue(self: *EncoderSink, call: DrawCall) error{OutOfMemory}!void {
        const draw = call.draw;
        if (draw.push_constants.len != 0) {
            metal.setVertexBytes(self.encoder, draw.push_constants, gpu_abi.metal.push_buffer);
            metal.setFragmentBytes(self.encoder, draw.push_constants, gpu_abi.metal.push_buffer);
        }
        const range = draw.range;
        if (call.index) |index| {
            metal.drawIndexedPrimitives(self.encoder, call.primitive, range.index_count, index.format, index.buffer, index.offset, range.instance_count, range.base_vertex, range.first_instance);
        } else {
            metal.drawPrimitives(self.encoder, call.primitive, range.first_vertex, range.vertex_count, range.instance_count, range.first_instance);
        }
    }
};

const CheckSink = struct {
    fn setPipeline(_: *CheckSink, _: *const MetalPipeline) void {}
    fn setBindings(_: *CheckSink, _: *const MetalBindings) void {}
    fn setVertexBuffer(_: *CheckSink, _: u32, _: metal.Buffer, _: u64) error{OutOfMemory}!void {}
    fn issue(_: *CheckSink, _: DrawCall) error{OutOfMemory}!void {}
};

pub const BundleSink = struct {
    allocator: Allocator,
    commands: ?metal.IndirectCommandBuffer,
    push: ?metal.Buffer,
    push_contents: ?[*]u8,
    runs: std.ArrayList(BundleRun),
    resources: std.ArrayList(metal.Buffer),
    pipeline: ?*const MetalPipeline = null,
    bindings: ?*const MetalBindings = null,
    vertex_buffers: [common.max_vertex_buffers]?struct { buffer: metal.Buffer, offset: u64 } = @splat(null),
    next: u32 = 0,
    run_open: bool = false,

    pub fn deinit(self: *BundleSink) void {
        self.runs.deinit(self.allocator);
        self.resources.deinit(self.allocator);
    }

    pub fn addResource(self: *BundleSink, buffer: metal.Buffer) void {
        for (self.resources.items) |existing| {
            if (existing == buffer) return;
        }
        self.resources.appendAssumeCapacity(buffer);
    }

    fn setPipeline(self: *BundleSink, pipeline: *const MetalPipeline) void {
        self.pipeline = pipeline;
        self.run_open = false;
    }

    fn setBindings(self: *BundleSink, bindings: *const MetalBindings) void {
        self.bindings = bindings;
        self.run_open = false;
    }

    fn setVertexBuffer(self: *BundleSink, binding: u32, buffer: metal.Buffer, offset: u64) error{OutOfMemory}!void {
        self.vertex_buffers[binding] = .{ .buffer = buffer, .offset = offset };
        self.addResource(buffer);
    }

    fn issue(self: *BundleSink, call: DrawCall) error{OutOfMemory}!void {
        const pipeline = self.pipeline.?;
        const draw = call.draw;
        if (!self.run_open) {
            self.runs.appendAssumeCapacity(.{
                .start = self.next,
                .count = 0,
                .depth_state = pipeline.depth_state,
                .bias = pipeline.bias,
                .cull = pipeline.cull,
                .bindings = if (draw.bindings != null) self.bindings.?.* else .{ .pipeline_id = 0, .entries = undefined, .count = 0 },
            });
            self.run_open = true;
        }
        self.runs.items[self.runs.items.len - 1].count += 1;
        const command = metal.indirectRenderCommand(self.commands.?, self.next);
        metal.setIndirectPipelineState(command, pipeline.state);
        for (pipeline.layouts[0..draw.vertex_buffers.len]) |layout| {
            const bound = self.vertex_buffers[layout.binding].?;
            metal.setIndirectVertexBuffer(command, bound.buffer, bound.offset, layout.binding);
        }
        if (draw.bindings != null) for (self.bindings.?.slice()) |entry| switch (entry.resource) {
            .uniform => |buffer| {
                const index = gpu_abi.metal.uniform_buffer_base + entry.binding;
                metal.setIndirectVertexBuffer(command, buffer, 0, index);
                metal.setIndirectFragmentBuffer(command, buffer, 0, index);
                self.addResource(buffer);
            },
            .texture => {},
        };
        if (draw.push_constants.len != 0) {
            const offset = @as(u64, self.next) * common.push_stride;
            @memcpy(self.push_contents.?[@intCast(offset)..][0..draw.push_constants.len], draw.push_constants);
            metal.setIndirectVertexBuffer(command, self.push.?, offset, gpu_abi.metal.push_buffer);
            metal.setIndirectFragmentBuffer(command, self.push.?, offset, gpu_abi.metal.push_buffer);
        }
        const range = draw.range;
        if (call.index) |index| {
            self.addResource(index.buffer);
            metal.indirectDrawIndexedPrimitives(command, call.primitive, range.index_count, index.format, index.buffer, index.offset, range.instance_count, range.base_vertex, range.first_instance);
        } else {
            metal.indirectDrawPrimitives(command, call.primitive, range.first_vertex, range.vertex_count, range.instance_count, range.first_instance);
        }
        self.next += 1;
    }
};

const VertexSlot = struct {
    id: BackendObjectId,
    offset: u64,
    size: u64,
};

fn recordDraws(state: *State, pass: contract.RenderPass, sink: anytype) contract.BackendError!void {
    var pipeline: ?*MetalPipeline = null;
    var bindings_id: ?BackendObjectId = null;
    var vertex_slots: [common.max_vertex_buffers]?VertexSlot = @splat(null);
    for (pass.draws) |draw| {
        const current = if (pipeline != null and pipeline.?.loaded.id == draw.pipeline.id) pipeline.? else blk: {
            const next = try state.getRenderPipeline(draw.pipeline);
            if (next.loaded.target_format != pass.color.view.format) return error.RenderArgumentMismatch;
            if ((next.loaded.depth != null) != (pass.depth != null)) return error.RenderArgumentMismatch;
            sink.setPipeline(next);
            bindings_id = null;
            pipeline = next;
            break :blk next;
        };
        if (draw.vertex_buffers.len != current.loaded.vertex_buffer_count) return error.RenderArgumentMismatch;
        if ((draw.bindings != null) != (current.loaded.binding_count != 0)) return error.RenderArgumentMismatch;
        if (draw.bindings) |bindings| if (bindings_id != bindings.id) {
            const set = try state.getRenderBindings(bindings);
            if (set.pipeline_id != current.loaded.id) return error.RenderArgumentMismatch;
            sink.setBindings(set);
            bindings_id = bindings.id;
        };
        if (draw.push_constants.len != current.loaded.push_constant_bytes) return error.RenderArgumentMismatch;
        const indexed = draw.range.index_format != .none;
        for (draw.vertex_buffers, current.layouts[0..draw.vertex_buffers.len]) |range, layout| {
            const slot = &vertex_slots[layout.binding];
            const bound = if (slot.*) |existing| existing.id == range.buffer.id and existing.offset == range.offset else false;
            if (!bound) {
                const buffer = try state.getBuffer(range.buffer);
                if (range.offset >= buffer.byte_size) return error.RenderArgumentMismatch;
                sink.setVertexBuffer(layout.binding, buffer.buffer, range.offset) catch return error.OutOfMemory;
                slot.* = .{ .id = range.buffer.id, .offset = range.offset, .size = buffer.byte_size };
            }
            const elements: u64 = if (layout.per_instance)
                @as(u64, draw.range.first_instance) + draw.range.instance_count
            else if (indexed)
                0
            else
                @as(u64, draw.range.first_vertex) + draw.range.vertex_count;
            if (elements * layout.stride > slot.*.?.size - slot.*.?.offset) return error.RenderArgumentMismatch;
        }
        if (!indexed) {
            if (draw.index_buffer != null) return error.RenderArgumentMismatch;
            sink.issue(.{ .draw = draw, .primitive = current.primitive, .index = null }) catch return error.OutOfMemory;
            continue;
        }
        const range = draw.index_buffer orelse return error.RenderArgumentMismatch;
        const index_bytes: u64 = if (draw.range.index_format == .u16) 2 else 4;
        const buffer = try state.getBuffer(range.buffer);
        if (range.offset >= buffer.byte_size or range.offset % index_bytes != 0) return error.RenderArgumentMismatch;
        const indices = @as(u64, draw.range.first_index) + draw.range.index_count;
        if (indices * index_bytes > buffer.byte_size - range.offset) return error.RenderArgumentMismatch;
        sink.issue(.{ .draw = draw, .primitive = current.primitive, .index = .{
            .buffer = buffer.buffer,
            .offset = range.offset + @as(u64, draw.range.first_index) * index_bytes,
            .format = if (index_bytes == 2) .uint16 else .uint32,
        } }) catch return error.OutOfMemory;
    }
}

fn createSurface(ptr: *anyopaque, request: contract.SurfaceCreationRequest) contract.BackendError!contract.SurfaceHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = try state.ensureFrameworkRuntime();
    const cocoa = switch (request.platform) {
        .cocoa => |native| native,
        else => return error.CapabilityMismatch,
    };
    if (cocoa.layer == 0) return error.InvalidSurface;
    const format: metal.PixelFormat = switch (request.format) {
        .bgra8_unorm, .bgra8_srgb => common.pixelFormat(request.format),
        else => return error.CapabilityMismatch,
    };
    const display_sync = switch (request.present_mode) {
        .fifo => true,
        .immediate => false,
        .mailbox => return error.CapabilityMismatch,
    };
    try state.ensureObjectCapacity(1);
    var surface = raster_mod.Surface.create(
        rt,
        @ptrFromInt(cocoa.layer),
        if (cocoa.window != 0) @ptrFromInt(cocoa.window) else null,
        format,
        request.extent.width,
        request.extent.height,
        std.math.clamp(request.max_frames_in_flight, 2, 3),
        display_sync,
    ) catch |err| return mapSurfaceError(err);
    errdefer surface.deinit();
    var handle = contract.SurfaceHandle{
        .id = 0,
        .backend = .metal,
        .platform = .cocoa,
        .extent = request.extent,
        .format = request.format,
        .color_space = request.color_space,
        .present_mode = request.present_mode,
    };
    handle.id = try state.putObject(.{ .surface = .{ .surface = surface, .handle = handle } });
    state.objects.getPtr(handle.id).?.surface.handle.id = handle.id;
    return handle;
}

fn destroySurface(ptr: *anyopaque, handle: contract.SurfaceHandle) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const surface = try state.getSurface(handle);
    if (surface.handle.generation != handle.generation) return error.SurfaceFrameExpired;
    if (surface.acquired_frame != null) return error.SurfaceAlreadyAcquired;
    var object = state.objects.remove(handle.id).?;
    common.deinitObject(state, &object);
}

fn acquireSurfaceFrame(ptr: *anyopaque, request: contract.SurfaceFrameAcquireRequest) contract.BackendError!contract.SurfaceFrame {
    const state: *State = @ptrCast(@alignCast(ptr));
    const surface = try state.getSurface(request.surface);
    if (surface.handle.generation != request.surface.generation) return error.SurfaceFrameExpired;
    if (surface.acquired_frame != null) return error.SurfaceAlreadyAcquired;
    try state.ensureObjectCapacity(2);

    var native = blk: {
        sys.thread.observe.begin("gpu.acquire");
        defer sys.thread.observe.end("gpu.acquire");
        break :blk surface.surface.acquire() catch |err| return mapSurfaceError(err);
    };
    errdefer native.release();
    var texture = contract.TextureHandle{
        .id = 0,
        .backend = .metal,
        .extent = .{ .width = surface.handle.extent.width, .height = surface.handle.extent.height, .depth = 1 },
        .format = surface.handle.format,
        .usage = .{ .copy_src = true, .copy_dst = true, .color_attachment = true, .present = true },
        .sample_count = 1,
        .ownership = .acquired_surface,
    };
    const texture_id = state.putObject(.{ .texture = .{
        .handle = texture,
        .native = .{ .texture = native.texture, .size = .{ .width = texture.extent.width, .height = texture.extent.height, .depth = 1 }, .texel_bytes = 4 },
        .lent = true,
    } }) catch unreachable;
    texture.id = texture_id;
    state.objects.getPtr(texture_id).?.texture.handle.id = texture_id;
    const frame_id = state.putObject(.{ .surface_frame = .{
        .surface_id = request.surface.id,
        .texture_id = texture_id,
        .frame = native,
        .generation = surface.handle.generation,
    } }) catch unreachable;
    surface.acquired_frame = frame_id;
    surface.acquired_texture = texture_id;
    return .{
        .id = frame_id,
        .backend = .metal,
        .surface = surface.handle,
        .texture = texture,
        .view = .{ .texture = texture, .format = texture.format },
        .generation = surface.handle.generation,
    };
}

fn liveFrame(
    state: *State,
    request_surface: contract.SurfaceHandle,
    request_frame: contract.SurfaceFrame,
) contract.BackendError!struct { *MetalSurface, *MetalFrame } {
    const surface = try state.getSurface(request_surface);
    const frame = try state.getFrame(request_frame);
    if (surface.handle.generation != request_surface.generation) return error.SurfaceFrameExpired;
    if (frame.generation != request_frame.generation) return error.SurfaceFrameExpired;
    if (frame.presented) return error.SurfaceFrameExpired;
    if (frame.surface_id != request_surface.id) return error.InvalidSurfaceFrame;
    if (frame.texture_id != request_frame.texture.id) return error.InvalidSurfaceFrame;
    if (surface.acquired_frame == null or surface.acquired_frame.? != request_frame.id) return error.InvalidSurfaceFrame;
    return .{ surface, frame };
}

fn presentSurfaceFrame(ptr: *anyopaque, request: contract.PresentRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    if (request.signal_event != null) return error.UnsupportedOperation;
    const surface, const frame = try liveFrame(state, request.surface, request.frame);
    var wait_storage: [common.max_wait_events]*runtime_mod.Event = undefined;
    const waits = try state.nativeWaits(request.wait_events, &wait_storage);
    frame.presented = true;
    surface.acquired_frame = null;
    surface.acquired_texture = null;
    _ = state.objects.remove(frame.texture_id);
    surface.surface.present(rt, &frame.frame, waits) catch |err| return mapSurfaceError(err);
}

fn writeSurfaceFrame(ptr: *anyopaque, request: contract.SurfaceFrameWriteRequest) contract.BackendError!void {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const surface, const frame = try liveFrame(state, request.surface, request.frame);
    if (frame.written) return error.SurfaceFrameExpired;
    var wait_storage: [common.max_wait_events]*runtime_mod.Event = undefined;
    const waits = try state.nativeWaits(request.wait_events, &wait_storage);
    const signal = try state.nativeSignal(request.signal_event);
    const extent = request.frame.texture.extent;
    const size = metal.Size{ .width = extent.width, .height = extent.height, .depth = 1 };

    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    sys.thread.observe.begin("gpu.encode");
    var encode_open = true;
    errdefer if (encode_open) sys.thread.observe.end("gpu.encode");
    var submission = raster_mod.Submission.begin(rt, null, waits) catch |err| return mapRenderError(err);
    for (request.operations) |op| switch (op) {
        .clear => |color| {
            const encoder = try beginPass(submission.command_buffer, .{
                .color = frame.frame.texture,
                .color_load = .clear,
                .clear = .{ .red = color.r, .green = color.g, .blue = color.b, .alpha = color.a },
                .depth = null,
                .depth_load = .dont_care,
                .clear_depth = 1,
                .viewport = .{ .origin_x = 0, .origin_y = 0, .width = @floatFromInt(extent.width), .height = @floatFromInt(extent.height), .znear = 0, .zfar = 1 },
                .scissor = .{ .x = 0, .y = 0, .width = extent.width, .height = extent.height },
            });
            metal.endRenderEncoding(encoder);
        },
        .copy_buffer => |buffer_handle| {
            const buffer = try state.getBuffer(buffer_handle);
            if (buffer.byte_size < @as(usize, extent.width) * extent.height * 4) return error.InvalidBuffer;
            const blit = metal.blitCommandEncoder(submission.command_buffer) orelse return error.RenderFailed;
            metal.copyBufferToTexture(blit, buffer.buffer, @as(u64, extent.width) * 4, frame.frame.texture, size);
            metal.endBlitEncoding(blit);
        },
    };
    sys.thread.observe.end("gpu.encode");
    encode_open = false;
    sys.thread.observe.begin("gpu.commit");
    defer sys.thread.observe.end("gpu.commit");
    submission.finish(if (signal) |event| event.native.? else null) catch |err| return mapRenderError(err);
    if (signal) |event| event.recorded = true;
    const resolved = surface.surface.damage_history.recordAndResolve(frame.frame.backing_key, &.{}, &.{}, true);
    surface.surface.recordBlitStats(&resolved);
    frame.written = true;
}

fn readSurfaceFrame(ptr: *anyopaque, request: contract.SurfaceFrameReadRequest) contract.BackendError!void {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    _, const frame = try liveFrame(state, request.surface, request.frame);
    const buffer = try state.getBuffer(request.buffer);
    const extent = request.frame.texture.extent;
    if (buffer.byte_size < @as(usize, extent.width) * extent.height * 4) return error.InvalidBuffer;
    const size = metal.Size{ .width = extent.width, .height = extent.height, .depth = 1 };

    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    var submission = raster_mod.Submission.begin(rt, null, &.{}) catch |err| return mapRenderError(err);
    const blit = metal.blitCommandEncoder(submission.command_buffer) orelse return error.RenderFailed;
    metal.copyTextureToBuffer(blit, frame.frame.texture, size, buffer.buffer, @as(u64, extent.width) * 4);
    metal.endBlitEncoding(blit);
    submission.finish(null) catch |err| return mapRenderError(err);
}

pub const vtable = contract.BackendVTable{
    .query_capabilities = queryCapabilities,
    .create_artifact = common.createArtifact,
    .load_artifact = loadArtifact,
    .allocate_buffer = allocateBuffer,
    .create_stream = createStream,
    .create_event = createEvent,
    .write_buffer = writeBuffer,
    .fill_buffer = fillBuffer,
    .read_buffer = readBuffer,
    .launch = launch,
    .sequence_requirements = common.sequenceRequirements,
    .record_sequence = recordSequence,
    .submit_sequence = submitSequence,
    .create_render_artifact = common.createRenderArtifact,
    .load_render_artifact = loadRenderArtifact,
    .allocate_texture = allocateTexture,
    .destroy_texture = destroyTexture,
    .write_texture = writeTexture,
    .read_texture = readTexture,
    .create_render_bindings = createRenderBindings,
    .render = render,
    .record_render_bundle = recordRenderBundle,
    .submit_render_bundle = submitRenderBundle,
    .create_surface = createSurface,
    .destroy_surface = destroySurface,
    .acquire_surface_frame = acquireSurfaceFrame,
    .present_surface_frame = presentSurfaceFrame,
    .write_surface_frame = writeSurfaceFrame,
    .read_surface_frame = readSurfaceFrame,
    .synchronize = synchronize,
    .query_event = queryEvent,
    .query_stream = queryStream,
    .record_event = recordEvent,
    .destroy_object = common.destroyObject,
    .deinit = common.deinitHandle,
};

pub fn recordFloor(self: *State, pass: contract.RenderPass) contract.BackendError!void {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const rt = try self.ensureFrameworkRuntime();
    if (pass.draws.len == 0) return;
    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    const targets = try passTargets(self, pass);
    const stream = rt.defaultStream() catch |err| return mapRenderError(err);
    const command_buffer = metal.commandBuffer(stream.command_queue) orelse return error.RenderFailed;
    const encoder = try beginPass(command_buffer, targets);
    const first = pass.draws[0];
    const pipeline = try self.getRenderPipeline(first.pipeline);
    var sink = EncoderSink{ .encoder = encoder };
    sink.setPipeline(pipeline);
    if (first.bindings) |bindings| sink.setBindings(try self.getRenderBindings(bindings));
    for (first.vertex_buffers, pipeline.layouts[0..first.vertex_buffers.len]) |range, layout| {
        metal.setVertexBuffer(encoder, (try self.getBuffer(range.buffer)).buffer, range.offset, layout.binding);
    }
    for (pass.draws) |draw| {
        if (draw.push_constants.len != 0) {
            metal.setVertexBytes(encoder, draw.push_constants, gpu_abi.metal.push_buffer);
            metal.setFragmentBytes(encoder, draw.push_constants, gpu_abi.metal.push_buffer);
        }
        metal.drawPrimitives(encoder, pipeline.primitive, draw.range.first_vertex, draw.range.vertex_count, draw.range.instance_count, draw.range.first_instance);
    }
    metal.endRenderEncoding(encoder);
}

pub fn compileMsl(self: *State, source: []const u8) contract.BackendError!void {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const rt = try self.ensureFrameworkRuntime();
    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    const library = rt.newLibrary(.{ .msl = source }) catch |err| return mapRuntimeError(err);
    common.releaseNative(library);
}

pub fn indirectCommandsCarryDepthState(self: *State) contract.BackendError!bool {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const rt = try self.ensureFrameworkRuntime();
    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    const commands = raster_mod.createIndirectCommands(rt, 1) catch |err| return mapRuntimeError(err);
    defer common.releaseNative(commands);
    return metal.indirectCommandsCarryDepthState(metal.indirectRenderCommand(commands, 0));
}

pub fn deviceName(self: *State, buffer: []u8) []const u8 {
    if (comptime !common.native_available) return "";
    const rt = self.runtime.ptr() orelse return "";
    var pool = foundation.AutoreleasePool.init() orelse return "";
    defer pool.deinit();
    const name = metal.deviceName(rt.device) orelse return "";
    const bytes = std.mem.span(foundation.utf8(name) orelse return "");
    const length = @min(bytes.len, buffer.len);
    @memcpy(buffer[0..length], bytes[0..length]);
    return buffer[0..length];
}

pub fn compileLog(self: *State) []const u8 {
    const rt = self.runtime.ptr() orelse return "";
    return rt.compile_log.text();
}

pub fn mathSetting(self: *State) ?metal.MathSetting {
    const rt = self.runtime.ptr() orelse return null;
    return rt.math_setting;
}

pub fn binaryArchiveStats(self: *State) BinaryArchiveStats {
    const rt = self.runtime.ptr() orelse return .{};
    return rt.binary_archive_stats;
}

pub fn setBinaryArchiveCacheDir(self: *State, dir: ?[]const u8) contract.BackendError!void {
    const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    rt.setBinaryArchiveCacheDir(dir) catch |err| return mapRuntimeError(err);
}

pub fn mapBuffer(self: *State, handle_arg: contract.BufferHandle) contract.BackendError![]u8 {
    _ = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    const buffer = try self.getBuffer(handle_arg);
    if (handle_arg.byte_size != buffer.byte_size) return error.InvalidBuffer;
    return buffer.mappedSlice() catch |err| return mapRuntimeError(err);
}

pub fn copyBuffer(
    self: *State,
    src: contract.BufferHandle,
    src_offset: u64,
    dst: contract.BufferHandle,
    dst_offset: u64,
    byte_size: u64,
) contract.BackendError!void {
    const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    const src_buf = try self.getBuffer(src);
    const dst_buf = try self.getBuffer(dst);
    if (src.byte_size != src_buf.byte_size or dst.byte_size != dst_buf.byte_size) return error.InvalidBuffer;
    if (src_offset > src_buf.byte_size or byte_size > src_buf.byte_size - src_offset) return error.InvalidBuffer;
    if (dst_offset > dst_buf.byte_size or byte_size > dst_buf.byte_size - dst_offset) return error.InvalidBuffer;
    rt.copyBuffer(src_buf, src_offset, dst_buf, dst_offset, byte_size) catch |err| return mapRuntimeError(err);
}

pub fn reconfigureSurface(
    self: *State,
    surface_handle: contract.SurfaceHandle,
    extent: contract.SurfaceExtent,
    present_mode: contract.PresentMode,
    live_resize: ?bool,
) contract.BackendError!contract.SurfaceHandle {
    _ = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    if (!extent.valid() or extent.width > 16_384 or extent.height > 16_384) return error.InvalidSurface;
    const display_sync = switch (present_mode) {
        .fifo => true,
        .immediate => false,
        .mailbox => return error.CapabilityMismatch,
    };
    const surface = try self.getSurface(surface_handle);
    if (surface.handle.generation != surface_handle.generation) return error.SurfaceFrameExpired;
    if (surface.acquired_frame != null) return error.SurfaceAlreadyAcquired;
    const extent_changed = surface.surface.reconfigure(
        null,
        extent.width,
        extent.height,
        display_sync,
        live_resize,
    );
    surface.handle.extent = extent;
    surface.handle.present_mode = present_mode;
    if (extent_changed) {
        surface.handle.generation = std.math.add(u64, surface.handle.generation, 1) catch return error.InvalidSurface;
    }
    return surface.handle;
}

pub fn waitSurfaceIdle(self: *State, surface_handle: contract.SurfaceHandle) contract.BackendError!void {
    _ = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    const surface = try self.getSurface(surface_handle);
    if (surface.handle.generation != surface_handle.generation) return error.SurfaceFrameExpired;
    surface.surface.waitIdle() catch |err| return mapSurfaceError(err);
}

pub fn surfacePresentationStats(
    self: *State,
    surface_handle: contract.SurfaceHandle,
) contract.BackendError!SurfacePresentationStats {
    _ = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    const surface = try self.getSurface(surface_handle);
    if (surface.handle.generation != surface_handle.generation) return error.SurfaceFrameExpired;
    return surface.surface.stats();
}

pub fn writeSurfaceFrameRegions(
    self: *State,
    surface_handle: contract.SurfaceHandle,
    frame_handle: contract.SurfaceFrame,
    source_handle: contract.BufferHandle,
    source_bytes_per_row: u64,
    regions: []const DirtyRect,
    full_frame: bool,
) contract.BackendError!void {
    if (comptime !common.native_available) return error.RuntimeUnavailable;
    const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    const surface, const frame = try liveFrame(self, surface_handle, frame_handle);
    if (frame.written) return error.SurfaceFrameExpired;
    const buffer = try self.getBuffer(source_handle);
    const extent = frame_handle.texture.extent;
    const min_row_bytes = @as(u64, extent.width) * 4;
    if (source_bytes_per_row < min_row_bytes) return error.InvalidBuffer;
    const required_bytes = std.math.mul(u64, source_bytes_per_row, extent.height) catch return error.InvalidBuffer;
    if (buffer.byte_size < required_bytes) return error.InvalidBuffer;

    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    sys.thread.observe.begin("gpu.encode");
    var encode_open = true;
    errdefer if (encode_open) sys.thread.observe.end("gpu.encode");
    var submission = raster_mod.Submission.begin(rt, null, &.{}) catch |err| return mapRenderError(err);
    const resolved = surface.surface.damage_history.recordAndResolve(
        frame.frame.backing_key,
        regions,
        &.{},
        full_frame,
    );
    if (resolved.count > 0) {
        const blit = metal.blitCommandEncoder(submission.command_buffer) orelse return error.RenderFailed;
        for (resolved.slice()) |rect| {
            const offset = @as(u64, rect.y) * source_bytes_per_row + @as(u64, rect.x) * 4;
            metal.copyBufferRegionToTexture(
                blit,
                buffer.buffer,
                offset,
                source_bytes_per_row,
                frame.frame.texture,
                .{ .width = rect.width, .height = rect.height, .depth = 1 },
                .{ .x = rect.x, .y = rect.y, .z = 0 },
            );
        }
        metal.endBlitEncoding(blit);
    }
    sys.thread.observe.end("gpu.encode");
    encode_open = false;
    sys.thread.observe.begin("gpu.commit");
    defer sys.thread.observe.end("gpu.commit");
    submission.finish(null) catch |err| return mapRenderError(err);
    surface.surface.recordBlitStats(&resolved);
    frame.written = true;
}

pub fn submitPipelinedFrame(self: *State, req: PipelinedFrameRequest) contract.BackendError!PipelinedFrameResult {
    const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    if (req.fb_stride == 0) return error.InvalidBuffer;
    const fb_buffer = try self.getBuffer(req.fb);
    if (req.fb.byte_size != fb_buffer.byte_size) return error.InvalidBuffer;
    const fb_bytes_per_row = std.math.mul(u64, req.fb_stride, 4) catch return error.InvalidBuffer;

    for (req.scroll_copies) |copy| {
        if (copy.width == 0 or copy.height == 0) continue;
        if (@as(u64, copy.src_x) + copy.width > req.fb_stride) return error.InvalidBuffer;
        if (@as(u64, copy.dst_x) + copy.width > req.fb_stride) return error.InvalidBuffer;
        const max_y = @as(u64, @max(copy.src_y, copy.dst_y)) + copy.height;
        const needed = std.math.mul(u64, max_y, fb_bytes_per_row) catch return error.InvalidBuffer;
        if (needed > fb_buffer.byte_size) return error.InvalidBuffer;
    }

    const ValidatedLaunch = struct {
        kernel: *runtime_mod.LoadedKernel,
        buffers: [runtime_mod.max_kernel_arguments]*runtime_mod.DeviceBuffer,
        scalars: [runtime_mod.max_kernel_arguments]runtime_mod.ScalarArgument,
        buffer_count: usize,
        scalar_count: usize,
        grid: [3]u32,
        threadgroup: [3]u32,
    };
    var launches: [common.max_pipelined_launches]ValidatedLaunch = undefined;
    var launch_count: usize = 0;
    var wait_storage: [common.max_wait_events]*runtime_mod.Event = undefined;
    var wait_count: usize = 0;
    for (req.wait_events) |event_handle| {
        if (wait_count >= common.max_wait_events) return error.LaunchArgumentMismatch;
        const event = try self.getEvent(event_handle);
        if (!event.recorded) return error.InvalidEvent;
        wait_storage[wait_count] = event.native orelse return error.InvalidEvent;
        wait_count += 1;
    }

    const total_req_launches = @as(usize, @intFromBool(req.launch != null)) + req.launches.len;
    if (total_req_launches > common.max_pipelined_launches) return error.LaunchArgumentMismatch;

    var signal_metal: [common.max_pipelined_signals]*MetalEvent = undefined;
    var signal_native: [common.max_pipelined_signals]*runtime_mod.Event = undefined;
    var signal_count: usize = 0;
    if (req.signal_event) |event_handle| {
        const event = (try self.nativeSignal(event_handle)).?;
        signal_metal[signal_count] = event;
        signal_native[signal_count] = event.native.?;
        signal_count += 1;
    }
    for (req.signal_events) |event_handle| {
        if (signal_count >= common.max_pipelined_signals) return error.LaunchArgumentMismatch;
        const event = (try self.nativeSignal(event_handle)).?;
        var dup = false;
        for (signal_metal[0..signal_count]) |held| {
            if (held == event) {
                dup = true;
                break;
            }
        }
        if (!dup) {
            signal_metal[signal_count] = event;
            signal_native[signal_count] = event.native.?;
            signal_count += 1;
        }
    }

    var req_launch_slices: [2][]const contract.LaunchRequest = .{ &.{}, req.launches };
    var single_launch_buf: [1]contract.LaunchRequest = undefined;
    if (req.launch) |one| {
        single_launch_buf[0] = one;
        req_launch_slices[0] = single_launch_buf[0..1];
    }
    for (req_launch_slices) |slice| {
        for (slice) |launch_req| {
            if (launch_req.artifact.backend != .metal) return error.CapabilityMismatch;
            if (!common.isLoadableArtifactFormat(launch_req.artifact.format)) return error.UnsupportedArtifactFormat;
            const loaded = try self.getLoaded(launch_req.loaded_artifact orelse return error.InvalidArtifact);
            const argument_count = launch_req.buffers.len + launch_req.scalar_arguments.len;
            if (argument_count != @as(usize, @intCast(loaded.argument_count))) return error.LaunchArgumentMismatch;
            if (argument_count > runtime_mod.max_kernel_arguments) return error.KernelArgumentLimitExceeded;
            for (launch_req.geometry.grid) |dim| if (dim == 0) return error.LaunchArgumentMismatch;
            for (launch_req.geometry.threadgroup) |dim| if (dim == 0) return error.LaunchArgumentMismatch;
            var validated = ValidatedLaunch{
                .kernel = loaded,
                .buffers = undefined,
                .scalars = undefined,
                .buffer_count = launch_req.buffers.len,
                .scalar_count = launch_req.scalar_arguments.len,
                .grid = launch_req.geometry.grid,
                .threadgroup = launch_req.geometry.threadgroup,
            };
            for (launch_req.buffers, 0..) |binding, i| {
                if (binding.handle.backend != .metal or binding.ownership != .backend) return error.InvalidBuffer;
                const buffer = try self.getBuffer(binding.handle);
                if (binding.byte_size == 0 or binding.byte_size > buffer.byte_size or binding.handle.byte_size != buffer.byte_size) {
                    return error.InvalidBuffer;
                }
                if (rt.max_storage_binding_bytes) |limit| {
                    if (binding.byte_size > limit) return error.StorageBindingSpanUnsupported;
                }
                validated.buffers[i] = buffer;
            }
            for (launch_req.scalar_arguments, 0..) |arg, i| {
                validated.scalars[i] = common.lowerScalarArgument(arg);
            }
            for (launch_req.wait_events) |event_handle| {
                if (wait_count >= common.max_wait_events) return error.LaunchArgumentMismatch;
                const event = try self.getEvent(event_handle);
                if (!event.recorded) return error.InvalidEvent;
                wait_storage[wait_count] = event.native orelse return error.InvalidEvent;
                wait_count += 1;
            }
            if (req.signal_event == null and req.signal_events.len == 0) {
                if (launch_req.signal_event) |event_handle| {
                    if (signal_count >= common.max_pipelined_signals) return error.LaunchArgumentMismatch;
                    const event = (try self.nativeSignal(event_handle)).?;
                    var dup = false;
                    for (signal_metal[0..signal_count]) |held| {
                        if (held == event) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) {
                        signal_metal[signal_count] = event;
                        signal_native[signal_count] = event.native.?;
                        signal_count += 1;
                    }
                }
            }
            launches[launch_count] = validated;
            launch_count += 1;
        }
    }

    var target_surface: ?*MetalSurface = null;
    if (req.present) |present_req| {
        const surface = try self.getSurface(present_req.surface);
        if (surface.handle.generation != present_req.surface.generation) return error.SurfaceFrameExpired;
        if (surface.acquired_frame != null) return error.SurfaceAlreadyAcquired;
        if (req.fb_stride < surface.handle.extent.width) return error.InvalidBuffer;
        const required_bytes = std.math.mul(u64, fb_bytes_per_row, surface.handle.extent.height) catch return error.InvalidBuffer;
        if (fb_buffer.byte_size < required_bytes) return error.InvalidBuffer;
        target_surface = surface;
    }

    if (comptime !common.native_available) return error.RuntimeUnavailable;

    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();

    const stream = rt.defaultStream() catch |err| return mapRuntimeError(err);
    if (stream.failed) return error.LaunchFailed;

    sys.thread.observe.begin("gpu.encode");
    var encode_open = true;
    errdefer if (encode_open) sys.thread.observe.end("gpu.encode");

    const command_buffer = metal.commandBuffer(stream.command_queue) orelse return error.LaunchFailed;
    for (wait_storage[0..wait_count]) |event| {
        metal.encodeWaitForEvent(command_buffer, event.event, event.value);
    }

    for (req.scroll_copies) |copy| {
        if (copy.width == 0 or copy.height == 0) continue;
        rt.encodeBufferRectCopy(
            command_buffer,
            fb_buffer.buffer,
            copy.src_x,
            copy.src_y,
            copy.dst_x,
            copy.dst_y,
            copy.width,
            copy.height,
            req.fb_stride,
        ) catch |err| return mapRuntimeError(err);
    }

    if (launch_count > 0) {
        const encoder = metal.computeCommandEncoder(command_buffer) orelse return error.LaunchFailed;
        var current_pipeline: ?metal.ComputePipelineState = null;
        for (launches[0..launch_count]) |*entry| {
            if (current_pipeline == null or current_pipeline.? != entry.kernel.pipeline) {
                metal.setComputePipelineState(encoder, entry.kernel.pipeline);
                current_pipeline = entry.kernel.pipeline;
            }
            for (entry.buffers[0..entry.buffer_count], 0..) |buffer, index| {
                metal.setBuffer(encoder, buffer.buffer, 0, @intCast(index));
            }
            for (entry.scalars[0..entry.scalar_count], 0..) |*scalar, index| {
                metal.setBytes(
                    encoder,
                    @ptrCast(&scalar.bits),
                    scalar.byteSize(),
                    @intCast(entry.buffer_count + index),
                );
            }
            metal.dispatchThreadgroups(
                encoder,
                .{ .width = entry.grid[0], .height = entry.grid[1], .depth = entry.grid[2] },
                .{ .width = entry.threadgroup[0], .height = entry.threadgroup[1], .depth = entry.threadgroup[2] },
            );
        }
        metal.endEncoding(encoder);
    }

    sys.thread.observe.end("gpu.encode");
    encode_open = false;

    var present_start: u64 = 0;
    var deferred_present = false;
    if (target_surface) |surface| {
        const present_req = req.present.?;
        var scroll_dst_rects: [raster_mod.max_frame_rects]DirtyRect = undefined;
        var scroll_dst_count: usize = 0;
        var force_full = present_req.full_frame;
        for (req.scroll_copies) |copy| {
            if (copy.width == 0 or copy.height == 0) continue;
            if (scroll_dst_count < scroll_dst_rects.len) {
                scroll_dst_rects[scroll_dst_count] = .{
                    .x = copy.dst_x,
                    .y = copy.dst_y,
                    .width = copy.width,
                    .height = copy.height,
                };
                scroll_dst_count += 1;
            } else {
                force_full = true;
            }
        }

        if (present_req.present_drawable) {
            present_start = common.awakeNowNs();
            const sync_present = present_req.live_resize orelse surface.surface.queryWindowLiveResize();
            surface.surface.setPresentsWithTransaction(sync_present);
            var ring_slot_idx: u32 = 0;
            var acquired_frame: ?raster_mod.Frame = null;
            {
                sys.thread.observe.begin("gpu.acquire");
                defer sys.thread.observe.end("gpu.acquire");
                ring_slot_idx = surface.surface.waitForNextRingSlot() catch |err| return mapSurfaceError(err);
                acquired_frame = surface.surface.acquire() catch |err| switch (err) {
                    error.FrameUnavailable => null,
                    else => return mapSurfaceError(err),
                };
            }
            if (acquired_frame) |raw_frame| {
                var frame = raw_frame;
                defer frame.release();

                const resolved = surface.surface.damage_history.recordAndResolve(
                    frame.backing_key,
                    present_req.dirty_rects,
                    scroll_dst_rects[0..scroll_dst_count],
                    force_full,
                );

                if (resolved.count > 0) {
                    const blit = metal.blitCommandEncoder(command_buffer) orelse return error.RenderFailed;
                    for (resolved.slice()) |rect| {
                        const offset = @as(u64, rect.y) * fb_bytes_per_row + @as(u64, rect.x) * 4;
                        metal.copyBufferRegionToTexture(
                            blit,
                            fb_buffer.buffer,
                            offset,
                            fb_bytes_per_row,
                            frame.texture,
                            .{ .width = rect.width, .height = rect.height, .depth = 1 },
                            .{ .x = rect.x, .y = rect.y, .z = 0 },
                        );
                    }
                    metal.endBlitEncoding(blit);
                }

                surface.surface.commitPresented(
                    rt,
                    stream,
                    command_buffer,
                    &frame,
                    ring_slot_idx,
                    sync_present,
                    present_req.callback,
                    signal_native[0..signal_count],
                ) catch |err| return mapSurfaceError(err);
                for (signal_metal[0..signal_count]) |event| event.recorded = true;
                surface.surface.recordBlitStats(&resolved);
                const present_end = common.awakeNowNs();
                return .{
                    .presented = true,
                    .blitted_regions = resolved.count,
                    .blitted_pixels = resolved.totalPixels(),
                    .full_blit = resolved.full_frame,
                    .sync_present = sync_present,
                    .present_ns = present_end -| present_start,
                };
            }
        } else {
            deferred_present = true;
            present_start = common.awakeNowNs();
        }

        surface.surface.damage_history.recordUnpresented(
            present_req.dirty_rects,
            scroll_dst_rects[0..scroll_dst_count],
            force_full,
        );
    }

    var signal_values: [common.max_pipelined_signals]u64 = undefined;
    for (signal_native[0..signal_count], 0..) |event, i| {
        signal_values[i] = event.reserveSignal() catch |err| return mapRuntimeError(err);
    }
    for (signal_native[0..signal_count], 0..) |event, i| {
        metal.encodeSignalEvent(command_buffer, event.event, signal_values[i]);
    }
    rt.observeCommandBuffer(command_buffer);
    sys.thread.observe.begin("gpu.commit");
    metal.commit(command_buffer);
    sys.thread.observe.end("gpu.commit");
    stream.replaceLastCommandBuffer(command_buffer);
    for (signal_metal[0..signal_count], 0..) |event, i| {
        event.native.?.value = signal_values[i];
        event.native.?.recorded = true;
        event.native.?.replaceCommandBuffer(command_buffer);
        event.recorded = true;
    }
    const present_ns: u64 = if (target_surface != null) blk: {
        const present_end = common.awakeNowNs();
        break :blk present_end -| present_start;
    } else 0;
    return .{
        .presented = false,
        .deferred_present = deferred_present,
        .present_ns = present_ns,
    };
}

const CopyAllDevicesFn = *const fn () callconv(.c) ?sys.apple.objc.Id;
var dynamic_copy_all_devices_addr = std.atomic.Value(usize).init(0);

fn copyAllMetalDevicesDynamic() ?sys.apple.objc.Id {
    if (comptime !common.native_available) return null;
    const cached = dynamic_copy_all_devices_addr.load(.acquire);
    if (cached != 0) {
        const func: CopyAllDevicesFn = @ptrFromInt(cached);
        return func();
    }
    const handle = std.c.dlopen("/System/Library/Frameworks/Metal.framework/Metal", .{ .LAZY = true }) orelse return null;
    const sym = std.c.dlsym(handle, "MTLCopyAllDevices") orelse return null;
    const addr = @intFromPtr(sym);
    dynamic_copy_all_devices_addr.store(addr, .release);
    const func: CopyAllDevicesFn = @ptrFromInt(addr);
    return func();
}

fn detectMetalGpuFamily(device: metal.Device, direct_qualified: bool) gpu_abi.MetalGpuFamily {
    if (comptime !common.native_available) return .unknown;
    if (direct_qualified) return .g16x;
    const objc = sys.apple.objc;
    const dev_id: objc.Id = @ptrCast(device);
    const supports_sel = objc.selector("supportsFamily:");
    if (!objc.respondsTo(dev_id, supports_sel)) return .unknown;
    if (objc.isTrue(objc.send(objc.BOOL, dev_id, supports_sel, .{@as(foundation.NSInteger, 1009)}))) return .g15;
    if (objc.isTrue(objc.send(objc.BOOL, dev_id, supports_sel, .{@as(foundation.NSInteger, 1008)}))) return .g14;
    if (objc.isTrue(objc.send(objc.BOOL, dev_id, supports_sel, .{@as(foundation.NSInteger, 1007)}))) return .g13;
    return .unknown;
}

fn describeMetalFrameworkDevice(
    device: metal.Device,
    ordinal: u32,
    direct_submission: bool,
) gpu_abi.DeviceDescriptor {
    if (comptime !common.native_available) unreachable;
    const objc = sys.apple.objc;
    const dev_id: objc.Id = @ptrCast(device);

    const name_text: []const u8 = if (metal.deviceName(device)) |ns_name|
        if (foundation.utf8(ns_name)) |cstr| std.mem.span(cstr) else "apple-metal"
    else
        "apple-metal";

    const unified_sel = objc.selector("hasUnifiedMemory");
    const has_unified = if (objc.respondsTo(dev_id, unified_sel))
        objc.isTrue(objc.send(objc.BOOL, dev_id, unified_sel, .{}))
    else
        direct_mod.supported;

    const working_set_sel = objc.selector("recommendedMaxWorkingSetSize");
    var total_bytes: u64 = if (objc.respondsTo(dev_id, working_set_sel))
        objc.send(u64, dev_id, working_set_sel, .{})
    else
        0;
    if (total_bytes == 0 and has_unified) {
        total_bytes = std.process.totalSystemMemory() catch 0;
    }

    const allocated_sel = objc.selector("currentAllocatedSize");
    const allocated_bytes: u64 = if (objc.respondsTo(dev_id, allocated_sel))
        objc.send(foundation.NSUInteger, dev_id, allocated_sel, .{})
    else
        0;

    const available_bytes: ?u64 = if (total_bytes != 0) blk: {
        var avail = total_bytes -| allocated_bytes;
        if (has_unified) {
            if (sys.host.availableMemoryBytes(std.Options.debug_io)) |host_avail| {
                avail = @min(avail, host_avail);
            } else |_| {}
        }
        break :blk @min(avail, total_bytes);
    } else null;

    const family = detectMetalGpuFamily(device, direct_submission);
    return .{
        .backend_kind = .metal,
        .ordinal = ordinal,
        .target_profile = common.metalTargetProfile(family, direct_submission),
        .memory_kind = if (has_unified) .unified else .discrete,
        .total_memory_bytes = total_bytes,
        .available_memory_bytes = available_bytes,
        .direct_submission = direct_submission,
        .device_name = gpu_abi.DeviceName.initSanitized(if (name_text.len != 0) name_text else "apple-metal"),
    };
}

pub fn enumerateFrameworkDevices(
    mode: common.BackendMode,
    direct_available: bool,
    out: []gpu_abi.DeviceDescriptor,
) ?gpu_core.enumerate.DeviceEnumeration {
    if (comptime !common.native_available) return null;
    var pool = foundation.AutoreleasePool.init() orelse return .{};
    defer pool.deinit();

    if (copyAllMetalDevicesDynamic()) |array| {
        defer sys.apple.objc.release(array);
        const count_u64 = sys.apple.objc.send(foundation.NSUInteger, array, sys.apple.objc.selector("count"), .{});
        const count: usize = @min(@as(usize, @intCast(count_u64)), gpu_core.enumerate.max_enumerated_devices);
        if (count != 0) {
            var result: gpu_core.enumerate.DeviceEnumeration = .{};
            for (0..count) |idx| {
                const dev = sys.apple.objc.send(
                    ?metal.Device,
                    array,
                    sys.apple.objc.selector("objectAtIndex:"),
                    .{@as(foundation.NSUInteger, @intCast(idx))},
                ) orelse continue;
                const direct_sub = mode != .framework and direct_available and idx == 0;
                if (result.written < out.len) {
                    out[result.written] = describeMetalFrameworkDevice(dev, @intCast(idx), direct_sub);
                    result.written += 1;
                }
                result.total += 1;
            }
            if (result.total != 0) return result;
        }
    }

    if (metal.systemDefaultDeviceDynamic()) |dev| {
        defer sys.apple.objc.release(dev);
        const direct_sub = mode != .framework and direct_available;
        if (out.len != 0) {
            out[0] = describeMetalFrameworkDevice(dev, 0, direct_sub);
        }
        return .{ .written = @min(out.len, 1), .total = 1 };
    }
    return null;
}

fn metalPrimitive(topology: contract.RenderPrimitiveTopology) metal.PrimitiveType {
    return switch (topology) {
        .triangle_list => .triangle,
        .triangle_strip => .triangle_strip,
        .line_list => .line,
        .line_strip => .line_strip,
    };
}

fn metalCompare(compare: contract.RenderCompare) metal.CompareFunction {
    return switch (compare) {
        .never => .never,
        .less => .less,
        .equal => .equal,
        .less_equal => .less_equal,
        .greater => .greater,
        .not_equal => .not_equal,
        .greater_equal => .greater_equal,
        .always => .always,
    };
}

pub fn metalBlend(mode: contract.RenderBlendMode) ?metal.Blend {
    return switch (mode) {
        .replace => null,
        .alpha_premultiplied => .{
            .source_rgb = .one,
            .destination_rgb = .one_minus_source_alpha,
            .source_alpha = .one,
            .destination_alpha = .one_minus_source_alpha,
        },
        .alpha_straight => .{
            .source_rgb = .source_alpha,
            .destination_rgb = .one_minus_source_alpha,
            .source_alpha = .one,
            .destination_alpha = .one_minus_source_alpha,
        },
        .additive => .{
            .source_rgb = .one,
            .destination_rgb = .one,
            .source_alpha = .one,
            .destination_alpha = .one,
        },
    };
}

fn vertexFormat(format: contract.RenderVertexFormat) metal.VertexFormat {
    return switch (format) {
        .float32 => .float,
        .float32x2 => .float2,
        .float32x3 => .float3,
        .float32x4 => .float4,
        .uint32 => .uint,
        .uint32x2 => .uint2,
        .uint32x4 => .uint4,
    };
}

fn mapRenderError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.LaunchFailed => error.RenderFailed,
        else => mapRuntimeError(err),
    };
}

fn mapSurfaceError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.SurfaceUnavailable => error.InvalidSurface,
        error.FrameUnavailable => error.SurfaceFrameExpired,
        error.LaunchFailed => error.RenderFailed,
        else => mapRuntimeError(err),
    };
}

pub fn mapRuntimeError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.UnsupportedPlatform,
        error.RuntimeUnavailable,
        error.DeviceUnavailable,
        => error.RuntimeUnavailable,
        error.CompilationFailed => error.CompilationFailed,
        error.LaunchFailed => error.LaunchFailed,
        error.ResultMismatch => error.ResultMismatch,
        error.DeviceLost => error.DeviceLost,
        error.InvalidArtifact => error.InvalidArtifact,
        error.InvalidBuffer => error.InvalidBuffer,
        error.InvalidStream => error.InvalidStream,
        error.InvalidEvent => error.InvalidEvent,
        error.OutOfMemory => error.OutOfMemory,
        error.SurfaceUnavailable => error.InvalidSurface,
        error.FrameUnavailable => error.SurfaceFrameExpired,
    };
}
