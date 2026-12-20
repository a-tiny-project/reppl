const std = @import("std");
const gpu_abi = @import("gpu_abi");
const builtin = @import("builtin");

const gpu_core = @import("gpu_core");
const contract = gpu_core.contract;
const common = @import("common.zig");

const driver_mod = common.driver_mod;
const runtime_mod = common.runtime_mod;
const cubin_format = common.cubin_format;
const State = common.State;
const SequenceCapacity = common.SequenceCapacity;
const BrokerLaunchRequest = common.BrokerLaunchRequest;

fn directAdapter(ptr: *anyopaque) gpu_core.direct.Adapter {
    const state: *State = @ptrCast(@alignCast(ptr));
    return .{ .ptr = ptr, .guard = &state.direct_guard, .kind = .cuda, .vtable = &direct_vtable };
}

fn directInspect(
    ptr: *anyopaque,
    kind: gpu_core.direct.ObjectKind,
    id: u64,
) gpu_core.direct.Error!gpu_core.direct.ObjectInfo {
    const state: *State = @ptrCast(@alignCast(ptr));
    const object = state.objects.getPtr(id) orelse return error.StaleObject;
    switch (object.*) {
        .loaded_artifact => if (kind == .kernel) return .{},
        .stream => if (kind == .stream) return .{},
        .buffer => |buffer| if (kind == .buffer) return .{ .bytes = buffer.bytes },
        else => {},
    }
    return error.WrongObjectKind;
}

fn directPrepare(ptr: *anyopaque, tuple: *gpu_core.direct.Tuple) gpu_core.direct.Error!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const count = tuple.buffer_count + tuple.scalar_count;
    try capabilitiesForState(state).validateLaunchGeometry(tuple.geometry);
    const layout = try gpu_core.arguments.Layout.init(
        tuple.buffer_count,
        tuple.scalar_count,
        tuple.argument_order[0..count],
    );
    switch (state.objects.getPtr(tuple.loaded_kernel.id).?.*) {
        .loaded_artifact => |*loaded| {
            if (count != loaded.argument_count) return error.LaunchArgumentMismatch;
            tuple.entry = @intFromPtr(loaded.kernel.handle);
            for (tuple.buffers[0..tuple.buffer_count], 0..) |buffer, index| {
                tuple.words[layout.buffers[index]] = state.objects.getPtr(buffer.object.id).?.buffer.ptr;
            }
        },
        else => return error.WrongObjectKind,
    }
    common.packDirectScalarWords(tuple, layout);
}

fn directLaunch(
    ptr: *anyopaque,
    tuple: *const gpu_core.direct.Tuple,
    stream_ref: ?gpu_core.direct.ObjectRef,
) gpu_core.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr().?;
    const shared = tuple.geometry.dynamic_shared_memory_bytes;
    const count = tuple.buffer_count + tuple.scalar_count;
    const grid = tuple.geometry.grid;
    const block = tuple.geometry.threadgroup;
    const stream = state.objects.getPtr(stream_ref.?.id).?.stream;
    const drv = &rt.driver;
    if (shared > rt.device.shared_memory_per_block) {
        drv.fromResult(rt.call(drv.cuFuncSetAttribute, .{
            @as(runtime_mod.CUfunction, @ptrFromInt(tuple.entry)),
            .max_dynamic_shared_size_bytes,
            std.math.cast(c_int, shared) orelse return .{
                .published = false,
                .failure = error.CudaInvalidValue,
                .stage = .preparation,
            },
        })) catch |err| return .{ .published = false, .failure = err, .stage = .preparation };
    }
    var parameters: [gpu_core.direct.max_arguments]?*anyopaque = undefined;
    for (tuple.words[0..count], 0..) |*word, index| parameters[index] = @ptrCast(@constCast(word));
    drv.fromResult(rt.call(drv.cuLaunchKernel, .{
        @as(runtime_mod.CUfunction, @ptrFromInt(tuple.entry)),
        grid[0],
        grid[1],
        grid[2],
        block[0],
        block[1],
        block[2],
        shared,
        stream.handle,
        parameters[0..count].ptr,
        null,
    })) catch |err| return .{ .published = true, .failure = err };
    return .{ .published = true };
}

fn directFill(
    ptr: *anyopaque,
    object: gpu_core.direct.ObjectRef,
    pattern: u32,
    stream_ref: ?gpu_core.direct.ObjectRef,
) gpu_core.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr().?;
    const buffer = &state.objects.getPtr(object.id).?.buffer;
    const stream = state.objects.getPtr(stream_ref.?.id).?.stream;
    rt.driver.fromResult(rt.call(rt.driver.cuMemsetD32Async, .{
        buffer.ptr, pattern, buffer.bytes / @sizeOf(u32), stream.handle,
    })) catch |err| return .{ .published = true, .failure = err };
    return .{ .published = true };
}

fn directComplete(ptr: *anyopaque, stream_ref: ?gpu_core.direct.ObjectRef) anyerror!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr().?;
    const stream = state.objects.getPtr(stream_ref.?.id).?.stream;
    if (state.direct_guard.service.?.prefix.attempted_writes != 0) {
        try rt.synchronize();
    } else {
        try rt.driver.fromResult(rt.call(rt.driver.cuStreamSynchronize, .{stream.handle}));
    }
}

fn directWrite(
    ptr: *anyopaque,
    object: gpu_core.direct.ObjectRef,
    bytes: []const u8,
    stream_ref: ?gpu_core.direct.ObjectRef,
) gpu_core.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr().?;
    const stream = state.objects.getPtr(stream_ref.?.id).?.stream;
    rt.driver.fromResult(
        rt.call(rt.driver.cuStreamSynchronize, .{stream.handle}),
    ) catch |err| return .{ .published = false, .failure = err, .stage = .transfer };
    const buffer = &state.objects.getPtr(object.id).?.buffer;
    buffer.copyFromHost(bytes) catch |err| return .{
        .published = true,
        .failure = err,
        .stage = .transfer,
    };
    rt.synchronize() catch |err| return .{ .published = true, .failure = err, .stage = .transfer };
    return .{ .published = true, .stage = .transfer };
}

pub const direct_vtable: gpu_core.direct.Adapter.VTable = .{
    .inspect = directInspect,
    .prepare = directPrepare,
    .launch = directLaunch,
    .fill = directFill,
    .write = directWrite,
    .complete = directComplete,
    .destroy = common.destroyLocalObject,
};

fn capabilitiesForState(state: *const State) contract.BackendCapabilities {
    if (state.runtime.constPtr()) |rt| {
        return common.buildCapabilities(
            true,
            common.smVersionFromComputeCapability(
                rt.device.compute_capability.major,
                rt.device.compute_capability.minor,
            ),
            rt.device.name(),
            rt.device.supportsTf32TensorOps(),
            rt.device.dynamicSharedMemoryLimit(),
            gpu_abi.ArtifactFormatSet.init(&.{ .cuda_ptx, .cuda_cubin }),
        );
    }
    return common.buildCapabilities(
        false,
        null,
        "",
        false,
        48 * 1024,
        gpu_abi.ArtifactFormatSet.init(&.{ .cuda_ptx, .cuda_cubin }),
    );
}

fn queryCapabilities(ptr: *anyopaque) contract.BackendError!contract.BackendCapabilities {
    const state: *State = @ptrCast(@alignCast(ptr));
    return capabilitiesForState(state);
}

fn validateLoadedArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact, loaded: contract.LoadedArtifact) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    _ = try state.getLoaded(loaded, artifact);
}

fn queryBodyResources(ptr: *anyopaque, loaded: contract.LoadedArtifact, geometry: gpu_abi.LaunchGeometry) contract.BackendError!gpu_core.body.Resources {
    const state: *State = @ptrCast(@alignCast(ptr));
    if ((state.runtime.constPtr() orelse return error.RuntimeUnavailable).resource_api == null) return error.UnsupportedOperation;
    const kernel = try state.getLoadedHandle(loaded);
    try capabilitiesForState(state).validateLaunchGeometry(geometry);
    return kernel.kernel.resources(geometry.threadgroup, geometry.dynamic_shared_memory_bytes) catch |err| return mapArtifactError(err);
}

fn loadArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact) contract.BackendError!contract.LoadedArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    state.artifact_load_failure = null;
    state.capacity_detail = null;
    state.ptx_error_log_len = 0;
    if (artifact.backend != .cuda) return error.CapabilityMismatch;
    if (!common.isLoadableArtifactFormat(artifact.format)) return error.UnsupportedArtifactFormat;
    if (artifact.entry_name.len == 0) return error.InvalidArtifact;
    if (artifact.argument_count > runtime_mod.max_kernel_args) return error.KernelArgumentLimitExceeded;

    const image = try common.artifactImage(artifact);
    if (image.len == 0) return error.InvalidArtifact;
    if (artifact.format == .cuda_cubin) _ = try cubin_format.admit(image);

    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    if (artifact.format == .cuda_ptx) try common.requireDirectPtxText(image);
    try state.ensureObjectCapacity();
    const entry_name = state.allocator.dupeSentinel(u8, artifact.entry_name, 0) catch return error.OutOfMemory;
    errdefer state.allocator.free(entry_name);

    const loaded_module = if (artifact.format == .cuda_cubin) rt.loadCubin(image) else rt.loadPtx(image);
    const module = loaded_module catch |err| {
        if (rt.load_failure) |failure| state.artifact_load_failure = .{
            .artifact_sm = failure.artifact_sm,
            .device_sm = failure.device_sm,
        };
        return mapArtifactError(err);
    };
    errdefer module.release();
    const kernel = module.getKernel(entry_name) catch |err| return mapArtifactError(err);

    const id = try state.putObject(.{ .loaded_artifact = .{
        .module = module,
        .kernel = kernel,
        .entry_name = entry_name,
        .argument_count = artifact.argument_count,
        .scalar_argument_count = artifact.scalar_argument_count,
        .interface = artifact.interface,
    } });
    return .{
        .id = id,
        .backend = .cuda,
        .format = artifact.format,
    };
}

fn allocateBuffer(ptr: *anyopaque, request: contract.BufferAllocation) contract.BackendError!contract.BufferHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (request.byte_size == 0) return error.InvalidBuffer;
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity();

    var buffer = runtime_mod.DeviceBuffer.alloc(rt, request.byte_size) catch |err| return mapAllocationError(err);
    errdefer buffer.deinit();

    const id = try state.putObject(.{ .buffer = buffer });
    return .{
        .id = id,
        .backend = .cuda,
        .byte_size = request.byte_size,
        .ownership = .backend,
    };
}

fn createStream(ptr: *anyopaque, request: contract.StreamAllocation) contract.BackendError!contract.StreamHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity();

    const stream = rt.createStreamWithOptions(.{
        .non_blocking = request.non_blocking,
    }) catch |err| return mapStreamError(err);
    errdefer rt.destroyStream(stream);

    const id = try state.putObject(.{ .stream = stream });
    return .{
        .id = id,
        .backend = .cuda,
    };
}

fn createEvent(ptr: *anyopaque, _: contract.EventAllocation) contract.BackendError!contract.EventHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity();

    const event = rt.createEvent() catch |err| return mapEventError(err);
    errdefer rt.destroyEvent(event);

    const id = try state.putObject(.{ .event = event });
    return .{
        .id = id,
        .backend = .cuda,
    };
}

fn writeBuffer(ptr: *anyopaque, request: contract.BufferWriteRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const buffer = try state.getBuffer(request.handle);
    if (request.bytes.len > buffer.bytes) return error.InvalidBuffer;
    if (request.stream) |stream_handle| {
        const stream = try state.getStream(stream_handle);
        buffer.copyFromHostOn(stream, request.bytes) catch |err| return mapStreamError(err);
        return;
    }
    buffer.copyFromHost(request.bytes) catch |err| return mapAllocationError(err);
}

fn fillBuffer(ptr: *anyopaque, request: contract.BufferFillRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const byte_size = try request.byteSize();
    const buffer = try state.getBuffer(request.handle);
    if (request.handle.byte_size != buffer.bytes) return error.InvalidBuffer;
    const stream = if (request.stream) |handle|
        try state.getStream(handle)
    else
        buffer.runtime.defaultStream() catch |err| return mapStreamError(err);
    buffer.fillWordPrefixOnStream(stream, request.pattern, byte_size) catch |err| return mapStreamError(err);
}

fn readBuffer(ptr: *anyopaque, request: contract.BufferReadRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const buffer = try state.getBuffer(request.handle);
    try request.validate(buffer.bytes);
    buffer.copyRangeToHost(request.byte_offset, request.bytes) catch |err| return mapAllocationError(err);
}

fn launch(ptr: *anyopaque, request: contract.LaunchRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (request.artifact.backend != .cuda or !common.isLoadableArtifactFormat(request.artifact.format)) {
        return error.CapabilityMismatch;
    }
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const loaded_handle = request.loaded_artifact orelse return error.InvalidArtifact;
    const loaded = try state.getLoaded(loaded_handle, request.artifact);
    const argument_count = request.buffers.len + request.scalar_arguments.len;
    if (argument_count != @as(usize, @intCast(loaded.argument_count))) {
        return error.LaunchArgumentMismatch;
    }
    std.debug.assert(argument_count <= runtime_mod.max_kernel_args);

    var args: [runtime_mod.max_kernel_args]runtime_mod.KernelArg = undefined;
    try packArguments(state, request, args[0..argument_count]);

    const stream = if (request.stream) |stream_handle|
        try state.getStream(stream_handle)
    else
        rt.defaultStream() catch |err| return mapStreamError(err);
    const signal_event = if (request.signal_event) |event_handle|
        try state.getEvent(event_handle)
    else
        null;
    for (request.wait_events) |event_handle| {
        _ = try state.getEvent(event_handle);
    }

    for (request.wait_events) |event_handle| {
        const event = try state.getEvent(event_handle);
        stream.waitEvent(event) catch |err| return mapStreamError(err);
    }

    loaded.kernel.launchOnStream(
        stream,
        request.geometry.grid,
        request.geometry.threadgroup,
        request.geometry.dynamic_shared_memory_bytes,
        args[0..argument_count],
    ) catch |err| return mapLaunchError(err);

    if (signal_event) |event| {
        event.record(stream) catch |err| return mapEventError(err);
    }
}

fn packArguments(state: *State, request: contract.LaunchRequest, output: []runtime_mod.KernelArg) contract.BackendError!void {
    return packArgumentsFromSlices(state, request.buffers, request.scalar_arguments, request.argument_order, output);
}

fn packArgumentsFromSlices(
    state: *State,
    buffers: []const contract.BufferBinding,
    scalars: []const gpu_abi.ScalarArgument,
    argument_order: ?[]const gpu_core.PhysicalArgument,
    output: []runtime_mod.KernelArg,
) contract.BackendError!void {
    const layout = try gpu_core.arguments.Layout.init(
        buffers.len,
        scalars.len,
        argument_order,
    );
    std.debug.assert(output.len == buffers.len + scalars.len);
    for (buffers, 0..) |binding, index| {
        if (binding.ownership != .backend) return error.InvalidBuffer;
        const buffer = try state.getBuffer(binding.handle);
        if (binding.byte_size > buffer.bytes or binding.handle.byte_size != buffer.bytes) {
            return error.InvalidBuffer;
        }
        output[layout.buffers[index]] = .{ .device_ptr = buffer.ptr };
    }
    for (scalars, 0..) |scalar, index| {
        output[layout.scalars[index]] = common.lowerScalarArgument(scalar);
    }
}

fn recordSequence(ptr: *anyopaque, request: contract.SequenceRecordRequest) contract.BackendError!contract.SequenceHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity();
    const graph_dispatches = state.allocator.alloc(runtime_mod.GraphDispatch, request.capacity.dispatches) catch
        return contract.refuseSequenceBytes(request, common.sequenceRequirements);
    errdefer state.allocator.free(graph_dispatches);
    const dispatch_scalar_offsets = state.allocator.alloc(u32, request.capacity.dispatches) catch
        return contract.refuseSequenceBytes(request, common.sequenceRequirements);
    errdefer state.allocator.free(dispatch_scalar_offsets);
    const dispatch_scalar_counts = state.allocator.alloc(u16, request.capacity.dispatches) catch
        return contract.refuseSequenceBytes(request, common.sequenceRequirements);
    errdefer state.allocator.free(dispatch_scalar_counts);
    const args = state.allocator.alloc(runtime_mod.KernelArg, request.capacity.arguments) catch
        return contract.refuseSequenceBytes(request, common.sequenceRequirements);
    errdefer state.allocator.free(args);
    const scalar_arg_indices = state.allocator.alloc(u32, request.capacity.arguments) catch
        return contract.refuseSequenceBytes(request, common.sequenceRequirements);
    errdefer state.allocator.free(scalar_arg_indices);
    var args_used: usize = 0;
    var scalars_used: usize = 0;
    for (request.dispatches, 0..) |dispatch, index| {
        if (request.failure) |failure| failure.* = .{
            .stage = .record,
            .dispatch_index = index,
            .dispatch_name = dispatch.name,
        };
        const launch_request = dispatch.launch;
        const loaded = state.getLoaded(launch_request.loaded_artifact orelse return error.InvalidArtifact, launch_request.artifact) catch |err| {
            if (request.failure) |failure| failure.* = .{ .stage = .record, .dispatch_index = index, .dispatch_name = dispatch.name };
            return err;
        };
        const count = launch_request.buffers.len + launch_request.scalar_arguments.len;
        if (count != loaded.argument_count) return error.LaunchArgumentMismatch;
        const dispatch_args = args[args_used..][0..count];
        const arg_base = args_used;
        args_used += count;
        try packArguments(state, launch_request, dispatch_args);
        const layout = try gpu_core.arguments.Layout.init(
            launch_request.buffers.len,
            launch_request.scalar_arguments.len,
            launch_request.argument_order,
        );
        dispatch_scalar_offsets[index] = @intCast(scalars_used);
        dispatch_scalar_counts[index] = @intCast(launch_request.scalar_arguments.len);
        for (0..launch_request.scalar_arguments.len) |si| {
            scalar_arg_indices[scalars_used + si] = @intCast(arg_base + layout.scalars[si]);
        }
        scalars_used += launch_request.scalar_arguments.len;
        graph_dispatches[index] = .{
            .kernel = loaded.kernel,
            .grid = launch_request.geometry.grid,
            .block = launch_request.geometry.threadgroup,
            .shared_mem_bytes = launch_request.geometry.dynamic_shared_memory_bytes,
            .args = dispatch_args,
        };
    }
    _ = rt.defaultStream() catch |err|
        return contract.refuseRecordReservation(request, common.sequenceRequirements, "default_stream", mapStreamError(err));
    var failed_index: ?usize = null;
    var graph = rt.recordGraph(graph_dispatches[0..request.dispatches.len], &failed_index) catch |err| {
        if (request.failure) |failure| failure.* = .{
            .stage = .record,
            .dispatch_index = failed_index,
            .dispatch_name = if (failed_index) |index| request.dispatches[index].name else null,
        };
        if (err == error.CudaNotSupported) return error.UnsupportedOperation;
        return mapLaunchError(err);
    };
    errdefer graph.deinit();
    const id = state.putObject(.{ .sequence = .{
        .allocator = state.allocator,
        .graph = graph,
        .dispatches = graph_dispatches,
        .dispatch_scalar_offsets = dispatch_scalar_offsets,
        .dispatch_scalar_counts = dispatch_scalar_counts,
        .args = args,
        .scalar_arg_indices = scalar_arg_indices,
        .dispatch_count = request.dispatches.len,
    } }) catch |err|
        return contract.refuseRecordReservation(request, common.sequenceRequirements, "object_table", err);
    return .{ .id = id, .backend = .cuda };
}

fn submitSequence(ptr: *anyopaque, request: contract.SequenceSubmitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const object = state.objects.getPtr(request.sequence.id) orelse return error.InvalidArtifact;
    const seq = switch (object.*) {
        .sequence => |*value| value,
        else => return error.InvalidArtifact,
    };
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const stream = if (request.stream) |handle| try state.getStream(handle) else rt.defaultStream() catch |err| return mapStreamError(err);
    const signal = if (request.signal_event) |handle| try state.getEvent(handle) else null;
    for (request.wait_events) |handle| {
        _ = try state.getEvent(handle);
    }
    if (request.scalar_patches.len != 0) {
        for (request.scalar_patches) |patch| {
            if (patch.dispatch_index >= seq.dispatch_count or
                patch.scalar_index >= seq.dispatch_scalar_counts[patch.dispatch_index])
            {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = patch.dispatch_index };
                return error.LaunchArgumentMismatch;
            }
            const arg_idx = seq.scalar_arg_indices[seq.dispatch_scalar_offsets[patch.dispatch_index] + patch.scalar_index];
            const replacement = common.lowerScalarArgument(patch.value);
            if (std.meta.activeTag(seq.args[arg_idx]) != std.meta.activeTag(replacement)) {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = patch.dispatch_index };
                return error.LaunchArgumentMismatch;
            }
        }
        for (request.scalar_patches) |patch| {
            const arg_idx = seq.scalar_arg_indices[seq.dispatch_scalar_offsets[patch.dispatch_index] + patch.scalar_index];
            seq.args[arg_idx] = common.lowerScalarArgument(patch.value);
        }
        seq.patched = true;
    }
    for (request.wait_events) |handle| {
        const event = try state.getEvent(handle);
        stream.waitEvent(event) catch |err| return mapStreamError(err);
    }
    if (!seq.patched) {
        seq.graph.launch(stream) catch |err| return mapLaunchError(err);
    } else {
        for (seq.dispatches[0..seq.dispatch_count], 0..) |dispatch, index| {
            dispatch.kernel.launchOnStream(
                stream,
                dispatch.grid,
                dispatch.block,
                dispatch.shared_mem_bytes,
                dispatch.args,
            ) catch |err| {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = index };
                return mapLaunchError(err);
            };
        }
    }
    if (signal) |event| event.record(stream) catch |err| return mapEventError(err);
}

fn synchronize(ptr: *anyopaque, request: contract.SyncRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    switch (request.scope) {
        .default_stream => {
            const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
            const stream = rt.defaultStream() catch |err| return mapStreamError(err);
            stream.synchronize() catch |err| return mapStreamError(err);
        },
        .device => {
            const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
            rt.synchronize() catch |err| return mapSyncError(err);
        },
        .stream => {
            const stream = try state.getStream(request.stream.?);
            stream.synchronize() catch |err| return mapStreamError(err);
        },
        .event => {
            const event = try state.getEvent(request.event.?);
            event.synchronize() catch |err| return mapEventError(err);
        },
    }
}

fn queryEvent(ptr: *anyopaque, request: contract.EventQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    const event = try state.getEvent(request.event);
    return event.query() catch |err| return mapEventError(err);
}

fn queryStream(ptr: *anyopaque, request: contract.StreamQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    const stream = try state.getStream(request.stream);
    return stream.query() catch |err| return mapStreamError(err);
}

fn recordEvent(ptr: *anyopaque, request: contract.EventRecordRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const stream = try state.getStream(request.stream);
    const event = try state.getEvent(request.event);
    event.record(stream) catch |err| return mapEventError(err);
}

fn waitEvents(ptr: *anyopaque, request: contract.StreamWaitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const stream = try state.getStream(request.stream);
    for (request.wait_events) |event_handle| {
        _ = try state.getEvent(event_handle);
    }
    for (request.wait_events) |event_handle| {
        const event = try state.getEvent(event_handle);
        stream.waitEvent(event) catch |err| return mapStreamError(err);
    }
}

fn elapsedEventNs(ptr: *anyopaque, request: contract.EventElapsedRequest) contract.BackendError!u64 {
    const state: *State = @ptrCast(@alignCast(ptr));
    const start = try state.getEvent(request.start);
    const end = try state.getEvent(request.end);
    const elapsed_ms = end.elapsedMs(start) catch |err| return mapEventError(err);
    if (!std.math.isFinite(elapsed_ms) or elapsed_ms < 0) return error.RuntimeUnavailable;
    const elapsed_ns = @as(f64, elapsed_ms) * 1_000_000.0;
    if (elapsed_ns > @as(f64, @floatFromInt(std.math.maxInt(u64)))) return error.RuntimeUnavailable;
    return @intFromFloat(@round(elapsed_ns));
}

pub const vtable = contract.BackendVTable{
    .direct_adapter = directAdapter,
    .physical_argument_order = true,
    .query_capabilities = queryCapabilities,
    .create_artifact = common.createArtifact,
    .load_artifact = loadArtifact,
    .query_body_resources = queryBodyResources,
    .validate_loaded_artifact = validateLoadedArtifact,
    .artifact_load_failure = common.artifactLoadFailure,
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
    .synchronize = synchronize,
    .query_event = queryEvent,
    .query_stream = queryStream,
    .record_event = recordEvent,
    .wait_events = waitEvents,
    .elapsed_event_ns = elapsedEventNs,
    .destroy_object = common.destroyLocalObject,
    .deinit = common.deinitHandle,
};

pub fn brokerLaunchById(self: *State, request: BrokerLaunchRequest) contract.BackendError!void {
    const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    const loaded = try self.getLoadedById(request.loaded_artifact);
    const argument_count = request.buffers.len + request.scalar_arguments.len;
    if (argument_count != @as(usize, @intCast(loaded.argument_count))) {
        return error.LaunchArgumentMismatch;
    }
    std.debug.assert(argument_count <= runtime_mod.max_kernel_args);

    var args: [runtime_mod.max_kernel_args]runtime_mod.KernelArg = undefined;
    try packArgumentsFromSlices(self, request.buffers, request.scalar_arguments, request.argument_order, args[0..argument_count]);

    const stream = if (request.stream) |stream_handle|
        try self.getStream(stream_handle)
    else
        rt.defaultStream() catch |err| return mapStreamError(err);
    const signal_event = if (request.signal_event) |event_handle|
        try self.getEvent(event_handle)
    else
        null;
    for (request.wait_events) |event_handle| {
        _ = try self.getEvent(event_handle);
    }
    for (request.wait_events) |event_handle| {
        const event = try self.getEvent(event_handle);
        stream.waitEvent(event) catch |err| return mapStreamError(err);
    }
    loaded.kernel.launchOnStream(
        stream,
        request.geometry.grid,
        request.geometry.threadgroup,
        request.geometry.dynamic_shared_memory_bytes,
        args[0..argument_count],
    ) catch |err| return mapLaunchError(err);
    if (signal_event) |event| {
        event.record(stream) catch |err| return mapEventError(err);
    }
}

pub fn brokerRecordSequenceById(
    self: *State,
    capacity: SequenceCapacity,
    dispatches: []const BrokerLaunchRequest,
    failed_index: *?usize,
) contract.BackendError!contract.SequenceHandle {
    const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    try self.ensureObjectCapacity();
    const graph_dispatches = self.allocator.alloc(runtime_mod.GraphDispatch, capacity.dispatches) catch return error.OutOfMemory;
    errdefer self.allocator.free(graph_dispatches);
    const dispatch_scalar_offsets = self.allocator.alloc(u32, capacity.dispatches) catch return error.OutOfMemory;
    errdefer self.allocator.free(dispatch_scalar_offsets);
    const dispatch_scalar_counts = self.allocator.alloc(u16, capacity.dispatches) catch return error.OutOfMemory;
    errdefer self.allocator.free(dispatch_scalar_counts);
    const args = self.allocator.alloc(runtime_mod.KernelArg, capacity.arguments) catch return error.OutOfMemory;
    errdefer self.allocator.free(args);
    const scalar_arg_indices = self.allocator.alloc(u32, capacity.arguments) catch return error.OutOfMemory;
    errdefer self.allocator.free(scalar_arg_indices);
    var args_used: usize = 0;
    var scalars_used: usize = 0;
    for (dispatches, 0..) |launch_request, index| {
        failed_index.* = index;
        const loaded = try self.getLoadedById(launch_request.loaded_artifact);
        const count = launch_request.buffers.len + launch_request.scalar_arguments.len;
        if (count != loaded.argument_count) return error.LaunchArgumentMismatch;
        const dispatch_args = args[args_used..][0..count];
        const arg_base = args_used;
        args_used += count;
        try packArgumentsFromSlices(self, launch_request.buffers, launch_request.scalar_arguments, launch_request.argument_order, dispatch_args);
        const layout = try gpu_core.arguments.Layout.init(
            launch_request.buffers.len,
            launch_request.scalar_arguments.len,
            launch_request.argument_order,
        );
        dispatch_scalar_offsets[index] = @intCast(scalars_used);
        dispatch_scalar_counts[index] = @intCast(launch_request.scalar_arguments.len);
        for (0..launch_request.scalar_arguments.len) |si| {
            scalar_arg_indices[scalars_used + si] = @intCast(arg_base + layout.scalars[si]);
        }
        scalars_used += launch_request.scalar_arguments.len;
        graph_dispatches[index] = .{
            .kernel = loaded.kernel,
            .grid = launch_request.geometry.grid,
            .block = launch_request.geometry.threadgroup,
            .shared_mem_bytes = launch_request.geometry.dynamic_shared_memory_bytes,
            .args = dispatch_args,
        };
    }
    _ = rt.defaultStream() catch |err| return mapStreamError(err);
    failed_index.* = null;
    var graph = rt.recordGraph(graph_dispatches[0..dispatches.len], failed_index) catch |err| {
        if (err == error.CudaNotSupported) return error.UnsupportedOperation;
        return mapLaunchError(err);
    };
    errdefer graph.deinit();
    const id = try self.putObject(.{ .sequence = .{
        .allocator = self.allocator,
        .graph = graph,
        .dispatches = graph_dispatches,
        .dispatch_scalar_offsets = dispatch_scalar_offsets,
        .dispatch_scalar_counts = dispatch_scalar_counts,
        .args = args,
        .scalar_arg_indices = scalar_arg_indices,
        .dispatch_count = dispatches.len,
    } });
    return .{ .id = id, .backend = .cuda };
}

pub fn brokerDirectLaunch(
    self: *State,
    kernel_id: u64,
    stream_id: u64,
    geometry: gpu_abi.LaunchGeometry,
    raw_words: []const u64,
    buffer_mask: u32,
) gpu_core.direct.Effect {
    const rt = self.runtime.ptr() orelse return .{ .published = false, .failure = error.RuntimeUnavailable, .stage = .preparation };
    const kernel_obj = self.objects.getPtr(kernel_id) orelse return .{ .published = false, .failure = error.StaleObject, .stage = .preparation };
    const loaded = switch (kernel_obj.*) {
        .loaded_artifact => |*k| k,
        else => return .{ .published = false, .failure = error.WrongObjectKind, .stage = .preparation },
    };
    const stream_obj = self.objects.getPtr(stream_id) orelse return .{ .published = false, .failure = error.StaleObject, .stage = .preparation };
    const stream = switch (stream_obj.*) {
        .stream => |s| s,
        else => return .{ .published = false, .failure = error.WrongObjectKind, .stage = .preparation },
    };
    var resolved_words: [gpu_core.direct.max_arguments]u64 = undefined;
    for (raw_words, 0..) |word, i| {
        if ((buffer_mask & (@as(u32, 1) << @as(u5, @intCast(i)))) != 0) {
            const buf_obj = self.objects.getPtr(word) orelse return .{ .published = false, .failure = error.StaleObject, .stage = .preparation };
            resolved_words[i] = switch (buf_obj.*) {
                .buffer => |b| b.ptr,
                else => return .{ .published = false, .failure = error.WrongObjectKind, .stage = .preparation },
            };
        } else {
            resolved_words[i] = word;
        }
    }
    const drv = &rt.driver;
    const shared = geometry.dynamic_shared_memory_bytes;
    if (shared > rt.device.shared_memory_per_block) {
        drv.fromResult(rt.call(drv.cuFuncSetAttribute, .{
            loaded.kernel.handle,
            .max_dynamic_shared_size_bytes,
            std.math.cast(c_int, shared) orelse return .{
                .published = false,
                .failure = error.CudaInvalidValue,
                .stage = .preparation,
            },
        })) catch |err| return .{ .published = false, .failure = err, .stage = .preparation };
    }
    var parameters: [gpu_core.direct.max_arguments]?*anyopaque = undefined;
    for (resolved_words[0..raw_words.len], 0..) |*word, index| parameters[index] = @ptrCast(word);
    drv.fromResult(rt.call(drv.cuLaunchKernel, .{
        loaded.kernel.handle,
        geometry.grid[0],
        geometry.grid[1],
        geometry.grid[2],
        geometry.threadgroup[0],
        geometry.threadgroup[1],
        geometry.threadgroup[2],
        shared,
        stream.handle,
        parameters[0..raw_words.len].ptr,
        null,
    })) catch |err| return .{ .published = true, .failure = err };
    return .{ .published = true };
}

pub fn brokerDirectFill(self: *State, buffer_id: u64, pattern: u32, stream_id: u64) gpu_core.direct.Effect {
    const rt = self.runtime.ptr() orelse return .{ .published = false, .failure = error.RuntimeUnavailable, .stage = .fill };
    const buf_obj = self.objects.getPtr(buffer_id) orelse return .{ .published = false, .failure = error.StaleObject, .stage = .fill };
    const buffer = switch (buf_obj.*) {
        .buffer => |*b| b,
        else => return .{ .published = false, .failure = error.WrongObjectKind, .stage = .fill },
    };
    const stream_obj = self.objects.getPtr(stream_id) orelse return .{ .published = false, .failure = error.StaleObject, .stage = .fill };
    const stream = switch (stream_obj.*) {
        .stream => |s| s,
        else => return .{ .published = false, .failure = error.WrongObjectKind, .stage = .fill },
    };
    rt.driver.fromResult(rt.call(rt.driver.cuMemsetD32Async, .{
        buffer.ptr, pattern, buffer.bytes / @sizeOf(u32), stream.handle,
    })) catch |err| return .{ .published = true, .failure = err, .stage = .fill };
    return .{ .published = true, .stage = .fill };
}

pub fn brokerDirectWrite(self: *State, buffer_id: u64, bytes: []const u8, stream_id: u64) gpu_core.direct.Effect {
    const rt = self.runtime.ptr() orelse return .{ .published = false, .failure = error.RuntimeUnavailable, .stage = .transfer };
    const buf_obj = self.objects.getPtr(buffer_id) orelse return .{ .published = false, .failure = error.StaleObject, .stage = .transfer };
    const buffer = switch (buf_obj.*) {
        .buffer => |*b| b,
        else => return .{ .published = false, .failure = error.WrongObjectKind, .stage = .transfer },
    };
    const stream_obj = self.objects.getPtr(stream_id) orelse return .{ .published = false, .failure = error.StaleObject, .stage = .transfer };
    const stream = switch (stream_obj.*) {
        .stream => |s| s,
        else => return .{ .published = false, .failure = error.WrongObjectKind, .stage = .transfer },
    };
    rt.driver.fromResult(rt.call(rt.driver.cuStreamSynchronize, .{stream.handle})) catch |err| return .{
        .published = false,
        .failure = err,
        .stage = .transfer,
    };
    buffer.copyFromHost(bytes) catch |err| return .{
        .published = true,
        .failure = err,
        .stage = .transfer,
    };
    rt.synchronize() catch |err| return .{
        .published = true,
        .failure = err,
        .stage = .transfer,
    };
    return .{ .published = true, .stage = .transfer };
}

pub fn brokerDirectComplete(self: *State, stream_id: u64, had_writes: bool) anyerror!void {
    const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    const stream_obj = self.objects.getPtr(stream_id) orelse return error.StaleObject;
    const stream = switch (stream_obj.*) {
        .stream => |s| s,
        else => return error.WrongObjectKind,
    };
    if (had_writes) {
        try rt.synchronize();
    } else {
        try rt.driver.fromResult(rt.call(rt.driver.cuStreamSynchronize, .{stream.handle}));
    }
}

pub fn brokerInitStaging(self: *State, bytes: []u8) contract.BackendError!void {
    if (bytes.len != common.broker_staging_total_bytes) return error.InvalidBuffer;
    const rt = self.runtime.ptr() orelse return error.RuntimeUnavailable;
    brokerDeinitStaging(self);
    rt.registerHostMemory(bytes) catch |err| {
        if (err == error.CudaNotSupported) return error.UnsupportedOperation;
        return mapAllocationError(err);
    };
    errdefer rt.unregisterHostMemory(bytes);

    var events: [common.broker_staging_slot_count]*runtime_mod.Event = undefined;
    var created: usize = 0;
    errdefer {
        for (events[0..created]) |ev| rt.destroyEvent(ev);
    }
    while (created < common.broker_staging_slot_count) : (created += 1) {
        events[created] = rt.createEvent() catch |err| return mapEventError(err);
    }
    self.broker_staging = .{
        .bytes = bytes,
        .events = events,
        .active_mask = 0,
    };
}

pub fn brokerDeinitStaging(self: *State) void {
    const staging = self.broker_staging orelse return;
    self.broker_staging = null;
    const rt = self.runtime.ptr() orelse return;
    for (staging.events, 0..) |ev, i| {
        const bit: u8 = @as(u8, 1) << @intCast(i);
        if ((staging.active_mask & bit) != 0) {
            ev.synchronize() catch {};
        }
        rt.destroyEvent(ev);
    }
    rt.unregisterHostMemory(staging.bytes);
}

pub fn brokerWriteStaged(
    self: *State,
    buffer_handle: contract.BufferHandle,
    byte_offset: usize,
    byte_len: usize,
    stream_handle: contract.StreamHandle,
    slot_index: usize,
) contract.BackendError!u8 {
    if (slot_index >= common.broker_staging_slot_count or byte_len > common.broker_staging_slot_bytes) {
        return error.InvalidBuffer;
    }
    const staging = &(self.broker_staging orelse return error.UnsupportedOperation);
    const buffer = try self.getBuffer(buffer_handle);
    const stream = try self.getStream(stream_handle);
    if (buffer_handle.byte_size != buffer.bytes or
        byte_offset > buffer.bytes or
        byte_len > buffer.bytes - byte_offset)
    {
        return error.InvalidBuffer;
    }
    const slot_offset = slot_index * common.broker_staging_slot_bytes;
    const src = staging.bytes[slot_offset..][0..byte_len];
    buffer.copyRangeFromHostOn(stream, byte_offset, src) catch |err| return mapStreamError(err);
    staging.events[slot_index].record(stream) catch |err| return mapEventError(err);
    const slot_bit: u8 = @as(u8, 1) << @intCast(slot_index);
    staging.active_mask |= slot_bit;

    var completed: u8 = 0;
    var i: usize = 0;
    while (i < common.broker_staging_slot_count) : (i += 1) {
        if (i == slot_index) continue;
        const bit: u8 = @as(u8, 1) << @intCast(i);
        if ((staging.active_mask & bit) != 0) {
            const ready = staging.events[i].query() catch false;
            if (ready) {
                staging.active_mask &= ~bit;
                completed |= bit;
            }
        }
    }
    return completed;
}

pub fn brokerWaitStagingSlot(self: *State, slot_index: usize) contract.BackendError!u8 {
    if (slot_index >= common.broker_staging_slot_count) return error.InvalidBuffer;
    const staging = &(self.broker_staging orelse return error.UnsupportedOperation);
    const slot_bit: u8 = @as(u8, 1) << @intCast(slot_index);
    if ((staging.active_mask & slot_bit) != 0) {
        staging.events[slot_index].synchronize() catch |err| return mapEventError(err);
        staging.active_mask &= ~slot_bit;
    }
    var completed: u8 = slot_bit;
    var i: usize = 0;
    while (i < common.broker_staging_slot_count) : (i += 1) {
        const bit: u8 = @as(u8, 1) << @intCast(i);
        if ((staging.active_mask & bit) != 0) {
            const ready = staging.events[i].query() catch false;
            if (ready) {
                staging.active_mask &= ~bit;
                completed |= bit;
            }
        }
    }
    return completed;
}

pub fn enumerateDriverDevices(out: []gpu_abi.DeviceDescriptor) gpu_core.enumerate.DeviceEnumeration {
    if (comptime !builtin.link_libc or !driver_mod.platformSupported()) return .{};

    var empty: [0]u8 = .{};
    var fixed = std.heap.FixedBufferAllocator.init(&empty);
    var drv = driver_mod.Driver.open(fixed.allocator()) catch return .{};
    defer drv.close();
    drv.fromResult(drv.cuInit(0)) catch return .{};

    var count: c_int = 0;
    drv.fromResult(drv.cuDeviceGetCount(&count)) catch return .{};
    if (count <= 0) return .{};

    const TotalMemFn = *const fn (*usize, driver_mod.CUdevice) callconv(.c) driver_mod.CUresult;
    const total_mem_fn = drv.lib.lookup(TotalMemFn, "cuDeviceTotalMem_v2") orelse
        drv.lib.lookup(TotalMemFn, "cuDeviceTotalMem");

    const integrated_attr: driver_mod.CUdevice_attribute = @fromBackingInt(@intCast(18));
    const total_count: usize = @intCast(count);
    var result: gpu_core.enumerate.DeviceEnumeration = .{};
    for (0..total_count) |idx| {
        var dev_handle: driver_mod.CUdevice = 0;
        drv.fromResult(drv.cuDeviceGet(&dev_handle, @intCast(idx))) catch continue;

        var name_buf: [256]u8 = @splat(0);
        const device_name = if (drv.cuDeviceGetName(&name_buf, @intCast(name_buf.len), dev_handle) == .success) blk: {
            const len = std.mem.indexOfScalar(u8, &name_buf, 0) orelse name_buf.len;
            break :blk if (len != 0) gpu_abi.DeviceName.initSanitized(name_buf[0..len]) else gpu_abi.DeviceName.init("cuda");
        } else gpu_abi.DeviceName.init("cuda");

        var major: c_int = 0;
        var minor: c_int = 0;
        drv.fromResult(drv.cuDeviceGetAttribute(&major, .compute_capability_major, dev_handle)) catch continue;
        drv.fromResult(drv.cuDeviceGetAttribute(&minor, .compute_capability_minor, dev_handle)) catch continue;
        const sm = common.smVersionFromComputeCapability(major, minor) orelse gpu_abi.default_cuda_sm;

        var shared_mem: c_int = 48 * 1024;
        if (drv.cuDeviceGetAttribute(&shared_mem, .max_shared_memory_per_block, dev_handle) != .success or shared_mem <= 0) {
            shared_mem = 48 * 1024;
        }
        var shared_mem_optin: c_int = shared_mem;
        if (drv.cuDeviceGetAttribute(&shared_mem_optin, .max_shared_memory_per_block_optin, dev_handle) != .success or shared_mem_optin <= 0) {
            shared_mem_optin = shared_mem;
        }
        const shared_bytes: u32 = @max(@as(u32, @intCast(shared_mem)), @as(u32, @intCast(shared_mem_optin)));

        var integrated: c_int = 0;
        const memory_kind: gpu_abi.DeviceMemoryKind = if (drv.cuDeviceGetAttribute(&integrated, integrated_attr, dev_handle) == .success and integrated != 0)
            .unified
        else
            .discrete;

        var total_bytes: u64 = 0;
        if (total_mem_fn) |query_total| {
            var bytes_usize: usize = 0;
            if (query_total(&bytes_usize, dev_handle) == .success) {
                total_bytes = bytes_usize;
            }
        }

        if (result.written < out.len) {
            out[result.written] = .{
                .backend_kind = .cuda,
                .ordinal = @intCast(idx),
                .target_profile = common.targetProfileForDevice(sm, major >= 8, shared_bytes),
                .memory_kind = memory_kind,
                .total_memory_bytes = total_bytes,
                .available_memory_bytes = null,
                .direct_submission = false,
                .device_name = device_name,
            };
            result.written += 1;
        }
        result.total += 1;
    }

    return result;
}

pub fn mapRuntimeInitError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.CudaOutOfMemory => error.OutOfMemory,
        error.CudaDriverNotFound,
        error.CudaSymbolMissing,
        error.CudaNotInitialized,
        error.CudaDeinitialized,
        error.CudaNoDevice,
        error.CudaInvalidDevice,
        error.CudaInvalidContext,
        error.CudaNotSupported,
        error.CudaSharedObjectSymbolNotFound,
        error.CudaSharedObjectInitFailed,
        => error.RuntimeUnavailable,
        else => error.RuntimeUnavailable,
    };
}

fn mapArtifactError(err: runtime_mod.CubinLoadError) contract.BackendError {
    return switch (err) {
        error.ArtifactArchitectureMismatch => error.ArtifactArchitectureMismatch,
        error.InvalidArtifact => error.InvalidArtifact,
        error.CudaOutOfMemory => error.OutOfMemory,
        error.CudaInvalidPtx,
        error.CudaUnsupportedPtxVersion,
        error.CudaJitCompilerNotFound,
        error.CudaInvalidImage,
        error.CudaNoBinaryForGpu,
        error.CudaInvalidValue,
        error.CudaInvalidHandle,
        => error.InvalidArtifact,
        error.CudaDriverNotFound,
        error.CudaSymbolMissing,
        error.CudaNotInitialized,
        error.CudaDeinitialized,
        error.CudaNoDevice,
        error.CudaInvalidDevice,
        error.CudaInvalidContext,
        error.CudaNotSupported,
        error.CudaSharedObjectSymbolNotFound,
        error.CudaSharedObjectInitFailed,
        => error.RuntimeUnavailable,
        error.CudaIllegalAddress => error.DeviceLost,
        else => error.LaunchFailed,
    };
}

fn mapAllocationError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.CudaOutOfMemory => error.OutOfMemory,
        error.CudaInvalidValue, error.CudaInvalidHandle => error.InvalidBuffer,
        error.CudaIllegalAddress => error.DeviceLost,
        error.CudaDriverNotFound,
        error.CudaSymbolMissing,
        error.CudaNotInitialized,
        error.CudaDeinitialized,
        error.CudaNoDevice,
        error.CudaInvalidDevice,
        error.CudaInvalidContext,
        => error.RuntimeUnavailable,
        else => error.LaunchFailed,
    };
}

fn mapLaunchError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.CudaOutOfMemory => error.OutOfMemory,
        error.CudaInvalidValue, error.CudaLaunchOutOfResources => error.LaunchArgumentMismatch,
        error.CudaIllegalAddress => error.DeviceLost,
        error.CudaLaunchFailed,
        error.CudaLaunchTimeout,
        error.CudaLaunchIncompatibleTexturing,
        error.CudaStreamPoisoned,
        => error.LaunchFailed,
        error.CudaDriverNotFound,
        error.CudaSymbolMissing,
        error.CudaNotInitialized,
        error.CudaDeinitialized,
        error.CudaNoDevice,
        error.CudaInvalidDevice,
        error.CudaInvalidContext,
        => error.RuntimeUnavailable,
        else => error.LaunchFailed,
    };
}

fn mapStreamError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.CudaOutOfMemory => error.OutOfMemory,
        error.CudaInvalidValue, error.CudaInvalidHandle => error.InvalidStream,
        error.CudaIllegalAddress => error.DeviceLost,
        error.CudaLaunchFailed,
        error.CudaLaunchTimeout,
        error.CudaLaunchIncompatibleTexturing,
        error.CudaStreamPoisoned,
        => error.LaunchFailed,
        error.CudaDriverNotFound,
        error.CudaSymbolMissing,
        error.CudaNotInitialized,
        error.CudaDeinitialized,
        error.CudaNoDevice,
        error.CudaInvalidDevice,
        error.CudaInvalidContext,
        => error.RuntimeUnavailable,
        else => error.RuntimeUnavailable,
    };
}

fn mapEventError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.CudaOutOfMemory => error.OutOfMemory,
        error.CudaInvalidValue, error.CudaInvalidHandle => error.InvalidEvent,
        error.CudaIllegalAddress => error.DeviceLost,
        error.CudaLaunchFailed,
        error.CudaLaunchTimeout,
        error.CudaLaunchIncompatibleTexturing,
        error.CudaStreamPoisoned,
        => error.LaunchFailed,
        error.CudaDriverNotFound,
        error.CudaSymbolMissing,
        error.CudaNotInitialized,
        error.CudaDeinitialized,
        error.CudaNoDevice,
        error.CudaInvalidDevice,
        error.CudaInvalidContext,
        => error.RuntimeUnavailable,
        else => error.RuntimeUnavailable,
    };
}

fn mapSyncError(err: runtime_mod.Error) contract.BackendError {
    return switch (err) {
        error.CudaOutOfMemory => error.OutOfMemory,
        error.CudaIllegalAddress => error.DeviceLost,
        error.CudaLaunchFailed,
        error.CudaLaunchTimeout,
        error.CudaLaunchIncompatibleTexturing,
        error.CudaStreamPoisoned,
        => error.LaunchFailed,
        error.CudaDriverNotFound,
        error.CudaSymbolMissing,
        error.CudaNotInitialized,
        error.CudaDeinitialized,
        error.CudaNoDevice,
        error.CudaInvalidDevice,
        error.CudaInvalidContext,
        => error.RuntimeUnavailable,
        else => error.RuntimeUnavailable,
    };
}
