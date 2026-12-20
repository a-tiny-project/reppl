const std = @import("std");
const gpu_abi = @import("gpu_abi");
const build_options = @import("build_options");
const sys = @import("sys");

const contract = @import("gpu_core").contract;
const agx_cache = @import("gpu_cache").agx_cache;
const common = @import("common.zig");

const runtime_mod = common.runtime_mod;
const direct_mod = common.direct_mod;
const iosurface = common.iosurface;
const Allocator = common.Allocator;
const DirectAgxCache = common.DirectAgxCache;
const DirectAgxPolicy = common.DirectAgxPolicy;
const DirectAgxCompilerOptions = common.DirectAgxCompilerOptions;
const DirectEventRecord = common.DirectEventRecord;
const BinaryArchiveStats = common.BinaryArchiveStats;
const PipelinedFrameRequest = common.PipelinedFrameRequest;
const PipelinedFrameResult = common.PipelinedFrameResult;
const State = common.State;

pub fn initDirectAgxCache(
    allocator: Allocator,
    policy: DirectAgxPolicy,
    limits: agx_cache.Limits,
    compiler_opts: DirectAgxCompilerOptions,
) contract.BackendError!DirectAgxCache {
    return switch (policy) {
        .disabled => .disabled,
        .borrowed => |cache| .{ .borrowed = cache },
        .auto, .required => blk: {
            var probed_identity_buf: [agx_cache.compiler.max_identity_bytes]u8 = undefined;
            const identity_override = compiler_opts.compiler_identity_override orelse
                common.resolveAgxDriverIdentity(&probed_identity_buf);
            const cache = allocator.create(agx_cache.Cache) catch return error.OutOfMemory;
            errdefer allocator.destroy(cache);
            cache.* = agx_cache.Cache.init(allocator, .{
                .limits = limits,
                .cache_dir = compiler_opts.cache_dir,
                .corrupt_disk_policy = compiler_opts.corrupt_disk_policy,
                .backend = compiler_opts.backend,
                .helper_path_override = compiler_opts.helper_path_override orelse
                    (if (build_options.agx_compile_path.len != 0) build_options.agx_compile_path else null),
                .compiler_identity_override = identity_override,
                .custom_compiler = compiler_opts.custom_compiler,
            }) catch |err| switch (err) {
                error.CompilerUnavailable => {
                    allocator.destroy(cache);
                    if (policy == .required) return error.RuntimeUnavailable;
                    break :blk .unavailable;
                },
                error.OutOfMemory => return error.OutOfMemory,
                else => return error.RuntimeUnavailable,
            };
            break :blk .{ .owned = cache };
        },
    };
}

fn queryCapabilities(ptr: *anyopaque) contract.BackendError!contract.BackendCapabilities {
    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr() orelse return error.CapabilityMismatch;
    var caps = common.staticCapabilities(true);
    caps.identity.name = direct.deviceName();
    caps.metal_family = .g16x;
    caps.artifact_formats.insert(.metal_agx);
    caps.runtime.stream_writes = true;
    caps.textures.supported = false;
    caps.raster.supported = false;
    caps.surfaces.supported = false;
    caps.memory.max_storage_binding_bytes = std.math.maxInt(usize);
    return caps;
}

fn loadArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact) contract.BackendError!contract.LoadedArtifact {
    if (artifact.backend != .metal) return error.CapabilityMismatch;
    if (artifact.entry_name.len == 0) return error.InvalidArtifact;
    if (!common.isLoadableArtifactFormat(artifact.format)) return error.UnsupportedArtifactFormat;
    if (artifact.argument_count > runtime_mod.max_kernel_arguments) return error.KernelArgumentLimitExceeded;

    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr().?;
    try state.ensureObjectCapacity(1);
    state.agx_error_log_len = 0;
    const archive_bytes: []const u8 = switch (artifact.format) {
        .metal_agx => switch (artifact.payload) {
            .bytes => |bytes| if (bytes.len == 0) return error.InvalidArtifact else bytes,
            else => return error.InvalidArtifact,
        },
        .metal_metallib => switch (artifact.payload) {
            .bytes => |bytes| blk: {
                if (bytes.len == 0) return error.InvalidArtifact;
                if (@import("gpu_driver").agx.findKernel(bytes, artifact.entry_name)) |_| {
                    break :blk bytes;
                } else |_| {}
                const cache = state.agx_cache.ptr() orelse return error.RuntimeUnavailable;
                if (state.agx_scratch.len == 0) {
                    state.capacity_detail = .{
                        .class = .agx_scratch_bytes,
                        .limit = 0,
                        .used = 0,
                        .requested = 1,
                    };
                    return error.CapacityExceeded;
                }
                var err_len: usize = 0;
                const res = cache.getOrCompileInto(.{
                    .source = bytes,
                    .source_kind = .metallib,
                    .entry_names = &.{artifact.entry_name},
                }, state.agx_scratch, &state.agx_error_log_buf, &err_len) catch |err| {
                    state.agx_error_log_len = err_len;
                    return mapAgxCacheError(state, err);
                };
                state.agx_error_log_len = err_len;
                break :blk res.archive;
            },
            else => return error.InvalidArtifact,
        },
        .metal_msl => switch (artifact.payload) {
            .text => |source| blk: {
                if (source.len == 0) return error.InvalidArtifact;
                const cache = state.agx_cache.ptr() orelse return error.RuntimeUnavailable;
                if (state.agx_scratch.len == 0) {
                    state.capacity_detail = .{
                        .class = .agx_scratch_bytes,
                        .limit = 0,
                        .used = 0,
                        .requested = 1,
                    };
                    return error.CapacityExceeded;
                }
                var err_len: usize = 0;
                const res = cache.getOrCompileInto(.{
                    .source = source,
                    .source_kind = .msl,
                    .entry_names = &.{artifact.entry_name},
                }, state.agx_scratch, &state.agx_error_log_buf, &err_len) catch |err| {
                    state.agx_error_log_len = err_len;
                    return mapAgxCacheError(state, err);
                };
                state.agx_error_log_len = err_len;
                break :blk res.archive;
            },
            else => return error.InvalidArtifact,
        },
        else => unreachable,
    };
    const kernel = direct.loadArchive(archive_bytes, artifact.entry_name, artifact.argument_count) catch |err| {
        state.recordDirectCapacityFailure(direct);
        return mapDirectError(err);
    };
    errdefer direct.unloadKernel(kernel);
    const id = try state.putObject(.{ .direct_loaded_artifact = .{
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
    const direct = state.runtime.directPtr().?;
    try state.ensureObjectCapacity(1);
    const buffer = direct.allocBuffer(request.byte_size) catch |err| {
        state.recordDirectCapacityFailure(direct);
        return mapDirectError(err);
    };
    errdefer direct.destroyBuffer(buffer);
    const id = try state.putObject(.{ .direct_buffer = buffer });
    return .{
        .id = id,
        .backend = .metal,
        .byte_size = request.byte_size,
        .ownership = .backend,
    };
}

fn createStream(ptr: *anyopaque, _: contract.StreamAllocation) contract.BackendError!contract.StreamHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr().?;
    try state.ensureObjectCapacity(1);
    const stream = direct.createStream() catch |err| {
        state.recordDirectCapacityFailure(direct);
        return mapDirectError(err);
    };
    errdefer direct.destroyStream(stream);
    const id = try state.putObject(.{ .direct_stream = stream });
    return .{
        .id = id,
        .backend = .metal,
    };
}

fn createEvent(ptr: *anyopaque, _: contract.EventAllocation) contract.BackendError!contract.EventHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr().?;
    try state.ensureObjectCapacity(1);
    const event = direct.createEvent() catch |err| {
        state.recordDirectCapacityFailure(direct);
        return mapDirectError(err);
    };
    errdefer direct.destroyEvent(event);
    const id = try state.putObject(.{ .direct_event = .{ .native = event } });
    return .{
        .id = id,
        .backend = .metal,
    };
}

fn writeBuffer(ptr: *anyopaque, request: contract.BufferWriteRequest) contract.BackendError!void {
    if (request.handle.backend != .metal) return error.InvalidBuffer;
    const state: *State = @ptrCast(@alignCast(ptr));
    const buffer = try state.getDirectBuffer(request.handle);
    if (request.bytes.len > buffer.byte_size) return error.InvalidBuffer;
    if (request.stream) |stream_handle| {
        const stream = try state.getDirectStream(stream_handle);
        stream.synchronize() catch |err| return mapDirectError(err);
    }
    buffer.write(request.bytes) catch |err| return mapDirectError(err);
}

fn fillBuffer(ptr: *anyopaque, request: contract.BufferFillRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const byte_size = try request.byteSize();
    const bytes = try mapBuffer(state, request.handle);
    try synchronize(ptr, if (request.stream) |s| .{ .scope = .stream, .stream = s } else .{ .scope = .default_stream });
    @memset(std.mem.bytesAsSlice(u32, bytes[0..byte_size]), request.pattern);
}

fn readBuffer(ptr: *anyopaque, request: contract.BufferReadRequest) contract.BackendError!void {
    if (request.byte_offset != 0) return error.UnsupportedOperation;
    if (request.handle.backend != .metal) return error.InvalidBuffer;
    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr().?;
    const buffer = try state.getDirectBuffer(request.handle);
    if (request.bytes.len < buffer.byte_size) return error.ReadBufferDestinationTooSmall;
    if (request.bytes.len > buffer.byte_size) return error.InvalidBuffer;
    direct.synchronize() catch |err| return mapDirectError(err);
    buffer.read(request.bytes) catch |err| return mapDirectError(err);
}

fn launch(ptr: *anyopaque, request: contract.LaunchRequest) contract.BackendError!void {
    if (request.artifact.backend != .metal) return error.CapabilityMismatch;
    if (!common.isLoadableArtifactFormat(request.artifact.format)) return error.UnsupportedArtifactFormat;

    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr().?;
    const loaded_handle = request.loaded_artifact orelse return error.InvalidArtifact;
    const loaded = try state.getDirectLoaded(loaded_handle);
    const argument_count = request.buffers.len + request.scalar_arguments.len;
    if (argument_count != @as(usize, @intCast(loaded.argument_count))) {
        return error.LaunchArgumentMismatch;
    }
    std.debug.assert(argument_count <= runtime_mod.max_kernel_arguments);

    var buffers: [runtime_mod.max_kernel_arguments]*direct_mod.DirectBuffer = undefined;
    for (request.buffers, 0..) |binding, i| {
        if (binding.handle.backend != .metal or binding.ownership != .backend) {
            return error.InvalidBuffer;
        }
        const buffer = try state.getDirectBuffer(binding.handle);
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
        try state.getDirectStream(stream_handle)
    else
        null;
    if (request.wait_events.len > runtime_mod.max_wait_events) return error.LaunchArgumentMismatch;
    var wait_events: [runtime_mod.max_wait_events]*direct_mod.DirectEvent = undefined;
    for (request.wait_events, 0..) |event_handle, i| {
        const event = try state.getDirectEvent(event_handle);
        if (!event.recorded) return error.InvalidEvent;
        wait_events[i] = event.native;
    }
    const signal_event = if (request.signal_event) |event_handle|
        try state.getDirectEvent(event_handle)
    else
        null;

    direct.launch(
        loaded,
        buffers[0..request.buffers.len],
        scalars[0..request.scalar_arguments.len],
        stream,
        wait_events[0..request.wait_events.len],
        if (signal_event) |ev| ev.native else null,
        request.geometry.grid,
        request.geometry.threadgroup,
    ) catch |err| return mapDirectError(err);
    if (signal_event) |ev| ev.recorded = true;
}

fn recordSequence(ptr: *anyopaque, request: contract.SequenceRecordRequest) contract.BackendError!contract.SequenceHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr().?;
    try state.ensureObjectCapacity(1);
    if (request.dispatches.len == 0) {
        return contract.refuseRecordReservation(request, common.sequenceRequirements, "sequence_dispatches", error.CapacityExceeded);
    }
    var total_buffers: usize = 0;
    var total_scalars: usize = 0;
    for (request.dispatches, 0..) |dispatch, index| {
        if (request.failure) |failure| failure.* = .{ .stage = .record, .dispatch_index = index, .dispatch_name = dispatch.name };
        const launch_request = dispatch.launch;
        const kernel = try state.getDirectLoaded(launch_request.loaded_artifact orelse return error.InvalidArtifact);
        const count = launch_request.buffers.len + launch_request.scalar_arguments.len;
        if (count != kernel.argument_count) return error.LaunchArgumentMismatch;
        if (count > runtime_mod.max_kernel_arguments) return error.KernelArgumentLimitExceeded;
        for (launch_request.geometry.grid) |d| if (d == 0) return error.LaunchArgumentMismatch;
        for (launch_request.geometry.threadgroup) |d| if (d == 0) return error.LaunchArgumentMismatch;
        for (launch_request.buffers) |binding| {
            if (binding.ownership != .backend) return error.InvalidBuffer;
            const buffer = try state.getDirectBuffer(binding.handle);
            if (binding.byte_size > buffer.byte_size or binding.handle.byte_size != buffer.byte_size) return error.InvalidBuffer;
        }
        total_buffers = std.math.add(usize, total_buffers, launch_request.buffers.len) catch return error.Overflow;
        total_scalars = std.math.add(usize, total_scalars, launch_request.scalar_arguments.len) catch return error.Overflow;
    }
    const reservation = direct.reserveSequence(request.dispatches.len, total_buffers, total_scalars) catch |err| {
        state.recordDirectCapacityFailure(direct);
        return contract.refuseRecordReservation(request, common.sequenceRequirements, "state_reservation", mapDirectError(err));
    };
    var committed = false;
    errdefer if (!committed) direct.cancelSequenceReservation(reservation);

    var b_cur = reservation.buffers_offset;
    var s_cur = reservation.scalars_offset;
    for (request.dispatches, 0..) |dispatch, index| {
        const launch_request = dispatch.launch;
        const kernel = state.getDirectLoaded(launch_request.loaded_artifact.?) catch unreachable;
        for (launch_request.buffers, 0..) |binding, bi| {
            direct.seq_buffers[b_cur + bi] = state.getDirectBuffer(binding.handle) catch unreachable;
        }
        for (launch_request.scalar_arguments, 0..) |scalar, si| {
            direct.seq_scalars[s_cur + si] = common.lowerScalarArgument(scalar);
        }
        direct.seq_dispatches[reservation.dispatches_offset + index] = .{
            .kernel = kernel,
            .buffers_offset = b_cur,
            .buffers_len = launch_request.buffers.len,
            .scalars_offset = s_cur,
            .scalars_len = launch_request.scalar_arguments.len,
            .grid = launch_request.geometry.grid,
            .threadgroup = launch_request.geometry.threadgroup,
        };
        b_cur += launch_request.buffers.len;
        s_cur += launch_request.scalar_arguments.len;
    }
    const seq = direct.commitSequenceReservation(reservation);
    committed = true;
    errdefer direct.destroySequence(seq);
    const id = state.putObject(.{ .direct_sequence = seq }) catch |err|
        return contract.refuseRecordReservation(request, common.sequenceRequirements, "object_table", err);
    return .{ .id = id, .backend = .metal };
}

fn submitSequence(ptr: *anyopaque, request: contract.SequenceSubmitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr().?;
    const object = state.objects.getPtr(request.sequence.id) orelse return error.InvalidArtifact;
    const seq = switch (object.*) {
        .direct_sequence => |value| value,
        else => return error.InvalidArtifact,
    };
    if (request.wait_events.len > runtime_mod.max_wait_events) return error.LaunchArgumentMismatch;
    var waits: [runtime_mod.max_wait_events]*direct_mod.DirectEvent = undefined;
    for (request.wait_events, 0..) |handle, index| {
        const event = try state.getDirectEvent(handle);
        if (!event.recorded) return error.InvalidEvent;
        waits[index] = event.native;
    }
    const stream = if (request.stream) |handle| try state.getDirectStream(handle) else null;
    const signal = if (request.signal_event) |handle| try state.getDirectEvent(handle) else null;
    var failed_index: ?usize = null;
    direct.submitSequence(
        seq,
        stream,
        waits[0..request.wait_events.len],
        if (signal) |ev| ev.native else null,
        request.scalar_patches,
        &failed_index,
    ) catch |err| {
        if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = failed_index };
        return mapDirectError(err);
    };
    if (signal) |ev| ev.recorded = true;
}

fn synchronize(ptr: *anyopaque, request: contract.SyncRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const direct = state.runtime.directPtr().?;
    switch (request.scope) {
        .default_stream => {
            direct.defaultStream().synchronize() catch |err| return mapDirectError(err);
        },
        .device => {
            direct.synchronize() catch |err| return mapDirectError(err);
        },
        .stream => {
            const stream = try state.getDirectStream(request.stream.?);
            stream.synchronize() catch |err| return mapDirectError(err);
        },
        .event => {
            const event = try state.getDirectEvent(request.event.?);
            if (!event.recorded) return error.InvalidEvent;
            event.native.synchronize() catch |err| return mapDirectError(err);
        },
    }
}

fn queryStream(ptr: *anyopaque, request: contract.StreamQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    const stream = try state.getDirectStream(request.stream);
    return stream.query() catch |err| return mapDirectError(err);
}

fn queryEvent(ptr: *anyopaque, request: contract.EventQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    const event = try state.getDirectEvent(request.event);
    if (!event.recorded) return false;
    return event.native.query() catch |err| return mapDirectError(err);
}

fn recordEvent(ptr: *anyopaque, request: contract.EventRecordRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const stream = try state.getDirectStream(request.stream);
    const event = try state.getDirectEvent(request.event);
    event.native.record(stream) catch |err| return mapDirectError(err);
    event.recorded = true;
}

fn refuseLoadRenderArtifact(_: *anyopaque, artifact: *const contract.RenderArtifact) contract.BackendError!contract.LoadedRenderArtifact {
    if (artifact.backend != .metal) return error.CapabilityMismatch;
    switch (artifact.format) {
        .metal_msl => switch (artifact.payload) {
            .text => {},
            else => return error.InvalidRenderArtifact,
        },
        .metal_metallib => switch (artifact.payload) {
            .bytes => {},
            else => return error.InvalidRenderArtifact,
        },
        else => return error.UnsupportedArtifactFormat,
    }
    return error.CapabilityMismatch;
}

fn refuseAllocateTexture(_: *anyopaque, _: contract.TextureAllocation) contract.BackendError!contract.TextureHandle {
    return error.CapabilityMismatch;
}

fn refuseCreateSurface(_: *anyopaque, _: contract.SurfaceCreationRequest) contract.BackendError!contract.SurfaceHandle {
    return error.CapabilityMismatch;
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
    .load_render_artifact = refuseLoadRenderArtifact,
    .allocate_texture = refuseAllocateTexture,
    .create_surface = refuseCreateSurface,
    .synchronize = synchronize,
    .query_event = queryEvent,
    .query_stream = queryStream,
    .record_event = recordEvent,
    .destroy_object = common.destroyObject,
    .deinit = common.deinitHandle,
};

pub fn importIOSurface(self: *State, surface: iosurface.Surface) contract.BackendError!contract.BufferHandle {
    const direct = self.runtime.directPtr() orelse return error.UnsupportedOperation;
    try self.ensureObjectCapacity(1);
    const buffer = direct.importIOSurface(surface) catch |err| {
        self.recordDirectCapacityFailure(direct);
        return mapDirectError(err);
    };
    errdefer direct.destroyBuffer(buffer);
    const id = try self.putObject(.{ .direct_buffer = buffer });
    return .{
        .id = id,
        .backend = .metal,
        .byte_size = buffer.byte_size,
        .ownership = .backend,
    };
}

pub fn loadAgxArchive(
    self: *State,
    archive_bytes: []const u8,
    entry_name: []const u8,
    argument_count: u32,
) contract.BackendError!contract.LoadedArtifact {
    const direct = self.runtime.directPtr() orelse return error.UnsupportedOperation;
    if (archive_bytes.len == 0 or entry_name.len == 0) return error.InvalidArtifact;
    if (argument_count > runtime_mod.max_kernel_arguments) return error.KernelArgumentLimitExceeded;
    try self.ensureObjectCapacity(1);
    const kernel = direct.loadArchive(archive_bytes, entry_name, argument_count) catch |err| {
        self.recordDirectCapacityFailure(direct);
        return mapDirectError(err);
    };
    errdefer direct.unloadKernel(kernel);
    const id = try self.putObject(.{ .direct_loaded_artifact = .{
        .kernel = kernel,
        .format = .metal_agx,
    } });
    return .{
        .id = id,
        .backend = .metal,
        .format = .metal_agx,
    };
}

pub fn deviceName(self: *State, buffer: []u8) []const u8 {
    const direct = self.runtime.directPtr() orelse return "";
    const bytes = direct.deviceName();
    const length = @min(bytes.len, buffer.len);
    @memcpy(buffer[0..length], bytes[0..length]);
    return buffer[0..length];
}

pub fn compileLog(self: *State) []const u8 {
    return self.agx_error_log_buf[0..self.agx_error_log_len];
}

pub fn binaryArchiveStats(self: *State) BinaryArchiveStats {
    const cache = self.agx_cache.ptr() orelse return .{};
    const st = cache.stats();
    const stores = if (cache.disk_enabled) st.compiles -| st.disk_write_failures else 0;
    return .{
        .hits = st.memory_hits + st.disk_hits,
        .misses = st.compiles,
        .stores = stores,
        .corrupt_fallbacks = st.corrupt_disk_entries,
    };
}

pub fn setBinaryArchiveCacheDir(self: *State, dir: ?[]const u8) contract.BackendError!void {
    const spec: agx_cache.CacheDir = if (dir) |path| .{ .path = path } else .disabled;
    if (self.agx_cache.ptr()) |cache| {
        cache.setCacheDir(spec) catch return error.InvalidArtifact;
        self.agx_compiler_opts.cache_dir = spec;
        return;
    }
    return error.RuntimeUnavailable;
}

pub fn mapBuffer(self: *State, handle_arg: contract.BufferHandle) contract.BackendError![]u8 {
    const buffer = try self.getDirectBuffer(handle_arg);
    if (handle_arg.byte_size != buffer.byte_size) return error.InvalidBuffer;
    return buffer.mappedSlice();
}

pub fn copyBuffer(
    self: *State,
    src: contract.BufferHandle,
    src_offset: u64,
    dst: contract.BufferHandle,
    dst_offset: u64,
    byte_size: u64,
) contract.BackendError!void {
    const direct = self.runtime.directPtr() orelse return error.CapabilityMismatch;
    const src_buf = try self.getDirectBuffer(src);
    const dst_buf = try self.getDirectBuffer(dst);
    if (src.byte_size != src_buf.byte_size or dst.byte_size != dst_buf.byte_size) return error.InvalidBuffer;
    direct.copyBuffer(src_buf, src_offset, dst_buf, dst_offset, byte_size) catch |err| return mapDirectError(err);
}

pub fn submitPipelinedFrame(
    self: *State,
    req: PipelinedFrameRequest,
) contract.BackendError!PipelinedFrameResult {
    const direct = self.runtime.directPtr() orelse return error.CapabilityMismatch;
    if (req.present != null) return error.CapabilityMismatch;
    if (req.fb_stride == 0) return error.InvalidBuffer;
    const fb_buffer = try self.getDirectBuffer(req.fb);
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

    var wait_storage: [common.max_wait_events]*direct_mod.DirectEvent = undefined;
    var wait_count: usize = 0;
    for (req.wait_events) |event_handle| {
        if (wait_count >= common.max_wait_events) return error.LaunchArgumentMismatch;
        const event = try self.getDirectEvent(event_handle);
        if (!event.recorded) return error.InvalidEvent;
        wait_storage[wait_count] = event.native;
        wait_count += 1;
    }

    const total_req_launches = @as(usize, @intFromBool(req.launch != null)) + req.launches.len;
    if (total_req_launches > common.max_pipelined_launches) return error.LaunchArgumentMismatch;

    var signal_records: [common.max_pipelined_signals]*DirectEventRecord = undefined;
    var signal_native: [common.max_pipelined_signals]*direct_mod.DirectEvent = undefined;
    var signal_count: usize = 0;
    if (req.signal_event) |event_handle| {
        const event = try self.getDirectEvent(event_handle);
        signal_records[signal_count] = event;
        signal_native[signal_count] = event.native;
        signal_count += 1;
    }
    for (req.signal_events) |event_handle| {
        if (signal_count >= common.max_pipelined_signals) return error.LaunchArgumentMismatch;
        const event = try self.getDirectEvent(event_handle);
        var dup = false;
        for (signal_records[0..signal_count]) |held| {
            if (held == event) {
                dup = true;
                break;
            }
        }
        if (!dup) {
            signal_records[signal_count] = event;
            signal_native[signal_count] = event.native;
            signal_count += 1;
        }
    }

    var buf_storage: [common.max_pipelined_launches][runtime_mod.max_kernel_arguments]*direct_mod.DirectBuffer = undefined;
    var sc_storage: [common.max_pipelined_launches][runtime_mod.max_kernel_arguments]runtime_mod.ScalarArgument = undefined;
    var entries: [common.max_pipelined_launches]direct_mod.SequenceDispatchInput = undefined;
    var launch_count: usize = 0;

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
            const loaded = try self.getDirectLoaded(launch_req.loaded_artifact orelse return error.InvalidArtifact);
            const argument_count = launch_req.buffers.len + launch_req.scalar_arguments.len;
            if (argument_count != @as(usize, @intCast(loaded.argument_count))) return error.LaunchArgumentMismatch;
            if (argument_count > runtime_mod.max_kernel_arguments) return error.KernelArgumentLimitExceeded;
            for (launch_req.geometry.grid) |dim| if (dim == 0) return error.LaunchArgumentMismatch;
            for (launch_req.geometry.threadgroup) |dim| if (dim == 0) return error.LaunchArgumentMismatch;
            for (launch_req.buffers, 0..) |binding, i| {
                if (binding.handle.backend != .metal or binding.ownership != .backend) return error.InvalidBuffer;
                const buffer = try self.getDirectBuffer(binding.handle);
                if (binding.byte_size == 0 or binding.byte_size > buffer.byte_size or binding.handle.byte_size != buffer.byte_size) {
                    return error.InvalidBuffer;
                }
                buf_storage[launch_count][i] = buffer;
            }
            for (launch_req.scalar_arguments, 0..) |arg, i| {
                sc_storage[launch_count][i] = common.lowerScalarArgument(arg);
            }
            for (launch_req.wait_events) |event_handle| {
                if (wait_count >= common.max_wait_events) return error.LaunchArgumentMismatch;
                const event = try self.getDirectEvent(event_handle);
                if (!event.recorded) return error.InvalidEvent;
                wait_storage[wait_count] = event.native;
                wait_count += 1;
            }
            if (req.signal_event == null and req.signal_events.len == 0) {
                if (launch_req.signal_event) |event_handle| {
                    if (signal_count >= common.max_pipelined_signals) return error.LaunchArgumentMismatch;
                    const event = try self.getDirectEvent(event_handle);
                    var dup = false;
                    for (signal_records[0..signal_count]) |held| {
                        if (held == event) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) {
                        signal_records[signal_count] = event;
                        signal_native[signal_count] = event.native;
                        signal_count += 1;
                    }
                }
            }
            entries[launch_count] = .{
                .kernel = loaded,
                .buffers = buf_storage[launch_count][0..launch_req.buffers.len],
                .scalars = sc_storage[launch_count][0..launch_req.scalar_arguments.len],
                .grid = launch_req.geometry.grid,
                .threadgroup = launch_req.geometry.threadgroup,
            };
            launch_count += 1;
        }
    }

    if (req.scroll_copies.len != 0) {
        var direct_copies: [64]direct_mod.ScrollCopy = undefined;
        var offset: usize = 0;
        while (offset < req.scroll_copies.len) {
            const chunk = @min(direct_copies.len, req.scroll_copies.len - offset);
            for (req.scroll_copies[offset..][0..chunk], direct_copies[0..chunk]) |src_copy, *dst_copy| {
                dst_copy.* = .{
                    .src_x = src_copy.src_x,
                    .src_y = src_copy.src_y,
                    .dst_x = src_copy.dst_x,
                    .dst_y = src_copy.dst_y,
                    .width = src_copy.width,
                    .height = src_copy.height,
                };
            }
            direct.applyScrollCopies(fb_buffer, req.fb_stride, direct_copies[0..chunk]) catch |err| return mapDirectError(err);
            offset += chunk;
        }
    }

    if (launch_count > 0) {
        var failed_index: ?usize = null;
        const sig0: ?*direct_mod.DirectEvent = if (signal_count > 0) signal_native[0] else null;
        const extra: []const *direct_mod.DirectEvent = if (signal_count > 1) signal_native[1..signal_count] else &.{};
        direct.launchDispatches(
            entries[0..launch_count],
            direct.defaultStream(),
            wait_storage[0..wait_count],
            sig0,
            extra,
            &failed_index,
        ) catch |err| return mapDirectError(err);
        for (signal_records[0..signal_count]) |ev| ev.recorded = true;
        if (signal_count == 0 and wait_count == 0) {
            direct.defaultStream().synchronize() catch |err| return mapDirectError(err);
        }
    } else {
        const stamp = direct.defaultStream().last_stamp;
        for (signal_records[0..signal_count]) |ev| {
            ev.native.recordStamp(stamp);
            ev.recorded = true;
        }
    }
    return .{ .presented = false };
}

pub fn probeDirectAgxDescriptor() ?gpu_abi.DeviceDescriptor {
    if (comptime !direct_mod.supported) return null;
    const id = @import("gpu_driver").agx.probeIdentity() catch return null;
    if (!id.isQualified()) return null;
    const total = std.process.totalSystemMemory() catch 0;
    const available: ?u64 = if (total != 0) blk: {
        if (sys.host.availableMemoryBytes(std.Options.debug_io)) |avail| {
            break :blk @min(avail, total);
        } else |_| {
            break :blk null;
        }
    } else null;
    const raw_name = if (id.deviceName().len != 0) id.deviceName() else "apple-agx-g16x";
    return .{
        .backend_kind = .metal,
        .ordinal = 0,
        .target_profile = common.metalTargetProfile(.g16x, true),
        .memory_kind = .unified,
        .total_memory_bytes = total,
        .available_memory_bytes = available,
        .direct_submission = true,
        .device_name = gpu_abi.DeviceName.initSanitized(raw_name),
    };
}

pub fn mapAgxCacheError(state: *State, err: agx_cache.CompileError) contract.BackendError {
    return switch (err) {
        error.CompilerUnavailable, error.ProcessFailed, error.IoFailed => error.RuntimeUnavailable,
        error.InvalidInput,
        error.InvalidArchive,
        error.ArchiveTooLarge,
        error.KernelNotFound,
        error.CorruptCacheEntry,
        => error.InvalidArtifact,
        error.CompilationFailed, error.EntryNotFound => error.CompilationFailed,
        error.BufferTooSmall => blk: {
            state.capacity_detail = .{
                .class = .agx_scratch_bytes,
                .limit = state.agx_scratch.len,
                .used = 0,
                .requested = state.agx_scratch.len + 1,
            };
            break :blk error.CapacityExceeded;
        },
        error.OutOfMemory => error.OutOfMemory,
    };
}

pub fn mapDirectError(err: direct_mod.DirectError) contract.BackendError {
    return switch (err) {
        error.UnsupportedPlatform,
        error.DeviceAbsent,
        error.UnsupportedDriver,
        error.OpenFailed,
        error.QueueCreateFailed,
        error.NotificationCreateFailed,
        error.SharedCreateFailed,
        => error.RuntimeUnavailable,
        error.IdRangeFailed,
        error.AllocateFailed,
        error.FreeFailed,
        error.SubmitFailed,
        error.Timeout,
        error.CompletionError,
        => error.LaunchFailed,
        error.Quarantined => error.DeviceLost,
        error.InvalidArgument,
        error.BufferTooSmall,
        error.TooManyResources,
        error.TooManyDispatches,
        error.LaunchArgumentMismatch,
        => error.LaunchArgumentMismatch,
        error.OutOfCodeSpace,
        error.CapacityExceeded,
        => error.CapacityExceeded,
        error.Overflow => error.Overflow,
        error.MalformedArchive,
        error.KernelNotFound,
        error.UnsupportedKernel,
        error.InvalidArtifact,
        => error.InvalidArtifact,
        error.InvalidBuffer => error.InvalidBuffer,
        error.InvalidStream => error.InvalidStream,
        error.InvalidEvent => error.InvalidEvent,
        error.OutOfMemory => error.OutOfMemory,
    };
}
