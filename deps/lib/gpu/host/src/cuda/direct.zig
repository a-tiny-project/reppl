const std = @import("std");
const gpu_abi = @import("gpu_abi");
const sys = @import("sys");
const sys_gpu = @import("gpu_driver");

const gpu_core = @import("gpu_core");
const contract = gpu_core.contract;
const ptx_cache = @import("gpu_cache").ptx_cache;
const common = @import("common.zig");

const runtime_mod = common.runtime_mod;
const direct_mod = common.direct_mod;
const dmabuf_mod = common.dmabuf_mod;
const cubin_format = common.cubin_format;
const Allocator = common.Allocator;
const BackendObjectId = common.BackendObjectId;
const DirectRuntime = common.DirectRuntime;
const DirectPtxCache = common.DirectPtxCache;
const DirectPtxPolicy = common.DirectPtxPolicy;
const DirectPtxCompilerOptions = common.DirectPtxCompilerOptions;
const DmabufError = common.DmabufError;
const DmabufTargetDesc = common.DmabufTargetDesc;
const DmabufImage = common.DmabufImage;
const DmabufFrame = common.DmabufFrame;
const DmabufCopyOptions = common.DmabufCopyOptions;
const CudaDmabufTarget = common.CudaDmabufTarget;
const State = common.State;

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
        .direct_artifact => if (kind == .kernel) return .{},
        .direct_stream => if (kind == .stream) return .{},
        .direct_buffer => |buffer| if (kind == .buffer) return .{ .bytes = buffer.bytes },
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
        .direct_artifact => |entry| {
            if (count != entry.kernel.argument_count) return error.LaunchArgumentMismatch;
            tuple.entry = @intFromPtr(entry.kernel);
            for (tuple.buffers[0..tuple.buffer_count], 0..) |buffer, index| {
                tuple.words[layout.buffers[index]] = state.objects.getPtr(buffer.object.id).?.direct_buffer.devicePtr();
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
    const drt = state.runtime.directPtr().?;
    const shared = tuple.geometry.dynamic_shared_memory_bytes;
    const count = tuple.buffer_count + tuple.scalar_count;
    const grid = tuple.geometry.grid;
    const block = tuple.geometry.threadgroup;
    if (drt.ctx.poisoned) {
        state.direct_guard.poisoned = true;
        return .{
            .published = false,
            .failure = error.RuntimePoisoned,
            .stage = .preparation,
        };
    }
    const loaded: *const direct_mod.DirectLoadedKernel = @ptrFromInt(tuple.entry);
    const stream = state.objects.getPtr(stream_ref.?.id).?.direct_stream;
    const total_shared = std.math.add(u32, loaded.program.static_shared_bytes, shared) catch return .{
        .published = false,
        .failure = error.LaunchArgumentMismatch,
        .stage = .preparation,
    };
    if (total_shared > drt.dynamicSharedMemoryLimit()) return .{
        .published = false,
        .failure = error.LaunchArgumentMismatch,
        .stage = .preparation,
    };
    var param_buf: [direct_mod.max_parameter_bytes]u8 = undefined;
    const packed_args = loaded.packRawWords(tuple.words[0..count], &param_buf) catch |err| return .{
        .published = false,
        .failure = err,
        .stage = .preparation,
    };
    loaded.launchPreparedBytes(stream, grid, block, shared, packed_args) catch |err| return .{
        .published = true,
        .failure = mapDirectLaunchError(state, err),
    };
    return .{ .published = true };
}

fn directFill(
    ptr: *anyopaque,
    object: gpu_core.direct.ObjectRef,
    pattern: u32,
    stream_ref: ?gpu_core.direct.ObjectRef,
) gpu_core.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    if (drt.ctx.poisoned) {
        state.direct_guard.poisoned = true;
        return .{
            .published = false,
            .failure = error.RuntimePoisoned,
            .stage = .fill,
        };
    }
    const buffer = &state.objects.getPtr(object.id).?.direct_buffer;
    const stream = state.objects.getPtr(stream_ref.?.id).?.direct_stream;
    buffer.fillWordsOnStream(stream, pattern) catch |err| return .{
        .published = true,
        .failure = mapDirectLaunchError(state, err),
        .stage = .fill,
    };
    return .{ .published = true, .stage = .fill };
}

fn directComplete(ptr: *anyopaque, stream_ref: ?gpu_core.direct.ObjectRef) anyerror!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    const stream = state.objects.getPtr(stream_ref.?.id).?.direct_stream;
    const sync_res = if (state.direct_guard.service.?.prefix.attempted_writes != 0)
        drt.synchronize()
    else
        stream.synchronize();
    sync_res catch |err| return mapDirectSyncError(state, err);
}

fn directWrite(
    ptr: *anyopaque,
    object: gpu_core.direct.ObjectRef,
    bytes: []const u8,
    stream_ref: ?gpu_core.direct.ObjectRef,
) gpu_core.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    if (drt.ctx.poisoned) {
        state.direct_guard.poisoned = true;
        return .{
            .published = false,
            .failure = error.RuntimePoisoned,
            .stage = .transfer,
        };
    }
    const stream = state.objects.getPtr(stream_ref.?.id).?.direct_stream;
    stream.synchronize() catch |err| return .{
        .published = false,
        .failure = mapDirectSyncError(state, err),
        .stage = .transfer,
    };
    const buffer = &state.objects.getPtr(object.id).?.direct_buffer;
    buffer.copyFromHost(bytes) catch |err| return .{
        .published = true,
        .failure = mapDirectAllocationError(state, err),
        .stage = .transfer,
    };
    drt.synchronize() catch |err| return .{
        .published = true,
        .failure = mapDirectSyncError(state, err),
        .stage = .transfer,
    };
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
    const rt = state.runtime.directConstPtr().?;
    const artifact_formats = if (state.direct_ptx.isAvailable())
        gpu_abi.ArtifactFormatSet.init(&.{ .cuda_ptx, .cuda_cubin })
    else
        gpu_abi.ArtifactFormatSet.init(&.{.cuda_cubin});
    return common.buildCapabilities(
        true,
        std.math.cast(u8, rt.ctx.info.sm_version),
        rt.deviceName(),
        rt.supportsTf32TensorOps(),
        rt.dynamicSharedMemoryLimit(),
        artifact_formats,
    );
}

fn queryCapabilities(ptr: *anyopaque) contract.BackendError!contract.BackendCapabilities {
    const state: *State = @ptrCast(@alignCast(ptr));
    return capabilitiesForState(state);
}

fn validateLoadedArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact, loaded: contract.LoadedArtifact) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    _ = try state.getDirectLoaded(loaded, artifact);
}

fn queryBodyResources(ptr: *anyopaque, loaded: contract.LoadedArtifact, geometry: gpu_abi.LaunchGeometry) contract.BackendError!gpu_core.body.Resources {
    const state: *State = @ptrCast(@alignCast(ptr));
    const entry = try state.getDirectLoadedHandle(loaded);
    try capabilitiesForState(state).validateLaunchGeometry(geometry);
    return entry.kernel.resources(geometry.threadgroup, geometry.dynamic_shared_memory_bytes);
}

fn loadArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact) contract.BackendError!contract.LoadedArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    state.artifact_load_failure = null;
    state.capacity_detail = null;
    state.ptx_error_log_len = 0;
    if (artifact.backend != .cuda) return error.CapabilityMismatch;
    if (!common.isLoadableArtifactFormat(artifact.format)) return error.UnsupportedArtifactFormat;
    if (artifact.entry_name.len == 0) return error.InvalidArtifact;
    if (artifact.argument_count > direct_mod.max_kernel_args) return error.KernelArgumentLimitExceeded;

    const image = try common.artifactImage(artifact);
    if (image.len == 0) return error.InvalidArtifact;
    if (artifact.format == .cuda_cubin) _ = try cubin_format.admit(image);

    var cubin_bytes: []const u8 = image;
    const source_digest = common.sha256Digest(image);
    if (artifact.format == .cuda_ptx) {
        const cache = state.direct_ptx.ptr() orelse return error.UnsupportedArtifactFormat;
        try common.requireDirectPtxText(image);
        try state.ensureObjectCapacity();
        const device_sm = drt.ctx.info.sm_version;
        var err_len: usize = 0;
        const outcome = cache.getOrCompileInto(
            .{
                .ptx = image,
                .sm_version = device_sm,
            },
            state.ptx_scratch,
            &state.ptx_error_log_buf,
            &err_len,
        ) catch |err| {
            state.ptx_error_log_len = err_len;
            return mapDirectPtxCompileError(state, err);
        };
        state.ptx_error_log_len = err_len;
        cubin_bytes = outcome.cubin;
    } else {
        try state.ensureObjectCapacity();
    }
    const loaded_kernel = drt.loadCubin(
        cubin_bytes,
        artifact.entry_name,
        artifact.argument_count,
        artifact.scalar_argument_count,
        artifact.interface,
    ) catch |err| {
        if (drt.load_failure) |failure| state.artifact_load_failure = .{
            .artifact_sm = failure.artifact_sm,
            .device_sm = failure.device_sm,
        };
        recordDirectCapacityFailure(state, drt);
        return mapDirectLoadError(state, err);
    };
    errdefer loaded_kernel.release();
    const id = try state.putObject(.{ .direct_artifact = .{
        .kernel = loaded_kernel,
        .format = artifact.format,
        .source_digest = source_digest,
        .source_len = image.len,
        .source_identity = if (artifact.payload_ownership == .owned) artifact.payload_identity else 0,
        .source_address = @intFromPtr(image.ptr),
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
    const drt = state.runtime.directPtr().?;
    try state.ensureObjectCapacity();
    var buffer = direct_mod.DirectBuffer.allocAligned(drt, request.byte_size, request.alignment) catch |err| {
        recordDirectCapacityFailure(state, drt);
        return mapDirectAllocError(state, err);
    };
    errdefer buffer.deinit();
    const id = try state.putObject(.{ .direct_buffer = buffer });
    return .{
        .id = id,
        .backend = .cuda,
        .byte_size = request.byte_size,
        .ownership = .backend,
    };
}

fn createStream(ptr: *anyopaque, _: contract.StreamAllocation) contract.BackendError!contract.StreamHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    try state.ensureObjectCapacity();
    const stream = drt.createStream() catch |err| {
        recordDirectCapacityFailure(state, drt);
        return mapDirectStreamCreateError(state, err);
    };
    errdefer drt.destroyStream(stream);
    const id = try state.putObject(.{ .direct_stream = stream });
    return .{
        .id = id,
        .backend = .cuda,
    };
}

fn createEvent(ptr: *anyopaque, _: contract.EventAllocation) contract.BackendError!contract.EventHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    try state.ensureObjectCapacity();
    const event = drt.createEvent() catch |err| {
        recordDirectCapacityFailure(state, drt);
        return mapDirectEventCreateError(state, err);
    };
    errdefer drt.destroyEvent(event);
    const id = try state.putObject(.{ .direct_event = event });
    return .{
        .id = id,
        .backend = .cuda,
    };
}

fn writeBuffer(ptr: *anyopaque, request: contract.BufferWriteRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const buffer = try state.getDirectBuffer(request.handle);
    if (request.bytes.len > buffer.bytes) return error.InvalidBuffer;
    if (request.stream) |stream_handle| {
        const stream = try state.getDirectStream(stream_handle);
        buffer.copyFromHostOn(stream, request.bytes) catch |err| return mapDirectStreamError(state, err);
        return;
    }
    buffer.copyFromHost(request.bytes) catch |err| return mapDirectAllocationError(state, err);
}

fn fillBuffer(ptr: *anyopaque, request: contract.BufferFillRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    const byte_size = try request.byteSize();
    const buffer = try state.getDirectBuffer(request.handle);
    if (request.handle.byte_size != buffer.bytes) return error.InvalidBuffer;
    const stream = if (request.stream) |handle|
        try state.getDirectStream(handle)
    else
        drt.defaultStream();
    buffer.fillWordPrefixOnStream(stream, request.pattern, byte_size) catch |err| return mapDirectStreamError(state, err);
}

fn readBuffer(ptr: *anyopaque, request: contract.BufferReadRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const buffer = try state.getDirectBuffer(request.handle);
    try request.validate(buffer.bytes);
    buffer.copyRangeToHost(request.byte_offset, request.bytes) catch |err| return mapDirectAllocationError(state, err);
}

fn launch(ptr: *anyopaque, request: contract.LaunchRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    if (request.artifact.backend != .cuda or !common.isLoadableArtifactFormat(request.artifact.format)) {
        return error.CapabilityMismatch;
    }
    const loaded_handle = request.loaded_artifact orelse return error.InvalidArtifact;
    const loaded = try state.getDirectLoaded(loaded_handle, request.artifact);
    const argument_count = request.buffers.len + request.scalar_arguments.len;
    if (argument_count != @as(usize, @intCast(loaded.argument_count))) {
        return error.LaunchArgumentMismatch;
    }
    if (argument_count > direct_mod.max_kernel_args) return error.KernelArgumentLimitExceeded;

    var args: [direct_mod.max_kernel_args]runtime_mod.KernelArg = undefined;
    try packDirectArguments(state, request, args[0..argument_count]);

    const stream = if (request.stream) |stream_handle|
        try state.getDirectStream(stream_handle)
    else
        drt.defaultStream();
    const signal_event = if (request.signal_event) |event_handle|
        try state.getDirectEvent(event_handle)
    else
        null;
    for (request.wait_events) |event_handle| {
        _ = try state.getDirectEvent(event_handle);
    }
    for (request.wait_events) |event_handle| {
        const event = try state.getDirectEvent(event_handle);
        stream.waitEvent(event) catch |err| return mapDirectStreamError(state, err);
    }

    loaded.launchOnStream(
        stream,
        request.geometry.grid,
        request.geometry.threadgroup,
        request.geometry.dynamic_shared_memory_bytes,
        args[0..argument_count],
    ) catch |err| return mapDirectLaunchError(state, err);

    if (signal_event) |event| {
        event.record(stream) catch |err| return mapDirectEventError(state, err);
    }
}

fn packDirectArguments(state: *State, request: contract.LaunchRequest, output: []runtime_mod.KernelArg) contract.BackendError!void {
    std.debug.assert(output.len == request.buffers.len + request.scalar_arguments.len);
    if (request.argument_order == null and output.len > contract.max_launch_arguments) {
        for (request.buffers, 0..) |binding, index| {
            if (binding.ownership != .backend) return error.InvalidBuffer;
            const buffer = try state.getDirectBuffer(binding.handle);
            if (binding.byte_size > buffer.bytes or binding.handle.byte_size != buffer.bytes) {
                return error.InvalidBuffer;
            }
            output[index] = .{ .device_ptr = buffer.devicePtr() };
        }
        for (request.scalar_arguments, 0..) |scalar, index| {
            output[request.buffers.len + index] = common.lowerScalarArgument(scalar);
        }
        return;
    }
    const layout = try gpu_core.arguments.Layout.init(
        request.buffers.len,
        request.scalar_arguments.len,
        request.argument_order,
    );
    for (request.buffers, 0..) |binding, index| {
        if (binding.ownership != .backend) return error.InvalidBuffer;
        const buffer = try state.getDirectBuffer(binding.handle);
        if (binding.byte_size > buffer.bytes or binding.handle.byte_size != buffer.bytes) {
            return error.InvalidBuffer;
        }
        output[layout.buffers[index]] = .{ .device_ptr = buffer.devicePtr() };
    }
    for (request.scalar_arguments, 0..) |scalar, index| {
        output[layout.scalars[index]] = common.lowerScalarArgument(scalar);
    }
}

fn recordSequence(ptr: *anyopaque, request: contract.SequenceRecordRequest) contract.BackendError!contract.SequenceHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    state.capacity_detail = null;
    if (drt.ctx.poisoned) {
        state.direct_guard.poisoned = true;
        return error.DeviceLost;
    }

    var total_param_bytes: usize = 0;
    var total_scalars: usize = 0;
    for (request.dispatches, 0..) |dispatch, index| {
        if (request.failure) |failure| failure.* = .{
            .stage = .record,
            .dispatch_index = index,
            .dispatch_name = dispatch.name,
        };
        const launch_request = dispatch.launch;
        const loaded = state.getDirectLoaded(launch_request.loaded_artifact orelse return error.InvalidArtifact, launch_request.artifact) catch |err| {
            if (request.failure) |failure| failure.* = .{ .stage = .record, .dispatch_index = index, .dispatch_name = dispatch.name };
            return err;
        };
        const count = launch_request.buffers.len + launch_request.scalar_arguments.len;
        if (count != loaded.argument_count) return error.LaunchArgumentMismatch;
        if (count > direct_mod.max_kernel_args) return error.KernelArgumentLimitExceeded;
        total_param_bytes = std.math.add(usize, total_param_bytes, loaded.program.parameter_size) catch return error.Overflow;
        total_scalars = std.math.add(usize, total_scalars, launch_request.scalar_arguments.len) catch return error.Overflow;
    }

    try state.ensureObjectCapacity();

    var reservation = drt.reserveSequence(request.dispatches.len, total_param_bytes, total_scalars) catch |err| {
        return mapDirectSequenceReserveError(state, drt, request, err);
    };
    var retained_count: usize = 0;
    errdefer drt.cancelSequenceReservation(&reservation, retained_count);

    var param_cursor: usize = 0;
    var scalar_cursor: usize = 0;
    for (request.dispatches, 0..) |dispatch, index| {
        if (request.failure) |failure| failure.* = .{
            .stage = .record,
            .dispatch_index = index,
            .dispatch_name = dispatch.name,
        };
        const launch_request = dispatch.launch;
        const loaded = try state.getDirectLoaded(launch_request.loaded_artifact orelse return error.InvalidArtifact, launch_request.artifact);
        const count = launch_request.buffers.len + launch_request.scalar_arguments.len;
        var args: [direct_mod.max_kernel_args]runtime_mod.KernelArg = undefined;
        try packDirectArguments(state, launch_request, args[0..count]);
        const param_size = loaded.program.parameter_size;
        _ = try loaded.packKernelArgs(args[0..count], reservation.params[param_cursor..][0..param_size]);
        const use_default_wide = launch_request.argument_order == null and count > contract.max_launch_arguments;
        const layout = if (!use_default_wide)
            try gpu_core.arguments.Layout.init(
                launch_request.buffers.len,
                launch_request.scalar_arguments.len,
                launch_request.argument_order,
            )
        else
            undefined;
        for (launch_request.scalar_arguments, 0..) |scalar, si| {
            const phys_idx: usize = if (use_default_wide)
                launch_request.buffers.len + si
            else
                layout.scalars[si];
            const param = loaded.program.parameters[phys_idx];
            reservation.scalars[scalar_cursor + si] = .{
                .param_offset = param.offset,
                .size = @intCast(param.size),
                .tag = std.meta.activeTag(scalar),
            };
        }
        const retained = loaded.retain() catch
            return contract.refuseSequenceBytes(request, common.sequenceRequirements);
        reservation.dispatches[index] = .{
            .kernel = retained,
            .grid = launch_request.geometry.grid,
            .block = launch_request.geometry.threadgroup,
            .shared_mem_bytes = launch_request.geometry.dynamic_shared_memory_bytes,
            .param_offset = param_cursor,
            .param_size = param_size,
            .scalar_offset = scalar_cursor,
            .scalar_count = @intCast(launch_request.scalar_arguments.len),
        };
        retained_count = index + 1;
        param_cursor += param_size;
        scalar_cursor += launch_request.scalar_arguments.len;
    }

    var max_wave: u32 = 0;
    for (request.dispatches, 0..) |dispatch, index| {
        const bi = dispatch.launch.buffers;
        var w: u32 = 0;
        if (bi.len == 0) {
            w = if (index == 0) 0 else max_wave + 1;
        } else {
            for (request.dispatches[0..index], 0..) |prev, p| {
                const bp = prev.launch.buffers;
                var conflict = bp.len == 0;
                if (!conflict) {
                    outer: for (bi) |a| {
                        for (bp) |b| {
                            if (a.handle.id == b.handle.id and (a.access != .read_only or b.access != .read_only)) {
                                conflict = true;
                                break :outer;
                            }
                        }
                    }
                }
                if (conflict) {
                    w = @max(w, reservation.dispatches[p].wave_id + 1);
                }
            }
        }
        reservation.dispatches[index].wave_id = w;
        if (w > max_wave) max_wave = w;
    }
    reservation.wavefront_scheduled = true;

    const sequence = drt.commitSequence(reservation);
    const id = state.putObject(.{ .direct_sequence = sequence }) catch |err| {
        sequence.deinit();
        return contract.refuseRecordReservation(request, common.sequenceRequirements, "object_table", err);
    };
    return .{ .id = id, .backend = .cuda };
}

fn submitSequence(ptr: *anyopaque, request: contract.SequenceSubmitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    const object = state.objects.getPtr(request.sequence.id) orelse return error.InvalidArtifact;
    const sequence = switch (object.*) {
        .direct_sequence => |value| value,
        else => return error.InvalidArtifact,
    };
    const stream = if (request.stream) |handle| try state.getDirectStream(handle) else drt.defaultStream();
    const signal = if (request.signal_event) |handle| try state.getDirectEvent(handle) else null;
    for (request.wait_events) |handle| {
        _ = try state.getDirectEvent(handle);
    }
    var failed_dispatch: usize = 0;
    sequence.validatePatches(request.scalar_patches, &failed_dispatch) catch {
        if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = failed_dispatch };
        return error.LaunchArgumentMismatch;
    };
    for (request.wait_events) |handle| {
        const event = try state.getDirectEvent(handle);
        stream.waitEvent(event) catch |err| return mapDirectStreamError(state, err);
    }
    var has_failed_dispatch = false;
    sequence.launchWithPatches(stream, request.scalar_patches, &failed_dispatch) catch |err| {
        if (err == error.LaunchArgumentMismatch) has_failed_dispatch = true;
        if (request.failure) |failure| {
            failure.* = .{
                .stage = .submit,
                .dispatch_index = if (has_failed_dispatch) failed_dispatch else null,
            };
        }
        return mapDirectLaunchError(state, err);
    };
    if (signal) |event| event.record(stream) catch |err| return mapDirectEventError(state, err);
}

fn synchronize(ptr: *anyopaque, request: contract.SyncRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const drt = state.runtime.directPtr().?;
    switch (request.scope) {
        .default_stream => {
            drt.defaultStream().synchronize() catch |err| return mapDirectSyncError(state, err);
        },
        .device => {
            drt.synchronize() catch |err| return mapDirectSyncError(state, err);
        },
        .stream => {
            const stream = try state.getDirectStream(request.stream.?);
            stream.synchronize() catch |err| return mapDirectSyncError(state, err);
        },
        .event => {
            const event = try state.getDirectEvent(request.event.?);
            event.synchronize() catch |err| return mapDirectSyncError(state, err);
        },
    }
}

fn queryEvent(ptr: *anyopaque, request: contract.EventQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    const event = try state.getDirectEvent(request.event);
    return event.query() catch |err| return mapDirectSyncError(state, err);
}

fn queryStream(ptr: *anyopaque, request: contract.StreamQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    const stream = try state.getDirectStream(request.stream);
    return stream.query() catch |err| return mapDirectSyncError(state, err);
}

fn recordEvent(ptr: *anyopaque, request: contract.EventRecordRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const stream = try state.getDirectStream(request.stream);
    const event = try state.getDirectEvent(request.event);
    event.record(stream) catch |err| return mapDirectEventError(state, err);
}

fn waitEvents(ptr: *anyopaque, request: contract.StreamWaitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const stream = try state.getDirectStream(request.stream);
    for (request.wait_events) |event_handle| {
        _ = try state.getDirectEvent(event_handle);
    }
    for (request.wait_events) |event_handle| {
        const event = try state.getDirectEvent(event_handle);
        stream.waitEvent(event) catch |err| return mapDirectStreamError(state, err);
    }
}

fn elapsedEventNs(ptr: *anyopaque, request: contract.EventElapsedRequest) contract.BackendError!u64 {
    const state: *State = @ptrCast(@alignCast(ptr));
    const start = try state.getDirectEvent(request.start);
    const end = try state.getDirectEvent(request.end);
    return end.elapsedNs(start) catch |err| return mapDirectEventError(state, err);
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

pub fn dmabufRenderNode(self: *const State) ?sys.drm.DeviceNumber {
    const drt = self.runtime.directConstPtr() orelse return null;
    return dmabuf_mod.renderNodeForContext(&drt.ctx) catch null;
}

pub fn dmabufColorModifiers(self: *const State, format: contract.TextureFormat, out: []u64) usize {
    if (out.len == 0) return 0;
    const drt = self.runtime.directConstPtr() orelse return 0;
    _ = dmabufFormatBytesPerPixel(format) catch return 0;
    var storage: [dmabuf_mod.max_modifiers]u64 = undefined;
    const listed = dmabuf_mod.listModifiersForContext(&drt.ctx, .auto, &storage) catch return 0;
    const count = @min(listed.len, out.len);
    @memcpy(out[0..count], listed[0..count]);
    return count;
}

pub fn createDmabufTarget(self: *State, desc: DmabufTargetDesc) DmabufError!BackendObjectId {
    const drt = self.runtime.directPtr() orelse return error.NoDmabufDevice;
    const bpp = try dmabufFormatBytesPerPixel(desc.format);
    if (desc.image_count == 0 or desc.image_count > dmabuf_mod.max_images) {
        return error.CapabilityMismatch;
    }
    try self.ensureObjectCapacity();
    const held = self.allocator.create(CudaDmabufTarget) catch return error.OutOfMemory;
    errdefer self.allocator.destroy(held);
    held.* = .{
        .target = dmabuf_mod.Target.create(&drt.ctx, .{
            .width = desc.width,
            .height = desc.height,
            .bytes_per_pixel = bpp,
            .modifiers = desc.modifiers,
            .image_count = desc.image_count,
            .device = desc.device,
            .backing = desc.backing,
            .prefer_linear = desc.prefer_linear,
            .attach_implicit_fence = desc.attach_implicit_fence,
        }) catch |err| return mapDmabufError(err),
    };
    errdefer held.target.destroy();
    return try self.putObject(.{ .direct_dmabuf_target = held });
}

pub fn destroyDmabufTarget(self: *State, id: BackendObjectId) DmabufError!void {
    const held = try self.getDirectDmabufTarget(id);
    if (held.target.open != null) return error.RenderArgumentMismatch;
    if (self.objects.remove(id)) |removed| {
        var object = removed;
        common.deinitObject(self.allocator, &object);
    }
}

pub fn dmabufImage(self: *State, id: BackendObjectId, index: u32) DmabufError!DmabufImage {
    const held = try self.getDirectDmabufTarget(id);
    if (index >= held.target.slotCount()) return error.InvalidTexture;
    return .{
        .dmabuf = held.target.dmabuf(index),
        .timeline_fd = held.target.timelineFd(index),
    };
}

pub fn dmabufImageCount(self: *State, id: BackendObjectId) DmabufError!u32 {
    const held = try self.getDirectDmabufTarget(id);
    return held.target.slotCount();
}

pub fn dmabufNextIndex(self: *State, id: BackendObjectId) DmabufError!u32 {
    const held = try self.getDirectDmabufTarget(id);
    return held.target.nextIndex();
}

pub fn dmabufSignalledPoint(self: *State, id: BackendObjectId, index: u32) DmabufError!u64 {
    const held = try self.getDirectDmabufTarget(id);
    if (index >= held.target.slotCount()) return error.InvalidTexture;
    return held.target.signalledPoint(index) catch |err| mapDmabufError(err);
}

pub fn beginDmabufFrame(self: *State, id: BackendObjectId, deadline_ns: i64) DmabufError!DmabufFrame {
    const held = try self.getDirectDmabufTarget(id);
    if (held.broken) return error.RenderFailed;
    if (held.target.open != null) return error.RenderArgumentMismatch;
    sys.thread.observe.begin("gpu.acquire");
    defer sys.thread.observe.end("gpu.acquire");
    const frame = held.target.begin(deadline_ns) catch |err| return mapDmabufError(err);
    return .{
        .index = frame.index,
        .acquire_point = frame.acquire_point,
        .release_point = frame.release_point,
    };
}

pub fn submitDmabufBufferCopyWithOptions(
    self: *State,
    id: BackendObjectId,
    frame: DmabufFrame,
    source: contract.BufferHandle,
    options: DmabufCopyOptions,
) DmabufError!void {
    const drt = self.runtime.directPtr() orelse return error.NoDmabufDevice;
    const held = try self.getDirectDmabufTarget(id);
    if (held.broken) return error.RenderFailed;
    const inner = dmabuf_mod.Frame{
        .index = frame.index,
        .acquire_point = frame.acquire_point,
        .release_point = frame.release_point,
    };
    if (!std.meta.eql(held.target.open, inner)) return error.RenderArgumentMismatch;
    const direct_buf = try self.getDirectBuffer(source);
    const backing = direct_buf.backingBuffer() orelse return error.InvalidBuffer;

    const stride_px: u32 = if (options.row_stride_pixels == 0) held.target.width else options.row_stride_pixels;
    if (stride_px < held.target.width) return error.RenderArgumentMismatch;
    const src_pitch = std.math.mul(u32, stride_px, held.target.bytes_per_pixel) catch return error.RenderArgumentMismatch;
    const width_bytes = std.math.mul(u32, held.target.width, held.target.bytes_per_pixel) catch return error.RenderArgumentMismatch;
    const row_span = std.math.mul(u64, src_pitch, held.target.height - 1) catch return error.RenderArgumentMismatch;
    const required_u64 = std.math.add(u64, row_span, width_bytes) catch return error.RenderArgumentMismatch;
    const required_bytes = std.math.cast(usize, required_u64) orelse return error.RenderArgumentMismatch;
    if (required_bytes > direct_buf.byteSize()) return error.InvalidBuffer;

    var wait_stream: ?dmabuf_mod.StreamDependency = null;
    if (options.wait_stream) |stream_handle| {
        const st = try self.getDirectStream(stream_handle);
        const seq = st.currentSequence();
        if (seq != 0 and st.completedSequence() < seq) {
            wait_stream = .{ .stream = st.streamId(), .seq = seq };
        }
    } else {
        const seq = drt.ctx.streamSequence(.compute_0);
        if (seq != 0 and drt.ctx.streamCompletedSequence(.compute_0) < seq) {
            wait_stream = .{ .stream = .compute_0, .seq = seq };
        }
    }
    const wait_event: ?*const sys_gpu.nvidia.Event = if (options.wait_event) |ev_handle|
        (try self.getDirectEvent(ev_handle)).hardwareEvent()
    else
        null;

    sys.thread.observe.begin("gpu.commit");
    defer sys.thread.observe.end("gpu.commit");
    held.target.submitBufferCopy(inner, backing, .{
        .row_stride_pixels = stride_px,
        .src_byte_offset = direct_buf.backingOffset(),
        .wait_stream = wait_stream,
        .wait_event = wait_event,
        .wait_sync_file = options.wait_sync_file,
    }) catch |err| {
        if (err == error.ContextPoisoned or err == error.ChannelFault) {
            held.broken = true;
        }
        return mapDmabufError(err);
    };
}

pub fn abandonDmabufFrame(self: *State, id: BackendObjectId, frame: DmabufFrame) DmabufError!void {
    const held = try self.getDirectDmabufTarget(id);
    const inner = dmabuf_mod.Frame{
        .index = frame.index,
        .acquire_point = frame.acquire_point,
        .release_point = frame.release_point,
    };
    if (std.meta.eql(held.target.open, inner)) {
        held.target.abandon(inner) catch |err| return mapDmabufError(err);
    }
}

pub fn reclaimDmabufFrame(self: *State, id: BackendObjectId, frame: DmabufFrame) DmabufError!void {
    const held = try self.getDirectDmabufTarget(id);
    held.target.reclaim(.{
        .index = frame.index,
        .acquire_point = frame.acquire_point,
        .release_point = frame.release_point,
    }) catch |err| return mapDmabufError(err);
}

fn dmabufFormatBytesPerPixel(format: contract.TextureFormat) DmabufError!u32 {
    return switch (format) {
        .rgba8_unorm, .rgba8_srgb, .bgra8_unorm, .bgra8_srgb => 4,
        else => error.CapabilityMismatch,
    };
}

fn mapDmabufError(err: dmabuf_mod.Error) DmabufError {
    return switch (err) {
        error.NoDmabufDevice => error.NoDmabufDevice,
        error.DeviceMismatch => error.DeviceMismatch,
        error.NoSharedModifier => error.NoSharedModifier,
        error.Timeout => error.Timeout,
        error.OutOfMemory => error.OutOfMemory,
        error.InvalidSourceBuffer => error.InvalidBuffer,
        error.InvalidDimensions,
        error.InvalidImageCount,
        error.InvalidStride,
        error.FrameAlreadyOpen,
        error.NoOpenFrame,
        error.FrameMismatch,
        error.InvalidHandle,
        => error.RenderArgumentMismatch,
        error.OpenFailed, error.AccessDenied => error.RenderNodeUnavailable,
        error.Unsupported, error.UnsupportedPlatform, error.UnsupportedArchitecture => error.CapabilityMismatch,
        error.DeviceUnavailable, error.DriverMismatch => error.RuntimeUnavailable,
        else => error.RenderFailed,
    };
}

pub fn initDirectPtxCache(
    allocator: Allocator,
    cache_limits: ptx_cache.Limits,
    policy: DirectPtxPolicy,
    compiler_options: DirectPtxCompilerOptions,
) contract.BackendError!DirectPtxCache {
    return switch (policy) {
        .disabled => .disabled,
        .borrowed => |cache| .{ .borrowed = cache },
        .auto, .required => blk: {
            const cache = allocator.create(ptx_cache.Cache) catch return error.OutOfMemory;
            cache.* = ptx_cache.Cache.init(allocator, .{
                .limits = cache_limits,
                .cache_dir = compiler_options.cache_dir,
                .corrupt_disk_policy = compiler_options.corrupt_disk_policy,
                .backend = compiler_options.backend,
                .ptxjit_path_override = compiler_options.ptxjit_path_override,
                .ptxas_path_override = compiler_options.ptxas_path_override,
                .helper_path_override = compiler_options.helper_path_override,
                .compiler_identity_override = compiler_options.compiler_identity_override,
                .custom_compiler = compiler_options.custom_compiler,
            }) catch |err| {
                allocator.destroy(cache);
                break :blk switch (err) {
                    error.CompilerUnavailable => if (policy == .auto)
                        .unavailable
                    else
                        return error.RuntimeUnavailable,
                    error.OutOfMemory => return error.OutOfMemory,
                    error.InvalidInput, error.PathTooLong => return error.InvalidArtifact,
                };
            };
            break :blk .{ .owned = cache };
        },
    };
}

const RmProbe = struct {
    const nvidia = sys_gpu.nvidia;
    const nv_abi = nvidia.abi;
    const nv_linux = nvidia.linux;

    ctl: i32,
    root: nv_abi.NvHandle,
    branch: nv_linux.DriverBranch,

    fn ioctl(self: *const RmProbe, request: u8, params: anytype) bool {
        const T = @typeInfo(@TypeOf(params)).pointer.child;
        return switch (nv_linux.ioctl(self.ctl, nv_abi.rmIoctlCode(request, @sizeOf(T)), @intFromPtr(params))) {
            .ok => true,
            .err => false,
        };
    }

    fn alloc(self: *const RmProbe, parent: nv_abi.NvHandle, class_id: u32, params: ?*anyopaque, params_size: u32) ?nv_abi.NvHandle {
        var args = nv_abi.Nvos21Parameters{
            .h_root = self.root,
            .h_object_parent = parent,
            .h_class = class_id,
            .p_alloc_parms = if (params) |p| @intFromPtr(p) else 0,
            .params_size = params_size,
        };
        if (!self.ioctl(nv_abi.nv_esc_rm_alloc, &args) or args.status != 0) return null;
        return args.h_object_new;
    }

    fn free(self: *const RmProbe, parent: nv_abi.NvHandle, handle: nv_abi.NvHandle) void {
        if (handle == 0) return;
        var args = nv_abi.Nvos00Parameters{
            .h_root = self.root,
            .h_object_parent = parent,
            .h_object_old = handle,
        };
        _ = self.ioctl(nv_abi.nv_esc_rm_free, &args);
    }

    fn control(self: *const RmProbe, object: nv_abi.NvHandle, cmd: u32, params: anytype) bool {
        const T = @typeInfo(@TypeOf(params)).pointer.child;
        var args = nv_abi.Nvos54Parameters{
            .h_client = self.root,
            .h_object = object,
            .cmd = cmd,
            .params = @intFromPtr(params),
            .params_size = @sizeOf(T),
        };
        return self.ioctl(nv_abi.nv_esc_rm_control, &args) and args.status == 0;
    }

    fn queryName(self: *const RmProbe, subdevice: nv_abi.NvHandle, fallback: []const u8) gpu_abi.DeviceName {
        switch (self.branch) {
            .r580 => {
                var params = nv_abi.v580.Nv2080CtrlGpuGetNameStringParams{
                    .gpu_name_string_flags = nv_abi.nv2080_ctrl_gpu_get_name_string_flags_type_ascii,
                };
                if (self.control(subdevice, nv_abi.nv2080_ctrl_cmd_gpu_get_name_string, &params)) {
                    const len = std.mem.indexOfScalar(u8, &params.ascii, 0) orelse params.ascii.len;
                    if (len != 0) return gpu_abi.DeviceName.initSanitized(params.ascii[0..len]);
                }
            },
            .r620 => {
                var params = nv_abi.v620.Nv2080CtrlGpuGetNameStringParams{
                    .gpu_name_string_flags = nv_abi.nv2080_ctrl_gpu_get_name_string_flags_type_ascii,
                };
                if (self.control(subdevice, nv_abi.nv2080_ctrl_cmd_gpu_get_name_string, &params)) {
                    const len = std.mem.indexOfScalar(u8, &params.ascii, 0) orelse params.ascii.len;
                    if (len != 0) return gpu_abi.DeviceName.initSanitized(params.ascii[0..len]);
                }
            },
        }
        return gpu_abi.DeviceName.initSanitized(fallback);
    }

    fn queryMemory(self: *const RmProbe, subdevice: nv_abi.NvHandle) struct { total: u64, available: ?u64 } {
        var params: nv_abi.Nv2080CtrlFbGetInfoV2Params = .{};
        const indices = [_]u32{
            nv_abi.nv2080_ctrl_fb_info_index_ram_size,
            nv_abi.nv2080_ctrl_fb_info_index_total_ram_size,
            nv_abi.nv2080_ctrl_fb_info_index_heap_free,
        };
        params.fb_info_list_size = indices.len;
        for (indices, 0..) |idx, i| {
            params.fb_info_list[i] = .{ .index = idx, .data = 0 };
        }
        if (!self.control(subdevice, nv_abi.nv2080_ctrl_cmd_fb_get_info_v2, &params)) {
            return .{ .total = 0, .available = null };
        }
        const ram_kib = params.fb_info_list[0].data;
        const total_ram_kib = params.fb_info_list[1].data;
        const heap_free_kib = params.fb_info_list[2].data;
        const total_bytes = @as(u64, if (total_ram_kib != 0) total_ram_kib else ram_kib) * 1024;
        const avail_bytes = @min(@as(u64, heap_free_kib) * 1024, total_bytes);
        return .{
            .total = total_bytes,
            .available = if (total_bytes != 0) avail_bytes else null,
        };
    }
};

pub fn enumerateDirectDevices(out: []gpu_abi.DeviceDescriptor) gpu_core.enumerate.DeviceEnumeration {
    if (comptime !sys_gpu.nvidia.supported) return .{};

    const nv_abi = sys_gpu.nvidia.abi;
    const nv_linux = sys_gpu.nvidia.linux;

    var version_buf: [64]u8 = undefined;
    const version_raw = nv_linux.readSmallFile(nv_abi.driver_version_path, &version_buf) catch return .{};
    const driver_version = nv_linux.parseDriverVersion(version_raw) catch return .{};
    const branch = nv_linux.driverBranch(driver_version) catch return .{};

    const ctl = nv_linux.openDevice(nv_abi.device_ctl_path, false) catch return .{};
    defer nv_linux.closeFd(ctl);

    var root_args = nv_abi.Nvos21Parameters{
        .h_class = nv_abi.nv01_root_client,
    };
    switch (nv_linux.ioctl(ctl, nv_abi.rmIoctlCode(nv_abi.nv_esc_rm_alloc, @sizeOf(nv_abi.Nvos21Parameters)), @intFromPtr(&root_args))) {
        .ok => {},
        .err => return .{},
    }
    if (root_args.status != 0 or root_args.h_object_new == 0) return .{};
    const probe: RmProbe = .{ .ctl = ctl, .root = root_args.h_object_new, .branch = branch };
    defer probe.free(0, probe.root);

    var cards: [64]nv_abi.NvIoctlCardInfo = @splat(.{});
    if (!probe.ioctl(nv_abi.nv_esc_card_info, &cards)) return .{};

    const uvm_available = blk: {
        const uvm_fd = nv_linux.openDevice(nv_abi.device_uvm_path, false) catch break :blk false;
        nv_linux.closeFd(uvm_fd);
        break :blk true;
    };

    var result: gpu_core.enumerate.DeviceEnumeration = .{};
    var card_ordinal: u32 = 0;
    for (cards) |card| {
        if (card.valid == 0 or card.pci_info.vendor_id != nv_abi.nvidia_pci_vendor_id) continue;
        const ordinal = card_ordinal;
        card_ordinal += 1;

        var path_buf: [64]u8 = @splat(0);
        const path_slice = std.fmt.bufPrint(path_buf[0 .. path_buf.len - 1], "/dev/nvidia{d}", .{card.minor_number}) catch continue;
        path_buf[path_slice.len] = 0;
        const path_z: [*:0]const u8 = @ptrCast(path_buf[0 .. path_slice.len + 1].ptr);
        const gpu_fd = nv_linux.openDevice(path_z, false) catch continue;
        defer nv_linux.closeFd(gpu_fd);

        var registration = nv_abi.NvIoctlRegisterFd{ .ctl_fd = ctl };
        switch (nv_linux.ioctl(gpu_fd, nv_abi.rmIoctlCode(nv_abi.nv_esc_register_fd, @sizeOf(nv_abi.NvIoctlRegisterFd)), @intFromPtr(&registration))) {
            .ok => {},
            .err => continue,
        }

        var id_info = nv_abi.Nv0000CtrlGpuGetIdInfoV2Params{ .gpu_id = card.gpu_id };
        if (!probe.control(probe.root, nv_abi.nv0000_ctrl_cmd_gpu_get_id_info_v2, &id_info)) continue;

        var device_args = nv_abi.Nv0080AllocParameters{
            .device_id = id_info.device_instance,
            .h_client_share = probe.root,
            .va_mode = nv_abi.nv_device_allocation_vamode_optional_multiple_vaspaces,
        };
        const device_handle = probe.alloc(probe.root, nv_abi.nv01_device_0, &device_args, @sizeOf(nv_abi.Nv0080AllocParameters)) orelse continue;
        defer probe.free(probe.root, device_handle);

        var subdevice_args = nv_abi.Nv2080AllocParameters{};
        const subdevice_handle = probe.alloc(device_handle, nv_abi.nv20_subdevice_0, &subdevice_args, @sizeOf(nv_abi.Nv2080AllocParameters)) orelse continue;
        defer probe.free(device_handle, subdevice_handle);

        var arch_info: nv_abi.Nv2080CtrlMcGetArchInfoParams = .{};
        if (!probe.control(subdevice_handle, nv_abi.nv2080_ctrl_cmd_mc_get_arch_info, &arch_info)) continue;

        const spec = nv_abi.selectArchSpec(arch_info.architecture, arch_info.implementation, true) catch continue;
        const sm = std.math.cast(u8, spec.sm_version) orelse continue;
        const shared_mem = @max(spec.default_shared_memory_bytes, spec.max_shared_memory_bytes);
        const mem = probe.queryMemory(subdevice_handle);
        const name = probe.queryName(subdevice_handle, spec.fallback_name);

        if (result.written < out.len) {
            out[result.written] = .{
                .backend_kind = .cuda,
                .ordinal = ordinal,
                .target_profile = common.targetProfileForDevice(sm, spec.sm_major >= 8, shared_mem),
                .memory_kind = .discrete,
                .total_memory_bytes = mem.total,
                .available_memory_bytes = mem.available,
                .direct_submission = spec.live_qualified and uvm_available,
                .device_name = name,
            };
            result.written += 1;
        }
        result.total += 1;
    }

    return result;
}

fn mapDirectPtxCompileError(state: *State, err: ptx_cache.CompileError) contract.BackendError {
    return switch (err) {
        error.BufferTooSmall => blk: {
            state.capacity_detail = .{
                .class = .ptx_scratch_bytes,
                .limit = state.ptx_scratch.len,
                .used = 0,
                .requested = state.ptx_scratch.len +| 1,
            };
            break :blk error.CapacityExceeded;
        },
        error.CubinTooLarge => blk: {
            state.capacity_detail = .{
                .class = .ptx_scratch_bytes,
                .limit = state.ptx_scratch.len,
                .used = 0,
                .requested = common.max_ptx_scratch_bytes +| 1,
            };
            break :blk error.CapacityExceeded;
        },
        error.CompilationFailed, error.UnsupportedPtxVersion => error.CompilationFailed,
        error.ArchitectureMismatch => error.ArtifactArchitectureMismatch,
        error.InvalidInput, error.InvalidCubin, error.CorruptCacheEntry => error.InvalidArtifact,
        error.CompilerUnavailable, error.ProcessFailed, error.IoFailed => error.RuntimeUnavailable,
        error.OutOfMemory => error.OutOfMemory,
    };
}

fn syncDirectPoison(state: *State) void {
    if (state.runtime.directConstPtr()) |drt| {
        if (drt.ctx.poisoned) {
            state.direct_guard.poisoned = true;
        }
    }
}

fn recordDirectCapacityFailure(state: *State, drt: *const DirectRuntime) void {
    if (drt.capacityFailure()) |detail| {
        state.capacity_detail = .{
            .class = switch (detail.class) {
                .kernels => .kernels,
                .streams => .streams,
                .events => .events,
                .sequences => .sequences,
                .sequence_dispatches => .sequence_dispatches,
                .sequence_param_bytes => .sequence_param_bytes,
                .sequence_scalars => .sequence_scalars,
                .slabs => .slabs,
                .ranges => .ranges,
                .allocations => .allocations,
            },
            .limit = detail.limit,
            .used = detail.used,
            .requested = detail.requested,
        };
    }
}

pub fn mapDirectInitError(err: direct_mod.DirectInitError) contract.BackendError {
    return switch (err) {
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.CapacityExceeded => error.CapacityExceeded,
        error.Overflow => error.Overflow,
        error.IdentityExhausted => error.IdentityExhausted,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectLoadError(state: *State, err: direct_mod.DirectLoadError) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.ArtifactArchitectureMismatch => error.ArtifactArchitectureMismatch,
        error.UnsupportedOperation, error.UnsupportedLocalMemory => error.UnsupportedOperation,
        error.KernelArgumentLimitExceeded => error.KernelArgumentLimitExceeded,
        error.InvalidArtifact, error.InvalidProgram, error.SharedMemoryExceeded => error.InvalidArtifact,
        error.CapacityExceeded => error.CapacityExceeded,
        error.Overflow => error.Overflow,
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.ContextPoisoned, error.ChannelFault, error.CompletionTimeout => error.DeviceLost,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectAllocError(state: *State, err: direct_mod.DirectAllocError) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.InvalidSize, error.InvalidAlignment, error.InvalidAllocation, error.InvalidSlab => error.InvalidBuffer,
        error.CapacityExceeded => error.CapacityExceeded,
        error.IdentityExhausted => error.IdentityExhausted,
        error.Overflow => error.Overflow,
        error.ContextPoisoned, error.ChannelFault, error.CompletionTimeout => error.DeviceLost,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectAllocationError(state: *State, err: sys_gpu.nvidia.Error) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.InvalidAllocation => error.InvalidBuffer,
        error.ContextPoisoned, error.ChannelFault, error.CompletionTimeout => error.DeviceLost,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectStreamCreateError(state: *State, err: direct_mod.DirectStreamCreateError) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.CapacityExceeded => error.CapacityExceeded,
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.ContextPoisoned, error.ChannelFault, error.CompletionTimeout => error.DeviceLost,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectEventCreateError(state: *State, err: direct_mod.DirectEventCreateError) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.CapacityExceeded => error.CapacityExceeded,
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.ContextPoisoned, error.ChannelFault, error.CompletionTimeout => error.DeviceLost,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectSequenceReserveError(
    state: *State,
    drt: *const DirectRuntime,
    request: contract.SequenceRecordRequest,
    err: direct_mod.DirectSequenceReserveError,
) contract.BackendError {
    syncDirectPoison(state);
    recordDirectCapacityFailure(state, drt);
    if (err == error.CapacityExceeded) {
        if (request.failure) |failure| {
            if (drt.capacityFailure()) |detail| {
                failure.* = .{
                    .stage = .record,
                    .limit_name = @tagName(detail.class),
                    .limit = detail.limit,
                    .used = detail.used,
                    .requested = detail.requested,
                };
            }
        }
        return error.CapacityExceeded;
    }
    return switch (err) {
        error.Overflow => error.Overflow,
        error.ContextPoisoned => error.DeviceLost,
        error.CapacityExceeded => unreachable,
    };
}

fn mapDirectLaunchError(state: *State, err: direct_mod.DirectLaunchError) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.InvalidStream => error.InvalidStream,
        error.InvalidEvent => error.InvalidEvent,
        error.LaunchArgumentMismatch,
        error.InvalidLaunchDimensions,
        error.InvalidArgumentSize,
        error.SharedMemoryExceeded,
        => error.LaunchArgumentMismatch,
        error.InvalidAllocation => error.InvalidBuffer,
        error.ForeignProgram, error.InvalidProgram => error.InvalidArtifact,
        error.ContextPoisoned, error.ChannelFault => error.DeviceLost,
        error.CompletionTimeout => error.LaunchFailed,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectStreamError(state: *State, err: direct_mod.DirectLaunchError) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.InvalidStream => error.InvalidStream,
        error.InvalidEvent => error.InvalidEvent,
        error.InvalidAllocation => error.InvalidBuffer,
        error.ContextPoisoned, error.ChannelFault => error.DeviceLost,
        error.CompletionTimeout => error.LaunchFailed,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectEventError(state: *State, err: direct_mod.DirectLaunchError) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.InvalidStream => error.InvalidStream,
        error.InvalidEvent => error.InvalidEvent,
        error.ContextPoisoned, error.ChannelFault => error.DeviceLost,
        error.CompletionTimeout => error.LaunchFailed,
        else => error.RuntimeUnavailable,
    };
}

fn mapDirectSyncError(state: *State, err: sys_gpu.nvidia.Error) contract.BackendError {
    syncDirectPoison(state);
    return switch (err) {
        error.OutOfMemory, error.AddressSpaceExhausted => error.OutOfMemory,
        error.ContextPoisoned, error.ChannelFault => error.DeviceLost,
        error.CompletionTimeout => error.LaunchFailed,
        else => error.RuntimeUnavailable,
    };
}
