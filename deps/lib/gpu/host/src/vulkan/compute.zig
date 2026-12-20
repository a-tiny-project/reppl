const std = @import("std");
const gpu_abi = @import("gpu_abi");
const contract = @import("gpu_core").contract;
const stream_mod = @import("stream.zig");
const buffer_mod = @import("buffer.zig");
const launch_mod = @import("launch.zig");
const sequence_mod = @import("sequence.zig");
const errors = @import("errors.zig");
const state_mod = @import("state.zig");

const Allocator = std.mem.Allocator;
const BackendObjectId = contract.BackendObjectId;
const SequenceCapacity = contract.SequenceCapacity;
const SequenceRequirements = contract.SequenceRequirements;
const State = state_mod.State;

pub fn createArtifact(ptr: *anyopaque, request: contract.CompileRequest) contract.BackendError!contract.KernelArtifact {
    if (request.requested_format != .vulkan_spirv) return error.UnsupportedOperation;
    const state: *State = @ptrCast(@alignCast(ptr));
    return switch (request.payload) {
        .words_u32 => |words| createSpirvArtifact(state, request, words),
        .none => error.UnsupportedOperation,
        else => error.UnsupportedOperation,
    };
}

fn createSpirvArtifact(
    state: *State,
    request: contract.CompileRequest,
    words: []const u32,
) contract.BackendError!contract.KernelArtifact {
    if (request.kernel_name.len == 0) return error.InvalidArtifact;
    if (words.len == 0) return error.InvalidArtifact;

    var artifact = contract.KernelArtifact.init(state.allocator, .{
        .backend = .vulkan,
        .format = .vulkan_spirv,
        .entry_name = request.kernel_name,
        .argument_count = request.argument_count,
        .scalar_argument_count = request.scalar_argument_count,
        .diagnostic_id = request.diagnostic_id,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    try artifact.setOwnedWords(words);
    return artifact;
}

pub fn loadArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact) contract.BackendError!contract.LoadedArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.loadArtifact(artifact);
    if (artifact.backend != .vulkan) return error.CapabilityMismatch;
    if (artifact.format != .vulkan_spirv) return error.UnsupportedArtifactFormat;
    if (artifact.entry_name.len == 0) return error.InvalidArtifact;
    const buffer_argument_count = try artifact.bufferArgumentCount();
    if (buffer_argument_count > stream_mod.max_buffers_per_set) return error.KernelArgumentLimitExceeded;

    const words = switch (artifact.payload) {
        .words_u32 => |words| words,
        else => return error.InvalidArtifact,
    };
    if (words.len == 0) return error.InvalidArtifact;

    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);
    const entry_name = state.allocator.dupeSentinel(u8, artifact.entry_name, 0) catch return error.OutOfMemory;
    errdefer state.allocator.free(entry_name);

    const push_constants = artifact.interface.push_constants;
    if (push_constants.count != artifact.scalar_argument_count) return error.InvalidArtifact;
    const push_constant_size: u32 = push_constants.byte_size;
    var kernel = launch_mod.compile(rt, words, entry_name, buffer_argument_count, push_constant_size) catch |err| return errors.mapArtifactError(err);
    errdefer kernel.deinit();

    const id = try state.putObject(.{ .loaded_artifact = .{
        .kernel = kernel,
        .entry_name = entry_name,
        .buffer_argument_count = buffer_argument_count,
        .scalar_argument_count = artifact.scalar_argument_count,
        .push_constants = push_constants,
    } });
    return .{
        .id = id,
        .backend = .vulkan,
        .format = .vulkan_spirv,
    };
}

pub fn allocateBuffer(ptr: *anyopaque, request: contract.BufferAllocation) contract.BackendError!contract.BufferHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.allocateBuffer(request);
    if (request.byte_size == 0) return error.InvalidBuffer;
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);

    const preference: buffer_mod.MemoryPreference = switch (request.memory) {
        .device => .device,
        .upload => .upload,
    };
    var buffer = buffer_mod.DeviceBuffer.allocIn(rt, request.byte_size, preference) catch |err| return errors.mapAllocationError(err);
    errdefer buffer.deinit();

    const id = try state.putObject(.{ .buffer = buffer });
    return .{
        .id = id,
        .backend = .vulkan,
        .byte_size = request.byte_size,
        .ownership = .backend,
    };
}

pub fn createStream(ptr: *anyopaque, _: contract.StreamAllocation) contract.BackendError!contract.StreamHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.createStream();
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);

    const stream = rt.createStream() catch |err| return errors.mapRuntimeError(err);
    errdefer rt.destroyStream(stream);

    const id = try state.putObject(.{ .stream = stream });
    return .{
        .id = id,
        .backend = .vulkan,
    };
}

pub fn createEvent(ptr: *anyopaque, _: contract.EventAllocation) contract.BackendError!contract.EventHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.createEvent();
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);

    const event = rt.createEvent() catch |err| return errors.mapRuntimeError(err);
    errdefer rt.destroyEvent(event);

    const id = try state.putObject(.{ .event = event });
    return .{
        .id = id,
        .backend = .vulkan,
    };
}

pub fn writeBuffer(ptr: *anyopaque, request: contract.BufferWriteRequest) contract.BackendError!void {
    if (request.stream != null) return error.UnsupportedOperation;
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.writeBuffer(request);
    const buffer = try state.getBuffer(request.handle);
    if (request.bytes.len > buffer.size) return error.InvalidBuffer;
    buffer.copyFromHost(request.bytes) catch |err| return errors.mapAllocationError(err);
}

pub fn readBuffer(ptr: *anyopaque, request: contract.BufferReadRequest) contract.BackendError!void {
    if (request.byte_offset != 0) return error.UnsupportedOperation;
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.readBuffer(request);
    const buffer = try state.getBuffer(request.handle);
    if (request.bytes.len < buffer.size) return error.ReadBufferDestinationTooSmall;
    buffer.copyToHost(request.bytes) catch |err| return errors.mapAllocationError(err);
}

pub fn launch(ptr: *anyopaque, request: contract.LaunchRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.launch(request);
    if (request.geometry.dynamic_shared_memory_bytes != 0) return error.UnsupportedOperation;
    if (request.artifact.backend != .vulkan or request.artifact.format != .vulkan_spirv) {
        return error.CapabilityMismatch;
    }
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    const loaded_handle = request.loaded_artifact orelse return error.InvalidArtifact;
    const loaded = try state.getLoaded(loaded_handle);
    if (request.buffers.len != @as(usize, @intCast(loaded.buffer_argument_count))) {
        return error.LaunchArgumentMismatch;
    }
    if (request.scalar_arguments.len != @as(usize, @intCast(loaded.scalar_argument_count))) {
        return error.LaunchArgumentMismatch;
    }
    if (request.buffers.len > stream_mod.max_buffers_per_set) return error.LaunchArgumentMismatch;

    var push_storage: [gpu_abi.max_push_constant_bytes]u8 = undefined;
    const push_size = try loaded.push_constants.pack(request.scalar_arguments, &push_storage);

    var args: [stream_mod.max_buffers_per_set]launch_mod.StorageBinding = undefined;
    for (request.buffers, 0..) |binding, i| {
        if (binding.handle.backend != .vulkan or binding.ownership != .backend) return error.InvalidBuffer;
        const buffer = try state.getBuffer(binding.handle);
        if (binding.byte_size > buffer.size or binding.handle.byte_size != buffer.size) {
            return error.InvalidBuffer;
        }
        args[i] = .{ .buffer = buffer, .byte_size = binding.byte_size };
    }

    const stream = if (request.stream) |stream_handle|
        try state.getStream(stream_handle)
    else
        rt.defaultStream() catch |err| return errors.mapRuntimeError(err);

    var wait_events: [launch_mod.max_wait_events]*stream_mod.Event = undefined;
    const waits = try state.submitWaits(request.wait_events, &wait_events, error.LaunchArgumentMismatch);
    const signal_event = if (request.signal_event) |event_handle| try state.getEvent(event_handle) else null;

    loaded.kernel.launch(
        stream,
        args[0..request.buffers.len],
        push_storage[0..push_size],
        request.geometry.grid,
        request.geometry.threadgroup,
        waits,
        signal_event,
    ) catch |err| return errors.mapLaunchError(err);
}

pub fn sequenceRequirements(capacity: SequenceCapacity) error{Overflow}!SequenceRequirements {
    const per_dispatch = @sizeOf(sequence_mod.Dispatch) + gpu_abi.max_push_constant_bytes;
    const dispatch_record_bytes = try std.math.mul(usize, capacity.dispatches, per_dispatch);
    const per_arg = @sizeOf(launch_mod.StorageBinding) + @sizeOf(std.meta.Tag(gpu_abi.ScalarArgument));
    const argument_bytes = try std.math.mul(usize, capacity.arguments, per_arg);
    const retained_bytes = try std.math.mul(usize, capacity.dispatches, @sizeOf(sequence_mod.RecordedDispatch));
    return .{
        .record_bytes = try std.math.add(usize, dispatch_record_bytes, argument_bytes),
        .retained_bytes = retained_bytes,
    };
}

pub fn recordSequence(ptr: *anyopaque, request: contract.SequenceRecordRequest) contract.BackendError!contract.SequenceHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.recordSequence(request);
    const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
    try state.ensureObjectCapacity(1);
    _ = rt.defaultStream() catch |err|
        return contract.refuseRecordReservation(request, sequenceRequirements, "default_stream", errors.mapRuntimeError(err));
    const capacity = request.capacity;
    const native = state.allocator.alloc(sequence_mod.Dispatch, capacity.dispatches) catch
        return contract.refuseSequenceBytes(request, sequenceRequirements);
    defer state.allocator.free(native);
    const buffers = state.allocator.alloc(launch_mod.StorageBinding, capacity.arguments) catch
        return contract.refuseSequenceBytes(request, sequenceRequirements);
    defer state.allocator.free(buffers);
    const pushes = state.allocator.alloc([gpu_abi.max_push_constant_bytes]u8, capacity.dispatches) catch
        return contract.refuseSequenceBytes(request, sequenceRequirements);
    defer state.allocator.free(pushes);
    const scalar_tags = state.allocator.alloc(std.meta.Tag(gpu_abi.ScalarArgument), capacity.arguments) catch
        return contract.refuseSequenceBytes(request, sequenceRequirements);
    defer state.allocator.free(scalar_tags);
    const recorded_backing = state.allocator.alloc(sequence_mod.RecordedDispatch, capacity.dispatches) catch
        return contract.refuseSequenceBytes(request, sequenceRequirements);
    var owns_recorded = true;
    errdefer if (owns_recorded) state.allocator.free(recorded_backing);
    var buffers_used: usize = 0;
    var scalars_used: usize = 0;
    for (request.dispatches, 0..) |dispatch, index| {
        const launch_request = dispatch.launch;
        if (request.failure) |failure| failure.* = .{ .stage = .record, .dispatch_index = index, .dispatch_name = dispatch.name };
        if (launch_request.geometry.dynamic_shared_memory_bytes != 0) return error.UnsupportedOperation;
        const loaded = try state.getLoaded(launch_request.loaded_artifact orelse return error.InvalidArtifact);
        if (launch_request.buffers.len != loaded.buffer_argument_count or
            launch_request.scalar_arguments.len != loaded.scalar_argument_count) return error.LaunchArgumentMismatch;
        const push_size = try loaded.push_constants.pack(launch_request.scalar_arguments, &pushes[index]);
        const dispatch_buffers = buffers[buffers_used..][0..launch_request.buffers.len];
        buffers_used += launch_request.buffers.len;
        for (launch_request.buffers, 0..) |binding, i| {
            if (binding.ownership != .backend) return error.InvalidBuffer;
            const buffer = try state.getBuffer(binding.handle);
            if (binding.byte_size > buffer.size or binding.handle.byte_size != buffer.size) return error.InvalidBuffer;
            dispatch_buffers[i] = .{ .buffer = buffer, .byte_size = binding.byte_size };
        }
        const dispatch_tags = scalar_tags[scalars_used..][0..launch_request.scalar_arguments.len];
        scalars_used += launch_request.scalar_arguments.len;
        for (launch_request.scalar_arguments, dispatch_tags) |sc, *tag_slot| {
            tag_slot.* = std.meta.activeTag(sc);
        }
        native[index] = .{
            .kernel = &loaded.kernel,
            .buffers = dispatch_buffers,
            .push_constants = pushes[index][0..push_size],
            .push_layout = loaded.push_constants,
            .scalar_tags = dispatch_tags,
            .grid = launch_request.geometry.grid,
            .threadgroup = launch_request.geometry.threadgroup,
        };
    }
    var failed_index: ?usize = null;
    var sequence = sequence_mod.Sequence.recordWithStorage(
        rt,
        native[0..request.dispatches.len],
        state.allocator,
        recorded_backing,
        &failed_index,
    ) catch |err| {
        if (request.failure) |failure| failure.* = .{
            .stage = .record,
            .dispatch_index = failed_index,
            .dispatch_name = if (failed_index) |index| request.dispatches[index].name else null,
        };
        return errors.mapLaunchError(err);
    };
    owns_recorded = false;
    errdefer sequence.deinit();
    const id = state.putObject(.{ .sequence = sequence }) catch |err|
        return contract.refuseRecordReservation(request, sequenceRequirements, "object_table", err);
    return .{ .id = id, .backend = .vulkan };
}

pub fn submitSequence(ptr: *anyopaque, request: contract.SequenceSubmitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.submitSequence(request);
    const object = state.objects.getPtr(request.sequence.id) orelse return error.InvalidArtifact;
    const sequence = switch (object.*) {
        .sequence => |*value| value,
        else => return error.InvalidArtifact,
    };
    const stream = try state.submitStream(request.stream);
    var wait_storage: [launch_mod.max_wait_events]*stream_mod.Event = undefined;
    const waits = try state.submitWaits(request.wait_events, &wait_storage, error.LaunchArgumentMismatch);
    const signal = if (request.signal_event) |handle| try state.getEvent(handle) else null;
    if (request.scalar_patches.len != 0) {
        var failed_dispatch: usize = 0;
        sequence.validateAndPatch(request.scalar_patches, &failed_dispatch) catch |err| switch (err) {
            error.LaunchArgumentMismatch => {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = failed_dispatch };
                return error.LaunchArgumentMismatch;
            },
            else => |vk_err| return errors.mapLaunchError(vk_err),
        };
    }
    sequence.submit(stream, waits, signal) catch |err| return errors.mapLaunchError(err);
}

pub fn synchronize(ptr: *anyopaque, request: contract.SyncRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.synchronize(request);
    switch (request.scope) {
        .default_stream => {
            const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
            const stream = rt.defaultStream() catch |err| return errors.mapRuntimeError(err);
            stream.synchronize() catch |err| return errors.mapRuntimeError(err);
        },
        .device => {
            const rt = state.runtime.ptr() orelse return error.RuntimeUnavailable;
            rt.synchronize() catch |err| return errors.mapRuntimeError(err);
        },
        .stream => {
            const stream = try state.getStream(request.stream.?);
            stream.synchronize() catch |err| return errors.mapRuntimeError(err);
        },
        .event => {
            const event = try state.getEvent(request.event.?);
            if (!event.recorded) return error.InvalidEvent;
            event.synchronize() catch |err| return errors.mapRuntimeError(err);
        },
    }
}

pub fn queryEvent(ptr: *anyopaque, request: contract.EventQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.queryEvent(request);
    const event = try state.getEvent(request.event);
    if (!event.recorded) return false;
    return event.query() catch |err| return errors.mapRuntimeError(err);
}

pub fn recordEvent(ptr: *anyopaque, request: contract.EventRecordRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.recordEvent(request);
    const stream = try state.getStream(request.stream);
    const event = try state.getEvent(request.event);
    event.record(stream) catch |err| return errors.mapRuntimeError(err);
}

pub fn elapsedEventNs(ptr: *anyopaque, request: contract.EventElapsedRequest) contract.BackendError!u64 {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| return client.elapsedEventNs(request);
    const start = try state.getEvent(request.start);
    const end = try state.getEvent(request.end);
    return end.elapsedNs(start) catch |err| return errors.mapElapsedEventError(err);
}

pub fn destroyObject(ptr: *anyopaque, id: BackendObjectId) void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.broker) |client| {
        client.destroyObject(id);
        return;
    }
    if (state.objects.remove(id)) |removed| {
        var object = removed;
        state.deinitObject(&object);
    }
}

pub fn deinitHandle(ptr: *anyopaque, allocator: Allocator) void {
    _ = allocator;
    const state: *State = @ptrCast(@alignCast(ptr));
    state.deinit();
}
