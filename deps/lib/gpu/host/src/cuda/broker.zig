const gpu_abi = @import("gpu_abi");

const gpu_core = @import("gpu_core");
const contract = gpu_core.contract;
const common = @import("common.zig");

const BackendObjectId = common.BackendObjectId;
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
    return state.runtime.brokerConstPtr().?.directInspect(kind, id);
}

fn directPrepare(ptr: *anyopaque, tuple: *gpu_core.direct.Tuple) gpu_core.direct.Error!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerConstPtr().?.directPrepare(tuple);
}

fn directLaunch(
    ptr: *anyopaque,
    tuple: *const gpu_core.direct.Tuple,
    stream_ref: ?gpu_core.direct.ObjectRef,
) gpu_core.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.directLaunch(tuple, stream_ref);
}

fn directFill(
    ptr: *anyopaque,
    object: gpu_core.direct.ObjectRef,
    pattern: u32,
    stream_ref: ?gpu_core.direct.ObjectRef,
) gpu_core.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.directFill(object, pattern, stream_ref);
}

fn directWrite(
    ptr: *anyopaque,
    object: gpu_core.direct.ObjectRef,
    bytes: []const u8,
    stream_ref: ?gpu_core.direct.ObjectRef,
) gpu_core.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.directWrite(object, bytes, stream_ref);
}

fn directComplete(ptr: *anyopaque, stream_ref: ?gpu_core.direct.ObjectRef) anyerror!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.directComplete(stream_ref, state.direct_guard.service.?.prefix.attempted_writes != 0);
}

fn destroyObject(ptr: *anyopaque, id: BackendObjectId) void {
    const state: *State = @ptrCast(@alignCast(ptr));
    state.direct_guard.mutable(id) catch @panic("destroy of retained CUDA object");
    state.runtime.brokerPtr().?.destroyObject(id);
}

pub const direct_vtable: gpu_core.direct.Adapter.VTable = .{
    .inspect = directInspect,
    .prepare = directPrepare,
    .launch = directLaunch,
    .fill = directFill,
    .write = directWrite,
    .complete = directComplete,
    .destroy = destroyObject,
};

fn queryCapabilities(ptr: *anyopaque) contract.BackendError!contract.BackendCapabilities {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerConstPtr().?.capabilities();
}

fn loadArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact) contract.BackendError!contract.LoadedArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.loadArtifact(artifact, &state.artifact_load_failure);
}

fn queryBodyResources(ptr: *anyopaque, loaded: contract.LoadedArtifact, geometry: gpu_abi.LaunchGeometry) contract.BackendError!gpu_core.body.Resources {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.queryBodyResources(loaded, geometry);
}

fn validateLoadedArtifact(ptr: *anyopaque, artifact: *const contract.KernelArtifact, loaded: contract.LoadedArtifact) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.validateLoadedArtifact(artifact, loaded);
}

fn allocateBuffer(ptr: *anyopaque, request: contract.BufferAllocation) contract.BackendError!contract.BufferHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.allocateBuffer(request);
}

fn createStream(ptr: *anyopaque, request: contract.StreamAllocation) contract.BackendError!contract.StreamHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.createStream(request);
}

fn createEvent(ptr: *anyopaque, _: contract.EventAllocation) contract.BackendError!contract.EventHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.createEvent();
}

fn writeBuffer(ptr: *anyopaque, request: contract.BufferWriteRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.writeBuffer(request);
}

fn fillBuffer(ptr: *anyopaque, request: contract.BufferFillRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.fillBuffer(request);
}

fn readBuffer(ptr: *anyopaque, request: contract.BufferReadRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.readBuffer(request);
}

fn launch(ptr: *anyopaque, request: contract.LaunchRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.launch(request);
}

fn recordSequence(ptr: *anyopaque, request: contract.SequenceRecordRequest) contract.BackendError!contract.SequenceHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.recordSequence(request);
}

fn submitSequence(ptr: *anyopaque, request: contract.SequenceSubmitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.submitSequence(request);
}

fn synchronize(ptr: *anyopaque, request: contract.SyncRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.synchronize(request);
}

fn queryEvent(ptr: *anyopaque, request: contract.EventQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.queryEvent(request);
}

fn queryStream(ptr: *anyopaque, request: contract.StreamQueryRequest) contract.BackendError!bool {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.queryStream(request);
}

fn recordEvent(ptr: *anyopaque, request: contract.EventRecordRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.recordEvent(request);
}

fn waitEvents(ptr: *anyopaque, request: contract.StreamWaitRequest) contract.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.waitEvents(request);
}

fn elapsedEventNs(ptr: *anyopaque, request: contract.EventElapsedRequest) contract.BackendError!u64 {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.runtime.brokerPtr().?.elapsedEventNs(request);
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
    .destroy_object = destroyObject,
    .deinit = common.deinitHandle,
};
