const std = @import("std");
const gpu_abi = @import("gpu_abi");
const builtin = @import("builtin");
const sys = @import("sys");
const sys_gpu = @import("gpu_driver");

const gpu_core = @import("gpu_core");
const contract = gpu_core.contract;
const broker_mod = @import("../broker/root.zig");
const object_table_mod = @import("gpu_core").object_table;
const ptx_cache = @import("gpu_cache").ptx_cache;
const runtime_root = @import("../runtime/root.zig");

const driver_mode = @import("driver.zig");
const direct_mode = @import("direct.zig");
const broker_mode = @import("broker.zig");

pub const driver_mod = sys_gpu.cuda;
pub const runtime_mod = runtime_root.cuda.runtime;
pub const direct_mod = runtime_root.cuda.direct;
pub const dmabuf_mod = runtime_root.cuda.dmabuf;
pub const cubin_format = runtime_root.cuda.cubin;

pub const dmabuf = dmabuf_mod;

pub const DmabufError = contract.BackendError || error{
    NoDmabufDevice,
    DeviceMismatch,
    NoSharedModifier,
    RenderNodeUnavailable,
    Timeout,
};

pub const DmabufTargetDesc = struct {
    width: u32,
    height: u32,
    format: contract.TextureFormat,
    modifiers: []const u64,
    image_count: u32,
    device: ?sys.drm.DeviceNumber = null,
    backing: dmabuf_mod.BackingMode = .auto,
    prefer_linear: bool = false,
    attach_implicit_fence: bool = true,
};

pub const DmabufImage = struct {
    dmabuf: dmabuf_mod.Dmabuf,
    timeline_fd: i32,
};

pub const DmabufFrame = struct {
    index: u32,
    acquire_point: u64,
    release_point: u64,
};

pub const DmabufCopyOptions = struct {
    row_stride_pixels: u32 = 0,
    wait_stream: ?contract.StreamHandle = null,
    wait_event: ?contract.EventHandle = null,
    wait_sync_file: ?i32 = null,
};

pub const Allocator = std.mem.Allocator;
pub const SequenceCapacity = contract.SequenceCapacity;
pub const SequenceRequirements = contract.SequenceRequirements;
pub const BackendObjectId = contract.BackendObjectId;
pub const Runtime = runtime_mod.Runtime;
pub const DirectRuntime = direct_mod.DirectRuntime;
pub const ObjectTable = object_table_mod.ObjectTable(Object);

pub const ObjectSlot = ObjectTable.Slot;

pub const env_cuda_backend = "TINY_GPU_CUDA_BACKEND";
pub const max_objects: usize = object_table_mod.max_capacity;
pub const default_max_objects: usize = 4096;
pub const default_ptx_scratch_bytes: usize = 1024 * 1024;
pub const max_ptx_scratch_bytes: usize = ptx_cache.max_cubin_bytes;
pub const max_ptx_error_log_bytes: usize = 1024;

pub const BackendMode = enum {
    auto,
    direct,
    broker,
    driver,
};

pub const CapacityClass = enum {
    objects,
    ptx_scratch_bytes,
    kernels,
    streams,
    events,
    sequences,
    sequence_dispatches,
    sequence_param_bytes,
    sequence_scalars,
    slabs,
    ranges,
    allocations,
};

pub const CapacityDetail = struct {
    class: CapacityClass,
    limit: usize,
    used: usize,
    requested: usize,
};

pub const Limits = struct {
    max_objects: usize = default_max_objects,
    ptx_scratch_bytes: usize = default_ptx_scratch_bytes,
    ptx_cache: ptx_cache.Limits = .{},
    direct: direct_mod.Limits = .{},
};

pub const Requirements = struct {
    state_bytes: usize,
    object_table_bytes: usize,
    ptx_scratch_bytes: usize,
    ptx_cache_bytes: usize,
    ptx_cache_slot_bytes: usize,
    ptx_cache_storage_bytes: usize,
    direct: direct_mod.Requirements,
    host_reserved_bytes: usize,
    device_staging_bytes: usize,
    device_sequence_control_bytes: usize,
    driver_private_bytes: enum { unmeasured } = .unmeasured,
};

pub const Options = struct {
    limits: Limits = .{},
    object_slots: ?[]ObjectSlot = null,
};

pub const DirectPtxPolicy = union(enum) {
    auto,
    required,
    borrowed: *ptx_cache.Cache,
    disabled,
};

pub const DirectPtxCompilerOptions = struct {
    cache_dir: ptx_cache.CacheDir = .default,
    corrupt_disk_policy: ptx_cache.CorruptDiskPolicy = .recompile,
    backend: ptx_cache.compiler.BackendPreference = .auto,
    ptxjit_path_override: ?[]const u8 = null,
    ptxas_path_override: ?[]const u8 = null,
    helper_path_override: ?[]const u8 = null,
    compiler_identity_override: ?[]const u8 = null,
    custom_compiler: ?ptx_cache.compiler.CustomCompiler = null,
};

pub const DirectOptions = struct {
    limits: Limits = .{},
    backend_mode: BackendMode = .auto,
    ptx: DirectPtxPolicy = .auto,
    ptx_compiler: DirectPtxCompilerOptions = .{},
    object_slots: ?[]ObjectSlot = null,
    ptx_scratch: ?[]u8 = null,
};

pub fn requirements(limits: Limits) error{ Overflow, CapacityExceeded }!Requirements {
    if (limits.max_objects > max_objects or limits.ptx_scratch_bytes > max_ptx_scratch_bytes) {
        return error.CapacityExceeded;
    }
    const direct_req = try direct_mod.requirements(limits.direct);
    const object_table_bytes = try ObjectTable.slotBytes(limits.max_objects);
    const cache_enabled = limits.ptx_cache.max_memory_entries != 0 and limits.ptx_cache.max_memory_bytes != 0;
    const ptx_cache_slot_bytes: usize = if (cache_enabled)
        try std.math.mul(usize, limits.ptx_cache.max_memory_entries, @sizeOf(ptx_cache.memory.Slot))
    else
        0;
    const ptx_cache_storage_bytes: usize = if (cache_enabled) limits.ptx_cache.max_memory_bytes else 0;
    const ptx_cache_bytes: usize = @sizeOf(ptx_cache.Cache);
    var host_reserved_bytes = try std.math.add(usize, @sizeOf(State), object_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, limits.ptx_scratch_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, ptx_cache_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, ptx_cache_slot_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, ptx_cache_storage_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, direct_req.host_reserved_bytes);
    return .{
        .state_bytes = @sizeOf(State),
        .object_table_bytes = object_table_bytes,
        .ptx_scratch_bytes = limits.ptx_scratch_bytes,
        .ptx_cache_bytes = ptx_cache_bytes,
        .ptx_cache_slot_bytes = ptx_cache_slot_bytes,
        .ptx_cache_storage_bytes = ptx_cache_storage_bytes,
        .direct = direct_req,
        .host_reserved_bytes = host_reserved_bytes,
        .device_staging_bytes = direct_req.staging_device_bytes,
        .device_sequence_control_bytes = direct_req.sequence_control_device_bytes,
    };
}

pub const DirectPtxCache = union(enum) {
    none,
    disabled,
    unavailable,
    borrowed: *ptx_cache.Cache,
    owned: *ptx_cache.Cache,

    pub fn ptr(self: *DirectPtxCache) ?*ptx_cache.Cache {
        return switch (self.*) {
            .borrowed, .owned => |cache| cache,
            .none, .disabled, .unavailable => null,
        };
    }

    pub fn constPtr(self: *const DirectPtxCache) ?*const ptx_cache.Cache {
        return switch (self.*) {
            .borrowed, .owned => |cache| cache,
            .none, .disabled, .unavailable => null,
        };
    }

    pub fn isAvailable(self: *const DirectPtxCache) bool {
        return self.constPtr() != null;
    }

    pub fn deinit(self: *DirectPtxCache, allocator: Allocator) void {
        switch (self.*) {
            .owned => |cache| {
                cache.deinit();
                allocator.destroy(cache);
            },
            .none, .disabled, .unavailable, .borrowed => {},
        }
        self.* = .none;
    }
};

pub const RuntimeStorage = union(enum) {
    none,
    borrowed: *Runtime,
    owned: Runtime,
    direct: *DirectRuntime,
    broker: *broker_mod.client.CudaClient,

    pub fn ptr(self: *RuntimeStorage) ?*Runtime {
        return switch (self.*) {
            .none, .direct, .broker => null,
            .borrowed => |runtime| runtime,
            .owned => |*runtime| runtime,
        };
    }

    pub fn constPtr(self: *const RuntimeStorage) ?*const Runtime {
        return switch (self.*) {
            .none, .direct, .broker => null,
            .borrowed => |runtime| runtime,
            .owned => |*runtime| runtime,
        };
    }

    pub fn directPtr(self: *RuntimeStorage) ?*DirectRuntime {
        return switch (self.*) {
            .direct => |runtime| runtime,
            else => null,
        };
    }

    pub fn directConstPtr(self: *const RuntimeStorage) ?*const DirectRuntime {
        return switch (self.*) {
            .direct => |runtime| runtime,
            else => null,
        };
    }

    pub fn brokerPtr(self: *RuntimeStorage) ?*broker_mod.client.CudaClient {
        return switch (self.*) {
            .broker => |client| client,
            else => null,
        };
    }

    pub fn brokerConstPtr(self: *const RuntimeStorage) ?*const broker_mod.client.CudaClient {
        return switch (self.*) {
            .broker => |client| client,
            else => null,
        };
    }

    pub fn deinit(self: *RuntimeStorage) void {
        switch (self.*) {
            .none, .borrowed => {},
            .owned => |*runtime| runtime.deinit(),
            .direct => |runtime| runtime.deinit(),
            .broker => |client| client.deinit(),
        }
        self.* = .none;
    }
};

pub fn platformSupported() bool {
    return driver_mod.platformSupported() or sys_gpu.nvidia.supported;
}

pub const BrokerLaunchRequest = struct {
    loaded_artifact: contract.LoadedArtifact,
    buffers: []const contract.BufferBinding,
    scalar_arguments: []const gpu_abi.ScalarArgument = &.{},
    argument_order: ?[]const gpu_core.PhysicalArgument = null,
    geometry: gpu_abi.LaunchGeometry,
    stream: ?contract.StreamHandle = null,
    wait_events: []const contract.EventHandle = &.{},
    signal_event: ?contract.EventHandle = null,
};

pub const broker_staging_slot_count: usize = 8;
pub const broker_staging_slot_bytes: usize = 2 * 1024 * 1024;
pub const broker_staging_total_bytes: usize = broker_staging_slot_count * broker_staging_slot_bytes;

pub const BrokerStaging = struct {
    bytes: []u8,
    events: [broker_staging_slot_count]*runtime_mod.Event,
    active_mask: u8 = 0,
};

pub const DeviceIdentity = struct {
    handle: i32,
    name: []const u8,
    major: i32,
    minor: i32,
};

pub const LoadedKernel = struct {
    module: *runtime_mod.Module,
    kernel: runtime_mod.Kernel,
    entry_name: [:0]u8,
    argument_count: u32,
    scalar_argument_count: u32,
    interface: gpu_abi.Interface,
};

pub const DirectArtifact = struct {
    kernel: *direct_mod.DirectLoadedKernel,
    format: gpu_abi.ArtifactFormat,
    source_digest: [32]u8,
    source_len: usize,
    source_identity: u64,
    source_address: usize,

    pub fn holdsPayload(self: *const DirectArtifact, artifact: *const contract.KernelArtifact, image: []const u8) bool {
        return self.source_identity != 0 and
            artifact.payload_ownership == .owned and
            artifact.payload_identity == self.source_identity and
            @intFromPtr(image.ptr) == self.source_address and
            image.len == self.source_len;
    }
};

pub const CudaDmabufTarget = struct {
    target: dmabuf_mod.Target,
    broken: bool = false,
};

pub const DriverSequence = struct {
    allocator: Allocator,
    graph: runtime_mod.Graph,
    dispatches: []runtime_mod.GraphDispatch,
    dispatch_scalar_offsets: []u32,
    dispatch_scalar_counts: []u16,
    args: []runtime_mod.KernelArg,
    scalar_arg_indices: []u32,
    dispatch_count: usize,
    patched: bool = false,

    pub fn deinit(self: *DriverSequence) void {
        self.graph.deinit();
        self.allocator.free(self.dispatches);
        self.allocator.free(self.dispatch_scalar_offsets);
        self.allocator.free(self.dispatch_scalar_counts);
        self.allocator.free(self.args);
        self.allocator.free(self.scalar_arg_indices);
        self.* = undefined;
    }
};

pub const Object = union(enum) {
    loaded_artifact: LoadedKernel,
    sequence: DriverSequence,
    buffer: runtime_mod.DeviceBuffer,
    stream: *runtime_mod.Stream,
    event: *runtime_mod.Event,
    direct_artifact: DirectArtifact,
    direct_sequence: *direct_mod.DirectSequence,
    direct_buffer: direct_mod.DirectBuffer,
    direct_stream: *direct_mod.DirectStream,
    direct_event: *direct_mod.DirectEvent,
    direct_dmabuf_target: *CudaDmabufTarget,
};

pub fn stateFromHandle(handle: contract.BackendHandle) ?*State {
    if (handle.kind != .cuda) return null;
    if (handle.vtable != &driver_mode.vtable and
        handle.vtable != &direct_mode.vtable and
        handle.vtable != &broker_mode.vtable)
    {
        return null;
    }
    return @ptrCast(@alignCast(handle.ptr));
}

pub const State = struct {
    allocator: Allocator,
    runtime: RuntimeStorage = .none,
    artifact_load_failure: ?contract.ArtifactLoadFailure = null,
    capacity_detail: ?CapacityDetail = null,
    direct_guard: gpu_core.direct.Guard = .{},
    objects: ObjectTable = .{},
    broker_staging: ?BrokerStaging = null,
    direct_ptx: DirectPtxCache = .none,
    ptx_scratch: []u8 = &.{},
    owns_ptx_scratch: bool = false,
    ptx_error_log_buf: [max_ptx_error_log_bytes]u8 = undefined,
    ptx_error_log_len: usize = 0,

    pub fn initEmpty(allocator: Allocator) contract.BackendError!State {
        return initEmptyWithOptions(allocator, .{});
    }

    pub fn initEmptyWithOptions(allocator: Allocator, options: Options) contract.BackendError!State {
        _ = try requirements(options.limits);
        const objects = try initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        return .{
            .allocator = allocator,
            .objects = objects,
        };
    }

    pub fn initDriverDevice(allocator: Allocator, device_ordinal: i32) contract.BackendError!State {
        return initDriverDeviceWith(allocator, device_ordinal, .{});
    }

    pub fn initDriverDeviceWith(
        allocator: Allocator,
        device_ordinal: i32,
        options: Options,
    ) contract.BackendError!State {
        if (comptime !builtin.link_libc) return error.RuntimeUnavailable;
        _ = try requirements(options.limits);
        if (options.object_slots) |slots| {
            if (slots.len < options.limits.max_objects) return error.CapacityExceeded;
        }
        var runtime = Runtime.init(allocator, device_ordinal) catch |err| {
            return driver_mode.mapRuntimeInitError(err);
        };
        errdefer runtime.deinit();
        const objects = try initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        return .{
            .allocator = allocator,
            .runtime = .{ .owned = runtime },
            .objects = objects,
        };
    }

    pub fn initDevice(allocator: Allocator, device_ordinal: i32) contract.BackendError!State {
        return initDeviceWith(allocator, device_ordinal, .{});
    }

    pub fn initDeviceWith(
        allocator: Allocator,
        device_ordinal: i32,
        options: DirectOptions,
    ) contract.BackendError!State {
        _ = try requirements(options.limits);
        if (options.object_slots) |slots| {
            if (slots.len < options.limits.max_objects) return error.CapacityExceeded;
        }
        if (options.ptx_scratch) |scratch| {
            if (scratch.len < options.limits.ptx_scratch_bytes) return error.CapacityExceeded;
        }
        if (device_ordinal < 0) return error.RuntimeUnavailable;
        const mode = try resolveBackendMode(options.backend_mode);
        switch (mode) {
            .direct => return initDirectDeviceWith(allocator, device_ordinal, options),
            .broker => {
                if (comptime builtin.os.tag != .linux) return error.RuntimeUnavailable;
                if (hasCustomBrokerIncompatibleOptions(options)) return error.UnsupportedOperation;
                const client = try broker_mod.client.CudaClient.init(allocator, device_ordinal);
                return .{
                    .allocator = allocator,
                    .runtime = .{ .broker = client },
                };
            },
            .driver => {
                if (comptime !builtin.link_libc) return error.RuntimeUnavailable;
                if (hasCustomDirectOnlyOptions(options)) return error.UnsupportedOperation;
                return initDriverDeviceWith(allocator, device_ordinal, .{
                    .limits = options.limits,
                    .object_slots = options.object_slots,
                });
            },
            .auto => {
                if (comptime sys_gpu.nvidia.supported) {
                    if (initDirectDeviceWith(allocator, device_ordinal, options)) |state| {
                        return state;
                    } else |err| {
                        if (err != error.RuntimeUnavailable or hasCustomDirectOnlyOptions(options)) {
                            return err;
                        }
                    }
                }
                if (comptime builtin.link_libc) {
                    if (!hasCustomDirectOnlyOptions(options)) {
                        return initDriverDeviceWith(allocator, device_ordinal, .{
                            .limits = options.limits,
                            .object_slots = options.object_slots,
                        });
                    }
                } else if (comptime builtin.os.tag == .linux) {
                    if (!hasCustomBrokerIncompatibleOptions(options)) {
                        const client = try broker_mod.client.CudaClient.init(allocator, device_ordinal);
                        return .{
                            .allocator = allocator,
                            .runtime = .{ .broker = client },
                        };
                    }
                }
                return error.RuntimeUnavailable;
            },
        }
    }

    pub fn initDirectDevice(allocator: Allocator, device_ordinal: i32) contract.BackendError!State {
        return initDirectDeviceWith(allocator, device_ordinal, .{});
    }

    pub fn initDirectDeviceWith(
        allocator: Allocator,
        device_ordinal: i32,
        options: DirectOptions,
    ) contract.BackendError!State {
        _ = try requirements(options.limits);
        if (options.object_slots) |slots| {
            if (slots.len < options.limits.max_objects) return error.CapacityExceeded;
        }
        if (options.ptx_scratch) |scratch| {
            if (scratch.len < options.limits.ptx_scratch_bytes) return error.CapacityExceeded;
        }

        const runtime = DirectRuntime.initWith(allocator, device_ordinal, options.limits.direct) catch |err| {
            return direct_mode.mapDirectInitError(err);
        };
        errdefer runtime.deinit();

        var objects = try initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        errdefer objects.deinit(allocator);

        var direct_ptx = try direct_mode.initDirectPtxCache(
            allocator,
            options.limits.ptx_cache,
            options.ptx,
            options.ptx_compiler,
        );
        errdefer direct_ptx.deinit(allocator);

        var ptx_scratch: []u8 = &.{};
        var owns_ptx_scratch = false;
        if (direct_ptx.isAvailable()) {
            if (options.ptx_scratch) |scratch| {
                ptx_scratch = scratch[0..options.limits.ptx_scratch_bytes];
            } else if (options.limits.ptx_scratch_bytes != 0) {
                ptx_scratch = allocator.alloc(u8, options.limits.ptx_scratch_bytes) catch return error.OutOfMemory;
                owns_ptx_scratch = true;
            }
        }
        errdefer if (owns_ptx_scratch and ptx_scratch.len != 0) allocator.free(ptx_scratch);

        return .{
            .allocator = allocator,
            .runtime = .{ .direct = runtime },
            .objects = objects,
            .direct_ptx = direct_ptx,
            .ptx_scratch = ptx_scratch,
            .owns_ptx_scratch = owns_ptx_scratch,
        };
    }

    pub fn initWithRuntime(allocator: Allocator, runtime: ?*Runtime) contract.BackendError!State {
        return initWithRuntimeOptions(allocator, runtime, .{});
    }

    pub fn initWithRuntimeOptions(
        allocator: Allocator,
        runtime: ?*Runtime,
        options: Options,
    ) contract.BackendError!State {
        _ = try requirements(options.limits);
        const objects = try initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        return .{
            .allocator = allocator,
            .runtime = if (runtime) |rt| .{ .borrowed = rt } else .none,
            .objects = objects,
        };
    }

    pub fn deinit(self: *State) void {
        self.tryDeinit() catch @panic("CUDA State still owns a direct invocation service");
    }

    pub fn tryDeinit(self: *State) gpu_core.direct.Error!void {
        try self.direct_guard.destroyable();
        self.direct_guard.closed = true;
        self.brokerDeinitStaging();
        var it = self.objects.iterator();
        while (it.next()) |object| {
            deinitObject(self.allocator, object);
        }
        self.objects.deinit(self.allocator);
        self.direct_ptx.deinit(self.allocator);
        if (self.owns_ptx_scratch and self.ptx_scratch.len != 0) {
            self.allocator.free(self.ptx_scratch);
        }
        self.ptx_scratch = &.{};
        self.owns_ptx_scratch = false;
        self.ptx_error_log_len = 0;
        self.runtime.deinit();
    }

    pub fn activeBackendMode(self: *const State) ?BackendMode {
        return switch (self.runtime) {
            .none => null,
            .direct => .direct,
            .broker => .broker,
            .borrowed, .owned => .driver,
        };
    }

    pub fn directRuntime(self: *State) ?*DirectRuntime {
        return self.runtime.directPtr();
    }

    pub fn directRuntimeConst(self: *const State) ?*const DirectRuntime {
        return self.runtime.directConstPtr();
    }

    pub fn directFaultSyndrome(self: *const State) ?sys_gpu.nvidia.FaultSyndrome {
        const drt = self.runtime.directConstPtr() orelse return null;
        return drt.lastFault();
    }

    pub fn directEventDescriptor(self: *const State) ?sys_gpu.nvidia.Descriptor {
        const drt = self.runtime.directConstPtr() orelse return null;
        return drt.eventDescriptor();
    }

    pub fn directSlabObservation(self: *const State) ?runtime_root.cuda.slab.Observation {
        const drt = self.runtime.directConstPtr() orelse return null;
        return drt.slabObservation();
    }

    pub fn directMemoryInfo(self: *State) ?sys_gpu.nvidia.device.MemoryInfo {
        const drt = self.runtime.directPtr() orelse return null;
        return drt.memoryInfo() catch null;
    }

    pub fn directTelemetry(self: *State) ?sys_gpu.nvidia.device.Telemetry {
        const drt = self.runtime.directPtr() orelse return null;
        return drt.telemetry() catch null;
    }

    pub fn directSequence(self: *const State, sequence_handle: contract.SequenceHandle) ?*const direct_mod.DirectSequence {
        if (sequence_handle.backend != .cuda) return null;
        const object = self.objects.getConstPtr(sequence_handle.id) orelse return null;
        return switch (object.*) {
            .direct_sequence => |seq| seq,
            else => null,
        };
    }

    pub fn directBuffer(self: *const State, buffer_handle: contract.BufferHandle) ?*const direct_mod.DirectBuffer {
        if (buffer_handle.backend != .cuda) return null;
        const object = self.objects.getConstPtr(buffer_handle.id) orelse return null;
        return switch (object.*) {
            .direct_buffer => |*buffer| buffer,
            else => null,
        };
    }

    pub fn directStream(self: *const State, stream_handle: contract.StreamHandle) ?*const direct_mod.DirectStream {
        if (stream_handle.backend != .cuda) return null;
        const object = self.objects.getConstPtr(stream_handle.id) orelse return null;
        return switch (object.*) {
            .direct_stream => |stream| stream,
            else => null,
        };
    }

    pub fn directEvent(self: *const State, event_handle: contract.EventHandle) ?*const direct_mod.DirectEvent {
        if (event_handle.backend != .cuda) return null;
        const object = self.objects.getConstPtr(event_handle.id) orelse return null;
        return switch (object.*) {
            .direct_event => |event| event,
            else => null,
        };
    }

    pub fn dmabufRenderNode(self: *const State) ?sys.drm.DeviceNumber {
        return direct_mode.dmabufRenderNode(self);
    }

    pub fn dmabufColorModifiers(self: *const State, format: contract.TextureFormat, out: []u64) usize {
        return direct_mode.dmabufColorModifiers(self, format, out);
    }

    pub fn createDmabufTarget(self: *State, desc: DmabufTargetDesc) DmabufError!BackendObjectId {
        return direct_mode.createDmabufTarget(self, desc);
    }

    pub fn destroyDmabufTarget(self: *State, id: BackendObjectId) DmabufError!void {
        return direct_mode.destroyDmabufTarget(self, id);
    }

    pub fn dmabufImage(self: *State, id: BackendObjectId, index: u32) DmabufError!DmabufImage {
        return direct_mode.dmabufImage(self, id, index);
    }

    pub fn dmabufImageCount(self: *State, id: BackendObjectId) DmabufError!u32 {
        return direct_mode.dmabufImageCount(self, id);
    }

    pub fn dmabufNextIndex(self: *State, id: BackendObjectId) DmabufError!u32 {
        return direct_mode.dmabufNextIndex(self, id);
    }

    pub fn dmabufSignalledPoint(self: *State, id: BackendObjectId, index: u32) DmabufError!u64 {
        return direct_mode.dmabufSignalledPoint(self, id, index);
    }

    pub fn beginDmabufFrame(self: *State, id: BackendObjectId, deadline_ns: i64) DmabufError!DmabufFrame {
        return direct_mode.beginDmabufFrame(self, id, deadline_ns);
    }

    pub fn submitDmabufBufferCopy(
        self: *State,
        id: BackendObjectId,
        frame: DmabufFrame,
        source: contract.BufferHandle,
        row_stride_pixels: u32,
    ) DmabufError!void {
        return direct_mode.submitDmabufBufferCopyWithOptions(self, id, frame, source, .{
            .row_stride_pixels = row_stride_pixels,
        });
    }

    pub fn submitDmabufBufferCopyWithOptions(
        self: *State,
        id: BackendObjectId,
        frame: DmabufFrame,
        source: contract.BufferHandle,
        options: DmabufCopyOptions,
    ) DmabufError!void {
        return direct_mode.submitDmabufBufferCopyWithOptions(self, id, frame, source, options);
    }

    pub fn abandonDmabufFrame(self: *State, id: BackendObjectId, frame: DmabufFrame) DmabufError!void {
        return direct_mode.abandonDmabufFrame(self, id, frame);
    }

    pub fn reclaimDmabufFrame(self: *State, id: BackendObjectId, frame: DmabufFrame) DmabufError!void {
        return direct_mode.reclaimDmabufFrame(self, id, frame);
    }

    pub fn getDirectDmabufTarget(self: *State, id: BackendObjectId) contract.BackendError!*CudaDmabufTarget {
        const object = self.objects.getPtr(id) orelse return error.InvalidTexture;
        return switch (object.*) {
            .direct_dmabuf_target => |held| held,
            else => error.InvalidTexture,
        };
    }

    pub fn capacityFailure(self: *const State) ?CapacityDetail {
        return self.capacity_detail;
    }

    pub fn objectCount(self: *const State) usize {
        return self.objects.count();
    }

    pub fn objectCapacity(self: *const State) usize {
        return self.objects.capacity();
    }

    pub fn directPtxCache(self: *State) ?*ptx_cache.Cache {
        return self.direct_ptx.ptr();
    }

    pub fn directPtxBackend(self: *const State) ?ptx_cache.compiler.ResolvedBackend {
        const cache = self.direct_ptx.constPtr() orelse return null;
        return cache.resolvedBackend();
    }

    pub fn lastPtxErrorLog(self: *const State) []const u8 {
        return self.ptx_error_log_buf[0..self.ptx_error_log_len];
    }

    pub fn handle(self: *State) contract.BackendHandle {
        return .{
            .ptr = self,
            .vtable = switch (self.runtime) {
                .none, .borrowed, .owned => &driver_mode.vtable,
                .direct => &direct_mode.vtable,
                .broker => &broker_mode.vtable,
            },
            .kind = .cuda,
        };
    }

    pub fn deviceIdentity(self: *const State) ?DeviceIdentity {
        return switch (self.runtime) {
            .none => null,
            .borrowed => |rt| .{
                .handle = rt.device.handle,
                .name = rt.device.name(),
                .major = rt.device.compute_capability.major,
                .minor = rt.device.compute_capability.minor,
            },
            .owned => |*rt| .{
                .handle = rt.device.handle,
                .name = rt.device.name(),
                .major = rt.device.compute_capability.major,
                .minor = rt.device.compute_capability.minor,
            },
            .direct => |rt| .{
                .handle = @intCast(rt.ctx.info.minor_number),
                .name = rt.deviceName(),
                .major = rt.ctx.info.sm_major,
                .minor = rt.ctx.info.sm_minor,
            },
            .broker => |client| .{
                .handle = client.device_handle,
                .name = client.deviceName(),
                .major = client.compute_major,
                .minor = client.compute_minor,
            },
        };
    }

    pub fn ensureObjectCapacity(self: *State) contract.BackendError!void {
        self.capacity_detail = null;
        return self.objects.ensureCapacity() catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .objects,
                    .limit = self.objects.capacity(),
                    .used = self.objects.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    pub fn putObject(self: *State, object: Object) contract.BackendError!BackendObjectId {
        self.capacity_detail = null;
        return self.objects.insert(object) catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .objects,
                    .limit = self.objects.capacity(),
                    .used = self.objects.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    pub fn loadedKernelFormat(kernel: *const LoadedKernel) gpu_abi.ArtifactFormat {
        return switch (kernel.module.image_kind) {
            .ptx => .cuda_ptx,
            .cubin => .cuda_cubin,
        };
    }

    pub fn getLoadedHandle(self: *State, loaded: contract.LoadedArtifact) contract.BackendError!*LoadedKernel {
        if (loaded.backend != .cuda or !isLoadableArtifactFormat(loaded.format))
            return error.InvalidArtifact;
        const object = self.objects.getPtr(loaded.id) orelse return error.InvalidArtifact;
        const kernel = switch (object.*) {
            .loaded_artifact => |*kernel| kernel,
            else => return error.InvalidArtifact,
        };
        if (loaded.format != loadedKernelFormat(kernel)) return error.ArtifactIdentityMismatch;
        return kernel;
    }

    pub fn getLoaded(self: *State, loaded: contract.LoadedArtifact, artifact: *const contract.KernelArtifact) contract.BackendError!*LoadedKernel {
        const kernel = try self.getLoadedHandle(loaded);
        const format = loadedKernelFormat(kernel);
        const image = artifactImage(artifact) catch return error.ArtifactIdentityMismatch;
        if (artifact.backend != .cuda or artifact.format != format or
            !std.mem.eql(u8, image, kernel.module.image_bytes) or
            !std.mem.eql(u8, artifact.entry_name, kernel.entry_name) or
            artifact.argument_count != kernel.argument_count or
            artifact.scalar_argument_count != kernel.scalar_argument_count or
            !std.meta.eql(artifact.interface, kernel.interface)) return error.ArtifactIdentityMismatch;
        return kernel;
    }

    pub fn getBuffer(self: *State, buffer_handle: contract.BufferHandle) contract.BackendError!*runtime_mod.DeviceBuffer {
        if (buffer_handle.backend != .cuda) return error.InvalidBuffer;
        const object = self.objects.getPtr(buffer_handle.id) orelse return error.InvalidBuffer;
        return switch (object.*) {
            .buffer => |*buffer| buffer,
            else => error.InvalidBuffer,
        };
    }

    pub fn getStream(self: *State, stream_handle: contract.StreamHandle) contract.BackendError!*runtime_mod.Stream {
        if (stream_handle.backend != .cuda) return error.InvalidStream;
        const object = self.objects.getPtr(stream_handle.id) orelse return error.InvalidStream;
        return switch (object.*) {
            .stream => |stream| stream,
            else => error.InvalidStream,
        };
    }

    pub fn getEvent(self: *State, event_handle: contract.EventHandle) contract.BackendError!*runtime_mod.Event {
        if (event_handle.backend != .cuda) return error.InvalidEvent;
        const object = self.objects.getPtr(event_handle.id) orelse return error.InvalidEvent;
        return switch (object.*) {
            .event => |event| event,
            else => error.InvalidEvent,
        };
    }

    pub fn getDirectLoadedHandle(self: *State, loaded: contract.LoadedArtifact) contract.BackendError!*DirectArtifact {
        if (loaded.backend != .cuda or !isLoadableArtifactFormat(loaded.format)) return error.InvalidArtifact;
        const object = self.objects.getPtr(loaded.id) orelse return error.InvalidArtifact;
        const entry = switch (object.*) {
            .direct_artifact => |*entry| entry,
            else => return error.InvalidArtifact,
        };
        if (loaded.format != entry.format) return error.ArtifactIdentityMismatch;
        return entry;
    }

    pub fn getDirectLoaded(self: *State, loaded: contract.LoadedArtifact, artifact: *const contract.KernelArtifact) contract.BackendError!*direct_mod.DirectLoadedKernel {
        const entry = try self.getDirectLoadedHandle(loaded);
        const image = artifactImage(artifact) catch return error.ArtifactIdentityMismatch;
        const image_matches = image.len == entry.source_len and
            (entry.holdsPayload(artifact, image) or std.mem.eql(u8, &sha256Digest(image), &entry.source_digest));
        if (artifact.backend != .cuda or artifact.format != entry.format or
            !image_matches or
            !std.mem.eql(u8, artifact.entry_name, entry.kernel.entryName()) or
            artifact.argument_count != entry.kernel.argument_count or
            artifact.scalar_argument_count != entry.kernel.scalar_argument_count or
            !std.meta.eql(artifact.interface, entry.kernel.interface)) return error.ArtifactIdentityMismatch;
        return entry.kernel;
    }

    pub fn getDirectBuffer(self: *State, buffer_handle: contract.BufferHandle) contract.BackendError!*direct_mod.DirectBuffer {
        if (buffer_handle.backend != .cuda) return error.InvalidBuffer;
        const object = self.objects.getPtr(buffer_handle.id) orelse return error.InvalidBuffer;
        return switch (object.*) {
            .direct_buffer => |*buffer| buffer,
            else => error.InvalidBuffer,
        };
    }

    pub fn getDirectStream(self: *State, stream_handle: contract.StreamHandle) contract.BackendError!*direct_mod.DirectStream {
        if (stream_handle.backend != .cuda) return error.InvalidStream;
        const object = self.objects.getPtr(stream_handle.id) orelse return error.InvalidStream;
        return switch (object.*) {
            .direct_stream => |stream| stream,
            else => error.InvalidStream,
        };
    }

    pub fn getDirectEvent(self: *State, event_handle: contract.EventHandle) contract.BackendError!*direct_mod.DirectEvent {
        if (event_handle.backend != .cuda) return error.InvalidEvent;
        const object = self.objects.getPtr(event_handle.id) orelse return error.InvalidEvent;
        return switch (object.*) {
            .direct_event => |event| event,
            else => error.InvalidEvent,
        };
    }

    pub fn getLoadedById(self: *State, loaded: contract.LoadedArtifact) contract.BackendError!*LoadedKernel {
        return self.getLoadedHandle(loaded);
    }

    pub fn brokerLaunchById(self: *State, request: BrokerLaunchRequest) contract.BackendError!void {
        return driver_mode.brokerLaunchById(self, request);
    }

    pub fn brokerRecordSequenceById(
        self: *State,
        capacity: SequenceCapacity,
        dispatches: []const BrokerLaunchRequest,
        failed_index: *?usize,
    ) contract.BackendError!contract.SequenceHandle {
        return driver_mode.brokerRecordSequenceById(self, capacity, dispatches, failed_index);
    }

    pub fn brokerDirectLaunch(
        self: *State,
        kernel_id: u64,
        stream_id: u64,
        geometry: gpu_abi.LaunchGeometry,
        raw_words: []const u64,
        buffer_mask: u32,
    ) gpu_core.direct.Effect {
        return driver_mode.brokerDirectLaunch(self, kernel_id, stream_id, geometry, raw_words, buffer_mask);
    }

    pub fn brokerDirectFill(self: *State, buffer_id: u64, pattern: u32, stream_id: u64) gpu_core.direct.Effect {
        return driver_mode.brokerDirectFill(self, buffer_id, pattern, stream_id);
    }

    pub fn brokerDirectWrite(self: *State, buffer_id: u64, bytes: []const u8, stream_id: u64) gpu_core.direct.Effect {
        return driver_mode.brokerDirectWrite(self, buffer_id, bytes, stream_id);
    }

    pub fn brokerDirectComplete(self: *State, stream_id: u64, had_writes: bool) anyerror!void {
        return driver_mode.brokerDirectComplete(self, stream_id, had_writes);
    }

    pub fn brokerInitStaging(self: *State, bytes: []u8) contract.BackendError!void {
        return driver_mode.brokerInitStaging(self, bytes);
    }

    pub fn brokerDeinitStaging(self: *State) void {
        driver_mode.brokerDeinitStaging(self);
    }

    pub fn brokerWriteStaged(
        self: *State,
        buffer_handle: contract.BufferHandle,
        byte_offset: usize,
        byte_len: usize,
        stream_handle: contract.StreamHandle,
        slot_index: usize,
    ) contract.BackendError!u8 {
        return driver_mode.brokerWriteStaged(self, buffer_handle, byte_offset, byte_len, stream_handle, slot_index);
    }

    pub fn brokerWaitStagingSlot(self: *State, slot_index: usize) contract.BackendError!u8 {
        return driver_mode.brokerWaitStagingSlot(self, slot_index);
    }
};

pub fn sequenceRequirements(capacity: SequenceCapacity) error{Overflow}!SequenceRequirements {
    const per_dispatch = @sizeOf(runtime_mod.GraphDispatch) + @sizeOf(u32) + @sizeOf(u16);
    const dispatch_bytes = try std.math.mul(usize, capacity.dispatches, per_dispatch);
    const per_arg = @sizeOf(runtime_mod.KernelArg) + @sizeOf(u32);
    const argument_bytes = try std.math.mul(usize, capacity.arguments, per_arg);
    return .{ .record_bytes = 0, .retained_bytes = try std.math.add(usize, dispatch_bytes, argument_bytes) };
}

pub fn smVersionFromComputeCapability(major: i32, minor: i32) ?u8 {
    if (major <= 0 or minor < 0 or minor >= 10) return null;
    return std.math.cast(u8, major * 10 + minor);
}

pub fn buildCapabilities(
    has_runtime: bool,
    cuda_sm: ?u8,
    device_name: []const u8,
    supports_tf32_tensor: bool,
    shared_memory_bytes: u32,
    artifact_formats: gpu_abi.ArtifactFormatSet,
) contract.BackendCapabilities {
    return .{
        .identity = .{
            .backend = .cuda,
            .family = .nvidia_cuda,
            .name = if (device_name.len == 0) "cuda" else device_name,
        },
        .memory = .{
            .max_storage_binding_bytes = if (has_runtime) std.math.maxInt(usize) else null,
            .shared_memory_per_threadgroup_bytes = shared_memory_bytes,
            .constant_memory_bytes = 64 * 1024,
            .min_buffer_alignment = 256,
        },
        .subgroup = .{
            .supported = true,
            .size_min = 32,
            .size_max = 32,
            .shuffle = true,
            .ballot = true,
            .vote = true,
            .arithmetic = true,
            .scan = true,
        },
        .threadgroup = .{
            .max_threads = 1024,
            .max_blocks = .{ 2_147_483_647, 65_535, 65_535 },
            .max_threads_per_dim = .{ 1024, 1024, 64 },
            .max_grid_per_dim = .{ 2_147_483_647, 65_535, 65_535 },
            .shared_memory_bytes = shared_memory_bytes,
        },
        .dtypes = gpu_abi.DTypeSet.init(&.{ .i1, .i8, .i16, .i32, .u8, .u16, .u32, .i64, .u64, .f32, .f16, .bf16, .f64 }),
        .layouts = .{
            .row_major = true,
            .compact_strides = true,
            .broadcast_strides = true,
            .tiled = true,
            .vectorized = true,
            .opaque_backend_layouts = true,
        },
        .runtime = .{
            .driver_loaded = has_runtime,
            .device_context = has_runtime,
            .streams = true,
            .events = true,
            .stream_writes = true,
        },
        .features = .{
            .atomic_i32 = true,
            .atomic_u32 = true,
            .atomic_u64 = true,
            .atomic_index = true,
            .atomic_f32_add_device = true,
            .atomic_f32_add_shared = true,
            .tensor_cores = supports_tf32_tensor,
            .dynamic_shared_memory = true,
        },
        .artifact_formats = artifact_formats,
        .cuda_sm = cuda_sm,
    };
}

pub fn targetProfileForDevice(
    cuda_sm: u8,
    supports_tf32_tensor: bool,
    shared_memory_bytes: u32,
) gpu_abi.TargetProfile {
    const format = gpu_abi.defaultCudaArtifactFormat(cuda_sm);
    const features: gpu_abi.Features = .{
        .atomic_i32 = true,
        .atomic_u32 = true,
        .atomic_u64 = true,
        .atomic_index = true,
        .atomic_f32_add_device = true,
        .atomic_f32_add_shared = true,
        .tensor_cores = supports_tf32_tensor,
        .dynamic_shared_memory = true,
    };
    return .{
        .backend_kind = .cuda,
        .artifact_format = format,
        .math_tier = .exact,
        .dtype_bits = gpu_abi.DTypeSet.init(
            &.{ .i1, .i8, .i16, .i32, .u8, .u16, .u32, .i64, .u64, .f32, .f16, .bf16, .f64 },
        ).bits,
        .feature_bits = features.toBits(),
        .subgroup = .{
            .supported = true,
            .size_min = 32,
            .size_max = 32,
            .shuffle = true,
            .ballot = true,
            .vote = true,
            .arithmetic = true,
            .scan = true,
        },
        .threadgroup = .{
            .max_threads = 1024,
            .max_blocks = .{ 2_147_483_647, 65_535, 65_535 },
            .max_threads_per_dim = .{ 1024, 1024, 64 },
            .max_grid_per_dim = .{ 2_147_483_647, 65_535, 65_535 },
            .shared_memory_bytes = shared_memory_bytes,
        },
        .cuda_sm = cuda_sm,
        .metal_family = gpu_abi.default_metal_family,
    };
}

pub fn resolvedEnumerationMode(requested: BackendMode) ?BackendMode {
    return resolveBackendMode(requested) catch null;
}

pub fn createArtifact(ptr: *anyopaque, request: contract.CompileRequest) contract.BackendError!contract.KernelArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    return switch (request.requested_format) {
        .cuda_ptx => switch (request.payload) {
            .text => |ptx| createImageArtifact(state, request, ptx),
            .bytes => |ptx| createImageArtifact(state, request, ptx),
            .none => error.UnsupportedOperation,
            .words_u32 => error.UnsupportedArtifactFormat,
        },
        .cuda_cubin => switch (request.payload) {
            .bytes => |image| {
                _ = try cubin_format.admit(image);
                return createImageArtifact(state, request, image);
            },
            .none => error.UnsupportedOperation,
            .text, .words_u32 => error.UnsupportedArtifactFormat,
        },
        else => error.UnsupportedOperation,
    };
}

fn createImageArtifact(
    state: *State,
    request: contract.CompileRequest,
    image: []const u8,
) contract.BackendError!contract.KernelArtifact {
    if (request.kernel_name.len == 0) return error.InvalidArtifact;
    if (image.len == 0) return error.InvalidArtifact;

    var artifact = contract.KernelArtifact.init(state.allocator, .{
        .backend = .cuda,
        .format = request.requested_format,
        .entry_name = request.kernel_name,
        .argument_count = request.argument_count,
        .scalar_argument_count = request.scalar_argument_count,
        .diagnostic_id = request.diagnostic_id,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    switch (request.requested_format) {
        .cuda_cubin => try artifact.setOwnedBytes(image),
        else => try artifact.setOwnedText(image),
    }
    return artifact;
}

pub fn isLoadableArtifactFormat(format: gpu_abi.ArtifactFormat) bool {
    return format == .cuda_ptx or format == .cuda_cubin;
}

pub fn artifactLoadFailure(ptr: *anyopaque) ?contract.ArtifactLoadFailure {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.artifact_load_failure;
}

pub fn artifactImage(artifact: *const contract.KernelArtifact) contract.BackendError![]const u8 {
    return switch (artifact.payload) {
        .text => |text| if (artifact.format == .cuda_ptx) text else error.InvalidArtifact,
        .bytes => |bytes| bytes,
        else => error.InvalidArtifact,
    };
}

pub fn lowerScalarArgument(arg: gpu_abi.ScalarArgument) runtime_mod.KernelArg {
    return switch (arg) {
        .i32 => |value| .{ .i32 = value },
        .u32 => |value| .{ .u32 = value },
        .i64 => |value| .{ .i64 = value },
        .u64 => |value| .{ .u64 = value },
        .f32 => |value| .{ .f32 = value },
        .f64 => |value| .{ .f64 = value },
    };
}

pub fn packDirectScalarWords(tuple: *gpu_core.direct.Tuple, layout: gpu_core.arguments.Layout) void {
    for (tuple.scalars[0..tuple.scalar_count], 0..) |scalar, index| tuple.words[layout.scalars[index]] = switch (scalar) {
        .i32 => |value| @as(u32, @bitCast(value)),
        .u32 => |value| value,
        .i64 => |value| @bitCast(value),
        .u64 => |value| value,
        .f32 => |value| @as(u32, @bitCast(value)),
        .f64 => |value| @bitCast(value),
    };
}

pub fn destroyLocalObject(ptr: *anyopaque, id: BackendObjectId) void {
    const state: *State = @ptrCast(@alignCast(ptr));
    state.direct_guard.mutable(id) catch @panic("destroy of retained CUDA object");
    if (state.objects.remove(id)) |removed| {
        var object = removed;
        deinitObject(state.allocator, &object);
    }
}

pub fn deinitHandle(ptr: *anyopaque, allocator: Allocator) void {
    _ = allocator;
    const state: *State = @ptrCast(@alignCast(ptr));
    state.deinit();
}

pub fn deinitObject(allocator: Allocator, object: *Object) void {
    switch (object.*) {
        .loaded_artifact => |*loaded| {
            loaded.module.release();
            allocator.free(loaded.entry_name);
        },
        .sequence => |*graph| graph.deinit(),
        .buffer => |*buffer| buffer.deinit(),
        .stream => |stream| stream.runtime.destroyStream(stream),
        .event => |event| event.runtime.destroyEvent(event),
        .direct_artifact => |entry| entry.kernel.release(),
        .direct_sequence => |sequence| sequence.deinit(),
        .direct_buffer => |*buffer| buffer.deinit(),
        .direct_stream => |stream| stream.runtime.destroyStream(stream),
        .direct_event => |event| event.runtime.destroyEvent(event),
        .direct_dmabuf_target => |held| {
            if (held.target.open) |open| held.target.abandon(open) catch {};
            held.target.destroy();
            allocator.destroy(held);
        },
    }
    object.* = undefined;
}

pub fn resolveBackendMode(requested: BackendMode) contract.BackendError!BackendMode {
    if (requested != .auto) return requested;
    if (comptime builtin.os.tag == .linux) {
        if (sys.env.get(env_cuda_backend)) |raw| {
            if (raw.len == 0 or std.mem.eql(u8, raw, "auto")) return .auto;
            if (std.mem.eql(u8, raw, "direct")) return .direct;
            if (std.mem.eql(u8, raw, "broker")) return .broker;
            if (std.mem.eql(u8, raw, "driver")) return .driver;
            return error.UnsupportedOperation;
        }
    }
    return .auto;
}

fn hasCustomDirectPtxCompilerOptions(compiler: DirectPtxCompilerOptions) bool {
    return compiler.cache_dir != .default or
        compiler.corrupt_disk_policy != .recompile or
        compiler.backend != .auto or
        compiler.ptxjit_path_override != null or
        compiler.ptxas_path_override != null or
        compiler.helper_path_override != null or
        compiler.compiler_identity_override != null or
        compiler.custom_compiler != null;
}

fn hasCustomDirectPtxOptions(options: DirectOptions) bool {
    const default_cache = ptx_cache.Limits{};
    return options.ptx != .auto or
        options.ptx_scratch != null or
        options.limits.ptx_scratch_bytes != default_ptx_scratch_bytes or
        options.limits.ptx_cache.max_memory_entries != default_cache.max_memory_entries or
        options.limits.ptx_cache.max_memory_bytes != default_cache.max_memory_bytes or
        hasCustomDirectPtxCompilerOptions(options.ptx_compiler);
}

fn hasCustomDirectOnlyOptions(options: DirectOptions) bool {
    return hasCustomDirectPtxOptions(options) or
        !std.meta.eql(options.limits.direct, direct_mod.Limits{});
}

fn hasCustomBrokerIncompatibleOptions(options: DirectOptions) bool {
    return options.limits.max_objects != default_max_objects or
        options.object_slots != null or
        hasCustomDirectOnlyOptions(options);
}

pub fn initObjectTable(
    allocator: Allocator,
    max_object_count: usize,
    borrowed_slots: ?[]ObjectSlot,
) contract.BackendError!ObjectTable {
    if (borrowed_slots) |slots| {
        if (slots.len < max_object_count) return error.CapacityExceeded;
        return ObjectTable.initBorrowed(slots[0..max_object_count]);
    }
    return ObjectTable.init(allocator, max_object_count);
}

pub fn sha256Digest(bytes: []const u8) [32]u8 {
    var out: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &out, .{});
    return out;
}

pub fn requireDirectPtxText(bytes: []const u8) error{InvalidArtifact}!void {
    if (!std.unicode.utf8ValidateSlice(bytes)) return error.InvalidArtifact;
    for (bytes) |byte| {
        if ((byte < 32 and !std.ascii.isWhitespace(byte)) or byte == 127) {
            return error.InvalidArtifact;
        }
    }
    const text = try skipDirectPtxTrivia(bytes);
    if (!std.mem.startsWith(u8, text, ".version")) return error.InvalidArtifact;
    const suffix = text[8..];
    const version = try skipDirectPtxTrivia(suffix);
    if (version.len == suffix.len) return error.InvalidArtifact;
    var end: usize = 0;
    while (end < version.len and !std.ascii.isWhitespace(version[end]) and version[end] != '/') {
        end += 1;
    }
    var parts = std.mem.splitScalar(u8, version[0..end], '.');
    const major = parts.next() orelse return error.InvalidArtifact;
    const minor = parts.next() orelse return error.InvalidArtifact;
    if (major.len == 0 or minor.len == 0 or parts.next() != null) return error.InvalidArtifact;
    for (major) |digit| if (!std.ascii.isDigit(digit)) return error.InvalidArtifact;
    for (minor) |digit| if (!std.ascii.isDigit(digit)) return error.InvalidArtifact;
}

fn skipDirectPtxTrivia(bytes: []const u8) error{InvalidArtifact}![]const u8 {
    var index: usize = 0;
    while (index < bytes.len) {
        if (std.ascii.isWhitespace(bytes[index])) {
            index += 1;
        } else if (bytes.len - index >= 2 and bytes[index] == '/' and bytes[index + 1] == '/') {
            index = if (std.mem.indexOfScalarPos(u8, bytes, index + 2, '\n')) |end|
                end + 1
            else
                bytes.len;
        } else if (bytes.len - index >= 2 and bytes[index] == '/' and bytes[index + 1] == '*') {
            const end = std.mem.indexOfPos(u8, bytes, index + 2, "*/") orelse
                return error.InvalidArtifact;
            index = end + 2;
        } else {
            break;
        }
    }
    return bytes[index..];
}
