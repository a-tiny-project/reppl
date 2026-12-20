const std = @import("std");
const gpu_abi = @import("gpu_abi");
const sys = @import("sys");

const contract = @import("gpu_core").contract;
const agx_cache = @import("gpu_cache").agx_cache;
const object_table_mod = @import("gpu_core").object_table;
const runtime_root = @import("../runtime/root.zig");

const framework_mode = @import("framework.zig");
const direct_mode = @import("direct.zig");

pub const runtime_mod = runtime_root.metal.runtime;
pub const direct_mod = runtime_root.metal.direct;
pub const raster_mod = runtime_mod.raster;
pub const foundation = sys.apple.foundation;
pub const iosurface = sys.apple.iosurface;
pub const metal = sys.apple.metal;

pub const Allocator = std.mem.Allocator;
pub const SequenceCapacity = contract.SequenceCapacity;
pub const SequenceRequirements = contract.SequenceRequirements;
pub const Runtime = runtime_mod.Runtime;
pub const DirectRuntime = direct_mod.DirectRuntime;
pub const BackendObjectId = contract.BackendObjectId;
pub const ObjectTable = object_table_mod.ObjectTable(Object);

pub const ObjectSlot = ObjectTable.Slot;
pub const resolveAgxDriverIdentity = runtime_mod.archive_compile.resolveDriverIdentity;

pub const env_metal_backend = "TINY_GPU_METAL_BACKEND";
pub const max_objects: usize = object_table_mod.max_capacity;
pub const default_max_objects: usize = 4096;
pub const default_agx_scratch_bytes: usize = 512 * 1024;
pub const max_agx_scratch_bytes: usize = agx_cache.max_archive_bytes;
pub const max_agx_error_log_bytes: usize = 1024;

pub const BackendMode = enum {
    auto,
    direct,
    framework,
};

pub fn parseBackendMode(raw: []const u8) ?BackendMode {
    if (std.mem.eql(u8, raw, "auto")) return .auto;
    if (std.mem.eql(u8, raw, "direct")) return .direct;
    if (std.mem.eql(u8, raw, "framework")) return .framework;
    return null;
}

pub fn resolveBackendMode(requested: BackendMode) BackendMode {
    if (requested != .auto) return requested;
    if (sys.env.get(env_metal_backend)) |raw| {
        if (parseBackendMode(raw)) |parsed| return parsed;
    }
    return .auto;
}

pub fn isDirectAvailable() bool {
    return direct_mod.isAvailable();
}

pub const CapacityClass = enum {
    objects,
    agx_scratch_bytes,
    kernels,
    kernel_aux_bytes,
    buffers,
    streams,
    events,
    sequences,
    sequence_dispatches,
    sequence_buffers,
    sequence_scalars,
    code_bytes,
};

pub const CapacityDetail = struct {
    class: CapacityClass,
    limit: usize,
    used: usize,
    requested: usize,
};

pub const Limits = struct {
    max_objects: usize = default_max_objects,
};

pub const DirectLimits = struct {
    max_objects: usize = default_max_objects,
    agx_scratch_bytes: usize = default_agx_scratch_bytes,
    agx_cache: agx_cache.Limits = .{},
    direct: direct_mod.Limits = .{},
};

pub const Requirements = struct {
    state_bytes: usize,
    object_table_bytes: usize,
    host_reserved_bytes: usize,
    driver_private_bytes: enum { unmeasured } = .unmeasured,
};

pub const DirectRequirements = struct {
    state_bytes: usize,
    object_table_bytes: usize,
    agx_scratch_bytes: usize,
    agx_cache_bytes: usize,
    agx_cache_slot_bytes: usize,
    agx_cache_storage_bytes: usize,
    direct: direct_mod.Requirements,
    host_reserved_bytes: usize,
    code_device_bytes: u64,
    driver_private_bytes: enum { unmeasured } = .unmeasured,
};

pub const DirectAgxPolicy = union(enum) {
    auto,
    required,
    borrowed: *agx_cache.Cache,
    disabled,
};

pub const DirectAgxCompilerOptions = struct {
    cache_dir: agx_cache.CacheDir = .default,
    corrupt_disk_policy: agx_cache.CorruptDiskPolicy = .recompile,
    backend: agx_cache.compiler.BackendPreference = .auto,
    helper_path_override: ?[]const u8 = null,
    compiler_identity_override: ?[]const u8 = null,
    custom_compiler: ?agx_cache.compiler.CustomCompiler = null,
};

pub const RequiredCapabilities = struct {
    agx_artifacts: bool = false,
    textures: bool = false,
    raster: bool = false,
    surfaces: bool = false,

    pub fn requiresFramework(self: RequiredCapabilities) bool {
        return self.textures or self.raster or self.surfaces;
    }
};

pub fn resolveModeForCapabilities(
    requested: BackendMode,
    required: RequiredCapabilities,
    direct_available: bool,
    framework_available: bool,
) contract.BackendError!BackendMode {
    if (required.agx_artifacts and required.requiresFramework()) {
        return error.CapabilityMismatch;
    }
    return switch (requested) {
        .direct => if (required.requiresFramework()) error.CapabilityMismatch else .direct,
        .framework => if (required.agx_artifacts) error.CapabilityMismatch else .framework,
        .auto => blk: {
            if (required.requiresFramework()) {
                break :blk if (framework_available) .framework else error.RuntimeUnavailable;
            }
            if (required.agx_artifacts) {
                break :blk if (direct_available) .direct else error.RuntimeUnavailable;
            }
            if (framework_available) break :blk .framework;
            if (direct_available) break :blk .direct;
            break :blk error.RuntimeUnavailable;
        },
    };
}

pub const Options = struct {
    limits: Limits = .{},
    object_slots: ?[]ObjectSlot = null,
    backend_mode: BackendMode = .auto,
    required_capabilities: RequiredCapabilities = .{},
    direct_limits: direct_mod.Limits = .{},
    agx: DirectAgxPolicy = .auto,
    agx_compiler: DirectAgxCompilerOptions = .{},
    agx_scratch_bytes: usize = default_agx_scratch_bytes,
    agx_scratch: ?[]u8 = null,
    agx_cache_limits: agx_cache.Limits = .{},
};

pub const DirectOptions = struct {
    limits: DirectLimits = .{},
    backend_mode: BackendMode = .direct,
    agx: DirectAgxPolicy = .auto,
    agx_compiler: DirectAgxCompilerOptions = .{},
    object_slots: ?[]ObjectSlot = null,
    agx_scratch: ?[]u8 = null,
};

pub fn requirements(limits: Limits) error{ Overflow, CapacityExceeded }!Requirements {
    if (limits.max_objects > max_objects) return error.CapacityExceeded;
    const object_table_bytes = try ObjectTable.slotBytes(limits.max_objects);
    const host_reserved_bytes = try std.math.add(usize, @sizeOf(State), object_table_bytes);
    return .{
        .state_bytes = @sizeOf(State),
        .object_table_bytes = object_table_bytes,
        .host_reserved_bytes = host_reserved_bytes,
    };
}

pub fn directRequirements(limits: DirectLimits) error{ Overflow, CapacityExceeded }!DirectRequirements {
    if (limits.max_objects > max_objects or limits.agx_scratch_bytes > max_agx_scratch_bytes) {
        return error.CapacityExceeded;
    }
    const direct_req = try direct_mod.requirements(limits.direct);
    const object_table_bytes = try ObjectTable.slotBytes(limits.max_objects);
    const cache_enabled = limits.agx_cache.max_memory_entries != 0 and limits.agx_cache.max_memory_bytes != 0;
    const agx_cache_slot_bytes: usize = if (cache_enabled)
        try std.math.mul(usize, limits.agx_cache.max_memory_entries, @sizeOf(agx_cache.memory.Slot))
    else
        0;
    const agx_cache_storage_bytes: usize = if (cache_enabled) limits.agx_cache.max_memory_bytes else 0;
    const agx_cache_bytes: usize = @sizeOf(agx_cache.Cache);
    var host_reserved_bytes = try std.math.add(usize, @sizeOf(State), object_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, limits.agx_scratch_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, agx_cache_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, agx_cache_slot_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, agx_cache_storage_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, direct_req.host_reserved_bytes);
    return .{
        .state_bytes = @sizeOf(State),
        .object_table_bytes = object_table_bytes,
        .agx_scratch_bytes = limits.agx_scratch_bytes,
        .agx_cache_bytes = agx_cache_bytes,
        .agx_cache_slot_bytes = agx_cache_slot_bytes,
        .agx_cache_storage_bytes = agx_cache_storage_bytes,
        .direct = direct_req,
        .host_reserved_bytes = host_reserved_bytes,
        .code_device_bytes = direct_req.code_device_bytes,
    };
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

pub const native_available = metal.available;

pub fn releaseNative(object: anytype) void {
    if (comptime native_available) sys.apple.objc.release(object);
}

pub const max_vertex_buffers = 8;
pub const max_vertex_attributes = 16;
pub const max_attribute_location = 31;
pub const max_bindings = gpu_abi.metal.max_uniform_bindings;
pub const push_stride = 256;
pub const max_push_constant_bytes = gpu_abi.stage.push_words * 4;
pub const max_wait_events = 8;
pub const max_pipelined_launches = 8;
pub const max_pipelined_signals = 8;

comptime {
    std.debug.assert(max_vertex_buffers <= gpu_abi.metal.uniform_buffer_base);
    std.debug.assert(max_push_constant_bytes <= push_stride);
}

pub const ScrollCopy = struct {
    src_x: u32,
    src_y: u32,
    dst_x: u32,
    dst_y: u32,
    width: u32,
    height: u32,
};

pub const DirtyRect = raster_mod.DirtyRect;
pub const PresentedCallback = raster_mod.PresentedCallback;
pub const SurfacePresentationStats = raster_mod.PresentationStats;
pub const BinaryArchiveStats = runtime_mod.BinaryArchiveStats;

pub const SurfacePresentRequest = struct {
    surface: contract.SurfaceHandle,
    dirty_rects: []const DirtyRect = &.{},
    full_frame: bool = false,
    live_resize: ?bool = null,
    present_drawable: bool = true,
    callback: ?PresentedCallback = null,
};

pub const PipelinedFrameRequest = struct {
    fb: contract.BufferHandle,
    fb_stride: u32,
    scroll_copies: []const ScrollCopy = &.{},
    launch: ?contract.LaunchRequest = null,
    launches: []const contract.LaunchRequest = &.{},
    present: ?SurfacePresentRequest = null,
    wait_events: []const contract.EventHandle = &.{},
    signal_event: ?contract.EventHandle = null,
    signal_events: []const contract.EventHandle = &.{},
};

pub const PipelinedFrameResult = struct {
    presented: bool = false,
    deferred_present: bool = false,
    blitted_regions: u32 = 0,
    blitted_pixels: u64 = 0,
    full_blit: bool = false,
    sync_present: bool = false,
    present_ns: u64 = 0,
};

pub fn awakeNowNs() u64 {
    const now = sys.time.awakeNow() catch return 0;
    return now.asNanoseconds();
}

pub fn stateFromHandle(handle: contract.BackendHandle) ?*State {
    if (handle.kind != .metal) return null;
    if (handle.vtable != &framework_mode.vtable and
        handle.vtable != &direct_mode.vtable)
    {
        return null;
    }
    return @ptrCast(@alignCast(handle.ptr));
}

pub const DirectAgxCache = union(enum) {
    none,
    disabled,
    unavailable,
    borrowed: *agx_cache.Cache,
    owned: *agx_cache.Cache,

    pub fn ptr(self: *DirectAgxCache) ?*agx_cache.Cache {
        return switch (self.*) {
            .borrowed, .owned => |cache| cache,
            .none, .disabled, .unavailable => null,
        };
    }

    pub fn deinit(self: *DirectAgxCache, allocator: Allocator) void {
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

    pub fn ptr(self: *RuntimeStorage) ?*Runtime {
        return switch (self.*) {
            .none, .direct => null,
            .borrowed => |runtime| runtime,
            .owned => |*runtime| runtime,
        };
    }

    pub fn directPtr(self: *RuntimeStorage) ?*DirectRuntime {
        return switch (self.*) {
            .direct => |rt| rt,
            else => null,
        };
    }

    pub fn deinit(self: *RuntimeStorage) void {
        switch (self.*) {
            .none, .borrowed => {},
            .owned => |*runtime| runtime.deinit(),
            .direct => |rt| rt.deinit(),
        }
        self.* = .none;
    }
};

pub const DirectLoadedArtifact = struct {
    kernel: *direct_mod.DirectLoadedKernel,
    format: gpu_abi.ArtifactFormat,
};

pub const DirectEventRecord = struct {
    native: *direct_mod.DirectEvent,
    recorded: bool = false,
};

pub const MetalStream = struct {
    native: ?*runtime_mod.Stream = null,
};

pub const MetalEvent = struct {
    native: ?*runtime_mod.Event = null,
    recorded: bool = false,
};

pub const MetalLoadedArtifact = struct {
    kernel: runtime_mod.LoadedKernel,
    format: gpu_abi.ArtifactFormat,
};

pub const MetalTexture = struct {
    handle: contract.TextureHandle,
    native: raster_mod.Texture,
    lent: bool = false,
};

pub const VertexLayout = struct {
    binding: u32,
    stride: u32,
    per_instance: bool,
};

pub const MetalPipeline = struct {
    state: metal.RenderPipelineState,
    depth_state: ?metal.DepthStencilState,
    bias: contract.RenderDepthBias,
    cull: metal.CullMode,
    primitive: metal.PrimitiveType,
    loaded: contract.LoadedRenderArtifact,
    layouts: [max_vertex_buffers]VertexLayout,
    bindings: [max_bindings]contract.RenderBindingDesc,
    indirect: bool,
};

pub const MetalResource = union(enum) {
    uniform: metal.Buffer,
    texture: struct { texture: metal.Texture, sampler: metal.SamplerState },
};

pub const MetalBinding = struct {
    binding: u32,
    resource: MetalResource,
};

pub const MetalBindings = struct {
    pipeline_id: BackendObjectId,
    entries: [max_bindings]MetalBinding,
    count: u32,

    pub fn slice(self: *const MetalBindings) []const MetalBinding {
        return self.entries[0..self.count];
    }
};

pub const BundleRun = struct {
    start: u32,
    count: u32,
    depth_state: ?metal.DepthStencilState,
    bias: contract.RenderDepthBias,
    cull: metal.CullMode,
    bindings: MetalBindings,
};

pub const Targets = struct {
    color: metal.Texture,
    color_load: metal.LoadAction,
    clear: metal.ClearColor,
    depth: ?metal.Texture,
    depth_load: metal.LoadAction,
    clear_depth: f64,
    viewport: metal.Viewport,
    scissor: metal.ScissorRect,
};

pub const MetalBundle = struct {
    replay: ?ReplayPass = null,
    commands: ?metal.IndirectCommandBuffer,
    push: ?metal.Buffer,
    targets: Targets,
    runs: []BundleRun,
    resources: []metal.Buffer,
    draw_count: u32,
};

pub const ReplayPass = struct {
    pass: contract.RenderPass,
    draws: []contract.RenderDraw,
    ranges: []contract.RenderBufferRange,
    bytes: []u8,

    pub fn init(allocator: Allocator, pass: contract.RenderPass) error{OutOfMemory}!ReplayPass {
        var range_count: usize = 0;
        var byte_count: usize = 0;
        for (pass.draws) |draw| {
            range_count += draw.vertex_buffers.len;
            byte_count += draw.push_constants.len;
        }
        const draws = try allocator.dupe(contract.RenderDraw, pass.draws);
        errdefer allocator.free(draws);
        const ranges = try allocator.alloc(contract.RenderBufferRange, range_count);
        errdefer allocator.free(ranges);
        const bytes = try allocator.alloc(u8, byte_count);
        var range_next: usize = 0;
        var byte_next: usize = 0;
        for (draws) |*draw| {
            const vertex_buffers = ranges[range_next..][0..draw.vertex_buffers.len];
            @memcpy(vertex_buffers, draw.vertex_buffers);
            draw.vertex_buffers = vertex_buffers;
            range_next += vertex_buffers.len;
            const push_constants = bytes[byte_next..][0..draw.push_constants.len];
            @memcpy(push_constants, draw.push_constants);
            draw.push_constants = push_constants;
            byte_next += push_constants.len;
        }
        var copied = pass;
        copied.draws = draws;
        copied.diagnostic_id = null;
        return .{ .pass = copied, .draws = draws, .ranges = ranges, .bytes = bytes };
    }

    pub fn deinit(self: *ReplayPass, allocator: Allocator) void {
        allocator.free(self.draws);
        allocator.free(self.ranges);
        allocator.free(self.bytes);
    }
};

pub const MetalSurface = struct {
    surface: raster_mod.Surface,
    handle: contract.SurfaceHandle,
    acquired_frame: ?BackendObjectId = null,
    acquired_texture: ?BackendObjectId = null,
};

pub const MetalFrame = struct {
    surface_id: BackendObjectId,
    texture_id: BackendObjectId,
    frame: raster_mod.Frame,
    generation: u64,
    presented: bool = false,
    written: bool = false,
};

pub const MetalSequence = struct {
    rt: *runtime_mod.Runtime,
    allocator: Allocator,
    dispatches: []runtime_mod.SequenceDispatch,
    buffers: []runtime_mod.DeviceBuffer,
    scalars: []runtime_mod.ScalarArgument,
    count: u32,

    pub fn deinit(self: *MetalSequence) void {
        self.rt.synchronize() catch @panic("Metal sequence destruction requires completion");
        self.allocator.free(self.dispatches);
        self.allocator.free(self.buffers);
        self.allocator.free(self.scalars);
        self.* = undefined;
    }
};

pub const Object = union(enum) {
    sequence: MetalSequence,
    direct_sequence: *direct_mod.DirectSequence,
    loaded_artifact: MetalLoadedArtifact,
    direct_loaded_artifact: DirectLoadedArtifact,
    buffer: runtime_mod.DeviceBuffer,
    direct_buffer: *direct_mod.DirectBuffer,
    stream: MetalStream,
    direct_stream: *direct_mod.DirectStream,
    event: MetalEvent,
    direct_event: DirectEventRecord,
    texture: MetalTexture,
    render_pipeline: MetalPipeline,
    render_bindings: MetalBindings,
    render_bundle: MetalBundle,
    surface: MetalSurface,
    surface_frame: MetalFrame,
};

pub const State = struct {
    allocator: Allocator,
    runtime: RuntimeStorage = .none,
    backend_mode_requested: BackendMode = .auto,
    agx_cache: DirectAgxCache = .none,
    agx_compiler_opts: DirectAgxCompilerOptions = .{},
    agx_cache_limits: agx_cache.Limits = .{},
    agx_scratch: []u8 = &.{},
    agx_scratch_owned: bool = false,
    agx_error_log_buf: [max_agx_error_log_bytes]u8 = @splat(0),
    agx_error_log_len: usize = 0,
    objects: ObjectTable = .{},
    capacity_detail: ?CapacityDetail = null,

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

    pub fn initDevice(allocator: Allocator) contract.BackendError!State {
        return initDeviceWith(allocator, .{});
    }

    pub fn initFrameworkDevice(allocator: Allocator) contract.BackendError!State {
        return initDeviceWith(allocator, .{ .backend_mode = .framework });
    }

    pub fn initDirectWith(allocator: Allocator, options: DirectOptions) contract.BackendError!State {
        return initDeviceWith(allocator, .{
            .limits = .{ .max_objects = options.limits.max_objects },
            .object_slots = options.object_slots,
            .backend_mode = options.backend_mode,
            .direct_limits = options.limits.direct,
            .agx = options.agx,
            .agx_compiler = options.agx_compiler,
            .agx_scratch_bytes = options.limits.agx_scratch_bytes,
            .agx_scratch = options.agx_scratch,
            .agx_cache_limits = options.limits.agx_cache,
        });
    }

    pub fn initDeviceWith(allocator: Allocator, options: Options) contract.BackendError!State {
        _ = try requirements(options.limits);
        if (options.object_slots) |slots| {
            if (slots.len < options.limits.max_objects) return error.CapacityExceeded;
        }
        const effective_mode = resolveBackendMode(options.backend_mode);
        const resolved_mode = try resolveModeForCapabilities(
            effective_mode,
            options.required_capabilities,
            direct_mod.isAvailable(),
            native_available,
        );
        if (resolved_mode == .direct) {
            const direct_limits = DirectLimits{
                .max_objects = options.limits.max_objects,
                .agx_scratch_bytes = options.agx_scratch_bytes,
                .agx_cache = options.agx_cache_limits,
                .direct = options.direct_limits,
            };
            _ = directRequirements(direct_limits) catch |err| switch (err) {
                error.CapacityExceeded => return error.CapacityExceeded,
                error.Overflow => return error.Overflow,
            };
            if (options.agx_scratch) |scratch| {
                if (scratch.len < options.agx_scratch_bytes) return error.CapacityExceeded;
            }
            if (DirectRuntime.initWith(allocator, options.direct_limits)) |direct| {
                errdefer direct.deinit();
                var cache = try direct_mode.initDirectAgxCache(allocator, options.agx, options.agx_cache_limits, options.agx_compiler);
                errdefer cache.deinit(allocator);
                const scratch_owned = options.agx_scratch == null and options.agx_scratch_bytes != 0;
                const scratch: []u8 = if (options.agx_scratch) |borrowed|
                    borrowed[0..options.agx_scratch_bytes]
                else if (options.agx_scratch_bytes != 0)
                    allocator.alloc(u8, options.agx_scratch_bytes) catch return error.OutOfMemory
                else
                    &.{};
                errdefer if (scratch_owned) allocator.free(scratch);
                const objects = try initObjectTable(allocator, options.limits.max_objects, options.object_slots);
                return .{
                    .allocator = allocator,
                    .runtime = .{ .direct = direct },
                    .backend_mode_requested = .direct,
                    .agx_cache = cache,
                    .agx_compiler_opts = options.agx_compiler,
                    .agx_cache_limits = options.agx_cache_limits,
                    .agx_scratch = scratch,
                    .agx_scratch_owned = scratch_owned,
                    .objects = objects,
                };
            } else |err| {
                if (effective_mode == .direct or options.required_capabilities.agx_artifacts or !native_available) {
                    return direct_mode.mapDirectError(err);
                }
                switch (err) {
                    error.UnsupportedPlatform,
                    error.DeviceAbsent,
                    error.UnsupportedDriver,
                    error.OpenFailed,
                    => {},
                    else => return direct_mode.mapDirectError(err),
                }
            }
        }
        var runtime = Runtime.init(allocator) catch |err| return framework_mode.mapRuntimeError(err);
        errdefer runtime.deinit();
        const objects = try initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        return .{
            .allocator = allocator,
            .runtime = .{ .owned = runtime },
            .backend_mode_requested = .framework,
            .objects = objects,
        };
    }

    pub fn initWithRuntime(allocator: Allocator, runtime: ?*Runtime) contract.BackendError!State {
        return initWithRuntimeOptions(allocator, runtime, .{});
    }

    pub fn initWithRuntimeOptions(allocator: Allocator, runtime: ?*Runtime, options: Options) contract.BackendError!State {
        _ = try requirements(options.limits);
        const objects = try initObjectTable(allocator, options.limits.max_objects, options.object_slots);
        return .{
            .allocator = allocator,
            .runtime = if (runtime) |rt| .{ .borrowed = rt } else .none,
            .backend_mode_requested = .framework,
            .objects = objects,
        };
    }

    pub fn deinit(self: *State) void {
        var it = self.objects.iterator();
        while (it.next()) |object| {
            deinitObject(self, object);
        }
        self.objects.deinit(self.allocator);
        self.agx_cache.deinit(self.allocator);
        if (self.agx_scratch_owned and self.agx_scratch.len != 0) {
            self.allocator.free(self.agx_scratch);
            self.agx_scratch = &.{};
            self.agx_scratch_owned = false;
        }
        self.runtime.deinit();
    }

    pub fn activeBackendMode(self: *const State) BackendMode {
        return switch (self.runtime) {
            .none => .auto,
            .borrowed, .owned => .framework,
            .direct => .direct,
        };
    }

    pub fn isDirect(self: *const State) bool {
        return self.runtime == .direct;
    }

    pub fn directRuntime(self: *State) ?*DirectRuntime {
        return self.runtime.directPtr();
    }

    pub fn ensureFrameworkRuntime(self: *State) contract.BackendError!*Runtime {
        if (self.runtime.ptr()) |rt| return rt;
        if (self.runtime.directPtr() != null) return error.CapabilityMismatch;
        return error.RuntimeUnavailable;
    }

    pub fn recordDirectCapacityFailure(self: *State, direct: *const DirectRuntime) void {
        if (direct.capacityFailure()) |detail| {
            self.capacity_detail = .{
                .class = switch (detail.class) {
                    .kernels => .kernels,
                    .kernel_aux_bytes => .kernel_aux_bytes,
                    .buffers => .buffers,
                    .streams => .streams,
                    .events => .events,
                    .sequences => .sequences,
                    .sequence_dispatches => .sequence_dispatches,
                    .sequence_buffers => .sequence_buffers,
                    .sequence_scalars => .sequence_scalars,
                    .code_bytes => .code_bytes,
                },
                .limit = detail.limit,
                .used = detail.used,
                .requested = detail.requested,
            };
        }
    }

    pub fn importIOSurface(self: *State, surface: iosurface.Surface) contract.BackendError!contract.BufferHandle {
        return direct_mode.importIOSurface(self, surface);
    }

    pub fn loadAgxArchive(
        self: *State,
        archive_bytes: []const u8,
        entry_name: []const u8,
        argument_count: u32,
    ) contract.BackendError!contract.LoadedArtifact {
        return direct_mode.loadAgxArchive(self, archive_bytes, entry_name, argument_count);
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

    pub fn handle(self: *State) contract.BackendHandle {
        return .{
            .ptr = self,
            .vtable = switch (self.runtime) {
                .none, .borrowed, .owned => &framework_mode.vtable,
                .direct => &direct_mode.vtable,
            },
            .kind = .metal,
        };
    }

    pub fn ensureObjectCapacity(self: *State, needed: usize) contract.BackendError!void {
        self.capacity_detail = null;
        return self.objects.ensureUnusedCapacity(needed) catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .objects,
                    .limit = self.objects.capacity(),
                    .used = self.objects.count(),
                    .requested = needed,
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

    pub fn getDirectLoaded(self: *State, loaded: contract.LoadedArtifact) contract.BackendError!*direct_mod.DirectLoadedKernel {
        if (loaded.backend != .metal or !isLoadableArtifactFormat(loaded.format)) return error.InvalidArtifact;
        const object = self.objects.getPtr(loaded.id) orelse return error.InvalidArtifact;
        return switch (object.*) {
            .direct_loaded_artifact => |artifact| if (artifact.format == loaded.format) artifact.kernel else error.InvalidArtifact,
            else => error.InvalidArtifact,
        };
    }

    pub fn getDirectBuffer(self: *State, buffer_handle: contract.BufferHandle) contract.BackendError!*direct_mod.DirectBuffer {
        if (buffer_handle.backend != .metal) return error.InvalidBuffer;
        const object = self.objects.getPtr(buffer_handle.id) orelse return error.InvalidBuffer;
        return switch (object.*) {
            .direct_buffer => |buffer| buffer,
            else => error.InvalidBuffer,
        };
    }

    pub fn getDirectStream(self: *State, stream_handle: contract.StreamHandle) contract.BackendError!*direct_mod.DirectStream {
        if (stream_handle.backend != .metal) return error.InvalidStream;
        const object = self.objects.getPtr(stream_handle.id) orelse return error.InvalidStream;
        return switch (object.*) {
            .direct_stream => |stream| stream,
            else => error.InvalidStream,
        };
    }

    pub fn getDirectEvent(self: *State, event_handle: contract.EventHandle) contract.BackendError!*DirectEventRecord {
        if (event_handle.backend != .metal) return error.InvalidEvent;
        const object = self.objects.getPtr(event_handle.id) orelse return error.InvalidEvent;
        return switch (object.*) {
            .direct_event => |*event| event,
            else => error.InvalidEvent,
        };
    }

    pub fn getLoaded(self: *State, loaded: contract.LoadedArtifact) contract.BackendError!*runtime_mod.LoadedKernel {
        if (loaded.backend != .metal or !isLoadableArtifactFormat(loaded.format)) return error.InvalidArtifact;
        const object = self.objects.getPtr(loaded.id) orelse return error.InvalidArtifact;
        return switch (object.*) {
            .loaded_artifact => |*artifact| if (artifact.format == loaded.format) &artifact.kernel else error.InvalidArtifact,
            else => error.InvalidArtifact,
        };
    }

    pub fn getBuffer(self: *State, buffer_handle: contract.BufferHandle) contract.BackendError!*runtime_mod.DeviceBuffer {
        if (buffer_handle.backend != .metal) return error.InvalidBuffer;
        const object = self.objects.getPtr(buffer_handle.id) orelse return error.InvalidBuffer;
        return switch (object.*) {
            .buffer => |*buffer| buffer,
            else => error.InvalidBuffer,
        };
    }

    pub fn getStream(self: *State, stream_handle: contract.StreamHandle) contract.BackendError!*MetalStream {
        if (stream_handle.backend != .metal) return error.InvalidStream;
        const object = self.objects.getPtr(stream_handle.id) orelse return error.InvalidStream;
        return switch (object.*) {
            .stream => |*stream| stream,
            else => error.InvalidStream,
        };
    }

    pub fn getEvent(self: *State, event_handle: contract.EventHandle) contract.BackendError!*MetalEvent {
        if (event_handle.backend != .metal) return error.InvalidEvent;
        const object = self.objects.getPtr(event_handle.id) orelse return error.InvalidEvent;
        return switch (object.*) {
            .event => |*event| event,
            else => error.InvalidEvent,
        };
    }

    pub fn getTexture(self: *State, texture_handle: contract.TextureHandle) contract.BackendError!*MetalTexture {
        if (texture_handle.backend != .metal) return error.InvalidTexture;
        const object = self.objects.getPtr(texture_handle.id) orelse return error.InvalidTexture;
        return switch (object.*) {
            .texture => |*texture| texture,
            else => error.InvalidTexture,
        };
    }

    pub fn getRenderPipeline(self: *State, loaded: contract.LoadedRenderArtifact) contract.BackendError!*MetalPipeline {
        if (loaded.backend != .metal) return error.InvalidRenderArtifact;
        const object = self.objects.getPtr(loaded.id) orelse return error.InvalidRenderArtifact;
        return switch (object.*) {
            .render_pipeline => |*pipeline| pipeline,
            else => error.InvalidRenderArtifact,
        };
    }

    pub fn getRenderBindings(self: *State, bindings: contract.RenderBindings) contract.BackendError!*MetalBindings {
        if (bindings.backend != .metal) return error.RenderArgumentMismatch;
        const object = self.objects.getPtr(bindings.id) orelse return error.RenderArgumentMismatch;
        return switch (object.*) {
            .render_bindings => |*set| set,
            else => error.RenderArgumentMismatch,
        };
    }

    pub fn getRenderBundle(self: *State, bundle: contract.RenderBundle) contract.BackendError!*MetalBundle {
        if (bundle.backend != .metal) return error.RenderArgumentMismatch;
        const object = self.objects.getPtr(bundle.id) orelse return error.RenderArgumentMismatch;
        return switch (object.*) {
            .render_bundle => |*recorded| recorded,
            else => error.RenderArgumentMismatch,
        };
    }

    pub fn getSurface(self: *State, surface: contract.SurfaceHandle) contract.BackendError!*MetalSurface {
        if (surface.backend != .metal) return error.InvalidSurface;
        const object = self.objects.getPtr(surface.id) orelse return error.InvalidSurface;
        return switch (object.*) {
            .surface => |*stored| stored,
            else => error.InvalidSurface,
        };
    }

    pub fn getSurfaceById(self: *State, id: BackendObjectId) ?*MetalSurface {
        const object = self.objects.getPtr(id) orelse return null;
        return switch (object.*) {
            .surface => |*stored| stored,
            else => null,
        };
    }

    pub fn getFrame(self: *State, frame: contract.SurfaceFrame) contract.BackendError!*MetalFrame {
        if (frame.backend != .metal) return error.InvalidSurfaceFrame;
        const object = self.objects.getPtr(frame.id) orelse return error.InvalidSurfaceFrame;
        return switch (object.*) {
            .surface_frame => |*stored| stored,
            else => error.InvalidSurfaceFrame,
        };
    }

    pub fn nativeStream(self: *State, stream: ?contract.StreamHandle) contract.BackendError!?*runtime_mod.Stream {
        const stream_handle = stream orelse return null;
        return (try self.getStream(stream_handle)).native orelse error.InvalidStream;
    }

    pub fn nativeWaits(
        self: *State,
        events: []const contract.EventHandle,
        storage: *[max_wait_events]*runtime_mod.Event,
    ) contract.BackendError![]const *runtime_mod.Event {
        if (events.len > max_wait_events) return error.LaunchArgumentMismatch;
        for (events, storage[0..events.len]) |event_handle, *slot| {
            const event = try self.getEvent(event_handle);
            if (!event.recorded) return error.InvalidEvent;
            slot.* = event.native orelse return error.InvalidEvent;
        }
        return storage[0..events.len];
    }

    pub fn nativeSignal(self: *State, event: ?contract.EventHandle) contract.BackendError!?*MetalEvent {
        const event_handle = event orelse return null;
        const signal = try self.getEvent(event_handle);
        if (signal.native == null) return error.InvalidEvent;
        return signal;
    }

    pub fn recordFloor(self: *State, pass: contract.RenderPass) contract.BackendError!void {
        return framework_mode.recordFloor(self, pass);
    }

    pub fn compileMsl(self: *State, source: []const u8) contract.BackendError!void {
        return framework_mode.compileMsl(self, source);
    }

    pub fn indirectCommandsCarryDepthState(self: *State) contract.BackendError!bool {
        return framework_mode.indirectCommandsCarryDepthState(self);
    }

    pub fn deviceName(self: *State, buffer: []u8) []const u8 {
        if (self.runtime.directPtr() != null) return direct_mode.deviceName(self, buffer);
        return framework_mode.deviceName(self, buffer);
    }

    pub fn compileLog(self: *State) []const u8 {
        if (self.runtime.directPtr() != null) return direct_mode.compileLog(self);
        return framework_mode.compileLog(self);
    }

    pub fn mathSetting(self: *State) ?metal.MathSetting {
        if (self.runtime.directPtr() != null) return .math_mode_safe;
        return framework_mode.mathSetting(self);
    }

    pub fn binaryArchiveStats(self: *State) BinaryArchiveStats {
        if (self.runtime.directPtr() != null) return direct_mode.binaryArchiveStats(self);
        return framework_mode.binaryArchiveStats(self);
    }

    pub fn setBinaryArchiveCacheDir(self: *State, dir: ?[]const u8) contract.BackendError!void {
        if (self.runtime.directPtr() != null) return direct_mode.setBinaryArchiveCacheDir(self, dir);
        return framework_mode.setBinaryArchiveCacheDir(self, dir);
    }

    pub fn mapBuffer(self: *State, handle_arg: contract.BufferHandle) contract.BackendError![]u8 {
        if (self.runtime.directPtr() != null) return direct_mode.mapBuffer(self, handle_arg);
        return framework_mode.mapBuffer(self, handle_arg);
    }

    pub fn copyBuffer(
        self: *State,
        src: contract.BufferHandle,
        src_offset: u64,
        dst: contract.BufferHandle,
        dst_offset: u64,
        byte_size: u64,
    ) contract.BackendError!void {
        if (self.runtime.directPtr() != null) return direct_mode.copyBuffer(self, src, src_offset, dst, dst_offset, byte_size);
        return framework_mode.copyBuffer(self, src, src_offset, dst, dst_offset, byte_size);
    }

    pub fn reconfigureSurface(
        self: *State,
        surface_handle: contract.SurfaceHandle,
        extent: contract.SurfaceExtent,
        present_mode: contract.PresentMode,
        live_resize: ?bool,
    ) contract.BackendError!contract.SurfaceHandle {
        return framework_mode.reconfigureSurface(self, surface_handle, extent, present_mode, live_resize);
    }

    pub fn waitSurfaceIdle(self: *State, surface_handle: contract.SurfaceHandle) contract.BackendError!void {
        return framework_mode.waitSurfaceIdle(self, surface_handle);
    }

    pub fn surfacePresentationStats(
        self: *State,
        surface_handle: contract.SurfaceHandle,
    ) contract.BackendError!SurfacePresentationStats {
        return framework_mode.surfacePresentationStats(self, surface_handle);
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
        return framework_mode.writeSurfaceFrameRegions(self, surface_handle, frame_handle, source_handle, source_bytes_per_row, regions, full_frame);
    }

    pub fn submitPipelinedFrame(self: *State, req: PipelinedFrameRequest) contract.BackendError!PipelinedFrameResult {
        if (self.runtime.directPtr() != null) return direct_mode.submitPipelinedFrame(self, req);
        return framework_mode.submitPipelinedFrame(self, req);
    }
};

pub fn sequenceRequirements(capacity: SequenceCapacity) error{Overflow}!SequenceRequirements {
    const dispatch_bytes = try std.math.mul(usize, capacity.dispatches, @sizeOf(runtime_mod.SequenceDispatch));
    const per_argument = @sizeOf(runtime_mod.DeviceBuffer) + @sizeOf(runtime_mod.ScalarArgument);
    const argument_bytes = try std.math.mul(usize, capacity.arguments, per_argument);
    return .{ .record_bytes = 0, .retained_bytes = try std.math.add(usize, dispatch_bytes, argument_bytes) };
}

pub fn isLoadableArtifactFormat(format: gpu_abi.ArtifactFormat) bool {
    return switch (format) {
        .metal_msl, .metal_metallib, .metal_agx => true,
        else => false,
    };
}

pub const color_formats = [_]contract.TextureFormat{ .rgba8_unorm, .bgra8_unorm, .rgba8_srgb, .bgra8_srgb, .rgba16_float };

pub fn pixelFormat(format: contract.TextureFormat) metal.PixelFormat {
    return switch (format) {
        .rgba8_unorm => .rgba8_unorm,
        .bgra8_unorm => .bgra8_unorm,
        .rgba8_srgb => .rgba8_unorm_srgb,
        .bgra8_srgb => .bgra8_unorm_srgb,
        .depth32_float => .depth32_float,
        .rgba16_float => .rgba16_float,
    };
}

pub fn staticCapabilities(has_runtime: bool) contract.BackendCapabilities {
    return .{
        .identity = .{
            .backend = .metal,
            .family = .apple_metal,
            .name = "apple-metal",
        },
        .memory = .{
            .min_buffer_alignment = 256,
            .unified_memory = true,
            .host_visible_device_memory = true,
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
            .max_blocks = .{ 65_535, 65_535, 65_535 },
            .max_threads_per_dim = .{ 1024, 1024, 64 },
            .max_grid_per_dim = .{ 65_535, 65_535, 65_535 },
        },
        .dtypes = gpu_abi.DTypeSet.init(&.{ .i1, .i8, .i16, .u8, .u16, .i32, .u32, .i64, .u64, .f16, .f32 }),
        .layouts = .{
            .row_major = true,
            .compact_strides = true,
            .broadcast_strides = true,
            .tiled = true,
            .opaque_backend_layouts = true,
        },
        .runtime = .{
            .driver_loaded = has_runtime,
            .device_context = has_runtime,
            .streams = true,
            .events = true,
        },
        .features = .{
            .atomic_i32 = true,
            .atomic_u32 = true,
            .atomic_index = true,
            .atomic_f32_add_device = true,
            .async_copy = true,
        },
        .artifact_formats = gpu_abi.ArtifactFormatSet.init(&.{ .metal_msl, .metal_metallib }),
        .textures = .{
            .supported = has_runtime,
            .formats = contract.TextureFormatSet.init(&(color_formats ++ [_]contract.TextureFormat{.depth32_float})),
            .usages = .{
                .copy_src = true,
                .copy_dst = true,
                .sampled = true,
                .color_attachment = true,
                .depth_attachment = true,
            },
            .max_extent = .{ .width = 16_384, .height = 16_384, .depth = 1 },
            .max_sample_count = 1,
            .max_mip_levels = 15,
        },
        .raster = .{
            .supported = has_runtime,
            .artifact_formats = contract.RenderArtifactFormatSet.init(&.{ .metal_msl, .metal_metallib }),
            .target_formats = contract.TextureFormatSet.init(&color_formats),
            .depth_formats = contract.TextureFormatSet.init(&.{.depth32_float}),
            .blend_modes = contract.RenderBlendModeSet.init(&.{ .replace, .alpha_premultiplied, .alpha_straight, .additive }),
            .topologies = contract.RenderPrimitiveTopologySet.init(&.{ .triangle_list, .triangle_strip, .line_list, .line_strip }),
            .vertex_formats = contract.RenderVertexFormatSet.init(&.{ .float32, .float32x2, .float32x3, .float32x4, .uint32, .uint32x2, .uint32x4 }),
            .binding_kinds = contract.RenderBindingKindSet.init(&.{ .uniform_buffer, .sampled_texture }),
            .index_formats = contract.RenderIndexFormatSet.init(&.{ .none, .u16, .u32 }),
            .max_vertex_buffers = max_vertex_buffers,
            .max_vertex_attributes = max_vertex_attributes,
            .max_bindings = max_bindings,
            .instancing = true,
            .max_push_constant_bytes = max_push_constant_bytes,
            .depth_bias = true,
            .depth_bias_clamp = true,
            .max_anisotropy = 16,
            .mip_lod_bias = false,
        },
        .surfaces = .{
            .supported = has_runtime,
            .platforms = contract.SurfacePlatformSet.init(&.{.cocoa}),
            .formats = contract.TextureFormatSet.init(&.{ .bgra8_unorm, .bgra8_srgb }),
            .color_spaces = contract.ColorSpaceSet.init(&.{.srgb}),
            .present_modes = contract.PresentModeSet.init(&.{ .fifo, .immediate }),
            .usages = .{
                .copy_src = true,
                .copy_dst = true,
                .color_attachment = true,
                .present = true,
            },
            .max_extent = .{ .width = 16_384, .height = 16_384 },
            .max_frames_in_flight = 3,
        },
    };
}

pub fn metalTargetProfile(family: gpu_abi.MetalGpuFamily, allow_agx: bool) gpu_abi.TargetProfile {
    var caps = staticCapabilities(true);
    caps.metal_family = family;
    if (allow_agx or gpu_abi.supportsNativeMetalAgx(family)) {
        caps.artifact_formats.insert(.metal_agx);
    }
    return caps.defaultTargetProfile(.exact) catch gpu_abi.TargetProfile.offlineForMetalFamily(family);
}

pub fn createArtifact(ptr: *anyopaque, request: contract.CompileRequest) contract.BackendError!contract.KernelArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    return switch (request.requested_format) {
        .metal_msl => switch (request.payload) {
            .text => |source| createMslArtifact(state, request, source),
            .bytes => |source| createMslArtifact(state, request, source),
            .none => error.UnsupportedOperation,
            .words_u32 => error.UnsupportedArtifactFormat,
        },
        .metal_agx => switch (request.payload) {
            .bytes => |bytes| createBinaryArtifact(state, request, .metal_agx, bytes),
            .none => error.UnsupportedOperation,
            .text, .words_u32 => error.UnsupportedArtifactFormat,
        },
        .metal_metallib => switch (request.payload) {
            .bytes => |bytes| createBinaryArtifact(state, request, .metal_metallib, bytes),
            .none => error.UnsupportedOperation,
            .text, .words_u32 => error.UnsupportedArtifactFormat,
        },
        else => error.UnsupportedOperation,
    };
}

fn createBinaryArtifact(
    state: *State,
    request: contract.CompileRequest,
    format: gpu_abi.ArtifactFormat,
    bytes: []const u8,
) contract.BackendError!contract.KernelArtifact {
    if (request.kernel_name.len == 0) return error.InvalidArtifact;
    if (bytes.len == 0) return error.InvalidArtifact;

    var artifact = contract.KernelArtifact.init(state.allocator, .{
        .backend = .metal,
        .format = format,
        .entry_name = request.kernel_name,
        .argument_count = request.argument_count,
        .scalar_argument_count = request.scalar_argument_count,
        .diagnostic_id = request.diagnostic_id,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    try artifact.setOwnedBytes(bytes);
    return artifact;
}

fn createMslArtifact(
    state: *State,
    request: contract.CompileRequest,
    source: []const u8,
) contract.BackendError!contract.KernelArtifact {
    if (request.kernel_name.len == 0) return error.InvalidArtifact;
    if (source.len == 0) return error.InvalidArtifact;

    var artifact = contract.KernelArtifact.init(state.allocator, .{
        .backend = .metal,
        .format = .metal_msl,
        .entry_name = request.kernel_name,
        .argument_count = request.argument_count,
        .scalar_argument_count = request.scalar_argument_count,
        .diagnostic_id = request.diagnostic_id,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    try artifact.setOwnedText(source);
    return artifact;
}

pub fn createRenderArtifact(ptr: *anyopaque, desc: contract.RenderPipelineDesc) contract.BackendError!contract.RenderArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    var artifact = contract.RenderArtifact.init(state.allocator, .{
        .backend = .metal,
        .pipeline = desc,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    switch (desc.format) {
        .metal_msl => switch (desc.payload) {
            .text => |text| if (text.len == 0) return error.InvalidRenderArtifact else try artifact.setOwnedText(text),
            else => return error.InvalidRenderArtifact,
        },
        .metal_metallib => switch (desc.payload) {
            .bytes => |bytes| if (bytes.len == 0) return error.InvalidRenderArtifact else try artifact.setOwnedBytes(bytes),
            else => return error.InvalidRenderArtifact,
        },
        else => return error.UnsupportedArtifactFormat,
    }
    return artifact;
}

pub fn lowerScalarArgument(arg: gpu_abi.ScalarArgument) runtime_mod.ScalarArgument {
    return switch (arg) {
        .i32 => |value| .{ .tag = .i32, .bits = @as(u32, @bitCast(value)) },
        .u32 => |value| .{ .tag = .u32, .bits = value },
        .i64 => |value| .{ .tag = .i64, .bits = @bitCast(value) },
        .u64 => |value| .{ .tag = .u64, .bits = value },
        .f32 => |value| .{ .tag = .f32, .bits = @as(u32, @bitCast(value)) },
        .f64 => |value| .{ .tag = .f64, .bits = @bitCast(value) },
    };
}

pub fn destroyObject(ptr: *anyopaque, id: BackendObjectId) void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.objects.remove(id)) |removed| {
        var object = removed;
        releaseLinked(state, &object);
        deinitObject(state, &object);
    }
}

pub fn releaseLinked(state: *State, object: *Object) void {
    switch (object.*) {
        .surface => |*surface| {
            if (surface.acquired_texture) |texture_id| _ = state.objects.remove(texture_id);
            if (surface.acquired_frame) |frame_id| if (state.objects.remove(frame_id)) |removed| {
                var frame_object = removed;
                deinitObject(state, &frame_object);
            };
        },
        .surface_frame => |*frame| if (!frame.presented) {
            _ = state.objects.remove(frame.texture_id);
            if (state.getSurfaceById(frame.surface_id)) |surface| {
                surface.acquired_frame = null;
                surface.acquired_texture = null;
            }
        },
        else => {},
    }
}

pub fn deinitHandle(ptr: *anyopaque, allocator: Allocator) void {
    _ = allocator;
    const state: *State = @ptrCast(@alignCast(ptr));
    state.deinit();
}

pub fn deinitObject(state: *State, object: *Object) void {
    switch (object.*) {
        .sequence => |*sequence| sequence.deinit(),
        .direct_sequence => |seq| if (state.runtime.directPtr()) |direct| direct.destroySequence(seq),
        .loaded_artifact => |*artifact| artifact.kernel.deinit(),
        .direct_loaded_artifact => |artifact| if (state.runtime.directPtr()) |direct| direct.unloadKernel(artifact.kernel),
        .buffer => |*buffer| buffer.deinit(),
        .direct_buffer => |buffer| if (state.runtime.directPtr()) |direct| direct.destroyBuffer(buffer),
        .stream => |stream| if (stream.native) |native_stream| {
            if (state.runtime.ptr()) |rt| rt.destroyStream(native_stream);
        },
        .direct_stream => |stream| if (state.runtime.directPtr()) |direct| direct.destroyStream(stream),
        .event => |event| if (event.native) |native_event| {
            if (state.runtime.ptr()) |rt| rt.destroyEvent(native_event);
        },
        .direct_event => |event| if (state.runtime.directPtr()) |direct| direct.destroyEvent(event.native),
        .texture => |*texture| if (!texture.lent) texture.native.deinit(),
        .render_pipeline => |pipeline| {
            releaseNative(pipeline.state);
            if (pipeline.depth_state) |depth_state| releaseNative(depth_state);
        },
        .render_bindings => {},
        .render_bundle => |*bundle| {
            if (bundle.replay) |*replay| replay.deinit(state.allocator);
            if (bundle.commands) |commands| releaseNative(commands);
            if (bundle.push) |push| releaseNative(push);
            state.allocator.free(bundle.runs);
            state.allocator.free(bundle.resources);
        },
        .surface => |*surface| surface.surface.deinit(),
        .surface_frame => |*frame| if (!frame.presented) frame.frame.release(),
    }
    object.* = undefined;
}
