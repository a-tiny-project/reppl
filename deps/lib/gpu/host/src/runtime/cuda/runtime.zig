const std = @import("std");
const builtin = @import("builtin");

const driver_mod = @import("gpu_driver").cuda;
const cubin = @import("root.zig").cubin;

const log = std.log.scoped(.cuda_runtime);

pub const Driver = driver_mod.Driver;
const CUjit_option = driver_mod.CUjit_option;
const CUresult = driver_mod.CUresult;
const CUdevice_attribute = driver_mod.CUdevice_attribute;
const CUfunction_attribute = driver_mod.CUfunction_attribute;
pub const Error = driver_mod.Error;
pub const PtxLoadError = Error || error{InvalidArtifact};
pub const CubinLoadError = Error || cubin.Error || error{ArtifactArchitectureMismatch};
pub const CubinFailure = struct { artifact_sm: u32, device_sm: u32 };
const ImageKind = enum { ptx, cubin };
pub const CUdevice = driver_mod.CUdevice;
pub const CUcontext = driver_mod.CUcontext;
pub const CUmodule = driver_mod.CUmodule;
pub const CUfunction = driver_mod.CUfunction;
pub const CUdeviceptr = driver_mod.CUdeviceptr;
pub const CUstream = driver_mod.CUstream;
pub const CUevent = driver_mod.CUevent;
pub const CUgraph = driver_mod.CUgraph;
pub const CUgraphExec = driver_mod.CUgraphExec;

fn contextFailure(drv: *const Driver, stage: []const u8, transition: CUresult, action: CUresult) noreturn {
    var current: CUcontext = null;
    const observed = drv.cuCtxGetCurrent(&current);
    std.debug.panic(
        "CUDA context {s}: transition={s} action={s} current={?*} readback={s}",
        .{ stage, @tagName(transition), @tagName(action), current, @tagName(observed) },
    );
}

fn createContext(drv: *Driver, device: CUdevice) CUcontext {
    var ctx: CUcontext = null;
    const created = drv.cuCtxCreate_v2(&ctx, 0, device);
    if (created != .success) contextFailure(drv, "create", created, .success);
    var popped: CUcontext = null;
    const restored = drv.cuCtxPopCurrent_v2(&popped);
    if (restored != .success or popped != ctx) contextFailure(drv, "initial pop", restored, created);
    return ctx;
}

fn destroyContext(drv: *Driver, ctx: CUcontext) void {
    const destroyed = drv.cuCtxDestroy_v2(ctx);
    if (destroyed != .success) contextFailure(drv, "destroy", destroyed, .success);
}

pub const Device = struct {
    handle: CUdevice,
    name_buf: [256]u8 = @as([256]u8, @splat(0)),
    name_len: u8 = 0,
    compute_capability: ComputeCapability = .{ .major = 0, .minor = 0 },
    shared_memory_per_block: u32 = 48 * 1024,
    shared_memory_per_block_optin: u32 = 48 * 1024,

    pub const ComputeCapability = struct { major: i32, minor: i32 };

    pub fn name(self: *const Device) []const u8 {
        return self.name_buf[0..self.name_len];
    }

    pub fn supportsTf32TensorOps(self: *const Device) bool {
        return self.compute_capability.major >= 8;
    }

    pub fn dynamicSharedMemoryLimit(self: *const Device) u32 {
        return @max(self.shared_memory_per_block, self.shared_memory_per_block_optin);
    }
};

pub const StreamOptions = struct {
    non_blocking: bool = false,
};

pub const Runtime = struct {
    allocator: std.mem.Allocator,
    driver: Driver,
    resource_api: ?driver_mod.ResourceApi = null,
    host_register_api: ?driver_mod.HostRegisterApi = null,
    ctx: CUcontext,
    device: Device,
    module_cache: ModuleCache,
    load_failure: ?CubinFailure = null,
    default_stream_cached: ?*Stream,
    live_streams: std.AutoHashMapUnmanaged(*Stream, void),

    pub fn init(allocator: std.mem.Allocator, device_ordinal: i32) Error!Runtime {
        var drv = try Driver.open(allocator);
        errdefer drv.close();
        try drv.fromResult(drv.cuInit(0));

        var count: c_int = 0;
        try drv.fromResult(drv.cuDeviceGetCount(&count));
        if (count <= 0) return Error.CudaNoDevice;
        if (device_ordinal < 0 or device_ordinal >= count) {
            return Error.CudaInvalidDevice;
        }

        var dev_handle: CUdevice = 0;
        try drv.fromResult(drv.cuDeviceGet(&dev_handle, @intCast(device_ordinal)));
        const device = try queryDevice(&drv, dev_handle);

        const ctx = createContext(&drv, dev_handle);

        return .{
            .allocator = allocator,
            .driver = drv,
            .resource_api = driver_mod.ResourceApi.load(&drv),
            .host_register_api = driver_mod.HostRegisterApi.load(&drv),
            .ctx = ctx,
            .device = device,
            .module_cache = .{},
            .default_stream_cached = null,
            .live_streams = .{},
        };
    }

    pub fn deinit(self: *Runtime) void {
        if (self.live_streams.count() != 0) {
            std.debug.panic(
                "Runtime.deinit: {d} caller-created stream(s) still live",
                .{self.live_streams.count()},
            );
        }
        self.live_streams.deinit(self.allocator);
        self.module_cache.deinit(self);
        if (self.default_stream_cached) |s| self.allocator.destroy(s);
        destroyContext(&self.driver, self.ctx);
        self.driver.close();
        self.* = undefined;
    }

    pub fn defaultStream(self: *Runtime) Error!*Stream {
        if (self.default_stream_cached) |s| return s;
        const s = self.allocator.create(Stream) catch return Error.CudaOutOfMemory;
        s.* = .{
            .runtime = self,
            .handle = null,
            .is_default = true,
            .poisoned = false,
        };
        self.default_stream_cached = s;
        return s;
    }

    pub fn call(
        self: *Runtime,
        function: anytype,
        args: std.meta.ArgsTuple(@typeInfo(@TypeOf(function)).pointer.child),
    ) CUresult {
        const entered = self.driver.cuCtxPushCurrent_v2(self.ctx);
        if (entered != .success) contextFailure(&self.driver, "push", entered, .success);
        const result = @call(.auto, function, args);
        var popped: CUcontext = null;
        const restored = self.driver.cuCtxPopCurrent_v2(&popped);
        if (restored != .success or popped != self.ctx) {
            contextFailure(&self.driver, "pop", restored, result);
        }
        return result;
    }

    pub fn synchronize(self: *Runtime) Error!void {
        try self.driver.fromResult(self.call(self.driver.cuCtxSynchronize, .{}));
    }

    pub fn loadPtx(self: *Runtime, ptx: []const u8) PtxLoadError!*Module {
        self.load_failure = null;
        try requirePtxText(ptx);
        return self.module_cache.load(self, ptx, .ptx);
    }

    pub fn loadCubin(self: *Runtime, image: []const u8) CubinLoadError!*Module {
        self.load_failure = null;
        const artifact_sm = try cubin.admit(image);
        const capability = self.device.compute_capability;
        const device_sm = @as(u32, @intCast(capability.major)) * 10 +
            @as(u32, @intCast(capability.minor));
        if (artifact_sm != device_sm) {
            self.load_failure = .{ .artifact_sm = artifact_sm, .device_sm = device_sm };
            return error.ArtifactArchitectureMismatch;
        }
        return self.module_cache.load(self, image, .cubin);
    }

    pub fn createStream(self: *Runtime) Error!*Stream {
        return self.createStreamWithOptions(.{});
    }

    pub fn createStreamWithOptions(self: *Runtime, options: StreamOptions) Error!*Stream {
        const stream = self.allocator.create(Stream) catch return Error.CudaOutOfMemory;
        errdefer self.allocator.destroy(stream);

        const flags: c_uint = if (options.non_blocking)
            driver_mod.stream_non_blocking
        else
            driver_mod.stream_default;

        var handle: CUstream = null;
        errdefer if (handle != null) {
            _ = self.call(self.driver.cuStreamDestroy_v2, .{handle});
        };
        try self.driver.fromResult(self.call(self.driver.cuStreamCreate, .{ &handle, flags }));

        self.live_streams.put(self.allocator, stream, {}) catch return Error.CudaOutOfMemory;

        stream.* = .{
            .runtime = self,
            .handle = handle,
            .is_default = false,
            .poisoned = false,
        };
        return stream;
    }

    pub fn registerHostMemory(self: *Runtime, bytes: []u8) Error!void {
        if (bytes.len == 0) return Error.CudaInvalidValue;
        const api = self.host_register_api orelse return Error.CudaNotSupported;
        try self.driver.fromResult(self.call(api.cuMemHostRegister_v2, .{
            @as(*anyopaque, @ptrCast(bytes.ptr)),
            bytes.len,
            0,
        }));
    }

    pub fn unregisterHostMemory(self: *Runtime, bytes: []u8) void {
        if (bytes.len == 0) return;
        const api = self.host_register_api orelse return;
        _ = self.call(api.cuMemHostUnregister, .{@as(*anyopaque, @ptrCast(bytes.ptr))});
    }

    pub fn destroyStream(self: *Runtime, stream: *Stream) void {
        std.debug.assert(!stream.is_default);
        if (self.live_streams.remove(stream)) {
            _ = self.call(self.driver.cuStreamDestroy_v2, .{stream.handle});
            self.allocator.destroy(stream);
        } else {
            std.debug.panic("Runtime.destroyStream: unknown stream {*}", .{stream});
        }
    }

    pub fn createEvent(self: *Runtime) Error!*Event {
        const event = self.allocator.create(Event) catch return Error.CudaOutOfMemory;
        errdefer self.allocator.destroy(event);

        var handle: CUevent = null;
        errdefer if (handle != null) {
            _ = self.call(self.driver.cuEventDestroy_v2, .{handle});
        };
        try self.driver.fromResult(self.call(self.driver.cuEventCreate, .{ &handle, 0 }));

        event.* = .{ .runtime = self, .handle = handle };
        return event;
    }

    pub fn destroyEvent(self: *Runtime, event: *Event) void {
        _ = self.call(self.driver.cuEventDestroy_v2, .{event.handle});
        self.allocator.destroy(event);
    }

    pub fn recordGraph(self: *Runtime, dispatches: []const GraphDispatch, failed_index: *?usize) Error!Graph {
        failed_index.* = null;
        const api = driver_mod.GraphApi.load(&self.driver) orelse return error.CudaNotSupported;
        const begin = api.cuStreamBeginCapture_v2;
        const end = api.cuStreamEndCapture;
        const instantiate = api.cuGraphInstantiateWithFlags;
        const destroy_graph = api.cuGraphDestroy;
        std.debug.assert(dispatches.len > 0);

        const stream = try self.createStream();
        defer self.destroyStream(stream);
        var capturing = true;
        errdefer if (capturing) {
            var abandoned: CUgraph = null;
            if (self.call(end, .{ stream.handle, &abandoned }) == .success and abandoned != null) {
                _ = self.call(destroy_graph, .{abandoned});
            }
        };
        try self.driver.fromResult(self.call(begin, .{ stream.handle, 0 }));
        for (dispatches, 0..) |dispatch, index| {
            failed_index.* = index;
            try dispatch.kernel.launchOnStream(
                stream,
                dispatch.grid,
                dispatch.block,
                dispatch.shared_mem_bytes,
                dispatch.args,
            );
        }
        var graph: CUgraph = null;
        defer if (graph != null) {
            _ = self.call(destroy_graph, .{graph});
        };
        failed_index.* = null;
        try self.driver.fromResult(self.call(end, .{ stream.handle, &graph }));
        capturing = false;
        var exec_handle: CUgraphExec = null;
        errdefer if (exec_handle != null) {
            _ = self.call(api.cuGraphExecDestroy, .{exec_handle});
        };
        try self.driver.fromResult(self.call(instantiate, .{ &exec_handle, graph, 0 }));
        return .{ .runtime = self, .api = api, .handle = exec_handle };
    }
};

pub const GraphDispatch = struct {
    kernel: Kernel,
    grid: [3]u32,
    block: [3]u32,
    shared_mem_bytes: u32,
    args: []const KernelArg,
};

pub const Graph = struct {
    runtime: *Runtime,
    api: driver_mod.GraphApi,
    handle: CUgraphExec,

    pub fn launch(self: *Graph, stream: *Stream) Error!void {
        if (stream.poisoned) return error.CudaStreamPoisoned;
        const rt = self.runtime;
        rt.driver.fromResult(rt.call(self.api.cuGraphLaunch, .{ self.handle, stream.handle })) catch |err| {
            stream.poisoned = true;
            return err;
        };
    }

    pub fn deinit(self: *Graph) void {
        self.runtime.synchronize() catch @panic("CUDA graph destruction requires completion");
        _ = self.runtime.call(self.api.cuGraphExecDestroy, .{self.handle});
        self.* = undefined;
    }
};

fn queryDevice(drv: *const Driver, handle: CUdevice) Error!Device {
    var device = Device{ .handle = handle };
    try drv.fromResult(drv.cuDeviceGetName(device.name_buf[0..].ptr, @intCast(device.name_buf.len), handle));
    const name_len = std.mem.indexOfScalar(u8, device.name_buf[0..], 0) orelse device.name_buf.len;
    device.name_len = @intCast(@min(name_len, std.math.maxInt(u8)));

    var major: c_int = 0;
    var minor: c_int = 0;
    try drv.fromResult(drv.cuDeviceGetAttribute(&major, .compute_capability_major, handle));
    try drv.fromResult(drv.cuDeviceGetAttribute(&minor, .compute_capability_minor, handle));
    device.compute_capability = .{
        .major = @intCast(major),
        .minor = @intCast(minor),
    };

    const base_shared = try queryDeviceU32(drv, handle, .max_shared_memory_per_block);
    device.shared_memory_per_block = base_shared;
    device.shared_memory_per_block_optin = queryDeviceU32OrDefault(
        drv,
        handle,
        .max_shared_memory_per_block_optin,
        base_shared,
    );
    return device;
}

fn queryDeviceU32(drv: *const Driver, handle: CUdevice, attr: CUdevice_attribute) Error!u32 {
    var value: c_int = 0;
    try drv.fromResult(drv.cuDeviceGetAttribute(&value, attr, handle));
    if (value < 0) return Error.CudaInvalidValue;
    return @intCast(value);
}

fn queryDeviceU32OrDefault(
    drv: *const Driver,
    handle: CUdevice,
    attr: CUdevice_attribute,
    default_value: u32,
) u32 {
    return queryDeviceU32(drv, handle, attr) catch default_value;
}

pub const Stream = struct {
    runtime: *Runtime,
    handle: CUstream,
    is_default: bool,
    poisoned: bool,

    pub fn synchronize(self: *Stream) Error!void {
        if (self.poisoned) return Error.CudaStreamPoisoned;
        self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuStreamSynchronize, .{self.handle}),
        ) catch |err| {
            self.poisoned = true;
            return err;
        };
    }

    pub fn query(self: *Stream) Error!bool {
        if (self.poisoned) return Error.CudaStreamPoisoned;
        const r = self.runtime.call(self.runtime.driver.cuStreamQuery, .{self.handle});
        if (r == .success) return true;
        if (r == .not_ready) return false;
        self.poisoned = true;
        try self.runtime.driver.fromResult(r);
        unreachable;
    }

    pub fn waitEvent(self: *Stream, event: *Event) Error!void {
        if (self.poisoned) return Error.CudaStreamPoisoned;
        self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuStreamWaitEvent, .{ self.handle, event.handle, 0 }),
        ) catch |err| {
            self.poisoned = true;
            return err;
        };
    }
};

pub const Event = struct {
    runtime: *Runtime,
    handle: CUevent,

    pub fn record(self: *Event, stream: *Stream) Error!void {
        if (stream.poisoned) return Error.CudaStreamPoisoned;
        self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuEventRecord, .{ self.handle, stream.handle }),
        ) catch |err| {
            stream.poisoned = true;
            return err;
        };
    }

    pub fn synchronize(self: *Event) Error!void {
        try self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuEventSynchronize, .{self.handle}),
        );
    }

    pub fn query(self: *Event) Error!bool {
        const r = self.runtime.call(self.runtime.driver.cuEventQuery, .{self.handle});
        if (r == .success) return true;
        if (r == .not_ready) return false;
        try self.runtime.driver.fromResult(r);
        unreachable;
    }

    pub fn elapsedMs(self: *Event, start: *Event) Error!f32 {
        var out: f32 = 0;
        try self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuEventElapsedTime, .{ &out, start.handle, self.handle }),
        );
        return out;
    }
};

pub const Module = struct {
    runtime: *Runtime,
    handle: CUmodule,
    image_hash: u64,
    image_bytes: []const u8,
    image_kind: ImageKind,
    ref_count: usize,

    pub fn getKernel(self: *Module, kernel_name: [:0]const u8) Error!Kernel {
        var func: CUfunction = null;
        try self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuModuleGetFunction, .{ &func, self.handle, kernel_name.ptr }),
        );
        var kernel = Kernel{ .module = self, .handle = func, .name = kernel_name };
        if (self.runtime.resource_api) |api| kernel.static_shared_bytes = try kernel.attribute(api, .shared_size_bytes);
        return kernel;
    }

    pub fn retain(self: *Module) Error!*Module {
        if (self.ref_count == std.math.maxInt(usize)) return Error.CudaOutOfMemory;
        self.ref_count += 1;
        return self;
    }

    pub fn release(self: *Module) void {
        std.debug.assert(self.ref_count != 0);
        self.ref_count -= 1;
        if (self.ref_count != 0) return;

        const rt = self.runtime;
        _ = rt.call(rt.driver.cuModuleUnload, .{self.handle});
        const key = ModuleCacheKey{ .kind = self.image_kind, .bytes = self.image_bytes };
        if (rt.module_cache.map.fetchRemove(key)) |entry| {
            rt.allocator.free(entry.key.bytes);
        }
        rt.allocator.destroy(self);
    }

    pub fn deinit(self: *Module) void {
        self.release();
    }
};

pub const Kernel = struct {
    module: *Module,
    handle: CUfunction,
    name: [:0]const u8,
    static_shared_bytes: ?u32 = null,

    fn attribute(self: Kernel, api: driver_mod.ResourceApi, attr: CUfunction_attribute) Error!u32 {
        const rt = self.module.runtime;
        var value: c_int = 0;
        try rt.driver.fromResult(rt.call(api.cuFuncGetAttribute, .{ &value, attr, self.handle }));
        return std.math.cast(u32, value) orelse Error.CudaInvalidValue;
    }

    pub fn resources(self: Kernel, block: [3]u32, dynamic_shared_bytes: u32) Error!@import("gpu_abi").body.Resources {
        const rt = self.module.runtime;
        const api = rt.resource_api orelse return Error.CudaNotSupported;
        const threads = std.math.mul(u64, block[0], block[1]) catch return Error.CudaInvalidValue;
        const total = std.math.mul(u64, threads, block[2]) catch return Error.CudaInvalidValue;
        const count = std.math.cast(c_int, total) orelse return Error.CudaInvalidValue;
        if (count <= 0) return Error.CudaInvalidValue;
        const max_threads = try self.attribute(api, .max_threads_per_block);
        const static_shared = self.static_shared_bytes orelse try self.attribute(api, .shared_size_bytes);
        const optin_limit = rt.device.dynamicSharedMemoryLimit();
        var active: c_int = 0;
        if (total <= max_threads and @as(u64, static_shared) + dynamic_shared_bytes <= optin_limit) {
            try self.configureSharedMemory(dynamic_shared_bytes, static_shared);
            try rt.driver.fromResult(rt.call(api.cuOccupancyMaxActiveBlocksPerMultiprocessor, .{
                &active, self.handle, count, @as(usize, dynamic_shared_bytes),
            }));
        }
        var version: c_int = 0;
        try rt.driver.fromResult(rt.driver.cuDriverGetVersion(&version));
        const cc = rt.device.compute_capability;
        const major = std.math.cast(u32, cc.major) orelse return Error.CudaInvalidValue;
        const minor = std.math.cast(u32, cc.minor) orelse return Error.CudaInvalidValue;
        const sm = std.math.add(u32, std.math.mul(u32, major, 10) catch return Error.CudaInvalidValue, minor) catch return Error.CudaInvalidValue;
        return .{
            .profile = .{
                .name = rt.device.name(),
                .target = .cuda,
                .cuda_sm = sm,
                .driver_version = std.math.cast(u32, version) orelse return Error.CudaInvalidValue,
            },
            .registers_per_thread = try self.attribute(api, .num_regs),
            .local_bytes_per_thread = try self.attribute(api, .local_size_bytes),
            .static_shared_bytes = static_shared,
            .max_dynamic_shared_bytes = try self.attribute(api, .max_dynamic_shared_size_bytes),
            .constant_bytes = try self.attribute(api, .const_size_bytes),
            .max_threads_per_block = max_threads,
            .threads_per_block = @intCast(count),
            .active_blocks_per_multiprocessor = std.math.cast(u32, active) orelse return Error.CudaInvalidValue,
        };
    }

    pub fn launch(
        self: Kernel,
        grid: [3]u32,
        block: [3]u32,
        shared_mem_bytes: u32,
        args: []const KernelArg,
    ) Error!void {
        try self.launchImpl(null, grid, block, shared_mem_bytes, args);
    }

    pub fn launchOnStream(
        self: Kernel,
        stream: *Stream,
        grid: [3]u32,
        block: [3]u32,
        shared_mem_bytes: u32,
        args: []const KernelArg,
    ) Error!void {
        if (stream.poisoned) return Error.CudaStreamPoisoned;
        try self.launchImpl(stream, grid, block, shared_mem_bytes, args);
    }

    fn launchImpl(
        self: Kernel,
        stream: ?*Stream,
        grid: [3]u32,
        block: [3]u32,
        shared_mem_bytes: u32,
        args: []const KernelArg,
    ) Error!void {
        var storage: [max_kernel_args]KernelArgStorage = undefined;
        var params: [max_kernel_args]?*anyopaque = undefined;
        if (args.len > max_kernel_args) return Error.CudaInvalidValue;

        for (args, 0..) |arg, i| {
            storage[i] = KernelArgStorage.from(arg);
            params[i] = @ptrCast(&storage[i].bytes);
        }

        const drv = &self.module.runtime.driver;
        try self.configureDynamicSharedMemory(shared_mem_bytes);
        drv.fromResult(self.module.runtime.call(drv.cuLaunchKernel, .{
            self.handle,
            grid[0],
            grid[1],
            grid[2],
            block[0],
            block[1],
            block[2],
            shared_mem_bytes,
            if (stream) |s| s.handle else null,
            params[0..args.len].ptr,
            null,
        })) catch |err| {
            if (stream) |s| s.poisoned = true;
            return err;
        };
    }

    fn configureSharedMemory(self: Kernel, dynamic_bytes: u32, static_bytes: u32) Error!void {
        const rt = self.module.runtime;
        const total = @as(u64, dynamic_bytes) + static_bytes;
        const limit = rt.device.dynamicSharedMemoryLimit();
        if (total > limit) return Error.CudaInvalidValue;
        if (total <= rt.device.shared_memory_per_block) return;
        const allowed = limit - static_bytes;
        try rt.driver.fromResult(rt.call(rt.driver.cuFuncSetAttribute, .{
            self.handle,
            .max_dynamic_shared_size_bytes,
            std.math.cast(c_int, allowed) orelse return Error.CudaInvalidValue,
        }));
    }

    fn configureDynamicSharedMemory(self: Kernel, shared_mem_bytes: u32) Error!void {
        if (self.static_shared_bytes) |static_bytes| return self.configureSharedMemory(shared_mem_bytes, static_bytes);
        if (self.module.runtime.resource_api) |api| return self.configureSharedMemory(shared_mem_bytes, try self.attribute(api, .shared_size_bytes));
        const device = &self.module.runtime.device;
        if (shared_mem_bytes <= device.shared_memory_per_block) return;
        if (shared_mem_bytes > device.shared_memory_per_block_optin) return Error.CudaInvalidValue;
        const rt = self.module.runtime;
        try rt.driver.fromResult(rt.call(rt.driver.cuFuncSetAttribute, .{
            self.handle,
            .max_dynamic_shared_size_bytes,
            std.math.cast(c_int, shared_mem_bytes) orelse return Error.CudaInvalidValue,
        }));
    }
};

pub const max_kernel_args: usize = 32;

pub const KernelArg = union(enum) {
    i32: i32,
    u32: u32,
    i64: i64,
    u64: u64,
    f32: f32,
    f64: f64,
    device_ptr: CUdeviceptr,
};

const KernelArgStorage = extern struct {
    bytes: [8]u8 align(8),

    fn from(arg: KernelArg) KernelArgStorage {
        var out: KernelArgStorage = .{ .bytes = @as([8]u8, @splat(0)) };
        switch (arg) {
            .i32 => |v| std.mem.writeInt(i32, out.bytes[0..4], v, .little),
            .u32 => |v| std.mem.writeInt(u32, out.bytes[0..4], v, .little),
            .i64 => |v| std.mem.writeInt(i64, out.bytes[0..8], v, .little),
            .u64 => |v| std.mem.writeInt(u64, out.bytes[0..8], v, .little),
            .f32 => |v| std.mem.writeInt(u32, out.bytes[0..4], @bitCast(v), .little),
            .f64 => |v| std.mem.writeInt(u64, out.bytes[0..8], @bitCast(v), .little),
            .device_ptr => |v| std.mem.writeInt(u64, out.bytes[0..8], v, .little),
        }
        return out;
    }
};

const ModuleCacheKey = struct { kind: ImageKind, bytes: []const u8 };

const ModuleCacheContext = struct {
    pub fn hash(_: ModuleCacheContext, key: ModuleCacheKey) u64 {
        return std.hash.XxHash3.hash(@backingInt(key.kind), key.bytes);
    }

    pub fn eql(_: ModuleCacheContext, a: ModuleCacheKey, b: ModuleCacheKey) bool {
        return a.kind == b.kind and std.mem.eql(u8, a.bytes, b.bytes);
    }
};

pub const ModuleCache = struct {
    map: std.HashMapUnmanaged(
        ModuleCacheKey,
        *Module,
        ModuleCacheContext,
        std.hash_map.default_max_load_percentage,
    ) = .{},

    fn load(
        self: *ModuleCache,
        runtime: *Runtime,
        image: []const u8,
        kind: ImageKind,
    ) Error!*Module {
        if (self.map.get(.{ .kind = kind, .bytes = image })) |existing|
            return try existing.retain();

        const key = runtime.allocator.dupe(u8, image) catch return Error.CudaOutOfMemory;
        errdefer runtime.allocator.free(key);

        var handle: CUmodule = null;
        switch (kind) {
            .ptx => {
                const ptx_z = runtime.allocator.dupeSentinel(u8, image, 0) catch
                    return Error.CudaOutOfMemory;
                defer runtime.allocator.free(ptx_z);
                try loadPtxWithJitLog(runtime, &handle, ptx_z.ptr);
            },
            .cubin => try runtime.driver.fromResult(
                runtime.call(runtime.driver.cuModuleLoadData, .{ &handle, key.ptr }),
            ),
        }
        errdefer if (handle != null) {
            _ = runtime.call(runtime.driver.cuModuleUnload, .{handle});
        };

        const module = runtime.allocator.create(Module) catch return Error.CudaOutOfMemory;
        errdefer runtime.allocator.destroy(module);
        module.* = .{
            .runtime = runtime,
            .handle = handle,
            .image_hash = ModuleCacheContext.hash(.{}, .{ .kind = kind, .bytes = image }),
            .image_bytes = key,
            .image_kind = kind,
            .ref_count = 1,
        };

        self.map.put(runtime.allocator, .{ .kind = kind, .bytes = key }, module) catch
            return Error.CudaOutOfMemory;
        return module;
    }

    pub fn deinit(self: *ModuleCache, runtime: *Runtime) void {
        var it = self.map.iterator();
        while (it.next()) |entry| {
            const module = entry.value_ptr.*;
            _ = runtime.call(runtime.driver.cuModuleUnload, .{module.handle});
            runtime.allocator.destroy(module);
            runtime.allocator.free(entry.key_ptr.bytes);
        }
        self.map.deinit(runtime.allocator);
        self.* = .{};
    }
};

const jit_log_bytes: usize = 16 * 1024;

fn requirePtxText(bytes: []const u8) error{InvalidArtifact}!void {
    if (!std.unicode.utf8ValidateSlice(bytes)) return error.InvalidArtifact;
    for (bytes) |byte| {
        if ((byte < 32 and !std.ascii.isWhitespace(byte)) or byte == 127)
            return error.InvalidArtifact;
    }
    const text = try ptxContent(bytes);
    if (!std.mem.startsWith(u8, text, ".version")) return error.InvalidArtifact;
    const suffix = text[8..];
    const version = try ptxContent(suffix);
    if (version.len == suffix.len) return error.InvalidArtifact;
    var end: usize = 0;
    while (end < version.len and !std.ascii.isWhitespace(version[end]) and version[end] != '/')
        end += 1;
    var parts = std.mem.splitScalar(u8, version[0..end], '.');
    const major = parts.next() orelse return error.InvalidArtifact;
    const minor = parts.next() orelse return error.InvalidArtifact;
    if (major.len == 0 or minor.len == 0 or parts.next() != null) return error.InvalidArtifact;
    for (major) |digit| if (!std.ascii.isDigit(digit)) return error.InvalidArtifact;
    for (minor) |digit| if (!std.ascii.isDigit(digit)) return error.InvalidArtifact;
}

fn ptxContent(bytes: []const u8) error{InvalidArtifact}![]const u8 {
    var index: usize = 0;
    while (index < bytes.len) {
        if (std.ascii.isWhitespace(bytes[index])) {
            index += 1;
        } else if (std.mem.startsWith(u8, bytes[index..], "//")) {
            index = if (std.mem.indexOfScalarPos(u8, bytes, index + 2, '\n')) |end|
                end + 1
            else
                bytes.len;
        } else if (std.mem.startsWith(u8, bytes[index..], "/*")) {
            const end = std.mem.indexOfPos(u8, bytes, index + 2, "*/") orelse
                return error.InvalidArtifact;
            index = end + 2;
        } else break;
    }
    return bytes[index..];
}

fn loadPtxWithJitLog(runtime: *Runtime, out: *CUmodule, image: [*]const u8) Error!void {
    var info_log = @as([jit_log_bytes]u8, @splat(0));
    var error_log = @as([jit_log_bytes]u8, @splat(0));
    var options = [_]CUjit_option{
        .info_log_buffer,
        .info_log_buffer_size_bytes,
        .error_log_buffer,
        .error_log_buffer_size_bytes,
        .log_verbose,
    };
    var option_values = [_]?*anyopaque{
        @ptrCast(&info_log[0]),
        @ptrFromInt(info_log.len),
        @ptrCast(&error_log[0]),
        @ptrFromInt(error_log.len),
        @ptrFromInt(1),
    };

    const result = runtime.call(runtime.driver.cuModuleLoadDataEx, .{
        out,
        image,
        @intCast(options.len),
        &options,
        &option_values,
    });
    emitJitLog(result, &info_log, &error_log);
    try runtime.driver.fromResult(result);
}

fn emitJitLog(result: CUresult, info_log: []const u8, error_log: []const u8) void {
    const error_text = logText(error_log);
    if (error_text.len != 0) {
        log.err("CUDA PTX JIT {s}: {s}", .{ @tagName(result), error_text });
    }
    const failure_text = ptxLoadFailureText(result);
    if (failure_text.len != 0) {
        log.err("CUDA PTX JIT {s}: {s}", .{ @tagName(result), failure_text });
    }
    const info_text = logText(info_log);
    if (info_text.len != 0) {
        log.debug("CUDA PTX JIT {s}: {s}", .{ @tagName(result), info_text });
    }
}

fn ptxLoadFailureText(result: CUresult) []const u8 {
    return switch (result) {
        .jit_compiler_not_found => "NVIDIA driver PTX JIT compiler unavailable; fix the installed driver runtime, not CUDA Toolkit compilers",
        .unsupported_ptx_version => "NVIDIA driver PTX JIT does not support the generated PTX version; lower the PTX target or upgrade the driver runtime",
        else => "",
    };
}

fn logText(bytes: []const u8) []const u8 {
    const end = std.mem.indexOfScalar(u8, bytes, 0) orelse bytes.len;
    return std.mem.trim(u8, bytes[0..end], " \t\r\n");
}

pub const DeviceBuffer = struct {
    runtime: *Runtime,
    ptr: CUdeviceptr,
    bytes: usize,

    pub fn alloc(runtime: *Runtime, bytes: usize) Error!DeviceBuffer {
        if (bytes == 0) return Error.CudaInvalidValue;
        var ptr: CUdeviceptr = 0;
        errdefer if (ptr != 0) {
            _ = runtime.call(runtime.driver.cuMemFree_v2, .{ptr});
        };
        try runtime.driver.fromResult(runtime.call(runtime.driver.cuMemAlloc_v2, .{ &ptr, bytes }));
        return .{ .runtime = runtime, .ptr = ptr, .bytes = bytes };
    }

    pub fn deinit(self: *DeviceBuffer) void {
        _ = self.runtime.call(self.runtime.driver.cuMemFree_v2, .{self.ptr});
        self.* = undefined;
    }

    pub fn copyFromHost(self: *DeviceBuffer, host: []const u8) Error!void {
        if (host.len > self.bytes) return Error.CudaInvalidValue;
        try self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuMemcpyHtoD_v2, .{ self.ptr, host.ptr, host.len }),
        );
    }

    pub fn copyFromHostOn(self: *DeviceBuffer, stream: *Stream, host: []const u8) Error!void {
        return self.copyRangeFromHostOn(stream, 0, host);
    }

    pub fn copyRangeFromHostOn(
        self: *DeviceBuffer,
        stream: *Stream,
        byte_offset: usize,
        host: []const u8,
    ) Error!void {
        if (stream.runtime != self.runtime) return Error.CudaInvalidContext;
        if (stream.poisoned) return Error.CudaStreamPoisoned;
        if (byte_offset > self.bytes or host.len > self.bytes - byte_offset) {
            return Error.CudaInvalidValue;
        }
        if (host.len == 0) return;
        const dest = std.math.add(CUdeviceptr, self.ptr, byte_offset) catch return Error.CudaInvalidValue;
        const rt = self.runtime;
        rt.driver.fromResult(rt.call(rt.driver.cuMemcpyHtoDAsync_v2, .{
            dest, host.ptr, host.len, stream.handle,
        })) catch |err| {
            stream.poisoned = true;
            return err;
        };
    }

    pub fn fillWords(self: *DeviceBuffer, pattern: u32) Error!void {
        if (self.bytes % @sizeOf(u32) != 0) return Error.CudaInvalidValue;
        try self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuMemsetD32_v2, .{
                self.ptr, pattern, self.bytes / @sizeOf(u32),
            }),
        );
    }

    pub fn fillWordsOnStream(self: *DeviceBuffer, stream: *Stream, pattern: u32) Error!void {
        return self.fillWordPrefixOnStream(stream, pattern, self.bytes);
    }

    pub fn fillWordPrefixOnStream(self: *DeviceBuffer, stream: *Stream, pattern: u32, byte_size: usize) Error!void {
        if (stream.runtime != self.runtime) return Error.CudaInvalidContext;
        if (stream.poisoned) return Error.CudaStreamPoisoned;
        if (byte_size == 0 or byte_size > self.bytes or byte_size % @sizeOf(u32) != 0) return Error.CudaInvalidValue;
        const rt = self.runtime;
        rt.driver.fromResult(rt.call(rt.driver.cuMemsetD32Async, .{
            self.ptr, pattern, byte_size / @sizeOf(u32), stream.handle,
        })) catch |err| {
            stream.poisoned = true;
            return err;
        };
    }

    pub fn copyToHost(self: *DeviceBuffer, host: []u8) Error!void {
        if (host.len < self.bytes) return Error.CudaInvalidValue;
        return self.copyRangeToHost(0, host[0..self.bytes]);
    }

    pub fn copyRangeToHost(self: *DeviceBuffer, byte_offset: usize, host: []u8) Error!void {
        if (byte_offset > self.bytes or host.len > self.bytes - byte_offset) {
            return Error.CudaInvalidValue;
        }
        if (host.len == 0) return;
        const source = std.math.add(CUdeviceptr, self.ptr, byte_offset) catch return Error.CudaInvalidValue;
        try self.runtime.driver.fromResult(
            self.runtime.call(self.runtime.driver.cuMemcpyDtoH_v2, .{ host.ptr, source, host.len }),
        );
    }
};

comptime {
    if (@alignOf(KernelArgStorage) < 8) {
        @compileError("KernelArgStorage must be at least 8-byte aligned for the CUDA ABI");
    }
}
const FakeState = struct {
    module_loads: u32 = 0,
    module_load_data_ex_calls: u32 = 0,
    module_unloads: u32 = 0,
    last_ptx_ptr: ?[*]const u8 = null,
    last_jit_option_count: c_uint = 0,
    last_jit_options: [8]CUjit_option = undefined,
    module_load_return: CUresult = .success,
    next_module_handle: usize = 0x1000,

    mem_allocs: u32 = 0,
    mem_frees: u32 = 0,
    fill_calls: u32 = 0,
    fill_pattern: u32 = 0,
    fill_words: usize = 0,
    fill_stream: CUstream = null,
    last_alloc_bytes: usize = 0,
    last_freed_ptr: CUdeviceptr = 0,
    mem_alloc_return: CUresult = .success,
    next_device_ptr: CUdeviceptr = 0xdead_beef_0000,

    htod_calls: u32 = 0,
    htod_async_calls: u32 = 0,
    dtoh_calls: u32 = 0,
    last_htod_dst: CUdeviceptr = 0,
    last_htod_bytes: usize = 0,
    last_htod_async_dst: CUdeviceptr = 0,
    last_htod_async_bytes: usize = 0,
    last_htod_async_stream: CUstream = null,
    htod_async_return: CUresult = .success,
    last_dtoh_src: CUdeviceptr = 0,
    last_dtoh_bytes: usize = 0,
    host_register_calls: u32 = 0,
    host_unregister_calls: u32 = 0,
    host_register_return: CUresult = .success,

    sync_calls: u32 = 0,
    current_context: CUcontext = null,
    context_stack: [16]CUcontext = @splat(null),
    context_depth: usize = 0,
    context_create_return: CUresult = .success,
    context_destroy_return: CUresult = .success,
    context_read_return: CUresult = .success,
    context_move_on_error: bool = false,
    context_probe: ?ContextProbe = null,
    context_push_return: CUresult = .success,
    context_pop_return: CUresult = .success,
    sync_return: CUresult = .success,
    sync_context: CUcontext = null,

    launch_calls: u32 = 0,
    last_launch_grid: [3]c_uint = .{ 0, 0, 0 },
    last_launch_block: [3]c_uint = .{ 0, 0, 0 },
    last_launch_shared: c_uint = 0,
    last_launch_stream: CUstream = null,
    launch_return: CUresult = .success,
    expected_arg_count: usize = 0,
    captured_args: [max_kernel_args][8]u8 = undefined,
    resource_return: CUresult = .success,
    static_shared_bytes: c_int = 1024,
    max_dynamic_shared_bytes: c_int = 96 * 1024,
    occupancy_return: CUresult = .success,
    occupancy_calls: u32 = 0,
    func_attribute_calls: u32 = 0,
    last_func_attribute: CUfunction_attribute = .max_dynamic_shared_size_bytes,
    last_func_attribute_value: c_int = 0,
    func_attribute_return: CUresult = .success,

    stream_creates: u32 = 0,
    last_stream_create_flags: c_uint = 0,
    stream_destroys: u32 = 0,
    stream_syncs: u32 = 0,
    stream_queries: u32 = 0,
    stream_wait_events: u32 = 0,
    stream_create_return: CUresult = .success,
    stream_sync_return: CUresult = .success,
    stream_query_return: CUresult = .success,
    next_stream_handle: usize = 0x7000,

    event_creates: u32 = 0,
    event_destroys: u32 = 0,
    event_records: u32 = 0,
    event_syncs: u32 = 0,
    event_queries: u32 = 0,
    event_elapsed_calls: u32 = 0,
    event_create_return: CUresult = .success,
    event_query_return: CUresult = .success,
    event_elapsed_return_ms: f32 = 0.0,
    next_event_handle: usize = 0x9000,

    fn reset(self: *FakeState) void {
        self.* = .{};
    }
};

var fake: FakeState = .{};

fn fakeCuInit(_: c_uint) callconv(.c) CUresult {
    return .success;
}

fn fakeCuDriverGetVersion(out: *c_int) callconv(.c) CUresult {
    out.* = 12080;
    return .success;
}

fn fakeCuDeviceGetCount(out: *c_int) callconv(.c) CUresult {
    out.* = 1;
    return .success;
}

fn fakeCuDeviceGet(out: *CUdevice, _: c_int) callconv(.c) CUresult {
    out.* = 0;
    return .success;
}

fn fakeCuDeviceGetName(out: [*]u8, len: c_int, _: CUdevice) callconv(.c) CUresult {
    if (len <= 0) return .invalid_value;
    const name = "fake cuda";
    const max_len: usize = @intCast(len - 1);
    const count = @min(name.len, max_len);
    @memcpy(out[0..count], name[0..count]);
    out[count] = 0;
    return .success;
}

fn fakeCuDeviceGetAttribute(out: *c_int, attr: CUdevice_attribute, _: CUdevice) callconv(.c) CUresult {
    out.* = switch (attr) {
        .max_shared_memory_per_block => 48 * 1024,
        .compute_capability_major => 8,
        .compute_capability_minor => 0,
        .max_shared_memory_per_block_optin => 100 * 1024,
        else => return .invalid_value,
    };
    return .success;
}

fn fakeCuCtxCreate(out: *CUcontext, _: c_uint, _: CUdevice) callconv(.c) CUresult {
    if (fake.context_create_return != .success and !fake.context_move_on_error) {
        return fake.context_create_return;
    }
    out.* = @ptrFromInt(0x1234_0000);
    _ = fakeCuCtxPushCurrent(out.*);
    return fake.context_create_return;
}

fn fakeCuCtxDestroy(ctx: CUcontext) callconv(.c) CUresult {
    if (fake.context_destroy_return != .success and !fake.context_move_on_error) {
        return fake.context_destroy_return;
    }
    if (fake.current_context == ctx) {
        var popped: CUcontext = null;
        _ = fakeCuCtxPopCurrent(&popped);
    }
    return fake.context_destroy_return;
}

fn fakeCuCtxGetCurrent(out: *CUcontext) callconv(.c) CUresult {
    if (fake.context_probe) |probe| probe.observe();
    out.* = fake.current_context;
    return fake.context_read_return;
}

fn fakeCuCtxPushCurrent(ctx: CUcontext) callconv(.c) CUresult {
    if (fake.context_push_return != .success and !fake.context_move_on_error) {
        return fake.context_push_return;
    }
    std.debug.assert(fake.context_depth < fake.context_stack.len);
    fake.context_stack[fake.context_depth] = fake.current_context;
    fake.context_depth += 1;
    fake.current_context = ctx;
    return fake.context_push_return;
}

fn fakeCuCtxPopCurrent(out: *CUcontext) callconv(.c) CUresult {
    if (fake.context_pop_return != .success and !fake.context_move_on_error) {
        return fake.context_pop_return;
    }
    std.debug.assert(fake.context_depth != 0);
    out.* = fake.current_context;
    fake.context_depth -= 1;
    fake.current_context = fake.context_stack[fake.context_depth];
    return fake.context_pop_return;
}

fn fakeCuCtxSynchronize() callconv(.c) CUresult {
    fake.sync_calls += 1;
    fake.sync_context = fake.current_context;
    return fake.sync_return;
}

fn fakeCuModuleLoadData(out: *CUmodule, image: [*]const u8) callconv(.c) CUresult {
    fake.module_loads += 1;
    fake.last_ptx_ptr = image;
    if (fake.module_load_return != .success) return fake.module_load_return;
    fake.next_module_handle += 0x10;
    out.* = @ptrFromInt(fake.next_module_handle);
    return .success;
}

fn fakeCuModuleLoadDataEx(
    out: *CUmodule,
    image: [*]const u8,
    num_options: c_uint,
    options: [*]const CUjit_option,
    _: [*]?*anyopaque,
) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.module_load_data_ex_calls += 1;
    fake.last_jit_option_count = num_options;
    var i: usize = 0;
    while (i < num_options and i < fake.last_jit_options.len) : (i += 1) {
        fake.last_jit_options[i] = options[i];
    }
    return fakeCuModuleLoadData(out, image);
}

fn fakeCuModuleUnload(_: CUmodule) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.module_unloads += 1;
    return .success;
}

fn fakeCuModuleGetFunction(out: *CUfunction, _: CUmodule, _: [*:0]const u8) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    out.* = @ptrFromInt(0xfeed_0000);
    return .success;
}

fn fakeCuFuncSetAttribute(_: CUfunction, attrib: CUfunction_attribute, value: c_int) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.func_attribute_calls += 1;
    fake.last_func_attribute = attrib;
    fake.last_func_attribute_value = value;
    if (fake.func_attribute_return == .success and attrib == .max_dynamic_shared_size_bytes) fake.max_dynamic_shared_bytes = value;
    return fake.func_attribute_return;
}

fn fakeCuMemAlloc(out: *CUdeviceptr, bytes: usize) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.mem_allocs += 1;
    fake.last_alloc_bytes = bytes;
    if (fake.mem_alloc_return != .success) return fake.mem_alloc_return;
    fake.next_device_ptr += 0x100;
    out.* = fake.next_device_ptr;
    return .success;
}

fn fakeCuMemFree(ptr: CUdeviceptr) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.mem_frees += 1;
    fake.last_freed_ptr = ptr;
    return .success;
}

fn fakeCuMemcpyHtoD(dst: CUdeviceptr, _: [*]const u8, bytes: usize) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.htod_calls += 1;
    fake.last_htod_dst = dst;
    fake.last_htod_bytes = bytes;
    return .success;
}

fn fakeCuMemcpyHtoDAsync(
    dst: CUdeviceptr,
    _: [*]const u8,
    bytes: usize,
    stream: CUstream,
) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.htod_async_calls += 1;
    fake.last_htod_async_dst = dst;
    fake.last_htod_async_bytes = bytes;
    fake.last_htod_async_stream = stream;
    return fake.htod_async_return;
}

fn fakeCuMemHostRegister(_: *anyopaque, _: usize, _: c_uint) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.host_register_calls += 1;
    return fake.host_register_return;
}

fn fakeCuMemHostUnregister(_: *anyopaque) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.host_unregister_calls += 1;
    return .success;
}

fn fakeCuMemsetD32Async(
    _: CUdeviceptr,
    pattern: c_uint,
    words: usize,
    stream: CUstream,
) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.fill_calls += 1;
    fake.fill_pattern = pattern;
    fake.fill_words = words;
    fake.fill_stream = stream;
    return .success;
}

fn fakeCuMemcpyDtoH(_: [*]u8, src: CUdeviceptr, bytes: usize) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.dtoh_calls += 1;
    fake.last_dtoh_src = src;
    fake.last_dtoh_bytes = bytes;
    return .success;
}

fn fakeCuLaunchKernel(
    _: CUfunction,
    gx: c_uint,
    gy: c_uint,
    gz: c_uint,
    bx: c_uint,
    by: c_uint,
    bz: c_uint,
    shared_mem_bytes: c_uint,
    stream: CUstream,
    kernel_params: ?[*]?*anyopaque,
    _: ?[*]?*anyopaque,
) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.launch_calls += 1;
    fake.last_launch_grid = .{ gx, gy, gz };
    fake.last_launch_block = .{ bx, by, bz };
    fake.last_launch_shared = shared_mem_bytes;
    fake.last_launch_stream = stream;
    if (kernel_params) |params| {
        var i: usize = 0;
        while (i < fake.expected_arg_count) : (i += 1) {
            const slot: *const [8]u8 = @ptrCast(@alignCast(params[i].?));
            fake.captured_args[i] = slot.*;
        }
    }
    return fake.launch_return;
}

fn fakeCuGetErrorName(_: CUresult, out: *[*:0]const u8) callconv(.c) CUresult {
    out.* = "FAKE";
    return .success;
}

fn fakeCuGetErrorString(_: CUresult, out: *[*:0]const u8) callconv(.c) CUresult {
    out.* = "fake error";
    return .success;
}

fn fakeCuStreamCreate(out: *CUstream, flags: c_uint) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.stream_creates += 1;
    fake.last_stream_create_flags = flags;
    if (fake.stream_create_return != .success) return fake.stream_create_return;
    fake.next_stream_handle += 0x10;
    out.* = @ptrFromInt(fake.next_stream_handle);
    return .success;
}

fn fakeCuStreamDestroy(_: CUstream) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.stream_destroys += 1;
    return .success;
}

fn fakeCuStreamSynchronize(_: CUstream) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.stream_syncs += 1;
    return fake.stream_sync_return;
}

fn fakeCuStreamQuery(_: CUstream) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.stream_queries += 1;
    return fake.stream_query_return;
}

fn fakeCuStreamWaitEvent(_: CUstream, _: CUevent, _: c_uint) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.stream_wait_events += 1;
    return .success;
}

fn fakeCuEventCreate(out: *CUevent, _: c_uint) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.event_creates += 1;
    if (fake.event_create_return != .success) return fake.event_create_return;
    fake.next_event_handle += 0x10;
    out.* = @ptrFromInt(fake.next_event_handle);
    return .success;
}

fn fakeCuEventDestroy(_: CUevent) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.event_destroys += 1;
    return .success;
}

fn fakeCuEventRecord(_: CUevent, _: CUstream) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.event_records += 1;
    return .success;
}

fn fakeCuEventSynchronize(_: CUevent) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.event_syncs += 1;
    return .success;
}

fn fakeCuEventQuery(_: CUevent) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.event_queries += 1;
    return fake.event_query_return;
}

fn fakeCuEventElapsedTime(out_ms: *f32, _: CUevent, _: CUevent) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.event_elapsed_calls += 1;
    out_ms.* = fake.event_elapsed_return_ms;
    return .success;
}

fn makeFakeDriver() Driver {
    var drv: Driver = undefined;
    drv.cuInit = fakeCuInit;
    drv.cuDriverGetVersion = fakeCuDriverGetVersion;
    drv.cuDeviceGetCount = fakeCuDeviceGetCount;
    drv.cuDeviceGet = fakeCuDeviceGet;
    drv.cuDeviceGetName = fakeCuDeviceGetName;
    drv.cuDeviceGetAttribute = fakeCuDeviceGetAttribute;
    drv.cuCtxCreate_v2 = fakeCuCtxCreate;
    drv.cuCtxDestroy_v2 = fakeCuCtxDestroy;
    drv.cuCtxSynchronize = fakeCuCtxSynchronize;
    drv.cuCtxGetCurrent = fakeCuCtxGetCurrent;
    drv.cuCtxPushCurrent_v2 = fakeCuCtxPushCurrent;
    drv.cuCtxPopCurrent_v2 = fakeCuCtxPopCurrent;
    drv.cuModuleLoadData = fakeCuModuleLoadData;
    drv.cuModuleLoadDataEx = fakeCuModuleLoadDataEx;
    drv.cuModuleUnload = fakeCuModuleUnload;
    drv.cuModuleGetFunction = fakeCuModuleGetFunction;
    drv.cuFuncSetAttribute = fakeCuFuncSetAttribute;
    drv.cuMemAlloc_v2 = fakeCuMemAlloc;
    drv.cuMemFree_v2 = fakeCuMemFree;
    drv.cuMemcpyHtoD_v2 = fakeCuMemcpyHtoD;
    drv.cuMemcpyHtoDAsync_v2 = fakeCuMemcpyHtoDAsync;
    drv.cuMemcpyDtoH_v2 = fakeCuMemcpyDtoH;
    drv.cuMemsetD32Async = fakeCuMemsetD32Async;
    drv.cuLaunchKernel = fakeCuLaunchKernel;
    drv.cuGetErrorName = fakeCuGetErrorName;
    drv.cuGetErrorString = fakeCuGetErrorString;
    drv.cuStreamCreate = fakeCuStreamCreate;
    drv.cuStreamDestroy_v2 = fakeCuStreamDestroy;
    drv.cuStreamSynchronize = fakeCuStreamSynchronize;
    drv.cuStreamQuery = fakeCuStreamQuery;
    drv.cuStreamWaitEvent = fakeCuStreamWaitEvent;
    drv.cuEventCreate = fakeCuEventCreate;
    drv.cuEventDestroy_v2 = fakeCuEventDestroy;
    drv.cuEventRecord = fakeCuEventRecord;
    drv.cuEventSynchronize = fakeCuEventSynchronize;
    drv.cuEventQuery = fakeCuEventQuery;
    drv.cuEventElapsedTime = fakeCuEventElapsedTime;
    return drv;
}

fn fakeCuFuncGetAttribute(out: *c_int, attr: CUfunction_attribute, _: CUfunction) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    out.* = switch (attr) {
        .max_threads_per_block => 128,
        .shared_size_bytes => fake.static_shared_bytes,
        .const_size_bytes => 24,
        .local_size_bytes => 32,
        .num_regs => 17,
        .max_dynamic_shared_size_bytes => fake.max_dynamic_shared_bytes,
        else => return .invalid_value,
    };
    return fake.resource_return;
}

fn fakeCuOccupancy(out: *c_int, _: CUfunction, _: c_int, _: usize) callconv(.c) CUresult {
    std.debug.assert(fake.context_depth != 0);
    fake.occupancy_calls += 1;
    out.* = 7;
    return fake.occupancy_return;
}

fn makeFakeRuntime(allocator: std.mem.Allocator) Runtime {
    return .{
        .allocator = allocator,
        .driver = makeFakeDriver(),
        .resource_api = .{ .cuFuncGetAttribute = fakeCuFuncGetAttribute, .cuOccupancyMaxActiveBlocksPerMultiprocessor = fakeCuOccupancy },
        .host_register_api = .{ .cuMemHostRegister_v2 = fakeCuMemHostRegister, .cuMemHostUnregister = fakeCuMemHostUnregister },
        .ctx = @ptrFromInt(0x1234_0000),
        .device = .{
            .handle = 0,
            .name_buf = fakeDeviceNameBuffer(),
            .name_len = 9,
            .compute_capability = .{ .major = 8, .minor = 0 },
            .shared_memory_per_block = 48 * 1024,
            .shared_memory_per_block_optin = 100 * 1024,
        },
        .module_cache = .{},
        .default_stream_cached = null,
        .live_streams = .{},
    };
}

fn fakeDeviceNameBuffer() [256]u8 {
    var buffer = @as([256]u8, @splat(0));
    @memcpy(buffer[0.."fake cuda".len], "fake cuda");
    return buffer;
}

pub const testing = if (builtin.is_test) struct {
    pub const FakeSnapshot = struct {
        module_loads: u32,
        module_load_data_ex_calls: u32,
        module_unloads: u32,
        mem_allocs: u32,
        mem_frees: u32,
        last_freed_ptr: CUdeviceptr,
        event_elapsed_calls: u32,
        stream_creates: u32,
        last_stream_create_flags: c_uint,
        stream_wait_events: u32,
        htod_calls: u32,
        htod_async_calls: u32,
        last_htod_async_bytes: usize,
        last_htod_async_stream: CUstream,
        host_register_calls: u32,
        host_unregister_calls: u32,
        launch_calls: u32,
    };

    pub fn contextFaultChild() !void {
        try runContextFaultChild();
    }

    pub fn resetFake() void {
        fake.reset();
    }

    pub fn fakeRuntime(allocator: std.mem.Allocator) Runtime {
        return makeFakeRuntime(allocator);
    }

    pub fn snapshot() FakeSnapshot {
        return .{
            .module_loads = fake.module_loads,
            .module_load_data_ex_calls = fake.module_load_data_ex_calls,
            .module_unloads = fake.module_unloads,
            .mem_allocs = fake.mem_allocs,
            .mem_frees = fake.mem_frees,
            .last_freed_ptr = fake.last_freed_ptr,
            .event_elapsed_calls = fake.event_elapsed_calls,
            .stream_creates = fake.stream_creates,
            .last_stream_create_flags = fake.last_stream_create_flags,
            .stream_wait_events = fake.stream_wait_events,
            .htod_calls = fake.htod_calls,
            .htod_async_calls = fake.htod_async_calls,
            .last_htod_async_bytes = fake.last_htod_async_bytes,
            .last_htod_async_stream = fake.last_htod_async_stream,
            .host_register_calls = fake.host_register_calls,
            .host_unregister_calls = fake.host_unregister_calls,
            .launch_calls = fake.launch_calls,
        };
    }

    pub fn setFakeEventElapsedMs(ms: f32) void {
        fake.event_elapsed_return_ms = ms;
    }
} else struct {};

const test_ptx_header = ".version 8.0\n.target sm_89\n.address_size 64\n";

const ContextProbe = struct {
    descriptor: @import("sys").fd.Descriptor,
    current: CUcontext,
    depth: usize,
    actions: u32 = 0,
    frees: u32 = 0,

    fn observe(self: ContextProbe) void {
        const sys = @import("sys");
        if (fake.current_context != self.current or fake.context_depth != self.depth or
            fake.sync_calls != self.actions or fake.mem_frees != self.frees) sys.process.exit(91);
        const written = sys.fd.write(self.descriptor, &.{1}) catch sys.process.exit(92);
        if (written != 1) sys.process.exit(93);
    }
};

const ContextFault = struct {
    stage: enum { push, pop, free, create, initial_pop, destroy, query },
    prior: CUcontext = @ptrFromInt(0xabcd_0000),
    moves: bool = false,
    action_error: bool = false,
    read_error: bool = false,
};

const context_faults = [_]ContextFault{
    .{ .stage = .push, .prior = null },
    .{ .stage = .push, .moves = true },
    .{ .stage = .pop, .prior = null },
    .{ .stage = .pop, .moves = true },
    .{ .stage = .pop, .action_error = true },
    .{ .stage = .pop, .action_error = true, .moves = true },
    .{ .stage = .pop, .read_error = true },
    .{ .stage = .pop, .prior = @ptrFromInt(0x1234_0000) },
    .{ .stage = .query },
    .{ .stage = .free },
    .{ .stage = .free, .moves = true },
    .{ .stage = .create },
    .{ .stage = .initial_pop },
    .{ .stage = .destroy },
    .{ .stage = .create, .moves = true },
    .{ .stage = .initial_pop, .moves = true },
    .{ .stage = .destroy, .moves = true },
};

fn runContextFaultChild() !void {
    const sys = @import("sys");
    var environment = try std.testing.environ.createMap(std.testing.allocator);
    defer environment.deinit();
    const selected = environment.get("TINY_GPU_CONTEXT_FAULT") orelse return;
    const index = try std.fmt.parseInt(usize, selected, 10);
    sys.signal.expectDeathBy(.ABRT);
    if (index == context_faults.len) {
        var rt = try Runtime.init(std.testing.allocator, 0);
        rt.ctx = null;
        _ = try sys.fd.write(1, &.{1});
        rt.synchronize() catch {};
        sys.process.exit(95);
    }
    const case = context_faults[index];
    fake.reset();
    var rt = makeFakeRuntime(std.testing.allocator);
    fake.current_context = case.prior;
    var buffer = DeviceBuffer.alloc(&rt, 4) catch sys.process.exit(94);
    fake.context_move_on_error = case.moves;
    fake.context_read_return = if (case.read_error) .invalid_context else .success;
    var probe = ContextProbe{ .descriptor = 1, .current = rt.ctx, .depth = 1 };
    switch (case.stage) {
        .push => {
            fake.context_push_return = .invalid_context;
            if (!case.moves) {
                probe.current = case.prior;
                probe.depth = 0;
            }
        },
        .pop, .free, .query, .initial_pop => {
            fake.context_pop_return = .invalid_context;
            if (case.moves) {
                probe.current = case.prior;
                probe.depth = 0;
            }
            if (case.stage == .pop) probe.actions = 1;
            if (case.stage == .free) probe.frees = 1;
        },
        .create => {
            fake.context_create_return = .out_of_memory;
            if (!case.moves) {
                probe.current = case.prior;
                probe.depth = 0;
            }
        },
        .destroy => {
            _ = fakeCuCtxPushCurrent(rt.ctx);
            fake.context_destroy_return = .invalid_context;
            if (case.moves) {
                probe.current = case.prior;
                probe.depth = 0;
            }
        },
    }
    fake.context_probe = probe;
    fake.sync_return = if (case.action_error) .invalid_value else .success;
    switch (case.stage) {
        .push, .pop => rt.synchronize() catch {},
        .free => buffer.deinit(),
        .create, .initial_pop => _ = createContext(&rt.driver, 0),
        .destroy => destroyContext(&rt.driver, rt.ctx),
        .query => {
            var mutable = Stream{
                .runtime = &rt,
                .handle = null,
                .is_default = true,
                .poisoned = false,
            };
            fake.stream_query_return = .not_ready;
            _ = mutable.query() catch false;
        },
    }
    sys.process.exit(95);
}

fn expectContextFailStop(index: usize) !void {
    const sys = @import("sys");
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    const allocator = std.testing.allocator;
    const executable = try sys.process.executablePathAlloc(allocator);
    defer allocator.free(executable);
    var environment = try std.testing.environ.createMap(allocator);
    defer environment.deinit();
    var text: [20]u8 = undefined;
    try environment.put("TINY_GPU_CONTEXT_FAULT", try std.fmt.bufPrint(&text, "{d}", .{index}));
    const result = try sys.process.run(allocator, std.testing.io, .{
        .argv = &.{executable},
        .environ_map = &environment,
        .stdout_limit = .limited(4096),
        .stderr_limit = .limited(256 * 1024),
    });
    defer allocator.free(result.stdout);
    defer allocator.free(result.stderr);
    try std.testing.expectEqualSlices(u8, &.{1}, result.stdout);
    try std.testing.expectEqual(sys.process.Termination{ .signal = .ABRT }, result.term);
    try std.testing.expect(std.mem.indexOf(u8, result.stderr, "CUDA context ") != null);
    try std.testing.expect(std.mem.indexOf(u8, result.stderr, "transition=") != null);
    const cause = if (index == context_faults.len)
        "action=success"
    else if (context_faults[index].action_error)
        "action=invalid_value"
    else if (context_faults[index].stage == .query)
        "action=not_ready"
    else
        "action=success";
    try std.testing.expect(std.mem.indexOf(u8, result.stderr, cause) != null);
}
