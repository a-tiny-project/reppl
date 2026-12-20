const std = @import("std");
const builtin = @import("builtin");
const choir_load = @import("choir_load");
const gpu_abi = @import("gpu_abi");
const tldr = @import("tldr");

const backend = @import("gpu_core");
const object_table_mod = backend.object_table;
pub const raster = backend.raster;

const image = tldr.image;
const elf_object = tldr.formats.elf.object;
const NativeRuntime = choir_load.native.Runtime;
const NativeTarget = choir_load.native.Target;
const LoadArtifact = choir_load.artifact;
pub const ExecutablePolicy = choir_load.ExecutablePolicy;
pub const MathSymbol = choir_load.builtins.MathSymbol;
pub const math_symbols = choir_load.builtins.math_symbols;

pub const cpu_threads_supported = builtin.os.tag != .freestanding and builtin.os.tag != .wasi and !builtin.single_threaded;
const CpuMutex = if (cpu_threads_supported) struct {
    raw: std.Io.Mutex = .init,

    fn lock(self: *@This()) void {
        std.Io.Threaded.mutexLockUncancelable(&self.raw);
    }

    fn unlock(self: *@This()) void {
        std.Io.Threaded.mutexUnlock(&self.raw);
    }
} else struct {
    fn lock(_: *@This()) void {}
    fn unlock(_: *@This()) void {}
};
const CpuCondition = if (cpu_threads_supported) struct {
    raw: std.Io.Condition = .init,

    fn wait(self: *@This(), mutex: *CpuMutex) void {
        self.raw.waitUncancelable(std.Io.Threaded.global_single_threaded.io(), &mutex.raw);
    }

    fn signal(self: *@This()) void {
        self.raw.signal(std.Io.Threaded.global_single_threaded.io());
    }

    fn broadcast(self: *@This()) void {
        self.raw.broadcast(std.Io.Threaded.global_single_threaded.io());
    }
} else struct {
    fn wait(_: *@This(), _: *CpuMutex) void {}
    fn signal(_: *@This()) void {}
    fn broadcast(_: *@This()) void {}
};
const CpuThread = if (cpu_threads_supported) std.Thread else struct {
    fn join(_: @This()) void {}
};

fn cpuParallelism() usize {
    if (comptime !cpu_threads_supported) return 1;
    return @max(@as(usize, 1), std.Thread.getCpuCount() catch 1);
}

pub fn cpuThreadSpawnSupported() bool {
    if (comptime !cpu_threads_supported) return false;
    if (comptime builtin.os.tag == .linux and !builtin.link_libc) {
        return std.os.linux.tls.area_desc.alignment != 0;
    }
    return true;
}

pub const native_object_supported = NativeTarget.unavailable == null and image.supported and ((builtin.os.tag == .linux and builtin.cpu.arch == .x86_64) or
    (builtin.os.tag == .macos and (builtin.cpu.arch == .aarch64 or builtin.cpu.arch == .x86_64)));

pub const default_executable_policy: ExecutablePolicy = if (builtin.os.tag == .linux) .linux else .unverified;
pub const object_supported = native_object_supported and default_executable_policy != .unverified;

const max_launch_args = backend.contract.max_launch_arguments;

pub const Math = choir_load.Math;
pub const coremath_symbols = choir_load.coremath_symbols;

pub const runtime_symbol_count = math_symbols.len + coremath_symbols.len + 3;

comptime {
    if (NativeTarget.unavailable == null) {
        std.debug.assert(runtime_symbol_count == NativeTarget.builtin_count + coremath_symbols.len + 1);
    }
}

pub const runtime_name_bytes = bytes: {
    var total: usize = "malloc".len + "free".len + gpu_abi.stage.sample_symbol.len;
    for (math_symbols) |symbol| total += symbol.name().len;
    for (coremath_symbols) |name| total += name.len;
    break :bytes total;
};

pub const ImageLimits = choir_load.ImageLimits;

pub const ImageLimitsError = error{ ImageLimitsAlreadyInitialized, InvalidImageLimits, Overflow };

pub const image_limits: ImageLimits = .{
    .images = 512,
    .mapped_bytes = 64 << 20,
    .external_symbols = runtime_symbol_count,
    .external_name_bytes = runtime_name_bytes,
    .sections = 16,
    .imports = runtime_symbol_count,
    .relocations = 256,
};

const LoadedKernel = struct {
    code_bytes: ?u64 = null,
    module: choir_load.Handle,
    entry_name: []u8,
    signature: LoadArtifact.Signature,
    argument_count: u32,
    typed_signature: bool,
    imports: RuntimeImports = .{},
};

pub const RuntimeImports = struct {
    math: std.EnumSet(MathSymbol) = .{},
    coremath: bool = false,
    heap_allocation: bool = false,
    heap_release: bool = false,
    stage_sampler: bool = false,
    unknown: usize = 0,
};

pub fn bufferRecordBytes(count: usize) error{Overflow}!usize {
    return std.math.mul(usize, count, @sizeOf(BufferRecord));
}

const max_pool_threads: usize = 16;
const min_parallel_span: usize = 64;

const ShapePositions = [gpu_abi.launch_shape_argument_count]usize;

fn launchShapePositions(
    scalar_positions: []const usize,
    scalar_count: usize,
    argument_count: usize,
) ?ShapePositions {
    const shape_args = gpu_abi.launch_shape_argument_count;
    if (scalar_count < shape_args or argument_count < shape_args) return null;
    const base = scalar_count - shape_args;
    var positions: ShapePositions = undefined;
    for (0..shape_args) |i| {
        const pos = scalar_positions[base + i];
        if (pos >= argument_count) return null;
        for (0..i) |prev| {
            if (positions[prev] == pos) return null;
        }
        positions[i] = pos;
    }
    return positions;
}

pub const HostLoopJob = struct {
    runtime: *const NativeRuntime = undefined,
    module: choir_load.Handle = .{ .index = 0, .generation = 0 },
    entry_name: []const u8 = "",
    argument_count: usize = 0,
    arguments: [max_launch_args]choir_load.Value = undefined,
    first_position: usize = 0,
    upper_position: usize = 0,
    first: i64 = 0,
    upper: i64 = 0,
    groups_per_worker: usize = 0,
    grain: usize = 0,
    active_workers: usize = 0,
};

fn runHostLoopSlice(job: *const HostLoopJob, slot: usize) bool {
    const start_offset = slot * job.groups_per_worker * job.grain;
    const span: usize = @intCast(job.upper - job.first);
    if (start_offset >= span) return true;
    const chunk_first = job.first + @as(i64, @intCast(start_offset));
    const end_offset = (slot + 1) * job.groups_per_worker * job.grain;
    const chunk_upper = if (slot + 1 == job.active_workers or end_offset >= span)
        job.upper
    else
        job.first + @as(i64, @intCast(end_offset));
    if (chunk_upper <= chunk_first) return true;
    var local_args = job.arguments;
    local_args[job.first_position] = replaceShapeArgument(local_args[job.first_position], chunk_first) orelse return false;
    local_args[job.upper_position] = replaceShapeArgument(local_args[job.upper_position], chunk_upper) orelse return false;
    job.runtime.call(job.module, job.entry_name, local_args[0..job.argument_count], &.{}) catch return false;
    return true;
}

fn readCpuThreadsEnv() ?[]const u8 {
    if (comptime (builtin.os.tag != .linux and !builtin.os.tag.isDarwin()) or !@hasDecl(std.process.Environ.Block, "view")) return null;
    const threaded = std.Options.debug_threaded_io orelse return null;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    return threaded.environ.process_environ.getPosix("TINY_CPU_THREADS");
}

pub fn configuredThreadLimit() usize {
    if (!cpuThreadSpawnSupported()) return 1;
    if (readCpuThreadsEnv()) |raw| {
        if (std.fmt.parseUnsigned(usize, raw, 10)) |parsed| {
            if (parsed >= 1) return @min(parsed, max_pool_threads);
        } else |_| {}
    }
    return @min(@max(cpuParallelism(), 1), max_pool_threads);
}

pub const WorkerPool = struct {
    allocator: std.mem.Allocator,
    threads: []CpuThread,
    mutex: CpuMutex = .{},
    work_conds: [max_pool_threads]CpuCondition = @splat(.{}),
    done_cond: CpuCondition = .{},
    dispatch_mutex: CpuMutex = .{},
    generation: u64 = 0,
    remaining: usize = 0,
    idle_wakes: usize = 0,
    stopping: bool = false,
    failed: bool = false,
    job: HostLoopJob = .{},

    pub fn create(allocator: std.mem.Allocator, worker_threads: usize) !*WorkerPool {
        if (!cpuThreadSpawnSupported()) return error.UnsupportedOperation;
        const self = try allocator.create(WorkerPool);
        errdefer allocator.destroy(self);
        const threads = try allocator.alloc(CpuThread, worker_threads);
        errdefer allocator.free(threads);
        self.* = .{
            .allocator = allocator,
            .threads = threads,
        };
        var spawned: usize = 0;
        errdefer {
            self.stop();
            for (threads[0..spawned]) |thread| thread.join();
        }
        while (spawned < worker_threads) : (spawned += 1) {
            threads[spawned] = try std.Thread.spawn(.{}, workerMain, .{ self, spawned + 1 });
        }
        return self;
    }

    fn stop(self: *WorkerPool) void {
        self.mutex.lock();
        self.stopping = true;
        for (&self.work_conds) |*cond| cond.broadcast();
        self.mutex.unlock();
    }

    pub fn destroy(self: *WorkerPool) void {
        self.stop();
        for (self.threads) |thread| thread.join();
        const allocator = self.allocator;
        allocator.free(self.threads);
        allocator.destroy(self);
    }

    fn workerMain(self: *WorkerPool, slot: usize) void {
        var seen_gen: u64 = 0;
        while (true) {
            self.mutex.lock();
            var slept = false;
            while (!self.stopping and self.generation == seen_gen) {
                slept = true;
                self.work_conds[slot].wait(&self.mutex);
            }
            if (self.stopping) {
                self.mutex.unlock();
                return;
            }
            seen_gen = self.generation;
            const active = slot < self.job.active_workers;
            if (slept and !active) self.idle_wakes += 1;
            const job = self.job;
            self.mutex.unlock();

            if (active) {
                const ok = runHostLoopSlice(&job, slot);
                self.mutex.lock();
                if (!ok) self.failed = true;
                self.remaining -= 1;
                if (self.remaining == 0) self.done_cond.signal();
                self.mutex.unlock();
            }
        }
    }

    pub fn run(self: *WorkerPool, job: *const HostLoopJob) bool {
        self.dispatch_mutex.lock();
        defer self.dispatch_mutex.unlock();

        self.mutex.lock();
        self.job = job.*;
        self.failed = false;
        self.remaining = job.active_workers - 1;
        self.generation +%= 1;
        for (self.work_conds[1..job.active_workers]) |*cond| cond.signal();
        self.mutex.unlock();

        const caller_ok = runHostLoopSlice(job, 0);

        self.mutex.lock();
        defer self.mutex.unlock();
        while (self.remaining != 0) {
            self.done_cond.wait(&self.mutex);
        }
        return caller_ok and !self.failed;
    }

    pub fn idleWakes(self: *WorkerPool) usize {
        self.mutex.lock();
        defer self.mutex.unlock();
        return self.idle_wakes;
    }
};

fn callKernel(
    rt: *const NativeRuntime,
    module: choir_load.Handle,
    entry_name: []const u8,
    args: []const choir_load.Value,
) backend.BackendError!void {
    rt.call(module, entry_name, args, &.{}) catch |err| return mapCallError(err);
}

fn dispatchHostLoop(
    state: *State,
    module: choir_load.Handle,
    entry_name: []const u8,
    args: []const choir_load.Value,
    shape_positions: ?ShapePositions,
    parallel_host_loop: bool,
) backend.BackendError!void {
    const rt = &(state.runtime orelse return error.RuntimeUnavailable);
    if (!parallel_host_loop or (comptime !cpu_threads_supported)) {
        return callKernel(rt, module, entry_name, args);
    }
    const positions = shape_positions orelse return callKernel(rt, module, entry_name, args);
    const first = shapeArgumentInt(args[positions[0]]) orelse return callKernel(rt, module, entry_name, args);
    const upper = shapeArgumentInt(args[positions[1]]) orelse return callKernel(rt, module, entry_name, args);
    if (first < 0 or upper <= first) return callKernel(rt, module, entry_name, args);
    const grid_x = shapeArgumentInt(args[positions[2]]) orelse return callKernel(rt, module, entry_name, args);
    const grid_y = shapeArgumentInt(args[positions[3]]) orelse return callKernel(rt, module, entry_name, args);
    const grid_z = shapeArgumentInt(args[positions[4]]) orelse return callKernel(rt, module, entry_name, args);
    if (grid_x <= 0 or grid_y <= 0 or grid_z <= 0) return callKernel(rt, module, entry_name, args);
    const span_u64: u64 = @intCast(upper - first);
    const span = std.math.cast(usize, span_u64) orelse return callKernel(rt, module, entry_name, args);
    if (span < min_parallel_span) return callKernel(rt, module, entry_name, args);

    const tg_x = shapeArgumentInt(args[positions[5]]) orelse return callKernel(rt, module, entry_name, args);
    const tg_y = shapeArgumentInt(args[positions[6]]) orelse return callKernel(rt, module, entry_name, args);
    const tg_z = shapeArgumentInt(args[positions[7]]) orelse return callKernel(rt, module, entry_name, args);
    if (tg_x <= 0 or tg_y <= 0 or tg_z <= 0) return callKernel(rt, module, entry_name, args);
    const tg_xy = std.math.mul(usize, @intCast(tg_x), @intCast(tg_y)) catch return callKernel(rt, module, entry_name, args);
    const tg_size = std.math.mul(usize, tg_xy, @intCast(tg_z)) catch return callKernel(rt, module, entry_name, args);
    const grain = if (tg_size >= 8) tg_size else ((7 + tg_size) / tg_size) * tg_size;
    const total_groups = (span + grain - 1) / grain;
    if (total_groups < 2) return callKernel(rt, module, entry_name, args);

    const limit = state.threadLimit();
    if (limit <= 1) return callKernel(rt, module, entry_name, args);

    const pool = state.ensureWorkerPool() orelse return callKernel(rt, module, entry_name, args);
    const max_available = 1 + pool.threads.len;
    const target_workers = @min(@min(limit, max_available), total_groups);
    if (target_workers <= 1) return callKernel(rt, module, entry_name, args);

    const groups_per_worker = (total_groups + target_workers - 1) / target_workers;
    const active_workers = (total_groups + groups_per_worker - 1) / groups_per_worker;
    if (active_workers <= 1) return callKernel(rt, module, entry_name, args);

    var job: HostLoopJob = .{
        .runtime = rt,
        .module = module,
        .entry_name = entry_name,
        .argument_count = args.len,
        .first_position = positions[0],
        .upper_position = positions[1],
        .first = first,
        .upper = upper,
        .groups_per_worker = groups_per_worker,
        .grain = grain,
        .active_workers = active_workers,
    };
    @memcpy(job.arguments[0..args.len], args);
    if (!pool.run(&job)) return error.LaunchFailed;
}

pub const PreparedCall = struct {
    state: *State,
    module: choir_load.Handle,
    entry_name: []const u8,
    signature: LoadArtifact.Signature,
    typed_signature: bool,
    argument_count: usize,
    arguments: [max_launch_args]choir_load.Value,
    borrowed_records: [max_launch_args]*const BufferRecord,
    borrowed_positions: [max_launch_args]usize,
    borrowed_count: usize,
    scalar_positions: [max_launch_args]usize,
    scalar_count: usize,
    imports: RuntimeImports,
    guard: *const backend.direct.Guard,
    parallel_host_loop: bool = false,

    pub fn launch(self: *PreparedCall) backend.BackendError!void {
        try self.guard.rawAdmission();
        for (self.borrowed_records[0..self.borrowed_count], self.borrowed_positions[0..self.borrowed_count]) |record, position| {
            if (record.bytes.len != record.byte_size) return error.InvalidBuffer;
            self.arguments[position] = try bufferValueForKernel(
                self.typed_signature,
                &self.signature,
                position,
                @intFromPtr(record.bytes.ptr),
            );
        }
        try dispatchHostLoop(
            self.state,
            self.module,
            self.entry_name,
            self.arguments[0..self.argument_count],
            launchShapePositions(&self.scalar_positions, self.scalar_count, self.argument_count),
            self.parallel_host_loop,
        );
    }

    pub fn bindScalars(self: *PreparedCall, offset: usize, values: []const gpu_abi.ScalarArgument) backend.BackendError!void {
        if (offset > self.scalar_count or values.len > self.scalar_count - offset) return error.LaunchArgumentMismatch;
        var converted: [max_launch_args]choir_load.Value = undefined;
        for (values, 0..) |value, index| {
            const position = self.scalar_positions[offset + index];
            converted[index] = try scalarValueForKernel(self.typed_signature, &self.signature, position, value);
        }
        for (values, 0..) |_, index| {
            self.arguments[self.scalar_positions[offset + index]] = converted[index];
        }
    }
};

pub fn prepareCall(handle: backend.BackendHandle, loaded: backend.LoadedArtifact, buffers: []const backend.BufferBinding, scalars: []const gpu_abi.ScalarArgument, order: ?[]const backend.PhysicalArgument) backend.BackendError!?PreparedCall {
    if (handle.vtable != &vtable) return null;
    try (try handle.queryCapabilities()).validateStorageBindings(buffers, null);
    const state: *State = @ptrCast(@alignCast(handle.ptr));
    try state.direct_guard.rawAdmission();
    const kernel = state.loaded.getConstPtr(loaded.id) orelse return error.InvalidArtifact;
    if (buffers.len > max_launch_args or scalars.len > max_launch_args) return error.LaunchArgumentMismatch;
    if (buffers.len + scalars.len != kernel.argument_count or kernel.argument_count > max_launch_args) return error.LaunchArgumentMismatch;
    if (kernel.imports.heap_allocation or kernel.imports.heap_release or kernel.imports.unknown != 0) return error.UnsupportedOperation;
    const layout = try backend.arguments.Layout.init(buffers.len, scalars.len, order);
    var result: PreparedCall = .{
        .state = state,
        .module = kernel.module,
        .entry_name = kernel.entry_name,
        .signature = kernel.signature,
        .typed_signature = kernel.typed_signature,
        .argument_count = kernel.argument_count,
        .arguments = undefined,
        .borrowed_records = undefined,
        .borrowed_positions = undefined,
        .borrowed_count = 0,
        .scalar_positions = layout.scalars,
        .scalar_count = scalars.len,
        .imports = kernel.imports,
        .guard = &state.direct_guard,
    };
    for (buffers, 0..) |binding, index| {
        if (binding.handle.backend != .cpu) return error.InvalidBuffer;
        const record = state.buffers.getConstPtr(binding.handle.id) orelse return error.InvalidBuffer;
        if (binding.byte_size == 0 or binding.byte_size > record.byte_size or
            binding.handle.byte_size != record.byte_size) return error.BufferSpanOutOfBounds;
        const position = layout.buffers[index];
        if (record.ownership == .borrowed_external) {
            result.borrowed_records[result.borrowed_count] = record;
            result.borrowed_positions[result.borrowed_count] = position;
            result.borrowed_count += 1;
            result.arguments[position] = try bufferValueForKernel(kernel.typed_signature, &kernel.signature, position, 0);
        } else {
            result.arguments[position] = try bufferValueForKernel(
                kernel.typed_signature,
                &kernel.signature,
                position,
                @intFromPtr(record.bytes.ptr),
            );
        }
    }
    for (scalars, 0..) |value, index| {
        const position = layout.scalars[index];
        result.arguments[position] = try scalarValueForKernel(kernel.typed_signature, &kernel.signature, position, value);
    }
    return result;
}

fn directAdapter(ptr: *anyopaque) backend.direct.Adapter {
    const state: *State = @ptrCast(@alignCast(ptr));
    return .{ .ptr = ptr, .guard = &state.direct_guard, .kind = .cpu, .vtable = &direct_vtable };
}

pub fn directInspect(
    ptr: *anyopaque,
    kind: backend.direct.ObjectKind,
    id: u64,
) backend.direct.Error!backend.direct.ObjectInfo {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (state.loaded.contains(id)) {
        if (kind != .kernel) return error.WrongObjectKind;
        return .{};
    }
    if (state.buffers.getConstPtr(id)) |buffer| {
        if (kind != .buffer) return error.WrongObjectKind;
        if (buffer.bytes.len != buffer.byte_size) return error.InvalidBuffer;
        return .{
            .bytes = buffer.byte_size,
            .ownership = buffer.ownership,
            .word_aligned = std.mem.isAligned(@intFromPtr(buffer.bytes.ptr), @alignOf(u32)),
        };
    }
    if (state.render_objects.contains(id) or state.sequences.contains(id)) return error.WrongObjectKind;
    return error.StaleObject;
}

fn directPrepare(ptr: *anyopaque, tuple: *backend.direct.Tuple) backend.direct.Error!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const kernel = state.loaded.getConstPtr(tuple.loaded_kernel.id) orelse return error.StaleObject;
    const count = tuple.buffer_count + tuple.scalar_count;
    if (count != kernel.argument_count) return error.LaunchArgumentMismatch;
    if (kernel.imports.heap_allocation or kernel.imports.heap_release or
        kernel.imports.unknown != 0) return error.UnsupportedOperation;
    try (try state.handle().queryCapabilities()).validateLaunchGeometry(tuple.geometry);
    const layout = try backend.arguments.Layout.init(
        tuple.buffer_count,
        tuple.scalar_count,
        tuple.argument_order[0..count],
    );
    tuple.entry = 0;
    for (tuple.buffers[0..tuple.buffer_count], 0..) |buffer, index| {
        const record = state.buffers.getConstPtr(buffer.object.id) orelse return error.StaleObject;
        const position = layout.buffers[index];
        const value = try bufferValueForKernel(
            kernel.typed_signature,
            &kernel.signature,
            position,
            @intFromPtr(record.bytes.ptr),
        );
        tuple.words[position] = encodeDirectWord(value);
    }
    for (tuple.scalars[0..tuple.scalar_count], 0..) |scalar, index| {
        const position = layout.scalars[index];
        const value = try scalarValueForKernel(kernel.typed_signature, &kernel.signature, position, scalar);
        tuple.words[position] = encodeDirectWord(value);
    }
}

fn directLaunch(
    ptr: *anyopaque,
    tuple: *const backend.direct.Tuple,
    _: ?backend.direct.ObjectRef,
) backend.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    const kernel = state.loaded.getConstPtr(tuple.loaded_kernel.id) orelse return .{
        .published = false,
        .failure = error.InvalidArtifact,
    };
    const rt = &(state.runtime orelse return .{
        .published = false,
        .failure = error.RuntimeUnavailable,
    });
    const count = tuple.buffer_count + tuple.scalar_count;
    var values: [max_launch_args]choir_load.Value = undefined;
    for (0..count) |index| {
        values[index] = decodeDirectWord(kernel.signature.parameters()[index], tuple.words[index]) catch |err| return .{
            .published = false,
            .failure = err,
        };
    }
    rt.call(kernel.module, kernel.entry_name, values[0..count], &.{}) catch |err| return .{
        .published = false,
        .failure = mapCallError(err),
    };
    return .{ .published = true };
}

fn directFill(
    ptr: *anyopaque,
    object: backend.direct.ObjectRef,
    pattern: u32,
    _: ?backend.direct.ObjectRef,
) backend.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    const record = state.buffers.getConstPtr(object.id) orelse unreachable;
    var offset: usize = 0;
    while (offset < record.byte_size) : (offset += @sizeOf(u32)) {
        @memcpy(record.bytes[offset..][0..4], std.mem.asBytes(&pattern));
    }
    return .{ .published = true };
}

fn directComplete(_: *anyopaque, _: ?backend.direct.ObjectRef) anyerror!void {}

fn directWrite(
    ptr: *anyopaque,
    object: backend.direct.ObjectRef,
    bytes: []const u8,
    _: ?backend.direct.ObjectRef,
) backend.direct.Effect {
    const state: *State = @ptrCast(@alignCast(ptr));
    const record = state.buffers.getConstPtr(object.id).?;
    copyBytes(record.bytes[0..bytes.len], bytes) catch |err| return .{
        .published = false,
        .failure = err,
        .stage = .transfer,
    };
    return .{ .published = true, .stage = .transfer };
}

const direct_vtable: backend.direct.Adapter.VTable = .{
    .inspect = directInspect,
    .prepare = directPrepare,
    .launch = directLaunch,
    .fill = directFill,
    .write = directWrite,
    .complete = directComplete,
    .destroy = destroyObject,
};
fn isCoremath(name: []const u8) bool {
    for (coremath_symbols) |symbol| if (std.mem.eql(u8, symbol, name)) return true;
    return false;
}

fn classifyRuntimeImport(result: *RuntimeImports, name: []const u8) void {
    if (std.mem.eql(u8, name, "malloc")) {
        result.heap_allocation = true;
    } else if (std.mem.eql(u8, name, "free")) {
        result.heap_release = true;
    } else if (std.mem.eql(u8, name, gpu_abi.stage.sample_symbol)) {
        result.stage_sampler = true;
    } else if (std.meta.stringToEnum(MathSymbol, name)) |math| {
        result.math.insert(math);
    } else if (isCoremath(name)) {
        result.coremath = true;
    } else {
        result.unknown += 1;
    }
}

pub fn objectRuntimeImports(description: *const image.Description) RuntimeImports {
    var result: RuntimeImports = .{};
    for (description.imports) |import| classifyRuntimeImport(&result, import.name);
    return result;
}

fn artifactRuntimeImports(parsed: *const LoadArtifact.Artifact) RuntimeImports {
    var result: RuntimeImports = .{};
    for (parsed.linkage.required_symbols.items) |symbol| classifyRuntimeImport(&result, symbol.name);
    for (parsed.linkage.relocations.items) |rel| {
        if (parsed.linkage.hasProvided(rel.symbol) or parsed.linkage.hasRequired(rel.symbol)) continue;
        classifyRuntimeImport(&result, rel.symbol);
    }
    return result;
}

const BufferRecord = struct {
    bytes: []u8,
    byte_size: usize,
    alignment: std.mem.Alignment,
    ownership: backend.BufferOwnership,
};

const TextureRecord = struct {
    handle: backend.TextureHandle,
    texture: raster.Texture,
};

const PipelineRecord = struct {
    loaded: backend.LoadedRenderArtifact,
    module: choir_load.Handle,
    layouts: [raster.max_vertex_buffers]raster.Layout,
    attributes: [raster.max_vertex_attributes]raster.Attribute,
    keys: [raster.max_bindings]i32,
    pipeline: raster.Pipeline,
};

const BindingsRecord = struct {
    pipeline_id: backend.BackendObjectId,
    sampled: [raster.max_bindings]raster.Sampled,
    uniforms: [raster.max_bindings]raster.Uniform,
    resources: raster.Resources,
};

const BundleRecord = struct {
    pass: backend.RenderPass,
    draws: []backend.RenderDraw,
    ranges: []backend.RenderBufferRange,
    push_constants: []u8,
};

const RenderObject = union(enum) {
    texture: *TextureRecord,
    pipeline: *PipelineRecord,
    bindings: *BindingsRecord,
    bundle: *BundleRecord,
};

pub const Stages = struct {
    vertex: raster.Stage,
    fragment: raster.Fragment,
};

const SequenceDispatchRecord = struct {
    module: choir_load.Handle,
    entry_name: []const u8,
    signature: LoadArtifact.Signature,
    typed_signature: bool,
    argument_count: usize,
    arguments: [max_launch_args]choir_load.Value,
    borrowed_records: [max_launch_args]*const BufferRecord,
    borrowed_positions: [max_launch_args]usize,
    borrowed_count: usize,
    scalar_positions: [max_launch_args]usize,
    scalar_tags: [max_launch_args]std.meta.Tag(gpu_abi.ScalarArgument),
    scalar_count: usize,
    parallel_host_loop: bool,
};

const SequenceRecord = struct {
    dispatches: []SequenceDispatchRecord,
    count: usize,
};

const LoadedTable = object_table_mod.NamespacedObjectTable(LoadedKernel, 1);
const BufferTable = object_table_mod.NamespacedObjectTable(BufferRecord, 2);
const RenderObjectTable = object_table_mod.NamespacedObjectTable(RenderObject, 3);
const SequenceTable = object_table_mod.NamespacedObjectTable(SequenceRecord, 4);

const default_max_sequences: usize = 256;

pub const LoadedSlot = LoadedTable.Slot;
pub const BufferSlot = BufferTable.Slot;
pub const RenderObjectSlot = RenderObjectTable.Slot;

pub const max_objects: usize = object_table_mod.max_capacity;
pub const default_max_loaded: usize = 1024;
pub const default_max_buffers: usize = 4096;
pub const default_max_render_objects: usize = 1024;

pub const CapacityClass = enum {
    loaded,
    buffers,
    render_objects,
};

pub const CapacityDetail = struct {
    class: CapacityClass,
    limit: usize,
    used: usize,
    requested: usize,
};

pub const Limits = struct {
    max_loaded: usize = default_max_loaded,
    max_buffers: usize = default_max_buffers,
    max_render_objects: usize = default_max_render_objects,
};

pub const Requirements = struct {
    state_bytes: usize,
    loaded_table_bytes: usize,
    buffer_table_bytes: usize,
    render_object_table_bytes: usize,
    host_reserved_bytes: usize,
};

pub const Options = struct {
    limits: Limits = .{},
    loaded_slots: ?[]LoadedSlot = null,
    buffer_slots: ?[]BufferSlot = null,
    render_object_slots: ?[]RenderObjectSlot = null,
};

pub fn requirements(limits: Limits) error{ Overflow, CapacityExceeded }!Requirements {
    const loaded_table_bytes = try LoadedTable.slotBytes(limits.max_loaded);
    const buffer_table_bytes = try BufferTable.slotBytes(limits.max_buffers);
    const render_object_table_bytes = try RenderObjectTable.slotBytes(limits.max_render_objects);
    var host_reserved_bytes = try std.math.add(usize, @sizeOf(State), loaded_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, buffer_table_bytes);
    host_reserved_bytes = try std.math.add(usize, host_reserved_bytes, render_object_table_bytes);
    return .{
        .state_bytes = @sizeOf(State),
        .loaded_table_bytes = loaded_table_bytes,
        .buffer_table_bytes = buffer_table_bytes,
        .render_object_table_bytes = render_object_table_bytes,
        .host_reserved_bytes = host_reserved_bytes,
    };
}

fn initTable(
    comptime TableType: type,
    allocator: std.mem.Allocator,
    max_count: usize,
    borrowed_slots: ?[]TableType.Slot,
) backend.BackendError!TableType {
    if (borrowed_slots) |slots| {
        if (slots.len < max_count) return error.CapacityExceeded;
        return TableType.initBorrowed(slots[0..max_count]);
    }
    return TableType.init(allocator, max_count);
}

pub const State = struct {
    allocator: std.mem.Allocator,
    direct_guard: backend.direct.Guard = .{},
    loaded: LoadedTable = .{},
    runtime: ?NativeRuntime = null,
    executable_policy: ExecutablePolicy = default_executable_policy,
    configured_image_limits: ImageLimits = image_limits,
    image_limits_configured: bool = false,
    image_load_refusal: ?gpu_abi.body.Refusal = null,
    buffers: BufferTable = .{},
    render_objects: RenderObjectTable = .{},
    sequences: SequenceTable = .{},
    configured_limits: Limits = .{},
    loaded_reserved: bool = false,
    buffers_reserved: bool = false,
    render_objects_reserved: bool = false,
    sequences_reserved: bool = false,
    capacity_detail: ?CapacityDetail = null,
    counters: raster.Counters = .{},
    frame: raster.Frame = .init(&no_resources),
    math: ?Math = null,
    pool_mutex: CpuMutex = .{},
    pool: ?*WorkerPool = null,
    thread_limit: std.atomic.Value(usize) = .init(0),
    pool_refused: bool = false,

    fn threadLimit(self: *State) usize {
        const known = self.thread_limit.load(.monotonic);
        if (known != 0) return known;
        const limit = configuredThreadLimit();
        self.thread_limit.store(limit, .monotonic);
        return limit;
    }

    fn ensureWorkerPool(self: *State) ?*WorkerPool {
        if (comptime !cpu_threads_supported) return null;
        self.pool_mutex.lock();
        defer self.pool_mutex.unlock();
        if (self.pool) |existing| return existing;
        if (self.pool_refused) return null;
        const total = @min(@max(cpuParallelism(), 1), max_pool_threads);
        const created = if (total <= 1) null else WorkerPool.create(self.allocator, total - 1) catch null;
        self.pool = created;
        self.pool_refused = created == null;
        return created;
    }

    pub fn init(allocator: std.mem.Allocator) State {
        return .{ .allocator = allocator };
    }

    pub fn initWithExecutablePolicy(allocator: std.mem.Allocator, policy: anytype) error{UnsupportedPublicationPolicy}!State {
        const resolved = try image.host.validateExecutablePolicy(policy);
        return .{ .allocator = allocator, .executable_policy = resolved };
    }

    pub fn initWithOptions(allocator: std.mem.Allocator, options: Options) backend.BackendError!State {
        var state = State.init(allocator);
        try state.reserve(options);
        return state;
    }

    pub fn initWithExecutablePolicyOptions(
        allocator: std.mem.Allocator,
        policy: anytype,
        options: Options,
    ) (error{UnsupportedPublicationPolicy} || backend.BackendError)!State {
        const resolved = try image.host.validateExecutablePolicy(policy);
        var state = try State.initWithOptions(allocator, options);
        state.executable_policy = resolved;
        return state;
    }

    pub fn reserve(self: *State, options: Options) backend.BackendError!void {
        if (self.loaded_reserved or self.buffers_reserved or self.render_objects_reserved) {
            return error.UnsupportedOperation;
        }
        _ = try requirements(options.limits);
        var loaded_table = try initTable(LoadedTable, self.allocator, options.limits.max_loaded, options.loaded_slots);
        errdefer loaded_table.deinit(self.allocator);
        var buffer_table = try initTable(BufferTable, self.allocator, options.limits.max_buffers, options.buffer_slots);
        errdefer buffer_table.deinit(self.allocator);
        const render_table = try initTable(RenderObjectTable, self.allocator, options.limits.max_render_objects, options.render_object_slots);

        self.loaded = loaded_table;
        self.buffers = buffer_table;
        self.render_objects = render_table;
        self.configured_limits = options.limits;
        self.loaded_reserved = true;
        self.buffers_reserved = true;
        self.render_objects_reserved = true;
        self.capacity_detail = null;
    }

    pub fn capacityFailure(self: *const State) ?CapacityDetail {
        return self.capacity_detail;
    }

    pub fn loadedCount(self: *const State) usize {
        return self.loaded.count();
    }

    pub fn loadedCapacity(self: *const State) usize {
        return self.loaded.capacity();
    }

    pub fn bufferCount(self: *const State) usize {
        return self.buffers.count();
    }

    pub fn bufferCapacity(self: *const State) usize {
        return self.buffers.capacity();
    }

    pub fn renderObjectCount(self: *const State) usize {
        return self.render_objects.count();
    }

    pub fn renderObjectCapacity(self: *const State) usize {
        return self.render_objects.capacity();
    }

    pub fn objectCount(self: *const State) usize {
        return self.loaded.count() + self.buffers.count() + self.render_objects.count();
    }

    pub fn objectCapacity(self: *const State) usize {
        return self.loaded.capacity() + self.buffers.capacity() + self.render_objects.capacity();
    }

    fn ensureLoadedCapacity(self: *State) backend.BackendError!void {
        self.capacity_detail = null;
        if (!self.loaded_reserved) {
            self.loaded = try LoadedTable.init(self.allocator, self.configured_limits.max_loaded);
            self.loaded_reserved = true;
        }
        return self.loaded.ensureCapacity() catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .loaded,
                    .limit = self.loaded.capacity(),
                    .used = self.loaded.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    fn putLoaded(self: *State, kernel: LoadedKernel) backend.BackendError!backend.BackendObjectId {
        self.capacity_detail = null;
        return self.loaded.insert(kernel) catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .loaded,
                    .limit = self.loaded.capacity(),
                    .used = self.loaded.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    fn ensureBufferCapacity(self: *State) backend.BackendError!void {
        self.capacity_detail = null;
        if (!self.buffers_reserved) {
            self.buffers = try BufferTable.init(self.allocator, self.configured_limits.max_buffers);
            self.buffers_reserved = true;
        }
        return self.buffers.ensureCapacity() catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .buffers,
                    .limit = self.buffers.capacity(),
                    .used = self.buffers.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    fn putBuffer(self: *State, record: BufferRecord) backend.BackendError!backend.BackendObjectId {
        self.capacity_detail = null;
        return self.buffers.insert(record) catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .buffers,
                    .limit = self.buffers.capacity(),
                    .used = self.buffers.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    fn ensureRenderObjectCapacity(self: *State) backend.BackendError!void {
        self.capacity_detail = null;
        if (!self.render_objects_reserved) {
            self.render_objects = try RenderObjectTable.init(self.allocator, self.configured_limits.max_render_objects);
            self.render_objects_reserved = true;
        }
        return self.render_objects.ensureCapacity() catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .render_objects,
                    .limit = self.render_objects.capacity(),
                    .used = self.render_objects.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    fn putRenderObject(self: *State, object: RenderObject) backend.BackendError!backend.BackendObjectId {
        self.capacity_detail = null;
        return self.render_objects.insert(object) catch |err| switch (err) {
            error.CapacityExceeded => {
                self.capacity_detail = .{
                    .class = .render_objects,
                    .limit = self.render_objects.capacity(),
                    .used = self.render_objects.count(),
                    .requested = 1,
                };
                return error.CapacityExceeded;
            },
            error.IdentityExhausted => return error.IdentityExhausted,
        };
    }

    fn ensureSequenceCapacity(self: *State) backend.BackendError!void {
        self.capacity_detail = null;
        if (!self.sequences_reserved) {
            self.sequences = try SequenceTable.init(self.allocator, default_max_sequences);
            self.sequences_reserved = true;
        }
        return self.sequences.ensureCapacity() catch |err| switch (err) {
            error.CapacityExceeded => error.CapacityExceeded,
            error.IdentityExhausted => error.IdentityExhausted,
        };
    }

    pub fn bindMath(self: *State, math: Math) error{MathBoundAfterLoad}!void {
        if (self.runtime != null) return error.MathBoundAfterLoad;
        self.math = math;
    }

    pub fn configureImageLimits(self: *State, limits: ImageLimits) ImageLimitsError!void {
        if (self.runtime != null) return error.ImageLimitsAlreadyInitialized;
        _ = try limits.storageBytes();
        if (limits.external_symbols < runtime_symbol_count or limits.external_name_bytes < runtime_name_bytes)
            return error.InvalidImageLimits;
        self.configured_image_limits = limits;
        self.image_limits_configured = true;
    }

    pub fn deinit(self: *State) void {
        self.tryDeinit() catch @panic("CPU State still owns a direct invocation service");
    }

    pub fn tryDeinit(self: *State) backend.direct.Error!void {
        try self.direct_guard.destroyable();
        self.direct_guard.closed = true;
        var loaded_iter = self.loaded.iterator();
        while (loaded_iter.next()) |kernel| self.allocator.free(kernel.entry_name);
        self.loaded.deinit(self.allocator);

        var buffer_iter = self.buffers.iterator();
        while (buffer_iter.next()) |record| freeBufferRecord(self.allocator, record.*);
        self.buffers.deinit(self.allocator);

        var render_iter = self.render_objects.iterator();
        while (render_iter.next()) |object| freeRenderObject(self, object.*);
        self.render_objects.deinit(self.allocator);

        var seq_iter = self.sequences.iterator();
        while (seq_iter.next()) |seq| self.allocator.free(seq.dispatches);
        self.sequences.deinit(self.allocator);
        if (self.pool) |pool| pool.destroy();
        if (self.runtime) |*rt| rt.deinit();
        self.* = undefined;
    }

    pub fn pipelineStages(self: *State, pipeline: backend.LoadedRenderArtifact) backend.BackendError!Stages {
        const record = try getPipeline(self, pipeline.id);
        return .{ .vertex = record.pipeline.vertex, .fragment = record.pipeline.fragment };
    }

    pub fn handle(self: *State) backend.BackendHandle {
        return .{
            .ptr = self,
            .vtable = &vtable,
            .kind = .cpu,
        };
    }
};

fn readLinuxCpuModel(storage: *[4096]u8) ?[]const u8 {
    if (comptime builtin.os.tag != .linux) return null;
    const io = std.Options.debug_io;
    const file = std.Io.Dir.openFileAbsolute(io, "/proc/cpuinfo", .{ .mode = .read_only }) catch return null;
    defer file.close(io);
    const total = file.readPositionalAll(io, storage, 0) catch return null;
    var lines = std.mem.splitScalar(u8, storage[0..total], '\n');
    while (lines.next()) |line| {
        const prefix = std.mem.cutPrefix(u8, line, "model name") orelse continue;
        const rest = std.mem.cutPrefix(u8, std.mem.trimStart(u8, prefix, " \t"), ":") orelse continue;
        const trimmed = std.mem.trim(u8, rest, " \t\r");
        if (trimmed.len != 0) return trimmed;
    }
    return null;
}

fn readDarwinCpuBrand(storage: *[gpu_abi.max_device_name_bytes]u8) ?[]const u8 {
    if (comptime builtin.os.tag != .macos) return null;
    var size: usize = storage.len;
    if (std.c.sysctlbyname("machdep.cpu.brand_string", storage, &size, null, 0) != 0) return null;
    if (size == 0) return null;
    const raw = storage[0..@min(size, storage.len)];
    const nul_end = std.mem.indexOfScalar(u8, raw, 0) orelse raw.len;
    const trimmed = std.mem.trim(u8, raw[0..nul_end], " \t\r\n");
    return if (trimmed.len != 0) trimmed else null;
}

fn parseMeminfoField(text: []const u8, field: []const u8) ?u64 {
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.tokenizeAny(u8, line, " \t\r:");
        const name = fields.next() orelse continue;
        if (!std.mem.eql(u8, name, field)) continue;
        const kib = std.fmt.parseUnsigned(u64, fields.next() orelse return null, 10) catch return null;
        const unit = fields.next() orelse return null;
        if (!std.mem.eql(u8, unit, "kB")) return null;
        return std.math.mul(u64, kib, 1024) catch null;
    }
    return null;
}

fn queryHostMemory() struct { total: u64, available: ?u64 } {
    if (comptime builtin.os.tag == .linux) {
        const io = std.Options.debug_io;
        var storage: [16 * 1024]u8 = undefined;
        if (std.Io.Dir.openFileAbsolute(io, "/proc/meminfo", .{ .mode = .read_only })) |file| {
            defer file.close(io);
            if (file.readPositionalAll(io, &storage, 0)) |count| {
                if (count < storage.len) {
                    const text = storage[0..count];
                    if (parseMeminfoField(text, "MemTotal")) |total_bytes| {
                        const avail = parseMeminfoField(text, "MemAvailable");
                        return .{
                            .total = total_bytes,
                            .available = if (avail) |a| @min(a, total_bytes) else null,
                        };
                    }
                }
            } else |_| {}
        } else |_| {}
        const fallback_total = std.process.totalSystemMemory() catch 0;
        return .{ .total = fallback_total, .available = null };
    }
    if (comptime builtin.os.tag == .macos) {
        const total = std.process.totalSystemMemory() catch 0;
        return .{ .total = total, .available = null };
    }
    return .{ .total = 0, .available = null };
}

fn hostCpuDeviceName() gpu_abi.DeviceName {
    if (comptime builtin.os.tag == .linux) {
        var cpuinfo_buf: [4096]u8 = undefined;
        if (readLinuxCpuModel(&cpuinfo_buf)) |model| {
            return gpu_abi.DeviceName.initSanitized(model);
        }
    } else if (comptime builtin.os.tag == .macos) {
        var brand_buf: [gpu_abi.max_device_name_bytes]u8 = undefined;
        if (readDarwinCpuBrand(&brand_buf)) |brand| {
            return gpu_abi.DeviceName.initSanitized(brand);
        }
    }
    return gpu_abi.DeviceName.init("native-cpu");
}

pub fn enumerateDevices(out: []gpu_abi.DeviceDescriptor) backend.DeviceEnumeration {
    if (out.len == 0) return .{ .written = 0, .total = 1 };
    const mem = queryHostMemory();
    const caps = staticCapabilities(true);
    const profile = caps.targetProfile(.cpu_object, .exact) catch gpu_abi.TargetProfile.offline(.cpu, .cpu_object);
    out[0] = .{
        .backend_kind = .cpu,
        .ordinal = 0,
        .target_profile = profile,
        .memory_kind = .host_shared,
        .total_memory_bytes = mem.total,
        .available_memory_bytes = mem.available,
        .direct_submission = false,
        .device_name = hostCpuDeviceName(),
    };
    return .{ .written = 1, .total = 1 };
}

fn staticCapabilities(executable: bool) backend.BackendCapabilities {
    return .{
        .identity = .{
            .backend = .cpu,
            .family = .native_cpu,
            .name = "native-cpu",
        },
        .memory = .{
            .max_storage_binding_bytes = std.math.maxInt(usize),
            .min_buffer_alignment = 1,
            .host_visible_device_memory = true,
            .unified_memory = true,
        },
        .threadgroup = .{
            .max_threads = 1024,
            .max_blocks = .{ std.math.maxInt(u32), std.math.maxInt(u32), std.math.maxInt(u32) },
            .max_threads_per_dim = .{ 1024, 1024, 1024 },
            .max_grid_per_dim = .{ std.math.maxInt(u32), std.math.maxInt(u32), std.math.maxInt(u32) },
        },
        .dtypes = gpu_abi.DTypeSet.init(
            &.{ .i1, .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64, .f32, .f64 },
        ),
        .layouts = .{
            .row_major = true,
            .compact_strides = true,
            .broadcast_strides = true,
        },
        .runtime = .{
            .driver_loaded = true,
            .device_context = false,
            .streams = false,
            .events = false,
        },
        .artifact_formats = if (executable) gpu_abi.ArtifactFormatSet.init(&.{ .cpu_machine_code, .cpu_object }) else .{},
        .textures = .{
            .supported = true,
            .formats = backend.TextureFormatSet.init(&(color_formats ++ [_]backend.TextureFormat{.depth32_float})),
            .usages = .{
                .copy_src = true,
                .copy_dst = true,
                .sampled = true,
                .color_attachment = true,
                .depth_attachment = true,
            },
            .max_extent = .{ .width = raster.max_extent, .height = raster.max_extent, .depth = 1 },
            .max_sample_count = 1,
        },
        .raster = .{
            .supported = executable,
            .artifact_formats = if (executable) backend.RenderArtifactFormatSet.init(&.{.cpu_object}) else .{},
            .target_formats = backend.TextureFormatSet.init(&color_formats),
            .depth_formats = backend.TextureFormatSet.init(&.{.depth32_float}),
            .blend_modes = backend.RenderBlendModeSet.init(&.{ .replace, .alpha_premultiplied, .alpha_straight, .additive }),
            .topologies = backend.RenderPrimitiveTopologySet.init(&.{ .triangle_list, .triangle_strip }),
            .vertex_formats = backend.RenderVertexFormatSet.init(&.{ .float32, .float32x2, .float32x3, .float32x4, .uint32, .uint32x2, .uint32x4 }),
            .binding_kinds = backend.RenderBindingKindSet.init(&.{ .uniform_buffer, .sampled_texture }),
            .index_formats = backend.RenderIndexFormatSet.init(&.{ .none, .u16, .u32 }),
            .max_vertex_buffers = raster.max_vertex_buffers,
            .max_vertex_attributes = raster.max_vertex_attributes,
            .max_bindings = raster.max_bindings,
            .instancing = true,
            .max_push_constant_bytes = gpu_abi.stage.push_words * 4,
            .depth_bias = true,
            .depth_bias_clamp = true,
        },
    };
}

fn queryCapabilities(ptr: *anyopaque) backend.BackendError!backend.BackendCapabilities {
    const state: *const State = @ptrCast(@alignCast(ptr));
    const executable = native_object_supported and state.executable_policy != .unverified and state.executable_policy != .unsupported_hardened;
    return staticCapabilities(executable);
}

const color_formats = [_]backend.TextureFormat{ .rgba8_unorm, .bgra8_unorm, .rgba8_srgb, .bgra8_srgb, .rgba16_float };

fn createArtifact(
    ptr: *anyopaque,
    request: backend.CompileRequest,
) backend.BackendError!backend.KernelArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    switch (request.requested_format) {
        .cpu_machine_code, .cpu_object => {},
        else => return error.UnsupportedArtifactFormat,
    }
    var artifact = backend.KernelArtifact.init(state.allocator, .{
        .backend = .cpu,
        .format = request.requested_format,
        .entry_name = request.kernel_name,
        .argument_count = request.argument_count,
        .scalar_argument_count = request.scalar_argument_count,
        .diagnostic_id = request.diagnostic_id,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    switch (request.payload) {
        .bytes => |bytes| try artifact.setOwnedBytes(bytes),
        else => return error.InvalidArtifact,
    }
    return artifact;
}

fn queryBodyResources(ptr: *anyopaque, loaded: backend.LoadedArtifact, geometry: gpu_abi.LaunchGeometry) backend.BackendError!backend.body.Resources {
    const state: *State = @ptrCast(@alignCast(ptr));
    try (try state.handle().queryCapabilities()).validateLaunchGeometry(geometry);
    const kernel = state.loaded.getConstPtr(loaded.id) orelse return error.InvalidArtifact;
    return .{
        .profile = .{ .name = "cpu/" ++ @tagName(builtin.cpu.arch) ++ "/" ++ @tagName(builtin.os.tag), .target = .cpu },
        .code_bytes = kernel.code_bytes,
    };
}

fn loadArtifact(
    ptr: *anyopaque,
    artifact: *const backend.KernelArtifact,
) backend.BackendError!backend.LoadedArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    state.image_load_refusal = null;
    if (artifact.backend != .cpu) return error.InvalidArtifact;
    const code = switch (artifact.payload) {
        .bytes => |bytes| bytes,
        else => return error.InvalidArtifact,
    };
    return switch (artifact.format) {
        .cpu_machine_code => loadMachineCode(state, code, artifact.entry_name, artifact.argument_count, artifact.format),
        .cpu_object => loadObjectCode(state, code, artifact.entry_name, artifact.argument_count, artifact.format),
        else => error.UnsupportedArtifactFormat,
    };
}

fn findProvidedFunction(parsed: *const LoadArtifact.Artifact, name: []const u8) ?*const LoadArtifact.Symbol {
    for (parsed.linkage.provided_symbols.items) |*symbol| {
        if (symbol.kind == .function and std.mem.eql(u8, symbol.name, name)) return symbol;
    }
    return null;
}

pub fn untypedVoidSignature(argument_count: u32) backend.BackendError!LoadArtifact.Signature {
    if (argument_count > LoadArtifact.Signature.max_parameters) return error.InvalidArtifact;
    var parameters: [LoadArtifact.Signature.max_parameters]LoadArtifact.ValueType = undefined;
    @memset(parameters[0..argument_count], .{ .scalar = .i64 });
    return LoadArtifact.Signature.init(parameters[0..argument_count], &.{}) catch return error.InvalidArtifact;
}

pub fn loadMachineCode(
    state: *State,
    code: []const u8,
    requested_entry: []const u8,
    argument_count: u32,
    format: gpu_abi.ArtifactFormat,
) backend.BackendError!backend.LoadedArtifact {
    if (code.len == 0) return error.InvalidArtifact;
    try state.ensureLoadedCapacity();
    var parsed = LoadArtifact.serialization.deserialize(state.allocator, code) catch |err| return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => error.InvalidArtifact,
    };
    defer parsed.deinit();
    if (parsed.metadata.kind != .machine_code) return error.InvalidArtifact;
    if (parsed.payload.buffers.items.len == 0) return error.InvalidArtifact;
    const code_buffer = parsed.payload.buffers.items[0];
    if (code_buffer.format != .machine_code or code_buffer.bytes.len == 0) return error.InvalidArtifact;
    const entry_name = if (requested_entry.len != 0) requested_entry else code_buffer.name;
    if (!std.mem.eql(u8, entry_name, code_buffer.name)) return error.InvalidArtifact;
    const provided = findProvidedFunction(&parsed, entry_name) orelse return error.InvalidArtifact;
    const sig = provided.signature orelse return error.InvalidArtifact;
    if (!sig.isValid() or sig.parameters().len != argument_count or sig.results().len != 0) {
        return error.InvalidArtifact;
    }
    const imports = artifactRuntimeImports(&parsed);
    if (imports.coremath and state.math == null) return error.CapabilityMismatch;

    const owned_entry = state.allocator.dupe(u8, entry_name) catch return error.OutOfMemory;
    errdefer state.allocator.free(owned_entry);
    const rt = try ensureRuntime(state);
    try reserveAutomaticImageSlot(state, rt);
    const module = rt.loadArtifact(&parsed) catch |err| {
        if (err == error.ImageTableFull) {
            if (rt.refusal) |refused| state.image_load_refusal = imageLoadRefusal(refused);
        }
        return loadArtifactError(err, error.InvalidArtifact);
    };
    errdefer rt.release(module) catch unreachable;
    const loaded_sig = rt.functionSignature(module, owned_entry) catch return error.InvalidArtifact;

    const id = state.putLoaded(.{
        .module = module,
        .entry_name = owned_entry,
        .signature = loaded_sig,
        .code_bytes = code_buffer.bytes.len,
        .argument_count = argument_count,
        .typed_signature = true,
        .imports = imports,
    }) catch unreachable;

    return .{
        .id = id,
        .backend = .cpu,
        .format = format,
    };
}

pub fn loadObjectCode(
    state: *State,
    object: []const u8,
    entry_name: []const u8,
    argument_count: u32,
    format: gpu_abi.ArtifactFormat,
) backend.BackendError!backend.LoadedArtifact {
    if (object.len == 0 or entry_name.len == 0) return error.InvalidArtifact;
    const sig = try untypedVoidSignature(argument_count);

    try state.ensureLoadedCapacity();
    const owned_entry = state.allocator.dupe(u8, entry_name) catch return error.OutOfMemory;
    errdefer state.allocator.free(owned_entry);
    const rt = try ensureRuntime(state);
    var loadable = try describeObject(state.allocator, object, error.InvalidArtifact);
    defer loadable.deinit(state.allocator);
    var code_bytes: u64 = 0;
    for (loadable.description.sections) |section| {
        if (section.access == .code) code_bytes = std.math.add(u64, code_bytes, section.size) catch return error.InvalidArtifact;
    }
    const imports = objectRuntimeImports(&loadable.description);
    if (imports.coremath and state.math == null) return error.CapabilityMismatch;
    const module = try loadRuntimeImage(
        state,
        rt,
        &loadable.description,
        .{ .name = owned_entry, .signature = sig },
        error.InvalidArtifact,
    );
    errdefer rt.release(module) catch unreachable;
    const loaded_sig = rt.functionSignature(module, owned_entry) catch return error.InvalidArtifact;

    const id = state.putLoaded(.{
        .module = module,
        .entry_name = owned_entry,
        .signature = loaded_sig,
        .code_bytes = code_bytes,
        .argument_count = argument_count,
        .typed_signature = false,
        .imports = imports,
    }) catch unreachable;

    return .{
        .id = id,
        .backend = .cpu,
        .format = format,
    };
}

fn imageLoadRefusal(refused: choir_load.Refusal) gpu_abi.body.Refusal {
    return .{
        .kind = .loading_policy,
        .resource = switch (refused.limit) {
            .images => .loaded_images,
            .mapped_bytes => .mapped_image_bytes,
            .external_symbols => .external_symbols,
            .external_name_bytes => .external_name_bytes,
            .sections => .image_sections,
            .imports => .image_imports,
            .relocations => .image_relocations,
        },
        .limit = refused.bound,
        .observed = std.math.add(u64, refused.in_use, refused.requested) catch null,
        .in_use = refused.in_use,
        .request = refused.requested,
    };
}

const SignedEntry = struct {
    name: []const u8,
    signature: LoadArtifact.Signature,
};

fn loadRuntimeImage(
    state: *State,
    rt: *NativeRuntime,
    description: *const image.Description,
    signed_entry: ?SignedEntry,
    invalid: backend.BackendError,
) backend.BackendError!choir_load.Handle {
    try reserveAutomaticImageSlot(state, rt);
    var arena_state: std.heap.ArenaAllocator = .init(state.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const bridged = try image.bridge.bridged(arena, description);
    const signatures = try arena.alloc(?LoadArtifact.Signature, bridged.symbols.len);
    @memset(signatures, null);
    if (signed_entry) |entry| {
        for (bridged.symbols, signatures) |symbol, *slot| {
            if (symbol.kind == .function and std.mem.eql(u8, symbol.name, entry.name)) {
                slot.* = entry.signature;
            }
        }
    }
    return rt.loadImage(&bridged, signatures, &.{}) catch |err| {
        if (err == error.ImageTableFull) {
            if (rt.refusal) |refused| state.image_load_refusal = imageLoadRefusal(refused);
        }
        return loadError(err, invalid);
    };
}

fn artifactBodyLoadRefusal(ptr: *anyopaque) ?gpu_abi.body.Refusal {
    const state: *State = @ptrCast(@alignCast(ptr));
    return state.image_load_refusal;
}

fn reserveArtifactLoads(ptr: *anyopaque, count: usize) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    state.image_load_refusal = null;
    if (count == 0) return;
    const rt = try ensureRuntime(state);
    const request = std.math.cast(u32, count) orelse return error.Overflow;
    const capacity = try std.math.add(u32, rt.usage().images, request);
    if (state.image_limits_configured) {
        if (capacity > rt.images.limits.images) {
            state.image_load_refusal = imageLoadRefusal(.{ .limit = .images, .bound = rt.images.limits.images, .in_use = rt.usage().images, .requested = request });
            return error.LoadedCodeCapacityExceeded;
        }
        return;
    }
    try rt.reserveImages(capacity);
}

fn reserveAutomaticImageSlot(state: *State, rt: *NativeRuntime) backend.BackendError!void {
    state.image_load_refusal = null;
    if (state.image_limits_configured or rt.images.admitsImage()) return;
    const capacity = std.math.add(u32, rt.images.limits.images, rt.images.limits.images / 2 + 1) catch std.math.maxInt(u32);
    if (capacity == rt.images.limits.images) return error.Overflow;
    try rt.reserveImages(capacity);
}

fn ensureRuntime(state: *State) backend.BackendError!*NativeRuntime {
    if (state.runtime) |*rt| return rt;
    if (!native_object_supported) return error.RuntimeUnavailable;
    var limits = state.configured_image_limits;
    if (!state.image_limits_configured) {
        limits.images = 0;
        limits.mapped_bytes = std.math.maxInt(u64);
    }
    var rt = NativeRuntime.initWithExecutablePolicy(
        state.allocator,
        .{ .image = limits, .relocations = .bounded },
        state.executable_policy,
    ) catch |err| return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.ExecutionUnavailable, error.UnsupportedArchitecture, error.UnsupportedPublicationPolicy => error.RuntimeUnavailable,
        error.ImageTableFull, error.Overflow => unreachable,
    };
    errdefer rt.deinit();
    if (state.math) |math| rt.bindMath(math) catch unreachable;
    rt.registerExternalSymbol(gpu_abi.stage.sample_symbol, @intFromPtr(&raster.sample)) catch unreachable;
    state.runtime = rt;
    return &state.runtime.?;
}

pub fn describeObject(
    allocator: std.mem.Allocator,
    object: []const u8,
    invalid: backend.BackendError,
) backend.BackendError!tldr.loadable.Owned {
    if (comptime builtin.os.tag == .macos and builtin.cpu.arch == .aarch64)
        return tldr.formats.macho.loadable.describe(allocator, object) catch |err| switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            else => invalid,
        };
    var detail: tldr.formats.elf.loadable.Detail = .{};
    return tldr.formats.elf.loadable.describe(allocator, object, &detail) catch |err| switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => invalid,
    };
}

fn loadArtifactError(err: choir_load.LoadArtifactError, invalid: backend.BackendError) backend.BackendError {
    return switch (err) {
        error.InvalidArtifact => invalid,
        else => |load_err| loadError(load_err, invalid),
    };
}

fn loadError(err: choir_load.LoadError, invalid: backend.BackendError) backend.BackendError {
    return switch (err) {
        error.ImageTableFull => error.LoadedCodeCapacityExceeded,
        error.OutOfMemory => error.OutOfMemory,
        error.AccessDenied,
        error.InvalidMapping,
        error.MapFailed,
        error.PermissionDenied,
        error.ProtectFailed,
        error.UnsupportedPlatform,
        error.UnsupportedPublicationPolicy,
        error.UnsupportedFeatures,
        error.PublicationFailed,
        => error.RuntimeUnavailable,
        error.InvalidDescription,
        error.UnsupportedRelocation,
        error.ArchitectureMismatch,
        error.RelativeImport,
        error.RelocationOverflow,
        error.RelocationMisaligned,
        error.SymbolNotFound,
        error.InvalidExecutableExtent,
        error.InvalidPublication,
        error.InvalidPatch,
        => invalid,
    };
}

fn allocateBuffer(
    ptr: *anyopaque,
    request: backend.BufferAllocation,
) backend.BackendError!backend.BufferHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    try state.ensureBufferCapacity();
    const allocation_len = @max(request.byte_size, 1);
    const alignment = std.mem.Alignment.fromByteUnits(request.alignment);
    const memory = state.allocator.rawAlloc(allocation_len, alignment, @returnAddress()) orelse return error.OutOfMemory;
    const bytes = memory[0..allocation_len];
    @memset(bytes, 0);

    const id = state.putBuffer(.{
        .bytes = bytes,
        .byte_size = request.byte_size,
        .alignment = alignment,
        .ownership = .backend,
    }) catch unreachable;

    return .{
        .id = id,
        .backend = .cpu,
        .byte_size = request.byte_size,
        .ownership = .backend,
    };
}

fn importBuffer(
    ptr: *anyopaque,
    request: backend.BufferImport,
) backend.BackendError!backend.BufferHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    std.debug.assert(request.bytes.len != 0);
    std.debug.assert(std.mem.isAligned(@intFromPtr(request.bytes.ptr), request.alignment));
    try state.ensureBufferCapacity();
    const id = state.putBuffer(.{
        .bytes = request.bytes,
        .byte_size = request.bytes.len,
        .alignment = std.mem.Alignment.fromByteUnits(request.alignment),
        .ownership = .borrowed_external,
    }) catch unreachable;
    return .{
        .id = id,
        .backend = .cpu,
        .byte_size = request.bytes.len,
        .ownership = .borrowed_external,
    };
}

fn reserveBufferImport(ptr: *anyopaque, request: backend.BufferAllocation) backend.BackendError!backend.BufferHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    try state.ensureBufferCapacity();
    const id = state.putBuffer(.{
        .bytes = &.{},
        .byte_size = request.byte_size,
        .alignment = std.mem.Alignment.fromByteUnits(request.alignment),
        .ownership = .borrowed_external,
    }) catch unreachable;
    return .{ .id = id, .backend = .cpu, .byte_size = request.byte_size, .ownership = .borrowed_external };
}

fn rebindBufferImport(ptr: *anyopaque, handle: backend.BufferHandle, bytes: []u8) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    try state.direct_guard.mutable(handle.id);
    const record = state.buffers.getPtr(handle.id) orelse return error.InvalidBuffer;
    if (record.ownership != .borrowed_external or bytes.len != record.byte_size) return error.InvalidBuffer;
    if (!std.mem.isAligned(@intFromPtr(bytes.ptr), record.alignment.toByteUnits())) return error.InvalidBuffer;
    record.bytes = bytes;
}

fn freeBufferRecord(allocator: std.mem.Allocator, record: BufferRecord) void {
    switch (record.ownership) {
        .backend => allocator.rawFree(record.bytes, record.alignment, @returnAddress()),
        .borrowed_external => {},
        .host => unreachable,
    }
}

fn writeBuffer(
    ptr: *anyopaque,
    request: backend.BufferWriteRequest,
) backend.BackendError!void {
    if (request.stream != null) return error.UnsupportedOperation;
    const state: *State = @ptrCast(@alignCast(ptr));
    const record = state.buffers.getConstPtr(request.handle.id) orelse return error.InvalidBuffer;
    if (request.bytes.len > record.byte_size or record.bytes.len < record.byte_size) return error.InvalidBuffer;
    try copyBytes(record.bytes[0..request.bytes.len], request.bytes);
}

fn fillBuffer(ptr: *anyopaque, request: backend.BufferFillRequest) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (request.stream != null) return error.InvalidStream;
    const record = state.buffers.getConstPtr(request.handle.id) orelse return error.InvalidBuffer;
    if (request.handle.byte_size != record.byte_size or record.bytes.len != record.byte_size) {
        return error.InvalidBuffer;
    }
    if (!std.mem.isAligned(@intFromPtr(record.bytes.ptr), @alignOf(u32))) return error.InvalidBuffer;
    @memset(std.mem.bytesAsSlice(u32, record.bytes[0..try request.byteSize()]), request.pattern);
}

fn readBuffer(
    ptr: *anyopaque,
    request: backend.BufferReadRequest,
) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const record = state.buffers.getConstPtr(request.handle.id) orelse return error.InvalidBuffer;
    if (record.bytes.len < record.byte_size) return error.InvalidBuffer;
    try request.validate(record.byte_size);
    try copyBytes(request.bytes, record.bytes[request.byte_offset..][0..request.bytes.len]);
}

fn copyBytes(destination: []u8, source: []const u8) backend.BackendError!void {
    std.debug.assert(destination.len == source.len);
    if (destination.ptr == source.ptr) return;
    const destination_start = @intFromPtr(destination.ptr);
    const source_start = @intFromPtr(source.ptr);
    if (destination_start < source_start + source.len and source_start < destination_start + destination.len) return error.InvalidBuffer;
    @memcpy(destination, source);
}

fn launch(ptr: *anyopaque, request: backend.LaunchRequest) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const loaded = request.loaded_artifact orelse return error.InvalidArtifact;
    if (loaded.backend != .cpu or !loaded.format.isNativeCpu()) return error.InvalidArtifact;
    const kernel = state.loaded.getConstPtr(loaded.id) orelse return error.InvalidArtifact;
    if (request.buffers.len + request.scalar_arguments.len != kernel.argument_count) return error.LaunchArgumentMismatch;

    var args: [max_launch_args]choir_load.Value = undefined;
    const layout = try backend.arguments.Layout.init(
        request.buffers.len,
        request.scalar_arguments.len,
        request.argument_order,
    );
    for (request.buffers, 0..) |binding, index| {
        const record = state.buffers.getConstPtr(binding.handle.id) orelse return error.InvalidBuffer;
        if (binding.byte_size == 0 or binding.byte_size > record.byte_size or
            binding.handle.byte_size != record.byte_size or
            record.bytes.len < record.byte_size) return error.BufferSpanOutOfBounds;
        const position = layout.buffers[index];
        args[position] = try bufferValueForKernel(
            kernel.typed_signature,
            &kernel.signature,
            position,
            @intFromPtr(record.bytes.ptr),
        );
    }
    for (request.scalar_arguments, 0..) |argument, index| {
        const position = layout.scalars[index];
        args[position] = try scalarValueForKernel(kernel.typed_signature, &kernel.signature, position, argument);
    }

    try dispatchHostLoop(
        state,
        kernel.module,
        kernel.entry_name,
        args[0..kernel.argument_count],
        launchShapePositions(&layout.scalars, request.scalar_arguments.len, kernel.argument_count),
        request.parallel_host_loop,
    );
}

pub fn sequenceRequirements(capacity: backend.contract.SequenceCapacity) error{Overflow}!backend.contract.SequenceRequirements {
    const dispatch_bytes = try std.math.mul(usize, capacity.dispatches, @sizeOf(SequenceDispatchRecord));
    return .{ .record_bytes = 0, .retained_bytes = dispatch_bytes };
}

fn recordSequence(ptr: *anyopaque, request: backend.contract.SequenceRecordRequest) backend.BackendError!backend.contract.SequenceHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    state.ensureSequenceCapacity() catch |err|
        return backend.contract.refuseRecordReservation(request, sequenceRequirements, "object_table", err);
    const dispatches = state.allocator.alloc(SequenceDispatchRecord, request.capacity.dispatches) catch
        return backend.contract.refuseSequenceBytes(request, sequenceRequirements);
    errdefer state.allocator.free(dispatches);
    for (request.dispatches, 0..) |dispatch, index| {
        if (request.failure) |failure| failure.* = .{
            .stage = .record,
            .dispatch_index = index,
            .dispatch_name = dispatch.name,
        };
        const launch_request = dispatch.launch;
        const loaded = launch_request.loaded_artifact orelse return error.InvalidArtifact;
        if (loaded.backend != .cpu or !loaded.format.isNativeCpu()) return error.InvalidArtifact;
        const kernel = state.loaded.getConstPtr(loaded.id) orelse return error.InvalidArtifact;
        if (launch_request.buffers.len > max_launch_args or launch_request.scalar_arguments.len > max_launch_args) {
            return error.LaunchArgumentMismatch;
        }
        if (launch_request.buffers.len + launch_request.scalar_arguments.len != kernel.argument_count or
            kernel.argument_count > max_launch_args)
        {
            return error.LaunchArgumentMismatch;
        }
        const layout = try backend.arguments.Layout.init(
            launch_request.buffers.len,
            launch_request.scalar_arguments.len,
            launch_request.argument_order,
        );
        var record = SequenceDispatchRecord{
            .module = kernel.module,
            .entry_name = kernel.entry_name,
            .signature = kernel.signature,
            .typed_signature = kernel.typed_signature,
            .argument_count = kernel.argument_count,
            .arguments = undefined,
            .borrowed_records = undefined,
            .borrowed_positions = undefined,
            .borrowed_count = 0,
            .scalar_positions = layout.scalars,
            .scalar_tags = undefined,
            .scalar_count = launch_request.scalar_arguments.len,
            .parallel_host_loop = launch_request.parallel_host_loop,
        };
        for (launch_request.buffers, 0..) |binding, bi| {
            const buf = state.buffers.getConstPtr(binding.handle.id) orelse return error.InvalidBuffer;
            if (binding.byte_size == 0 or binding.byte_size > buf.byte_size or
                binding.handle.byte_size != buf.byte_size or
                buf.bytes.len < buf.byte_size) return error.BufferSpanOutOfBounds;
            const pos = layout.buffers[bi];
            if (buf.ownership == .borrowed_external) {
                record.borrowed_records[record.borrowed_count] = buf;
                record.borrowed_positions[record.borrowed_count] = pos;
                record.borrowed_count += 1;
                record.arguments[pos] = try bufferValueForKernel(kernel.typed_signature, &kernel.signature, pos, 0);
            } else {
                record.arguments[pos] = try bufferValueForKernel(
                    kernel.typed_signature,
                    &kernel.signature,
                    pos,
                    @intFromPtr(buf.bytes.ptr),
                );
            }
        }
        for (launch_request.scalar_arguments, 0..) |scalar, si| {
            const pos = layout.scalars[si];
            record.arguments[pos] = try scalarValueForKernel(kernel.typed_signature, &kernel.signature, pos, scalar);
            record.scalar_tags[si] = std.meta.activeTag(scalar);
        }
        dispatches[index] = record;
    }
    const id = state.sequences.insert(.{
        .dispatches = dispatches,
        .count = request.dispatches.len,
    }) catch |err|
        return backend.contract.refuseRecordReservation(request, sequenceRequirements, "object_table", err);
    return .{ .id = id, .backend = .cpu };
}

fn submitSequence(ptr: *anyopaque, request: backend.contract.SequenceSubmitRequest) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const seq = state.sequences.getPtr(request.sequence.id) orelse return error.InvalidArtifact;
    const dispatches = seq.dispatches[0..seq.count];
    if (request.scalar_patches.len != 0) {
        for (request.scalar_patches) |patch| {
            if (patch.dispatch_index >= dispatches.len) {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = patch.dispatch_index };
                return error.LaunchArgumentMismatch;
            }
            const d = &dispatches[patch.dispatch_index];
            if (patch.scalar_index >= d.scalar_count or std.meta.activeTag(patch.value) != d.scalar_tags[patch.scalar_index]) {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = patch.dispatch_index };
                return error.LaunchArgumentMismatch;
            }
            const pos = d.scalar_positions[patch.scalar_index];
            _ = scalarValueForKernel(d.typed_signature, &d.signature, pos, patch.value) catch |err| {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = patch.dispatch_index };
                return err;
            };
        }
        for (request.scalar_patches) |patch| {
            const d = &dispatches[patch.dispatch_index];
            const pos = d.scalar_positions[patch.scalar_index];
            d.arguments[pos] = scalarValueForKernel(d.typed_signature, &d.signature, pos, patch.value) catch unreachable;
        }
    }
    for (dispatches, 0..) |*d, index| {
        for (d.borrowed_records[0..d.borrowed_count], d.borrowed_positions[0..d.borrowed_count]) |buf, pos| {
            if (buf.bytes.len != buf.byte_size) {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = index };
                return error.InvalidBuffer;
            }
            d.arguments[pos] = bufferValueForKernel(d.typed_signature, &d.signature, pos, @intFromPtr(buf.bytes.ptr)) catch |err| {
                if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = index };
                return err;
            };
        }
        dispatchHostLoop(
            state,
            d.module,
            d.entry_name,
            d.arguments[0..d.argument_count],
            launchShapePositions(&d.scalar_positions, d.scalar_count, d.argument_count),
            d.parallel_host_loop,
        ) catch |err| {
            if (request.failure) |failure| failure.* = .{ .stage = .submit, .dispatch_index = index };
            return err;
        };
    }
}

pub fn destroyObject(ptr: *anyopaque, id: backend.BackendObjectId) void {
    const state: *State = @ptrCast(@alignCast(ptr));
    state.direct_guard.mutable(id) catch @panic("destroy of retained CPU object");
    if (state.loaded.remove(id)) |kernel| {
        state.runtime.?.release(kernel.module) catch unreachable;
        state.allocator.free(kernel.entry_name);
        return;
    }
    if (state.buffers.remove(id)) |record| {
        freeBufferRecord(state.allocator, record);
        return;
    }
    if (state.sequences.remove(id)) |seq| {
        state.allocator.free(seq.dispatches);
        return;
    }
    if (state.render_objects.remove(id)) |object| freeRenderObject(state, object);
}

fn freeRenderObject(state: *State, object: RenderObject) void {
    const allocator = state.allocator;
    switch (object) {
        .texture => |record| {
            allocator.free(record.texture.bytes);
            allocator.destroy(record);
        },
        .pipeline => |record| {
            state.runtime.?.release(record.module) catch unreachable;
            allocator.destroy(record);
        },
        .bindings => |record| allocator.destroy(record),
        .bundle => |record| {
            allocator.free(record.draws);
            allocator.free(record.ranges);
            allocator.free(record.push_constants);
            allocator.destroy(record);
        },
    }
}

fn synchronize(_: *anyopaque, _: backend.SyncRequest) backend.BackendError!void {}

fn getTexture(state: *State, handle: backend.TextureHandle) backend.BackendError!*TextureRecord {
    return switch ((state.render_objects.getConstPtr(handle.id) orelse return error.InvalidTexture).*) {
        .texture => |record| record,
        else => error.InvalidTexture,
    };
}

fn getPipeline(state: *State, id: backend.BackendObjectId) backend.BackendError!*PipelineRecord {
    return switch ((state.render_objects.getConstPtr(id) orelse return error.InvalidRenderArtifact).*) {
        .pipeline => |record| record,
        else => error.InvalidRenderArtifact,
    };
}

fn getBindings(state: *State, id: backend.BackendObjectId) backend.BackendError!*BindingsRecord {
    return switch ((state.render_objects.getConstPtr(id) orelse return error.RenderArgumentMismatch).*) {
        .bindings => |record| record,
        else => error.RenderArgumentMismatch,
    };
}

fn getBundle(state: *State, id: backend.BackendObjectId) backend.BackendError!*BundleRecord {
    return switch ((state.render_objects.getConstPtr(id) orelse return error.RenderArgumentMismatch).*) {
        .bundle => |record| record,
        else => error.RenderArgumentMismatch,
    };
}

fn allocateTexture(ptr: *anyopaque, request: backend.TextureAllocation) backend.BackendError!backend.TextureHandle {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (request.sample_count != 1 or request.extent.depth != 1) return error.CapabilityMismatch;
    if (request.usage.present or request.usage.storage) return error.CapabilityMismatch;
    const depth = request.format.isDepth();
    if (depth and request.usage.color_attachment) return error.CapabilityMismatch;
    if (!depth and request.usage.depth_attachment) return error.CapabilityMismatch;
    try state.ensureRenderObjectCapacity();

    const byte_count = @as(usize, request.extent.width) * request.extent.height * request.format.texelBytes();
    const bytes = state.allocator.alignedAlloc(u8, .@"4", byte_count) catch return error.OutOfMemory;
    errdefer state.allocator.free(bytes);
    @memset(bytes, 0);
    const record = state.allocator.create(TextureRecord) catch return error.OutOfMemory;
    record.* = .{
        .handle = .{
            .id = 0,
            .backend = .cpu,
            .extent = request.extent,
            .format = request.format,
            .usage = request.usage,
            .sample_count = 1,
            .ownership = .backend,
        },
        .texture = .{ .width = request.extent.width, .height = request.extent.height, .format = request.format, .bytes = bytes },
    };
    const id = state.putRenderObject(.{ .texture = record }) catch unreachable;
    record.handle.id = id;
    return record.handle;
}

fn destroyTexture(ptr: *anyopaque, handle: backend.TextureHandle) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    _ = try getTexture(state, handle);
    freeRenderObject(state, state.render_objects.remove(handle.id).?);
}

fn writeTexture(ptr: *anyopaque, request: backend.TextureWriteRequest) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const record = try getTexture(state, request.texture);
    if (request.bytes.len != record.texture.bytes.len) return error.InvalidTexture;
    @memcpy(record.texture.bytes, request.bytes);
}

fn readTexture(ptr: *anyopaque, request: backend.TextureReadRequest) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const record = try getTexture(state, request.texture);
    if (request.bytes.len != record.texture.bytes.len) return error.InvalidTexture;
    @memcpy(request.bytes, record.texture.bytes);
}

fn createRenderArtifact(ptr: *anyopaque, desc: backend.RenderPipelineDesc) backend.BackendError!backend.RenderArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (desc.format != .cpu_object) return error.UnsupportedArtifactFormat;
    const object = switch (desc.payload) {
        .bytes => |bytes| bytes,
        else => return error.InvalidRenderArtifact,
    };
    if (object.len == 0) return error.InvalidRenderArtifact;
    var artifact = backend.RenderArtifact.init(state.allocator, .{
        .backend = .cpu,
        .pipeline = desc,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();
    try artifact.setOwnedBytes(object);
    return artifact;
}

fn loadRenderArtifact(ptr: *anyopaque, artifact: *const backend.RenderArtifact) backend.BackendError!backend.LoadedRenderArtifact {
    const state: *State = @ptrCast(@alignCast(ptr));
    if (artifact.backend != .cpu) return error.CapabilityMismatch;
    if (artifact.format != .cpu_object) return error.UnsupportedArtifactFormat;
    const object = switch (artifact.payload) {
        .bytes => |bytes| bytes,
        else => return error.InvalidRenderArtifact,
    };
    if (object.len == 0) return error.InvalidRenderArtifact;
    switch (artifact.topology) {
        .triangle_list, .triangle_strip => {},
        .line_list, .line_strip => return error.CapabilityMismatch,
    }
    if (artifact.vertex_layouts.len > raster.max_vertex_buffers) return error.CapabilityMismatch;
    if (artifact.bindings.len > raster.max_bindings) return error.CapabilityMismatch;
    if (artifact.push_constant_bytes > gpu_abi.stage.push_words * 4) return error.CapabilityMismatch;

    var layouts: [raster.max_vertex_buffers]raster.Layout = undefined;
    var attributes: [raster.max_vertex_attributes]raster.Attribute = undefined;
    var attribute_count: u32 = 0;
    var used_vertex_bindings: u32 = 0;
    for (artifact.vertex_layouts, layouts[0..artifact.vertex_layouts.len]) |layout, *out| {
        if (layout.binding >= raster.max_vertex_buffers) return error.CapabilityMismatch;
        const bit = @as(u32, 1) << @intCast(layout.binding);
        if (used_vertex_bindings & bit != 0) return error.InvalidRenderArtifact;
        used_vertex_bindings |= bit;
        const start: usize = layout.attribute_start;
        const count: usize = layout.attribute_count;
        if (start > artifact.vertex_attributes.len or count > artifact.vertex_attributes.len - start) return error.InvalidRenderArtifact;
        out.* = .{
            .stride = layout.stride,
            .per_instance = layout.step_mode == .instance,
            .attribute_start = attribute_count,
            .attribute_count = @intCast(count),
        };
        for (artifact.vertex_attributes[start..][0..count]) |attribute| {
            if (attribute_count == raster.max_vertex_attributes) return error.CapabilityMismatch;
            if (attribute.location >= gpu_abi.stage.max_locations) return error.CapabilityMismatch;
            attributes[attribute_count] = .{ .location = attribute.location, .format = attribute.format, .offset = attribute.offset };
            attribute_count += 1;
        }
    }
    var keys: [raster.max_bindings]i32 = undefined;
    for (artifact.bindings, keys[0..artifact.bindings.len], 0..) |binding, *key, index| {
        switch (binding.kind) {
            .sampled_texture => {},
            .uniform_buffer => {
                if (binding.group != 0) return error.CapabilityMismatch;
                if (binding.binding >= gpu_abi.stage.uniform_bindings) return error.CapabilityMismatch;
            },
            .storage_buffer, .storage_texture => return error.CapabilityMismatch,
        }
        if (binding.group > std.math.maxInt(i16) or binding.binding > std.math.maxInt(u16)) return error.CapabilityMismatch;
        key.* = gpu_abi.stage.textureKey(binding.group, binding.binding);
        if (std.mem.indexOfScalar(i32, keys[0..index], key.*) != null) return error.InvalidRenderArtifact;
    }
    try state.ensureRenderObjectCapacity();

    var quad_buffer: [max_entry_bytes]u8 = undefined;
    const quad_name = std.fmt.bufPrint(&quad_buffer, "{s}{s}", .{ artifact.fragment_entry_name, gpu_abi.stage.quad_suffix }) catch
        return error.InvalidRenderArtifact;
    const record = state.allocator.create(PipelineRecord) catch return error.OutOfMemory;
    errdefer state.allocator.destroy(record);
    const rt = try ensureRuntime(state);
    var loadable = try describeObject(state.allocator, object, error.InvalidRenderArtifact);
    defer loadable.deinit(state.allocator);
    const module = try loadRuntimeImage(state, rt, &loadable.description, null, error.InvalidRenderArtifact);
    errdefer rt.release(module) catch unreachable;
    const vertex = try stageEntry(rt, module, artifact.vertex_entry_name);
    const quad = stageEntry(rt, module, quad_name) catch null;
    const fragment = quad orelse try stageEntry(rt, module, artifact.fragment_entry_name);
    record.* = .{
        .loaded = undefined,
        .module = module,
        .layouts = layouts,
        .attributes = attributes,
        .keys = keys,
        .pipeline = undefined,
    };
    record.pipeline = .{
        .vertex = @ptrFromInt(vertex),
        .fragment = if (quad != null)
            .{ .quad = @ptrFromInt(fragment) }
        else
            .{ .pixel = @ptrFromInt(fragment) },
        .blend = artifact.blend_mode,
        .cull = artifact.cull,
        .topology = artifact.topology,
        .depth = artifact.depth,
        .target_format = artifact.target_format,
        .layouts = record.layouts[0..artifact.vertex_layouts.len],
        .attributes = record.attributes[0..attribute_count],
    };
    const id = state.putRenderObject(.{ .pipeline = record }) catch unreachable;
    record.loaded = backend.LoadedRenderArtifact.describing(artifact, id);
    return record.loaded;
}

const max_entry_bytes = 256;

fn stageEntry(rt: *const NativeRuntime, module: choir_load.Handle, name: []const u8) backend.BackendError!usize {
    return rt.functionAddress(module, name) catch return error.InvalidRenderArtifact;
}

fn createRenderBindings(ptr: *anyopaque, request: backend.RenderBindingsRequest) backend.BackendError!backend.RenderBindings {
    const state: *State = @ptrCast(@alignCast(ptr));
    const pipeline = try getPipeline(state, request.pipeline.id);
    const count: usize = pipeline.loaded.binding_count;
    if (request.resources.len != count) return error.RenderArgumentMismatch;
    var sampled: [raster.max_bindings]raster.Sampled = undefined;
    var sampled_count: usize = 0;
    var uniforms: [raster.max_bindings]raster.Uniform = undefined;
    var uniform_count: usize = 0;
    for (request.resources, pipeline.keys[0..count]) |resource, key| switch (resource) {
        .sampled_texture => |binding| {
            const texture = try getTexture(state, binding.texture);
            if (!texture.handle.usage.sampled) return error.InvalidTexture;
            sampled[sampled_count] = .{ .key = key, .texture = &texture.texture, .sampler = binding.sampler };
            sampled_count += 1;
        },
        .uniform_buffer => |buffer| {
            const record = state.buffers.getConstPtr(buffer.id) orelse return error.InvalidBuffer;
            const binding: u32 = @intCast(key & 0xffff);
            uniforms[uniform_count] = .{ .binding = binding, .bytes = record.bytes[0..record.byte_size] };
            uniform_count += 1;
        },
        .storage_buffer, .storage_texture => return error.RenderArgumentMismatch,
    };
    try state.ensureRenderObjectCapacity();
    const record = state.allocator.create(BindingsRecord) catch return error.OutOfMemory;
    record.* = .{
        .pipeline_id = pipeline.loaded.id,
        .sampled = sampled,
        .uniforms = uniforms,
        .resources = undefined,
    };
    record.resources = .{
        .sampled = record.sampled[0..sampled_count],
        .uniforms = record.uniforms[0..uniform_count],
    };
    const id = state.putRenderObject(.{ .bindings = record }) catch unreachable;
    return .{ .id = id, .backend = .cpu, .pipeline = pipeline.loaded.id };
}

fn render(ptr: *anyopaque, request: backend.RenderRequest) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    try runPass(state, request.pass);
}

fn recordRenderBundle(ptr: *anyopaque, pass: backend.RenderPass) backend.BackendError!backend.RenderBundle {
    const state: *State = @ptrCast(@alignCast(ptr));
    _ = try passTargets(state, pass);
    var range_count: usize = 0;
    var push_bytes: usize = 0;
    for (pass.draws) |draw| {
        var resolved: Resolved = undefined;
        try resolveDraw(state, pass, draw, &resolved);
        range_count += draw.vertex_buffers.len;
        push_bytes += draw.push_constants.len;
    }
    try state.ensureRenderObjectCapacity();
    const draws = state.allocator.dupe(backend.RenderDraw, pass.draws) catch return error.OutOfMemory;
    errdefer state.allocator.free(draws);
    const ranges = state.allocator.alloc(backend.RenderBufferRange, range_count) catch return error.OutOfMemory;
    errdefer state.allocator.free(ranges);
    const push_constants = state.allocator.alloc(u8, push_bytes) catch return error.OutOfMemory;
    errdefer state.allocator.free(push_constants);
    var next: usize = 0;
    var next_push: usize = 0;
    for (draws) |*draw| {
        const copy = ranges[next..][0..draw.vertex_buffers.len];
        @memcpy(copy, draw.vertex_buffers);
        draw.vertex_buffers = copy;
        next += copy.len;
        const push_copy = push_constants[next_push..][0..draw.push_constants.len];
        @memcpy(push_copy, draw.push_constants);
        draw.push_constants = push_copy;
        next_push += push_copy.len;
    }
    const record = state.allocator.create(BundleRecord) catch return error.OutOfMemory;
    record.* = .{ .pass = pass, .draws = draws, .ranges = ranges, .push_constants = push_constants };
    record.pass.draws = draws;
    record.pass.diagnostic_id = null;
    const id = state.putRenderObject(.{ .bundle = record }) catch unreachable;
    return .{ .id = id, .backend = .cpu, .draw_count = @intCast(draws.len) };
}

fn submitRenderBundle(ptr: *anyopaque, request: backend.RenderBundleSubmit) backend.BackendError!void {
    const state: *State = @ptrCast(@alignCast(ptr));
    const bundle = try getBundle(state, request.bundle.id);
    try runPass(state, bundle.pass);
}

const Targets = struct {
    color: *TextureRecord,
    depth: ?*TextureRecord,
};

fn passTargets(state: *State, pass: backend.RenderPass) backend.BackendError!Targets {
    const color = try getTexture(state, pass.color.view.texture);
    if (!color.handle.usage.color_attachment or color.texture.format != pass.color.view.format) return error.InvalidTexture;
    const attachment = pass.depth orelse return .{ .color = color, .depth = null };
    const depth = try getTexture(state, attachment.view.texture);
    if (!depth.handle.usage.depth_attachment or depth.texture.format != attachment.view.format) return error.InvalidTexture;
    if (depth.texture.width != color.texture.width or depth.texture.height != color.texture.height) return error.RenderArgumentMismatch;
    return .{ .color = color, .depth = depth };
}

fn runPass(state: *State, pass: backend.RenderPass) backend.BackendError!void {
    const targets = try passTargets(state, pass);
    for (pass.draws) |draw| {
        var resolved: Resolved = undefined;
        try resolveDraw(state, pass, draw, &resolved);
    }
    switch (pass.color.load) {
        .load => {},
        .clear => |color| raster.clearColor(&targets.color.texture, color),
    }
    if (pass.depth) |attachment| switch (attachment.load) {
        .load => {},
        .clear => |value| raster.clearDepth(&targets.depth.?.texture, value),
    };
    const raster_pass = raster.Pass{
        .color = &targets.color.texture,
        .depth = if (targets.depth) |target| &target.texture else null,
        .viewport = pass.viewport,
        .scissor = pass.scissor,
    };
    for (pass.draws) |draw| {
        var resolved: Resolved = undefined;
        resolveDraw(state, pass, draw, &resolved) catch unreachable;
        raster.draw(raster_pass, &resolved.draw, &state.frame, &state.counters);
    }
}

const no_resources = raster.Resources{};

const Resolved = struct {
    draw: raster.Draw,
    buffers: [raster.max_vertex_buffers][]const u8,
};

fn resolveDraw(state: *State, pass: backend.RenderPass, draw: backend.RenderDraw, out: *Resolved) backend.BackendError!void {
    const pipeline = try getPipeline(state, draw.pipeline.id);
    if (pipeline.loaded.target_format != pass.color.view.format) return error.RenderArgumentMismatch;
    if ((pipeline.loaded.depth != null) != (pass.depth != null)) return error.RenderArgumentMismatch;
    const layouts = pipeline.pipeline.layouts;
    if (draw.vertex_buffers.len != layouts.len) return error.RenderArgumentMismatch;
    const resources: *const raster.Resources = if (draw.bindings) |bindings| blk: {
        const record = try getBindings(state, bindings.id);
        if (record.pipeline_id != pipeline.loaded.id) return error.RenderArgumentMismatch;
        break :blk &record.resources;
    } else if (pipeline.loaded.binding_count != 0) return error.RenderArgumentMismatch else &no_resources;

    if (draw.push_constants.len != pipeline.loaded.push_constant_bytes) return error.RenderArgumentMismatch;
    const range = draw.range;
    const indexed = range.index_format != .none;
    for (draw.vertex_buffers, layouts, out.buffers[0..layouts.len]) |buffer_range, layout, *bytes| {
        bytes.* = try bufferFrom(state, buffer_range);
        const elements: u64 = if (layout.per_instance)
            @as(u64, range.first_instance) + range.instance_count
        else if (indexed)
            0
        else
            @as(u64, range.first_vertex) + range.vertex_count;
        const needed = std.math.mul(u64, elements, layout.stride) catch return error.RenderArgumentMismatch;
        if (needed > bytes.len) return error.RenderArgumentMismatch;
    }
    const indices: raster.Indices = if (!indexed) blk: {
        if (draw.index_buffer != null) return error.RenderArgumentMismatch;
        break :blk .none;
    } else blk: {
        const buffer_range = draw.index_buffer orelse return error.RenderArgumentMismatch;
        const index_bytes: u64 = if (range.index_format == .u16) 2 else 4;
        if (buffer_range.offset % index_bytes != 0) return error.RenderArgumentMismatch;
        const bytes = try bufferFrom(state, buffer_range);
        if ((@as(u64, range.first_index) + range.index_count) * index_bytes > bytes.len) return error.RenderArgumentMismatch;
        break :blk if (range.index_format == .u16) .{ .u16 = bytes } else .{ .u32 = bytes };
    };
    out.draw = .{
        .pipeline = &pipeline.pipeline,
        .resources = resources,
        .vertex_buffers = out.buffers[0..layouts.len],
        .indices = indices,
        .range = range,
        .push_constants = draw.push_constants,
    };
}

fn bufferFrom(state: *State, range: backend.RenderBufferRange) backend.BackendError![]const u8 {
    const record = state.buffers.getConstPtr(range.buffer.id) orelse return error.InvalidBuffer;
    if (range.offset >= record.byte_size) return error.RenderArgumentMismatch;
    return record.bytes[@intCast(range.offset)..record.byte_size];
}

fn scalarArgumentBits(argument: gpu_abi.ScalarArgument) backend.BackendError!i64 {
    return switch (argument) {
        .i32 => |value| value,
        .u32 => |value| @intCast(value),
        .i64 => |value| value,
        .u64 => |value| @bitCast(value),
        .f32 => |value| @intCast(@as(u32, @bitCast(value))),
        .f64 => |value| @bitCast(@as(u64, @bitCast(value))),
    };
}

fn bufferValueForKernel(
    typed_signature: bool,
    signature: *const LoadArtifact.Signature,
    position: usize,
    address: usize,
) backend.BackendError!choir_load.Value {
    if (typed_signature) {
        if (signature.parameters()[position] != .memref) return error.LaunchArgumentMismatch;
        return .{ .memref = address };
    }
    return .{ .i64 = @bitCast(address) };
}

fn scalarValueForKernel(
    typed_signature: bool,
    signature: *const LoadArtifact.Signature,
    position: usize,
    argument: gpu_abi.ScalarArgument,
) backend.BackendError!choir_load.Value {
    if (!typed_signature) return .{ .i64 = try scalarArgumentBits(argument) };
    return scalarValueForType(signature.parameters()[position], argument);
}

fn scalarValueForType(
    expected: LoadArtifact.ValueType,
    argument: gpu_abi.ScalarArgument,
) backend.BackendError!choir_load.Value {
    const scalar_type = switch (expected) {
        .scalar => |scalar| scalar,
        else => return error.LaunchArgumentMismatch,
    };
    return switch (argument) {
        .i32 => |value| switch (scalar_type) {
            .i32 => .{ .i32 = value },
            else => error.LaunchArgumentMismatch,
        },
        .u32 => |value| switch (scalar_type) {
            .u32 => .{ .u32 = value },
            .index => .{ .index = value },
            else => error.LaunchArgumentMismatch,
        },
        .i64 => |value| switch (scalar_type) {
            .i64 => .{ .i64 = value },
            else => error.LaunchArgumentMismatch,
        },
        .u64 => |value| switch (scalar_type) {
            .u64 => .{ .u64 = value },
            .index => .{ .index = value },
            else => error.LaunchArgumentMismatch,
        },
        .f32 => |value| switch (scalar_type) {
            .f32 => .{ .f32 = value },
            .i32 => .{ .i32 = @bitCast(value) },
            else => error.LaunchArgumentMismatch,
        },
        .f64 => |value| switch (scalar_type) {
            .f64 => .{ .f64 = value },
            .i64 => .{ .i64 = @bitCast(value) },
            else => error.LaunchArgumentMismatch,
        },
    };
}

fn encodeDirectWord(value: choir_load.Value) u64 {
    return switch (value) {
        .i8 => |v| @bitCast(@as(i64, v)),
        .i16 => |v| @bitCast(@as(i64, v)),
        .i32 => |v| @bitCast(@as(i64, v)),
        .i64 => |v| @bitCast(v),
        .u8 => |v| v,
        .u16 => |v| v,
        .u32 => |v| v,
        .u64 => |v| v,
        .index => |v| v,
        .bool => |v| @intFromBool(v),
        .f32 => |v| @as(u32, @bitCast(v)),
        .f64 => |v| @bitCast(v),
        .memref => |v| v,
        .vector => unreachable,
    };
}

fn decodeDirectWord(expected: LoadArtifact.ValueType, word: u64) backend.BackendError!choir_load.Value {
    return switch (expected) {
        .memref => .{ .memref = @intCast(word) },
        .vector => error.LaunchArgumentMismatch,
        .scalar => |scalar| switch (scalar) {
            .i8 => .{ .i8 = @bitCast(@as(u8, @truncate(word))) },
            .i16 => .{ .i16 = @bitCast(@as(u16, @truncate(word))) },
            .i32 => .{ .i32 = @bitCast(@as(u32, @truncate(word))) },
            .i64 => .{ .i64 = @bitCast(word) },
            .u8 => .{ .u8 = @truncate(word) },
            .u16 => .{ .u16 = @truncate(word) },
            .u32 => .{ .u32 = @truncate(word) },
            .u64 => .{ .u64 = word },
            .index => .{ .index = word },
            .bool => .{ .bool = @as(u8, @truncate(word)) != 0 },
            .f32 => .{ .f32 = @bitCast(@as(u32, @truncate(word))) },
            .f64 => .{ .f64 = @bitCast(word) },
        },
    };
}

fn mapCallError(err: choir_load.CallError) backend.BackendError {
    return switch (err) {
        error.InvalidHandle, error.FunctionNotFound => error.InvalidArtifact,
        error.SignatureMismatch => error.LaunchArgumentMismatch,
        error.EntryUnsupported => error.LaunchFailed,
    };
}

fn shapeArgumentInt(value: choir_load.Value) ?i64 {
    return switch (value) {
        .i32 => |v| v,
        .u32 => |v| @intCast(v),
        .i64 => |v| v,
        .u64 => |v| std.math.cast(i64, v),
        .index => |v| std.math.cast(i64, v),
        else => null,
    };
}

fn replaceShapeArgument(existing: choir_load.Value, bound: i64) ?choir_load.Value {
    return switch (existing) {
        .i32 => .{ .i32 = std.math.cast(i32, bound) orelse return null },
        .u32 => .{ .u32 = std.math.cast(u32, bound) orelse return null },
        .i64 => .{ .i64 = bound },
        .u64 => .{ .u64 = std.math.cast(u64, bound) orelse return null },
        .index => .{ .index = std.math.cast(u64, bound) orelse return null },
        else => null,
    };
}

const prepared_call_vtable: backend.PreparedCallVTable = .{
    .launch = preparedCallLaunch,
    .bind_scalars = preparedCallBindScalars,
    .set_parallel_host_loop = preparedCallSetParallelHostLoop,
};

fn preparedCallLaunch(ptr: *anyopaque) backend.BackendError!void {
    const self: *PreparedCall = @ptrCast(@alignCast(ptr));
    return self.launch();
}

fn preparedCallBindScalars(
    ptr: *anyopaque,
    offset: usize,
    values: []const gpu_abi.ScalarArgument,
) backend.BackendError!void {
    const self: *PreparedCall = @ptrCast(@alignCast(ptr));
    return self.bindScalars(offset, values);
}

fn preparedCallSetParallelHostLoop(ptr: *anyopaque, enabled: bool) void {
    const self: *PreparedCall = @ptrCast(@alignCast(ptr));
    self.parallel_host_loop = enabled;
}

fn prepareCallSlot(
    ptr: *anyopaque,
    loaded: backend.LoadedArtifact,
    buffers: []const backend.BufferBinding,
    scalars: []const gpu_abi.ScalarArgument,
    order: ?[]const backend.PhysicalArgument,
    out: *backend.PreparedCallSlot,
) backend.BackendError!bool {
    comptime std.debug.assert(@sizeOf(PreparedCall) <= backend.contract.prepared_call_storage_bytes);
    comptime std.debug.assert(@alignOf(PreparedCall) <= backend.contract.prepared_call_storage_align);
    const state: *State = @ptrCast(@alignCast(ptr));
    const prepared = (try prepareCall(state.handle(), loaded, buffers, scalars, order)) orelse return false;
    const dst: *PreparedCall = @ptrCast(@alignCast(&out.storage));
    dst.* = prepared;
    out.vtable = &prepared_call_vtable;
    return true;
}

const vtable = backend.BackendVTable{
    .direct_adapter = directAdapter,
    .physical_argument_order = true,
    .prepare_call = prepareCallSlot,
    .query_capabilities = queryCapabilities,
    .create_artifact = createArtifact,
    .load_artifact = loadArtifact,
    .query_body_resources = queryBodyResources,
    .reserve_artifact_loads = reserveArtifactLoads,
    .artifact_body_load_refusal = artifactBodyLoadRefusal,
    .allocate_buffer = allocateBuffer,
    .import_buffer = importBuffer,
    .reserve_buffer_import = reserveBufferImport,
    .rebind_buffer_import = rebindBufferImport,
    .write_buffer = writeBuffer,
    .fill_buffer = fillBuffer,
    .read_buffer = readBuffer,
    .launch = launch,
    .sequence_requirements = sequenceRequirements,
    .record_sequence = recordSequence,
    .submit_sequence = submitSequence,
    .create_render_artifact = createRenderArtifact,
    .load_render_artifact = loadRenderArtifact,
    .allocate_texture = allocateTexture,
    .destroy_texture = destroyTexture,
    .write_texture = writeTexture,
    .read_texture = readTexture,
    .render = render,
    .create_render_bindings = createRenderBindings,
    .record_render_bundle = recordRenderBundle,
    .submit_render_bundle = submitRenderBundle,
    .synchronize = synchronize,
    .destroy_object = destroyObject,
};

pub fn stateThreadLimit(state: *State) usize {
    return state.threadLimit();
}

pub fn stateEnsureWorkerPool(state: *State) ?*WorkerPool {
    return state.ensureWorkerPool();
}
