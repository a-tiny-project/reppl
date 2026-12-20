const std = @import("std");
const builtin = @import("builtin");
const sys_allocator = @import("../mem/allocator.zig");
const capabilities = @import("../rt/capabilities.zig");
const cgroup = @import("../fs/cgroup.zig");
const environ = @import("../rt/environ.zig");

const linux = std.os.linux;
const native_os = builtin.os.tag;
const posix = std.posix;

pub const required_capabilities = capabilities.host(&.{ .threads, .descriptors, .filesystem });

pub const ThreadSpecificError = error{
    UnsupportedPlatform,
    SystemResources,
};

pub const SpawnError = error{
    UnsupportedPlatform,
    OutOfMemory,
    SystemResources,
};

pub const Placement = struct {
    cpu_id: usize,
    numa_node: usize,
};

pub const PlacementError = error{ UnsupportedPlatform, QueryFailed };
pub const CpuSet = linux.cpu_set_t;
pub const AffinityError = error{ UnsupportedPlatform, QueryFailed, ApplyFailed };

pub const ThreadSpecificDestructor = *const fn (value: *anyopaque) callconv(.c) void;
pub const Id = std.Thread.Id;
pub const ThreadedIo = std.Io.Threaded;
pub const ThreadedIoOptions = std.Io.Threaded.InitOptions;

pub const ThreadSpecificDestructorPolicy = enum {
    unsupported,
    native_spawn_exit,
};

fn threadedIo() std.Io {
    return std.Io.Threaded.global_single_threaded.io();
}

pub fn initThreadedIo(allocator: std.mem.Allocator, options: ThreadedIoOptions) ThreadedIo {
    return ThreadedIo.init(allocator, options);
}

pub fn initProcessThreadedIo(allocator: std.mem.Allocator) ThreadedIo {
    return ThreadedIo.init(allocator, .{
        .environ = environ.processEnviron(),
    });
}

const lone = !capabilities.current.supportsThreads() and capabilities.current.isFreestanding();

pub const Mutex = if (lone) LoneMutex else HostMutex;
pub const Condition = if (lone) LoneCondition else HostCondition;
pub const Semaphore = if (lone) LoneSemaphore else HostSemaphore;

pub const observe = struct {
    pub const Sink = struct {
        context: *anyopaque,
        onSpawnPrepare: ?*const fn (context: *anyopaque) u64 = null,
        onSpawnStart: ?*const fn (context: *anyopaque, inherited: u64) void = null,
        onSpawnExit: ?*const fn (context: *anyopaque) void = null,
        onPreBlock: ?*const fn (context: *anyopaque) void = null,
        onPostBlock: ?*const fn (context: *anyopaque) void = null,
        onProgressNamed: ?*const fn (context: *anyopaque, name: []const u8) void = null,
        onBegin: ?*const fn (context: *anyopaque, name: []const u8) void = null,
        onEnd: ?*const fn (context: *anyopaque, name: []const u8) void = null,
        onSpan: ?*const fn (context: *anyopaque, name: []const u8, duration_ns: u64) void = null,
    };

    pub const Session = struct {
        sink: ?*const Sink = null,
        active: bool = false,

        pub fn deinit(self: *Session) void {
            std.debug.assert(callback_depth == 0);
            std.debug.assert(self.active);
            const address = @intFromPtr(self.sink.?);
            const previous = active_sink.cmpxchgStrong(address, 0, .seq_cst, .seq_cst);
            std.debug.assert(previous == null);
            while (active_operations.load(.seq_cst) != 0) {
                std.atomic.spinLoopHint();
            }
            self.active = false;
            self.sink = null;
        }
    };

    pub const Suppression = struct {
        active: bool = true,

        pub fn deinit(self: *Suppression) void {
            if (!self.active) return;
            std.debug.assert(callback_depth > 0);
            callback_depth -= 1;
            self.active = false;
        }
    };

    var active_sink: std.atomic.Value(usize) = .init(0);
    var active_operations: std.atomic.Value(usize) = .init(0);
    threadlocal var callback_depth: u8 = 0;

    pub fn install(sink: *const Sink) error{AlreadyInstalled}!Session {
        std.debug.assert(callback_depth == 0);
        const address = @intFromPtr(sink);
        std.debug.assert(address != 0);
        if (active_sink.cmpxchgStrong(0, address, .acq_rel, .acquire) != null) {
            return error.AlreadyInstalled;
        }
        return .{ .sink = sink, .active = true };
    }

    pub inline fn suppress() Suppression {
        std.debug.assert(callback_depth < std.math.maxInt(u8));
        callback_depth += 1;
        return .{};
    }

    pub inline fn suppressed() bool {
        return callback_depth != 0;
    }

    pub inline fn isActive() bool {
        return active_sink.load(.monotonic) != 0 and callback_depth == 0;
    }

    pub inline fn progressNamed(name: []const u8) void {
        if (!isActive()) return;
        dispatchProgressNamed(name);
    }

    pub inline fn begin(name: []const u8) void {
        if (!isActive()) return;
        dispatchBegin(name);
    }

    pub inline fn end(name: []const u8) void {
        if (!isActive()) return;
        dispatchEnd(name);
    }

    pub inline fn span(name: []const u8, duration_ns: u64) void {
        if (!isActive()) return;
        dispatchSpan(name, duration_ns);
    }

    inline fn acquire() ?*const Sink {
        if (active_sink.load(.monotonic) == 0) return null;
        if (callback_depth != 0) return null;
        const held = active_operations.fetchAdd(1, .seq_cst);
        std.debug.assert(held < std.math.maxInt(usize));
        const sink_address = active_sink.load(.seq_cst);
        if (sink_address == 0) {
            release();
            return null;
        }
        return @ptrFromInt(sink_address);
    }

    inline fn release() void {
        const held = active_operations.fetchSub(1, .release);
        std.debug.assert(held > 0);
    }

    noinline fn dispatchProgressNamed(name: []const u8) void {
        const sink = acquire() orelse return;
        defer release();
        const cb = sink.onProgressNamed orelse return;
        callback_depth += 1;
        defer callback_depth -= 1;
        cb(sink.context, name);
    }

    noinline fn dispatchBegin(name: []const u8) void {
        const sink = acquire() orelse return;
        defer release();
        const cb = sink.onBegin orelse return;
        callback_depth += 1;
        defer callback_depth -= 1;
        cb(sink.context, name);
    }

    noinline fn dispatchEnd(name: []const u8) void {
        const sink = acquire() orelse return;
        defer release();
        const cb = sink.onEnd orelse return;
        callback_depth += 1;
        defer callback_depth -= 1;
        cb(sink.context, name);
    }

    noinline fn dispatchSpan(name: []const u8, duration_ns: u64) void {
        const sink = acquire() orelse return;
        defer release();
        const cb = sink.onSpan orelse return;
        callback_depth += 1;
        defer callback_depth -= 1;
        cb(sink.context, name, duration_ns);
    }

    fn spawnPrepare() u64 {
        const sink = acquire() orelse return 0;
        defer release();
        const cb = sink.onSpawnPrepare orelse return 0;
        callback_depth += 1;
        defer callback_depth -= 1;
        return cb(sink.context);
    }

    fn spawnStart(inherited: u64) void {
        const sink = acquire() orelse return;
        defer release();
        const cb = sink.onSpawnStart orelse return;
        callback_depth += 1;
        defer callback_depth -= 1;
        cb(sink.context, inherited);
    }

    fn spawnExit() void {
        const sink = acquire() orelse return;
        defer release();
        const cb = sink.onSpawnExit orelse return;
        callback_depth += 1;
        defer callback_depth -= 1;
        cb(sink.context);
    }

    fn preBlock() void {
        const sink = acquire() orelse return;
        defer release();
        const cb = sink.onPreBlock orelse return;
        callback_depth += 1;
        defer callback_depth -= 1;
        cb(sink.context);
    }

    fn postBlock() void {
        const sink = acquire() orelse return;
        defer release();
        const cb = sink.onPostBlock orelse return;
        callback_depth += 1;
        defer callback_depth -= 1;
        cb(sink.context);
    }
};

const HostMutex = struct {
    raw: std.Io.Mutex = .init,

    pub fn tryLock(self: *HostMutex) bool {
        return self.raw.tryLock();
    }

    pub fn lock(self: *HostMutex) void {
        if (!observe.isActive()) {
            std.Io.Threaded.mutexLockUncancelable(&self.raw);
            return;
        }
        if (self.raw.tryLock()) return;
        observe.preBlock();
        defer observe.postBlock();
        std.Io.Threaded.mutexLockUncancelable(&self.raw);
    }

    pub fn unlock(self: *HostMutex) void {
        std.Io.Threaded.mutexUnlock(&self.raw);
    }
};

const HostCondition = struct {
    raw: std.Io.Condition = .init,

    pub fn wait(self: *HostCondition, mutex: *HostMutex) void {
        if (!observe.isActive()) {
            self.raw.waitUncancelable(threadedIo(), &mutex.raw);
            return;
        }
        observe.preBlock();
        defer observe.postBlock();
        self.raw.waitUncancelable(threadedIo(), &mutex.raw);
    }

    pub fn signal(self: *HostCondition) void {
        self.raw.signal(threadedIo());
    }

    pub fn broadcast(self: *HostCondition) void {
        self.raw.broadcast(threadedIo());
    }
};

const HostSemaphore = struct {
    raw: std.Io.Semaphore = .{},

    pub fn post(self: *HostSemaphore) void {
        self.raw.post(threadedIo());
    }

    pub fn wait(self: *HostSemaphore) void {
        if (!observe.isActive()) {
            self.raw.waitUncancelable(threadedIo());
            return;
        }
        observe.preBlock();
        defer observe.postBlock();
        self.raw.waitUncancelable(threadedIo());
    }
};

pub const LoneMutex = struct {
    held: bool = false,

    pub fn tryLock(self: *LoneMutex) bool {
        if (self.held) return false;
        self.held = true;
        return true;
    }

    pub fn lock(self: *LoneMutex) void {
        if (!self.tryLock()) @panic("sys.thread: the only thread waits for a mutex it holds");
    }

    pub fn unlock(self: *LoneMutex) void {
        std.debug.assert(self.held);
        self.held = false;
    }
};

pub const LoneCondition = struct {
    pub fn wait(_: *LoneCondition, _: *LoneMutex) void {
        @panic("sys.thread: the only thread waits for a condition nothing can signal");
    }

    pub fn signal(_: *LoneCondition) void {}

    pub fn broadcast(_: *LoneCondition) void {}
};

pub const LoneSemaphore = struct {
    permits: usize = 0,

    pub fn post(self: *LoneSemaphore) void {
        self.permits += 1;
    }

    pub fn wait(self: *LoneSemaphore) void {
        if (self.permits == 0) @panic("sys.thread: the only thread waits for a permit nothing can post");
        self.permits -= 1;
    }
};

pub const ThreadSpecificKey = struct {
    index: usize = invalid_thread_specific_key,
};

const invalid_thread_specific_key = std.math.maxInt(usize);
const native_thread_specific_destructor_iterations = 4;

const NativeThreadSpecificRegistry = struct {
    mutex: std.atomic.Mutex = .unlocked,
    destructors: std.ArrayList(ThreadSpecificDestructor) = .empty,

    fn createKey(self: *NativeThreadSpecificRegistry, allocator: std.mem.Allocator, callback: ThreadSpecificDestructor) ThreadSpecificError!ThreadSpecificKey {
        self.lock();
        defer self.mutex.unlock();
        const index = self.destructors.items.len;
        if (index == invalid_thread_specific_key) return error.SystemResources;
        self.destructors.append(allocator, callback) catch return error.SystemResources;
        return .{ .index = index };
    }

    fn destructor(self: *NativeThreadSpecificRegistry, key_index: usize) ?ThreadSpecificDestructor {
        self.lock();
        defer self.mutex.unlock();
        if (key_index >= self.destructors.items.len) return null;
        return self.destructors.items[key_index];
    }

    fn lock(self: *NativeThreadSpecificRegistry) void {
        while (!self.mutex.tryLock()) std.atomic.spinLoopHint();
    }
};

const NativeThreadSpecificValues = struct {
    values: std.ArrayList(?*anyopaque) = .empty,

    fn set(self: *NativeThreadSpecificValues, allocator: std.mem.Allocator, key: ThreadSpecificKey, value: ?*anyopaque) bool {
        if (key.index == invalid_thread_specific_key) return false;
        if (value == null and key.index >= self.values.items.len) return true;
        while (self.values.items.len <= key.index) {
            self.values.append(allocator, null) catch return false;
        }
        self.values.items[key.index] = value;
        return true;
    }

    fn get(self: *NativeThreadSpecificValues, key: ThreadSpecificKey) ?*anyopaque {
        if (key.index == invalid_thread_specific_key or key.index >= self.values.items.len) return null;
        return self.values.items[key.index];
    }

    fn runDestructors(self: *NativeThreadSpecificValues, allocator: std.mem.Allocator) void {
        defer {
            self.values.deinit(allocator);
            self.* = .{};
        }

        var iteration: usize = 0;
        while (iteration < native_thread_specific_destructor_iterations) : (iteration += 1) {
            var called = false;
            var index: usize = 0;
            while (index < self.values.items.len) : (index += 1) {
                const value = self.values.items[index] orelse continue;
                const destructor = native_thread_specific_registry.destructor(index) orelse continue;
                self.values.items[index] = null;
                called = true;
                destructor(value);
            }
            if (!called) break;
        }
    }
};

var native_thread_specific_registry: NativeThreadSpecificRegistry = .{};
threadlocal var native_thread_specific_values: NativeThreadSpecificValues = .{};

pub const JoinHandle = struct {
    raw: std.Thread,

    pub fn join(self: JoinHandle) void {
        if (comptime !threadsSupported()) unreachable;
        self.raw.join();
    }

    pub fn detach(self: JoinHandle) void {
        if (comptime !threadsSupported()) unreachable;
        self.raw.detach();
    }

    pub fn setName(
        self: JoinHandle,
        name: []const u8,
    ) std.Thread.SetNameError!void {
        try self.raw.setName(std.Options.debug_io, name);
    }
};

pub fn blockUntilDifferent(
    previous: u32,
    current: *const std.atomic.Value(u32),
) u32 {
    while (true) {
        const next = current.load(.acquire);
        if (next != previous) return next;
        if (comptime lone) @panic("sys.thread: the only thread waits for a value nothing can change");
        if (observe.isActive()) {
            observe.preBlock();
            defer observe.postBlock();
            std.Io.futexWaitUncancelable(threadedIo(), u32, &current.raw, previous);
        } else {
            std.Io.futexWaitUncancelable(threadedIo(), u32, &current.raw, previous);
        }
    }
}

pub fn wakeAll(current: *std.atomic.Value(u32)) void {
    if (comptime lone) return;
    std.Io.futexWake(threadedIo(), u32, &current.raw, std.math.maxInt(u32));
}

pub fn wakeOne(current: *std.atomic.Value(u32)) void {
    if (comptime lone) return;
    std.Io.futexWake(threadedIo(), u32, &current.raw, 1);
}

pub fn threadsSupported() bool {
    return comptime capabilities.current.supportsThreads();
}

pub fn spawn(comptime func: anytype, args: anytype) SpawnError!JoinHandle {
    return spawnWithStack(std.Thread.SpawnConfig.default_stack_size, func, args);
}

pub fn spawnWithStack(
    stack_bytes: usize,
    comptime func: anytype,
    args: anytype,
) SpawnError!JoinHandle {
    if (comptime !threadsSupported()) return error.UnsupportedPlatform;
    if (comptime native_os == .linux and !builtin.link_libc) {
        if (linux.tls.area_desc.alignment == 0) return error.UnsupportedPlatform;
    }
    const observe_child = !observe.suppressed();
    const inherited = if (observe_child) observe.spawnPrepare() else 0;
    const Runner = struct {
        fn run(captured_args: @TypeOf(args), should_observe: bool, inherited_token: u64) void {
            if (should_observe) observe.spawnStart(inherited_token);
            defer if (should_observe) observe.spawnExit();
            defer runNativeThreadSpecificDestructors();
            _ = @call(.auto, func, captured_args);
        }
    };
    const config: std.Thread.SpawnConfig = .{ .stack_size = stack_bytes };
    return .{ .raw = std.Thread.spawn(config, Runner.run, .{ args, observe_child, inherited }) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.SystemResources,
    } };
}

pub fn yield() void {
    if (comptime !threadsSupported()) return;
    std.Thread.yield() catch {};
}

pub fn cpuCount() usize {
    if (comptime !threadsSupported()) return 1;
    return std.Thread.getCpuCount() catch 1;
}

pub fn parallelism() usize {
    const affinity = cpuCount();
    if (comptime native_os != .linux or !threadsSupported()) return affinity;
    const limit = (cgroup.cpuLimit() catch null) orelse return affinity;
    std.debug.assert(limit >= 1);
    const workers = @min(affinity, std.math.cast(usize, limit) orelse affinity);
    std.debug.assert(workers >= 1);
    std.debug.assert(workers <= affinity);
    return workers;
}

pub fn currentId() Id {
    if (comptime !threadsSupported()) return 0;
    return std.Thread.getCurrentId();
}

pub fn currentPlacement() PlacementError!Placement {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    var cpu_id: usize = 0;
    var numa_node: usize = 0;
    return switch (linux.errno(linux.getcpu(&cpu_id, &numa_node))) {
        .SUCCESS => .{ .cpu_id = cpu_id, .numa_node = numa_node },
        .NOSYS => error.UnsupportedPlatform,
        else => error.QueryFailed,
    };
}

pub fn currentAffinity() AffinityError!CpuSet {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    return posix.sched_getaffinity(0) catch return error.QueryFailed;
}

pub fn setCurrentAffinity(set: *const CpuSet) AffinityError!void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    linux.sched_setaffinity(0, set) catch return error.ApplyFailed;
}

pub fn currentFsBase() ?usize {
    if (comptime native_os != .linux or builtin.cpu.arch != .x86_64) return null;
    var base: usize = 0;
    const arch_get_fs: usize = 0x1003;
    const rc = linux.syscall2(.arch_prctl, arch_get_fs, @intFromPtr(&base));
    if (linux.errno(rc) != .SUCCESS) return null;
    std.debug.assert(base != 0);
    return base;
}

pub fn threadSpecificDestructorPolicy() ThreadSpecificDestructorPolicy {
    if (comptime threadsSupported()) return .native_spawn_exit;
    return .unsupported;
}

pub fn threadSpecificDestructorsSupported() bool {
    return threadSpecificDestructorPolicy() != .unsupported;
}

pub fn createThreadSpecificKey(destructor: ThreadSpecificDestructor) ThreadSpecificError!ThreadSpecificKey {
    if (comptime !threadSpecificDestructorsSupported()) return error.UnsupportedPlatform;
    return native_thread_specific_registry.createKey(sys_allocator.processAllocator(), destructor);
}

pub fn setThreadSpecificValue(key: ThreadSpecificKey, value: ?*anyopaque) bool {
    if (comptime !threadSpecificDestructorsSupported()) return false;
    return native_thread_specific_values.set(sys_allocator.processAllocator(), key, value);
}

pub fn getThreadSpecificValue(key: ThreadSpecificKey) ?*anyopaque {
    if (comptime !threadSpecificDestructorsSupported()) return null;
    return native_thread_specific_values.get(key);
}

fn runNativeThreadSpecificDestructors() void {
    if (comptime !threadSpecificDestructorsSupported()) return;
    native_thread_specific_values.runDestructors(sys_allocator.processAllocator());
}

const FutexProbe = struct {
    current: *std.atomic.Value(u32),
    ready: *std.atomic.Value(bool),
    observed: *u32,

    fn wait(self: FutexProbe) void {
        self.ready.store(true, .release);
        self.observed.* = blockUntilDifferent(7, self.current);
    }
};

const ThreadSpecificProbe = struct {
    fn destroy(value: *anyopaque) callconv(.c) void {
        const counter: *std.atomic.Value(usize) = @ptrCast(@alignCast(value));
        _ = counter.fetchAdd(1, .monotonic);
    }

    fn setValue(key: ThreadSpecificKey, counter: *std.atomic.Value(usize)) void {
        if (!setThreadSpecificValue(key, counter)) @panic("thread specific set failed");
    }

    fn isolate(key: ThreadSpecificKey, expected_missing: *bool, value: *usize, result: *usize) void {
        expected_missing.* = getThreadSpecificValue(key) == null;
        if (!setThreadSpecificValue(key, value)) @panic("thread specific set failed");
        result.* = @intFromPtr(getThreadSpecificValue(key) orelse return);
    }
};
