const std = @import("std");
const builtin = @import("builtin");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

pub const max_workers: usize = 64;
pub const retained_scratch_cap: usize = 2 << 20;
pub const threads_supported = builtin.os.tag != .freestanding and builtin.os.tag != .wasi and !builtin.single_threaded;

pub fn threadsSupported() bool {
    return threads_supported;
}

pub fn parallelism() usize {
    if (comptime !threads_supported) return 1;
    return @max(@as(usize, 1), std.Thread.getCpuCount() catch 1);
}

pub fn yield() void {
    if (comptime !threads_supported) return;
    std.Thread.yield() catch {};
}

pub fn nowNanos(io: ?std.Io) i128 {
    if (comptime builtin.os.tag == .freestanding or builtin.os.tag == .wasi) return 0;
    return std.Io.Timestamp.now(io orelse std.Io.Threaded.global_single_threaded.io(), .awake).nanoseconds;
}

pub const Mutex = if (threads_supported) struct {
    raw: std.Io.Mutex = .init,

    pub fn lock(self: *Mutex) void {
        std.Io.Threaded.mutexLockUncancelable(&self.raw);
    }

    pub fn unlock(self: *Mutex) void {
        std.Io.Threaded.mutexUnlock(&self.raw);
    }
} else struct {
    pub fn lock(_: *Mutex) void {}
    pub fn unlock(_: *Mutex) void {}
};

pub const Condition = if (threads_supported) struct {
    raw: std.Io.Condition = .init,

    pub fn wait(self: *Condition, mutex: *Mutex) void {
        self.raw.waitUncancelable(std.Io.Threaded.global_single_threaded.io(), &mutex.raw);
    }

    pub fn signal(self: *Condition) void {
        self.raw.signal(std.Io.Threaded.global_single_threaded.io());
    }

    pub fn broadcast(self: *Condition) void {
        self.raw.broadcast(std.Io.Threaded.global_single_threaded.io());
    }
} else struct {
    pub fn wait(_: *Condition, _: *Mutex) void {}
    pub fn signal(_: *Condition) void {}
    pub fn broadcast(_: *Condition) void {}
};

pub const Semaphore = struct {
    mutex: Mutex = .{},
    cond: Condition = .{},
    permits: usize = 0,

    pub fn post(self: *Semaphore) void {
        self.mutex.lock();
        defer self.mutex.unlock();
        self.permits += 1;
        self.cond.signal();
    }

    pub fn wait(self: *Semaphore) void {
        self.mutex.lock();
        defer self.mutex.unlock();
        while (self.permits == 0) {
            self.cond.wait(&self.mutex);
        }
        self.permits -= 1;
    }
};

const retry_limit = std.math.maxInt(u32);

const Counter64 = if (!threads_supported)
    struct {
        value: u64,

        fn init(value: u64) @This() {
            return .{ .value = value };
        }

        fn take(self: *@This()) ?u64 {
            if (self.value == std.math.maxInt(u64)) return null;
            self.value += 1;
            return self.value;
        }
    }
else if (@bitSizeOf(usize) >= @bitSizeOf(u64))
    struct {
        value: std.atomic.Value(u64),

        fn init(value: u64) @This() {
            return .{ .value = .init(value) };
        }

        fn take(self: *@This()) ?u64 {
            var current = self.value.load(.monotonic);
            var retries: u32 = 0;
            while (current != std.math.maxInt(u64)) : (retries += 1) {
                std.debug.assert(retries < retry_limit);
                const next = current + 1;
                if (self.value.cmpxchgWeak(current, next, .monotonic, .monotonic)) |observed| {
                    current = observed;
                } else return next;
            }
            return null;
        }
    }
else
    struct {
        guard: std.atomic.Value(u32),
        value: u64,

        fn init(value: u64) @This() {
            return .{ .guard = .init(0), .value = value };
        }

        fn take(self: *@This()) ?u64 {
            var retries: u32 = 0;
            while (self.guard.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) : (retries += 1) {
                std.debug.assert(retries < retry_limit);
                std.atomic.spinLoopHint();
            }
            defer self.guard.store(0, .release);
            if (self.value == std.math.maxInt(u64)) return null;
            self.value += 1;
            return self.value;
        }
    };

pub const Sequence64 = struct {
    counter: Counter64,

    pub fn init(value: u64) Sequence64 {
        return .{ .counter = Counter64.init(value) };
    }

    pub fn take(self: *Sequence64) ?u64 {
        return self.counter.take();
    }
};

pub fn defaultJobs() usize {
    if (comptime !threads_supported) return 1;
    return std.math.clamp(parallelism(), 1, max_workers);
}

pub fn resolveJobs(requested: ?usize) usize {
    if (comptime !threads_supported) return 1;
    const wanted = if (requested) |n| (if (n == 0) parallelism() else n) else parallelism();
    return std.math.clamp(wanted, 1, max_workers);
}

pub fn effectiveWorkers(requested: usize, count: usize) usize {
    if (comptime !threads_supported) return 1;
    if (count <= 1 or requested <= 1) return 1;
    return @min(@min(requested, count), max_workers);
}

pub fn isThreadSafe(gpa: Allocator) bool {
    std.debug.assert(@intFromPtr(gpa.vtable) != 0);
    if (comptime !threads_supported or builtin.cpu.arch.isWasm()) return false;
    return gpa.vtable == std.heap.smp_allocator.vtable;
}

pub const WorkerAllocator = struct {
    locked: LockedAllocator,
    thread_safe: bool,

    pub fn init(child: Allocator) WorkerAllocator {
        return .{ .locked = LockedAllocator.init(child), .thread_safe = isThreadSafe(child) };
    }

    pub fn allocator(self: *WorkerAllocator) Allocator {
        return if (self.thread_safe) self.locked.child else self.locked.allocator();
    }
};

pub const LockedAllocator = struct {
    mutex: Mutex = .{},
    child: Allocator,

    pub fn init(child: Allocator) LockedAllocator {
        return .{ .child = child };
    }

    pub fn allocator(self: *LockedAllocator) Allocator {
        return .{
            .ptr = self,
            .vtable = &.{
                .alloc = alloc,
                .resize = resize,
                .remap = remap,
                .free = free,
            },
        };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ret_addr: usize) ?[*]u8 {
        const self: *LockedAllocator = @ptrCast(@alignCast(ctx));
        self.mutex.lock();
        defer self.mutex.unlock();
        return self.child.rawAlloc(len, alignment, ret_addr);
    }

    fn resize(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) bool {
        const self: *LockedAllocator = @ptrCast(@alignCast(ctx));
        self.mutex.lock();
        defer self.mutex.unlock();
        return self.child.rawResize(memory, alignment, new_len, ret_addr);
    }

    fn remap(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
        const self: *LockedAllocator = @ptrCast(@alignCast(ctx));
        self.mutex.lock();
        defer self.mutex.unlock();
        return self.child.rawRemap(memory, alignment, new_len, ret_addr);
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ret_addr: usize) void {
        const self: *LockedAllocator = @ptrCast(@alignCast(ctx));
        self.mutex.lock();
        defer self.mutex.unlock();
        self.child.rawFree(memory, alignment, ret_addr);
    }
};

const Job = struct {
    run_fn: *const fn (*const anyopaque, usize, *std.atomic.Value(usize), usize) void,
    ctx: *const anyopaque,
    cursor: *std.atomic.Value(usize),
    count: usize,
};

const WorkerSlot = struct {
    mutex: Mutex align(std.atomic.cache_line) = .{},
    cond: Condition = .{},
    gen: u64 = 0,
    spawned: bool = false,
};

const Pool = struct {
    run_mutex: Mutex = .{},
    done_mutex: Mutex = .{},
    done_cond: Condition = .{},
    remaining: std.atomic.Value(usize) = std.atomic.Value(usize).init(0),
    job: Job = undefined,
    slots: [max_workers - 1]WorkerSlot = @splat(.{}),
};

const ThreadedPool = if (threads_supported) struct {
    threadlocal var in_pool: bool = false;
    var global: Pool = .{};

    fn workerLoop(pool: *Pool, idx: usize) void {
        in_pool = true;
        const slot = &pool.slots[idx];
        const worker_id = idx + 1;
        var seen_gen: u64 = 0;
        while (true) {
            slot.mutex.lock();
            while (slot.gen == seen_gen) {
                slot.cond.wait(&slot.mutex);
            }
            seen_gen = slot.gen;
            slot.mutex.unlock();

            const job = pool.job;
            job.run_fn(job.ctx, worker_id, job.cursor, job.count);

            if (pool.remaining.fetchSub(1, .acq_rel) == 1) {
                pool.done_mutex.lock();
                pool.done_cond.signal();
                pool.done_mutex.unlock();
            }
        }
    }

    fn dispatch(actual: usize, count: usize, ctx: anytype) void {
        if (in_pool) {
            for (0..count) |i| ctx.work(0, i);
            return;
        }
        const Ctx = @TypeOf(ctx);
        const Runner = struct {
            fn enter(raw_ctx: *const anyopaque, worker: usize, cursor: *std.atomic.Value(usize), total: usize) void {
                const state = @as(*const Ctx, @ptrCast(@alignCast(raw_ctx))).*;
                while (true) {
                    const i = cursor.fetchAdd(1, .monotonic);
                    if (i >= total) break;
                    state.work(worker, i);
                }
            }
        };
        const bound_ctx: Ctx = ctx;
        var next = std.atomic.Value(usize).init(0);
        const helpers = actual - 1;

        global.run_mutex.lock();
        defer global.run_mutex.unlock();

        var dispatched: usize = 0;
        for (0..helpers) |idx| {
            const slot = &global.slots[idx];
            if (!slot.spawned) {
                const handle = std.Thread.spawn(.{}, workerLoop, .{ &global, idx }) catch break;
                handle.detach();
                slot.spawned = true;
            }
            dispatched += 1;
        }
        if (dispatched == 0) {
            in_pool = true;
            defer in_pool = false;
            Runner.enter(@ptrCast(&bound_ctx), 0, &next, count);
            return;
        }

        next.store(1, .monotonic);
        global.job = .{
            .run_fn = Runner.enter,
            .ctx = @ptrCast(&bound_ctx),
            .cursor = &next,
            .count = count,
        };
        global.remaining.store(dispatched, .release);

        for (0..dispatched) |idx| {
            const slot = &global.slots[idx];
            slot.mutex.lock();
            slot.gen += 1;
            slot.cond.signal();
            slot.mutex.unlock();
        }

        {
            in_pool = true;
            defer in_pool = false;
            bound_ctx.work(0, 0);
            Runner.enter(@ptrCast(&bound_ctx), 0, &next, count);
        }

        if (global.remaining.load(.acquire) != 0) {
            global.done_mutex.lock();
            defer global.done_mutex.unlock();
            while (global.remaining.load(.acquire) != 0) {
                global.done_cond.wait(&global.done_mutex);
            }
        }
    }
} else struct {};

pub fn run(workers: usize, count: usize, ctx: anytype) void {
    if (count == 0) return;
    const actual = effectiveWorkers(workers, count);
    if (comptime !threads_supported) {
        for (0..count) |i| ctx.work(0, i);
        return;
    }
    if (actual <= 1) {
        for (0..count) |i| ctx.work(0, i);
        return;
    }
    ThreadedPool.dispatch(actual, count, ctx);
}
