const std = @import("std");
const types = @import("types.zig");
const backend = @import("loop.zig");

const thread = @import("../sync/thread.zig");
const Loop = backend.Loop;
const Async = backend.Async;
const Completion = backend.Completion;

pub const Shared = struct {
    loop: Loop,
    wake: Async,
    woken: Completion = .{},
    mutex: thread.Mutex = .{},
    resumed: thread.Condition = .{},
    owner: std.atomic.Value(thread.Id) = .init(0),
    depth: usize = 0,
    waiters: std.atomic.Value(usize) = .init(0),
    stopping: std.atomic.Value(bool) = .init(false),

    pub fn init(self: *Shared, options: types.Options) !void {
        var loop = try Loop.init(options);
        errdefer loop.deinit();
        const wake = try Async.init();
        self.* = .{ .loop = loop, .wake = wake };
        self.wake.wait(&self.loop, &self.woken, Shared, self, rearm);
    }

    pub fn deinit(self: *Shared) void {
        self.loop.disarm(&self.woken);
        self.wake.deinit();
        self.loop.deinit();
        self.* = undefined;
    }

    pub fn serve(self: *Shared) !void {
        const current = thread.currentId();
        while (true) {
            self.mutex.lock();
            while (self.waiters.load(.acquire) != 0) self.resumed.wait(&self.mutex);
            if (self.stopping.load(.acquire)) {
                self.mutex.unlock();
                return;
            }
            self.owner.store(current, .monotonic);
            self.depth = 1;
            const outcome = self.loop.run(.once);
            self.depth = 0;
            self.owner.store(0, .monotonic);
            self.mutex.unlock();
            try outcome;
        }
    }

    pub fn stop(self: *Shared) void {
        self.stopping.store(true, .release);
        self.interrupt();
    }

    pub fn acquire(self: *Shared) *Loop {
        const current = thread.currentId();
        if (self.owner.load(.monotonic) != current) {
            if (!self.mutex.tryLock()) {
                _ = self.waiters.fetchAdd(1, .acq_rel);
                self.interrupt();
                self.mutex.lock();
                _ = self.waiters.fetchSub(1, .acq_rel);
            }
            self.owner.store(current, .monotonic);
        }
        self.depth += 1;
        return &self.loop;
    }

    pub fn release(self: *Shared) void {
        std.debug.assert(self.owner.load(.monotonic) == thread.currentId());
        self.depth -= 1;
        if (self.depth != 0) return;
        self.owner.store(0, .monotonic);
        if (self.waiters.load(.acquire) == 0) self.resumed.signal();
        self.mutex.unlock();
    }

    fn interrupt(self: *Shared) void {
        self.wake.notify() catch @panic("sys.event shared loop cannot be woken");
    }

    fn rearm(
        _: ?*Shared,
        _: *Loop,
        _: *Completion,
        _: Async.WaitError!void,
    ) types.CallbackAction {
        return .rearm;
    }
};

const Probe = struct {
    shared: *Shared,
    fired: thread.Semaphore = .{},
    inner: Completion = .{},
    nested: bool = false,

    fn outer(
        probe: ?*Probe,
        _: *Loop,
        _: *Completion,
        _: backend.Timer.RunError!void,
    ) types.CallbackAction {
        const self = probe.?;
        const loop = self.shared.acquire();
        defer self.shared.release();
        const timer = backend.Timer.init() catch unreachable;
        timer.run(loop, &self.inner, .{ .after = .zero }, Probe, self, innermost) catch unreachable;
        self.nested = true;
        return .disarm;
    }

    fn innermost(
        probe: ?*Probe,
        _: *Loop,
        _: *Completion,
        _: backend.Timer.RunError!void,
    ) types.CallbackAction {
        probe.?.fired.post();
        return .disarm;
    }
};

fn serveForTest(shared: *Shared) void {
    shared.serve() catch @panic("shared loop failed");
}
