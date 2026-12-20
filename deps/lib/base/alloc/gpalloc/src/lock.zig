const std = @import("std");
const sys = @import("sys");

pub const spin_limit: usize = 100;

const unlocked: u32 = 0;
const locked: u32 = 1;
const contended: u32 = 2;

pub const Lock = struct {
    state: std.atomic.Value(u32) = .init(unlocked),

    pub fn tryAcquire(lock: *Lock) bool {
        return lock.state.cmpxchgStrong(unlocked, locked, .acquire, .monotonic) == null;
    }

    pub inline fn acquire(lock: *Lock) void {
        if (lock.state.cmpxchgWeak(unlocked, locked, .acquire, .monotonic) == null) return;
        lock.acquireSlow();
    }

    pub inline fn release(lock: *Lock) void {
        if (lock.state.swap(unlocked, .release) == contended) lock.releaseSlow();
    }

    noinline fn acquireSlow(lock: *Lock) void {
        var spins: usize = 0;
        while (spins < spin_limit) : (spins += 1) {
            if (lock.state.load(.monotonic) == unlocked and
                lock.state.cmpxchgWeak(unlocked, locked, .acquire, .monotonic) == null) return;
            std.atomic.spinLoopHint();
        }
        while (lock.state.swap(contended, .acquire) != unlocked) {
            _ = sys.thread.blockUntilDifferent(contended, &lock.state);
        }
    }

    noinline fn releaseSlow(lock: *Lock) void {
        sys.thread.wakeOne(&lock.state);
    }
};

const Contest = struct {
    lock: Lock = .{},
    total: usize = 0,

    const rounds = 20_000;

    fn run(contest: *Contest) void {
        for (0..rounds) |_| {
            contest.lock.acquire();
            defer contest.lock.release();
            const seen = contest.total;
            std.atomic.spinLoopHint();
            contest.total = seen + 1;
        }
    }
};
