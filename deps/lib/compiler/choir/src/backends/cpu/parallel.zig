const std = @import("std");
const work_parallel = @import("work").parallel;
const mcfg = @import("mcfg");

const Allocator = std.mem.Allocator;

pub const max_workers = work_parallel.max_workers;
pub const retained_scratch_cap = work_parallel.retained_scratch_cap;
pub const defaultJobs = work_parallel.defaultJobs;
pub const resolveJobs = work_parallel.resolveJobs;
pub const effectiveWorkers = work_parallel.effectiveWorkers;
pub const isThreadSafe = work_parallel.isThreadSafe;
pub const Mutex = work_parallel.Mutex;
pub const WorkerAllocator = work_parallel.WorkerAllocator;
pub const LockedAllocator = work_parallel.LockedAllocator;
pub const run = work_parallel.run;

const ThreadedScratchBank = struct {
    var mutex: Mutex = .{};
    var slots: [max_workers]mcfg.Scratch = @splat(
        mcfg.Scratch.init(std.heap.smp_allocator),
    );
    var count: usize = 0;

    fn pop() mcfg.Scratch {
        mutex.lock();
        defer mutex.unlock();
        if (count != 0) {
            count -= 1;
            const s = slots[count];
            slots[count] = mcfg.Scratch.init(std.heap.smp_allocator);
            return s;
        }
        return mcfg.Scratch.init(std.heap.smp_allocator);
    }

    fn push(s: *mcfg.Scratch, limit: usize) void {
        s.resetWithin(limit);
        mutex.lock();
        if (count < max_workers) {
            slots[count] = s.*;
            count += 1;
            mutex.unlock();
            s.* = undefined;
            return;
        }
        mutex.unlock();
        s.deinit();
    }
};

const ScratchBank = if (work_parallel.threads_supported) ThreadedScratchBank else struct {};

pub const PooledScratch = struct {
    scratch: mcfg.Scratch,
    pooled: bool,
    released: bool = false,

    pub fn acquire(gpa: Allocator, la: Allocator) PooledScratch {
        if (comptime work_parallel.threads_supported) {
            if (isThreadSafe(gpa)) {
                return .{ .scratch = ScratchBank.pop(), .pooled = true };
            }
        }
        return .{ .scratch = mcfg.Scratch.init(la), .pooled = false };
    }

    pub fn release(self: *PooledScratch, limit: usize) void {
        if (self.released) return;
        self.released = true;
        if (comptime work_parallel.threads_supported) {
            if (self.pooled) {
                ScratchBank.push(&self.scratch, @min(limit, retained_scratch_cap));
                self.pooled = false;
                return;
            }
        }
        self.scratch.deinit();
    }
};
