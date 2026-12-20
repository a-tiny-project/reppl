const std = @import("std");
const builtin = @import("builtin");
const Order = std.builtin.AtomicOrder;

const Storage = if (builtin.single_threaded) Plain else if (@bitSizeOf(usize) >= 64) Wide else Locked;

pub const Cell64 = Cell(Storage);

fn Cell(comptime Backend: type) type {
    return struct {
        storage: Backend,

        const Self = @This();

        pub fn init(value: u64) Self {
            return .{ .storage = Backend.init(value) };
        }

        pub fn load(self: *Self, comptime order: Order) u64 {
            comptime switch (order) {
                .unordered, .monotonic, .acquire, .seq_cst => {},
                else => @compileError("Invalid Cell64 load ordering"),
            };
            return self.storage.load(order);
        }

        pub fn store(self: *Self, value: u64, comptime order: Order) void {
            comptime switch (order) {
                .unordered, .monotonic, .release, .seq_cst => {},
                else => @compileError("Invalid Cell64 store ordering"),
            };
            self.storage.store(value, order);
        }

        pub fn cmpxchgStrong(self: *Self, expected: u64, desired: u64, comptime success: Order, comptime failure: Order) ?u64 {
            comptime {
                if (success == .unordered or failure == .unordered or failure == .release or failure == .acq_rel)
                    @compileError("Invalid Cell64 compare exchange ordering");
                if (failure == .seq_cst and success != .seq_cst)
                    @compileError("Cell64 failure ordering exceeds success ordering");
                if (failure == .acquire and success != .acquire and success != .acq_rel and success != .seq_cst)
                    @compileError("Cell64 failure ordering exceeds success ordering");
            }
            return self.storage.cmpxchgStrong(expected, desired, success, failure);
        }
    };
}

const Plain = struct {
    value: u64,

    fn init(value: u64) Plain {
        return .{ .value = value };
    }

    fn load(self: *Plain, comptime _: Order) u64 {
        return self.value;
    }

    fn store(self: *Plain, value: u64, comptime _: Order) void {
        self.value = value;
    }

    fn cmpxchgStrong(self: *Plain, expected: u64, desired: u64, comptime _: Order, comptime _: Order) ?u64 {
        if (self.value != expected) return self.value;
        self.value = desired;
        return null;
    }
};

const Wide = struct {
    value: std.atomic.Value(u64),

    fn init(value: u64) Wide {
        return .{ .value = .init(value) };
    }

    fn load(self: *Wide, comptime order: Order) u64 {
        return self.value.load(order);
    }

    fn store(self: *Wide, value: u64, comptime order: Order) void {
        self.value.store(value, order);
    }

    fn cmpxchgStrong(self: *Wide, expected: u64, desired: u64, comptime success: Order, comptime failure: Order) ?u64 {
        return self.value.cmpxchgStrong(expected, desired, success, failure);
    }
};

const Locked = struct {
    guard: std.atomic.Value(u32),
    value: u64,

    fn init(value: u64) Locked {
        return .{ .guard = .init(0), .value = value };
    }

    fn load(self: *Locked, comptime _: Order) u64 {
        self.acquire();
        defer self.release();
        return self.value;
    }

    fn store(self: *Locked, value: u64, comptime _: Order) void {
        self.acquire();
        defer self.release();
        self.value = value;
    }

    fn cmpxchgStrong(self: *Locked, expected: u64, desired: u64, comptime _: Order, comptime _: Order) ?u64 {
        self.acquire();
        defer self.release();
        if (self.value != expected) return self.value;
        self.value = desired;
        return null;
    }

    fn acquire(self: *Locked) void {
        var retries: u32 = 0;
        while (self.guard.cmpxchgWeak(0, 1, .seq_cst, .seq_cst) != null) : (retries += 1) {
            std.debug.assert(retries < std.math.maxInt(u32));
            std.atomic.spinLoopHint();
        }
    }

    fn release(self: *Locked) void {
        self.guard.store(0, .seq_cst);
    }
};

fn expectCell(comptime Backend: type) !void {
    var cell = Cell(Backend).init(0xfedcba9876543210);
    try std.testing.expectEqual(@as(u64, 0xfedcba9876543210), cell.load(.monotonic));
    try std.testing.expectEqual(@as(?u64, 0xfedcba9876543210), cell.cmpxchgStrong(0, 1, .acquire, .monotonic));
    try std.testing.expectEqual(@as(?u64, null), cell.cmpxchgStrong(0xfedcba9876543210, 0x8000000000000001, .release, .monotonic));
    try std.testing.expectEqual(@as(u64, 0x8000000000000001), cell.load(.acquire));
    cell.store(std.math.maxInt(u64), .seq_cst);
    try std.testing.expectEqual(@as(?u64, null), cell.cmpxchgStrong(std.math.maxInt(u64), 0, .seq_cst, .seq_cst));
    try std.testing.expectEqual(@as(u64, 0), cell.load(.seq_cst));
}

fn increment(cell: anytype) void {
    for (0..64) |_| {
        var observed = cell.load(.seq_cst);
        while (cell.cmpxchgStrong(observed, observed + 1, .seq_cst, .seq_cst)) |current| observed = current;
    }
}

fn expectContention(comptime Backend: type) !void {
    if (builtin.single_threaded) return error.SkipZigTest;
    var cell = Cell(Backend).init(1 << 40);
    var workers: [8]std.Thread = undefined;
    for (&workers) |*worker| worker.* = try std.Thread.spawn(.{}, increment, .{&cell});
    for (workers) |worker| worker.join();
    try std.testing.expectEqual(@as(u64, (1 << 40) + 8 * 64), cell.load(.seq_cst));
}
