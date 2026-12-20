const std = @import("std");
const adapter = @import("allocator.zig");
const protocol = @import("protocol.zig");

pub fn Allocator(comptime options: std.heap.DebugAllocatorConfig) type {
    return if (protocol.enabled) Observed(options) else Unobserved(options);
}

fn Unobserved(comptime options: std.heap.DebugAllocatorConfig) type {
    return struct {
        inner: std.heap.DebugAllocator(options),

        const Self = @This();

        pub fn init(backing: std.mem.Allocator) Self {
            return .{ .inner = .{ .backing_allocator = backing } };
        }

        pub fn allocator(self: *Self) std.mem.Allocator {
            return self.inner.allocator();
        }

        pub fn deinit(self: *Self) std.heap.Check {
            return self.inner.deinit();
        }
    };
}

fn Observed(comptime options: std.heap.DebugAllocatorConfig) type {
    return struct {
        inner: std.heap.DebugAllocator(options),
        observed: adapter.ObservedAllocator = undefined,
        producer_id: u64,

        const Self = @This();

        pub fn init(backing: std.mem.Allocator) Self {
            return .{
                .inner = .{ .backing_allocator = backing },
                .producer_id = protocol.producerId(),
            };
        }

        pub fn allocator(self: *Self) std.mem.Allocator {
            self.observed = adapter.ObservedAllocator.init(
                self.inner.allocator(),
                self.producer_id,
                .debug,
            );
            return self.observed.allocator();
        }

        pub fn deinit(self: *Self) std.heap.Check {
            return self.inner.deinit();
        }
    };
}
