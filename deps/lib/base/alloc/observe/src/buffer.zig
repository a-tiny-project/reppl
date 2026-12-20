const std = @import("std");
const adapter = @import("allocator.zig");
const protocol = @import("protocol.zig");

pub const First = if (protocol.enabled)
    ObservedFirst
else
    std.heap.BufferFirstAllocator;

const ObservedFirst = struct {
    inner: std.heap.BufferFirstAllocator,
    observed: adapter.ObservedAllocator = undefined,
    producer_id: u64,

    const Self = @This();

    pub fn init(buffer: []u8, fallback: std.mem.Allocator) Self {
        return .{
            .inner = std.heap.BufferFirstAllocator.init(buffer, fallback),
            .producer_id = protocol.producerId(),
        };
    }

    pub fn allocator(self: *Self) std.mem.Allocator {
        self.observed = adapter.ObservedAllocator.init(
            self.inner.allocator(),
            self.producer_id,
            .buffer_first,
        );
        return self.observed.allocator();
    }
};
