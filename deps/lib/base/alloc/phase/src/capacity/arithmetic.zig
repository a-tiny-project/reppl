const std = @import("std");

pub inline fn add(comptime T: type, lhs: T, rhs: T) error{CapacityOverflow}!T {
    const result = @addWithOverflow(lhs, rhs);
    if (result[1] != 0) return error.CapacityOverflow;
    return result[0];
}

pub inline fn mul(comptime T: type, lhs: T, rhs: T) error{CapacityOverflow}!T {
    const result = @mulWithOverflow(lhs, rhs);
    if (result[1] != 0) return error.CapacityOverflow;
    return result[0];
}

pub const Placement = struct {
    offset: usize,
    bytes: usize,
    end: usize,
};

pub fn place(
    offset: usize,
    alignment: usize,
    bytes: usize,
) error{CapacityOverflow}!Placement {
    std.debug.assert(std.math.isPowerOfTwo(alignment));
    const mask = alignment - 1;
    const start = (try add(usize, offset, mask)) & ~mask;
    std.debug.assert(start >= offset);
    std.debug.assert(start - offset < alignment);
    return .{ .offset = start, .bytes = bytes, .end = try add(usize, start, bytes) };
}
