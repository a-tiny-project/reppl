const std = @import("std");

pub const lanes = 4;
pub const max_rounds: u32 = 16;

pub inline fn block(
    comptime Word: type,
    operations: anytype,
    rounds: u32,
    counter: [lanes]Word,
    key: [2]Word,
) ![lanes]Word {
    std.debug.assert(rounds <= max_rounds);
    const m0 = try operations.constant(0xD2511F53);
    const m1 = try operations.constant(0xCD9E8D57);
    const w0 = try operations.constant(0x9E3779B9);
    const w1 = try operations.constant(0xBB67AE85);
    var state = counter;
    var bumped = key;
    var round: u32 = 0;
    while (round < rounds) : (round += 1) {
        if (round > 0) {
            bumped[0] = try operations.add(bumped[0], w0);
            bumped[1] = try operations.add(bumped[1], w1);
        }
        const product0 = try operations.product(m0, state[0]);
        const product1 = try operations.product(m1, state[2]);
        state = .{
            try operations.xor(try operations.xor(product1[0], state[1]), bumped[0]),
            product1[1],
            try operations.xor(try operations.xor(product0[0], state[3]), bumped[1]),
            product0[1],
        };
    }
    return state;
}

pub inline fn scalar(rounds: u32, counter: [lanes]u32, key: [2]u32) [lanes]u32 {
    return block(u32, Scalar{}, rounds, counter, key) catch |err| switch (err) {};
}

pub const Scalar = struct {
    pub inline fn constant(_: Scalar, value: u32) error{}!u32 {
        return value;
    }

    pub inline fn add(_: Scalar, lhs: u32, rhs: u32) error{}!u32 {
        return lhs +% rhs;
    }

    pub inline fn xor(_: Scalar, lhs: u32, rhs: u32) error{}!u32 {
        return lhs ^ rhs;
    }

    pub inline fn bitOr(_: Scalar, lhs: u32, rhs: u32) error{}!u32 {
        return lhs | rhs;
    }

    pub inline fn shiftLeft(_: Scalar, value: u32, amount: u32) error{}!u32 {
        return value << @intCast(amount);
    }

    pub inline fn shiftRight(_: Scalar, value: u32, amount: u32) error{}!u32 {
        return value >> @intCast(amount);
    }

    pub inline fn product(_: Scalar, lhs: u32, rhs: u32) error{}![2]u32 {
        const wide = @as(u64, lhs) * @as(u64, rhs);
        return .{ @truncate(wide >> 32), @truncate(wide) };
    }
};
