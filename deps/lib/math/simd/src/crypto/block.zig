const std = @import("std");

pub const block_bytes: usize = 16;

pub fn validate(comptime D: type, comptime Lane: type) void {
    if (comptime D.Lane != Lane or D.byte_count < block_bytes or
        D.byte_count % block_bytes != 0)
    {
        @compileError("this crypto operation requires whole 128-bit blocks of " ++
            @typeName(Lane) ++ " lanes");
    }
}

fn Register(comptime D: type, comptime register_bytes: usize) type {
    return @Vector(register_bytes / @sizeOf(D.Lane), D.Lane);
}

pub fn mapUnary(
    comptime D: type,
    comptime register_bytes: usize,
    comptime operation: fn (Register(D, register_bytes)) Register(D, register_bytes),
    value: D.Vector,
) D.Vector {
    const count = comptime registerCount(D, register_bytes);
    if (count == 1) return operation(value);
    var result = value;
    inline for (0..count) |index| {
        const register = extract(D, register_bytes, index, value);
        result = insert(D, register_bytes, index, result, operation(register));
    }
    return result;
}

pub fn mapBinary(
    comptime D: type,
    comptime register_bytes: usize,
    comptime operation: fn (
        Register(D, register_bytes),
        Register(D, register_bytes),
    ) Register(D, register_bytes),
    left: D.Vector,
    right: D.Vector,
) D.Vector {
    const count = comptime registerCount(D, register_bytes);
    if (count == 1) return operation(left, right);
    var result = left;
    inline for (0..count) |index| {
        const a = extract(D, register_bytes, index, left);
        const b = extract(D, register_bytes, index, right);
        result = insert(D, register_bytes, index, result, operation(a, b));
    }
    return result;
}

pub fn keyGenAssistByLastRound(
    comptime D: type,
    comptime rcon: u8,
    comptime Lowering: type,
    value: D.Vector,
) D.Vector {
    validate(D, u8);
    const odd_words = @shuffle(u8, value, undefined, blockIndices(D, dup_odd_words));
    const substituted = Lowering.aesLastRound(
        D,
        odd_words,
        comptime blockConstants(D, rconAfterShiftRows(rcon)),
    );
    return @shuffle(u8, substituted, undefined, blockIndices(D, rot_word_shuffle));
}

pub fn invMixColumnsByRounds(
    comptime D: type,
    comptime Lowering: type,
    state: D.Vector,
) D.Vector {
    validate(D, u8);
    const zero: D.Vector = @splat(0);
    return Lowering.aesRoundInv(D, Lowering.aesLastRound(D, state, zero), zero);
}

const dup_odd_words = [block_bytes]i32{
    4,  5,  6,  7,  4,  5,  6,  7,
    12, 13, 14, 15, 12, 13, 14, 15,
};
const rot_word_shuffle = [block_bytes]i32{
    0, 13, 10, 7,  1, 14, 11, 4,
    8, 5,  2,  15, 9, 6,  3,  12,
};

fn rconAfterShiftRows(comptime rcon: u8) [block_bytes]u8 {
    var constants: [block_bytes]u8 = @splat(0);
    constants[1] = rcon;
    constants[9] = rcon;
    return constants;
}

fn registerCount(comptime D: type, comptime register_bytes: usize) usize {
    validate(D, D.Lane);
    std.debug.assert(register_bytes % block_bytes == 0);
    std.debug.assert(D.byte_count % register_bytes == 0);
    return D.byte_count / register_bytes;
}

fn extract(
    comptime D: type,
    comptime register_bytes: usize,
    comptime index: usize,
    value: D.Vector,
) Register(D, register_bytes) {
    const register_lanes = @typeInfo(Register(D, register_bytes)).vector.len;
    return @shuffle(D.Lane, value, undefined, extractIndices(register_lanes, index));
}

fn insert(
    comptime D: type,
    comptime register_bytes: usize,
    comptime index: usize,
    value: D.Vector,
    register: Register(D, register_bytes),
) D.Vector {
    const register_lanes = @typeInfo(Register(D, register_bytes)).vector.len;
    return @shuffle(D.Lane, value, register, insertIndices(D, register_lanes, index));
}

fn extractIndices(comptime register_lanes: usize, comptime index: usize) [register_lanes]i32 {
    @setEvalBranchQuota(4 * register_lanes + 1_000);
    var indices: [register_lanes]i32 = undefined;
    for (&indices, 0..) |*lane_index, lane| {
        lane_index.* = @intCast(index * register_lanes + lane);
    }
    return indices;
}

fn insertIndices(
    comptime D: type,
    comptime register_lanes: usize,
    comptime index: usize,
) [D.lane_count]i32 {
    @setEvalBranchQuota(4 * D.lane_count + 1_000);
    const start = index * register_lanes;
    std.debug.assert(start + register_lanes <= D.lane_count);
    var indices: [D.lane_count]i32 = undefined;
    for (&indices, 0..) |*lane_index, lane| {
        const replaced = lane >= start and lane < start + register_lanes;
        lane_index.* = if (replaced) ~@as(i32, @intCast(lane - start)) else @intCast(lane);
    }
    return indices;
}

fn blockIndices(comptime D: type, comptime pattern: [block_bytes]i32) [D.lane_count]i32 {
    @setEvalBranchQuota(4 * D.lane_count + 1_000);
    var indices: [D.lane_count]i32 = undefined;
    for (&indices, 0..) |*index, lane| {
        const within = pattern[lane % block_bytes];
        std.debug.assert(within >= 0);
        std.debug.assert(within < block_bytes);
        index.* = @as(i32, @intCast(lane - lane % block_bytes)) + within;
    }
    return indices;
}

fn blockConstants(comptime D: type, comptime pattern: [block_bytes]u8) D.Vector {
    @setEvalBranchQuota(4 * D.lane_count + 1_000);
    var constants: [D.lane_count]u8 = undefined;
    for (&constants, 0..) |*constant, lane| constant.* = pattern[lane % block_bytes];
    return constants;
}
