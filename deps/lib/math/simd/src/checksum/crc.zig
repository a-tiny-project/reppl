const std = @import("std");
const builtin = @import("builtin");
const simd = @import("../root.zig");

const assert = std.debug.assert;
const clmul = simd.crypto.clmul;

pub const polynomial: u32 = 0xedb8_8320;

const register_initial: u32 = 0xffff_ffff;

pub const Crc32 = struct {
    register: u32,

    pub fn init() Crc32 {
        return .{ .register = register_initial };
    }

    pub fn update(self: *Crc32, bytes: []const u8) void {
        self.register = advance(self.register, bytes);
    }

    pub fn final(self: Crc32) u32 {
        return ~self.register;
    }

    pub fn hash(bytes: []const u8) u32 {
        return ~advance(register_initial, bytes);
    }
};

const folds = clmul.lowering != .portable and builtin.cpu.arch.endian() == .little;

const Wide = Folding(clmul, clmul.lowering.widestBytes());

const Narrow = Folding(clmul, block_bytes);

fn advance(register: u32, bytes: []const u8) u32 {
    var result = register;
    var rest = bytes;
    if (comptime folds) {
        if (!@inComptime() and rest.len >= Narrow.stride) {
            const folded = if (rest.len >= Wide.stride)
                Wide.advance(result, rest)
            else
                Narrow.advance(result, rest);
            assert(folded.consumed % block_bytes == 0);
            assert(rest.len - folded.consumed < block_bytes);
            result = folded.register;
            rest = rest[folded.consumed..];
        }
    }
    return slicing.advance(result, rest);
}

const block_bytes: usize = 16;
const block_bits: usize = block_bytes * 8;

const Block = simd.FixedTag(u64, 2);

const Folded = struct {
    register: u32,
    consumed: usize,
};

fn Folding(comptime Implementation: type, comptime register_bytes: usize) type {
    comptime {
        assert(std.math.isPowerOfTwo(register_bytes));
        assert(register_bytes >= block_bytes);
        assert(register_bytes <= 64);
    }
    return struct {
        const Register: type = simd.FixedTag(u64, register_bytes / @sizeOf(u64));
        const register_count = 4;
        const blocks_per_register = register_bytes / block_bytes;
        const block_count = register_count * blocks_per_register;
        const stride = register_count * register_bytes;
        const stride_pair: Register.Vector = repeated(Register, foldPair(stride * 8));
        const block_pair: Block.Vector = foldPair(block_bits);

        fn advance(register: u32, bytes: []const u8) Folded {
            comptime assert(builtin.cpu.arch.endian() == .little);
            assert(bytes.len >= stride);
            var registers: [register_count]Register.Vector = undefined;
            inline for (&registers, 0..) |*each, index| {
                each.* = load(Register, bytes[index * register_bytes ..]);
            }
            registers[0][0] ^= register;
            var offset: usize = stride;
            while (bytes.len - offset >= stride) : (offset += stride) {
                inline for (&registers, 0..) |*each, index| {
                    each.* = fold(Implementation, Register, each.*, stride_pair) ^
                        load(Register, bytes[offset + index * register_bytes ..]);
                }
            }
            var block = combine(registers);
            while (bytes.len - offset >= block_bytes) : (offset += block_bytes) {
                block = fold(Implementation, Block, block, block_pair) ^
                    load(Block, bytes[offset..]);
            }
            assert(offset % block_bytes == 0);
            assert(bytes.len - offset < block_bytes);
            return .{ .register = reduce(Implementation, block), .consumed = offset };
        }

        fn combine(registers: [register_count]Register.Vector) Block.Vector {
            var result = blockOf(Register, registers[register_count - 1], blocks_per_register - 1);
            inline for (0..block_count - 1) |index| {
                const distance = (block_count - 1 - index) * block_bits;
                const block = blockOf(
                    Register,
                    registers[index / blocks_per_register],
                    index % blocks_per_register,
                );
                result ^= fold(Implementation, Block, block, comptime foldPair(distance));
            }
            return result;
        }
    };
}

fn fold(
    comptime Implementation: type,
    comptime D: type,
    value: D.Vector,
    pair: D.Vector,
) D.Vector {
    return Implementation.clMulLower(D, value, pair) ^ Implementation.clMulUpper(D, value, pair);
}

fn blockOf(comptime D: type, value: D.Vector, comptime index: usize) Block.Vector {
    comptime assert(index < D.lane_count / 2);
    return @shuffle(u64, value, undefined, [2]i32{ 2 * index, 2 * index + 1 });
}

fn reduce(comptime Implementation: type, block: Block.Vector) u32 {
    const lower = Implementation.clMulLower;
    const low_words: Block.Vector = @splat(0xffff_ffff);
    const by_96: Block.Vector = .{ comptime foldConstant(96), 0 };
    const by_64: Block.Vector = .{ comptime foldConstant(64), 0 };
    var value = lower(Block, block, by_96) ^ Block.Vector{ block[1], 0 };
    const shifted: Block.Vector = .{ (value[0] >> 32) | (value[1] << 32), value[1] >> 32 };
    value = lower(Block, value & low_words, by_64) ^ shifted;
    assert(value[1] == 0);
    const quotient = lower(Block, value & low_words, .{ barrett_quotient, 0 });
    const product = lower(Block, quotient & low_words, .{ barrett_generator, 0 });
    const remainder = value ^ product;
    assert(remainder[1] == 0);
    assert(@as(u32, @truncate(remainder[0])) == 0);
    return @truncate(remainder[0] >> 32);
}

fn load(comptime D: type, bytes: []const u8) D.Vector {
    assert(bytes.len >= D.byte_count);
    const lanes: *align(1) const D.Vector = @ptrCast(bytes[0..D.byte_count]);
    return lanes.*;
}

fn repeated(comptime D: type, pair: Block.Vector) D.Vector {
    comptime assert(D.lane_count % 2 == 0);
    var lanes: [D.lane_count]u64 = undefined;
    for (0..D.lane_count / 2) |index| {
        lanes[2 * index] = pair[0];
        lanes[2 * index + 1] = pair[1];
    }
    return lanes;
}

fn foldPair(comptime distance: usize) Block.Vector {
    comptime assert(distance >= block_bits);
    comptime assert(distance % block_bits == 0);
    @setEvalBranchQuota(power_branches * (2 * distance + 64));
    return .{ foldConstant(distance + 32), foldConstant(distance - 32) };
}

fn foldConstant(comptime exponent: usize) u64 {
    const result = @as(u64, comptime power(exponent)) << 1;
    comptime assert(result >> 33 == 0);
    return result;
}

fn power(comptime exponent: usize) u32 {
    @setEvalBranchQuota(power_branches * (exponent + 32));
    var result: u32 = 1 << 31;
    for (0..exponent) |_| result = timesX(result);
    assert(result != 0);
    return result;
}

const power_branches = 16;

fn timesX(register: u32) u32 {
    return (register >> 1) ^ (polynomial & (0 -% (register & 1)));
}

const barrett_generator: u64 = (@as(u64, polynomial) << 1) | 1;

const barrett_quotient: u64 = quotient: {
    const generator: u128 = (1 << 32) | @as(u128, @bitReverse(polynomial));
    var remainder: u128 = 1 << 64;
    var result: u33 = 0;
    var degree: usize = 64;
    while (degree >= 32) : (degree -= 1) {
        if ((remainder >> degree) & 1 != 0) {
            result |= @as(u33, 1) << @intCast(degree - 32);
            remainder ^= generator << @intCast(degree - 32);
        }
    }
    assert(remainder >> 32 == 0);
    break :quotient @bitReverse(result);
};

const slicing = struct {
    const slice_bytes = 8;
    const tables: [slice_bytes][256]u32 = build();

    fn build() [slice_bytes][256]u32 {
        @setEvalBranchQuota(32 * 256 * slice_bytes);
        var result: [slice_bytes][256]u32 = undefined;
        for (&result[0], 0..) |*entry, byte| {
            var register: u32 = byte;
            for (0..8) |_| register = timesX(register);
            entry.* = register;
        }
        for (1..slice_bytes) |table| {
            for (&result[table], result[table - 1]) |*entry, previous| {
                entry.* = (previous >> 8) ^ result[0][@as(u8, @truncate(previous))];
            }
        }
        assert(result[0][1] == 0x7707_3096);
        assert(result[0][128] == polynomial);
        return result;
    }

    fn advance(register: u32, bytes: []const u8) u32 {
        var result = register;
        var offset: usize = 0;
        while (bytes.len - offset >= slice_bytes) : (offset += slice_bytes) {
            const word = std.mem.readInt(u64, bytes[offset..][0..slice_bytes], .little) ^ result;
            var next: u32 = 0;
            inline for (0..slice_bytes) |index| {
                next ^= tables[slice_bytes - 1 - index][@as(u8, @truncate(word >> (8 * index)))];
            }
            result = next;
        }
        assert(bytes.len - offset < slice_bytes);
        for (bytes[offset..]) |byte| {
            result = (result >> 8) ^ tables[0][@as(u8, @truncate(result)) ^ byte];
        }
        return result;
    }
};

fn bitwise(register: u32, bytes: []const u8) u32 {
    var result = register;
    for (bytes) |byte| {
        result ^= byte;
        for (0..8) |_| result = timesX(result);
    }
    return result;
}
