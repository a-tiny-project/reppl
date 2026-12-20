const std = @import("std");
const builtin = @import("builtin");

pub fn sumBig32(input: []const u8) u32 {
    const lanes = @min(std.simd.suggestVectorLength(u32) orelse 0, 16);
    var rest = input;
    var total: u32 = 0;
    if (comptime builtin.cpu.arch == .aarch64 and lanes == 4) {
        if (rest.len >= 16) {
            var partial: @Vector(4, u32) = @splat(0);
            while (rest.len >= 64) : (rest = rest[64..]) {
                partial +%= (readFour(rest[0..16].*) +% readFour(rest[16..32].*)) +%
                    (readFour(rest[32..48].*) +% readFour(rest[48..64].*));
            }
            while (rest.len >= 16) : (rest = rest[16..]) {
                partial +%= readFour(rest[0..16].*);
            }
            total = @reduce(.Add, partial);
        }
    } else if (comptime builtin.cpu.arch.endian() == .little and lanes >= 4) {
        const Vec = @Vector(lanes, u32);
        const mask: Vec = @splat(0x00ff00ff);
        const width: usize = 4 * lanes;
        const limit = std.math.maxInt(u16) / std.math.maxInt(u8);
        if (rest.len >= width) {
            var partial: Vec = @splat(0);
            while (rest.len >= width) {
                const blocks: usize = @min(rest.len / width, limit);
                var even: Vec = @splat(0);
                var odd: Vec = @splat(0);
                for (0..blocks) |i| {
                    const words: Vec = @bitCast(rest[i * width ..][0..width].*);
                    even += words & mask;
                    odd += (words >> @splat(8)) & mask;
                }
                partial +%= (even << @splat(24)) +% ((even >> @splat(16)) << @splat(8)) +%
                    (odd << @splat(16)) +% (odd >> @splat(16));
                rest = rest[blocks * width ..];
            }
            total = @reduce(.Add, partial);
        }
    }
    while (rest.len >= 4) : (rest = rest[4..]) {
        total +%= std.mem.readInt(u32, rest[0..4], .big);
    }
    return total +% switch (rest.len) {
        0 => @as(u32, 0),
        1 => @as(u32, rest[0]) << 24,
        2 => @as(u32, std.mem.readInt(u16, rest[0..2], .big)) << 16,
        3 => (@as(u32, std.mem.readInt(u16, rest[0..2], .big)) << 16) | (@as(u32, rest[2]) << 8),
        else => unreachable,
    };
}

inline fn readFour(bytes: [16]u8) @Vector(4, u32) {
    const mask: @Vector(16, i32) = .{ 3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12 };
    return @bitCast(@shuffle(u8, @as(@Vector(16, u8), bytes), undefined, mask));
}
