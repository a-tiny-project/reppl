const std = @import("std");

pub fn maskForBits(bits: u8) u64 {
    if (bits >= 64) return std.math.maxInt(u64);
    const shift: u6 = @intCast(bits);
    return (@as(u64, 1) << shift) - 1;
}

pub fn maskToBits(value: i64, bits: u8) u64 {
    return @as(u64, @bitCast(value)) & maskForBits(bits);
}

pub fn signExtend(value: u64, bits: u8) i64 {
    if (bits >= 64) return @as(i64, @bitCast(value));
    const shift: u6 = @intCast(bits - 1);
    const sign_bit = @as(u64, 1) << shift;
    const mask = maskForBits(bits);
    if ((value & sign_bit) != 0) {
        return @as(i64, @bitCast(value | ~mask));
    }
    return @as(i64, @bitCast(value));
}

pub const Limits = struct { min: i128, max: i128 };

pub fn intLimits(bits: u8) Limits {
    if (bits >= 64) {
        return .{ .min = @as(i128, std.math.minInt(i64)), .max = @as(i128, std.math.maxInt(i64)) };
    }
    const shift: u7 = @intCast(bits - 1);
    const max = (@as(i128, 1) << shift) - 1;
    const min = -(@as(i128, 1) << shift);
    return .{ .min = min, .max = max };
}

pub fn fitsSigned(value: i128, bits: u8) bool {
    const limits = intLimits(bits);
    return value >= limits.min and value <= limits.max;
}

pub fn truncate(value: i64, bits: u8) i64 {
    return signExtend(maskToBits(value, bits), bits);
}

pub fn canonicalWord(value: i64, bits: u8, signedness: std.builtin.Signedness) i64 {
    std.debug.assert(bits >= 1);
    std.debug.assert(bits <= 64);
    return switch (signedness) {
        .signed => truncate(value, bits),
        .unsigned => unsignedResult(maskToBits(value, bits), bits),
    };
}

pub fn addWrap(lhs: i64, rhs: i64, bits: u8) i64 {
    return truncate(lhs +% rhs, bits);
}

pub fn subWrap(lhs: i64, rhs: i64, bits: u8) i64 {
    return truncate(lhs -% rhs, bits);
}

pub fn mulWrap(lhs: i64, rhs: i64, bits: u8) i64 {
    return truncate(lhs *% rhs, bits);
}

pub fn negWrap(value: i64, bits: u8) i64 {
    return truncate(0 -% value, bits);
}

pub fn absWrap(value: i64, bits: u8) i64 {
    const signed = truncate(value, bits);
    if (signed >= 0) return signed;
    return negWrap(signed, bits);
}

pub fn addChecked(lhs: i64, rhs: i64, bits: u8) ?i64 {
    const res = @as(i128, lhs) + rhs;
    if (!fitsSigned(res, bits)) return null;
    return @as(i64, @intCast(res));
}

pub fn subChecked(lhs: i64, rhs: i64, bits: u8) ?i64 {
    const res = @as(i128, lhs) - rhs;
    if (!fitsSigned(res, bits)) return null;
    return @as(i64, @intCast(res));
}

pub fn mulChecked(lhs: i64, rhs: i64, bits: u8) ?i64 {
    const res = @as(i128, lhs) * rhs;
    if (!fitsSigned(res, bits)) return null;
    return @as(i64, @intCast(res));
}

pub fn negChecked(value: i64, bits: u8) ?i64 {
    const limits = intLimits(bits);
    if (@as(i128, value) == limits.min) return null;
    return -value;
}

pub fn absChecked(value: i64, bits: u8) ?i64 {
    if (value >= 0) return value;
    return negChecked(value, bits);
}

pub fn divTruncChecked(lhs: i64, rhs: i64, bits: u8) ?i64 {
    const left = truncate(lhs, bits);
    const right = truncate(rhs, bits);
    if (right == 0) return null;
    const limits = intLimits(bits);
    if (@as(i128, left) == limits.min and right == -1) return null;
    return truncate(@divTrunc(left, right), bits);
}

pub fn remTruncChecked(lhs: i64, rhs: i64, bits: u8) ?i64 {
    const left = truncate(lhs, bits);
    const right = truncate(rhs, bits);
    if (right == 0) return null;
    const limits = intLimits(bits);
    if (@as(i128, left) == limits.min and right == -1) return null;
    return truncate(@rem(left, right), bits);
}

pub fn unsignedResult(value: u64, bits: u8) i64 {
    if (bits >= 64) return @as(i64, @bitCast(value));
    return @intCast(value & maskForBits(bits));
}

pub fn divTruncUnsignedChecked(lhs: i64, rhs: i64, bits: u8) ?i64 {
    const left = maskToBits(lhs, bits);
    const right = maskToBits(rhs, bits);
    if (right == 0) return null;
    return unsignedResult(@divTrunc(left, right), bits);
}

pub fn remTruncUnsignedChecked(lhs: i64, rhs: i64, bits: u8) ?i64 {
    const left = maskToBits(lhs, bits);
    const right = maskToBits(rhs, bits);
    if (right == 0) return null;
    return unsignedResult(@rem(left, right), bits);
}

pub fn bitAnd(lhs: i64, rhs: i64, bits: u8) i64 {
    return signExtend(maskToBits(lhs, bits) & maskToBits(rhs, bits), bits);
}

pub fn bitOr(lhs: i64, rhs: i64, bits: u8) i64 {
    return signExtend(maskToBits(lhs, bits) | maskToBits(rhs, bits), bits);
}

pub fn bitXor(lhs: i64, rhs: i64, bits: u8) i64 {
    return signExtend(maskToBits(lhs, bits) ^ maskToBits(rhs, bits), bits);
}

pub fn bitNot(value: i64, bits: u8) i64 {
    return signExtend(~maskToBits(value, bits) & maskForBits(bits), bits);
}

pub fn shiftCount(value: i64, bits: u8) ?u6 {
    if (value < 0) return null;
    const count: u64 = @intCast(value);
    if (count >= bits) return null;
    return @intCast(count);
}

pub fn shiftLeftWrap(value: i64, count: u6, bits: u8) i64 {
    const shifted = maskToBits(value, bits) *% (@as(u64, 1) << count);
    return signExtend(shifted & maskForBits(bits), bits);
}

pub fn shiftRightArithmetic(value: i64, count: u6, bits: u8) i64 {
    return truncate(truncate(value, bits) >> count, bits);
}

pub fn shiftRightLogical(value: i64, count: u6, bits: u8) i64 {
    return signExtend(maskToBits(value, bits) >> count, bits);
}

pub fn float32Carrier(bits: u32) f64 {
    const narrow: f32 = @bitCast(bits);
    if (!std.math.isNan(narrow)) return narrow;
    const sign: u64 = @as(u64, bits >> 31) << 63;
    const payload: u64 = @as(u64, bits & 0x007f_ffff) << 29;
    return @bitCast(sign | 0x7ff0_0000_0000_0000 | payload);
}

pub fn float32Bits(carrier: f64) u32 {
    if (!std.math.isNan(carrier)) return @bitCast(@as(f32, @floatCast(carrier)));
    const wide: u64 = @bitCast(carrier);
    const sign: u32 = @as(u32, @intCast(wide >> 63)) << 31;
    const payload: u32 = @intCast((wide >> 29) & 0x007f_ffff);
    return sign | 0x7f80_0000 | if (payload == 0) @as(u32, 0x0040_0000) else payload;
}

pub fn float16Carrier(bits: u16) f64 {
    const narrow: f16 = @bitCast(bits);
    if (!std.math.isNan(narrow)) return narrow;
    const sign: u64 = @as(u64, bits >> 15) << 63;
    const payload: u64 = @as(u64, bits & 0x03ff) << 42;
    return @bitCast(sign | 0x7ff0_0000_0000_0000 | payload);
}

pub fn float16Bits(carrier: f64) u16 {
    if (!std.math.isNan(carrier)) return @bitCast(@as(f16, @floatCast(carrier)));
    const wide: u64 = @bitCast(carrier);
    const sign: u16 = @as(u16, @intCast(wide >> 63)) << 15;
    const payload: u16 = @intCast((wide >> 42) & 0x03ff);
    return sign | 0x7c00 | if (payload == 0) @as(u16, 0x0200) else payload;
}

pub fn bfloat16Carrier(bits: u16) f64 {
    return float32Carrier(@as(u32, bits) << 16);
}

pub fn bfloat16Bits(carrier: f64) u16 {
    if (!std.math.isNan(carrier)) {
        const rounded: f32 = @floatCast(roundBfloat(carrier));
        return @truncate(@as(u32, @bitCast(rounded)) >> 16);
    }
    const wide: u64 = @bitCast(carrier);
    const sign: u16 = @as(u16, @intCast(wide >> 63)) << 15;
    const payload: u16 = @intCast((wide >> 45) & 0x007f);
    return sign | 0x7f80 | if (payload == 0) @as(u16, 0x0040) else payload;
}

pub fn nanCarrier(carrier: f64, fraction_bits: u6) f64 {
    std.debug.assert(std.math.isNan(carrier));
    std.debug.assert(fraction_bits >= 1);
    std.debug.assert(fraction_bits <= 52);
    const wide: u64 = @bitCast(carrier);
    const fraction: u64 = (@as(u64, 1) << 52) - 1;
    const held: u64 = fraction & ~((@as(u64, 1) << (52 - fraction_bits)) - 1);
    const payload = wide & held;
    const quiet: u64 = @as(u64, 1) << 51;
    return @bitCast((wide & ~fraction) | if (payload == 0) quiet else payload);
}

pub fn floatToInt(value: f64, bits: u8, signed: bool) ?i64 {
    std.debug.assert(bits > 0);
    std.debug.assert(bits <= 64);
    if (!std.math.isFinite(value)) return null;
    const truncated = @trunc(value);
    const exponent: u7 = @intCast(bits - @as(u8, if (signed) 1 else 0));
    const upper: f64 = @floatFromInt(@as(u128, 1) << exponent);
    const lower: f64 = if (signed) -upper else 0;
    if (truncated < lower or truncated >= upper) return null;
    return if (signed) @intFromFloat(truncated) else @bitCast(@as(u64, @intFromFloat(truncated)));
}

pub fn roundBfloat(value: f64) f64 {
    if (std.math.isNan(value)) return std.math.nan(f64);
    const narrow: f32 = @floatCast(value);
    const bits: u32 = @bitCast(narrow);
    if (!std.math.isFinite(narrow)) return narrow;
    const remainder = bits & 0xffff;
    var high = bits >> 16;
    const up = if (remainder == 0x8000 and @abs(value) != @abs(@as(f64, narrow)))
        @abs(value) > @abs(@as(f64, narrow))
    else
        remainder > 0x8000 or (remainder == 0x8000 and high & 1 != 0);
    if (up) high += 1;
    return @as(f32, @bitCast(high << 16));
}

pub fn integerBfloat(value: i128) f64 {
    const magnitude: u128 = @intCast(if (value < 0) -value else value);
    if (magnitude < 256) return @floatFromInt(value);
    const exponent = std.math.log2_int(u128, magnitude);
    const shift: u7 = @intCast(exponent - 7);
    const half = @as(u128, 1) << (shift - 1);
    const remainder = magnitude & ((half << 1) - 1);
    var significant = magnitude >> shift;
    if (remainder > half or (remainder == half and significant & 1 != 0)) significant += 1;
    const rounded: f64 = @floatFromInt(significant << shift);
    return if (value < 0) -rounded else rounded;
}
