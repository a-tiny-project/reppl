const std = @import("std");
const capabilities = @import("capabilities.zig");

pub const required_capabilities = capabilities.pure();

fn Unpacked(comptime Bits: type) type {
    return struct {
        sign: u1,
        exp: i32,
        sig: Bits,
    };
}

fn unpackNormal(comptime F: type, bits: @Int(.unsigned, @typeInfo(F).float.bits)) Unpacked(@Int(.unsigned, @typeInfo(F).float.bits)) {
    const W = @typeInfo(F).float.bits;
    const Bits = @Int(.unsigned, W);
    const M = std.math.floatMantissaBits(F);
    const E = std.math.floatExponentBits(F);
    const Shift = std.math.Log2Int(Bits);
    const bias: i32 = (@as(i32, 1) << (E - 1)) - 1;
    const min_exp: i32 = 1 - bias;
    const exp_mask: Bits = (@as(Bits, 1) << E) - 1;
    const frac_mask: Bits = (@as(Bits, 1) << M) - 1;

    const sign: u1 = @intCast(bits >> (W - 1));
    const raw_exp: Bits = (bits >> M) & exp_mask;
    const frac: Bits = bits & frac_mask;
    if (raw_exp != 0) {
        return .{
            .sign = sign,
            .exp = @as(i32, @intCast(raw_exp)) - bias,
            .sig = (@as(Bits, 1) << M) | frac,
        };
    }
    const shift_i32: i32 = @as(i32, @clz(frac)) - @as(i32, E);
    const shift: Shift = @intCast(shift_i32);
    return .{
        .sign = sign,
        .exp = min_exp - shift_i32,
        .sig = frac << shift,
    };
}

fn shiftRightSticky(comptime Wide: type, value: Wide, shift: i32) Wide {
    const bits = @typeInfo(Wide).int.bits;
    const Shift = std.math.Log2Int(Wide);
    if (shift <= 0) return value;
    if (shift >= bits - 1) return @intFromBool(value != 0);
    const s: Shift = @intCast(shift);
    const inv: Shift = @intCast(bits - @as(usize, s));
    const lost = (value << inv) != 0;
    return (value >> s) | @intFromBool(lost);
}

fn fmaFloat(comptime F: type, x: F, y: F, z: F) F {
    const W = @typeInfo(F).float.bits;
    const Bits = @Int(.unsigned, W);
    const Wide = @Int(.unsigned, W * 2);
    const WideShift = std.math.Log2Int(Wide);
    const M = std.math.floatMantissaBits(F);
    const E = std.math.floatExponentBits(F);
    const P = M + 1;
    const bias: i32 = (@as(i32, 1) << (E - 1)) - 1;
    const min_exp: i32 = 1 - bias;
    const max_exp: i32 = bias;
    const exp_mask: Bits = (@as(Bits, 1) << E) - 1;
    const frac_mask: Bits = (@as(Bits, 1) << M) - 1;
    const inf_mag: Bits = exp_mask << M;
    const qnan_bits: Bits = inf_mag | (@as(Bits, 1) << (M - 1));
    const prod_top = 2 * P - 1;
    const sum_top = 2 * W - 2;
    const scale_shift = sum_top - prod_top;
    const normal_shift = sum_top - M;
    const round_bit_pos = normal_shift - 1;
    const subnormal_base: i32 = (min_exp - @as(i32, M)) + @as(i32, sum_top);

    const xb: Bits = @bitCast(x);
    const yb: Bits = @bitCast(y);
    const zb: Bits = @bitCast(z);
    const x_sign: u1 = @intCast(xb >> (W - 1));
    const y_sign: u1 = @intCast(yb >> (W - 1));
    const z_sign: u1 = @intCast(zb >> (W - 1));
    const x_mag: Bits = xb & ~(@as(Bits, 1) << (W - 1));
    const y_mag: Bits = yb & ~(@as(Bits, 1) << (W - 1));
    const z_mag: Bits = zb & ~(@as(Bits, 1) << (W - 1));

    if (x_mag > inf_mag or y_mag > inf_mag or z_mag > inf_mag) {
        return @bitCast(qnan_bits);
    }

    const p_sign: u1 = x_sign ^ y_sign;
    const x_inf = x_mag == inf_mag;
    const y_inf = y_mag == inf_mag;
    const z_inf = z_mag == inf_mag;
    const x_zero = x_mag == 0;
    const y_zero = y_mag == 0;
    const z_zero = z_mag == 0;

    if (x_inf or y_inf) {
        if (x_zero or y_zero) return @bitCast(qnan_bits);
        if (z_inf and z_sign != p_sign) return @bitCast(qnan_bits);
        return @bitCast((@as(Bits, p_sign) << (W - 1)) | inf_mag);
    }
    if (z_inf) return z;

    if (x_zero or y_zero) {
        if (z_zero) {
            return @bitCast(@as(Bits, p_sign & z_sign) << (W - 1));
        }
        return z;
    }

    const ux = unpackNormal(F, xb);
    const uy = unpackNormal(F, yb);
    const p_raw: Wide = @as(Wide, ux.sig) * @as(Wide, uy.sig);
    var p_sig: Wide = undefined;
    var p_exp: i32 = undefined;
    if ((p_raw >> prod_top) != 0) {
        p_sig = p_raw;
        p_exp = ux.exp + uy.exp + 1;
    } else {
        p_sig = p_raw << 1;
        p_exp = ux.exp + uy.exp;
    }

    var big_sign: u1 = p_sign;
    var res_exp: i32 = p_exp;
    var sum: Wide = p_sig << scale_shift;

    if (!z_zero) {
        const uz = unpackNormal(F, zb);
        const z_sig: Wide = @as(Wide, uz.sig) << P;
        const z_exp: i32 = uz.exp;
        const p_is_big = (p_exp > z_exp) or (p_exp == z_exp and p_sig >= z_sig);
        big_sign = if (p_is_big) p_sign else uz.sign;
        const small_sign: u1 = if (p_is_big) uz.sign else p_sign;
        res_exp = if (p_is_big) p_exp else z_exp;
        const exp_diff: i32 = if (p_is_big) p_exp - z_exp else z_exp - p_exp;
        const big_scaled: Wide = (if (p_is_big) p_sig else z_sig) << scale_shift;
        const small_scaled: Wide = shiftRightSticky(
            Wide,
            (if (p_is_big) z_sig else p_sig) << scale_shift,
            exp_diff,
        );
        if (big_sign == small_sign) {
            sum = big_scaled + small_scaled;
        } else {
            sum = big_scaled - small_scaled;
            if (sum == 0) return @bitCast(@as(Bits, 0));
        }

        const lz: i32 = @clz(sum);
        if (lz == 0) {
            sum = (sum >> 1) | (sum & 1);
            res_exp += 1;
        } else if (lz > 1) {
            const lshift: WideShift = @intCast(lz - 1);
            sum <<= lshift;
            res_exp -= lz - 1;
        }
    }

    const sign_bits: Bits = @as(Bits, big_sign) << (W - 1);
    if (res_exp >= min_exp) {
        var sig: Bits = @intCast(sum >> normal_shift);
        const round_bit: u1 = @intCast((sum >> round_bit_pos) & 1);
        const sticky = (sum & ((@as(Wide, 1) << round_bit_pos) - 1)) != 0;
        if (round_bit == 1 and (sticky or (sig & 1) == 1)) {
            sig += 1;
            if (sig == (@as(Bits, 1) << P)) {
                sig >>= 1;
                res_exp += 1;
            }
        }
        if (res_exp > max_exp) {
            return @bitCast(sign_bits | inf_mag);
        }
        const biased: Bits = @intCast(res_exp + bias);
        return @bitCast(sign_bits | (biased << M) | (sig & frac_mask));
    }

    const total_shift: i32 = subnormal_base - res_exp;
    if (total_shift > 2 * W - 1) {
        return @bitCast(sign_bits);
    }
    var sig: Bits = if (total_shift == 2 * W - 1) 0 else @intCast(sum >> @intCast(total_shift));
    const round_shift: WideShift = @intCast(total_shift - 1);
    const round_bit: u1 = @intCast((sum >> round_shift) & 1);
    const sticky = (sum & ((@as(Wide, 1) << round_shift) - 1)) != 0;
    if (round_bit == 1 and (sticky or (sig & 1) == 1)) {
        sig += 1;
    }
    return @bitCast(sign_bits | sig);
}

pub fn fmaF64(x: f64, y: f64, z: f64) f64 {
    return fmaFloat(f64, x, y, z);
}

pub fn fmaF32(x: f32, y: f32, z: f32) f32 {
    return fmaFloat(f32, x, y, z);
}

pub fn fmaC(x: f64, y: f64, z: f64) callconv(.c) f64 {
    return fmaF64(x, y, z);
}

pub fn fmafC(x: f32, y: f32, z: f32) callconv(.c) f32 {
    return fmaF32(x, y, z);
}
