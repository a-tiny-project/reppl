const std = @import("std");
const builtin = @import("builtin");
const tldr_image = @import("tldr_image");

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

    if (x_mag > inf_mag or y_mag > inf_mag or z_mag > inf_mag) return @bitCast(qnan_bits);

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
        if (z_zero) return @bitCast(@as(Bits, p_sign & z_sign) << (W - 1));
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
        if (res_exp > max_exp) return @bitCast(sign_bits | inf_mag);
        const biased: Bits = @intCast(res_exp + bias);
        return @bitCast(sign_bits | (biased << M) | (sig & frac_mask));
    }

    const total_shift: i32 = subnormal_base - res_exp;
    if (total_shift > 2 * W - 1) return @bitCast(sign_bits);
    var sig: Bits = if (total_shift == 2 * W - 1) 0 else @intCast(sum >> @intCast(total_shift));
    const round_shift: WideShift = @intCast(total_shift - 1);
    const round_bit: u1 = @intCast((sum >> round_shift) & 1);
    const sticky = (sum & ((@as(Wide, 1) << round_shift) - 1)) != 0;
    if (round_bit == 1 and (sticky or (sig & 1) == 1)) sig += 1;
    return @bitCast(sign_bits | sig);
}

pub fn fmaF64(x: f64, y: f64, z: f64) f64 {
    return fmaFloat(f64, x, y, z);
}

pub fn fmaF32(x: f32, y: f32, z: f32) f32 {
    return fmaFloat(f32, x, y, z);
}

pub const MathSymbol = enum {
    sinf,
    cosf,
    tanf,
    expf,
    logf,
    tanhf,
    exp2f,
    log2f,
    floorf,
    powf,
    fmaf,
    sin,
    cos,
    tan,
    exp,
    log,
    tanh,
    exp2,
    log2,
    floor,
    pow,
    fma,
    log1p,
    expm1,
    roundf,
    truncf,
    atan2f,
    round,
    trunc,
    atan2,

    pub fn name(self: MathSymbol) []const u8 {
        return @tagName(self);
    }

    pub fn address(self: MathSymbol) usize {
        return switch (self) {
            .sinf => @intFromPtr(&mathSinf),
            .cosf => @intFromPtr(&mathCosf),
            .tanf => @intFromPtr(&mathTanf),
            .expf => @intFromPtr(&mathExpf),
            .logf => @intFromPtr(&mathLogf),
            .tanhf => @intFromPtr(&mathTanhf),
            .exp2f => @intFromPtr(&mathExp2f),
            .log2f => @intFromPtr(&mathLog2f),
            .floorf => @intFromPtr(&mathFloorf),
            .powf => @intFromPtr(&mathPowf),
            .fmaf => @intFromPtr(&mathFmaf),
            .sin => @intFromPtr(&mathSin),
            .cos => @intFromPtr(&mathCos),
            .tan => @intFromPtr(&mathTan),
            .exp => @intFromPtr(&mathExp),
            .log => @intFromPtr(&mathLog),
            .tanh => @intFromPtr(&mathTanh),
            .exp2 => @intFromPtr(&mathExp2),
            .log2 => @intFromPtr(&mathLog2),
            .floor => @intFromPtr(&mathFloor),
            .pow => @intFromPtr(&mathPow),
            .fma => @intFromPtr(&mathFma),
            .log1p => @intFromPtr(&mathLog1p),
            .expm1 => @intFromPtr(&mathExpm1),
            .roundf => @intFromPtr(&mathRoundf),
            .truncf => @intFromPtr(&mathTruncf),
            .atan2f => @intFromPtr(&mathAtan2f),
            .round => @intFromPtr(&mathRound),
            .trunc => @intFromPtr(&mathTrunc),
            .atan2 => @intFromPtr(&mathAtan2),
        };
    }
};

pub const math_symbols = [_]MathSymbol{
    .sinf,
    .cosf,
    .tanf,
    .expf,
    .logf,
    .tanhf,
    .exp2f,
    .log2f,
    .floorf,
    .powf,
    .fmaf,
    .sin,
    .cos,
    .tan,
    .exp,
    .log,
    .tanh,
    .exp2,
    .log2,
    .floor,
    .pow,
    .fma,
    .log1p,
    .expm1,
    .roundf,
    .truncf,
    .atan2f,
    .round,
    .trunc,
    .atan2,
};

fn mathSinf(x: f32) callconv(.c) f32 {
    return @sin(x);
}

fn mathCosf(x: f32) callconv(.c) f32 {
    return @cos(x);
}

fn mathTanf(x: f32) callconv(.c) f32 {
    return @tan(x);
}

fn mathExpf(x: f32) callconv(.c) f32 {
    return @exp(x);
}

fn mathLogf(x: f32) callconv(.c) f32 {
    return @log(x);
}

fn mathTanhf(x: f32) callconv(.c) f32 {
    return std.math.tanh(x);
}

fn mathExp2f(x: f32) callconv(.c) f32 {
    return @exp2(x);
}

fn mathLog2f(x: f32) callconv(.c) f32 {
    return @log2(x);
}

fn mathFloorf(x: f32) callconv(.c) f32 {
    return @floor(x);
}

fn mathPowf(x: f32, y: f32) callconv(.c) f32 {
    return std.math.pow(f32, x, y);
}

fn mathFmaf(x: f32, y: f32, z: f32) callconv(.c) f32 {
    return fmaF32(x, y, z);
}

fn mathSin(x: f64) callconv(.c) f64 {
    return @sin(x);
}

fn mathCos(x: f64) callconv(.c) f64 {
    return @cos(x);
}

fn mathTan(x: f64) callconv(.c) f64 {
    return @tan(x);
}

fn mathExp(x: f64) callconv(.c) f64 {
    return @exp(x);
}

fn mathLog(x: f64) callconv(.c) f64 {
    return @log(x);
}

fn mathTanh(x: f64) callconv(.c) f64 {
    return std.math.tanh(x);
}

fn mathExp2(x: f64) callconv(.c) f64 {
    return @exp2(x);
}

fn mathLog2(x: f64) callconv(.c) f64 {
    return @log2(x);
}

fn mathFloor(x: f64) callconv(.c) f64 {
    return @floor(x);
}

fn mathPow(x: f64, y: f64) callconv(.c) f64 {
    return std.math.pow(f64, x, y);
}

fn mathFma(x: f64, y: f64, z: f64) callconv(.c) f64 {
    return fmaF64(x, y, z);
}

fn mathLog1p(x: f64) callconv(.c) f64 {
    return std.math.log1p(x);
}

fn mathExpm1(x: f64) callconv(.c) f64 {
    return std.math.expm1(x);
}

fn mathRoundf(x: f32) callconv(.c) f32 {
    return @round(x);
}

fn mathTruncf(x: f32) callconv(.c) f32 {
    return @trunc(x);
}

fn mathAtan2f(y: f32, x: f32) callconv(.c) f32 {
    return std.math.atan2(y, x);
}

fn mathRound(x: f64) callconv(.c) f64 {
    return @round(x);
}

fn mathTrunc(x: f64) callconv(.c) f64 {
    return @trunc(x);
}

fn mathAtan2(y: f64, x: f64) callconv(.c) f64 {
    return std.math.atan2(y, x);
}

const malloc_alignment = 16;
const header_size = 32;
const heap_magic: u64 = 0x5153_5953_4845_4150;

const HeapHeader = extern struct {
    magic: u64,
    mapped_len: usize,
    payload_len: usize,
};

comptime {
    std.debug.assert(@sizeOf(HeapHeader) <= header_size);
    std.debug.assert(header_size % malloc_alignment == 0);
}

pub fn malloc(byte_count: usize) callconv(.c) ?*anyopaque {
    if (comptime builtin.os.tag != .linux and builtin.os.tag != .macos) return null;
    const payload_len = @max(byte_count, 1);
    const requested_len = std.math.add(usize, header_size, payload_len) catch return null;
    const mapping = tldr_image.host.mapAnonymous(requested_len, .{ .read = true, .write = true }) catch return null;
    const header: *HeapHeader = @ptrCast(@alignCast(mapping.ptr));
    header.* = .{
        .magic = heap_magic,
        .mapped_len = mapping.len,
        .payload_len = payload_len,
    };
    return @ptrCast(mapping.ptr + header_size);
}

pub fn free(ptr: ?*anyopaque) callconv(.c) void {
    if (comptime builtin.os.tag != .linux and builtin.os.tag != .macos) return;
    const raw = ptr orelse return;
    const user: [*]u8 = @ptrCast(raw);
    const base = user - header_size;
    const header: *HeapHeader = @ptrCast(@alignCast(base));
    if (header.magic != heap_magic) @trap();
    const mapped_len = header.mapped_len;
    header.magic = 0;
    const mapping: [*]align(std.heap.page_size_min) u8 = @ptrCast(@alignCast(base));
    tldr_image.host.unmap(mapping[0..mapped_len]);
}
