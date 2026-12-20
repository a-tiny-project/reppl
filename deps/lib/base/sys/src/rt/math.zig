const std = @import("std");
const capabilities = @import("capabilities.zig");
const fma_impl = @import("fma.zig");

pub const required_capabilities = capabilities.pure();
pub const fmaF64 = fma_impl.fmaF64;
pub const fmaF32 = fma_impl.fmaF32;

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

pub const symbols = [_]MathSymbol{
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
    return fma_impl.fmaF32(x, y, z);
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
    return fma_impl.fmaF64(x, y, z);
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
