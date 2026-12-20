const std = @import("std");

extern fn cr_exp(f64) callconv(.c) f64;
extern fn cr_log(f64) callconv(.c) f64;
extern fn cr_log1p(f64) callconv(.c) f64;
extern fn cr_expm1(f64) callconv(.c) f64;
extern fn cr_sin(f64) callconv(.c) f64;
extern fn cr_cos(f64) callconv(.c) f64;

pub const nan_bits: u64 = 0x7FF8_0000_0000_0000;

fn canonical(y: f64) f64 {
    return if (std.math.isNan(y)) @bitCast(nan_bits) else y;
}

pub fn exp(x: f64) callconv(.c) f64 {
    return canonical(cr_exp(x));
}

pub fn log(x: f64) callconv(.c) f64 {
    return canonical(cr_log(x));
}

pub fn log1p(x: f64) callconv(.c) f64 {
    return canonical(cr_log1p(x));
}

pub fn expm1(x: f64) callconv(.c) f64 {
    return canonical(cr_expm1(x));
}

pub fn sin(x: f64) callconv(.c) f64 {
    return canonical(cr_sin(x));
}

pub fn cos(x: f64) callconv(.c) f64 {
    return canonical(cr_cos(x));
}
