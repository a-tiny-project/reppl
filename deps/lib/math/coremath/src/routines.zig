//! CORE-MATH's correctly rounded binary64 exp, log, log1p, expm1, sin and cos, as C-callable
//! routines. Correct rounding makes every target answer the same bits for every number. A NaN
//! answer is the one quiet NaN `nan_bits`, since its sign and payload would otherwise be the
//! target's.

const std = @import("std");

extern fn cr_exp(f64) callconv(.c) f64;
extern fn cr_log(f64) callconv(.c) f64;
extern fn cr_log1p(f64) callconv(.c) f64;
extern fn cr_expm1(f64) callconv(.c) f64;
extern fn cr_sin(f64) callconv(.c) f64;
extern fn cr_cos(f64) callconv(.c) f64;

/// The bits of every NaN a routine answers.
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
