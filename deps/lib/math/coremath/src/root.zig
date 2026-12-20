const std = @import("std");
const routines = @import("routines.zig");

pub const commit = pinned: {
    const pin = @embedFile("coremath_pin");
    const prefix = "# CORE-MATH ";
    if (!std.mem.startsWith(u8, pin, prefix) or pin.len < prefix.len + 40) @compileError("PIN names no CORE-MATH commit");
    break :pinned pin[prefix.len..][0..40];
};
pub const nan_bits = routines.nan_bits;
pub const exp = routines.exp;
pub const log = routines.log;
pub const log1p = routines.log1p;
pub const expm1 = routines.expm1;
pub const sin = routines.sin;
pub const cos = routines.cos;
