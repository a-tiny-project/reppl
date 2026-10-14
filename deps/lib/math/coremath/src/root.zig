//! Correctly rounded binary64 elementary functions, from CORE-MATH's vendored C.

const routines = @import("routines.zig");

pub const nan_bits = routines.nan_bits;
pub const exp = routines.exp;
pub const log = routines.log;
pub const log1p = routines.log1p;
pub const expm1 = routines.expm1;
pub const sin = routines.sin;
pub const cos = routines.cos;
