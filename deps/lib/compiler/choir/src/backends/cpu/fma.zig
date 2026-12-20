const choir_load = @import("choir_load");

pub const fmaF64 = choir_load.builtins.fmaF64;
pub const fmaF32 = choir_load.builtins.fmaF32;

pub fn fma(x: f64, y: f64, z: f64) callconv(.c) f64 {
    return choir_load.builtins.fmaF64(x, y, z);
}

pub fn fmaf(x: f32, y: f32, z: f32) callconv(.c) f32 {
    return choir_load.builtins.fmaF32(x, y, z);
}
