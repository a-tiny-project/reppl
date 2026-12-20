pub const max_locations = 16;
pub const location_components = 4;
pub const slot_words = max_locations * location_components;

pub const smooth = 0;
pub const flat = smooth + slot_words;
pub const builtin = flat + slot_words;
pub const vertex_index = builtin;
pub const instance_index = builtin + 1;
pub const frag_coord = builtin;
pub const front_facing = builtin + 4;
pub const position = builtin + 8;
pub const sample = position + 4;
pub const masks = sample + 4;
pub const smooth_mask_low = masks;
pub const smooth_mask_high = masks + 1;
pub const flat_mask_low = masks + 2;
pub const flat_mask_high = masks + 3;
pub const io_words = masks + 4;

pub const quad_suffix = ".quad";
pub const quad_lanes = 4;

pub const push_words = 32;
pub const push = 0;
pub const uniform_bindings = 8;
pub const uniform_window_bytes = 2048;
pub const uniform_window_words = uniform_window_bytes / 4;
pub const uniform = push + push_words;
pub const context_words = uniform + uniform_bindings * uniform_window_words;

pub fn uniformWord(binding: u32, offset: u32) u32 {
    return uniform + binding * uniform_window_words + offset / 4;
}

pub const sample_symbol = "tiny_gpu_sample";

pub fn textureKey(group: u32, binding: u32) i32 {
    return @intCast((group << 16) | binding);
}

pub fn slot(region: u32, location: u32, component: u32) u32 {
    return region + location * location_components + component;
}

comptime {
    if (textureKey(0xff, 0xffff) < 0) @compileError("texture keys stay positive");
}
