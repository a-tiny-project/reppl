const std = @import("std");

pub const max_texture_bindings = 16;

pub const max_uniform_bindings = 8;
pub const uniform_buffer_base = 16;
pub const push_buffer = 30;

comptime {
    std.debug.assert(uniform_buffer_base + max_uniform_bindings <= push_buffer);
}
