const std = @import("std");
const signature = @import("signature.zig");

pub const Error = signature.Error;
pub const Mode = signature.Mode;

pub fn layoutIn(allocator: std.mem.Allocator, key: []const u8, mode: Mode) Error!signature.Layout {
    return signature.layoutWithClosures(allocator, key, mode, true);
}

pub fn flatOf(allocator: std.mem.Allocator, key: []const u8, mode: Mode) Error!signature.Flat {
    const layout = try layoutIn(allocator, key, mode);
    defer layout.deinit(allocator);
    return layout.flat();
}
