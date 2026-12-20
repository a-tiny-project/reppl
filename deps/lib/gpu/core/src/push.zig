const std = @import("std");

pub const Error = error{ MissingPushExtent, MalformedPushExtent };

const max_text_bytes = 11;

comptime {
    std.debug.assert(std.fmt.count("{d}\n", .{std.math.maxInt(u32)}) == max_text_bytes);
}

pub fn readPushExtent(io: std.Io, dir: std.Io.Dir, name: []const u8) !u32 {
    std.debug.assert(name.len != 0);
    var name_buffer: [64]u8 = undefined;
    var text_buffer: [max_text_bytes + 1]u8 = undefined;
    const path = try std.fmt.bufPrint(&name_buffer, "{s}.push", .{name});
    const text = dir.readFile(io, path, &text_buffer) catch |err| switch (err) {
        error.FileNotFound => return error.MissingPushExtent,
        else => |other| return other,
    };
    if (text.len == text_buffer.len) return error.MalformedPushExtent;
    std.debug.assert(text.len <= max_text_bytes);
    return parsePushExtent(text);
}

pub fn parsePushExtent(text: []const u8) Error!u32 {
    const digits = if (std.mem.endsWith(u8, text, "\n")) text[0 .. text.len - 1] else text;
    if (digits.len == 0) return error.MalformedPushExtent;
    for (digits) |byte| {
        if (!std.ascii.isDigit(byte)) return error.MalformedPushExtent;
    }
    const extent = std.fmt.parseInt(u32, digits, 10) catch return error.MalformedPushExtent;
    if (extent % 4 != 0) return error.MalformedPushExtent;
    return extent;
}
