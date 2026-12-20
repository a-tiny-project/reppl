const std = @import("std");
const builtin = @import("builtin");

const linux = std.os.linux;

pub const Title = struct {
    area: []u8,
    len: usize,

    pub fn init(arguments: []const [*:0]u8) ?Title {
        if (arguments.len == 0) return null;
        const first: [*]u8 = arguments[0];
        const last = arguments[arguments.len - 1];
        const end = @intFromPtr(last) + std.mem.len(last) + 1;
        if (end <= @intFromPtr(first)) return null;
        return .{ .area = first[0 .. end - @intFromPtr(first)], .len = std.mem.len(arguments[0]) };
    }

    pub fn get(title: *const Title) []const u8 {
        return title.area[0..title.len];
    }

    pub fn set(title: *Title, text: []const u8) void {
        title.len = if (text.len < title.area.len) text.len else title.area.len - 1;
        @memcpy(title.area[0..title.len], text[0..title.len]);
        @memset(title.area[title.len..], 0);
        if (comptime builtin.os.tag == .linux) {
            _ = linux.prctl(@backingInt(linux.PR.SET_NAME), @intFromPtr(title.area.ptr), 0, 0, 0);
        }
    }
};
