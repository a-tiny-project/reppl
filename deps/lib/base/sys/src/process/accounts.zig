const std = @import("std");
const builtin = @import("builtin");
const capabilities = @import("../rt/capabilities.zig");

pub const required_capabilities = capabilities.host(&.{.filesystem});

const users_path = "/etc/passwd";
const groups_path = "/etc/group";
const table_bytes_max: usize = 64 * 1024 * 1024;

pub const User = struct {
    name: []const u8,
    id: u32,
    group: u32,
    home: []const u8,
    shell: []const u8,
};

pub const Group = struct {
    name: []const u8,
    id: u32,
    members: []const u8,

    pub fn memberNames(group: Group) std.mem.TokenIterator(u8, .scalar) {
        return std.mem.tokenizeScalar(u8, group.members, ',');
    }
};

pub const Table = struct {
    text: []u8,

    pub fn deinit(table: Table, allocator: std.mem.Allocator) void {
        allocator.free(table.text);
    }

    pub fn user(table: Table, id: u32) ?User {
        return findUser(table.text, id);
    }

    pub fn group(table: Table, id: u32) ?Group {
        return findGroup(table.text, id);
    }
};

pub fn users(allocator: std.mem.Allocator, io: std.Io) !Table {
    return read(allocator, io, users_path);
}

pub fn groups(allocator: std.mem.Allocator, io: std.Io) !Table {
    return read(allocator, io, groups_path);
}

fn read(allocator: std.mem.Allocator, io: std.Io, path: []const u8) !Table {
    if (comptime builtin.os.tag == .windows or builtin.os.tag == .wasi or builtin.os.tag == .freestanding) {
        return error.UnsupportedPlatform;
    }
    return .{ .text = try std.Io.Dir.cwd().readFileAlloc(io, path, allocator, .limited(table_bytes_max)) };
}

pub fn findUser(text: []const u8, id: u32) ?User {
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.splitScalar(u8, line, ':');
        const name = fields.next() orelse continue;
        _ = fields.next() orelse continue;
        const number = std.fmt.parseUnsigned(u32, fields.next() orelse continue, 10) catch continue;
        const group = std.fmt.parseUnsigned(u32, fields.next() orelse continue, 10) catch continue;
        _ = fields.next() orelse continue;
        const home = fields.next() orelse continue;
        const shell = fields.next() orelse continue;
        if (number == id) return .{ .name = name, .id = number, .group = group, .home = home, .shell = shell };
    }
    return null;
}

pub fn findGroup(text: []const u8, id: u32) ?Group {
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.splitScalar(u8, line, ':');
        const name = fields.next() orelse continue;
        _ = fields.next() orelse continue;
        const number = std.fmt.parseUnsigned(u32, fields.next() orelse continue, 10) catch continue;
        if (number == id) return .{ .name = name, .id = number, .members = fields.next() orelse "" };
    }
    return null;
}
