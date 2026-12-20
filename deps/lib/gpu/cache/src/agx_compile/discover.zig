const std = @import("std");
const builtin = @import("builtin");
const disk_cache = @import("../disk_cache.zig");

pub const env_helper_path = "TINY_AGX_COMPILE";
pub const env_backend = "TINY_AGX_COMPILER_BACKEND";

fn copyInto(buf: *[disk_cache.max_path_bytes]u8, value: []const u8) ?[]const u8 {
    if (value.len == 0 or value.len >= buf.len) return null;
    if (std.mem.indexOfScalar(u8, value, 0) != null) return null;
    @memcpy(buf[0..value.len], value);
    return buf[0..value.len];
}

fn joinInto(buf: *[disk_cache.max_path_bytes]u8, dir: []const u8, name: []const u8) ?[]const u8 {
    if (dir.len == 0 or name.len == 0) return null;
    if (std.mem.indexOfScalar(u8, dir, 0) != null or std.mem.indexOfScalar(u8, name, 0) != null) return null;
    const trimmed = std.mem.trimEnd(u8, dir, "/");
    const need_slash = trimmed.len != 0;
    const base_len = if (trimmed.len == 0) 1 else trimmed.len;
    const total = base_len + (if (need_slash) @as(usize, 1) else 0) + name.len;
    if (total >= buf.len) return null;
    if (trimmed.len == 0) {
        buf[0] = '/';
        @memcpy(buf[1..][0..name.len], name);
    } else {
        @memcpy(buf[0..trimmed.len], trimmed);
        buf[trimmed.len] = '/';
        @memcpy(buf[trimmed.len + 1 ..][0..name.len], name);
    }
    return buf[0..total];
}

pub fn isReadableRegularFile(path: []const u8) bool {
    if (comptime !builtin.os.tag.isDarwin()) return false;
    const io = std.Options.debug_io;
    const file = std.Io.Dir.cwd().openFile(io, path, .{
        .mode = .read_only,
        .allow_directory = false,
    }) catch return false;
    defer file.close(io);
    const stat = file.stat(io) catch return false;
    return stat.kind == .file;
}

pub fn isExecutableFile(path: []const u8) bool {
    if (comptime !builtin.os.tag.isDarwin()) return false;
    if (!isReadableRegularFile(path)) return false;
    std.Io.Dir.cwd().access(std.Options.debug_io, path, .{ .execute = true }) catch return false;
    return true;
}

pub fn resolveHelperPath(
    compiled_path: []const u8,
    buf: *[disk_cache.max_path_bytes]u8,
) ?[]const u8 {
    if (comptime !builtin.os.tag.isDarwin()) return null;

    if (disk_cache.getenvPosix(env_helper_path)) |override| {
        if (override.len != 0) {
            const path = copyInto(buf, override) orelse return null;
            return if (isExecutableFile(path)) path else null;
        }
    }

    var own_buf: [disk_cache.max_path_bytes]u8 = undefined;
    const own_dir: ?[]const u8 = if (std.process.executablePath(std.Options.debug_io, &own_buf)) |own_len|
        std.fs.path.dirname(own_buf[0..own_len])
    else |_|
        null;
    if (own_dir) |exe_dir| {
        if (joinInto(buf, exe_dir, "tiny-agx-compile")) |sibling| {
            if (isExecutableFile(sibling)) return sibling;
        }
        if (std.fs.path.dirname(exe_dir)) |prefix_dir| {
            if (joinInto(buf, prefix_dir, "libexec/chic/tiny-agx-compile")) |libexec| {
                if (isExecutableFile(libexec)) return libexec;
            }
        }
    }

    if (compiled_path.len != 0) {
        if (copyInto(buf, compiled_path)) |path| {
            if (isExecutableFile(path)) return path;
        }
        if (compiled_path[0] != '/') {
            var cur = own_dir;
            var depth: usize = 0;
            while (cur) |dir| : (depth += 1) {
                if (joinInto(buf, dir, compiled_path)) |candidate| {
                    if (isExecutableFile(candidate)) return candidate;
                }
                if (depth >= 2) break;
                cur = std.fs.path.dirname(dir);
            }
        }
    }

    return null;
}
