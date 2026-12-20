const std = @import("std");
const builtin = @import("builtin");
const disk_cache = @import("../disk_cache.zig");

pub const env_ptxjitcompiler_path = "TINY_PTXJITCOMPILER_PATH";
pub const env_ptxas_path = "TINY_PTXAS_PATH";
pub const env_helper_path = "TINY_PTX_COMPILE";
pub const env_backend = "TINY_PTX_COMPILER_BACKEND";

pub const library_names = [_][]const u8{
    "libnvidia-ptxjitcompiler.so.1",
    "libnvidia-ptxjitcompiler.so",
};

pub const default_library_dirs: []const []const u8 = switch (builtin.cpu.arch) {
    .x86_64 => &.{
        "/run/opengl-driver/lib",
        "/lib/x86_64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu",
        "/usr/lib64",
        "/lib64",
        "/usr/lib",
        "/usr/local/cuda/lib64",
    },
    .aarch64, .aarch64_be => &.{
        "/run/opengl-driver/lib",
        "/lib/aarch64-linux-gnu",
        "/usr/lib/aarch64-linux-gnu",
        "/usr/lib64",
        "/lib64",
        "/usr/lib",
        "/usr/local/cuda/lib64",
    },
    else => &.{
        "/run/opengl-driver/lib",
        "/usr/lib64",
        "/lib64",
        "/usr/lib",
        "/usr/local/cuda/lib64",
    },
};

pub const default_ptxas_paths = [_][]const u8{
    "/usr/local/cuda/bin/ptxas",
    "/usr/bin/ptxas",
    "/opt/cuda/bin/ptxas",
};

pub const ResolvedLibrary = struct {
    path: []const u8,
    from_override: bool,
};

pub fn hasExplicitPtxJitOverride(override: ?[]const u8) bool {
    if (override) |value| {
        if (value.len != 0) return true;
    }
    if (disk_cache.getenvPosix(env_ptxjitcompiler_path)) |value| {
        if (value.len != 0) return true;
    }
    return false;
}

pub fn hasExplicitPtxasOverride(override: ?[]const u8) bool {
    if (override) |value| {
        if (value.len != 0) return true;
    }
    if (disk_cache.getenvPosix(env_ptxas_path)) |value| {
        if (value.len != 0) return true;
    }
    return false;
}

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
    if (comptime builtin.os.tag != .linux) return false;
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
    if (comptime builtin.os.tag != .linux) return false;
    if (!isReadableRegularFile(path)) return false;
    std.Io.Dir.cwd().access(std.Options.debug_io, path, .{ .execute = true }) catch return false;
    return true;
}

pub fn resolvePtxJitCompilerPath(
    override: ?[]const u8,
    buf: *[disk_cache.max_path_bytes]u8,
) ?ResolvedLibrary {
    if (comptime builtin.os.tag != .linux) return null;

    if (override) |value| {
        if (value.len != 0) {
            const path = copyInto(buf, value) orelse return null;
            return if (isReadableRegularFile(path))
                .{ .path = path, .from_override = true }
            else
                null;
        }
    }

    if (disk_cache.getenvPosix(env_ptxjitcompiler_path)) |value| {
        if (value.len != 0) {
            const path = copyInto(buf, value) orelse return null;
            return if (isReadableRegularFile(path))
                .{ .path = path, .from_override = true }
            else
                null;
        }
    }

    if (disk_cache.getenvPosix("LD_LIBRARY_PATH")) |ld_path| {
        var it = std.mem.splitScalar(u8, ld_path, ':');
        while (it.next()) |dir| {
            if (dir.len == 0) continue;
            for (library_names) |lib_name| {
                const candidate = joinInto(buf, dir, lib_name) orelse continue;
                if (isReadableRegularFile(candidate)) {
                    return .{ .path = candidate, .from_override = false };
                }
            }
        }
    }

    for (default_library_dirs) |dir| {
        for (library_names) |lib_name| {
            const candidate = joinInto(buf, dir, lib_name) orelse continue;
            if (isReadableRegularFile(candidate)) {
                return .{ .path = candidate, .from_override = false };
            }
        }
    }

    return null;
}

pub fn resolvePtxasPath(
    override: ?[]const u8,
    buf: *[disk_cache.max_path_bytes]u8,
) ?[]const u8 {
    if (comptime builtin.os.tag != .linux) return null;

    if (override) |value| {
        if (value.len != 0) {
            const path = copyInto(buf, value) orelse return null;
            return if (isExecutableFile(path)) path else null;
        }
    }

    if (disk_cache.getenvPosix(env_ptxas_path)) |value| {
        if (value.len != 0) {
            const path = copyInto(buf, value) orelse return null;
            return if (isExecutableFile(path)) path else null;
        }
    }

    if (disk_cache.getenvPosix("PATH")) |search_path| {
        var it = std.mem.splitScalar(u8, search_path, ':');
        while (it.next()) |dir| {
            if (dir.len == 0) continue;
            const candidate = joinInto(buf, dir, "ptxas") orelse continue;
            if (isExecutableFile(candidate)) return candidate;
        }
    }

    for (default_ptxas_paths) |candidate| {
        const path = copyInto(buf, candidate) orelse continue;
        if (isExecutableFile(path)) return path;
    }

    return null;
}

pub fn resolveHelperPath(
    compiled_path: []const u8,
    buf: *[disk_cache.max_path_bytes]u8,
) ?[]const u8 {
    if (comptime builtin.os.tag != .linux) return null;

    if (disk_cache.getenvPosix(env_helper_path)) |override| {
        if (override.len != 0) {
            const path = copyInto(buf, override) orelse return null;
            return if (isExecutableFile(path)) path else null;
        }
    }

    var self_buf: [disk_cache.max_path_bytes]u8 = undefined;
    if (std.process.executablePath(std.Options.debug_io, &self_buf)) |self_len| {
        if (std.fs.path.dirname(self_buf[0..self_len])) |exe_dir| {
            if (joinInto(buf, exe_dir, "tiny-ptx-compile")) |sibling| {
                if (isExecutableFile(sibling)) return sibling;
            }
        }
    } else |_| {}

    if (compiled_path.len != 0) {
        if (copyInto(buf, compiled_path)) |path| {
            if (isExecutableFile(path)) return path;
        }
    }

    return null;
}

pub fn fingerprintBinaryIdentity(tag: []const u8, path: []const u8, out: []u8) ?[]const u8 {
    if (comptime builtin.os.tag != .linux) return null;
    const io = std.Options.debug_io;
    const file = std.Io.Dir.cwd().openFile(io, path, .{
        .mode = .read_only,
        .allow_directory = false,
    }) catch return null;
    defer file.close(io);
    const stat = file.stat(io) catch return null;
    if (stat.kind != .file) return null;

    var header_buf: [4096]u8 = undefined;
    const read_len = file.readPositionalAll(io, &header_buf, 0) catch return null;
    const prefix = header_buf[0..read_len];

    var build_id_buf: [64]u8 = undefined;
    if (extractElfBuildId(io, file, stat.size, prefix, &build_id_buf)) |build_id| {
        var hex_buf: [128]u8 = undefined;
        const hex = formatHexLower(build_id, &hex_buf) orelse return null;
        return std.fmt.bufPrint(
            out,
            "{s}:build_id={s}:size={d}:mtime={d}",
            .{ tag, hex, stat.size, stat.mtime.nanoseconds },
        ) catch null;
    }

    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(prefix, &digest, .{});
    var hex_buf: [64]u8 = undefined;
    const hex = formatHexLower(&digest, &hex_buf) orelse return null;
    return std.fmt.bufPrint(
        out,
        "{s}:hdr={s}:size={d}:mtime={d}",
        .{ tag, hex[0..32], stat.size, stat.mtime.nanoseconds },
    ) catch null;
}

fn extractElfBuildId(
    io: std.Io,
    file: std.Io.File,
    file_size: u64,
    prefix: []const u8,
    out: *[64]u8,
) ?[]const u8 {
    if (prefix.len < 64) return null;
    if (!std.mem.eql(u8, prefix[0..4], "\x7fELF")) return null;
    if (prefix[4] != 2 or prefix[5] != 1) return null;

    const phoff = std.mem.readInt(u64, prefix[32..40], .little);
    const phentsize = std.mem.readInt(u16, prefix[54..56], .little);
    const phnum = std.mem.readInt(u16, prefix[56..58], .little);
    if (phentsize != 56 or phnum == 0 or phnum > 128) return null;
    const table_bytes = @as(u64, phnum) * phentsize;
    if (phoff > file_size or table_bytes > file_size - phoff) return null;

    var ph_buf: [56]u8 = undefined;
    var note_buf: [2048]u8 = undefined;
    for (0..phnum) |idx| {
        const entry_off = phoff + @as(u64, idx) * phentsize;
        const entry: []const u8 = if (entry_off + 56 <= prefix.len)
            prefix[@intCast(entry_off)..][0..56]
        else blk: {
            const got = file.readPositionalAll(io, &ph_buf, entry_off) catch return null;
            if (got != 56) return null;
            break :blk &ph_buf;
        };
        const p_type = std.mem.readInt(u32, entry[0..4], .little);
        if (p_type != 4) continue;

        const p_offset = std.mem.readInt(u64, entry[8..16], .little);
        const p_filesz = std.mem.readInt(u64, entry[32..40], .little);
        const p_align = std.mem.readInt(u64, entry[48..56], .little);
        if (p_offset > file_size or p_filesz > file_size - p_offset) continue;
        const read_cap: usize = @intCast(@min(p_filesz, note_buf.len));
        if (read_cap < 12) continue;

        const segment: []const u8 = if (p_offset + read_cap <= prefix.len)
            prefix[@intCast(p_offset)..][0..read_cap]
        else blk: {
            const got = file.readPositionalAll(io, note_buf[0..read_cap], p_offset) catch continue;
            break :blk note_buf[0..got];
        };

        const alignment: usize = if (p_align == 8) 8 else 4;
        if (findGnuBuildIdNote(segment, alignment)) |id| {
            if (id.len > 0 and id.len <= out.len) {
                @memcpy(out[0..id.len], id);
                return out[0..id.len];
            }
        }
    }
    return null;
}

fn findGnuBuildIdNote(segment: []const u8, alignment: usize) ?[]const u8 {
    var offset: usize = 0;
    while (segment.len - offset >= 12) {
        const namesz = std.mem.readInt(u32, segment[offset..][0..4], .little);
        const descsz = std.mem.readInt(u32, segment[offset + 4 ..][0..4], .little);
        const kind = std.mem.readInt(u32, segment[offset + 8 ..][0..4], .little);
        const name_start = offset + 12;
        if (namesz > segment.len - name_start) return null;
        const name_end = name_start + namesz;
        const desc_start = std.mem.alignForward(usize, name_end, alignment);
        if (desc_start > segment.len or descsz > segment.len - desc_start) return null;
        const name = segment[name_start..name_end];
        if (kind == 3 and std.mem.eql(u8, name, "GNU\x00")) {
            return segment[desc_start..][0..descsz];
        }
        const next = std.mem.alignForward(usize, desc_start + descsz, alignment);
        if (next > segment.len or next <= offset) return null;
        offset = next;
    }
    return null;
}

fn formatHexLower(bytes: []const u8, out: []u8) ?[]const u8 {
    const alphabet = "0123456789abcdef";
    if (bytes.len * 2 > out.len) return null;
    for (bytes, 0..) |b, i| {
        out[i * 2] = alphabet[b >> 4];
        out[i * 2 + 1] = alphabet[b & 0x0f];
    }
    return out[0 .. bytes.len * 2];
}
