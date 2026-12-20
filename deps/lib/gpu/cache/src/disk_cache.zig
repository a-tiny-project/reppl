const std = @import("std");
const builtin = @import("builtin");

pub const header_size: usize = 80;
pub const max_path_bytes: usize = if (builtin.os.tag == .freestanding or builtin.os.tag == .wasi) 4096 else std.fs.max_path_bytes;
pub const Digest = [32]u8;
pub const HexDigest = [64]u8;

var temp_sequence = std.atomic.Value(u32).init(1);

pub const IoContext = struct {
    io: std.Io,
    dir: ?std.Io.Dir = null,
    environ: ?std.process.Environ = null,
};

pub const ReadError = error{
    BufferTooSmall,
    CorruptCacheEntry,
    IoFailed,
};

const native_host = builtin.os.tag == .linux or builtin.os.tag.isDarwin();

pub fn defaultIoContext() ?IoContext {
    if (comptime !native_host) return null;
    return .{
        .io = std.Options.debug_io,
        .dir = std.Io.Dir.cwd(),
        .environ = currentEnviron(),
    };
}

pub fn currentEnviron() std.process.Environ {
    if (comptime !native_host or !@hasDecl(std.process.Environ.Block, "view")) return .empty;
    const threaded = std.Options.debug_threaded_io orelse return .empty;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    return threaded.environ.process_environ;
}

pub fn getenvFromEnviron(environ: std.process.Environ, name: []const u8) ?[:0]const u8 {
    if (comptime !@hasDecl(std.process.Environ.Block, "view")) return null;
    return environ.getPosix(name);
}

pub fn getenvPosix(name: []const u8) ?[:0]const u8 {
    if (comptime !native_host or !@hasDecl(std.process.Environ.Block, "view")) return null;
    return getenvFromEnviron(currentEnviron(), name);
}

pub fn toHex(digest: Digest) HexDigest {
    const alphabet = "0123456789abcdef";
    var out: HexDigest = undefined;
    for (digest, 0..) |b, idx| {
        out[idx * 2] = alphabet[b >> 4];
        out[idx * 2 + 1] = alphabet[b & 0x0f];
    }
    return out;
}

pub fn copyPath(buf: *[max_path_bytes]u8, value: []const u8) ?[]const u8 {
    if (value.len == 0 or value.len >= buf.len) return null;
    if (std.mem.indexOfScalar(u8, value, 0) != null) return null;
    @memcpy(buf[0..value.len], value);
    return buf[0..value.len];
}

pub fn resolveDefaultDirWithEnviron(
    comptime env_var: []const u8,
    comptime leaf_subdir: []const u8,
    environ: std.process.Environ,
    buf: *[max_path_bytes]u8,
) ?[]const u8 {
    if (getenvFromEnviron(environ, env_var)) |override| {
        if (override.len != 0) {
            return copyPath(buf, override);
        }
    }
    if (getenvFromEnviron(environ, "XDG_CACHE_HOME")) |xdg| {
        if (xdg.len != 0) {
            const base = std.mem.trimEnd(u8, xdg, "/");
            return std.fmt.bufPrint(buf, "{s}/tiny/" ++ leaf_subdir, .{base}) catch null;
        }
    }
    if (getenvFromEnviron(environ, "HOME")) |home| {
        if (home.len != 0) {
            const base = std.mem.trimEnd(u8, home, "/");
            return std.fmt.bufPrint(buf, "{s}/.cache/tiny/" ++ leaf_subdir, .{base}) catch null;
        }
    }
    return null;
}

pub fn resolveDefaultDir(
    comptime env_var: []const u8,
    comptime leaf_subdir: []const u8,
    buf: *[max_path_bytes]u8,
) ?[]const u8 {
    return resolveDefaultDirWithEnviron(env_var, leaf_subdir, currentEnviron(), buf);
}

pub fn shardDirPath(dir_path: []const u8, digest: Digest, buf: *[max_path_bytes]u8) ?[]const u8 {
    const hex = toHex(digest);
    const base = std.mem.trimEnd(u8, dir_path, "/");
    if (base.len == 0) {
        return std.fmt.bufPrint(buf, "/{s}", .{hex[0..2]}) catch null;
    }
    return std.fmt.bufPrint(buf, "{s}/{s}", .{ base, hex[0..2] }) catch null;
}

pub fn entryPath(
    comptime extension: []const u8,
    dir_path: []const u8,
    digest: Digest,
    buf: *[max_path_bytes]u8,
) ?[]const u8 {
    const hex = toHex(digest);
    const base = std.mem.trimEnd(u8, dir_path, "/");
    if (base.len == 0) {
        return std.fmt.bufPrint(buf, "/{s}/{s}." ++ extension, .{ hex[0..2], hex }) catch null;
    }
    return std.fmt.bufPrint(buf, "{s}/{s}/{s}." ++ extension, .{ base, hex[0..2], hex }) catch null;
}

pub fn readEntryIntoWithIo(
    comptime entry_magic: *const [8]u8,
    comptime extension: []const u8,
    comptime max_payload_bytes: usize,
    ctx: IoContext,
    dir_path: []const u8,
    expected_key: Digest,
    expected_tag: u32,
    out_buf: []u8,
) ReadError!?[]const u8 {
    if (comptime !native_host) return null;

    var path_buf: [max_path_bytes]u8 = undefined;
    const path = entryPath(extension, dir_path, expected_key, &path_buf) orelse return error.IoFailed;

    const io = ctx.io;
    const base_dir = ctx.dir orelse std.Io.Dir.cwd();
    const file = base_dir.openFile(io, path, .{
        .mode = .read_only,
        .allow_directory = false,
        .follow_symlinks = false,
    }) catch |err| switch (err) {
        error.FileNotFound, error.NotDir => return null,
        error.SymLinkLoop, error.IsDir => return error.CorruptCacheEntry,
        else => return error.IoFailed,
    };
    defer file.close(io);

    const stat = file.stat(io) catch return error.IoFailed;
    if (stat.kind != .file) return error.CorruptCacheEntry;
    if (stat.size < header_size) return error.CorruptCacheEntry;
    const payload_size_u64 = stat.size - header_size;
    if (payload_size_u64 == 0 or payload_size_u64 > max_payload_bytes) return error.CorruptCacheEntry;

    var hdr_buf: [header_size]u8 = undefined;
    if ((file.readPositionalAll(io, &hdr_buf, 0) catch return error.IoFailed) != header_size) {
        return error.CorruptCacheEntry;
    }

    if (!std.mem.eql(u8, hdr_buf[0..8], entry_magic)) return error.CorruptCacheEntry;
    const stored_tag = std.mem.readInt(u32, hdr_buf[8..12], .little);
    const stored_len = std.mem.readInt(u32, hdr_buf[12..16], .little);
    const stored_key = hdr_buf[16..48];
    const stored_payload_sha = hdr_buf[48..80];

    if (stored_tag != expected_tag) return error.CorruptCacheEntry;
    if (@as(u64, stored_len) != payload_size_u64) return error.CorruptCacheEntry;
    if (!std.mem.eql(u8, stored_key, &expected_key)) return error.CorruptCacheEntry;

    const payload_len: usize = @intCast(stored_len);
    if (payload_len > out_buf.len) return error.BufferTooSmall;

    const payload = out_buf[0..payload_len];
    if ((file.readPositionalAll(io, payload, header_size) catch return error.IoFailed) != payload_len) {
        return error.CorruptCacheEntry;
    }

    var trailing: [1]u8 = undefined;
    const extra = file.readPositionalAll(io, &trailing, header_size + payload_len) catch return error.IoFailed;
    if (extra != 0) return error.CorruptCacheEntry;

    var actual_sha: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(payload, &actual_sha, .{});
    if (!std.mem.eql(u8, &actual_sha, stored_payload_sha)) return error.CorruptCacheEntry;

    return payload;
}

pub fn readEntryInto(
    comptime entry_magic: *const [8]u8,
    comptime extension: []const u8,
    comptime max_payload_bytes: usize,
    dir_path: []const u8,
    expected_key: Digest,
    expected_tag: u32,
    out_buf: []u8,
) ReadError!?[]const u8 {
    const ctx = defaultIoContext() orelse return null;
    return readEntryIntoWithIo(
        entry_magic,
        extension,
        max_payload_bytes,
        ctx,
        dir_path,
        expected_key,
        expected_tag,
        out_buf,
    );
}

pub fn writeEntryAtomicWithIo(
    comptime entry_magic: *const [8]u8,
    comptime extension: []const u8,
    ctx: IoContext,
    dir_path: []const u8,
    digest: Digest,
    header_tag: u32,
    payload: []const u8,
) error{ PathTooLong, IoFailed }!void {
    if (comptime !native_host) return;

    const io = ctx.io;
    const base_dir = ctx.dir orelse std.Io.Dir.cwd();
    var shard_buf: [max_path_bytes]u8 = undefined;
    const shard = shardDirPath(dir_path, digest, &shard_buf) orelse return error.PathTooLong;
    base_dir.createDirPath(io, shard) catch return error.IoFailed;

    var final_buf: [max_path_bytes]u8 = undefined;
    const final_path = entryPath(extension, dir_path, digest, &final_buf) orelse return error.PathTooLong;

    var hdr: [header_size]u8 = undefined;
    @memcpy(hdr[0..8], entry_magic);
    std.mem.writeInt(u32, hdr[8..12], header_tag, .little);
    std.mem.writeInt(u32, hdr[12..16], @intCast(payload.len), .little);
    @memcpy(hdr[16..48], &digest);
    var payload_sha: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(payload, &payload_sha, .{});
    @memcpy(hdr[48..80], &payload_sha);

    const hex = toHex(digest);
    var tmp_buf: [max_path_bytes]u8 = undefined;
    var tmp_file: ?std.Io.File = null;
    var tmp_path: []const u8 = &.{};

    var attempt: usize = 0;
    while (attempt < 16) : (attempt += 1) {
        const seq = temp_sequence.fetchAdd(1, .monotonic);
        var rand_bytes: [8]u8 = @splat(0);
        io.random(&rand_bytes);
        const rand_val = std.mem.readInt(u64, &rand_bytes, .little);
        tmp_path = std.fmt.bufPrint(
            &tmp_buf,
            "{s}/.tmp.{s}.{d}.{x}",
            .{ shard, hex[0..16], seq, rand_val },
        ) catch return error.PathTooLong;

        const opened = base_dir.createFile(io, tmp_path, .{
            .exclusive = true,
        }) catch |err| switch (err) {
            error.PathAlreadyExists => continue,
            error.FileNotFound => {
                base_dir.createDirPath(io, shard) catch return error.IoFailed;
                continue;
            },
            else => return error.IoFailed,
        };
        tmp_file = opened;
        break;
    }
    const file = tmp_file orelse return error.IoFailed;

    var file_open = true;
    var published = false;
    errdefer {
        if (file_open) file.close(io);
        if (!published) base_dir.deleteFile(io, tmp_path) catch {};
    }

    file.writePositionalAll(io, &hdr, 0) catch return error.IoFailed;
    file.writePositionalAll(io, payload, header_size) catch return error.IoFailed;
    file.sync(io) catch return error.IoFailed;
    file.close(io);
    file_open = false;

    std.Io.Dir.rename(base_dir, tmp_path, base_dir, final_path, io) catch return error.IoFailed;
    published = true;
}

pub fn writeEntryAtomic(
    comptime entry_magic: *const [8]u8,
    comptime extension: []const u8,
    dir_path: []const u8,
    digest: Digest,
    header_tag: u32,
    payload: []const u8,
) error{ PathTooLong, IoFailed }!void {
    const ctx = defaultIoContext() orelse return;
    return writeEntryAtomicWithIo(entry_magic, extension, ctx, dir_path, digest, header_tag, payload);
}
