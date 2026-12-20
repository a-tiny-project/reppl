const std = @import("std");
const disk_cache = @import("../disk_cache.zig");
const key_mod = @import("key.zig");
const validate = @import("validate.zig");

pub const IoContext = disk_cache.IoContext;

pub const env_cache_dir = "TINY_AGX_CACHE_DIR";
pub const entry_magic = "TAGXAR01";
pub const format_version: u32 = 1;
pub const header_size: usize = disk_cache.header_size;
pub const ReadError = disk_cache.ReadError;

pub const WriteError = validate.Error || error{
    PathTooLong,
    IoFailed,
};

pub fn resolveDefaultDirWithEnviron(environ: std.process.Environ, buf: *[disk_cache.max_path_bytes]u8) ?[]const u8 {
    return disk_cache.resolveDefaultDirWithEnviron(env_cache_dir, "agx", environ, buf);
}

pub fn resolveDefaultDir(buf: *[disk_cache.max_path_bytes]u8) ?[]const u8 {
    return disk_cache.resolveDefaultDir(env_cache_dir, "agx", buf);
}

pub fn shardDirPath(dir_path: []const u8, digest: key_mod.Digest, buf: *[disk_cache.max_path_bytes]u8) ?[]const u8 {
    return disk_cache.shardDirPath(dir_path, digest, buf);
}

pub fn entryPath(dir_path: []const u8, digest: key_mod.Digest, buf: *[disk_cache.max_path_bytes]u8) ?[]const u8 {
    return disk_cache.entryPath("agx", dir_path, digest, buf);
}

pub fn readEntryIntoWithIo(
    ctx: IoContext,
    dir_path: []const u8,
    expected_key: key_mod.Digest,
    required_entries: []const []const u8,
    out_buf: []u8,
) ReadError!?[]const u8 {
    const payload = (try disk_cache.readEntryIntoWithIo(
        entry_magic,
        "agx",
        validate.max_archive_bytes,
        ctx,
        dir_path,
        expected_key,
        format_version,
        out_buf,
    )) orelse return null;
    _ = validate.validateArchive(payload, required_entries) catch return error.CorruptCacheEntry;
    return payload;
}

pub fn readEntryInto(
    dir_path: []const u8,
    expected_key: key_mod.Digest,
    required_entries: []const []const u8,
    out_buf: []u8,
) ReadError!?[]const u8 {
    const ctx = disk_cache.defaultIoContext() orelse return null;
    return readEntryIntoWithIo(ctx, dir_path, expected_key, required_entries, out_buf);
}

pub fn writeEntryAtomicWithIo(
    ctx: IoContext,
    dir_path: []const u8,
    digest: key_mod.Digest,
    required_entries: []const []const u8,
    archive: []const u8,
) WriteError!void {
    _ = try validate.validateArchive(archive, required_entries);
    try disk_cache.writeEntryAtomicWithIo(entry_magic, "agx", ctx, dir_path, digest, format_version, archive);
}

pub fn writeEntryAtomic(
    dir_path: []const u8,
    digest: key_mod.Digest,
    required_entries: []const []const u8,
    archive: []const u8,
) WriteError!void {
    const ctx = disk_cache.defaultIoContext() orelse return;
    return writeEntryAtomicWithIo(ctx, dir_path, digest, required_entries, archive);
}
