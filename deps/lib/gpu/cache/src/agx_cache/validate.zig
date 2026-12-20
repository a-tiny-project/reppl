const archive = @import("gpu_abi").agx_archive;
const std = @import("std");

pub const max_archive_bytes: usize = 16 * 1024 * 1024;
pub const mh_magic_64 = archive.mh_magic_64;
pub const cpu_type_applegpu = archive.cpu_type_applegpu;
pub const lc_symtab = archive.lc_symtab;
pub const lc_segment_64 = archive.lc_segment_64;

pub const Error = error{
    InvalidArchive,
    ArchiveTooLarge,
    KernelNotFound,
};

fn admitEntry(data: []const u8, wanted_name: ?[]const u8) Error!void {
    var found_any = false;
    var entries: archive.Iterator = .{ .data = data };
    while (entries.next()) |entry| {
        if (!entry.validMetadata()) continue;
        found_any = true;
        if (wanted_name == null or std.mem.eql(u8, entry.name, wanted_name.?)) return;
    }
    return if (found_any) error.KernelNotFound else error.InvalidArchive;
}

pub fn validateArchive(image: []const u8, required_entries: []const []const u8) Error!usize {
    if (image.len == 0) return error.InvalidArchive;
    if (image.len > max_archive_bytes) return error.ArchiveTooLarge;
    if (required_entries.len == 0) {
        try admitEntry(image, null);
        return 1;
    }
    for (required_entries) |entry| {
        try admitEntry(image, entry);
    }
    return required_entries.len;
}
