const std = @import("std");
const root = @import("../../root.zig");

pub const hash_page_bytes = 4096;
pub const directory_header_bytes = 88;
pub const superblob_header_bytes = 20;
pub const hash_bytes = 32;

pub const Plan = struct {
    identifier: []const u8,
    code_limit: u32,
    code_slots: u32,
    hash_offset: u32,
    directory_bytes: u32,
    signature_bytes: u32,
    executable_bytes: u64,

    pub fn init(identifier: []const u8, code_limit: u64, executable_bytes: u64) root.Error!Plan {
        if (identifier.len == 0 or identifier.len > std.math.maxInt(u32) - directory_header_bytes - 8 or
            std.mem.indexOfScalar(u8, identifier, 0) != null)
        {
            return error.UnsupportedMachOExecutablePolicy;
        }
        const limit = std.math.cast(u32, code_limit) orelse return error.SectionLayoutOverflow;
        const ident_end = std.math.add(usize, directory_header_bytes, identifier.len + 1) catch
            return error.SectionLayoutOverflow;
        const hash_offset = std.math.cast(u32, std.mem.alignForward(usize, ident_end, 8)) orelse
            return error.SectionLayoutOverflow;
        const slots: u32 = @intCast((code_limit + hash_page_bytes - 1) / hash_page_bytes);
        const hashes = std.math.mul(u32, slots, hash_bytes) catch return error.SectionLayoutOverflow;
        const directory = std.math.add(u32, hash_offset, hashes) catch return error.SectionLayoutOverflow;
        const signature_bytes = std.math.add(u32, superblob_header_bytes, directory) catch
            return error.SectionLayoutOverflow;
        return .{
            .identifier = identifier,
            .code_limit = limit,
            .code_slots = slots,
            .hash_offset = hash_offset,
            .directory_bytes = directory,
            .signature_bytes = signature_bytes,
            .executable_bytes = executable_bytes,
        };
    }

    pub fn write(self: Plan, image: []u8) void {
        std.debug.assert(image.len == @as(usize, self.code_limit) + self.signature_bytes);
        const out = image[self.code_limit..];
        @memset(out, 0);
        put32(out, 0, 0xfade0cc0);
        put32(out, 4, self.signature_bytes);
        put32(out, 8, 1);
        put32(out, 12, 0);
        put32(out, 16, superblob_header_bytes);
        const directory = out[superblob_header_bytes..];
        put32(directory, 0, 0xfade0c02);
        put32(directory, 4, self.directory_bytes);
        put32(directory, 8, 0x20400);
        put32(directory, 12, 2);
        put32(directory, 16, self.hash_offset);
        put32(directory, 20, directory_header_bytes);
        put32(directory, 24, 0);
        put32(directory, 28, self.code_slots);
        put32(directory, 32, self.code_limit);
        directory[36] = hash_bytes;
        directory[37] = 2;
        directory[38] = 0;
        directory[39] = 12;
        put64(directory, 56, self.code_limit);
        put64(directory, 64, 0);
        put64(directory, 72, self.executable_bytes);
        put64(directory, 80, 1);
        @memcpy(directory[directory_header_bytes..][0..self.identifier.len], self.identifier);
        for (0..self.code_slots) |slot| {
            const start = slot * hash_page_bytes;
            const end = @min(start + hash_page_bytes, self.code_limit);
            var digest: [hash_bytes]u8 = undefined;
            std.crypto.hash.sha2.Sha256.hash(image[start..end], &digest, .{});
            @memcpy(directory[self.hash_offset + slot * hash_bytes ..][0..hash_bytes], &digest);
        }
    }

    pub fn writeWithUuid(self: Plan, image: []u8, uuid_offset: usize) void {
        std.debug.assert(uuid_offset + 16 <= self.code_limit);
        @memset(image[uuid_offset..][0..16], 0);
        self.write(image);
        const hash_table_start = @as(usize, self.code_limit) + superblob_header_bytes + self.hash_offset;
        const hash_table_bytes = @as(usize, self.code_slots) * hash_bytes;
        var uuid_digest: [hash_bytes]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(image[hash_table_start..][0..hash_table_bytes], &uuid_digest, .{});
        @memcpy(image[uuid_offset..][0..16], uuid_digest[0..16]);
        const first_slot = uuid_offset / hash_page_bytes;
        const last_slot = (uuid_offset + 15) / hash_page_bytes;
        var slot = first_slot;
        while (slot <= last_slot and slot < self.code_slots) : (slot += 1) {
            const start = slot * hash_page_bytes;
            const end = @min(start + hash_page_bytes, self.code_limit);
            var digest: [hash_bytes]u8 = undefined;
            std.crypto.hash.sha2.Sha256.hash(image[start..end], &digest, .{});
            @memcpy(image[hash_table_start + slot * hash_bytes ..][0..hash_bytes], &digest);
        }
    }
};

pub const Range = struct {
    offset: usize,
    len: usize,
};

pub const MetadataRanges = struct {
    uuid: Range,
    signature: Range,
    code_limit: usize,
    code_slots: usize,
    hash_table_offset: usize,
};

pub fn locateMetadata(image: []const u8) root.Error!?MetadataRanges {
    if (image.len < 32) return null;
    if (std.mem.readInt(u32, image[0..4], .little) != std.macho.MH_MAGIC_64) return null;
    if (std.mem.readInt(u32, image[12..16], .little) != std.macho.MH_EXECUTE) return null;
    const ncmds = std.mem.readInt(u32, image[16..20], .little);
    const sizeofcmds = std.mem.readInt(u32, image[20..24], .little);
    const cmds_end = std.math.add(usize, 32, sizeofcmds) catch return error.InvalidObject;
    if (cmds_end > image.len) return error.InvalidRange;

    var uuid: ?Range = null;
    var sig: ?Range = null;
    var cursor: usize = 32;
    for (0..ncmds) |_| {
        if (cursor + 8 > cmds_end) return error.InvalidRange;
        const cmd = std.mem.readInt(u32, image[cursor..][0..4], .little);
        const cmdsize = std.mem.readInt(u32, image[cursor + 4 ..][0..4], .little);
        if (cmdsize < 8 or cursor + cmdsize > cmds_end) return error.InvalidRange;
        if (cmd == 0x1b and cmdsize >= 24) {
            uuid = .{ .offset = cursor + 8, .len = 16 };
        } else if (cmd == 0x1d and cmdsize >= 16) {
            const dataoff: usize = std.mem.readInt(u32, image[cursor + 8 ..][0..4], .little);
            const datasize: usize = std.mem.readInt(u32, image[cursor + 12 ..][0..4], .little);
            sig = .{ .offset = dataoff, .len = datasize };
        }
        cursor += cmdsize;
    }

    const uuid_range = uuid orelse return null;
    const sig_range = sig orelse return null;
    const code_limit = sig_range.offset;
    if (code_limit > image.len or sig_range.len > image.len - code_limit) return error.InvalidRange;
    if (uuid_range.offset > code_limit or uuid_range.len > code_limit - uuid_range.offset) return error.InvalidRange;
    if (sig_range.len < superblob_header_bytes + directory_header_bytes) return error.InvalidRange;

    const superblob = image[code_limit..][0..sig_range.len];
    if (get32(superblob, 0) != 0xfade0cc0) return error.InvalidObject;
    const blob_count = get32(superblob, 8);
    if (blob_count < 1) return error.InvalidObject;
    const dir_rel: usize = get32(superblob, 16);
    if (dir_rel > superblob.len or directory_header_bytes > superblob.len - dir_rel) return error.InvalidRange;
    const directory = superblob[dir_rel..];
    if (get32(directory, 0) != 0xfade0c02) return error.InvalidObject;
    const hash_offset: usize = get32(directory, 16);
    const code_slots: usize = get32(directory, 28);
    const dir_code_limit: usize = get32(directory, 32);
    if (dir_code_limit != code_limit) return error.InvalidObject;
    if (directory[36] != hash_bytes or directory[37] != 2 or directory[39] != 12) return error.InvalidObject;
    const hashes_bytes = std.math.mul(usize, code_slots, hash_bytes) catch return error.InvalidRange;
    if (hash_offset > directory.len or hashes_bytes > directory.len - hash_offset) return error.InvalidRange;
    const expected_slots = (code_limit + hash_page_bytes - 1) / hash_page_bytes;
    if (code_slots != expected_slots) return error.InvalidObject;

    return .{
        .uuid = uuid_range,
        .signature = sig_range,
        .code_limit = code_limit,
        .code_slots = code_slots,
        .hash_table_offset = code_limit + dir_rel + hash_offset,
    };
}

pub fn refreshInPlace(image: []u8, expected_identifier: ?[]const u8) root.Error!void {
    try refreshInPlaceForRanges(image, null, expected_identifier);
}

pub fn refreshInPlaceForRanges(
    image: []u8,
    dirty_ranges: ?[]const root.incremental.FileRange,
    expected_identifier: ?[]const u8,
) root.Error!void {
    const meta = (try locateMetadata(image)) orelse return;
    if (expected_identifier) |expected| {
        const superblob = image[meta.code_limit..][0..meta.signature.len];
        const dir_rel: usize = get32(superblob, 16);
        const directory = superblob[dir_rel..];
        const ident_off: usize = get32(directory, 20);
        if (ident_off >= directory.len) return error.InvalidRange;
        const embedded = std.mem.sliceTo(directory[ident_off..], 0);
        if (!std.mem.eql(u8, embedded, expected)) return error.InvalidObject;
    }
    @memset(image[meta.uuid.offset..][0..meta.uuid.len], 0);
    if (dirty_ranges) |ranges| {
        hashPageSpan(image, meta, meta.uuid.offset, meta.uuid.len);
        for (ranges) |range| {
            hashPageSpan(image, meta, range.offset, range.len);
        }
    } else {
        for (0..meta.code_slots) |slot| {
            hashSlot(image, meta, slot);
        }
    }

    const hash_table_bytes = meta.code_slots * hash_bytes;
    var uuid_digest: [hash_bytes]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(image[meta.hash_table_offset..][0..hash_table_bytes], &uuid_digest, .{});
    @memcpy(image[meta.uuid.offset..][0..meta.uuid.len], uuid_digest[0..meta.uuid.len]);
    hashPageSpan(image, meta, meta.uuid.offset, meta.uuid.len);
}

fn hashPageSpan(image: []u8, meta: MetadataRanges, offset: usize, len: usize) void {
    if (len == 0 or offset >= meta.code_limit) return;
    const clamped_end = @min(offset +| len, meta.code_limit);
    const first_slot = offset / hash_page_bytes;
    const last_slot = (clamped_end - 1) / hash_page_bytes;
    var slot = first_slot;
    while (slot <= last_slot and slot < meta.code_slots) : (slot += 1) {
        hashSlot(image, meta, slot);
    }
}

fn hashSlot(image: []u8, meta: MetadataRanges, slot: usize) void {
    const start = slot * hash_page_bytes;
    const end = @min(start + hash_page_bytes, meta.code_limit);
    var digest: [hash_bytes]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(image[start..end], &digest, .{});
    @memcpy(image[meta.hash_table_offset + slot * hash_bytes ..][0..hash_bytes], &digest);
}

fn get32(bytes: []const u8, offset: usize) u32 {
    return std.mem.readInt(u32, bytes[offset..][0..4], .big);
}

fn put32(bytes: []u8, offset: usize, value: u32) void {
    std.mem.writeInt(u32, bytes[offset..][0..4], value, .big);
}

fn put64(bytes: []u8, offset: usize, value: u64) void {
    std.mem.writeInt(u64, bytes[offset..][0..8], value, .big);
}
