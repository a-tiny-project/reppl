const std = @import("std");

pub const ellipsis = "\xE2\x80\xA6";
pub const ellipsis_width: usize = 1;

pub fn codepointWidth(cp: u21) usize {
    if (cp < 0x20 or cp == 0x7f) return 0;
    if (cp >= 0x80 and cp <= 0x9f) return 0;
    if (isCombiningOrZeroWidth(cp)) return 0;
    if (isWide(cp)) return 2;
    return 1;
}

fn isCombiningOrZeroWidth(cp: u21) bool {
    return switch (cp) {
        0x0300...0x036f,
        0x0483...0x0489,
        0x0591...0x05bd,
        0x05bf,
        0x05c1...0x05c2,
        0x05c4...0x05c5,
        0x05c7,
        0x0610...0x061a,
        0x064b...0x065f,
        0x0670,
        0x1ab0...0x1aff,
        0x1dc0...0x1dff,
        0x200b...0x200f,
        0x202a...0x202e,
        0x2060...0x206f,
        0x20d0...0x20ff,
        0xfe00...0xfe0f,
        0xfe20...0xfe2f,
        0xfeff,
        0xe0100...0xe01ef,
        => true,
        else => false,
    };
}

fn isWide(cp: u21) bool {
    return switch (cp) {
        0x1100...0x115f,
        0x2329...0x232a,
        0x2e80...0x303e,
        0x3040...0xa4cf,
        0xac00...0xd7a3,
        0xf900...0xfaff,
        0xfe10...0xfe19,
        0xfe30...0xfe6f,
        0xff00...0xff60,
        0xffe0...0xffe6,
        0x1f300...0x1f9ff,
        0x1fa00...0x1faff,
        0x20000...0x3fffd,
        => true,
        else => false,
    };
}

pub fn width(bytes: []const u8) usize {
    var cells: usize = 0;
    var index: usize = 0;
    while (index < bytes.len) {
        const byte = bytes[index];
        if (byte < 0x80) {
            if (byte >= 0x20 and byte != 0x7f) cells += 1;
            index += 1;
            continue;
        }
        const seq_len = std.unicode.utf8ByteSequenceLength(byte) catch {
            cells += 1;
            index += 1;
            continue;
        };
        if (index + seq_len > bytes.len) {
            cells += 1;
            break;
        }
        const cp = std.unicode.utf8Decode(bytes[index .. index + seq_len]) catch {
            cells += 1;
            index += 1;
            continue;
        };
        cells += codepointWidth(cp);
        index += seq_len;
    }
    return cells;
}

pub fn normalizedWidth(bytes: []const u8) usize {
    var cells: usize = 0;
    var index: usize = 0;
    while (index < bytes.len) {
        const byte = bytes[index];
        if (byte < 0x80) {
            switch (byte) {
                '\t', '\r', '\n' => cells += 1,
                0...8, 11...12, 14...31, 127 => {},
                else => cells += 1,
            }
            index += 1;
            continue;
        }
        const seq_len = std.unicode.utf8ByteSequenceLength(byte) catch {
            cells += 1;
            index += 1;
            continue;
        };
        if (index + seq_len > bytes.len) {
            cells += 1;
            break;
        }
        const cp = std.unicode.utf8Decode(bytes[index .. index + seq_len]) catch {
            cells += 1;
            index += 1;
            continue;
        };
        cells += codepointWidth(cp);
        index += seq_len;
    }
    return cells;
}

pub fn normalizeSingleLineAlloc(
    allocator: std.mem.Allocator,
    bytes: []const u8,
) std.mem.Allocator.Error![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);
    try out.ensureTotalCapacity(allocator, bytes.len);
    var index: usize = 0;
    while (index < bytes.len) {
        const byte = bytes[index];
        if (byte < 0x80) {
            switch (byte) {
                '\t', '\r', '\n' => try out.append(allocator, ' '),
                0...8, 11...12, 14...31, 127 => {},
                else => try out.append(allocator, byte),
            }
            index += 1;
            continue;
        }
        const seq_len = std.unicode.utf8ByteSequenceLength(byte) catch {
            try out.append(allocator, '?');
            index += 1;
            continue;
        };
        if (index + seq_len > bytes.len) {
            try out.append(allocator, '?');
            break;
        }
        const cp = std.unicode.utf8Decode(bytes[index .. index + seq_len]) catch {
            try out.append(allocator, '?');
            index += 1;
            continue;
        };
        if (cp >= 0x80 and cp <= 0x9f) {
            index += seq_len;
            continue;
        }
        try out.appendSlice(allocator, bytes[index .. index + seq_len]);
        index += seq_len;
    }
    return try out.toOwnedSlice(allocator);
}

pub fn truncateAlloc(
    allocator: std.mem.Allocator,
    bytes: []const u8,
    max_cells: usize,
) std.mem.Allocator.Error![]u8 {
    if (max_cells == 0) return try allocator.alloc(u8, 0);
    const normalized = try normalizeSingleLineAlloc(allocator, bytes);
    if (width(normalized) <= max_cells) return normalized;
    defer allocator.free(normalized);
    if (max_cells <= ellipsis_width) return try allocator.dupe(u8, ellipsis);

    const budget = max_cells - ellipsis_width;
    var used: usize = 0;
    var cut: usize = 0;
    var index: usize = 0;
    while (index < normalized.len) {
        const byte = normalized[index];
        const seq_len: usize = if (byte < 0x80)
            1
        else
            std.unicode.utf8ByteSequenceLength(byte) catch 1;
        const next_index = @min(index + seq_len, normalized.len);
        const cp: u21 = if (byte < 0x80)
            byte
        else
            std.unicode.utf8Decode(normalized[index..next_index]) catch '?';
        const cw = codepointWidth(cp);
        if (used + cw > budget) break;
        used += cw;
        cut = next_index;
        index = next_index;
    }

    const out = try allocator.alloc(u8, cut + ellipsis.len);
    @memcpy(out[0..cut], normalized[0..cut]);
    @memcpy(out[cut..], ellipsis);
    return out;
}

pub fn truncateStartAlloc(
    allocator: std.mem.Allocator,
    bytes: []const u8,
    max_cells: usize,
) std.mem.Allocator.Error![]u8 {
    if (max_cells == 0) return try allocator.alloc(u8, 0);
    const normalized = try normalizeSingleLineAlloc(allocator, bytes);
    const total = width(normalized);
    if (total <= max_cells) return normalized;
    defer allocator.free(normalized);
    if (max_cells <= ellipsis_width) return try allocator.dupe(u8, ellipsis);

    const budget = max_cells - ellipsis_width;
    var drop_target = total - budget;
    var index: usize = 0;
    while (index < normalized.len and drop_target > 0) {
        const byte = normalized[index];
        const seq_len: usize = if (byte < 0x80)
            1
        else
            std.unicode.utf8ByteSequenceLength(byte) catch 1;
        const next_index = @min(index + seq_len, normalized.len);
        const cp: u21 = if (byte < 0x80)
            byte
        else
            std.unicode.utf8Decode(normalized[index..next_index]) catch '?';
        const cw = codepointWidth(cp);
        drop_target -|= cw;
        index = next_index;
    }
    while (index < normalized.len) {
        const byte = normalized[index];
        const seq_len: usize = if (byte < 0x80)
            1
        else
            std.unicode.utf8ByteSequenceLength(byte) catch 1;
        const next_index = @min(index + seq_len, normalized.len);
        const cp: u21 = if (byte < 0x80)
            byte
        else
            std.unicode.utf8Decode(normalized[index..next_index]) catch '?';
        if (codepointWidth(cp) > 0) break;
        index = next_index;
    }

    const tail = normalized[index..];
    const out = try allocator.alloc(u8, ellipsis.len + tail.len);
    @memcpy(out[0..ellipsis.len], ellipsis);
    @memcpy(out[ellipsis.len..], tail);
    return out;
}
