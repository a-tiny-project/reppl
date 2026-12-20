const std = @import("std");

pub const Error = error{
    ArithmeticOverflow,
    NameCapacityExceeded,
    StringOffsetInvalid,
    Truncated,
    UnterminatedString,
};

pub fn alignForward(comptime T: type, value: T, alignment: T) ?T {
    std.debug.assert(std.math.isPowerOfTwo(alignment));
    const mask = alignment - 1;
    const bumped = std.math.add(T, value, mask) catch return null;
    return bumped & ~mask;
}

pub fn range(
    bytes: []const u8,
    offset: u64,
    count: u64,
) Error![]const u8 {
    const start = std.math.cast(usize, offset) orelse
        return error.Truncated;
    const length = std.math.cast(usize, count) orelse
        return error.Truncated;
    if (start > bytes.len or length > bytes.len - start) {
        return error.Truncated;
    }
    return bytes[start..][0..length];
}

pub fn take(
    bytes: []const u8,
    offset: usize,
    length: usize,
) Error![]const u8 {
    const end = std.math.add(usize, offset, length) catch
        return error.ArithmeticOverflow;
    if (end > bytes.len) return error.Truncated;
    return bytes[offset..end];
}

pub fn indexed(
    base: usize,
    index: usize,
    stride: usize,
) error{ArithmeticOverflow}!usize {
    const delta = std.math.mul(usize, index, stride) catch
        return error.ArithmeticOverflow;
    return std.math.add(usize, base, delta) catch
        return error.ArithmeticOverflow;
}

pub fn tableRange(
    bytes: []const u8,
    offset: u64,
    count: u64,
    stride: u64,
) Error![]const u8 {
    const size = std.math.mul(u64, count, stride) catch
        return error.ArithmeticOverflow;
    return range(bytes, offset, size);
}

pub fn read16(bytes: []const u8, offset: u64) Error!u16 {
    const value = try range(bytes, offset, @sizeOf(u16));
    return std.mem.readInt(u16, value[0..2], .little);
}

pub fn readI16(bytes: []const u8, offset: u64) Error!i16 {
    return @bitCast(try read16(bytes, offset));
}

pub fn read32(bytes: []const u8, offset: u64) Error!u32 {
    const value = try range(bytes, offset, @sizeOf(u32));
    return std.mem.readInt(u32, value[0..4], .little);
}

pub fn readI32(bytes: []const u8, offset: u64) Error!i32 {
    return @bitCast(try read32(bytes, offset));
}

pub fn read64(bytes: []const u8, offset: u64) Error!u64 {
    const value = try range(bytes, offset, @sizeOf(u64));
    return std.mem.readInt(u64, value[0..8], .little);
}

pub fn cString(
    table: []const u8,
    raw_offset: u64,
    length_max: usize,
) Error![]const u8 {
    const offset = std.math.cast(usize, raw_offset) orelse
        return error.StringOffsetInvalid;
    if (offset >= table.len) return error.StringOffsetInvalid;
    var length: usize = 0;
    while (length < length_max and
        length < table.len - offset) : (length += 1)
    {
        if (table[offset + length] == 0) {
            return table[offset..][0..length];
        }
    }
    if (length == length_max) return error.NameCapacityExceeded;
    return error.UnterminatedString;
}

pub fn inlineName(bytes: []const u8) []const u8 {
    std.debug.assert(bytes.len <= 8);
    var length: usize = 0;
    while (length < bytes.len and length < 8) : (length += 1) {
        if (bytes[length] == 0) return bytes[0..length];
    }
    std.debug.assert(length == bytes.len);
    return bytes;
}

pub fn coffSectionName(
    raw_inline: []const u8,
    strings: []const u8,
    length_max: usize,
) Error![]const u8 {
    std.debug.assert(raw_inline.len == 8);
    if (raw_inline[0] != '/' or strings.len == 0) {
        return inlineName(raw_inline);
    }
    var offset: u32 = 0;
    var index: usize = 1;
    while (index < raw_inline.len and index < 8) : (index += 1) {
        const byte = raw_inline[index];
        if (byte == 0) break;
        if (byte < '0' or byte > '9') {
            return error.StringOffsetInvalid;
        }
        offset = std.math.mul(u32, offset, 10) catch
            return error.ArithmeticOverflow;
        offset = std.math.add(u32, offset, byte - '0') catch
            return error.ArithmeticOverflow;
    }
    if (index == 1 or offset < 4) return error.StringOffsetInvalid;
    return cString(strings, offset, length_max);
}

pub fn coffSymbolName(
    raw_name: []const u8,
    strings: []const u8,
    length_max: usize,
) Error![]const u8 {
    std.debug.assert(raw_name.len == 8);
    if (std.mem.readInt(u32, raw_name[0..4], .little) == 0) {
        const offset = std.mem.readInt(u32, raw_name[4..8], .little);
        if (offset < 4) return error.StringOffsetInvalid;
        return cString(strings, offset, length_max);
    }
    return inlineName(raw_name);
}
