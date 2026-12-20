const std = @import("std");

pub fn within(bytes: []const u8, offset: u64, size: u64) bool {
    return offset <= bytes.len and size <= bytes.len - offset;
}

pub fn read16(bytes: []const u8, offset: u64) u16 {
    return std.mem.readInt(u16, bytes[@intCast(offset)..][0..2], .little);
}

pub fn read32(bytes: []const u8, offset: u64) u32 {
    return std.mem.readInt(u32, bytes[@intCast(offset)..][0..4], .little);
}

pub fn read64(bytes: []const u8, offset: u64) u64 {
    return std.mem.readInt(u64, bytes[@intCast(offset)..][0..8], .little);
}
