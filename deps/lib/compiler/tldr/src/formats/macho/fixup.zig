const std = @import("std");
const root = @import("../../root.zig");

pub const instruction_bytes = 4;
pub const CellKind = enum { rebase, bind };

pub const stub_bytes = 12;

pub fn branch(original: u32, place: u64, target: u64) root.Error!u32 {
    if (original & 0x7c000000 != 0x14000000) return error.UnsupportedRelocation;
    const delta: i128 = @as(i128, target) - @as(i128, place);
    if (@mod(delta, 4) != 0 or delta < -134217728 or delta > 134217724) return error.RelocationOverflow;
    const words: i26 = @intCast(@divExact(delta, 4));
    return (original & 0xfc000000) | @as(u32, @as(u26, @bitCast(words)));
}

pub fn page(original: u32, place: u64, target: u64) root.Error!u32 {
    if (original & 0x9f000000 != 0x90000000) return error.UnsupportedRelocation;
    const pages: i128 = @as(i128, target >> 12) - @as(i128, place >> 12);
    if (pages < -1048576 or pages > 1048575) return error.RelocationOverflow;
    const field: u21 = @bitCast(@as(i21, @intCast(pages)));
    return (original & 0x9f00001f) | (@as(u32, field & 3) << 29) | (@as(u32, field >> 2) << 5);
}

pub fn pageOffset(original: u32, target: u64) root.Error!u32 {
    const low: u32 = @intCast(target & 0xfff);
    const cleared = original & ~@as(u32, 0x003ffc00);
    if (original & 0x7fc00000 == 0x11000000) return cleared | (low << 10);
    if (original & 0x3b000000 != 0x39000000) return error.UnsupportedRelocation;
    const wide = original & 0x04800000 == 0x04800000;
    const scale: u5 = if (wide) 4 else @intCast(original >> 30);
    if (wide and original >> 30 != 0) return error.UnsupportedRelocation;
    if (low & ((@as(u32, 1) << scale) - 1) != 0) return error.InvalidAlignment;
    return cleared | ((low >> scale) << 10);
}

pub fn cellOffset(original: u32, cell: u64) root.Error!u32 {
    if (original & 0xffc00000 != 0xf9400000) return error.UnsupportedRelocation;
    return pageOffset(original, cell);
}

pub fn descriptorOffset(original: u32, descriptor: u64) root.Error!u32 {
    if (original & 0xfffffc00 != 0xf9400000) return error.UnsupportedRelocation;
    return 0x91000000 | (@as(u32, @intCast(descriptor & 0xfff)) << 10) | (original & 0x3ff);
}

pub fn stub(place: u64, cell: u64) root.Error![3]u32 {
    return .{ try page(0x90000010, place, cell), try cellOffset(0xf9400210, cell), 0xd61f0200 };
}

pub fn word(bytes: []const u8, offset: usize) u32 {
    std.debug.assert(offset <= bytes.len and bytes.len - offset >= instruction_bytes);
    return std.mem.readInt(u32, bytes[offset..][0..instruction_bytes], .little);
}

pub fn putWord(bytes: []u8, offset: usize, value: u32) void {
    std.mem.writeInt(u32, bytes[offset..][0..instruction_bytes], value, .little);
}

pub fn appendUleb(allocator: std.mem.Allocator, bytes: *std.ArrayListUnmanaged(u8), value: u64) root.Error!void {
    var remaining = value;
    for (0..10) |_| {
        const byte: u8 = @truncate(remaining & 0x7f);
        remaining >>= 7;
        try bytes.append(allocator, byte | if (remaining == 0) @as(u8, 0) else 0x80);
        if (remaining == 0) return;
    }
    unreachable;
}
