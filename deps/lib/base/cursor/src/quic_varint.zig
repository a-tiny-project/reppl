const std = @import("std");
const cursor = @import("root.zig");

pub const max_value: u62 = std.math.maxInt(u62);
pub const max_encoded_bytes: usize = 8;

pub const EncodeError = cursor.WriteError;
pub const DecodeError = cursor.ReadError;

pub const Decoded = struct {
    value: u62,
    length: u4,
};

pub fn encodedLength(value: u62) u4 {
    if (value <= 63) return 1;
    if (value <= 16_383) return 2;
    if (value <= 1_073_741_823) return 4;
    return 8;
}

pub fn write(value: u62, output: *cursor.Write) EncodeError!u4 {
    const length = encodedLength(value);
    switch (length) {
        1 => try output.byte(@intCast(value)),
        2 => try output.int(u16, @as(u16, @intCast(value)) | 0x4000),
        4 => try output.int(u32, @as(u32, @intCast(value)) | 0x8000_0000),
        8 => try output.int(u64, @as(u64, value) | 0xc000_0000_0000_0000),
        else => unreachable,
    }
    return length;
}

pub fn encode(value: u62, out: []u8) EncodeError!u4 {
    var output = cursor.Write.init(out);
    return write(value, &output);
}

pub fn read(input: *cursor.Read) DecodeError!Decoded {
    const first = try input.peekByte();
    const length: u4 = @as(u4, 1) << @intCast(first >> 6);
    const raw = try input.take(length);
    var value: u64 = first & 0x3f;
    for (1..max_encoded_bytes) |index| {
        if (index >= raw.len) break;
        value = (value << 8) | raw[index];
    }
    std.debug.assert(value <= max_value);
    return .{ .value = @intCast(value), .length = length };
}

pub fn decode(bytes: []const u8) DecodeError!Decoded {
    var input = cursor.Read.init(bytes);
    return read(&input);
}
