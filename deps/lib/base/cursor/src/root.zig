const std = @import("std");

pub const quic_varint = @import("quic_varint.zig");

pub const Endian = std.builtin.Endian;
pub const ReadError = error{Truncated};
pub const WriteError = error{NoSpace};
pub const Error = ReadError || WriteError;

pub fn clipUtf8(bytes: []const u8, limit: usize) []const u8 {
    if (bytes.len <= limit) return bytes;
    var end = limit;
    while (end > 0 and (bytes[end] & 0xC0) == 0x80) end -= 1;
    return bytes[0..end];
}

pub const Read = struct {
    bytes: []const u8,
    index: usize,

    pub fn init(bytes: []const u8) Read {
        return .{ .bytes = bytes, .index = 0 };
    }

    pub fn position(self: *const Read) usize {
        std.debug.assert(self.index <= self.bytes.len);
        return self.index;
    }

    pub fn remaining(self: *const Read) usize {
        std.debug.assert(self.index <= self.bytes.len);
        return self.bytes.len - self.index;
    }

    pub fn atEnd(self: *const Read) bool {
        return self.remaining() == 0;
    }

    pub fn peek(self: *const Read, count: usize) ReadError![]const u8 {
        std.debug.assert(self.index <= self.bytes.len);
        if (count > self.bytes.len - self.index) return error.Truncated;
        return self.bytes[self.index..][0..count];
    }

    pub fn peekByte(self: *const Read) ReadError!u8 {
        return (try self.peek(1))[0];
    }

    pub fn skip(self: *Read, count: usize) ReadError!void {
        _ = try self.take(count);
    }

    pub fn take(self: *Read, count: usize) ReadError![]const u8 {
        std.debug.assert(self.index <= self.bytes.len);
        if (count > self.bytes.len - self.index) return error.Truncated;
        const start = self.index;
        self.index += count;
        std.debug.assert(self.index <= self.bytes.len);
        return self.bytes[start..self.index];
    }

    pub fn takeArray(self: *Read, comptime count: usize) ReadError!*const [count]u8 {
        const input = try self.take(count);
        return input[0..count];
    }

    pub fn slice(self: *Read, count: usize) ReadError!Read {
        return Read.init(try self.take(count));
    }

    pub fn byte(self: *Read) ReadError!u8 {
        return (try self.take(1))[0];
    }

    pub fn int(self: *Read, comptime T: type) ReadError!T {
        return self.intEndian(T, .big);
    }

    pub fn intBig(self: *Read, comptime T: type) ReadError!T {
        return self.intEndian(T, .big);
    }

    pub fn intLittle(self: *Read, comptime T: type) ReadError!T {
        return self.intEndian(T, .little);
    }

    pub fn intEndian(self: *Read, comptime T: type, endian: Endian) ReadError!T {
        comptime std.debug.assert(@typeInfo(T) == .int);
        comptime std.debug.assert(@bitSizeOf(T) > 0);
        comptime std.debug.assert(@bitSizeOf(T) % 8 == 0);
        const byte_count = @divExact(@bitSizeOf(T), 8);
        const input = try self.takeArray(byte_count);
        return std.mem.readInt(T, input, endian);
    }

    pub fn cString(self: *Read) ReadError![]const u8 {
        std.debug.assert(self.index <= self.bytes.len);
        const tail = self.bytes[self.index..];
        const end = std.mem.findScalar(u8, tail, 0) orelse return error.Truncated;
        self.index += end + 1;
        std.debug.assert(self.index <= self.bytes.len);
        return tail[0..end];
    }

    pub fn rest(self: *Read) []const u8 {
        std.debug.assert(self.index <= self.bytes.len);
        const input = self.bytes[self.index..];
        self.index = self.bytes.len;
        return input;
    }
};

pub const Write = struct {
    bytes: []u8,
    index: usize,

    pub fn init(bytes: []u8) Write {
        return .{ .bytes = bytes, .index = 0 };
    }

    pub fn position(self: *const Write) usize {
        std.debug.assert(self.index <= self.bytes.len);
        return self.index;
    }

    pub fn remaining(self: *const Write) usize {
        std.debug.assert(self.index <= self.bytes.len);
        return self.bytes.len - self.index;
    }

    pub fn reserve(self: *Write, count: usize) WriteError![]u8 {
        std.debug.assert(self.index <= self.bytes.len);
        if (count > self.bytes.len - self.index) return error.NoSpace;
        const start = self.index;
        self.index += count;
        std.debug.assert(self.index <= self.bytes.len);
        return self.bytes[start..self.index];
    }

    pub fn put(self: *Write, input: []const u8) WriteError!void {
        const target = try self.reserve(input.len);
        @memcpy(target, input);
    }

    pub fn putZeros(self: *Write, count: usize) WriteError!void {
        const target = try self.reserve(count);
        @memset(target, 0);
    }

    pub fn byte(self: *Write, value: u8) WriteError!void {
        try self.put(&.{value});
    }

    pub fn int(self: *Write, comptime T: type, value: T) WriteError!void {
        try self.intEndian(T, value, .big);
    }

    pub fn intBig(self: *Write, comptime T: type, value: T) WriteError!void {
        try self.intEndian(T, value, .big);
    }

    pub fn intLittle(self: *Write, comptime T: type, value: T) WriteError!void {
        try self.intEndian(T, value, .little);
    }

    pub fn intEndian(self: *Write, comptime T: type, value: T, endian: Endian) WriteError!void {
        comptime std.debug.assert(@typeInfo(T) == .int);
        comptime std.debug.assert(@bitSizeOf(T) > 0);
        comptime std.debug.assert(@bitSizeOf(T) % 8 == 0);
        const byte_count = @divExact(@bitSizeOf(T), 8);
        var output: [byte_count]u8 = undefined;
        std.mem.writeInt(T, &output, value, endian);
        try self.put(&output);
    }

    pub fn written(self: *const Write) []const u8 {
        std.debug.assert(self.index <= self.bytes.len);
        return self.bytes[0..self.index];
    }
};
