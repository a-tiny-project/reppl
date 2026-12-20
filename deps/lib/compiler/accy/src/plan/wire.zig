const std = @import("std");

pub const Error = error{
    InvalidArtifact,
    Truncated,
    TrailingBytes,
    LimitExceeded,
    OutOfMemory,
};

pub const ByteWriter = struct {
    bytes: std.ArrayListUnmanaged(u8) = .empty,

    pub fn deinit(self: *ByteWriter, allocator: std.mem.Allocator) void {
        self.bytes.deinit(allocator);
        self.* = .{};
    }

    pub fn toOwnedSlice(self: *ByteWriter, allocator: std.mem.Allocator) ![]u8 {
        return self.bytes.toOwnedSlice(allocator);
    }

    pub fn writeRaw(self: *ByteWriter, allocator: std.mem.Allocator, data: []const u8) !void {
        try self.bytes.appendSlice(allocator, data);
    }

    pub fn writeU8(self: *ByteWriter, allocator: std.mem.Allocator, value: u8) !void {
        try self.bytes.append(allocator, value);
    }

    pub fn writeBool(self: *ByteWriter, allocator: std.mem.Allocator, value: bool) !void {
        try self.writeU8(allocator, @intFromBool(value));
    }

    pub fn writeU32(self: *ByteWriter, allocator: std.mem.Allocator, value: u32) !void {
        var encoded: [4]u8 = undefined;
        std.mem.writeInt(u32, &encoded, value, .little);
        try self.bytes.appendSlice(allocator, &encoded);
    }

    pub fn writeU64(self: *ByteWriter, allocator: std.mem.Allocator, value: u64) !void {
        var encoded: [8]u8 = undefined;
        std.mem.writeInt(u64, &encoded, value, .little);
        try self.bytes.appendSlice(allocator, &encoded);
    }

    pub fn writeI64(self: *ByteWriter, allocator: std.mem.Allocator, value: i64) !void {
        try self.writeU64(allocator, @bitCast(value));
    }

    pub fn writeLengthPrefixedBytes(
        self: *ByteWriter,
        allocator: std.mem.Allocator,
        data: []const u8,
    ) !void {
        const len = std.math.cast(u32, data.len) orelse return error.InvalidArtifact;
        try self.writeU32(allocator, len);
        try self.bytes.appendSlice(allocator, data);
    }
};

pub const ByteReader = struct {
    bytes: []const u8,
    offset: usize = 0,

    pub fn remaining(self: ByteReader) usize {
        return self.bytes.len - self.offset;
    }

    pub fn atEnd(self: ByteReader) bool {
        return self.offset == self.bytes.len;
    }

    pub fn expectDone(self: ByteReader) Error!void {
        if (!self.atEnd()) return error.TrailingBytes;
    }

    pub fn readRaw(self: *ByteReader, count: usize) Error![]const u8 {
        if (count > self.remaining()) return error.Truncated;
        const start = self.offset;
        self.offset += count;
        return self.bytes[start..self.offset];
    }

    pub fn readU8(self: *ByteReader) Error!u8 {
        const slice = try self.readRaw(1);
        return slice[0];
    }

    pub fn readBool(self: *ByteReader) Error!bool {
        return switch (try self.readU8()) {
            0 => false,
            1 => true,
            else => error.InvalidArtifact,
        };
    }

    pub fn readU32(self: *ByteReader) Error!u32 {
        const slice = try self.readRaw(4);
        return std.mem.readInt(u32, slice[0..4], .little);
    }

    pub fn readU64(self: *ByteReader) Error!u64 {
        const slice = try self.readRaw(8);
        return std.mem.readInt(u64, slice[0..8], .little);
    }

    pub fn readI64(self: *ByteReader) Error!i64 {
        return @bitCast(try self.readU64());
    }

    pub fn readLengthPrefixedBytes(self: *ByteReader, max_len: usize) Error![]const u8 {
        const len: usize = try self.readU32();
        if (len > max_len) return error.LimitExceeded;
        return self.readRaw(len);
    }
};

pub const Fnv1a64 = struct {
    state: u64 = 14695981039346656037,

    pub fn updateBytes(self: *Fnv1a64, bytes: []const u8) void {
        for (bytes) |byte| {
            self.state = (self.state ^ byte) *% 1099511628211;
        }
    }

    pub fn updateLengthPrefixedBytes(self: *Fnv1a64, bytes: []const u8) void {
        self.updateU64(bytes.len);
        self.updateBytes(bytes);
    }

    pub fn updateU8(self: *Fnv1a64, value: u8) void {
        self.state = (self.state ^ value) *% 1099511628211;
    }

    pub fn updateBool(self: *Fnv1a64, value: bool) void {
        self.updateU8(@intFromBool(value));
    }

    pub fn updateU32(self: *Fnv1a64, value: u32) void {
        var encoded: [4]u8 = undefined;
        std.mem.writeInt(u32, &encoded, value, .little);
        self.updateBytes(&encoded);
    }

    pub fn updateU64(self: *Fnv1a64, value: u64) void {
        var encoded: [8]u8 = undefined;
        std.mem.writeInt(u64, &encoded, value, .little);
        self.updateBytes(&encoded);
    }

    pub fn updateI64(self: *Fnv1a64, value: i64) void {
        self.updateU64(@bitCast(value));
    }

    pub fn finish(self: Fnv1a64) u64 {
        return self.state;
    }
};

pub fn fnv1a64(bytes: []const u8) u64 {
    var hasher = Fnv1a64{};
    hasher.updateBytes(bytes);
    return hasher.finish();
}

pub fn comptimeFnv1a64(comptime text: []const u8) u64 {
    @setEvalBranchQuota(1_000_000);
    var hash: u64 = 14695981039346656037;
    for (text) |byte| hash = (hash ^ byte) *% 1099511628211;
    return hash;
}

pub fn schemaDefinition(comptime T: type) []const u8 {
    return switch (@typeInfo(T)) {
        .void => "void",
        .bool => "bool8",
        .int => |info| std.fmt.comptimePrint("{s}{d}", .{ @tagName(info.signedness), info.bits }),
        .optional => |info| "optional(" ++ schemaDefinition(info.child) ++ ")",
        .array => |info| std.fmt.comptimePrint("array{d}(", .{info.len}) ++ schemaDefinition(info.child) ++ ")",
        .pointer => |info| if (info.size == .slice and info.sentinel_ptr == null)
            "slice(" ++ schemaDefinition(info.child) ++ ")"
        else
            @compileError("Nonportable pointer in schema"),
        .@"enum" => |info| result: {
            var text: []const u8 = "enum{";
            for (info.field_names, info.field_values) |name, value| {
                text = text ++ std.fmt.comptimePrint("{s}={d};", .{ name, value });
            }
            break :result text ++ "}";
        },
        .@"struct" => |info| result: {
            var text: []const u8 = "struct{";
            for (info.field_names, info.field_types) |name, Field| {
                text = text ++ name ++ ":" ++ schemaDefinition(Field) ++ ";";
            }
            break :result text ++ "}";
        },
        else => @compileError("Unsupported schema type " ++ @typeName(T)),
    };
}
