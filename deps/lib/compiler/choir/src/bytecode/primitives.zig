const std = @import("std");

pub const DialectEntry = struct {
    name: []const u8,
    version: u32,
    flags: u32,
};

pub const TypeKind = enum(u8) {
    dialect = 0,
    builtin_scalar = 1,
    dialect_only = 2,
};

pub const BuiltinScalarKind = enum(u8) {
    index = 0,
    bool_ = 1,
    integer = 2,
    float_ = 3,
};

pub fn builtinScalarName(kind: BuiltinScalarKind, width: u8) ?[]const u8 {
    return switch (kind) {
        .index => "arith.index",
        .bool_ => "arith.bool",
        .integer => switch (width) {
            8 => "arith.i8",
            16 => "arith.i16",
            32 => "arith.i32",
            64 => "arith.i64",
            else => null,
        },
        .float_ => switch (width) {
            16 => "arith.f16",
            32 => "arith.f32",
            64 => "arith.f64",
            else => null,
        },
    };
}

pub const AttrKind = enum(u8) {
    dialect = 0,
    integer = 1,
    float_ = 2,
    bool_ = 3,
    string = 4,
    type_list = 5,
    string_list = 6,
    symbol_ref = 7,
    array = 8,
};

pub const LocationKind = enum(u8) {
    unknown = 0,
    file = 1,
    name = 2,
    fused = 3,
    call_site = 4,
    file_range = 5,
};

pub const Reader = struct {
    bytes: []const u8,
    offset: usize,

    pub fn init(bytes: []const u8) Reader {
        return .{ .bytes = bytes, .offset = 0 };
    }

    pub fn readByte(self: *Reader) !u8 {
        if (self.offset >= self.bytes.len) return error.EndOfStream;
        const value = self.bytes[self.offset];
        self.offset += 1;
        return value;
    }

    pub fn readBytes(self: *Reader, len: usize) ![]const u8 {
        if (len > self.bytes.len - self.offset) return error.EndOfStream;
        const end = self.offset + len;
        const slice = self.bytes[self.offset..end];
        self.offset = end;
        return slice;
    }

    pub fn readBytesWithLen(self: *Reader) ![]const u8 {
        const len = try self.readULEBToUsize();
        return self.readBytes(len);
    }

    pub fn readU16(self: *Reader) !u16 {
        const slice = try self.readBytes(2);
        var buf: [2]u8 = undefined;
        std.mem.copyForwards(u8, buf[0..], slice);
        return std.mem.readInt(u16, &buf, .little);
    }

    pub fn readU32(self: *Reader) !u32 {
        const slice = try self.readBytes(4);
        var buf: [4]u8 = undefined;
        std.mem.copyForwards(u8, buf[0..], slice);
        return std.mem.readInt(u32, &buf, .little);
    }

    pub fn readU64(self: *Reader) !u64 {
        const slice = try self.readBytes(8);
        var buf: [8]u8 = undefined;
        std.mem.copyForwards(u8, buf[0..], slice);
        return std.mem.readInt(u64, &buf, .little);
    }

    pub fn readULEB(self: *Reader) !u64 {
        var result: u64 = 0;
        var shift: u8 = 0;
        while (true) {
            const byte = try self.readByte();
            const payload = byte & 0x7f;
            if (shift == 63) {
                if (payload > 1) return error.InvalidLEB128;
                result |= @as(u64, payload) << 63;
            } else {
                const bit_shift: u6 = @intCast(shift);
                result |= @as(u64, payload) << bit_shift;
            }
            if ((byte & 0x80) == 0) return result;
            if (shift >= 63) return error.InvalidLEB128;
            shift += 7;
        }
    }

    pub fn readSLEB(self: *Reader) !i64 {
        var result: u64 = 0;
        var shift: u8 = 0;
        while (true) {
            const byte = try self.readByte();
            const payload = byte & 0x7f;
            if (shift == 63) {
                if (payload == 0x7f) {
                    result |= @as(u64, 1) << 63;
                } else if (payload != 0) {
                    return error.InvalidLEB128;
                }
            } else {
                const bit_shift: u6 = @intCast(shift);
                result |= @as(u64, payload) << bit_shift;
            }
            if ((byte & 0x80) == 0) {
                const used = shift + 7;
                if (used < 64 and (byte & 0x40) != 0) {
                    const sign_shift: u6 = @intCast(used);
                    result |= @as(u64, std.math.maxInt(u64)) << sign_shift;
                }
                return @bitCast(result);
            }
            if (shift >= 63) return error.InvalidLEB128;
            shift += 7;
        }
    }

    pub fn readULEBToU32(self: *Reader) !u32 {
        const value = try self.readULEB();
        if (value > std.math.maxInt(u32)) return error.InvalidTable;
        return @intCast(value);
    }

    pub fn readULEBToUsize(self: *Reader) !usize {
        const value = try self.readULEB();
        if (value > std.math.maxInt(usize)) return error.InvalidTable;
        return @intCast(value);
    }

    pub fn readCount(self: *Reader, comptime minimum_bytes: usize) !u32 {
        comptime std.debug.assert(minimum_bytes > 0);
        const count = try self.readULEBToU32();
        if (count > (self.bytes.len - self.offset) / minimum_bytes) return error.EndOfStream;
        return count;
    }

    pub fn readBool(self: *Reader) !bool {
        return switch (try self.readByte()) {
            0 => false,
            1 => true,
            else => error.InvalidTable,
        };
    }

    pub fn finish(self: Reader) !void {
        if (self.offset != self.bytes.len) return error.InvalidTable;
    }
};
