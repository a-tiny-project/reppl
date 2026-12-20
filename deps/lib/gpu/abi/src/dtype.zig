const std = @import("std");

pub const Bf16 = packed struct(u16) {
    bits: u16,

    pub fn fromF32(x: f32) Bf16 {
        const f32_bits: u32 = @bitCast(x);
        const upper: u16 = @truncate(f32_bits >> 16);
        if (f32_bits & 0x7fffffff > 0x7f800000) return .{ .bits = upper | 0x40 };
        const parity: u32 = upper & 1;
        const rounded = f32_bits +% 0x7fff +% parity;
        return .{ .bits = @truncate(rounded >> 16) };
    }

    pub fn toF32(self: Bf16) f32 {
        const widened: u32 = @as(u32, self.bits) << 16;
        return @bitCast(widened);
    }
};

pub const DType = enum(u8) {
    i1 = 0,
    i8 = 1,
    i16 = 2,
    i32 = 3,
    i64 = 4,
    u8 = 5,
    u16 = 6,
    u32 = 7,
    u64 = 8,
    f16 = 9,
    bf16 = 10,
    f32 = 11,
    f64 = 12,

    pub fn ZigType(comptime self: DType) type {
        return switch (self) {
            .i1 => bool,
            .i8 => i8,
            .i16 => i16,
            .i32 => i32,
            .i64 => i64,
            .u8 => u8,
            .u16 => u16,
            .u32 => u32,
            .u64 => u64,
            .f16 => f16,
            .bf16 => Bf16,
            .f32 => f32,
            .f64 => f64,
        };
    }

    pub fn sizeOf(self: DType) u8 {
        return switch (self) {
            inline else => |tag| @sizeOf(tag.ZigType()),
        };
    }

    pub fn alignOf(self: DType) u8 {
        return switch (self) {
            inline else => |tag| @alignOf(tag.ZigType()),
        };
    }

    pub fn name(self: DType) []const u8 {
        return @tagName(self);
    }

    pub fn isFloat(self: DType) bool {
        return switch (self) {
            .f16, .bf16, .f32, .f64 => true,
            else => false,
        };
    }

    pub fn isSignedInt(self: DType) bool {
        return switch (self) {
            .i8, .i16, .i32, .i64 => true,
            else => false,
        };
    }

    pub fn isUnsignedInt(self: DType) bool {
        return switch (self) {
            .u8, .u16, .u32, .u64 => true,
            else => false,
        };
    }

    pub fn isBool(self: DType) bool {
        return self == .i1;
    }

    pub fn isNumeric(self: DType) bool {
        return self.isFloat() or self.isSignedInt() or self.isUnsignedInt();
    }

    pub fn fromName(s: []const u8) ?DType {
        if (std.mem.eql(u8, s, "bool")) return .i1;
        inline for (
            @typeInfo(DType).@"enum".field_names,
            @typeInfo(DType).@"enum".field_values,
        ) |field_name, field_name_value| {
            const field = .{ .name = field_name, .value = field_name_value };
            if (std.mem.eql(u8, s, field.name)) return @fromBackingInt(@intCast(field.value));
        }
        return null;
    }

    pub fn fromZigType(comptime T: type) ?DType {
        inline for (
            @typeInfo(DType).@"enum".field_names,
            @typeInfo(DType).@"enum".field_values,
        ) |field_name, field_name_value| {
            const field = .{ .name = field_name, .value = field_name_value };
            const tag: DType = comptime @fromBackingInt(@intCast(field.value));
            if (T == comptime tag.ZigType()) return tag;
        }
        return null;
    }
};

pub const DTypeSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const DType) DTypeSet {
        var set: DTypeSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *DTypeSet, value: DType) void {
        self.bits |= bitForDType(value);
    }

    pub fn contains(self: DTypeSet, value: DType) bool {
        return (self.bits & bitForDType(value)) != 0;
    }

    pub fn containsAll(self: DTypeSet, required: DTypeSet) bool {
        return (self.bits & required.bits) == required.bits;
    }
};

fn bitForDType(value: DType) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

comptime {
    for (@typeInfo(DType).@"enum".field_values) |value| std.debug.assert(value < 64);
}
