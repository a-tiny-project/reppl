const std = @import("std");
const assert = std.debug.assert;
const ScalarArgument = @import("launch.zig").ScalarArgument;

pub const max_push_constant_bytes: u32 = 128;

pub const max_push_constant_members: u32 = max_push_constant_bytes;

comptime {
    assert(max_push_constant_bytes <= std.math.maxInt(u8));
}

pub const Limits = struct {
    push_constant_bytes: u32 = max_push_constant_bytes,

    pub fn valid(self: Limits) bool {
        return self.push_constant_bytes % 4 == 0 and
            self.push_constant_bytes <= max_push_constant_bytes;
    }
};

pub fn pushConstantOffset(cursor: u32, byte_size: u32) u32 {
    return std.mem.alignForward(u32, cursor, byte_size);
}

pub const PushConstantMember = struct {
    offset: u32,
    byte_size: u32,
};

pub const PushConstants = struct {
    count: u8 = 0,
    byte_size: u8 = 0,
    offsets: [max_push_constant_members]u8 = @splat(0),
    sizes: [max_push_constant_members]u8 = @splat(0),

    pub fn append(
        self: *PushConstants,
        member_byte_size: u32,
        limits: Limits,
    ) error{CapabilityMismatch}!u32 {
        assert(limits.valid());
        assert(memberSizeValid(member_byte_size));
        if (self.count == max_push_constant_members) return error.CapabilityMismatch;
        const offset = pushConstantOffset(self.end(), member_byte_size);
        const block_size = std.mem.alignForward(u32, offset + member_byte_size, 4);
        if (block_size > limits.push_constant_bytes) return error.CapabilityMismatch;
        self.offsets[self.count] = @intCast(offset);
        self.sizes[self.count] = @intCast(member_byte_size);
        self.count += 1;
        self.byte_size = @intCast(block_size);
        assert(self.valid());
        return offset;
    }

    pub fn member(self: *const PushConstants, index: u32) PushConstantMember {
        assert(index < self.count);
        return .{ .offset = self.offsets[index], .byte_size = self.sizes[index] };
    }

    pub fn valid(self: *const PushConstants) bool {
        if (self.byte_size > max_push_constant_bytes or self.byte_size % 4 != 0) return false;
        var cursor: u32 = 0;
        for (self.offsets[0..self.count], self.sizes[0..self.count]) |offset, size| {
            if (!memberSizeValid(size) or offset % size != 0 or offset < cursor) return false;
            cursor = @as(u32, offset) + size;
        }
        if (std.mem.alignForward(u32, cursor, 4) != self.byte_size) return false;
        for (self.offsets[self.count..], self.sizes[self.count..]) |offset, size| {
            if (offset != 0 or size != 0) return false;
        }
        return true;
    }

    pub fn pack(
        self: *const PushConstants,
        scalars: []const ScalarArgument,
        out: *[max_push_constant_bytes]u8,
    ) error{LaunchArgumentMismatch}!u32 {
        assert(self.valid());
        if (scalars.len != self.count) return error.LaunchArgumentMismatch;
        @memset(out[0..self.byte_size], 0);
        for (scalars, 0..) |scalar, index| {
            const slot = self.member(@intCast(index));
            if (scalar.byteSize() != slot.byte_size) return error.LaunchArgumentMismatch;
            const bytes = out[slot.offset..];
            switch (scalar) {
                .i32 => |value| std.mem.writeInt(i32, bytes[0..4], value, .little),
                .u32 => |value| std.mem.writeInt(u32, bytes[0..4], value, .little),
                .f32 => |value| std.mem.writeInt(u32, bytes[0..4], @bitCast(value), .little),
                .i64 => |value| std.mem.writeInt(i64, bytes[0..8], value, .little),
                .u64 => |value| std.mem.writeInt(u64, bytes[0..8], value, .little),
                .f64 => |value| std.mem.writeInt(u64, bytes[0..8], @bitCast(value), .little),
            }
        }
        return self.byte_size;
    }

    fn end(self: *const PushConstants) u32 {
        if (self.count == 0) return 0;
        const last = self.member(self.count - 1);
        return last.offset + last.byte_size;
    }

    fn memberSizeValid(byte_size: u32) bool {
        return byte_size == 1 or byte_size == 2 or byte_size == 4 or byte_size == 8;
    }
};
