pub const Reg = u8;
pub const UniformReg = u8;
pub const Slot = u3;
pub const WaitMask = u6;

pub const max_reg: u8 = 31;
pub const max_uniform: u8 = 63;
pub const max_slot: u3 = 5;

pub const EncodeError = error{
    InvalidRegister,
    UnalignedRegisterPair,
    InvalidUniform,
    UnalignedUniformPair,
    InvalidSlot,
    InvalidImmediate,
    InvalidOffset,
    InvalidPopDepth,
    UnsupportedForm,
};

pub const SpecialReg = enum(u8) {
    lane_id = 0x82,
    warp_id = 0x85,
    tpg_x = 0x98,
    tpg_y = 0x99,
    tpg_z = 0x9a,
    tgid_x = 0x9c,
    tgid_y = 0x9d,
    tgid_z = 0x9e,
    gid_x = 0xa0,
    gid_y = 0xa1,
    gid_z = 0xa2,
    tid_x = 0xa4,
    tid_y = 0xa5,
    tid_z = 0xa6,

    pub fn is16Bit(self: SpecialReg) bool {
        return switch (self) {
            .lane_id, .warp_id, .tpg_x, .tpg_y, .tpg_z, .tid_x, .tid_y, .tid_z => true,
            .tgid_x, .tgid_y, .tgid_z, .gid_x, .gid_y, .gid_z => false,
        };
    }
};

pub const MemWidth = enum(u2) {
    u8 = 0,
    u16 = 1,
    u32 = 2,
    u64 = 3,

    pub fn deviceFmt(self: MemWidth) u8 {
        return switch (self) {
            .u8 => 0x21,
            .u16 => 0x01,
            .u32 => 0x11,
            .u64 => 0x19,
        };
    }

    pub fn deviceLoadShiftByte(self: MemWidth) u8 {
        return switch (self) {
            .u8 => 0x42,
            .u16 => 0x44,
            .u32 => 0x46,
            .u64 => 0x48,
        };
    }

    pub fn deviceStoreShiftPair(self: MemWidth) [2]u8 {
        return switch (self) {
            .u8 => .{ 0x90, 0x10 },
            .u16 => .{ 0x10, 0x11 },
            .u32 => .{ 0x90, 0x11 },
            .u64 => .{ 0x10, 0x12 },
        };
    }

    pub fn localScaleByte(self: MemWidth) u8 {
        _ = self;
        return 0x00;
    }

    pub fn localWidthByte(self: MemWidth) u8 {
        return switch (self) {
            .u8 => 0x84,
            .u16 => 0x04,
            .u32 => 0x44,
            .u64 => 0x64,
        };
    }

    pub fn localStoreByte11(self: MemWidth) u8 {
        return switch (self) {
            .u8 => 0x10,
            .u16 => 0x20,
            .u32 => 0x30,
            .u64 => 0x40,
        };
    }

    pub fn localLoadPair(self: MemWidth) [2]u8 {
        return switch (self) {
            .u8 => .{ 0x40, 0x08 },
            .u16 => .{ 0x80, 0x08 },
            .u32 => .{ 0xc0, 0x08 },
            .u64 => .{ 0x00, 0x09 },
        };
    }

    pub fn stackFmt(self: MemWidth) u8 {
        return switch (self) {
            .u8 => 0x21,
            .u16 => 0x01,
            .u32 => 0x09,
            .u64 => 0x19,
        };
    }

    pub fn stackStoreShiftByte(self: MemWidth) u8 {
        return 0x40 | (@as(u8, @backingInt(self)) << 4);
    }

    pub fn stackLoadShiftPair(self: MemWidth, discard: bool) [2]u8 {
        const base: u16 = if (discard) 0x0240 else 0x0200;
        const word: u16 = base + @as(u16, @backingInt(self)) * 0x80;
        return .{ @truncate(word), @truncate(word >> 8) };
    }

    pub fn regCount(self: MemWidth) u8 {
        return if (self == .u64) 2 else 1;
    }
};

pub const ShuffleScope = enum {
    simd,
    quad,
};

pub const ShuffleMode = enum {
    idx,
    xor,
    up,
    down,
};

pub const SimdCollectiveOp = enum {
    and_u32,
    or_u32,
    xor_u32,
    sum_i32,
    smin_i32,
    smax_i32,
    umin_u32,
    umax_u32,
    sum_f32,
    prod_f32,
    min_f32,
    max_f32,
    prefix_inclusive_sum_u32,
    prefix_inclusive_sum_f32,
};

pub const IntCmp = enum {
    eq,
    ne,
    ult,
    ule,
    ugt,
    uge,
    slt,
    sle,
    sgt,
    sge,
};

pub const FloatCmp = enum {
    eq,
    ne,
    lt,
    le,
    gt,
    ge,
};

pub const MinMaxOp = enum(u8) {
    fmax = 0,
    fmin = 1,
    umax = 4,
    umin = 5,
    smax = 6,
    smin = 7,
};

pub const AtomicOp = enum(u4) {
    add = 0,
    @"and" = 1,
    cas = 2,
    fadd = 3,
    smax = 4,
    smin = 5,
    @"or" = 6,
    sub = 11,
    umax = 12,
    umin = 13,
    xchg = 14,
    xor = 15,
};

pub const BitOp = enum(u4) {
    nor = 0b0001,
    and_not_b = 0b0010,
    not_a_and_b = 0b0100,
    not_a = 0b0101,
    xor = 0b0110,
    @"and" = 0b1000,
    copy_a = 0b1010,
    or_not_b = 0b1011,
    @"or" = 0b1110,
};

pub const UnaryFloatOp = enum {
    rint,
    floor,
    ceil,
    trunc,
    log2,
    exp2,
    rsqrt,
    sqrt_rsqrt,
    rcp,
};

pub const BarrierScope = enum {
    threadgroup,
    device,
};

pub const Encoded = struct {
    bytes: [26]u8 = @splat(0),
    len: u8 = 0,

    pub fn slice(self: *const Encoded) []const u8 {
        return self.bytes[0..self.len];
    }

    pub fn fromSlice(raw: []const u8) Encoded {
        var enc: Encoded = .{ .len = @intCast(raw.len) };
        @memcpy(enc.bytes[0..raw.len], raw);
        return enc;
    }
};

pub fn checkReg(reg: Reg) EncodeError!void {
    if (reg > max_reg) return error.InvalidRegister;
}

pub fn checkRegPair(reg: Reg) EncodeError!void {
    if (reg + 1 > max_reg) return error.InvalidRegister;
    if ((reg & 1) != 0) return error.UnalignedRegisterPair;
}

pub fn checkUniform(u: UniformReg) EncodeError!void {
    if (u > max_uniform) return error.InvalidUniform;
}

pub fn checkUniformPair(u: UniformReg) EncodeError!void {
    if (u + 1 > max_uniform) return error.InvalidUniform;
    if ((u & 1) != 0) return error.UnalignedUniformPair;
}

pub fn checkSlot(slot: Slot) EncodeError!void {
    if (slot > max_slot) return error.InvalidSlot;
}
