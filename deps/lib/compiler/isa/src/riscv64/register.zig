pub const GPR = enum(u5) {
    x0 = 0,
    x1 = 1,
    x2 = 2,
    x3 = 3,
    x4 = 4,
    x5 = 5,
    x6 = 6,
    x7 = 7,
    x8 = 8,
    x9 = 9,
    x10 = 10,
    x11 = 11,
    x12 = 12,
    x13 = 13,
    x14 = 14,
    x15 = 15,
    x16 = 16,
    x17 = 17,
    x18 = 18,
    x19 = 19,
    x20 = 20,
    x21 = 21,
    x22 = 22,
    x23 = 23,
    x24 = 24,
    x25 = 25,
    x26 = 26,
    x27 = 27,
    x28 = 28,
    x29 = 29,
    x30 = 30,
    x31 = 31,

    pub const zero: GPR = .x0;
    pub const ra: GPR = .x1;
    pub const sp: GPR = .x2;
    pub const gp: GPR = .x3;
    pub const tp: GPR = .x4;
    pub const t0: GPR = .x5;
    pub const t1: GPR = .x6;
    pub const t2: GPR = .x7;
    pub const s0: GPR = .x8;
    pub const fp: GPR = .x8;
    pub const s1: GPR = .x9;
    pub const a0: GPR = .x10;
    pub const a1: GPR = .x11;
    pub const a2: GPR = .x12;
    pub const a3: GPR = .x13;
    pub const a4: GPR = .x14;
    pub const a5: GPR = .x15;
    pub const a6: GPR = .x16;
    pub const a7: GPR = .x17;
    pub const s2: GPR = .x18;
    pub const s3: GPR = .x19;
    pub const s4: GPR = .x20;
    pub const s5: GPR = .x21;
    pub const s6: GPR = .x22;
    pub const s7: GPR = .x23;
    pub const s8: GPR = .x24;
    pub const s9: GPR = .x25;
    pub const s10: GPR = .x26;
    pub const s11: GPR = .x27;
    pub const t3: GPR = .x28;
    pub const t4: GPR = .x29;
    pub const t5: GPR = .x30;
    pub const t6: GPR = .x31;

    pub fn encoding(self: GPR) u5 {
        return @backingInt(self);
    }

    pub fn abiName(index: u5) []const u8 {
        const names = [32][]const u8{
            "zero", "ra", "sp",  "gp",  "tp", "t0", "t1", "t2",
            "s0",   "s1", "a0",  "a1",  "a2", "a3", "a4", "a5",
            "a6",   "a7", "s2",  "s3",  "s4", "s5", "s6", "s7",
            "s8",   "s9", "s10", "s11", "t3", "t4", "t5", "t6",
        };
        return names[index];
    }
};

pub const FPR = enum(u5) {
    f0 = 0,
    f1 = 1,
    f2 = 2,
    f3 = 3,
    f4 = 4,
    f5 = 5,
    f6 = 6,
    f7 = 7,
    f8 = 8,
    f9 = 9,
    f10 = 10,
    f11 = 11,
    f12 = 12,
    f13 = 13,
    f14 = 14,
    f15 = 15,
    f16 = 16,
    f17 = 17,
    f18 = 18,
    f19 = 19,
    f20 = 20,
    f21 = 21,
    f22 = 22,
    f23 = 23,
    f24 = 24,
    f25 = 25,
    f26 = 26,
    f27 = 27,
    f28 = 28,
    f29 = 29,
    f30 = 30,
    f31 = 31,

    pub const ft0: FPR = .f0;
    pub const ft1: FPR = .f1;
    pub const ft2: FPR = .f2;
    pub const ft3: FPR = .f3;
    pub const ft4: FPR = .f4;
    pub const ft5: FPR = .f5;
    pub const ft6: FPR = .f6;
    pub const ft7: FPR = .f7;
    pub const fs0: FPR = .f8;
    pub const fs1: FPR = .f9;
    pub const fa0: FPR = .f10;
    pub const fa1: FPR = .f11;
    pub const fa2: FPR = .f12;
    pub const fa3: FPR = .f13;
    pub const fa4: FPR = .f14;
    pub const fa5: FPR = .f15;
    pub const fa6: FPR = .f16;
    pub const fa7: FPR = .f17;
    pub const fs2: FPR = .f18;
    pub const fs3: FPR = .f19;
    pub const fs4: FPR = .f20;
    pub const fs5: FPR = .f21;
    pub const fs6: FPR = .f22;
    pub const fs7: FPR = .f23;
    pub const fs8: FPR = .f24;
    pub const fs9: FPR = .f25;
    pub const fs10: FPR = .f26;
    pub const fs11: FPR = .f27;
    pub const ft8: FPR = .f28;
    pub const ft9: FPR = .f29;
    pub const ft10: FPR = .f30;
    pub const ft11: FPR = .f31;

    pub fn encoding(self: FPR) u5 {
        return @backingInt(self);
    }

    pub fn abiName(index: u5) []const u8 {
        const names = [32][]const u8{
            "ft0", "ft1", "ft2",  "ft3",  "ft4", "ft5", "ft6",  "ft7",
            "fs0", "fs1", "fa0",  "fa1",  "fa2", "fa3", "fa4",  "fa5",
            "fa6", "fa7", "fs2",  "fs3",  "fs4", "fs5", "fs6",  "fs7",
            "fs8", "fs9", "fs10", "fs11", "ft8", "ft9", "ft10", "ft11",
        };
        return names[index];
    }
};

pub const RoundingMode = enum(u3) {
    rne = 0,
    rtz = 1,
    rdn = 2,
    rup = 3,
    rmm = 4,
    dyn = 7,

    pub fn valid(value: i64) bool {
        return (value >= 0 and value <= 4) or value == 7;
    }

    pub fn name(value: i64) []const u8 {
        return switch (value) {
            0 => "rne",
            1 => "rtz",
            2 => "rdn",
            3 => "rup",
            4 => "rmm",
            7 => "dyn",
            else => "invalid",
        };
    }
};
