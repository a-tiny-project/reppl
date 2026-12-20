const spec = @import("root.zig");

const Entry = spec.Entry;
const Operand = spec.Operand;
const Field = spec.Field;
const Access = spec.Access;
const Implicit = spec.Implicit;
const Flags = spec.Flags;

fn x(field: Field, bits: u16, access: Access) Operand {
    return .{ .field = field, .kind = .register, .class = spec.gpr, .bits = bits, .access = access };
}

fn v(field: Field, bits: u16, access: Access) Operand {
    return .{ .field = field, .kind = .register, .class = spec.fpr, .bits = bits, .access = access };
}

fn imm(field: Field, encoded: u8) Operand {
    return .{ .field = field, .kind = .immediate, .bits = 64, .encoded = encoded, .extend = .zero };
}

fn limited(field: Field, encoded: u8, predicate: spec.machine.Predicate) Operand {
    return .{ .field = field, .kind = .immediate, .bits = 64, .encoded = encoded, .extend = .zero, .predicate = predicate };
}

fn rel(field: Field, encoded: u8, scale: u4) Operand {
    return .{ .field = field, .kind = .relative, .bits = 64, .encoded = encoded, .scale = scale };
}

fn mem(field: Field, bits: u16, access: Access) Operand {
    return .{ .field = field, .kind = .memory, .class = spec.gpr, .bits = bits, .access = access };
}

fn mask(bits: u16) Operand {
    return .{ .field = .bitmask, .kind = .immediate, .bits = bits, .encoded = @intCast(bits), .extend = .zero, .predicate = if (bits == 32) spec.bitmask32 else spec.bitmask64 };
}

const cond: Operand = .{ .field = .cond, .kind = .condition, .bits = 0 };
const cond_low: Operand = .{ .field = .cond_low, .kind = .condition, .bits = 0 };

fn addSubShift(value: i64) bool {
    return value < 3;
}

fn extendAmount(value: i64) bool {
    return value <= 4;
}

fn rshiftB(value: i64) bool {
    return value >= 1 and value <= 8;
}

fn rshiftH(value: i64) bool {
    return value >= 1 and value <= 16;
}

fn rshiftS(value: i64) bool {
    return value >= 1 and value <= 32;
}

fn rshiftD(value: i64) bool {
    return value >= 1 and value <= 64;
}

const nzcv: Flags = .{ .defined = .initMany(&.{ .n, .z, .c, .v }) };
const describing: Flags = .{ .defined = .initMany(&.{ .n, .z, .c, .v }), .zero = .result };
const selects: Flags = .{ .condition = true };
const clobbers_nzcv: Flags = .{ .undefined = .initMany(&.{ .n, .z, .c, .v }) };
const fp: spec.Features = .{ .fp = true };
const simd: spec.Features = .{ .simd = true };
const lse: spec.Features = .{ .lse = true };
const rounding: []const Implicit = &.{
    .{ .place = .{ .register = spec.fpcr }, .bits = 32, .access = .read },
    .{ .place = .{ .register = spec.fpsr }, .bits = 32, .access = .read_write },
};
const link: []const Implicit = &.{.{ .place = .{ .register = spec.lr }, .bits = 64, .access = .write }};

const widths = [_]u16{ 32, 64 };

fn sf(bits: u16) u32 {
    return @as(u32, @intFromBool(bits == 64)) << 31;
}

fn bitsFor(bits: u16, w: u8, xx: u8) u8 {
    return if (bits == 64) xx else w;
}

const addSubs = [_]struct { mnemonic: []const u8, op: u32, s: u32 }{
    .{ .mnemonic = "add", .op = 0, .s = 0 },
    .{ .mnemonic = "adds", .op = 0, .s = 1 },
    .{ .mnemonic = "sub", .op = 1, .s = 0 },
    .{ .mnemonic = "subs", .op = 1, .s = 1 },
};

const logicals = [_]struct { mnemonic: []const u8, opc: u32, n: u32 }{
    .{ .mnemonic = "and", .opc = 0, .n = 0 },
    .{ .mnemonic = "bic", .opc = 0, .n = 1 },
    .{ .mnemonic = "orr", .opc = 1, .n = 0 },
    .{ .mnemonic = "orn", .opc = 1, .n = 1 },
    .{ .mnemonic = "eor", .opc = 2, .n = 0 },
    .{ .mnemonic = "eon", .opc = 2, .n = 1 },
    .{ .mnemonic = "ands", .opc = 3, .n = 0 },
    .{ .mnemonic = "bics", .opc = 3, .n = 1 },
};

const LoadStore = struct { mnemonic: []const u8, unscaled: []const u8, size: u32, opc: u32, fpr: bool = false, reg: u16, access: u16 };

const loadStores = [_]LoadStore{
    .{ .mnemonic = "strb", .unscaled = "sturb", .size = 0, .opc = 0, .reg = 32, .access = 8 },
    .{ .mnemonic = "ldrb", .unscaled = "ldurb", .size = 0, .opc = 1, .reg = 32, .access = 8 },
    .{ .mnemonic = "ldrsb", .unscaled = "ldursb", .size = 0, .opc = 2, .reg = 64, .access = 8 },
    .{ .mnemonic = "ldrsb", .unscaled = "ldursb", .size = 0, .opc = 3, .reg = 32, .access = 8 },
    .{ .mnemonic = "strh", .unscaled = "sturh", .size = 1, .opc = 0, .reg = 32, .access = 16 },
    .{ .mnemonic = "ldrh", .unscaled = "ldurh", .size = 1, .opc = 1, .reg = 32, .access = 16 },
    .{ .mnemonic = "ldrsh", .unscaled = "ldursh", .size = 1, .opc = 2, .reg = 64, .access = 16 },
    .{ .mnemonic = "ldrsh", .unscaled = "ldursh", .size = 1, .opc = 3, .reg = 32, .access = 16 },
    .{ .mnemonic = "str", .unscaled = "stur", .size = 2, .opc = 0, .reg = 32, .access = 32 },
    .{ .mnemonic = "ldr", .unscaled = "ldur", .size = 2, .opc = 1, .reg = 32, .access = 32 },
    .{ .mnemonic = "ldrsw", .unscaled = "ldursw", .size = 2, .opc = 2, .reg = 64, .access = 32 },
    .{ .mnemonic = "str", .unscaled = "stur", .size = 3, .opc = 0, .reg = 64, .access = 64 },
    .{ .mnemonic = "ldr", .unscaled = "ldur", .size = 3, .opc = 1, .reg = 64, .access = 64 },
    .{ .mnemonic = "str", .unscaled = "stur", .size = 2, .opc = 0, .fpr = true, .reg = 32, .access = 32 },
    .{ .mnemonic = "ldr", .unscaled = "ldur", .size = 2, .opc = 1, .fpr = true, .reg = 32, .access = 32 },
    .{ .mnemonic = "str", .unscaled = "stur", .size = 3, .opc = 0, .fpr = true, .reg = 64, .access = 64 },
    .{ .mnemonic = "ldr", .unscaled = "ldur", .size = 3, .opc = 1, .fpr = true, .reg = 64, .access = 64 },
    .{ .mnemonic = "str", .unscaled = "stur", .size = 0, .opc = 2, .fpr = true, .reg = 128, .access = 128 },
    .{ .mnemonic = "ldr", .unscaled = "ldur", .size = 0, .opc = 3, .fpr = true, .reg = 128, .access = 128 },
};

fn loadStore(comptime l: LoadStore, comptime field: Field, comptime mnemonic: []const u8, comptime group: u32) Entry {
    const store = l.opc == 0 or (l.fpr and l.opc == 2);
    const rt: Operand = .{
        .field = .rt,
        .kind = .register,
        .class = if (l.fpr) spec.fpr else spec.gpr,
        .bits = l.reg,
        .access = if (store) .read else .write,
    };
    return .{
        .mnemonic = mnemonic,
        .fixed = (l.size << 30) | group | (@as(u32, @intFromBool(l.fpr)) << 26) | (l.opc << 22),
        .operands = &.{ rt, mem(field, l.access, if (store) .write else .read) },
        .features = if (l.fpr) fp else .{},
    };
}

const Pair = struct { mnemonic: []const u8, opc: u32, fpr: bool, bits: u16, load: bool };

const pairs = [_]Pair{
    .{ .mnemonic = "stp", .opc = 2, .fpr = false, .bits = 64, .load = false },
    .{ .mnemonic = "ldp", .opc = 2, .fpr = false, .bits = 64, .load = true },
    .{ .mnemonic = "stp", .opc = 1, .fpr = true, .bits = 64, .load = false },
    .{ .mnemonic = "ldp", .opc = 1, .fpr = true, .bits = 64, .load = true },
    .{ .mnemonic = "stp", .opc = 2, .fpr = true, .bits = 128, .load = false },
    .{ .mnemonic = "ldp", .opc = 2, .fpr = true, .bits = 128, .load = true },
};

fn pair(comptime p: Pair, comptime field: Field, comptime mode: u32) Entry {
    const loaded: []const spec.Distinct = if (p.load) &.{.{ .a = 0, .b = 1 }} else &.{};
    const based: []const spec.Distinct = if (field.writesBack()) &.{ .{ .a = 0, .b = 2 }, .{ .a = 1, .b = 2 } } else &.{};
    const access: Access = if (p.load) .write else .read;
    const reg: Operand = .{ .field = .rt, .kind = .register, .class = if (p.fpr) spec.fpr else spec.gpr, .bits = p.bits, .access = access };
    var second = reg;
    second.field = .rt2;
    return .{
        .mnemonic = p.mnemonic,
        .fixed = (p.opc << 30) | (0b101 << 27) | (@as(u32, @intFromBool(p.fpr)) << 26) | (mode << 23) | (@as(u32, @intFromBool(p.load)) << 22),
        .operands = &.{ reg, second, mem(field, p.bits, if (p.load) .read else .write) },
        .features = if (p.fpr) fp else .{},
        .distinct = loaded ++ based,
    };
}

const Fp = struct { mnemonic: []const u8, fixed: u32 };

fn fpTypes(comptime bits: u16) u32 {
    return if (bits == 64) 1 << 22 else 0;
}

pub const entries: []const Entry = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const Entry = &.{};
    for (widths) |w| {
        const s = sf(w);
        for (addSubs) |a| out = out ++ &[_]Entry{
            .{
                .mnemonic = a.mnemonic,
                .fixed = s | (a.op << 30) | (a.s << 29) | (0b100010 << 23),
                .operands = &.{ x(if (a.s == 1) .rd else .rd_sp, w, .write), x(.rn_sp, w, .read), imm(.imm12, 12), imm(.sh, 1) },
                .flags = if (a.s == 1) describing else .{},
            },
            .{
                .mnemonic = a.mnemonic,
                .fixed = s | (a.op << 30) | (a.s << 29) | (0b01011 << 24),
                .operands = &.{ x(.rd, w, .write), x(.rn, w, .read), x(.rm, w, .read), limited(.shift, 2, addSubShift), imm(.imm6, bitsFor(w, 5, 6)) },
                .flags = if (a.s == 1) describing else .{},
            },
        };
        for (logicals) |l| {
            if (l.n == 0) out = out ++ &[_]Entry{.{
                .mnemonic = l.mnemonic,
                .fixed = s | (l.opc << 29) | (0b100100 << 23),
                .operands = &.{ x(if (l.opc == 3) .rd else .rd_sp, w, .write), x(.rn, w, .read), mask(w) },
                .flags = if (l.opc == 3) describing else .{},
            }};
            out = out ++ &[_]Entry{.{
                .mnemonic = l.mnemonic,
                .fixed = s | (l.opc << 29) | (0b01010 << 24) | (l.n << 21),
                .operands = &.{ x(.rd, w, .write), x(.rn, w, .read), x(.rm, w, .read), imm(.shift, 2), imm(.imm6, bitsFor(w, 5, 6)) },
                .flags = if (l.opc == 3) describing else .{},
            }};
        }
        for ([_]struct { mnemonic: []const u8, opc: u32 }{ .{ .mnemonic = "movn", .opc = 0 }, .{ .mnemonic = "movz", .opc = 2 }, .{ .mnemonic = "movk", .opc = 3 } }) |m| out = out ++ &[_]Entry{.{
            .mnemonic = m.mnemonic,
            .fixed = s | (m.opc << 29) | (0b100101 << 23),
            .operands = &.{ x(.rd, w, if (m.opc == 3) .read_write else .write), imm(.imm16, 16), imm(.hw, bitsFor(w, 1, 2)) },
        }};
        for ([_]struct { mnemonic: []const u8, opc: u32 }{ .{ .mnemonic = "sbfm", .opc = 0 }, .{ .mnemonic = "bfm", .opc = 1 }, .{ .mnemonic = "ubfm", .opc = 2 } }) |m| out = out ++ &[_]Entry{.{
            .mnemonic = m.mnemonic,
            .fixed = s | (m.opc << 29) | (0b100110 << 23) | (@as(u32, @intFromBool(w == 64)) << 22),
            .operands = &.{ x(.rd, w, if (m.opc == 1) .read_write else .write), x(.rn, w, .read), imm(.immr, bitsFor(w, 5, 6)), imm(.imms, bitsFor(w, 5, 6)) },
        }};
        for ([_]struct { mnemonic: []const u8, opcode: u32 }{
            .{ .mnemonic = "udiv", .opcode = 0b000010 },
            .{ .mnemonic = "sdiv", .opcode = 0b000011 },
            .{ .mnemonic = "lslv", .opcode = 0b001000 },
            .{ .mnemonic = "lsrv", .opcode = 0b001001 },
            .{ .mnemonic = "asrv", .opcode = 0b001010 },
            .{ .mnemonic = "rorv", .opcode = 0b001011 },
        }) |d| out = out ++ &[_]Entry{.{
            .mnemonic = d.mnemonic,
            .fixed = s | (0b0011010110 << 21) | (d.opcode << 10),
            .operands = &.{ x(.rd, w, .write), x(.rn, w, .read), x(.rm, w, .read) },
        }};
        for ([_]struct { mnemonic: []const u8, o0: u32 }{ .{ .mnemonic = "madd", .o0 = 0 }, .{ .mnemonic = "msub", .o0 = 1 } }) |m| out = out ++ &[_]Entry{.{
            .mnemonic = m.mnemonic,
            .fixed = s | (0b0011011000 << 21) | (m.o0 << 15),
            .operands = &.{ x(.rd, w, .write), x(.rn, w, .read), x(.rm, w, .read), x(.ra, w, .read) },
        }};
        for ([_]struct { mnemonic: []const u8, op: u32, op2: u32 }{
            .{ .mnemonic = "csel", .op = 0, .op2 = 0 },
            .{ .mnemonic = "csinc", .op = 0, .op2 = 1 },
            .{ .mnemonic = "csinv", .op = 1, .op2 = 0 },
            .{ .mnemonic = "csneg", .op = 1, .op2 = 1 },
        }) |c| out = out ++ &[_]Entry{.{
            .mnemonic = c.mnemonic,
            .fixed = s | (c.op << 30) | (0b11010100 << 21) | (c.op2 << 10),
            .operands = &.{ x(.rd, w, .write), x(.rn, w, .read), x(.rm, w, .read), cond },
            .flags = selects,
        }};
        for ([_]struct { mnemonic: []const u8, opcode: u32 }{
            .{ .mnemonic = "rbit", .opcode = 0 },
            .{ .mnemonic = "rev16", .opcode = 1 },
            .{ .mnemonic = "rev", .opcode = if (w == 64) 3 else 2 },
            .{ .mnemonic = "clz", .opcode = 4 },
        }) |d| out = out ++ &[_]Entry{.{
            .mnemonic = d.mnemonic,
            .fixed = s | (1 << 30) | (0b11010110 << 21) | (d.opcode << 10),
            .operands = &.{ x(.rd, w, .write), x(.rn, w, .read) },
        }};
        for ([_]struct { mnemonic: []const u8, op: u32 }{ .{ .mnemonic = "cbz", .op = 0 }, .{ .mnemonic = "cbnz", .op = 1 } }) |c| out = out ++ &[_]Entry{.{
            .mnemonic = c.mnemonic,
            .fixed = s | (0b011010 << 25) | (c.op << 24),
            .operands = &.{ x(.rt, w, .read), rel(.imm19, 19, 2) },
            .control = .branch,
        }};
        out = out ++ &[_]Entry{
            .{
                .mnemonic = "fmov",
                .fixed = s | (0b0011110 << 24) | fpTypes(w) | (1 << 21) | (0b111 << 16),
                .operands = &.{ v(.rd, w, .write), x(.rn, w, .read) },
                .features = fp,
            },
            .{
                .mnemonic = "fmov",
                .fixed = s | (0b0011110 << 24) | fpTypes(w) | (1 << 21) | (0b110 << 16),
                .operands = &.{ x(.rd, w, .write), v(.rn, w, .read) },
                .features = fp,
            },
        };
        for (widths) |f| out = out ++ &[_]Entry{
            .{
                .mnemonic = "scvtf",
                .fixed = s | (0b0011110 << 24) | fpTypes(f) | (1 << 21) | (0b010 << 16),
                .operands = &.{ v(.rd, f, .write), x(.rn, w, .read) },
                .implicit = rounding,
                .features = fp,
            },
            .{
                .mnemonic = "fcvtzs",
                .fixed = s | (0b0011110 << 24) | fpTypes(f) | (1 << 21) | (0b11 << 19),
                .operands = &.{ x(.rd, w, .write), v(.rn, f, .read) },
                .implicit = rounding,
                .features = fp,
            },
        };
        for ([_]Fp{
            .{ .mnemonic = "fmul", .fixed = 0b0000 << 12 },
            .{ .mnemonic = "fdiv", .fixed = 0b0001 << 12 },
            .{ .mnemonic = "fadd", .fixed = 0b0010 << 12 },
            .{ .mnemonic = "fsub", .fixed = 0b0011 << 12 },
        }) |a| out = out ++ &[_]Entry{.{
            .mnemonic = a.mnemonic,
            .fixed = 0x1e200800 | fpTypes(w) | a.fixed,
            .operands = &.{ v(.rd, w, .write), v(.rn, w, .read), v(.rm, w, .read) },
            .implicit = rounding,
            .features = fp,
        }};
        out = out ++ &[_]Entry{
            .{
                .mnemonic = "fmov",
                .fixed = 0x1e204000 | fpTypes(w),
                .operands = &.{ v(.rd, w, .write), v(.rn, w, .read) },
                .features = fp,
            },
            .{
                .mnemonic = "fcmp",
                .fixed = 0x1e202000 | fpTypes(w),
                .operands = &.{ v(.rn, w, .read), v(.rm, w, .read) },
                .implicit = rounding,
                .flags = nzcv,
                .features = fp,
            },
            .{
                .mnemonic = "fcvt",
                .fixed = 0x1e224000 | fpTypes(bitsFor(w, 64, 32)) | (@as(u32, if (w == 64) 1 else 0) << 15),
                .operands = &.{ v(.rd, w, .write), v(.rn, bitsFor(w, 64, 32), .read) },
                .implicit = rounding,
                .features = fp,
            },
        };
    }
    out = out ++ &[_]Entry{
        .{
            .mnemonic = "add",
            .fixed = (1 << 31) | (0b01011 << 24) | (1 << 21) | (0b011 << 13),
            .operands = &.{ x(.rd_sp, 64, .write), x(.rn_sp, 64, .read), x(.rm, 64, .read), limited(.imm3, 3, extendAmount) },
            .suffix = "uxtx",
        },
        .{
            .mnemonic = "sub",
            .fixed = (1 << 31) | (1 << 30) | (0b01011 << 24) | (1 << 21) | (0b011 << 13),
            .operands = &.{ x(.rd_sp, 64, .write), x(.rn_sp, 64, .read), x(.rm, 64, .read), limited(.imm3, 3, extendAmount) },
            .suffix = "uxtx",
        },
        .{
            .mnemonic = "add",
            .fixed = (1 << 31) | (0b01011 << 24) | (1 << 21) | (0b010 << 13),
            .operands = &.{ x(.rd_sp, 64, .write), x(.rn_sp, 64, .read), x(.rm, 32, .read), limited(.imm3, 3, extendAmount) },
            .suffix = "uxtw",
        },
        .{
            .mnemonic = "sub",
            .fixed = (1 << 31) | (1 << 30) | (0b01011 << 24) | (1 << 21) | (0b010 << 13),
            .operands = &.{ x(.rd_sp, 64, .write), x(.rn_sp, 64, .read), x(.rm, 32, .read), limited(.imm3, 3, extendAmount) },
            .suffix = "uxtw",
        },
        .{
            .mnemonic = "add",
            .fixed = (1 << 31) | (0b01011 << 24) | (1 << 21) | (0b110 << 13),
            .operands = &.{ x(.rd_sp, 64, .write), x(.rn_sp, 64, .read), x(.rm, 32, .read), limited(.imm3, 3, extendAmount) },
            .suffix = "sxtw",
        },
        .{
            .mnemonic = "sub",
            .fixed = (1 << 31) | (1 << 30) | (0b01011 << 24) | (1 << 21) | (0b110 << 13),
            .operands = &.{ x(.rd_sp, 64, .write), x(.rn_sp, 64, .read), x(.rm, 32, .read), limited(.imm3, 3, extendAmount) },
            .suffix = "sxtw",
        },
        .{ .mnemonic = "smulh", .fixed = 0x9b407c00, .operands = &.{ x(.rd, 64, .write), x(.rn, 64, .read), x(.rm, 64, .read) } },
        .{ .mnemonic = "umulh", .fixed = 0x9bc07c00, .operands = &.{ x(.rd, 64, .write), x(.rn, 64, .read), x(.rm, 64, .read) } },
        .{ .mnemonic = "adr", .fixed = 0x10000000, .operands = &.{ x(.rd, 64, .write), rel(.adr, 21, 0) } },
        .{ .mnemonic = "adrp", .fixed = 0x90000000, .operands = &.{ x(.rd, 64, .write), rel(.adr, 21, 12) } },
        .{ .mnemonic = "b", .fixed = 0x14000000, .operands = &.{rel(.imm26, 26, 2)}, .control = .jump },
        .{ .mnemonic = "bl", .fixed = 0x94000000, .operands = &.{rel(.imm26, 26, 2)}, .implicit = link, .control = .call },
        .{ .mnemonic = "b", .fixed = 0x54000000, .operands = &.{ rel(.imm19, 19, 2), cond_low }, .flags = selects, .control = .branch },
        .{ .mnemonic = "br", .fixed = 0xd61f0000, .operands = &.{x(.rn, 64, .read)}, .control = .jump_indirect },
        .{ .mnemonic = "blr", .fixed = 0xd63f0000, .operands = &.{x(.rn, 64, .read)}, .implicit = link, .control = .call_indirect },
        .{ .mnemonic = "ret", .fixed = 0xd65f0000, .operands = &.{x(.rn, 64, .read)}, .control = .ret },
        .{ .mnemonic = "udf", .fixed = 0x00000000, .operands = &.{imm(.imm16_low, 16)}, .control = .trap },
        .{ .mnemonic = "brk", .fixed = 0xd4200000, .operands = &.{imm(.imm16, 16)}, .control = .trap },
        .{ .mnemonic = "svc", .fixed = 0xd4000001, .operands = &.{imm(.imm16, 16)}, .flags = clobbers_nzcv, .control = .system },
        .{ .mnemonic = "add", .fixed = 0x5ee08400, .operands = &.{ v(.rd, 64, .write), v(.rn, 64, .read), v(.rm, 64, .read) }, .features = simd },
        .{ .mnemonic = "sub", .fixed = 0x7ee08400, .operands = &.{ v(.rd, 64, .write), v(.rn, 64, .read), v(.rm, 64, .read) }, .features = simd },
        .{ .mnemonic = "eor", .fixed = 0x2e201c00, .operands = &.{ v(.rd, 64, .write), v(.rn, 64, .read), v(.rm, 64, .read) }, .features = simd, .suffix = "8b" },
        .{ .mnemonic = "eor", .fixed = 0x6e201c00, .operands = &.{ v(.rd, 128, .write), v(.rn, 128, .read), v(.rm, 128, .read) }, .features = simd, .suffix = "16b" },
    };
    for (loadStores) |l| out = out ++ &[_]Entry{
        loadStore(l, .offset, l.mnemonic, 0b111001 << 24),
        loadStore(l, .unscaled, l.unscaled, 0b111000 << 24),
    };
    for (loadStores) |l| {
        if (l.access == 128) continue;
        out = out ++ &[_]Entry{registerOffset(l)};
    }
    out = out ++ &[_]Entry{
        .{ .mnemonic = "prfm", .fixed = 0xf9800000, .operands = &.{ imm(.rt, 5), mem(.offset, 64, .read) } },
        .{ .mnemonic = "prfum", .fixed = 0xf8800000, .operands = &.{ imm(.rt, 5), mem(.unscaled, 64, .read) } },
        .{ .mnemonic = "prfm", .fixed = 0xf8a06800, .operands = &.{ imm(.rt, 5), mem(.indexed, 64, .read) } },
    };
    for (pairs) |p| out = out ++ &[_]Entry{
        pair(p, .pair, 0b010),
        pair(p, .pair_pre, 0b011),
        pair(p, .pair_post, 0b001),
    };
    break :blk out ++ additions ++ lanes ++ integers ++ quads ++ &[_]Entry{
        .{ .mnemonic = "movi", .fixed = 0x4f00e400, .operands = &.{ v(.rd, 128, .write), imm(.imm8, 8) }, .features = simd, .suffix = "16b" },
        .{ .mnemonic = "movi", .fixed = 0x4f008400, .operands = &.{ v(.rd, 128, .write), imm(.imm8, 8) }, .features = simd, .suffix = "8h" },
        .{ .mnemonic = "movi", .fixed = 0x4f000400, .operands = &.{ v(.rd, 128, .write), imm(.imm8, 8) }, .features = simd, .suffix = "4s" },
    };
};

const additions: []const Entry = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const Entry = &.{
        .{ .mnemonic = "smaddl", .fixed = 0x9b200000, .operands = &.{ x(.rd, 64, .write), x(.rn, 32, .read), x(.rm, 32, .read), x(.ra, 64, .read) } },
        .{ .mnemonic = "umaddl", .fixed = 0x9ba00000, .operands = &.{ x(.rd, 64, .write), x(.rn, 32, .read), x(.rm, 32, .read), x(.ra, 64, .read) } },
        .{ .mnemonic = "tbz", .fixed = 0x36000000, .operands = &.{ x(.rt, 64, .read), imm(.bit, 6), rel(.imm14, 14, 2) }, .control = .branch },
        .{ .mnemonic = "tbnz", .fixed = 0x37000000, .operands = &.{ x(.rt, 64, .read), imm(.bit, 6), rel(.imm14, 14, 2) }, .control = .branch },
        .{ .mnemonic = "cnt", .fixed = 0x0e205800, .operands = &.{ v(.rd, 64, .write), v(.rn, 64, .read) }, .features = simd, .suffix = "8b" },
        .{ .mnemonic = "addv", .fixed = 0x0e31b800, .operands = &.{ v(.rd, 8, .write), v(.rn, 64, .read) }, .features = simd, .suffix = "8b" },
    };
    for (widths) |w| {
        const s = sf(w);
        out = out ++ &[_]Entry{.{
            .mnemonic = "extr",
            .fixed = s | (0b00100111 << 23) | (@as(u32, @intFromBool(w == 64)) << 22),
            .operands = &.{ x(.rd, w, .write), x(.rn, w, .read), x(.rm, w, .read), imm(.imms, bitsFor(w, 5, 6)) },
        }};
        for (widths) |f| out = out ++ &[_]Entry{
            .{
                .mnemonic = "ucvtf",
                .fixed = s | (0b0011110 << 24) | fpTypes(f) | (1 << 21) | (0b011 << 16),
                .operands = &.{ v(.rd, f, .write), x(.rn, w, .read) },
                .implicit = rounding,
                .features = fp,
            },
            .{
                .mnemonic = "fcvtzu",
                .fixed = s | (0b0011110 << 24) | fpTypes(f) | (1 << 21) | (0b11 << 19) | (0b001 << 16),
                .operands = &.{ x(.rd, w, .write), v(.rn, f, .read) },
                .implicit = rounding,
                .features = fp,
            },
        };
        for ([_]Fp{
            .{ .mnemonic = "fmax", .fixed = 0b0100 << 12 },
            .{ .mnemonic = "fmin", .fixed = 0b0101 << 12 },
            .{ .mnemonic = "fmaxnm", .fixed = 0b0110 << 12 },
            .{ .mnemonic = "fminnm", .fixed = 0b0111 << 12 },
        }) |a| out = out ++ &[_]Entry{.{
            .mnemonic = a.mnemonic,
            .fixed = 0x1e200800 | fpTypes(w) | a.fixed,
            .operands = &.{ v(.rd, w, .write), v(.rn, w, .read), v(.rm, w, .read) },
            .implicit = rounding,
            .features = fp,
        }};
        for ([_]struct { mnemonic: []const u8, opcode: u32, exact: bool }{
            .{ .mnemonic = "fabs", .opcode = 0b000001, .exact = true },
            .{ .mnemonic = "fneg", .opcode = 0b000010, .exact = true },
            .{ .mnemonic = "fsqrt", .opcode = 0b000011, .exact = false },
            .{ .mnemonic = "frintn", .opcode = 0b001000, .exact = false },
            .{ .mnemonic = "frintp", .opcode = 0b001001, .exact = false },
            .{ .mnemonic = "frintm", .opcode = 0b001010, .exact = false },
            .{ .mnemonic = "frintz", .opcode = 0b001011, .exact = false },
        }) |u| out = out ++ &[_]Entry{.{
            .mnemonic = u.mnemonic,
            .fixed = 0x1e204000 | fpTypes(w) | (u.opcode << 15),
            .operands = &.{ v(.rd, w, .write), v(.rn, w, .read) },
            .implicit = if (u.exact) &.{} else rounding,
            .features = fp,
        }};
        for ([_]struct { mnemonic: []const u8, o1: u32, o0: u32 }{
            .{ .mnemonic = "fmadd", .o1 = 0, .o0 = 0 },
            .{ .mnemonic = "fmsub", .o1 = 0, .o0 = 1 },
            .{ .mnemonic = "fnmadd", .o1 = 1, .o0 = 0 },
            .{ .mnemonic = "fnmsub", .o1 = 1, .o0 = 1 },
        }) |m| out = out ++ &[_]Entry{.{
            .mnemonic = m.mnemonic,
            .fixed = 0x1f000000 | fpTypes(w) | (m.o1 << 21) | (m.o0 << 15),
            .operands = &.{ v(.rd, w, .write), v(.rn, w, .read), v(.rm, w, .read), v(.ra, w, .read) },
            .implicit = rounding,
            .features = fp,
        }};
        out = out ++ &[_]Entry{.{
            .mnemonic = "fcsel",
            .fixed = 0x1e200c00 | fpTypes(w),
            .operands = &.{ v(.rd, w, .write), v(.rn, w, .read), v(.rm, w, .read), cond },
            .flags = selects,
            .features = fp,
        }};
    }
    for ([_]struct { suffix: []const u8, size: u32, bits: u16 }{
        .{ .suffix = "b", .size = 0, .bits = 8 },
        .{ .suffix = "h", .size = 1, .bits = 16 },
        .{ .suffix = "", .size = 2, .bits = 32 },
        .{ .suffix = "", .size = 3, .bits = 64 },
    }) |a| {
        const reg: u16 = if (a.bits == 64) 64 else 32;
        out = out ++ &[_]Entry{
            .{ .mnemonic = "ldar" ++ a.suffix, .fixed = (a.size << 30) | 0x08dffc00, .operands = &.{ x(.rt, reg, .write), mem(.base, a.bits, .read) } },
            .{ .mnemonic = "stlr" ++ a.suffix, .fixed = (a.size << 30) | 0x089ffc00, .operands = &.{ x(.rt, reg, .read), mem(.base, a.bits, .write) } },
            .{ .mnemonic = "ldxr" ++ a.suffix, .fixed = (a.size << 30) | 0x085f7c00, .operands = &.{ x(.rt, reg, .write), mem(.base, a.bits, .read) } },
            .{ .mnemonic = "ldaxr" ++ a.suffix, .fixed = (a.size << 30) | 0x085ffc00, .operands = &.{ x(.rt, reg, .write), mem(.base, a.bits, .read) } },
            .{ .mnemonic = "stxr" ++ a.suffix, .fixed = (a.size << 30) | 0x08007c00, .operands = &.{ x(.rs, 32, .write), x(.rt, reg, .read), mem(.base, a.bits, .write) }, .distinct = &.{ .{ .a = 0, .b = 1 }, .{ .a = 0, .b = 2 } } },
            .{ .mnemonic = "stlxr" ++ a.suffix, .fixed = (a.size << 30) | 0x0800fc00, .operands = &.{ x(.rs, 32, .write), x(.rt, reg, .read), mem(.base, a.bits, .write) }, .distinct = &.{ .{ .a = 0, .b = 1 }, .{ .a = 0, .b = 2 } } },
        };
        for ([_]struct { suffix: []const u8, a: u32, r: u32 }{ .{ .suffix = "", .a = 0, .r = 0 }, .{ .suffix = "al", .a = 1, .r = 1 } }) |order| {
            for ([_]struct { mnemonic: []const u8, o3: u32, opc: u32 }{
                .{ .mnemonic = "ldadd", .o3 = 0, .opc = 0b000 },
                .{ .mnemonic = "ldclr", .o3 = 0, .opc = 0b001 },
                .{ .mnemonic = "ldeor", .o3 = 0, .opc = 0b010 },
                .{ .mnemonic = "ldset", .o3 = 0, .opc = 0b011 },
                .{ .mnemonic = "ldsmax", .o3 = 0, .opc = 0b100 },
                .{ .mnemonic = "ldsmin", .o3 = 0, .opc = 0b101 },
                .{ .mnemonic = "ldumax", .o3 = 0, .opc = 0b110 },
                .{ .mnemonic = "ldumin", .o3 = 0, .opc = 0b111 },
                .{ .mnemonic = "swp", .o3 = 1, .opc = 0b000 },
            }) |rmw| out = out ++ &[_]Entry{.{
                .mnemonic = rmw.mnemonic ++ order.suffix ++ a.suffix,
                .fixed = (a.size << 30) | (0b111000 << 24) | (order.a << 23) | (order.r << 22) | (1 << 21) | (rmw.o3 << 15) | (rmw.opc << 12),
                .operands = &.{ x(.rs, reg, .read), x(.rt, reg, .write), mem(.base, a.bits, .read_write) },
                .features = lse,
            }};
            out = out ++ &[_]Entry{.{
                .mnemonic = "cas" ++ order.suffix ++ a.suffix,
                .fixed = (a.size << 30) | (0b0010001 << 23) | (order.a << 22) | (1 << 21) | (order.r << 15) | (0b11111 << 10),
                .operands = &.{ x(.rs, reg, .read_write), x(.rt, reg, .read), mem(.base, a.bits, .read_write) },
                .features = lse,
            }};
        }
    }
    for ([_]struct { mnemonic: []const u8, fixed: u32 }{
        .{ .mnemonic = "dmb", .fixed = 0xd50330bf },
        .{ .mnemonic = "dsb", .fixed = 0xd503309f },
    }) |barrier| {
        for ([_][]const u8{ "osh", "nsh", "ish", "" }, 0..) |domain, scope| {
            for ([_][]const u8{ "ld", "st", "" }, 1..) |access, kind| {
                const crm: u32 = (scope << 2) | kind;
                out = out ++ &[_]Entry{.{
                    .mnemonic = barrier.mnemonic,
                    .fixed = barrier.fixed | (crm << 8),
                    .suffix = if (domain.len == 0 and access.len == 0) "sy" else domain ++ access,
                }};
            }
        }
    }
    for ([_]struct { suffix: []const u8, fixed: u32 }{
        .{ .suffix = "midr_el1", .fixed = 0xd5380000 },
        .{ .suffix = "id_aa64pfr0_el1", .fixed = 0xd5380400 },
        .{ .suffix = "id_aa64pfr1_el1", .fixed = 0xd5380420 },
        .{ .suffix = "id_aa64dfr0_el1", .fixed = 0xd5380500 },
        .{ .suffix = "id_aa64dfr1_el1", .fixed = 0xd5380520 },
        .{ .suffix = "id_aa64afr0_el1", .fixed = 0xd5380580 },
        .{ .suffix = "id_aa64afr1_el1", .fixed = 0xd53805a0 },
        .{ .suffix = "id_aa64isar0_el1", .fixed = 0xd5380600 },
        .{ .suffix = "id_aa64isar1_el1", .fixed = 0xd5380620 },
        .{ .suffix = "id_aa64mmfr0_el1", .fixed = 0xd5380700 },
        .{ .suffix = "id_aa64mmfr1_el1", .fixed = 0xd5380720 },
        .{ .suffix = "id_aa64mmfr2_el1", .fixed = 0xd5380740 },
        .{ .suffix = "ctr_el0", .fixed = 0xd53b0020 },
        .{ .suffix = "tpidr_el0", .fixed = 0xd53bd040 },
        .{ .suffix = "tpidrro_el0", .fixed = 0xd53bd060 },
        .{ .suffix = "cntfrq_el0", .fixed = 0xd53be000 },
        .{ .suffix = "cntvct_el0", .fixed = 0xd53be040 },
    }) |system| out = out ++ &[_]Entry{.{ .mnemonic = "mrs", .fixed = system.fixed, .operands = &.{x(.rt, 64, .write)}, .suffix = system.suffix }};
    for ([_]struct { mnemonic: []const u8, suffix: []const u8, fixed: u32 }{
        .{ .mnemonic = "dc", .suffix = "cvac", .fixed = 0xd50b7a20 },
        .{ .mnemonic = "dc", .suffix = "cvau", .fixed = 0xd50b7b20 },
        .{ .mnemonic = "dc", .suffix = "civac", .fixed = 0xd50b7e20 },
        .{ .mnemonic = "ic", .suffix = "ivau", .fixed = 0xd50b7520 },
    }) |maintenance| out = out ++ &[_]Entry{.{ .mnemonic = maintenance.mnemonic, .fixed = maintenance.fixed, .operands = &.{x(.rt, 64, .read)}, .suffix = maintenance.suffix }};
    out = out ++ &[_]Entry{
        .{ .mnemonic = "isb", .fixed = 0xd5033fdf },
        .{ .mnemonic = "yield", .fixed = 0xd503203f },
        .{ .mnemonic = "xpaclri", .fixed = 0xd50320ff, .implicit = &.{.{ .place = .{ .register = .{ .class = spec.gpr, .index = 30 } }, .bits = 64, .access = .read_write }} },
        .{ .mnemonic = "nop", .fixed = 0xd503201f },
        .{ .mnemonic = "mrs", .fixed = 0xd53b4400, .operands = &.{x(.rt, 64, .write)}, .implicit = &.{.{ .place = .{ .register = spec.fpcr }, .bits = 32, .access = .read }}, .features = fp, .suffix = "fpcr" },
        .{ .mnemonic = "mrs", .fixed = 0xd53b4420, .operands = &.{x(.rt, 64, .write)}, .implicit = &.{.{ .place = .{ .register = spec.fpsr }, .bits = 32, .access = .read }}, .features = fp, .suffix = "fpsr" },
        .{ .mnemonic = "msr", .fixed = 0xd51b4400, .operands = &.{x(.rt, 64, .read)}, .implicit = &.{.{ .place = .{ .register = spec.fpcr }, .bits = 32, .access = .write }}, .features = fp, .suffix = "fpcr" },
        .{ .mnemonic = "msr", .fixed = 0xd51b4420, .operands = &.{x(.rt, 64, .read)}, .implicit = &.{.{ .place = .{ .register = spec.fpsr }, .bits = 32, .access = .write }}, .features = fp, .suffix = "fpsr" },
        .{ .mnemonic = "msr", .fixed = 0xd51bd040, .operands = &.{x(.rt, 64, .read)}, .suffix = "tpidr_el0" },
    };
    break :blk out;
};

fn lane(field: Field) Operand {
    return imm(field, @intCast(field.pieces()[0].len));
}

const Arrangement = struct { suffix: []const u8, bits: u16, fixed: u32 };

const float_arrangements = [_]Arrangement{
    .{ .suffix = "2s", .bits = 64, .fixed = 0 },
    .{ .suffix = "4s", .bits = 128, .fixed = 1 << 30 },
    .{ .suffix = "2d", .bits = 128, .fixed = (1 << 30) | (1 << 22) },
};

const byte_arrangements = [_]Arrangement{
    .{ .suffix = "8b", .bits = 64, .fixed = 0 },
    .{ .suffix = "16b", .bits = 128, .fixed = 1 << 30 },
};

const Element = struct { suffix: []const u8, bits: u16, imm5: u32, to: Field, from: Field };

const float_elements = [_]Element{
    .{ .suffix = "s", .bits = 32, .imm5 = 0b00100 << 16, .to = .lane5_s, .from = .lane4_s },
    .{ .suffix = "d", .bits = 64, .imm5 = 0b01000 << 16, .to = .lane5_d, .from = .lane4_d },
};

const lanes: []const Entry = blk: {
    @setEvalBranchQuota(100_000);
    var out: []const Entry = &.{};
    for (float_arrangements) |a| {
        for ([_]struct { mnemonic: []const u8, fixed: u32 }{
            .{ .mnemonic = "fadd", .fixed = 0x0e20d400 },
            .{ .mnemonic = "fsub", .fixed = 0x0ea0d400 },
            .{ .mnemonic = "fmul", .fixed = 0x2e20dc00 },
            .{ .mnemonic = "fdiv", .fixed = 0x2e20fc00 },
            .{ .mnemonic = "fmax", .fixed = 0x0e20f400 },
            .{ .mnemonic = "fmin", .fixed = 0x0ea0f400 },
            .{ .mnemonic = "fcmeq", .fixed = 0x0e20e400 },
            .{ .mnemonic = "fcmge", .fixed = 0x2e20e400 },
            .{ .mnemonic = "fcmgt", .fixed = 0x2ea0e400 },
        }) |f| out = out ++ &[_]Entry{.{
            .mnemonic = f.mnemonic,
            .fixed = f.fixed | a.fixed,
            .operands = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read), v(.rm, a.bits, .read) },
            .implicit = rounding,
            .features = simd,
            .suffix = a.suffix,
        }};
        out = out ++ &[_]Entry{.{
            .mnemonic = "fsqrt",
            .fixed = 0x2ea1f800 | a.fixed,
            .operands = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read) },
            .implicit = rounding,
            .features = simd,
            .suffix = a.suffix,
        }};
    }
    for (float_elements) |e| {
        for (float_arrangements) |a| {
            if ((a.fixed & (1 << 22) != 0) != (e.bits == 64)) continue;
            out = out ++ &[_]Entry{
                .{ .mnemonic = "dup", .fixed = 0x0e000400 | (a.fixed & (1 << 30)) | e.imm5, .operands = &.{ v(.rd, a.bits, .write), v(.rn, 128, .read), lane(e.to) }, .features = simd, .suffix = a.suffix },
                .{ .mnemonic = "dup", .fixed = 0x0e000c00 | (a.fixed & (1 << 30)) | e.imm5, .operands = &.{ v(.rd, a.bits, .write), x(.rn, e.bits, .read) }, .features = simd, .suffix = a.suffix },
            };
        }
        out = out ++ &[_]Entry{
            .{ .mnemonic = "dup", .fixed = 0x5e000400 | e.imm5, .operands = &.{ v(.rd, e.bits, .write), v(.rn, 128, .read), lane(e.to) }, .features = simd },
            .{ .mnemonic = "ins", .fixed = 0x6e000400 | e.imm5, .operands = &.{ v(.rd, 128, .read_write), lane(e.to), v(.rn, 128, .read), lane(e.from) }, .features = simd },
        };
    }
    for (byte_arrangements) |a| for ([_]struct { mnemonic: []const u8, fixed: u32 }{
        .{ .mnemonic = "and", .fixed = 0x0e201c00 },
        .{ .mnemonic = "bic", .fixed = 0x0e601c00 },
        .{ .mnemonic = "orr", .fixed = 0x0ea01c00 },
    }) |f| {
        out = out ++ &[_]Entry{.{
            .mnemonic = f.mnemonic,
            .fixed = f.fixed | a.fixed,
            .operands = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read), v(.rm, a.bits, .read) },
            .features = simd,
            .suffix = a.suffix,
        }};
    };
    for (byte_arrangements) |a| out = out ++ &[_]Entry{
        .{ .mnemonic = "not", .fixed = 0x2e205800 | a.fixed, .operands = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read) }, .features = simd, .suffix = a.suffix },
        .{ .mnemonic = "bsl", .fixed = 0x2e601c00 | a.fixed, .operands = &.{ v(.rd, a.bits, .read_write), v(.rn, a.bits, .read), v(.rm, a.bits, .read) }, .features = simd, .suffix = a.suffix },
    };
    out = out ++ &[_]Entry{
        .{ .mnemonic = "rev16", .fixed = 0x4e201800, .operands = &.{ v(.rd, 128, .write), v(.rn, 128, .read) }, .features = simd, .suffix = "16b" },
        .{ .mnemonic = "rev32", .fixed = 0x6e200800, .operands = &.{ v(.rd, 128, .write), v(.rn, 128, .read) }, .features = simd, .suffix = "16b" },
        .{ .mnemonic = "rev64", .fixed = 0x4e200800, .operands = &.{ v(.rd, 128, .write), v(.rn, 128, .read) }, .features = simd, .suffix = "16b" },
        .{ .mnemonic = "zip1", .fixed = 0x4e003800, .operands = &.{ v(.rd, 128, .write), v(.rn, 128, .read), v(.rm, 128, .read) }, .features = simd, .suffix = "16b" },
        .{ .mnemonic = "tbl", .fixed = 0x4e000000, .operands = &.{ v(.rd, 128, .write), v(.rn, 128, .read), v(.rm, 128, .read) }, .features = simd, .suffix = "16b" },
        .{ .mnemonic = "faddp", .fixed = 0x7e70d800, .operands = &.{ v(.rd, 64, .write), v(.rn, 128, .read) }, .implicit = rounding, .features = simd, .suffix = "2d" },
    };
    for ([_]struct { suffix: []const u8, bits: u16, size: u32 }{
        .{ .suffix = "16b", .bits = 8, .size = 0 },
        .{ .suffix = "8h", .bits = 16, .size = 1 << 22 },
        .{ .suffix = "4s", .bits = 32, .size = 2 << 22 },
    }) |a| {
        for ([_]struct { mnemonic: []const u8, fixed: u32 }{
            .{ .mnemonic = "addv", .fixed = 0x4e31b800 },
            .{ .mnemonic = "smaxv", .fixed = 0x4e30a800 },
            .{ .mnemonic = "sminv", .fixed = 0x4e31a800 },
            .{ .mnemonic = "umaxv", .fixed = 0x6e30a800 },
            .{ .mnemonic = "uminv", .fixed = 0x6e31a800 },
        }) |r| out = out ++ &[_]Entry{.{
            .mnemonic = r.mnemonic,
            .fixed = r.fixed | a.size,
            .operands = &.{ v(.rd, a.bits, .write), v(.rn, 128, .read) },
            .features = simd,
            .suffix = a.suffix,
        }};
    }
    break :blk out;
};

const integer_arrangements = [_]struct { suffix: []const u8, bits: u16, fixed: u32, element: u16 }{
    .{ .suffix = "8b", .bits = 64, .fixed = 0, .element = 8 },
    .{ .suffix = "16b", .bits = 128, .fixed = 1 << 30, .element = 8 },
    .{ .suffix = "4h", .bits = 64, .fixed = 1 << 22, .element = 16 },
    .{ .suffix = "8h", .bits = 128, .fixed = (1 << 30) | (1 << 22), .element = 16 },
    .{ .suffix = "2s", .bits = 64, .fixed = 2 << 22, .element = 32 },
    .{ .suffix = "4s", .bits = 128, .fixed = (1 << 30) | (2 << 22), .element = 32 },
    .{ .suffix = "2d", .bits = 128, .fixed = (1 << 30) | (3 << 22), .element = 64 },
};

const narrow_elements = [_]Element{
    .{ .suffix = "b", .bits = 8, .imm5 = 0b00001 << 16, .to = .lane5_b, .from = .lane4_b },
    .{ .suffix = "h", .bits = 16, .imm5 = 0b00010 << 16, .to = .lane5_h, .from = .lane4_h },
};

const integers: []const Entry = blk: {
    @setEvalBranchQuota(100_000);
    var out: []const Entry = &.{};
    for (integer_arrangements) |a| {
        const operands: []const Operand = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read), v(.rm, a.bits, .read) };
        out = out ++ &[_]Entry{
            .{ .mnemonic = "add", .fixed = 0x0e208400 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "sub", .fixed = 0x2e208400 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
        };
        if (a.element != 64) out = out ++ &[_]Entry{
            .{ .mnemonic = "mul", .fixed = 0x0e209c00 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
        };
        out = out ++ &[_]Entry{
            .{ .mnemonic = "cmeq", .fixed = 0x2e208c00 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "cmgt", .fixed = 0x0e203400 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "cmge", .fixed = 0x0e203c00 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "cmhi", .fixed = 0x2e203400 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "cmhs", .fixed = 0x2e203c00 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "ushl", .fixed = 0x2e204400 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "sshl", .fixed = 0x0e204400 | a.fixed, .operands = operands, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "neg", .fixed = 0x2e20b800 | a.fixed, .operands = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read) }, .features = simd, .suffix = a.suffix },
        };
        const q = a.fixed & (1 << 30);
        const shift: struct { immh: u32, left: Operand, right: Operand } = switch (a.element) {
            8 => .{ .immh = 1 << 19, .left = imm(.lshift_b, 3), .right = limited(.rshift_b, 4, rshiftB) },
            16 => .{ .immh = 1 << 20, .left = imm(.lshift_h, 4), .right = limited(.rshift_h, 5, rshiftH) },
            32 => .{ .immh = 1 << 21, .left = imm(.lshift_s, 5), .right = limited(.rshift_s, 6, rshiftS) },
            64 => .{ .immh = 1 << 22, .left = imm(.lshift_d, 6), .right = limited(.rshift_d, 7, rshiftD) },
            else => unreachable,
        };
        out = out ++ &[_]Entry{
            .{ .mnemonic = "shl", .fixed = 0x0f005400 | q | shift.immh, .operands = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read), shift.left }, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "ushr", .fixed = 0x2f000400 | q | shift.immh, .operands = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read), shift.right }, .features = simd, .suffix = a.suffix },
            .{ .mnemonic = "sshr", .fixed = 0x0f000400 | q | shift.immh, .operands = &.{ v(.rd, a.bits, .write), v(.rn, a.bits, .read), shift.right }, .features = simd, .suffix = a.suffix },
        };
    }
    for (narrow_elements) |e| {
        for (integer_arrangements) |a| {
            if (a.element != e.bits) continue;
            const q = a.fixed & (1 << 30);
            out = out ++ &[_]Entry{
                .{ .mnemonic = "dup", .fixed = 0x0e000400 | q | e.imm5, .operands = &.{ v(.rd, a.bits, .write), v(.rn, 128, .read), lane(e.to) }, .features = simd, .suffix = a.suffix },
                .{ .mnemonic = "dup", .fixed = 0x0e000c00 | q | e.imm5, .operands = &.{ v(.rd, a.bits, .write), x(.rn, 32, .read) }, .features = simd, .suffix = a.suffix },
            };
        }
        out = out ++ &[_]Entry{
            .{ .mnemonic = "ins", .fixed = 0x6e000400 | e.imm5, .operands = &.{ v(.rd, 128, .read_write), lane(e.to), v(.rn, 128, .read), lane(e.from) }, .features = simd },
            .{ .mnemonic = "smov", .fixed = 0x0e002c00 | e.imm5, .operands = &.{ x(.rd, 32, .write), v(.rn, 128, .read), lane(e.to) }, .features = simd },
            .{ .mnemonic = "smov", .fixed = 0x4e002c00 | e.imm5, .operands = &.{ x(.rd, 64, .write), v(.rn, 128, .read), lane(e.to) }, .features = simd },
        };
    }
    out = out ++ &[_]Entry{
        .{ .mnemonic = "smov", .fixed = 0x4e002c00 | (0b00100 << 16), .operands = &.{ x(.rd, 64, .write), v(.rn, 128, .read), lane(.lane5_s) }, .features = simd },
    };
    for (narrow_elements ++ float_elements) |e| {
        const wide = e.bits == 64;
        out = out ++ &[_]Entry{
            .{ .mnemonic = "umov", .fixed = 0x0e003c00 | (if (wide) 1 << 30 else 0) | e.imm5, .operands = &.{ x(.rd, if (wide) 64 else 32, .write), v(.rn, 128, .read), lane(e.to) }, .features = simd },
            .{ .mnemonic = "ins", .fixed = 0x4e001c00 | e.imm5, .operands = &.{ v(.rd, 128, .read_write), lane(e.to), x(.rn, if (wide) 64 else 32, .read) }, .features = simd },
        };
    }
    break :blk out;
};

fn registerOffset(comptime l: LoadStore) Entry {
    return loadStore(l, .indexed, l.mnemonic, (0b111000 << 24) | (1 << 21) | (0b011 << 13) | (0b10 << 10));
}

const quads: []const Entry = blk: {
    var out: []const Entry = &.{};
    for (loadStores) |l| {
        if (l.access == 128) out = out ++ &[_]Entry{registerOffset(l)};
    }
    break :blk out;
};
