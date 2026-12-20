const spec = @import("root.zig");
const Entry = spec.Entry;
const Operand = spec.Operand;
const Field = spec.Field;
const Access = spec.Access;
const Features = spec.Features;
const RoundingMode = spec.RoundingMode;

const gpr = spec.gpr;
const fpr = spec.fpr;

fn reg(field: Field, class: u8, bits: u16, access: Access) Operand {
    return .{ .field = field, .kind = .register, .class = class, .bits = bits, .access = access };
}

fn rdX() Operand {
    return reg(.rd, gpr, 64, .write);
}

fn rdW() Operand {
    return reg(.rd, gpr, 32, .write);
}

fn rs1X() Operand {
    return reg(.rs1, gpr, 64, .read);
}

fn rs1W() Operand {
    return reg(.rs1, gpr, 32, .read);
}

fn rs2X() Operand {
    return reg(.rs2, gpr, 64, .read);
}

fn rs2W() Operand {
    return reg(.rs2, gpr, 32, .read);
}

fn fdS() Operand {
    return reg(.rd, fpr, 32, .write);
}

fn fdD() Operand {
    return reg(.rd, fpr, 64, .write);
}

fn fs1S() Operand {
    return reg(.rs1, fpr, 32, .read);
}

fn fs1D() Operand {
    return reg(.rs1, fpr, 64, .read);
}

fn fs2S() Operand {
    return reg(.rs2, fpr, 32, .read);
}

fn fs2D() Operand {
    return reg(.rs2, fpr, 64, .read);
}

fn fs3S() Operand {
    return reg(.rs3, fpr, 32, .read);
}

fn fs3D() Operand {
    return reg(.rs3, fpr, 64, .read);
}

fn simm(field: Field, encoded: u8, scale: u4) Operand {
    return .{ .field = field, .kind = .immediate, .bits = 64, .encoded = encoded, .extend = .sign, .scale = scale };
}

fn uimm(field: Field, encoded: u8) Operand {
    return .{ .field = field, .kind = .immediate, .bits = 64, .encoded = encoded, .extend = .zero };
}

fn rel(field: Field, encoded: u8, scale: u4) Operand {
    return .{ .field = field, .kind = .relative, .bits = 64, .encoded = encoded, .extend = .sign, .scale = scale };
}

fn rmOp() Operand {
    return .{ .field = .rm, .kind = .immediate, .bits = 3, .encoded = 3, .extend = .zero, .predicate = RoundingMode.valid };
}

fn aqrlOp() Operand {
    return .{ .field = .aqrl, .kind = .immediate, .bits = 2, .encoded = 2, .extend = .zero };
}

fn loadMem(bits: u16) Operand {
    return .{ .field = .load_mem, .kind = .memory, .bits = bits, .access = .read };
}

fn storeMem(bits: u16) Operand {
    return .{ .field = .store_mem, .kind = .memory, .bits = bits, .access = .write };
}

fn amoMem(bits: u16) Operand {
    return .{ .field = .amo_mem, .kind = .memory, .bits = bits, .access = .read_write };
}

fn rWord(opcode: u7, funct3: u3, funct7: u7) u32 {
    return @as(u32, opcode) | (@as(u32, funct3) << 12) | (@as(u32, funct7) << 25);
}

fn iWord(opcode: u7, funct3: u3) u32 {
    return @as(u32, opcode) | (@as(u32, funct3) << 12);
}

fn amoWord(funct5: u5, funct3: u3) u32 {
    return 0x2f | (@as(u32, funct3) << 12) | (@as(u32, funct5) << 27);
}

fn fpWord(funct5: u5, fmt: u2, funct3: u3, rs2: u5) u32 {
    return 0x53 | (@as(u32, funct3) << 12) | (@as(u32, rs2) << 20) | (@as(u32, fmt) << 25) | (@as(u32, funct5) << 27);
}

fn rOp(mnemonic: []const u8, opcode: u7, funct3: u3, funct7: u7, features: Features) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = rWord(opcode, funct3, funct7),
        .operands = &.{ rdX(), rs1X(), rs2X() },
        .features = features,
    };
}

fn rOpW(mnemonic: []const u8, opcode: u7, funct3: u3, funct7: u7, features: Features) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = rWord(opcode, funct3, funct7),
        .operands = &.{ rdW(), rs1W(), rs2W() },
        .features = features,
    };
}

fn branchOp(mnemonic: []const u8, funct3: u3) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = iWord(0x63, funct3),
        .operands = &.{ rs1X(), rs2X(), rel(.bimm12, 12, 1) },
        .control = .branch,
    };
}

fn amoEntry(mnemonic: []const u8, funct5: u5, funct3: u3, bits: u16) Entry {
    const rd = if (bits == 32) rdW() else rdX();
    const rs2 = if (bits == 32) rs2W() else rs2X();
    return .{
        .mnemonic = mnemonic,
        .fixed = amoWord(funct5, funct3),
        .operands = &.{ rd, rs2, amoMem(bits), aqrlOp() },
        .features = .{ .a = true },
    };
}

fn fpArithS(mnemonic: []const u8, funct5: u5) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = fpWord(funct5, 0, 0, 0),
        .operands = &.{ fdS(), fs1S(), fs2S(), rmOp() },
        .features = .{ .f = true },
    };
}

fn fpArithD(mnemonic: []const u8, funct5: u5) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = fpWord(funct5, 1, 0, 0),
        .operands = &.{ fdD(), fs1D(), fs2D(), rmOp() },
        .features = .{ .d = true },
    };
}

fn fpFmaS(mnemonic: []const u8, opcode: u7) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = @as(u32, opcode) | (@as(u32, 0) << 25),
        .operands = &.{ fdS(), fs1S(), fs2S(), fs3S(), rmOp() },
        .features = .{ .f = true },
    };
}

fn fpFmaD(mnemonic: []const u8, opcode: u7) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = @as(u32, opcode) | (@as(u32, 1) << 25),
        .operands = &.{ fdD(), fs1D(), fs2D(), fs3D(), rmOp() },
        .features = .{ .d = true },
    };
}

fn fpBinFixedS(mnemonic: []const u8, funct5: u5, funct3: u3) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = fpWord(funct5, 0, funct3, 0),
        .operands = &.{ fdS(), fs1S(), fs2S() },
        .features = .{ .f = true },
    };
}

fn fpBinFixedD(mnemonic: []const u8, funct5: u5, funct3: u3) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = fpWord(funct5, 1, funct3, 0),
        .operands = &.{ fdD(), fs1D(), fs2D() },
        .features = .{ .d = true },
    };
}

fn fpCmpS(mnemonic: []const u8, funct3: u3) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = fpWord(0b10100, 0, funct3, 0),
        .operands = &.{ rdX(), fs1S(), fs2S() },
        .features = .{ .f = true },
    };
}

fn fpCmpD(mnemonic: []const u8, funct3: u3) Entry {
    return .{
        .mnemonic = mnemonic,
        .fixed = fpWord(0b10100, 1, funct3, 0),
        .operands = &.{ rdX(), fs1D(), fs2D() },
        .features = .{ .d = true },
    };
}

pub const entries: []const Entry = blk: {
    @setEvalBranchQuota(100_000);
    break :blk &.{
        .{ .mnemonic = "lui", .fixed = 0x37, .operands = &.{ rdX(), simm(.imm20, 20, 12) } },
        .{ .mnemonic = "auipc", .fixed = 0x17, .operands = &.{ rdX(), rel(.imm20, 20, 12) } },
        .{ .mnemonic = "jal", .fixed = 0x6f, .operands = &.{ rdX(), rel(.jimm20, 20, 1) }, .control = .jump },
        .{ .mnemonic = "jalr", .fixed = iWord(0x67, 0), .operands = &.{ rdX(), rs1X(), simm(.imm12, 12, 0) }, .control = .jump_indirect },

        branchOp("beq", 0b000),
        branchOp("bne", 0b001),
        branchOp("blt", 0b100),
        branchOp("bge", 0b101),
        branchOp("bltu", 0b110),
        branchOp("bgeu", 0b111),

        .{ .mnemonic = "lb", .fixed = iWord(0x03, 0b000), .operands = &.{ rdX(), loadMem(8) } },
        .{ .mnemonic = "lh", .fixed = iWord(0x03, 0b001), .operands = &.{ rdX(), loadMem(16) } },
        .{ .mnemonic = "lw", .fixed = iWord(0x03, 0b010), .operands = &.{ rdX(), loadMem(32) } },
        .{ .mnemonic = "ld", .fixed = iWord(0x03, 0b011), .operands = &.{ rdX(), loadMem(64) } },
        .{ .mnemonic = "lbu", .fixed = iWord(0x03, 0b100), .operands = &.{ rdX(), loadMem(8) } },
        .{ .mnemonic = "lhu", .fixed = iWord(0x03, 0b101), .operands = &.{ rdX(), loadMem(16) } },
        .{ .mnemonic = "lwu", .fixed = iWord(0x03, 0b110), .operands = &.{ rdX(), loadMem(32) } },

        .{ .mnemonic = "sb", .fixed = iWord(0x23, 0b000), .operands = &.{ rs2X(), storeMem(8) } },
        .{ .mnemonic = "sh", .fixed = iWord(0x23, 0b001), .operands = &.{ rs2X(), storeMem(16) } },
        .{ .mnemonic = "sw", .fixed = iWord(0x23, 0b010), .operands = &.{ rs2X(), storeMem(32) } },
        .{ .mnemonic = "sd", .fixed = iWord(0x23, 0b011), .operands = &.{ rs2X(), storeMem(64) } },

        .{ .mnemonic = "addi", .fixed = iWord(0x13, 0b000), .operands = &.{ rdX(), rs1X(), simm(.imm12, 12, 0) } },
        .{ .mnemonic = "slti", .fixed = iWord(0x13, 0b010), .operands = &.{ rdX(), rs1X(), simm(.imm12, 12, 0) } },
        .{ .mnemonic = "sltiu", .fixed = iWord(0x13, 0b011), .operands = &.{ rdX(), rs1X(), simm(.imm12, 12, 0) } },
        .{ .mnemonic = "xori", .fixed = iWord(0x13, 0b100), .operands = &.{ rdX(), rs1X(), simm(.imm12, 12, 0) } },
        .{ .mnemonic = "ori", .fixed = iWord(0x13, 0b110), .operands = &.{ rdX(), rs1X(), simm(.imm12, 12, 0) } },
        .{ .mnemonic = "andi", .fixed = iWord(0x13, 0b111), .operands = &.{ rdX(), rs1X(), simm(.imm12, 12, 0) } },
        .{ .mnemonic = "slli", .fixed = iWord(0x13, 0b001), .operands = &.{ rdX(), rs1X(), uimm(.shamt6, 6) } },
        .{ .mnemonic = "srli", .fixed = iWord(0x13, 0b101), .operands = &.{ rdX(), rs1X(), uimm(.shamt6, 6) } },
        .{ .mnemonic = "srai", .fixed = iWord(0x13, 0b101) | (0x10 << 26), .operands = &.{ rdX(), rs1X(), uimm(.shamt6, 6) } },

        .{ .mnemonic = "addiw", .fixed = iWord(0x1b, 0b000), .operands = &.{ rdW(), rs1W(), simm(.imm12, 12, 0) } },
        .{ .mnemonic = "slliw", .fixed = rWord(0x1b, 0b001, 0b0000000), .operands = &.{ rdW(), rs1W(), uimm(.shamt5, 5) } },
        .{ .mnemonic = "srliw", .fixed = rWord(0x1b, 0b101, 0b0000000), .operands = &.{ rdW(), rs1W(), uimm(.shamt5, 5) } },
        .{ .mnemonic = "sraiw", .fixed = rWord(0x1b, 0b101, 0b0100000), .operands = &.{ rdW(), rs1W(), uimm(.shamt5, 5) } },

        rOp("add", 0x33, 0b000, 0b0000000, .{ .i = true }),
        rOp("sub", 0x33, 0b000, 0b0100000, .{ .i = true }),
        rOp("sll", 0x33, 0b001, 0b0000000, .{ .i = true }),
        rOp("slt", 0x33, 0b010, 0b0000000, .{ .i = true }),
        rOp("sltu", 0x33, 0b011, 0b0000000, .{ .i = true }),
        rOp("xor", 0x33, 0b100, 0b0000000, .{ .i = true }),
        rOp("srl", 0x33, 0b101, 0b0000000, .{ .i = true }),
        rOp("sra", 0x33, 0b101, 0b0100000, .{ .i = true }),
        rOp("or", 0x33, 0b110, 0b0000000, .{ .i = true }),
        rOp("and", 0x33, 0b111, 0b0000000, .{ .i = true }),

        rOpW("addw", 0x3b, 0b000, 0b0000000, .{ .i = true }),
        rOpW("subw", 0x3b, 0b000, 0b0100000, .{ .i = true }),
        rOpW("sllw", 0x3b, 0b001, 0b0000000, .{ .i = true }),
        rOpW("srlw", 0x3b, 0b101, 0b0000000, .{ .i = true }),
        rOpW("sraw", 0x3b, 0b101, 0b0100000, .{ .i = true }),

        .{ .mnemonic = "fence", .fixed = iWord(0x0f, 0b000), .operands = &.{ uimm(.fence_pred, 4), uimm(.fence_succ, 4) } },
        .{ .mnemonic = "fence.i", .fixed = iWord(0x0f, 0b001), .features = .{ .zifencei = true } },

        .{ .mnemonic = "ecall", .fixed = 0x00000073, .control = .system },
        .{ .mnemonic = "ebreak", .fixed = 0x00100073, .control = .trap },

        .{ .mnemonic = "csrrw", .fixed = iWord(0x73, 0b001), .operands = &.{ rdX(), uimm(.uimm12, 12), rs1X() }, .features = .{ .zicsr = true } },
        .{ .mnemonic = "csrrs", .fixed = iWord(0x73, 0b010), .operands = &.{ rdX(), uimm(.uimm12, 12), rs1X() }, .features = .{ .zicsr = true } },
        .{ .mnemonic = "csrrc", .fixed = iWord(0x73, 0b011), .operands = &.{ rdX(), uimm(.uimm12, 12), rs1X() }, .features = .{ .zicsr = true } },
        .{ .mnemonic = "csrrwi", .fixed = iWord(0x73, 0b101), .operands = &.{ rdX(), uimm(.uimm12, 12), uimm(.zimm5, 5) }, .features = .{ .zicsr = true } },
        .{ .mnemonic = "csrrsi", .fixed = iWord(0x73, 0b110), .operands = &.{ rdX(), uimm(.uimm12, 12), uimm(.zimm5, 5) }, .features = .{ .zicsr = true } },
        .{ .mnemonic = "csrrci", .fixed = iWord(0x73, 0b111), .operands = &.{ rdX(), uimm(.uimm12, 12), uimm(.zimm5, 5) }, .features = .{ .zicsr = true } },

        rOp("mul", 0x33, 0b000, 0b0000001, .{ .m = true }),
        rOp("mulh", 0x33, 0b001, 0b0000001, .{ .m = true }),
        rOp("mulhsu", 0x33, 0b010, 0b0000001, .{ .m = true }),
        rOp("mulhu", 0x33, 0b011, 0b0000001, .{ .m = true }),
        rOp("div", 0x33, 0b100, 0b0000001, .{ .m = true }),
        rOp("divu", 0x33, 0b101, 0b0000001, .{ .m = true }),
        rOp("rem", 0x33, 0b110, 0b0000001, .{ .m = true }),
        rOp("remu", 0x33, 0b111, 0b0000001, .{ .m = true }),

        rOpW("mulw", 0x3b, 0b000, 0b0000001, .{ .m = true }),
        rOpW("divw", 0x3b, 0b100, 0b0000001, .{ .m = true }),
        rOpW("divuw", 0x3b, 0b101, 0b0000001, .{ .m = true }),
        rOpW("remw", 0x3b, 0b110, 0b0000001, .{ .m = true }),
        rOpW("remuw", 0x3b, 0b111, 0b0000001, .{ .m = true }),

        .{ .mnemonic = "lr.w", .fixed = amoWord(0b00010, 0b010), .operands = &.{ rdW(), amoMem(32), aqrlOp() }, .features = .{ .a = true } },
        amoEntry("sc.w", 0b00011, 0b010, 32),
        amoEntry("amoswap.w", 0b00001, 0b010, 32),
        amoEntry("amoadd.w", 0b00000, 0b010, 32),
        amoEntry("amoxor.w", 0b00100, 0b010, 32),
        amoEntry("amoand.w", 0b01100, 0b010, 32),
        amoEntry("amoor.w", 0b01000, 0b010, 32),
        amoEntry("amomin.w", 0b10000, 0b010, 32),
        amoEntry("amomax.w", 0b10100, 0b010, 32),
        amoEntry("amominu.w", 0b11000, 0b010, 32),
        amoEntry("amomaxu.w", 0b11100, 0b010, 32),

        .{ .mnemonic = "lr.d", .fixed = amoWord(0b00010, 0b011), .operands = &.{ rdX(), amoMem(64), aqrlOp() }, .features = .{ .a = true } },
        amoEntry("sc.d", 0b00011, 0b011, 64),
        amoEntry("amoswap.d", 0b00001, 0b011, 64),
        amoEntry("amoadd.d", 0b00000, 0b011, 64),
        amoEntry("amoxor.d", 0b00100, 0b011, 64),
        amoEntry("amoand.d", 0b01100, 0b011, 64),
        amoEntry("amoor.d", 0b01000, 0b011, 64),
        amoEntry("amomin.d", 0b10000, 0b011, 64),
        amoEntry("amomax.d", 0b10100, 0b011, 64),
        amoEntry("amominu.d", 0b11000, 0b011, 64),
        amoEntry("amomaxu.d", 0b11100, 0b011, 64),

        .{ .mnemonic = "flw", .fixed = iWord(0x07, 0b010), .operands = &.{ fdS(), loadMem(32) }, .features = .{ .f = true } },
        .{ .mnemonic = "fsw", .fixed = iWord(0x27, 0b010), .operands = &.{ fs2S(), storeMem(32) }, .features = .{ .f = true } },
        fpFmaS("fmadd.s", 0x43),
        fpFmaS("fmsub.s", 0x47),
        fpFmaS("fnmsub.s", 0x4b),
        fpFmaS("fnmadd.s", 0x4f),
        fpArithS("fadd.s", 0b00000),
        fpArithS("fsub.s", 0b00001),
        fpArithS("fmul.s", 0b00010),
        fpArithS("fdiv.s", 0b00011),
        .{ .mnemonic = "fsqrt.s", .fixed = fpWord(0b01011, 0, 0, 0), .operands = &.{ fdS(), fs1S(), rmOp() }, .features = .{ .f = true } },
        fpBinFixedS("fsgnj.s", 0b00100, 0b000),
        fpBinFixedS("fsgnjn.s", 0b00100, 0b001),
        fpBinFixedS("fsgnjx.s", 0b00100, 0b010),
        fpBinFixedS("fmin.s", 0b00101, 0b000),
        fpBinFixedS("fmax.s", 0b00101, 0b001),
        fpCmpS("fle.s", 0b000),
        fpCmpS("flt.s", 0b001),
        fpCmpS("feq.s", 0b010),
        .{ .mnemonic = "fcvt.w.s", .fixed = fpWord(0b11000, 0, 0, 0b00000), .operands = &.{ rdW(), fs1S(), rmOp() }, .features = .{ .f = true } },
        .{ .mnemonic = "fcvt.wu.s", .fixed = fpWord(0b11000, 0, 0, 0b00001), .operands = &.{ rdW(), fs1S(), rmOp() }, .features = .{ .f = true } },
        .{ .mnemonic = "fcvt.l.s", .fixed = fpWord(0b11000, 0, 0, 0b00010), .operands = &.{ rdX(), fs1S(), rmOp() }, .features = .{ .f = true } },
        .{ .mnemonic = "fcvt.lu.s", .fixed = fpWord(0b11000, 0, 0, 0b00011), .operands = &.{ rdX(), fs1S(), rmOp() }, .features = .{ .f = true } },
        .{ .mnemonic = "fcvt.s.w", .fixed = fpWord(0b11010, 0, 0, 0b00000), .operands = &.{ fdS(), rs1W(), rmOp() }, .features = .{ .f = true } },
        .{ .mnemonic = "fcvt.s.wu", .fixed = fpWord(0b11010, 0, 0, 0b00001), .operands = &.{ fdS(), rs1W(), rmOp() }, .features = .{ .f = true } },
        .{ .mnemonic = "fcvt.s.l", .fixed = fpWord(0b11010, 0, 0, 0b00010), .operands = &.{ fdS(), rs1X(), rmOp() }, .features = .{ .f = true } },
        .{ .mnemonic = "fcvt.s.lu", .fixed = fpWord(0b11010, 0, 0, 0b00011), .operands = &.{ fdS(), rs1X(), rmOp() }, .features = .{ .f = true } },
        .{ .mnemonic = "fmv.x.w", .fixed = fpWord(0b11100, 0, 0b000, 0b00000), .operands = &.{ rdW(), fs1S() }, .features = .{ .f = true } },
        .{ .mnemonic = "fclass.s", .fixed = fpWord(0b11100, 0, 0b001, 0b00000), .operands = &.{ rdX(), fs1S() }, .features = .{ .f = true } },
        .{ .mnemonic = "fmv.w.x", .fixed = fpWord(0b11110, 0, 0b000, 0b00000), .operands = &.{ fdS(), rs1W() }, .features = .{ .f = true } },

        .{ .mnemonic = "fld", .fixed = iWord(0x07, 0b011), .operands = &.{ fdD(), loadMem(64) }, .features = .{ .d = true } },
        .{ .mnemonic = "fsd", .fixed = iWord(0x27, 0b011), .operands = &.{ fs2D(), storeMem(64) }, .features = .{ .d = true } },
        fpFmaD("fmadd.d", 0x43),
        fpFmaD("fmsub.d", 0x47),
        fpFmaD("fnmsub.d", 0x4b),
        fpFmaD("fnmadd.d", 0x4f),
        fpArithD("fadd.d", 0b00000),
        fpArithD("fsub.d", 0b00001),
        fpArithD("fmul.d", 0b00010),
        fpArithD("fdiv.d", 0b00011),
        .{ .mnemonic = "fsqrt.d", .fixed = fpWord(0b01011, 1, 0, 0), .operands = &.{ fdD(), fs1D(), rmOp() }, .features = .{ .d = true } },
        fpBinFixedD("fsgnj.d", 0b00100, 0b000),
        fpBinFixedD("fsgnjn.d", 0b00100, 0b001),
        fpBinFixedD("fsgnjx.d", 0b00100, 0b010),
        fpBinFixedD("fmin.d", 0b00101, 0b000),
        fpBinFixedD("fmax.d", 0b00101, 0b001),
        fpCmpD("fle.d", 0b000),
        fpCmpD("flt.d", 0b001),
        fpCmpD("feq.d", 0b010),
        .{ .mnemonic = "fcvt.s.d", .fixed = fpWord(0b01000, 0, 0, 0b00001), .operands = &.{ fdS(), fs1D(), rmOp() }, .features = .{ .f = true, .d = true } },
        .{ .mnemonic = "fcvt.d.s", .fixed = fpWord(0b01000, 1, 0, 0b00000), .operands = &.{ fdD(), fs1S(), rmOp() }, .features = .{ .f = true, .d = true } },
        .{ .mnemonic = "fcvt.w.d", .fixed = fpWord(0b11000, 1, 0, 0b00000), .operands = &.{ rdW(), fs1D(), rmOp() }, .features = .{ .d = true } },
        .{ .mnemonic = "fcvt.wu.d", .fixed = fpWord(0b11000, 1, 0, 0b00001), .operands = &.{ rdW(), fs1D(), rmOp() }, .features = .{ .d = true } },
        .{ .mnemonic = "fcvt.l.d", .fixed = fpWord(0b11000, 1, 0, 0b00010), .operands = &.{ rdX(), fs1D(), rmOp() }, .features = .{ .d = true } },
        .{ .mnemonic = "fcvt.lu.d", .fixed = fpWord(0b11000, 1, 0, 0b00011), .operands = &.{ rdX(), fs1D(), rmOp() }, .features = .{ .d = true } },
        .{ .mnemonic = "fcvt.d.w", .fixed = fpWord(0b11010, 1, 0, 0b00000), .operands = &.{ fdD(), rs1W(), rmOp() }, .features = .{ .d = true } },
        .{ .mnemonic = "fcvt.d.wu", .fixed = fpWord(0b11010, 1, 0, 0b00001), .operands = &.{ fdD(), rs1W(), rmOp() }, .features = .{ .d = true } },
        .{ .mnemonic = "fcvt.d.l", .fixed = fpWord(0b11010, 1, 0, 0b00010), .operands = &.{ fdD(), rs1X(), rmOp() }, .features = .{ .d = true } },
        .{ .mnemonic = "fcvt.d.lu", .fixed = fpWord(0b11010, 1, 0, 0b00011), .operands = &.{ fdD(), rs1X(), rmOp() }, .features = .{ .d = true } },
        .{ .mnemonic = "fmv.x.d", .fixed = fpWord(0b11100, 1, 0b000, 0b00000), .operands = &.{ rdX(), fs1D() }, .features = .{ .d = true } },
        .{ .mnemonic = "fclass.d", .fixed = fpWord(0b11100, 1, 0b001, 0b00000), .operands = &.{ rdX(), fs1D() }, .features = .{ .d = true } },
        .{ .mnemonic = "fmv.d.x", .fixed = fpWord(0b11110, 1, 0b000, 0b00000), .operands = &.{ fdD(), rs1X() }, .features = .{ .d = true } },
    };
};
