const std = @import("std");
const spec = @import("root.zig");

const Entry = spec.Entry;
const Operand = spec.Operand;
const Implicit = spec.Implicit;
const Flags = spec.Flags;
const Flag = spec.Flag;
const Access = spec.Access;
const Upper = spec.Upper;
const Reg = spec.Reg;
const gpr = spec.gpr;
const xmm = spec.xmm;

fn upperFor(bits: u16) Upper {
    return if (bits < 32) .preserve else .zero;
}

fn reg(bits: u16, access: Access) Operand {
    return .{ .field = .modrm_reg, .kind = .register, .class = gpr, .bits = bits, .access = access, .upper = upperFor(bits) };
}

fn rm(bits: u16, access: Access) Operand {
    return .{ .field = .modrm_rm, .kind = .register_or_memory, .class = gpr, .bits = bits, .access = access, .upper = upperFor(bits) };
}

fn rmReg(bits: u16, access: Access) Operand {
    return .{ .field = .modrm_rm, .kind = .register, .class = gpr, .bits = bits, .access = access, .upper = upperFor(bits) };
}

fn mem(bits: u16, access: Access) Operand {
    return .{ .field = .modrm_rm, .kind = .memory, .class = gpr, .bits = bits, .access = access };
}

fn opreg(bits: u16, access: Access) Operand {
    return .{ .field = .opcode_reg, .kind = .register, .class = gpr, .bits = bits, .access = access, .upper = upperFor(bits) };
}

fn x(bits: u16, access: Access, upper: Upper) Operand {
    return .{ .field = .modrm_reg, .kind = .register, .class = xmm, .bits = bits, .access = access, .upper = upper };
}

fn xrm(bits: u16, access: Access, upper: Upper) Operand {
    return .{ .field = .modrm_rm, .kind = .register_or_memory, .class = xmm, .bits = bits, .access = access, .upper = upper };
}

fn xr(bits: u16, access: Access, upper: Upper) Operand {
    return .{ .field = .modrm_rm, .kind = .register, .class = xmm, .bits = bits, .access = access, .upper = upper };
}

fn imm(encoded: u8, bits: u16, extend: spec.Extend) Operand {
    return .{ .field = .immediate, .kind = .immediate, .bits = bits, .encoded = encoded, .extend = extend };
}

fn rel(encoded: u8) Operand {
    return .{ .field = .relative, .kind = .relative, .bits = 64, .encoded = encoded };
}

const cond: Operand = .{ .field = .opcode_condition, .kind = .condition, .bits = 0 };

fn fixed(r: Reg, bits: u16, access: Access) Implicit {
    return .{ .place = .{ .register = r }, .bits = bits, .access = access, .upper = upperFor(bits) };
}

fn stack(access: Access) Implicit {
    return .{ .place = .stack, .bits = 64, .access = access };
}

const mxcsr_rw: Implicit = .{ .place = .{ .register = spec.mxcsr }, .bits = 32, .access = .read_write };

fn set(comptime flags: []const Flag) Flags.Set {
    return .initMany(flags);
}

const status = set(&.{ .cf, .pf, .af, .zf, .sf, .of });

const arithmetic: Flags = .{ .defined = status };
const arithmetic_carry: Flags = .{ .read = set(&.{.cf}), .defined = status };
const logical: Flags = .{ .defined = set(&.{ .cf, .pf, .zf, .sf, .of }), .undefined = set(&.{.af}) };
const multiply: Flags = .{ .defined = set(&.{ .cf, .of }), .undefined = set(&.{ .pf, .af, .zf, .sf }) };
const divide: Flags = .{ .undefined = status };
const shift: Flags = .{ .defined = set(&.{ .cf, .pf, .zf, .sf }), .undefined = set(&.{ .af, .of }), .when = .count_nonzero, .zero = .result };
const condition: Flags = .{ .condition = true };

fn describing(comptime f: Flags) Flags {
    var out = f;
    out.zero = .result;
    return out;
}

const widths = [_]u16{ 32, 64 };
const word_widths = [_]u16{ 16, 32, 64 };

fn wide(bits: u16) bool {
    return bits == 64;
}

fn prefixFor(bits: u16) spec.Prefix {
    return if (bits == 16) .x66 else .none;
}

fn immBits(bits: u16) u8 {
    return if (bits == 16) 16 else 32;
}

const Alu = struct { mnemonic: []const u8, base: u8, digit: u3, writes: bool, flags: Flags };

const alus = [_]Alu{
    .{ .mnemonic = "add", .base = 0x00, .digit = 0, .writes = true, .flags = arithmetic },
    .{ .mnemonic = "or", .base = 0x08, .digit = 1, .writes = true, .flags = logical },
    .{ .mnemonic = "adc", .base = 0x10, .digit = 2, .writes = true, .flags = arithmetic_carry },
    .{ .mnemonic = "sbb", .base = 0x18, .digit = 3, .writes = true, .flags = arithmetic_carry },
    .{ .mnemonic = "and", .base = 0x20, .digit = 4, .writes = true, .flags = logical },
    .{ .mnemonic = "sub", .base = 0x28, .digit = 5, .writes = true, .flags = arithmetic },
    .{ .mnemonic = "xor", .base = 0x30, .digit = 6, .writes = true, .flags = logical },
    .{ .mnemonic = "cmp", .base = 0x38, .digit = 7, .writes = false, .flags = arithmetic },
};

fn aluForms(comptime a: Alu) []const Entry {
    const dst: Access = if (a.writes) .read_write else .read;
    const flags = if (a.writes) describing(a.flags) else a.flags;
    var out: []const Entry = &.{
        .{ .mnemonic = a.mnemonic, .encoding = .{ .opcode = a.base, .modrm = .reg }, .operands = &.{ rm(8, dst), reg(8, .read) }, .flags = flags },
        .{ .mnemonic = a.mnemonic, .encoding = .{ .opcode = a.base + 2, .modrm = .reg }, .operands = &.{ reg(8, dst), rm(8, .read) }, .flags = flags },
        .{ .mnemonic = a.mnemonic, .encoding = .{ .opcode = 0x80, .modrm = .{ .digit = a.digit } }, .operands = &.{ rm(8, dst), imm(8, 8, .sign) }, .flags = flags },
    };
    for (word_widths) |bits| {
        const prefix = prefixFor(bits);
        out = out ++ &[_]Entry{
            .{ .mnemonic = a.mnemonic, .encoding = .{ .prefix = prefix, .opcode = a.base + 1, .w = wide(bits), .modrm = .reg }, .operands = &.{ rm(bits, dst), reg(bits, .read) }, .flags = flags },
            .{ .mnemonic = a.mnemonic, .encoding = .{ .prefix = prefix, .opcode = a.base + 3, .w = wide(bits), .modrm = .reg }, .operands = &.{ reg(bits, dst), rm(bits, .read) }, .flags = flags },
            .{ .mnemonic = a.mnemonic, .encoding = .{ .prefix = prefix, .opcode = 0x83, .w = wide(bits), .modrm = .{ .digit = a.digit } }, .operands = &.{ rm(bits, dst), imm(8, bits, .sign) }, .flags = flags },
            .{ .mnemonic = a.mnemonic, .encoding = .{ .prefix = prefix, .opcode = 0x81, .w = wide(bits), .modrm = .{ .digit = a.digit } }, .operands = &.{ rm(bits, dst), imm(immBits(bits), bits, .sign) }, .flags = flags },
        };
    }
    return out;
}

const counted: Flags = .{ .defined = set(&.{ .pf, .af, .zf, .sf, .of }), .zero = .result };

fn testForms() []const Entry {
    var out: []const Entry = &.{
        .{ .mnemonic = "test", .encoding = .{ .opcode = 0x84, .modrm = .reg }, .operands = &.{ rm(8, .read), reg(8, .read) }, .flags = logical },
        .{ .mnemonic = "test", .encoding = .{ .opcode = 0xf6, .modrm = .{ .digit = 0 } }, .operands = &.{ rm(8, .read), imm(8, 8, .zero) }, .flags = logical },
    };
    for (word_widths) |bits| {
        const prefix = prefixFor(bits);
        out = out ++ &[_]Entry{
            .{ .mnemonic = "test", .encoding = .{ .prefix = prefix, .opcode = 0x85, .w = wide(bits), .modrm = .reg }, .operands = &.{ rm(bits, .read), reg(bits, .read) }, .flags = logical },
            .{ .mnemonic = "test", .encoding = .{ .prefix = prefix, .opcode = 0xf7, .w = wide(bits), .modrm = .{ .digit = 0 } }, .operands = &.{ rm(bits, .read), imm(immBits(bits), bits, .sign) }, .flags = logical },
        };
    }
    return out;
}

fn stepForms() []const Entry {
    var out: []const Entry = &.{};
    for ([_]struct { []const u8, u3 }{ .{ "inc", 0 }, .{ "dec", 1 } }) |s| {
        out = out ++ &[_]Entry{.{ .mnemonic = s[0], .encoding = .{ .opcode = 0xfe, .modrm = .{ .digit = s[1] } }, .operands = &.{rm(8, .read_write)}, .flags = counted }};
        for (word_widths) |bits| out = out ++ &[_]Entry{.{ .mnemonic = s[0], .encoding = .{ .prefix = prefixFor(bits), .opcode = 0xff, .w = wide(bits), .modrm = .{ .digit = s[1] } }, .operands = &.{rm(bits, .read_write)}, .flags = counted }};
    }
    return out;
}

const Unary = struct { mnemonic: []const u8, digit: u3, flags: Flags, implicit: enum { none, multiply, divide } };

const unaries = [_]Unary{
    .{ .mnemonic = "not", .digit = 2, .flags = .{}, .implicit = .none },
    .{ .mnemonic = "neg", .digit = 3, .flags = describing(arithmetic), .implicit = .none },
    .{ .mnemonic = "mul", .digit = 4, .flags = multiply, .implicit = .multiply },
    .{ .mnemonic = "div", .digit = 6, .flags = divide, .implicit = .divide },
    .{ .mnemonic = "idiv", .digit = 7, .flags = divide, .implicit = .divide },
};

fn unaryForms(comptime u: Unary) []const Entry {
    var out: []const Entry = &.{};
    for (word_widths) |bits| {
        const operand: Operand = if (u.implicit == .none) rm(bits, .read_write) else rm(bits, .read);
        const implicit: []const Implicit = switch (u.implicit) {
            .none => &.{},
            .multiply => &.{ fixed(spec.rax, bits, .read_write), fixed(spec.rdx, bits, .write) },
            .divide => &.{ fixed(spec.rax, bits, .read_write), fixed(spec.rdx, bits, .read_write) },
        };
        out = out ++ &[_]Entry{.{
            .mnemonic = u.mnemonic,
            .encoding = .{ .prefix = prefixFor(bits), .opcode = 0xf7, .w = wide(bits), .modrm = .{ .digit = u.digit } },
            .operands = &.{operand},
            .implicit = implicit,
            .flags = u.flags,
        }};
    }
    return out;
}

const Shift = struct { mnemonic: []const u8, digit: u3 };

const shifts = [_]Shift{
    .{ .mnemonic = "shl", .digit = 4 },
    .{ .mnemonic = "shr", .digit = 5 },
    .{ .mnemonic = "sar", .digit = 7 },
};

fn shiftForms(comptime s: Shift) []const Entry {
    var out: []const Entry = &.{};
    for (word_widths) |bits| {
        const prefix = prefixFor(bits);
        out = out ++ &[_]Entry{
            .{ .mnemonic = s.mnemonic, .encoding = .{ .prefix = prefix, .opcode = 0xc1, .w = wide(bits), .modrm = .{ .digit = s.digit } }, .operands = &.{ rm(bits, .read_write), imm(8, 8, .zero) }, .flags = shift },
            .{ .mnemonic = s.mnemonic, .encoding = .{ .prefix = prefix, .opcode = 0xd3, .w = wide(bits), .modrm = .{ .digit = s.digit } }, .operands = &.{rm(bits, .read_write)}, .implicit = &.{fixed(spec.rcx, 8, .read)}, .flags = shift },
        };
    }
    return out;
}

fn wordWidthForms(comptime mnemonic: []const u8, comptime encoding: spec.Encoding, comptime operands: fn (u16) []const Operand, comptime flags: Flags, comptime features: spec.Features) []const Entry {
    var out: []const Entry = &.{};
    for (word_widths) |bits| {
        var e = encoding;
        e.prefix = prefixFor(bits);
        e.w = wide(bits);
        out = out ++ &[_]Entry{.{ .mnemonic = mnemonic, .encoding = e, .operands = operands(bits), .flags = flags, .features = features }};
    }
    return out;
}

fn widthForms(comptime mnemonic: []const u8, comptime encoding: spec.Encoding, comptime operands: fn (u16) []const Operand, comptime flags: Flags, comptime features: spec.Features) []const Entry {
    var out: []const Entry = &.{};
    for (widths) |bits| {
        var e = encoding;
        e.w = wide(bits);
        out = out ++ &[_]Entry{.{ .mnemonic = mnemonic, .encoding = e, .operands = operands(bits), .flags = flags, .features = features }};
    }
    return out;
}

fn twoOperandImul(bits: u16) []const Operand {
    return &.{ reg(bits, .read_write), rm(bits, .read) };
}

fn threeOperandImul8(bits: u16) []const Operand {
    return &.{ reg(bits, .write), rm(bits, .read), imm(8, bits, .sign) };
}

fn threeOperandImulWide(bits: u16) []const Operand {
    return &.{ reg(bits, .write), rm(bits, .read), imm(immBits(bits), bits, .sign) };
}

fn cmov(bits: u16) []const Operand {
    return &.{ reg(bits, .read_write), rm(bits, .read), cond };
}

fn movStore(bits: u16) []const Operand {
    return &.{ rm(bits, .write), reg(bits, .read) };
}

fn movLoad(bits: u16) []const Operand {
    return &.{ reg(bits, .write), rm(bits, .read) };
}

fn movImm(bits: u16) []const Operand {
    return &.{ rm(bits, .write), imm(32, bits, .sign) };
}

fn lea(bits: u16) []const Operand {
    return &.{ reg(bits, .write), mem(bits, .none) };
}

fn extend8(bits: u16) []const Operand {
    return &.{ reg(bits, .write), rm(8, .read) };
}

fn extend16(bits: u16) []const Operand {
    return &.{ reg(bits, .write), rm(16, .read) };
}

const none: spec.Features = .{};
const cmov_feature: spec.Features = .{ .cmov = true };
const sse: spec.Features = .{ .sse = true };
const sse2: spec.Features = .{ .sse2 = true };

const sse3: spec.Features = .{ .sse3 = true };
const ssse3: spec.Features = .{ .ssse3 = true };
const sse4_1: spec.Features = .{ .sse4_1 = true };
const sse4_2: spec.Features = .{ .sse4_2 = true };
const mask0: Implicit = .{ .place = .{ .register = .{ .class = xmm, .index = 0 } }, .bits = 128, .access = .read };
const popcnt: spec.Features = .{ .popcnt = true };
const avx: spec.Features = .{ .avx = true };
const avx2: spec.Features = .{ .avx2 = true };
const fma: spec.Features = .{ .fma = true };
const bmi1: spec.Features = .{ .bmi1 = true };
const bmi2: spec.Features = .{ .bmi2 = true };
const lzcnt: spec.Features = .{ .lzcnt = true };

const Scalar = struct { suffix: []const u8, prefix: spec.Prefix, bits: u16, features: spec.Features };

const single: Scalar = .{ .suffix = "ss", .prefix = .xf3, .bits = 32, .features = sse };
const double: Scalar = .{ .suffix = "sd", .prefix = .xf2, .bits = 64, .features = sse2 };

fn sseArith(comptime mnemonic: []const u8, comptime opcode: u8) Entry {
    return scalarArith(double, mnemonic[0 .. mnemonic.len - 2], opcode);
}

fn scalarArith(comptime t: Scalar, comptime stem: []const u8, comptime opcode: u8) Entry {
    return .{
        .mnemonic = stem ++ t.suffix,
        .encoding = .{ .prefix = t.prefix, .map = .x0f, .opcode = opcode, .modrm = .reg },
        .operands = &.{ x(t.bits, .read_write, .preserve), xrm(t.bits, .read, .zero) },
        .implicit = &.{mxcsr_rw},
        .features = t.features,
    };
}

fn scalarForms(comptime t: Scalar) []const Entry {
    const other: Scalar = if (t.bits == 32) double else single;
    var out: []const Entry = &.{};
    if (t.bits == 32) out = out ++ &[_]Entry{
        scalarArith(t, "add", 0x58),
        scalarArith(t, "mul", 0x59),
        scalarArith(t, "sub", 0x5c),
        scalarArith(t, "div", 0x5e),
    };
    out = out ++ &[_]Entry{
        scalarArith(t, "min", 0x5d),
        scalarArith(t, "max", 0x5f),
        .{
            .mnemonic = "sqrt" ++ t.suffix,
            .encoding = .{ .prefix = t.prefix, .map = .x0f, .opcode = 0x51, .modrm = .reg },
            .operands = &.{ x(t.bits, .write, .preserve), xrm(t.bits, .read, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = t.features,
        },
        .{
            .mnemonic = "mov" ++ t.suffix,
            .encoding = .{ .prefix = t.prefix, .map = .x0f, .opcode = 0x10, .modrm = .reg },
            .operands = &.{ x(t.bits, .write, .zero), mem(t.bits, .read) },
            .features = t.features,
        },
        .{
            .mnemonic = "mov" ++ t.suffix,
            .encoding = .{ .prefix = t.prefix, .map = .x0f, .opcode = 0x11, .modrm = .reg },
            .operands = &.{ mem(t.bits, .write), x(t.bits, .read, .zero) },
            .features = t.features,
        },
        .{
            .mnemonic = "cvt" ++ other.suffix ++ "2" ++ t.suffix,
            .encoding = .{ .prefix = other.prefix, .map = .x0f, .opcode = 0x5a, .modrm = .reg },
            .operands = &.{ x(t.bits, .write, .preserve), xrm(other.bits, .read, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = sse2,
        },
        .{
            .mnemonic = "round" ++ t.suffix,
            .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = if (t.bits == 32) 0x0a else 0x0b, .modrm = .reg },
            .operands = &.{ x(t.bits, .write, .preserve), xrm(t.bits, .read, .zero), imm(8, 8, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = sse4_1,
        },
    };
    if (t.bits == 32) out = out ++ &[_]Entry{.{
        .mnemonic = "ucomiss",
        .encoding = .{ .map = .x0f, .opcode = 0x2e, .modrm = .reg },
        .operands = &.{ x(32, .read, .zero), xrm(32, .read, .zero) },
        .implicit = &.{mxcsr_rw},
        .flags = arithmetic,
        .features = sse,
    }};
    for (widths) |g| {
        if (!(t.bits == 64 and g == 64)) out = out ++ &[_]Entry{.{
            .mnemonic = "cvtsi2" ++ t.suffix,
            .encoding = .{ .prefix = t.prefix, .map = .x0f, .opcode = 0x2a, .w = g == 64, .modrm = .reg },
            .operands = &.{ x(t.bits, .write, .preserve), rm(g, .read) },
            .implicit = &.{mxcsr_rw},
            .features = t.features,
        }};
        if (!(t.bits == 64 and g == 64)) out = out ++ &[_]Entry{.{
            .mnemonic = "cvtt" ++ t.suffix ++ "2si",
            .encoding = .{ .prefix = t.prefix, .map = .x0f, .opcode = 0x2c, .w = g == 64, .modrm = .reg },
            .operands = &.{ reg(g, .write), xrm(t.bits, .read, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = t.features,
        }};
    }
    return out;
}

fn packedLogical(comptime mnemonic: []const u8, comptime opcode: u8) Entry {
    return .{
        .mnemonic = mnemonic,
        .encoding = .{ .map = .x0f, .opcode = opcode, .modrm = .reg },
        .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero) },
        .features = sse,
    };
}

fn sseInteger(comptime mnemonic: []const u8, comptime opcode: u8) Entry {
    return .{
        .mnemonic = mnemonic,
        .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = opcode, .modrm = .reg },
        .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero) },
        .features = sse2,
    };
}

const scalar: []const Entry = blk: {
    @setEvalBranchQuota(100_000);
    var out: []const Entry = &.{};
    for (alus) |a| out = out ++ aluForms(a);
    out = out ++ testForms() ++ stepForms();
    for (unaries) |u| out = out ++ unaryForms(u);
    for (shifts) |s| out = out ++ shiftForms(s);
    out = out ++ wordWidthForms("imul", .{ .map = .x0f, .opcode = 0xaf, .modrm = .reg }, twoOperandImul, multiply, none);
    out = out ++ wordWidthForms("imul", .{ .opcode = 0x6b, .modrm = .reg }, threeOperandImul8, multiply, none);
    out = out ++ wordWidthForms("imul", .{ .opcode = 0x69, .modrm = .reg }, threeOperandImulWide, multiply, none);
    out = out ++ widthForms("mov", .{ .opcode = 0x89, .modrm = .reg }, movStore, .{}, none);
    out = out ++ widthForms("mov", .{ .opcode = 0x8b, .modrm = .reg }, movLoad, .{}, none);
    out = out ++ widthForms("mov", .{ .opcode = 0xc7, .modrm = .{ .digit = 0 } }, movImm, .{}, none);
    out = out ++ widthForms("lea", .{ .opcode = 0x8d, .modrm = .reg }, lea, .{}, none);
    out = out ++ widthForms("movzx", .{ .map = .x0f, .opcode = 0xb6, .modrm = .reg }, extend8, .{}, none);
    out = out ++ widthForms("movzx", .{ .map = .x0f, .opcode = 0xb7, .modrm = .reg }, extend16, .{}, none);
    out = out ++ widthForms("movsx", .{ .map = .x0f, .opcode = 0xbe, .modrm = .reg }, extend8, .{}, none);
    out = out ++ widthForms("movsx", .{ .map = .x0f, .opcode = 0xbf, .modrm = .reg }, extend16, .{}, none);
    out = out ++ widthForms("cmovcc", .{ .map = .x0f, .opcode = 0x40, .modrm = .reg }, cmov, condition, cmov_feature);
    out = out ++ &[_]Entry{
        .{ .mnemonic = "mov", .encoding = .{ .opcode = 0x88, .modrm = .reg }, .operands = &.{ rm(8, .write), reg(8, .read) } },
        .{ .mnemonic = "mov", .encoding = .{ .opcode = 0x8a, .modrm = .reg }, .operands = &.{ reg(8, .write), rm(8, .read) } },
        .{ .mnemonic = "mov", .encoding = .{ .opcode = 0xc6, .modrm = .{ .digit = 0 } }, .operands = &.{ rm(8, .write), imm(8, 8, .sign) } },
        .{ .mnemonic = "mov", .encoding = .{ .opcode = 0xb0 }, .operands = &.{ opreg(8, .write), imm(8, 8, .zero) } },
        .{ .mnemonic = "mov", .encoding = .{ .prefix = .x66, .opcode = 0x89, .modrm = .reg }, .operands = &.{ rm(16, .write), reg(16, .read) } },
        .{ .mnemonic = "mov", .encoding = .{ .prefix = .x66, .opcode = 0x8b, .modrm = .reg }, .operands = &.{ reg(16, .write), rm(16, .read) } },
        .{ .mnemonic = "mov", .encoding = .{ .prefix = .x66, .opcode = 0xc7, .modrm = .{ .digit = 0 } }, .operands = &.{ rm(16, .write), imm(16, 16, .sign) } },
        .{ .mnemonic = "mov", .encoding = .{ .prefix = .x66, .opcode = 0xb8 }, .operands = &.{ opreg(16, .write), imm(16, 16, .zero) } },
        .{ .mnemonic = "mov", .encoding = .{ .opcode = 0xb8 }, .operands = &.{ opreg(32, .write), imm(32, 32, .zero) } },
        .{ .mnemonic = "mov", .encoding = .{ .opcode = 0xb8, .w = true }, .operands = &.{ opreg(64, .write), imm(64, 64, .sign) } },
        .{ .mnemonic = "movsxd", .encoding = .{ .opcode = 0x63, .w = true, .modrm = .reg }, .operands = &.{ reg(64, .write), rm(32, .read) } },
        .{ .mnemonic = "setcc", .encoding = .{ .map = .x0f, .opcode = 0x90, .modrm = .{ .digit = 0 } }, .operands = &.{ rm(8, .write), cond }, .flags = condition },
        .{ .mnemonic = "cdq", .encoding = .{ .opcode = 0x99 }, .implicit = &.{ fixed(spec.rax, 32, .read), fixed(spec.rdx, 32, .write) } },
        .{ .mnemonic = "cqo", .encoding = .{ .opcode = 0x99, .w = true }, .implicit = &.{ fixed(spec.rax, 64, .read), fixed(spec.rdx, 64, .write) } },
        .{ .mnemonic = "push", .encoding = .{ .opcode = 0x50 }, .operands = &.{opreg(64, .read)}, .implicit = &.{ fixed(spec.rsp, 64, .read_write), stack(.write) } },
        .{ .mnemonic = "pop", .encoding = .{ .opcode = 0x58 }, .operands = &.{opreg(64, .write)}, .implicit = &.{ fixed(spec.rsp, 64, .read_write), stack(.read) } },
        .{ .mnemonic = "xadd", .encoding = .{ .lock = true, .map = .x0f, .opcode = 0xc1, .modrm = .reg }, .operands = &.{ mem(32, .read_write), reg(32, .read_write) }, .flags = describing(arithmetic) },
        .{ .mnemonic = "mfence", .encoding = .{ .map = .x0f, .opcode = 0xae, .modrm = .{ .fixed = 0xf0 } } },
        .{ .mnemonic = "lfence", .encoding = .{ .map = .x0f, .opcode = 0xae, .modrm = .{ .fixed = 0xe8 } } },
        .{ .mnemonic = "sfence", .encoding = .{ .map = .x0f, .opcode = 0xae, .modrm = .{ .fixed = 0xf8 } } },
        .{ .mnemonic = "clflush", .encoding = .{ .map = .x0f, .opcode = 0xae, .modrm = .{ .digit = 7 } }, .operands = &.{mem(8, .read)} },
        .{ .mnemonic = "prefetchnta", .encoding = .{ .map = .x0f, .opcode = 0x18, .modrm = .{ .digit = 0 } }, .operands = &.{mem(8, .read)} },
        .{ .mnemonic = "prefetcht0", .encoding = .{ .map = .x0f, .opcode = 0x18, .modrm = .{ .digit = 1 } }, .operands = &.{mem(8, .read)} },
        .{ .mnemonic = "prefetcht1", .encoding = .{ .map = .x0f, .opcode = 0x18, .modrm = .{ .digit = 2 } }, .operands = &.{mem(8, .read)} },
        .{ .mnemonic = "prefetcht2", .encoding = .{ .map = .x0f, .opcode = 0x18, .modrm = .{ .digit = 3 } }, .operands = &.{mem(8, .read)} },
        .{ .mnemonic = "prefetchw", .encoding = .{ .map = .x0f, .opcode = 0x0d, .modrm = .{ .digit = 1 } }, .operands = &.{mem(8, .read)} },
        .{ .mnemonic = "ldmxcsr", .encoding = .{ .map = .x0f, .opcode = 0xae, .modrm = .{ .digit = 2 } }, .operands = &.{mem(32, .read)}, .implicit = &.{.{ .place = .{ .register = spec.mxcsr }, .bits = 32, .access = .write }} },
        .{ .mnemonic = "stmxcsr", .encoding = .{ .map = .x0f, .opcode = 0xae, .modrm = .{ .digit = 3 } }, .operands = &.{mem(32, .write)}, .implicit = &.{.{ .place = .{ .register = spec.mxcsr }, .bits = 32, .access = .read }} },
        .{ .mnemonic = "fldcw", .encoding = .{ .opcode = 0xd9, .modrm = .{ .digit = 5 } }, .operands = &.{mem(16, .read)}, .implicit = &.{.{ .place = .{ .register = spec.fpcw }, .bits = 16, .access = .write }} },
        .{ .mnemonic = "fnstcw", .encoding = .{ .opcode = 0xd9, .modrm = .{ .digit = 7 } }, .operands = &.{mem(16, .write)}, .implicit = &.{.{ .place = .{ .register = spec.fpcw }, .bits = 16, .access = .read }} },
        .{ .mnemonic = "sub", .encoding = .{ .lock = true, .opcode = 0x83, .modrm = .{ .digit = 5 } }, .operands = &.{ mem(32, .read_write), imm(8, 32, .sign) }, .flags = describing(arithmetic) },
        .{ .mnemonic = "sub", .encoding = .{ .lock = true, .opcode = 0x81, .modrm = .{ .digit = 5 } }, .operands = &.{ mem(32, .read_write), imm(32, 32, .sign) }, .flags = describing(arithmetic) },
        .{ .mnemonic = "tlsgd_lea", .encoding = .{ .prefix = .x66, .opcode = 0x8d, .w = true, .modrm = .reg }, .operands = lea(64) },
    };
    for ([_]u16{ 8, 16, 32, 64 }) |bits| {
        const prefix: spec.Prefix = if (bits == 16) .x66 else .none;
        const narrow = bits == 8;
        var accumulator = fixed(spec.rax, bits, .read_write);
        accumulator.defined = .unequal;
        out = out ++ &[_]Entry{
            .{ .mnemonic = "xchg", .encoding = .{ .prefix = prefix, .opcode = if (narrow) 0x86 else 0x87, .w = wide(bits), .modrm = .reg }, .operands = &.{ rm(bits, .read_write), reg(bits, .read_write) } },
            .{ .mnemonic = "cmpxchg", .encoding = .{ .lock = true, .prefix = prefix, .map = .x0f, .opcode = if (narrow) 0xb0 else 0xb1, .w = wide(bits), .modrm = .reg }, .operands = &.{ mem(bits, .read_write), reg(bits, .read) }, .implicit = &.{accumulator}, .flags = arithmetic },
        };
        if (bits != 32) out = out ++ &[_]Entry{
            .{ .mnemonic = "xadd", .encoding = .{ .lock = true, .prefix = prefix, .map = .x0f, .opcode = if (narrow) 0xc0 else 0xc1, .w = wide(bits), .modrm = .reg }, .operands = &.{ mem(bits, .read_write), reg(bits, .read_write) }, .flags = describing(arithmetic) },
        };
    }
    break :blk out;
};

const control: []const Entry = &.{
    .{ .mnemonic = "jcc", .encoding = .{ .opcode = 0x70 }, .operands = &.{ rel(8), cond }, .flags = condition, .control = .branch },
    .{ .mnemonic = "jcc", .encoding = .{ .map = .x0f, .opcode = 0x80 }, .operands = &.{ rel(32), cond }, .flags = condition, .control = .branch },
    .{ .mnemonic = "jmp", .encoding = .{ .opcode = 0xeb }, .operands = &.{rel(8)}, .control = .jump },
    .{ .mnemonic = "jmp", .encoding = .{ .opcode = 0xe9 }, .operands = &.{rel(32)}, .control = .jump },
    .{ .mnemonic = "jmp", .encoding = .{ .opcode = 0xff, .modrm = .{ .digit = 4 } }, .operands = &.{rm(64, .read)}, .control = .jump_indirect },
    .{ .mnemonic = "call", .encoding = .{ .opcode = 0xe8 }, .operands = &.{rel(32)}, .implicit = &.{ fixed(spec.rsp, 64, .read_write), stack(.write) }, .control = .call },
    .{ .mnemonic = "tlsgd_call", .encoding = .{ .prefix = .x66, .repeat_x66 = true, .opcode = 0xe8, .w = true }, .operands = &.{rel(32)}, .implicit = &.{ fixed(spec.rsp, 64, .read_write), stack(.write) }, .control = .call },
    .{ .mnemonic = "call", .encoding = .{ .opcode = 0xff, .modrm = .{ .digit = 2 } }, .operands = &.{rm(64, .read)}, .implicit = &.{ fixed(spec.rsp, 64, .read_write), stack(.write) }, .control = .call_indirect },
    .{ .mnemonic = "ret", .encoding = .{ .opcode = 0xc3 }, .implicit = &.{ fixed(spec.rsp, 64, .read_write), stack(.read) }, .control = .ret },
    .{ .mnemonic = "leave", .encoding = .{ .opcode = 0xc9 }, .implicit = &.{ fixed(spec.rsp, 64, .write), fixed(spec.rbp, 64, .read_write), stack(.read) } },
    .{ .mnemonic = "ud2", .encoding = .{ .map = .x0f, .opcode = 0x0b }, .control = .trap },
    .{ .mnemonic = "nop", .encoding = .{ .opcode = 0x90 } },
    .{ .mnemonic = "pause", .encoding = .{ .prefix = .xf3, .opcode = 0x90 } },
    .{ .mnemonic = "nop", .encoding = .{ .map = .x0f, .opcode = 0x1f, .modrm = .{ .digit = 0 } }, .operands = &.{mem(32, .none)} },
    .{ .mnemonic = "syscall", .encoding = .{ .map = .x0f, .opcode = 0x05 }, .implicit = &.{ fixed(spec.rcx, 64, .write), fixed(spec.r11, 64, .write) }, .control = .system },
};

const vector: []const Entry = &.{
    .{ .mnemonic = "movaps", .encoding = .{ .map = .x0f, .opcode = 0x28, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero) }, .features = sse },
    .{ .mnemonic = "movq", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x6e, .w = true, .modrm = .reg }, .operands = &.{ x(64, .write, .zero), rm(64, .read) }, .features = sse2 },
    .{ .mnemonic = "movq", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x7e, .w = true, .modrm = .reg }, .operands = &.{ rm(64, .write), x(64, .read, .zero) }, .features = sse2 },
    sseArith("addsd", 0x58),
    sseArith("mulsd", 0x59),
    sseArith("subsd", 0x5c),
    sseArith("divsd", 0x5e),
    sseInteger("paddq", 0xd4),
    sseInteger("psubq", 0xfb),
    sseInteger("pxor", 0xef),
    sseInteger("paddusb", 0xdc),
    sseInteger("paddusw", 0xdd),
    sseInteger("paddsb", 0xec),
    sseInteger("paddsw", 0xed),
    sseInteger("psubusb", 0xd8),
    sseInteger("psubusw", 0xd9),
    sseInteger("psubsb", 0xe8),
    sseInteger("psubsw", 0xe9),
    .{
        .mnemonic = "ucomisd",
        .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x2e, .modrm = .reg },
        .operands = &.{ x(64, .read, .zero), xrm(64, .read, .zero) },
        .implicit = &.{mxcsr_rw},
        .flags = arithmetic,
        .features = sse2,
    },
    .{
        .mnemonic = "cvtsi2sd",
        .encoding = .{ .prefix = .xf2, .map = .x0f, .opcode = 0x2a, .w = true, .modrm = .reg },
        .operands = &.{ x(64, .write, .preserve), rm(64, .read) },
        .implicit = &.{mxcsr_rw},
        .features = sse2,
    },
    .{
        .mnemonic = "cvttsd2si",
        .encoding = .{ .prefix = .xf2, .map = .x0f, .opcode = 0x2c, .w = true, .modrm = .reg },
        .operands = &.{ reg(64, .write), xrm(64, .read, .zero) },
        .implicit = &.{mxcsr_rw},
        .features = sse2,
    },
};

const floating: []const Entry = scalarForms(single) ++ scalarForms(double) ++ &[_]Entry{
    .{ .mnemonic = "movd", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x6e, .modrm = .reg }, .operands = &.{ x(32, .write, .zero), rm(32, .read) }, .features = sse2 },
    .{ .mnemonic = "movd", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x7e, .modrm = .reg }, .operands = &.{ rm(32, .write), x(32, .read, .zero) }, .features = sse2 },
    packedLogical("andps", 0x54),
    packedLogical("andnps", 0x55),
    packedLogical("orps", 0x56),
    packedLogical("xorps", 0x57),
};

const scan: Flags = .{ .defined = set(&.{.zf}), .undefined = set(&.{ .cf, .of, .sf, .af, .pf }) };
const rotate: Flags = .{ .defined = set(&.{.cf}), .undefined = set(&.{.of}), .when = .count_nonzero };

fn scanned(bits: u16) Operand {
    var o = reg(bits, .write);
    o.defined = .source_nonzero;
    return o;
}

const Rotate = struct { mnemonic: []const u8, digit: u3 };

const bitwise: []const Entry = blk: {
    var out: []const Entry = &.{};
    for (widths) |bits| {
        out = out ++ &[_]Entry{
            .{ .mnemonic = "bsf", .encoding = .{ .map = .x0f, .opcode = 0xbc, .w = wide(bits), .modrm = .reg }, .operands = &.{ scanned(bits), rm(bits, .read) }, .flags = scan },
            .{ .mnemonic = "bsr", .encoding = .{ .map = .x0f, .opcode = 0xbd, .w = wide(bits), .modrm = .reg }, .operands = &.{ scanned(bits), rm(bits, .read) }, .flags = scan },
            .{ .mnemonic = "bt", .encoding = .{ .map = .x0f, .opcode = 0xa3, .w = wide(bits), .modrm = .reg }, .operands = &.{ rm(bits, .read), reg(bits, .read) }, .flags = .{ .defined = set(&.{.cf}), .undefined = set(&.{ .of, .sf, .zf, .af, .pf }) } },
            .{ .mnemonic = "popcnt", .encoding = .{ .prefix = .xf3, .map = .x0f, .opcode = 0xb8, .w = wide(bits), .modrm = .reg }, .operands = &.{ reg(bits, .write), rm(bits, .read) }, .flags = .{ .defined = status, .zero = .result }, .features = popcnt },
            .{ .mnemonic = "bswap", .encoding = .{ .map = .x0f, .opcode = 0xc8, .w = wide(bits) }, .operands = &.{opreg(bits, .read_write)} },
        };
    }
    for (word_widths) |bits| {
        const prefix = prefixFor(bits);
        out = out ++ &[_]Entry{
            .{ .mnemonic = "imul", .encoding = .{ .prefix = prefix, .opcode = 0xf7, .w = wide(bits), .modrm = .{ .digit = 5 } }, .operands = &.{rm(bits, .read)}, .implicit = &.{ fixed(spec.rax, bits, .read_write), fixed(spec.rdx, bits, .write) }, .flags = multiply },
        };
        for ([_]Rotate{ .{ .mnemonic = "rol", .digit = 0 }, .{ .mnemonic = "ror", .digit = 1 } }) |t| out = out ++ &[_]Entry{
            .{ .mnemonic = t.mnemonic, .encoding = .{ .prefix = prefix, .opcode = 0xc1, .w = wide(bits), .modrm = .{ .digit = t.digit } }, .operands = &.{ rm(bits, .read_write), imm(8, 8, .zero) }, .flags = rotate },
            .{ .mnemonic = t.mnemonic, .encoding = .{ .prefix = prefix, .opcode = 0xd3, .w = wide(bits), .modrm = .{ .digit = t.digit } }, .operands = &.{rm(bits, .read_write)}, .implicit = &.{fixed(spec.rcx, 8, .read)}, .flags = rotate },
        };
    }
    break :blk out;
};

fn vvvv(class: u8, bits: u16, access: Access) Operand {
    return .{ .field = .vvvv, .kind = .register, .class = class, .bits = bits, .access = access, .upper = if (class == gpr) upperFor(bits) else .zero };
}

fn vexOn(comptime prefix: spec.Prefix, comptime map: spec.Map, comptime opcode: u8, comptime w: bool, comptime l: bool, comptime modrm: spec.ModRm) spec.Encoding {
    return .{ .form = .vex, .prefix = prefix, .map = map, .opcode = opcode, .w = w, .length = if (l) .bits256 else .bits128, .modrm = modrm };
}

fn evexOn(comptime prefix: spec.Prefix, comptime map: spec.Map, comptime opcode: u8, comptime w: bool, comptime bits: u16, comptime modrm: spec.ModRm) spec.Encoding {
    return .{ .form = .evex, .prefix = prefix, .map = map, .opcode = opcode, .w = w, .length = .of(bits), .modrm = modrm };
}

fn avx512(bits: u16) spec.Features {
    return .{ .avx512f = true, .avx512vl = bits < 512 };
}

fn avx512bw(bits: u16) spec.Features {
    return .{ .avx512bw = true, .avx512vl = bits < 512 };
}

fn avx512dq(bits: u16) spec.Features {
    return .{ .avx512dq = true, .avx512vl = bits < 512 };
}

const vector_lengths = [_]u16{ 128, 256, 512 };

const Element = struct { suffix: []const u8, prefix: spec.Prefix, w: bool, bits: u16 };

const elements = [_]Element{
    .{ .suffix = "ps", .prefix = .none, .w = false, .bits = 32 },
    .{ .suffix = "pd", .prefix = .x66, .w = true, .bits = 64 },
};

const scalars = [_]Element{
    .{ .suffix = "ss", .prefix = .xf3, .w = false, .bits = 32 },
    .{ .suffix = "sd", .prefix = .xf2, .w = true, .bits = 64 },
};

const integers = [_]struct { suffix: []const u8, w: bool }{ .{ .suffix = "d", .w = false }, .{ .suffix = "q", .w = true } };

fn writemask(lanes: u16) Operand {
    return .{ .field = .aaa, .kind = .register, .class = spec.mask, .bits = lanes, .access = .read };
}

fn kreg(bits: u16, access: Access) Operand {
    return .{ .field = .modrm_reg, .kind = .register, .class = spec.mask, .bits = bits, .access = access };
}

fn krm(kind: spec.Kind, bits: u16, access: Access) Operand {
    return .{ .field = .modrm_rm, .kind = kind, .class = spec.mask, .bits = bits, .access = access };
}

fn withMask(comptime e: Entry, comptime lanes: u16, comptime zeroing: bool) Entry {
    var ops = e.operands[0..e.operands.len].*;
    if (!zeroing and ops[0].access == .write) ops[0].access = .read_write;
    const final = [_]Operand{ ops[0], writemask(lanes) } ++ ops[1..].*;
    var m = e;
    m.operands = &final;
    m.encoding.zeroing = zeroing;
    return m;
}

fn masks(comptime group: []const Entry, comptime lanes: u16) []const Entry {
    var out = group;
    for (group) |e| {
        out = out ++ &[_]Entry{withMask(e, lanes, false)};
        if (e.operands[0].kind != .memory) out = out ++ &[_]Entry{withMask(e, lanes, true)};
    }
    return out;
}

const extended: []const Entry = blk: {
    @setEvalBranchQuota(100_000);
    var out: []const Entry = &.{};
    for (vector_lengths) |l| {
        const features = avx512(l);
        for (elements) |p| {
            var group: []const Entry = &.{};
            for (avx_arithmetic) |a| group = group ++ &[_]Entry{.{
                .mnemonic = "v" ++ a.stem ++ p.suffix,
                .encoding = evexOn(p.prefix, .x0f, a.opcode, p.w, l, .reg),
                .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) },
                .implicit = &.{mxcsr_rw},
                .features = features,
            }};
            for (orders) |o| group = group ++ &[_]Entry{.{
                .mnemonic = "vfmadd" ++ o.name ++ p.suffix,
                .encoding = evexOn(.x66, .x0f38, 0x98 + o.offset, p.w, l, .reg),
                .operands = &.{ x(l, .read_write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) },
                .implicit = &.{mxcsr_rw},
                .features = features,
            }};
            group = group ++ &[_]Entry{
                .{ .mnemonic = "vsqrt" ++ p.suffix, .encoding = evexOn(p.prefix, .x0f, 0x51, p.w, l, .reg), .operands = &.{ x(l, .write, .zero), xrm(l, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = features },
                .{ .mnemonic = "vmovu" ++ p.suffix, .encoding = evexOn(p.prefix, .x0f, 0x10, p.w, l, .reg), .operands = &.{ x(l, .write, .zero), xrm(l, .read, .zero) }, .features = features },
                .{ .mnemonic = "vmovu" ++ p.suffix, .encoding = evexOn(p.prefix, .x0f, 0x11, p.w, l, .reg), .operands = &.{ mem(l, .write), x(l, .read, .zero) }, .features = features },
            };
            out = out ++ masks(group, l / p.bits);
        }
        for (integers) |n| {
            const lanes = l / (if (n.w) 64 else 32);
            out = out ++ masks(&.{
                .{ .mnemonic = "vmovdqu" ++ (if (n.w) "64" else "32"), .encoding = evexOn(.xf3, .x0f, 0x6f, n.w, l, .reg), .operands = &.{ x(l, .write, .zero), xrm(l, .read, .zero) }, .features = features },
                .{ .mnemonic = "vmovdqu" ++ (if (n.w) "64" else "32"), .encoding = evexOn(.xf3, .x0f, 0x7f, n.w, l, .reg), .operands = &.{ mem(l, .write), x(l, .read, .zero) }, .features = features },
                .{ .mnemonic = "vpadd" ++ n.suffix, .encoding = evexOn(.x66, .x0f, if (n.w) 0xd4 else 0xfe, n.w, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = features },
                .{ .mnemonic = "vpxor" ++ n.suffix, .encoding = evexOn(.x66, .x0f, 0xef, n.w, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = features },
                .{ .mnemonic = "vpternlog" ++ n.suffix, .encoding = evexOn(.x66, .x0f3a, 0x25, n.w, l, .reg), .operands = &.{ x(l, .read_write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero), imm(8, 8, .zero) }, .features = features },
            }, lanes);
            const compare = evexOn(.x66, .x0f3a, 0x1f, n.w, l, .reg);
            out = out ++ &[_]Entry{
                .{ .mnemonic = "vpcmp" ++ n.suffix, .encoding = compare, .operands = &.{ kreg(lanes, .write), vvvv(xmm, l, .read), xrm(l, .read, .zero), imm(8, 8, .zero) }, .features = features },
                .{ .mnemonic = "vpcmp" ++ n.suffix, .encoding = compare, .operands = &.{ kreg(lanes, .write), writemask(lanes), vvvv(xmm, l, .read), xrm(l, .read, .zero), imm(8, 8, .zero) }, .features = features },
            };
        }
    }
    for (scalars) |s| {
        const features = avx512(512);
        var group: []const Entry = &.{};
        for (avx_arithmetic ++ [_]Stem{.{ .stem = "sqrt", .opcode = 0x51 }}) |a| group = group ++ &[_]Entry{.{
            .mnemonic = "v" ++ a.stem ++ s.suffix,
            .encoding = evexOn(s.prefix, .x0f, a.opcode, s.w, 128, .reg),
            .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(s.bits, .read, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = features,
        }};
        for (orders) |o| group = group ++ &[_]Entry{.{
            .mnemonic = "vfmadd" ++ o.name ++ s.suffix,
            .encoding = evexOn(.x66, .x0f38, 0x99 + o.offset, s.w, 128, .reg),
            .operands = &.{ x(s.bits, .read_write, .preserve), vvvv(xmm, s.bits, .read), xrm(s.bits, .read, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = features,
        }};
        out = out ++ masks(group, 1);
    }
    break :blk out;
};

const MaskWidth = struct {
    suffix: []const u8,
    bits: u16,
    prefix: spec.Prefix,
    w: bool,
    moves: spec.Prefix,
    features: spec.Features,
};

const mask_widths = [_]MaskWidth{
    .{ .suffix = "b", .bits = 8, .prefix = .x66, .w = false, .moves = .x66, .features = .{ .avx512dq = true } },
    .{ .suffix = "w", .bits = 16, .prefix = .none, .w = false, .moves = .none, .features = .{ .avx512f = true } },
    .{ .suffix = "d", .bits = 32, .prefix = .x66, .w = true, .moves = .xf2, .features = .{ .avx512bw = true } },
    .{ .suffix = "q", .bits = 64, .prefix = .none, .w = true, .moves = .xf2, .features = .{ .avx512bw = true } },
};

const mask_logic = [_]Stem{
    .{ .stem = "and", .opcode = 0x41 },
    .{ .stem = "andn", .opcode = 0x42 },
    .{ .stem = "or", .opcode = 0x45 },
    .{ .stem = "xnor", .opcode = 0x46 },
    .{ .stem = "xor", .opcode = 0x47 },
};

const mask_test: Flags = .{ .defined = set(&.{ .cf, .pf, .af, .zf, .sf, .of }) };

const opmask: []const Entry = blk: {
    @setEvalBranchQuota(100_000);
    var out: []const Entry = &.{};
    for (mask_widths) |m| {
        const gbits: u16 = if (m.bits == 64) 64 else 32;
        out = out ++ &[_]Entry{
            .{ .mnemonic = "kmov" ++ m.suffix, .encoding = vexOn(m.prefix, .x0f, 0x90, m.w, false, .reg), .operands = &.{ kreg(m.bits, .write), krm(.register_or_memory, m.bits, .read) }, .features = m.features },
            .{ .mnemonic = "kmov" ++ m.suffix, .encoding = vexOn(m.prefix, .x0f, 0x91, m.w, false, .reg), .operands = &.{ mem(m.bits, .write), kreg(m.bits, .read) }, .features = m.features },
            .{ .mnemonic = "kmov" ++ m.suffix, .encoding = vexOn(m.moves, .x0f, 0x92, m.bits == 64, false, .reg), .operands = &.{ kreg(m.bits, .write), rmReg(gbits, .read) }, .features = m.features },
            .{ .mnemonic = "kmov" ++ m.suffix, .encoding = vexOn(m.moves, .x0f, 0x93, m.bits == 64, false, .reg), .operands = &.{ reg(gbits, .write), krm(.register, m.bits, .read) }, .features = m.features },
            .{ .mnemonic = "knot" ++ m.suffix, .encoding = vexOn(m.prefix, .x0f, 0x44, m.w, false, .reg), .operands = &.{ kreg(m.bits, .write), krm(.register, m.bits, .read) }, .features = m.features },
            .{ .mnemonic = "kortest" ++ m.suffix, .encoding = vexOn(m.prefix, .x0f, 0x98, m.w, false, .reg), .operands = &.{ kreg(m.bits, .read), krm(.register, m.bits, .read) }, .flags = mask_test, .features = m.features },
        };
        for (mask_logic) |a| out = out ++ &[_]Entry{.{
            .mnemonic = "k" ++ a.stem ++ m.suffix,
            .encoding = vexOn(m.prefix, .x0f, a.opcode, m.w, true, .reg),
            .operands = &.{ kreg(m.bits, .write), vvvv(spec.mask, m.bits, .read), krm(.register, m.bits, .read) },
            .features = m.features,
        }};
    }
    break :blk out;
};

const Stem = struct { stem: []const u8, opcode: u8 };

const avx_arithmetic = [_]Stem{
    .{ .stem = "add", .opcode = 0x58 },
    .{ .stem = "mul", .opcode = 0x59 },
    .{ .stem = "sub", .opcode = 0x5c },
    .{ .stem = "min", .opcode = 0x5d },
    .{ .stem = "div", .opcode = 0x5e },
    .{ .stem = "max", .opcode = 0x5f },
};

const fused = [_]struct { stem: []const u8, base: u8 }{
    .{ .stem = "fmadd", .base = 0x99 },
    .{ .stem = "fmsub", .base = 0x9b },
    .{ .stem = "fnmadd", .base = 0x9d },
    .{ .stem = "fnmsub", .base = 0x9f },
};

const orders = [_]struct { name: []const u8, offset: u8 }{
    .{ .name = "132", .offset = 0x00 },
    .{ .name = "213", .offset = 0x10 },
    .{ .name = "231", .offset = 0x20 },
};

const Packed = struct { suffix: []const u8, prefix: spec.Prefix };

const packs = [_]Packed{ .{ .suffix = "ps", .prefix = .none }, .{ .suffix = "pd", .prefix = .x66 } };

const advanced: []const Entry = blk: {
    var out: []const Entry = &.{};
    for ([_]Scalar{ single, double }) |s| {
        for (avx_arithmetic ++ [_]Stem{.{ .stem = "sqrt", .opcode = 0x51 }}) |a| out = out ++ &[_]Entry{.{
            .mnemonic = "v" ++ a.stem ++ s.suffix,
            .encoding = vexOn(s.prefix, .x0f, a.opcode, false, false, .reg),
            .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(s.bits, .read, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = avx,
        }};
        for (fused) |f| for (orders) |o| {
            out = out ++ &[_]Entry{.{
                .mnemonic = "v" ++ f.stem ++ o.name ++ s.suffix,
                .encoding = vexOn(.x66, .x0f38, f.base + o.offset, s.bits == 64, false, .reg),
                .operands = &.{ x(s.bits, .read_write, .preserve), vvvv(xmm, s.bits, .read), xrm(s.bits, .read, .zero) },
                .implicit = &.{mxcsr_rw},
                .features = fma,
            }};
        };
    }
    for (packs) |p| for ([_]u16{ 128, 256 }) |l| {
        const long = l == 256;
        for (avx_arithmetic) |a| out = out ++ &[_]Entry{.{
            .mnemonic = "v" ++ a.stem ++ p.suffix,
            .encoding = vexOn(p.prefix, .x0f, a.opcode, false, long, .reg),
            .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = avx,
        }};
        out = out ++ &[_]Entry{
            .{
                .mnemonic = "vsqrt" ++ p.suffix,
                .encoding = vexOn(p.prefix, .x0f, 0x51, false, long, .reg),
                .operands = &.{ x(l, .write, .zero), xrm(l, .read, .zero) },
                .implicit = &.{mxcsr_rw},
                .features = avx,
            },
            .{ .mnemonic = "vand" ++ p.suffix, .encoding = vexOn(p.prefix, .x0f, 0x54, false, long, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx },
            .{ .mnemonic = "vxor" ++ p.suffix, .encoding = vexOn(p.prefix, .x0f, 0x57, false, long, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx },
            .{ .mnemonic = "vmovu" ++ p.suffix, .encoding = vexOn(p.prefix, .x0f, 0x10, false, long, .reg), .operands = &.{ x(l, .write, .zero), xrm(l, .read, .zero) }, .features = avx },
            .{ .mnemonic = "vmovu" ++ p.suffix, .encoding = vexOn(p.prefix, .x0f, 0x11, false, long, .reg), .operands = &.{ mem(l, .write), x(l, .read, .zero) }, .features = avx },
        };
    };
    const lowest: Flags = .{ .defined = set(&.{ .cf, .zf }), .undefined = set(&.{ .of, .sf, .pf, .af }) };
    const logic: Flags = .{ .defined = set(&.{ .cf, .zf, .sf, .of }), .undefined = set(&.{ .af, .pf }) };
    const extract: Flags = .{ .defined = set(&.{ .cf, .zf, .of }), .undefined = set(&.{ .af, .sf, .pf }) };
    for (widths) |bits| {
        const w = wide(bits);
        out = out ++ &[_]Entry{
            .{ .mnemonic = "tzcnt", .encoding = .{ .prefix = .xf3, .map = .x0f, .opcode = 0xbc, .w = w, .modrm = .reg }, .operands = &.{ reg(bits, .write), rm(bits, .read) }, .flags = describing(lowest), .features = bmi1 },
            .{ .mnemonic = "lzcnt", .encoding = .{ .prefix = .xf3, .map = .x0f, .opcode = 0xbd, .w = w, .modrm = .reg }, .operands = &.{ reg(bits, .write), rm(bits, .read) }, .flags = describing(lowest), .features = lzcnt },
            .{ .mnemonic = "andn", .encoding = vexOn(.none, .x0f38, 0xf2, w, false, .reg), .operands = &.{ reg(bits, .write), vvvv(gpr, bits, .read), rm(bits, .read) }, .flags = describing(logic), .features = bmi1 },
            .{ .mnemonic = "bextr", .encoding = vexOn(.none, .x0f38, 0xf7, w, false, .reg), .operands = &.{ reg(bits, .write), rm(bits, .read), vvvv(gpr, bits, .read) }, .flags = describing(extract), .features = bmi1 },
            .{ .mnemonic = "blsr", .encoding = vexOn(.none, .x0f38, 0xf3, w, false, .{ .digit = 1 }), .operands = &.{ vvvv(gpr, bits, .write), rm(bits, .read) }, .flags = describing(logic), .features = bmi1 },
            .{ .mnemonic = "blsmsk", .encoding = vexOn(.none, .x0f38, 0xf3, w, false, .{ .digit = 2 }), .operands = &.{ vvvv(gpr, bits, .write), rm(bits, .read) }, .flags = logic, .features = bmi1 },
            .{ .mnemonic = "blsi", .encoding = vexOn(.none, .x0f38, 0xf3, w, false, .{ .digit = 3 }), .operands = &.{ vvvv(gpr, bits, .write), rm(bits, .read) }, .flags = describing(logic), .features = bmi1 },
            .{ .mnemonic = "bzhi", .encoding = vexOn(.none, .x0f38, 0xf5, w, false, .reg), .operands = &.{ reg(bits, .write), rm(bits, .read), vvvv(gpr, bits, .read) }, .flags = describing(logic), .features = bmi2 },
            .{ .mnemonic = "shlx", .encoding = vexOn(.x66, .x0f38, 0xf7, w, false, .reg), .operands = &.{ reg(bits, .write), rm(bits, .read), vvvv(gpr, bits, .read) }, .features = bmi2 },
            .{ .mnemonic = "sarx", .encoding = vexOn(.xf3, .x0f38, 0xf7, w, false, .reg), .operands = &.{ reg(bits, .write), rm(bits, .read), vvvv(gpr, bits, .read) }, .features = bmi2 },
            .{ .mnemonic = "shrx", .encoding = vexOn(.xf2, .x0f38, 0xf7, w, false, .reg), .operands = &.{ reg(bits, .write), rm(bits, .read), vvvv(gpr, bits, .read) }, .features = bmi2 },
            .{ .mnemonic = "pdep", .encoding = vexOn(.xf2, .x0f38, 0xf5, w, false, .reg), .operands = &.{ reg(bits, .write), vvvv(gpr, bits, .read), rm(bits, .read) }, .features = bmi2 },
            .{ .mnemonic = "pext", .encoding = vexOn(.xf3, .x0f38, 0xf5, w, false, .reg), .operands = &.{ reg(bits, .write), vvvv(gpr, bits, .read), rm(bits, .read) }, .features = bmi2 },
            .{ .mnemonic = "rorx", .encoding = vexOn(.xf2, .x0f3a, 0xf0, w, false, .reg), .operands = &.{ reg(bits, .write), rm(bits, .read), imm(8, 8, .zero) }, .features = bmi2 },
            .{ .mnemonic = "mulx", .encoding = vexOn(.xf2, .x0f38, 0xf6, w, false, .reg), .operands = &.{ reg(bits, .write), vvvv(gpr, bits, .write), rm(bits, .read) }, .implicit = &.{fixed(spec.rdx, bits, .read)}, .features = bmi2 },
        };
    }
    break :blk out;
};

const streaming: []const Entry = blk: {
    var out: []const Entry = &.{};
    for (packs) |p| {
        const features = if (p.prefix == .none) sse else sse2;
        for (avx_arithmetic) |a| out = out ++ &[_]Entry{.{
            .mnemonic = a.stem ++ p.suffix,
            .encoding = .{ .prefix = p.prefix, .map = .x0f, .opcode = a.opcode, .modrm = .reg },
            .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero) },
            .implicit = &.{mxcsr_rw},
            .features = features,
        }};
        out = out ++ &[_]Entry{
            .{ .mnemonic = "sqrt" ++ p.suffix, .encoding = .{ .prefix = p.prefix, .map = .x0f, .opcode = 0x51, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = features },
            .{ .mnemonic = "movu" ++ p.suffix, .encoding = .{ .prefix = p.prefix, .map = .x0f, .opcode = 0x10, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero) }, .features = features },
            .{ .mnemonic = "movu" ++ p.suffix, .encoding = .{ .prefix = p.prefix, .map = .x0f, .opcode = 0x11, .modrm = .reg }, .operands = &.{ mem(128, .write), x(128, .read, .zero) }, .features = features },
        };
    }
    out = out ++ &[_]Entry{
        .{ .mnemonic = "movaps", .encoding = .{ .map = .x0f, .opcode = 0x29, .modrm = .reg }, .operands = &.{ mem(128, .write), x(128, .read, .zero) }, .features = sse },
        .{ .mnemonic = "movdqu", .encoding = .{ .prefix = .xf3, .map = .x0f, .opcode = 0x6f, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero) }, .features = sse2 },
        .{ .mnemonic = "movdqu", .encoding = .{ .prefix = .xf3, .map = .x0f, .opcode = 0x7f, .modrm = .reg }, .operands = &.{ mem(128, .write), x(128, .read, .zero) }, .features = sse2 },
        .{ .mnemonic = "movdqa", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x6f, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero) }, .features = sse2 },
        .{ .mnemonic = "movdqa", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x7f, .modrm = .reg }, .operands = &.{ mem(128, .write), x(128, .read, .zero) }, .features = sse2 },
        .{ .mnemonic = "shufps", .encoding = .{ .map = .x0f, .opcode = 0xc6, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero), imm(8, 8, .zero) }, .features = sse },
        .{ .mnemonic = "shufpd", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0xc6, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero), imm(8, 8, .zero) }, .features = sse2 },
        .{ .mnemonic = "cmpps", .encoding = .{ .map = .x0f, .opcode = 0xc2, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero), imm(8, 8, .zero) }, .implicit = &.{mxcsr_rw}, .features = sse },
        .{ .mnemonic = "cmppd", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0xc2, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero), imm(8, 8, .zero) }, .implicit = &.{mxcsr_rw}, .features = sse2 },
        .{ .mnemonic = "movddup", .encoding = .{ .prefix = .xf2, .map = .x0f, .opcode = 0x12, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(64, .read, .zero) }, .features = sse3 },
        .{ .mnemonic = "pshufd", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x70, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero), imm(8, 8, .zero) }, .features = sse2 },
        .{ .mnemonic = "extractps", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x17, .modrm = .reg }, .operands = &.{ rm(32, .write), x(128, .read, .zero), imm(8, 8, .zero) }, .features = sse4_1 },
        .{ .mnemonic = "insertps", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x21, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xr(128, .read, .zero), imm(8, 8, .zero) }, .features = sse4_1 },
        .{ .mnemonic = "insertps", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x21, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), mem(32, .read), imm(8, 8, .zero) }, .features = sse4_1 },
        .{ .mnemonic = "movss", .encoding = .{ .prefix = .xf3, .map = .x0f, .opcode = 0x10, .modrm = .reg }, .operands = &.{ x(32, .write, .preserve), xr(32, .read, .zero) }, .features = sse },
        .{ .mnemonic = "movsd", .encoding = .{ .prefix = .xf2, .map = .x0f, .opcode = 0x10, .modrm = .reg }, .operands = &.{ x(64, .write, .preserve), xr(64, .read, .zero) }, .features = sse2 },
    };
    break :blk out;
};

const extensions: []const Entry = blk: {
    var out: []const Entry = &.{};
    for ([_]struct { []const u8, u8, u16 }{
        .{ "bw", 0x20, 64 },
        .{ "bd", 0x21, 32 },
        .{ "bq", 0x22, 16 },
        .{ "wd", 0x23, 64 },
        .{ "wq", 0x24, 32 },
        .{ "dq", 0x25, 64 },
    }) |e| for ([_]struct { []const u8, u8 }{ .{ "sx", 0 }, .{ "zx", 0x10 } }) |sign| {
        const opcode = e[1] + sign[1];
        const stem = "pmov" ++ sign[0] ++ e[0];
        out = out ++ &[_]Entry{
            .{ .mnemonic = stem, .encoding = .{ .prefix = .x66, .map = .x0f38, .opcode = opcode, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(e[2], .read, .zero) }, .features = sse4_1 },
            .{ .mnemonic = "v" ++ stem, .encoding = vexOn(.x66, .x0f38, opcode, false, false, .reg), .operands = &.{ x(128, .write, .zero), xrm(e[2], .read, .zero) }, .features = avx },
            .{ .mnemonic = "v" ++ stem, .encoding = vexOn(.x66, .x0f38, opcode, false, true, .reg), .operands = &.{ x(256, .write, .zero), xrm(e[2] * 2, .read, .zero) }, .features = avx2 },
        };
        for ([_]u16{ 128, 256, 512 }) |l| out = out ++ &[_]Entry{.{
            .mnemonic = "v" ++ stem,
            .encoding = evexOn(.x66, .x0f38, opcode, false, l, .reg),
            .operands = &.{ x(l, .write, .zero), xrm(e[2] * (l / 128), .read, .zero) },
            .features = if (std.mem.eql(u8, e[0], "bw")) avx512bw(l) else avx512(l),
        }};
    };
    for ([_]struct { []const u8, u8, u16, u16 }{
        .{ "wb", 0x30, 16, 8 },
        .{ "db", 0x31, 32, 8 },
        .{ "qb", 0x32, 64, 8 },
        .{ "dw", 0x33, 32, 16 },
        .{ "qw", 0x34, 64, 16 },
        .{ "qd", 0x35, 64, 32 },
    }) |t| for ([_]u16{ 128, 256, 512 }) |l| {
        out = out ++ &[_]Entry{.{
            .mnemonic = "vpmov" ++ t[0],
            .encoding = evexOn(.xf3, .x0f38, t[1], false, l, .reg),
            .operands = &.{ mem(l * t[3] / t[2], .write), x(l, .read, .zero) },
            .features = if (std.mem.eql(u8, t[0], "wb")) avx512bw(l) else avx512(l),
        }};
    };
    out = out ++ &[_]Entry{
        .{ .mnemonic = "vpermd", .encoding = vexOn(.x66, .x0f38, 0x36, false, true, .reg), .operands = &.{ x(256, .write, .zero), vvvv(xmm, 256, .read), xrm(256, .read, .zero) }, .features = avx2 },
        .{ .mnemonic = "vpermps", .encoding = vexOn(.x66, .x0f38, 0x16, false, true, .reg), .operands = &.{ x(256, .write, .zero), vvvv(xmm, 256, .read), xrm(256, .read, .zero) }, .features = avx2 },
        .{ .mnemonic = "vpermq", .encoding = vexOn(.x66, .x0f3a, 0x00, true, true, .reg), .operands = &.{ x(256, .write, .zero), xrm(256, .read, .zero), imm(8, 8, .zero) }, .features = avx2 },
        .{ .mnemonic = "vpermpd", .encoding = vexOn(.x66, .x0f3a, 0x01, true, true, .reg), .operands = &.{ x(256, .write, .zero), xrm(256, .read, .zero), imm(8, 8, .zero) }, .features = avx2 },
    };
    for ([_]struct { []const u8, u8 }{ .{ "blendps", 0x0c }, .{ "blendpd", 0x0d }, .{ "pblendw", 0x0e } }) |e| {
        out = out ++ &[_]Entry{
            .{ .mnemonic = e[0], .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = e[1], .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero), imm(8, 8, .zero) }, .features = sse4_1 },
            .{ .mnemonic = "v" ++ e[0], .encoding = vexOn(.x66, .x0f3a, e[1], false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(128, .read, .zero), imm(8, 8, .zero) }, .features = avx },
        };
        if (e[1] != 0x0e) out = out ++ &[_]Entry{.{ .mnemonic = "v" ++ e[0], .encoding = vexOn(.x66, .x0f3a, e[1], false, true, .reg), .operands = &.{ x(256, .write, .zero), vvvv(xmm, 256, .read), xrm(256, .read, .zero), imm(8, 8, .zero) }, .features = avx }};
    }
    for ([_]u16{ 128, 256 }) |l| out = out ++ &[_]Entry{.{ .mnemonic = "vpblendd", .encoding = vexOn(.x66, .x0f3a, 0x02, false, l == 256, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero), imm(8, 8, .zero) }, .features = avx2 }};
    for ([_]u16{ 256, 512 }) |l| out = out ++ &[_]Entry{
        .{ .mnemonic = "vpermd", .encoding = evexOn(.x66, .x0f38, 0x36, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx512(l) },
        .{ .mnemonic = "vpermps", .encoding = evexOn(.x66, .x0f38, 0x16, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx512(l) },
        .{ .mnemonic = "vpermq", .encoding = evexOn(.x66, .x0f38, 0x36, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx512(l) },
        .{ .mnemonic = "vpermpd", .encoding = evexOn(.x66, .x0f38, 0x16, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx512(l) },
    };
    break :blk out;
};

pub const entries: []const Entry = scalar ++ control ++ vector ++ floating ++ bitwise ++ advanced ++ extended ++ opmask ++ streaming ++ integral ++ avx2_wide ++ avx512_wide ++ extensions;

const avx2_wide: []const Entry = blk: {
    @setEvalBranchQuota(400_000);
    var out: []const Entry = &.{};
    for (packs) |p| {
        const pd = p.prefix == .x66;
        for ([_]u16{ 128, 256 }) |l| {
            const long = l == 256;
            for (orders) |o| out = out ++ &[_]Entry{.{
                .mnemonic = "vfmadd" ++ o.name ++ p.suffix,
                .encoding = vexOn(.x66, .x0f38, 0x98 + o.offset, pd, long, .reg),
                .operands = &.{ x(l, .read_write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) },
                .implicit = &.{mxcsr_rw},
                .features = fma,
            }};
            out = out ++ &[_]Entry{.{
                .mnemonic = "vcmp" ++ p.suffix,
                .encoding = vexOn(p.prefix, .x0f, 0xc2, false, long, .reg),
                .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero), imm(8, 8, .zero) },
                .implicit = &.{mxcsr_rw},
                .features = avx,
            }};
        }
    }
    const vex_int_ops = [_]struct { name: []const u8, map: spec.Map, opcode: u8 }{
        .{ .name = "vpaddb", .map = .x0f, .opcode = 0xfc },
        .{ .name = "vpaddw", .map = .x0f, .opcode = 0xfd },
        .{ .name = "vpaddd", .map = .x0f, .opcode = 0xfe },
        .{ .name = "vpaddq", .map = .x0f, .opcode = 0xd4 },
        .{ .name = "vpsubb", .map = .x0f, .opcode = 0xf8 },
        .{ .name = "vpsubw", .map = .x0f, .opcode = 0xf9 },
        .{ .name = "vpsubd", .map = .x0f, .opcode = 0xfa },
        .{ .name = "vpsubq", .map = .x0f, .opcode = 0xfb },
        .{ .name = "vpmullw", .map = .x0f, .opcode = 0xd5 },
        .{ .name = "vpmulld", .map = .x0f38, .opcode = 0x40 },
        .{ .name = "vpmuludq", .map = .x0f, .opcode = 0xf4 },
        .{ .name = "vpand", .map = .x0f, .opcode = 0xdb },
        .{ .name = "vpandn", .map = .x0f, .opcode = 0xdf },
        .{ .name = "vpor", .map = .x0f, .opcode = 0xeb },
        .{ .name = "vpxor", .map = .x0f, .opcode = 0xef },
        .{ .name = "vpunpcklbw", .map = .x0f, .opcode = 0x60 },
        .{ .name = "vpunpcklwd", .map = .x0f, .opcode = 0x61 },
        .{ .name = "vpunpckldq", .map = .x0f, .opcode = 0x62 },
        .{ .name = "vpunpcklqdq", .map = .x0f, .opcode = 0x6c },
        .{ .name = "vpshufb", .map = .x0f38, .opcode = 0x00 },
        .{ .name = "vpcmpeqb", .map = .x0f, .opcode = 0x74 },
        .{ .name = "vpcmpeqw", .map = .x0f, .opcode = 0x75 },
        .{ .name = "vpcmpeqd", .map = .x0f, .opcode = 0x76 },
        .{ .name = "vpcmpeqq", .map = .x0f38, .opcode = 0x29 },
        .{ .name = "vpcmpgtb", .map = .x0f, .opcode = 0x64 },
        .{ .name = "vpcmpgtw", .map = .x0f, .opcode = 0x65 },
        .{ .name = "vpcmpgtd", .map = .x0f, .opcode = 0x66 },
        .{ .name = "vpcmpgtq", .map = .x0f38, .opcode = 0x37 },
        .{ .name = "vpaddusb", .map = .x0f, .opcode = 0xdc },
        .{ .name = "vpaddusw", .map = .x0f, .opcode = 0xdd },
        .{ .name = "vpaddsb", .map = .x0f, .opcode = 0xec },
        .{ .name = "vpaddsw", .map = .x0f, .opcode = 0xed },
        .{ .name = "vpsubusb", .map = .x0f, .opcode = 0xd8 },
        .{ .name = "vpsubusw", .map = .x0f, .opcode = 0xd9 },
        .{ .name = "vpsubsb", .map = .x0f, .opcode = 0xe8 },
        .{ .name = "vpsubsw", .map = .x0f, .opcode = 0xe9 },
        .{ .name = "vpminsb", .map = .x0f38, .opcode = 0x38 },
        .{ .name = "vpminsw", .map = .x0f, .opcode = 0xea },
        .{ .name = "vpminsd", .map = .x0f38, .opcode = 0x39 },
        .{ .name = "vpminub", .map = .x0f, .opcode = 0xda },
        .{ .name = "vpminuw", .map = .x0f38, .opcode = 0x3a },
        .{ .name = "vpminud", .map = .x0f38, .opcode = 0x3b },
        .{ .name = "vpmaxsb", .map = .x0f38, .opcode = 0x3c },
        .{ .name = "vpmaxsw", .map = .x0f, .opcode = 0xee },
        .{ .name = "vpmaxsd", .map = .x0f38, .opcode = 0x3d },
        .{ .name = "vpmaxub", .map = .x0f, .opcode = 0xde },
        .{ .name = "vpmaxuw", .map = .x0f38, .opcode = 0x3e },
        .{ .name = "vpmaxud", .map = .x0f38, .opcode = 0x3f },
        .{ .name = "vpacksswb", .map = .x0f, .opcode = 0x63 },
    };
    for ([_]u16{ 128, 256 }) |l| {
        const long = l == 256;
        const int_feat = if (long) avx2 else avx;
        for (vex_int_ops) |op| out = out ++ &[_]Entry{.{
            .mnemonic = op.name,
            .encoding = vexOn(.x66, op.map, op.opcode, false, long, .reg),
            .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) },
            .features = int_feat,
        }};
        out = out ++ &[_]Entry{
            .{ .mnemonic = "vpmovmskb", .encoding = vexOn(.x66, .x0f, 0xd7, false, long, .reg), .operands = &.{ reg(32, .write), xr(l, .read, .zero) }, .features = int_feat },
            .{ .mnemonic = "vmovmskps", .encoding = vexOn(.none, .x0f, 0x50, false, long, .reg), .operands = &.{ reg(32, .write), xr(l, .read, .zero) }, .features = avx },
            .{ .mnemonic = "vmovmskpd", .encoding = vexOn(.x66, .x0f, 0x50, false, long, .reg), .operands = &.{ reg(32, .write), xr(l, .read, .zero) }, .features = avx },
        };
        out = out ++ &[_]Entry{
            .{ .mnemonic = "vmovdqu", .encoding = vexOn(.xf3, .x0f, 0x6f, false, long, .reg), .operands = &.{ x(l, .write, .zero), xrm(l, .read, .zero) }, .features = avx },
            .{ .mnemonic = "vmovdqu", .encoding = vexOn(.xf3, .x0f, 0x7f, false, long, .reg), .operands = &.{ mem(l, .write), x(l, .read, .zero) }, .features = avx },
            .{ .mnemonic = "vmovaps", .encoding = vexOn(.none, .x0f, 0x28, false, long, .reg), .operands = &.{ x(l, .write, .zero), xrm(l, .read, .zero) }, .features = avx },
            .{ .mnemonic = "vmovaps", .encoding = vexOn(.none, .x0f, 0x29, false, long, .reg), .operands = &.{ mem(l, .write), x(l, .read, .zero) }, .features = avx },
            .{ .mnemonic = "vbroadcastss", .encoding = vexOn(.x66, .x0f38, 0x18, false, long, .reg), .operands = &.{ x(l, .write, .zero), xr(128, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpbroadcastb", .encoding = vexOn(.x66, .x0f38, 0x78, false, long, .reg), .operands = &.{ x(l, .write, .zero), xr(128, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpbroadcastw", .encoding = vexOn(.x66, .x0f38, 0x79, false, long, .reg), .operands = &.{ x(l, .write, .zero), xr(128, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpbroadcastd", .encoding = vexOn(.x66, .x0f38, 0x58, false, long, .reg), .operands = &.{ x(l, .write, .zero), xr(128, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpbroadcastq", .encoding = vexOn(.x66, .x0f38, 0x59, false, long, .reg), .operands = &.{ x(l, .write, .zero), xr(128, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpslld", .encoding = vexOn(.x66, .x0f, 0x72, false, long, .{ .digit = 6 }), .operands = &.{ vvvv(xmm, l, .write), xr(l, .read, .zero), imm(8, 8, .zero) }, .features = int_feat },
            .{ .mnemonic = "vpsrld", .encoding = vexOn(.x66, .x0f, 0x72, false, long, .{ .digit = 2 }), .operands = &.{ vvvv(xmm, l, .write), xr(l, .read, .zero), imm(8, 8, .zero) }, .features = int_feat },
            .{ .mnemonic = "vpsrad", .encoding = vexOn(.x66, .x0f, 0x72, false, long, .{ .digit = 4 }), .operands = &.{ vvvv(xmm, l, .write), xr(l, .read, .zero), imm(8, 8, .zero) }, .features = int_feat },
            .{ .mnemonic = "vpsllq", .encoding = vexOn(.x66, .x0f, 0x73, false, long, .{ .digit = 6 }), .operands = &.{ vvvv(xmm, l, .write), xr(l, .read, .zero), imm(8, 8, .zero) }, .features = int_feat },
            .{ .mnemonic = "vpsrlq", .encoding = vexOn(.x66, .x0f, 0x73, false, long, .{ .digit = 2 }), .operands = &.{ vvvv(xmm, l, .write), xr(l, .read, .zero), imm(8, 8, .zero) }, .features = int_feat },
            .{ .mnemonic = "vpsllvd", .encoding = vexOn(.x66, .x0f38, 0x47, false, long, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpsllvq", .encoding = vexOn(.x66, .x0f38, 0x47, true, long, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpsrlvd", .encoding = vexOn(.x66, .x0f38, 0x45, false, long, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpsrlvq", .encoding = vexOn(.x66, .x0f38, 0x45, true, long, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx2 },
            .{ .mnemonic = "vpsravd", .encoding = vexOn(.x66, .x0f38, 0x46, false, long, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = avx2 },
        };
    }
    const index = imm(8, 8, .zero);
    out = out ++ &[_]Entry{
        .{ .mnemonic = "vbroadcastsd", .encoding = vexOn(.x66, .x0f38, 0x19, false, true, .reg), .operands = &.{ x(256, .write, .zero), xr(128, .read, .zero) }, .features = avx2 },
        .{ .mnemonic = "vextractf128", .encoding = vexOn(.x66, .x0f3a, 0x19, false, true, .reg), .operands = &.{ xrm(128, .write, .zero), x(256, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vinsertf128", .encoding = vexOn(.x66, .x0f3a, 0x18, false, true, .reg), .operands = &.{ x(256, .write, .zero), vvvv(xmm, 256, .read), xrm(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vextracti128", .encoding = vexOn(.x66, .x0f3a, 0x39, false, true, .reg), .operands = &.{ xrm(128, .write, .zero), x(256, .read, .zero), index }, .features = avx2 },
        .{ .mnemonic = "vinserti128", .encoding = vexOn(.x66, .x0f3a, 0x38, false, true, .reg), .operands = &.{ x(256, .write, .zero), vvvv(xmm, 256, .read), xrm(128, .read, .zero), index }, .features = avx2 },
        .{ .mnemonic = "vpshufd", .encoding = vexOn(.x66, .x0f, 0x70, false, false, .reg), .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vshufpd", .encoding = vexOn(.x66, .x0f, 0xc6, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vinsertps", .encoding = vexOn(.x66, .x0f3a, 0x21, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xr(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vmovd", .encoding = vexOn(.x66, .x0f, 0x6e, false, false, .reg), .operands = &.{ x(32, .write, .zero), rm(32, .read) }, .features = avx },
        .{ .mnemonic = "vmovd", .encoding = vexOn(.x66, .x0f, 0x7e, false, false, .reg), .operands = &.{ rm(32, .write), x(32, .read, .zero) }, .features = avx },
        .{ .mnemonic = "vmovq", .encoding = vexOn(.x66, .x0f, 0x6e, true, false, .reg), .operands = &.{ x(64, .write, .zero), rm(64, .read) }, .features = avx },
        .{ .mnemonic = "vmovq", .encoding = vexOn(.x66, .x0f, 0x7e, true, false, .reg), .operands = &.{ rm(64, .write), x(64, .read, .zero) }, .features = avx },
        .{ .mnemonic = "vmovss", .encoding = vexOn(.xf3, .x0f, 0x10, false, false, .reg), .operands = &.{ x(32, .write, .zero), mem(32, .read) }, .features = avx },
        .{ .mnemonic = "vmovss", .encoding = vexOn(.xf3, .x0f, 0x11, false, false, .reg), .operands = &.{ mem(32, .write), x(32, .read, .zero) }, .features = avx },
        .{ .mnemonic = "vmovsd", .encoding = vexOn(.xf2, .x0f, 0x10, false, false, .reg), .operands = &.{ x(64, .write, .zero), mem(64, .read) }, .features = avx },
        .{ .mnemonic = "vmovsd", .encoding = vexOn(.xf2, .x0f, 0x11, false, false, .reg), .operands = &.{ mem(64, .write), x(64, .read, .zero) }, .features = avx },
        .{ .mnemonic = "vucomiss", .encoding = vexOn(.none, .x0f, 0x2e, false, false, .reg), .operands = &.{ x(32, .read, .zero), xrm(32, .read, .zero) }, .implicit = &.{mxcsr_rw}, .flags = arithmetic, .features = avx },
        .{ .mnemonic = "vucomisd", .encoding = vexOn(.x66, .x0f, 0x2e, false, false, .reg), .operands = &.{ x(64, .read, .zero), xrm(64, .read, .zero) }, .implicit = &.{mxcsr_rw}, .flags = arithmetic, .features = avx },
        .{ .mnemonic = "vroundss", .encoding = vexOn(.x66, .x0f3a, 0x0a, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(32, .read, .zero), index }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vroundsd", .encoding = vexOn(.x66, .x0f3a, 0x0b, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(64, .read, .zero), index }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvtss2sd", .encoding = vexOn(.xf3, .x0f, 0x5a, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(32, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvtsd2ss", .encoding = vexOn(.xf2, .x0f, 0x5a, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(64, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvtsi2ss", .encoding = vexOn(.xf3, .x0f, 0x2a, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(32, .read) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvtsi2ss", .encoding = vexOn(.xf3, .x0f, 0x2a, true, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(64, .read) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvtsi2sd", .encoding = vexOn(.xf2, .x0f, 0x2a, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(32, .read) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvtsi2sd", .encoding = vexOn(.xf2, .x0f, 0x2a, true, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(64, .read) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvttss2si", .encoding = vexOn(.xf3, .x0f, 0x2c, false, false, .reg), .operands = &.{ reg(32, .write), xrm(32, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvttss2si", .encoding = vexOn(.xf3, .x0f, 0x2c, true, false, .reg), .operands = &.{ reg(64, .write), xrm(32, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvttsd2si", .encoding = vexOn(.xf2, .x0f, 0x2c, false, false, .reg), .operands = &.{ reg(32, .write), xrm(64, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vcvttsd2si", .encoding = vexOn(.xf2, .x0f, 0x2c, true, false, .reg), .operands = &.{ reg(64, .write), xrm(64, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = avx },
        .{ .mnemonic = "vpextrb", .encoding = vexOn(.x66, .x0f3a, 0x14, false, false, .reg), .operands = &.{ rmReg(32, .write), x(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vpextrw", .encoding = vexOn(.x66, .x0f, 0xc5, false, false, .reg), .operands = &.{ reg(32, .write), xr(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vpextrw", .encoding = vexOn(.x66, .x0f3a, 0x15, false, false, .reg), .operands = &.{ mem(16, .write), x(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vpextrd", .encoding = vexOn(.x66, .x0f3a, 0x16, false, false, .reg), .operands = &.{ rm(32, .write), x(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vpextrq", .encoding = vexOn(.x66, .x0f3a, 0x16, true, false, .reg), .operands = &.{ rm(64, .write), x(128, .read, .zero), index }, .features = avx },
        .{ .mnemonic = "vpinsrb", .encoding = vexOn(.x66, .x0f3a, 0x20, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rmReg(32, .read), index }, .features = avx },
        .{ .mnemonic = "vpinsrw", .encoding = vexOn(.x66, .x0f, 0xc4, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rmReg(32, .read), index }, .features = avx },
        .{ .mnemonic = "vpinsrd", .encoding = vexOn(.x66, .x0f3a, 0x22, false, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(32, .read), index }, .features = avx },
        .{ .mnemonic = "vpinsrq", .encoding = vexOn(.x66, .x0f3a, 0x22, true, false, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(64, .read), index }, .features = avx },
        .{ .mnemonic = "vzeroupper", .encoding = vexOn(.none, .x0f, 0x77, false, false, .none), .features = avx },
    };
    break :blk out;
};

const avx512_wide: []const Entry = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const Entry = &.{};
    const index = imm(8, 8, .zero);
    for (vector_lengths) |l| {
        const f = avx512(l);
        const bw = avx512bw(l);
        const dq = avx512dq(l);
        for (elements) |p| {
            const lanes = l / p.bits;
            out = out ++ &[_]Entry{
                .{ .mnemonic = "vcmp" ++ p.suffix, .encoding = evexOn(p.prefix, .x0f, 0xc2, p.w, l, .reg), .operands = &.{ kreg(lanes, .write), vvvv(xmm, l, .read), xrm(l, .read, .zero), index }, .implicit = &.{mxcsr_rw}, .features = f },
                .{ .mnemonic = "vblendm" ++ p.suffix, .encoding = evexOn(.x66, .x0f38, 0x65, p.w, l, .reg), .operands = &.{ x(l, .write, .zero), writemask(lanes), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            };
        }
        out = out ++ &[_]Entry{
            .{ .mnemonic = "vpaddb", .encoding = evexOn(.x66, .x0f, 0xfc, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpaddw", .encoding = evexOn(.x66, .x0f, 0xfd, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpsubb", .encoding = evexOn(.x66, .x0f, 0xf8, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpsubw", .encoding = evexOn(.x66, .x0f, 0xf9, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpaddusb", .encoding = evexOn(.x66, .x0f, 0xdc, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpaddusw", .encoding = evexOn(.x66, .x0f, 0xdd, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpaddsb", .encoding = evexOn(.x66, .x0f, 0xec, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpaddsw", .encoding = evexOn(.x66, .x0f, 0xed, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpsubusb", .encoding = evexOn(.x66, .x0f, 0xd8, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpsubusw", .encoding = evexOn(.x66, .x0f, 0xd9, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpsubsb", .encoding = evexOn(.x66, .x0f, 0xe8, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpsubsw", .encoding = evexOn(.x66, .x0f, 0xe9, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpminsb", .encoding = evexOn(.x66, .x0f38, 0x38, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpminsw", .encoding = evexOn(.x66, .x0f, 0xea, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpminsd", .encoding = evexOn(.x66, .x0f38, 0x39, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpminsq", .encoding = evexOn(.x66, .x0f38, 0x39, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpminub", .encoding = evexOn(.x66, .x0f, 0xda, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpminuw", .encoding = evexOn(.x66, .x0f38, 0x3a, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpminud", .encoding = evexOn(.x66, .x0f38, 0x3b, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpminuq", .encoding = evexOn(.x66, .x0f38, 0x3b, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpmaxsb", .encoding = evexOn(.x66, .x0f38, 0x3c, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpmaxsw", .encoding = evexOn(.x66, .x0f, 0xee, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpmaxsd", .encoding = evexOn(.x66, .x0f38, 0x3d, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpmaxsq", .encoding = evexOn(.x66, .x0f38, 0x3d, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpmaxub", .encoding = evexOn(.x66, .x0f, 0xde, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpmaxuw", .encoding = evexOn(.x66, .x0f38, 0x3e, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpmaxud", .encoding = evexOn(.x66, .x0f38, 0x3f, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpmaxuq", .encoding = evexOn(.x66, .x0f38, 0x3f, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpsubd", .encoding = evexOn(.x66, .x0f, 0xfa, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpsubq", .encoding = evexOn(.x66, .x0f, 0xfb, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpmullw", .encoding = evexOn(.x66, .x0f, 0xd5, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpmulld", .encoding = evexOn(.x66, .x0f38, 0x40, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpmullq", .encoding = evexOn(.x66, .x0f38, 0x40, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = dq },
            .{ .mnemonic = "vpandd", .encoding = evexOn(.x66, .x0f, 0xdb, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpandq", .encoding = evexOn(.x66, .x0f, 0xdb, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpandnd", .encoding = evexOn(.x66, .x0f, 0xdf, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpandnq", .encoding = evexOn(.x66, .x0f, 0xdf, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpord", .encoding = evexOn(.x66, .x0f, 0xeb, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vporq", .encoding = evexOn(.x66, .x0f, 0xeb, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpcmpb", .encoding = evexOn(.x66, .x0f3a, 0x3f, false, l, .reg), .operands = &.{ kreg(l / 8, .write), vvvv(xmm, l, .read), xrm(l, .read, .zero), index }, .features = bw },
            .{ .mnemonic = "vpcmpw", .encoding = evexOn(.x66, .x0f3a, 0x3f, true, l, .reg), .operands = &.{ kreg(l / 16, .write), vvvv(xmm, l, .read), xrm(l, .read, .zero), index }, .features = bw },
            .{ .mnemonic = "vpcmpub", .encoding = evexOn(.x66, .x0f3a, 0x3e, false, l, .reg), .operands = &.{ kreg(l / 8, .write), vvvv(xmm, l, .read), xrm(l, .read, .zero), index }, .features = bw },
            .{ .mnemonic = "vpcmpuw", .encoding = evexOn(.x66, .x0f3a, 0x3e, true, l, .reg), .operands = &.{ kreg(l / 16, .write), vvvv(xmm, l, .read), xrm(l, .read, .zero), index }, .features = bw },
            .{ .mnemonic = "vpcmpud", .encoding = evexOn(.x66, .x0f3a, 0x1e, false, l, .reg), .operands = &.{ kreg(l / 32, .write), vvvv(xmm, l, .read), xrm(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vpcmpuq", .encoding = evexOn(.x66, .x0f3a, 0x1e, true, l, .reg), .operands = &.{ kreg(l / 64, .write), vvvv(xmm, l, .read), xrm(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vpblendmb", .encoding = evexOn(.x66, .x0f38, 0x66, false, l, .reg), .operands = &.{ x(l, .write, .zero), writemask(l / 8), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpblendmw", .encoding = evexOn(.x66, .x0f38, 0x66, true, l, .reg), .operands = &.{ x(l, .write, .zero), writemask(l / 16), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = bw },
            .{ .mnemonic = "vpblendmd", .encoding = evexOn(.x66, .x0f38, 0x64, false, l, .reg), .operands = &.{ x(l, .write, .zero), writemask(l / 32), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpblendmq", .encoding = evexOn(.x66, .x0f38, 0x64, true, l, .reg), .operands = &.{ x(l, .write, .zero), writemask(l / 64), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpmovm2b", .encoding = evexOn(.xf3, .x0f38, 0x28, false, l, .reg), .operands = &.{ x(l, .write, .zero), krm(.register, l / 8, .read) }, .features = bw },
            .{ .mnemonic = "vpmovm2w", .encoding = evexOn(.xf3, .x0f38, 0x28, true, l, .reg), .operands = &.{ x(l, .write, .zero), krm(.register, l / 16, .read) }, .features = bw },
            .{ .mnemonic = "vpmovm2d", .encoding = evexOn(.xf3, .x0f38, 0x38, false, l, .reg), .operands = &.{ x(l, .write, .zero), krm(.register, l / 32, .read) }, .features = dq },
            .{ .mnemonic = "vpmovm2q", .encoding = evexOn(.xf3, .x0f38, 0x38, true, l, .reg), .operands = &.{ x(l, .write, .zero), krm(.register, l / 64, .read) }, .features = dq },
            .{ .mnemonic = "vpbroadcastb", .encoding = evexOn(.x66, .x0f38, 0x7a, false, l, .reg), .operands = &.{ x(l, .write, .zero), rmReg(32, .read) }, .features = bw },
            .{ .mnemonic = "vpbroadcastw", .encoding = evexOn(.x66, .x0f38, 0x7b, false, l, .reg), .operands = &.{ x(l, .write, .zero), rmReg(32, .read) }, .features = bw },
            .{ .mnemonic = "vpbroadcastd", .encoding = evexOn(.x66, .x0f38, 0x7c, false, l, .reg), .operands = &.{ x(l, .write, .zero), rmReg(32, .read) }, .features = f },
            .{ .mnemonic = "vpbroadcastq", .encoding = evexOn(.x66, .x0f38, 0x7c, true, l, .reg), .operands = &.{ x(l, .write, .zero), rmReg(64, .read) }, .features = f },
            .{ .mnemonic = "vbroadcastss", .encoding = evexOn(.x66, .x0f38, 0x18, false, l, .reg), .operands = &.{ x(l, .write, .zero), xr(128, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpslld", .encoding = evexOn(.x66, .x0f, 0x72, false, l, .{ .digit = 6 }), .operands = &.{ vvvv(xmm, l, .write), xrm(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vpsrld", .encoding = evexOn(.x66, .x0f, 0x72, false, l, .{ .digit = 2 }), .operands = &.{ vvvv(xmm, l, .write), xrm(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vpsrad", .encoding = evexOn(.x66, .x0f, 0x72, false, l, .{ .digit = 4 }), .operands = &.{ vvvv(xmm, l, .write), xrm(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vpsllq", .encoding = evexOn(.x66, .x0f, 0x73, true, l, .{ .digit = 6 }), .operands = &.{ vvvv(xmm, l, .write), xrm(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vpsrlq", .encoding = evexOn(.x66, .x0f, 0x73, true, l, .{ .digit = 2 }), .operands = &.{ vvvv(xmm, l, .write), xrm(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vpsraq", .encoding = evexOn(.x66, .x0f, 0x72, true, l, .{ .digit = 4 }), .operands = &.{ vvvv(xmm, l, .write), xrm(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vpsllvd", .encoding = evexOn(.x66, .x0f38, 0x47, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpsllvq", .encoding = evexOn(.x66, .x0f38, 0x47, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpsrlvd", .encoding = evexOn(.x66, .x0f38, 0x45, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpsrlvq", .encoding = evexOn(.x66, .x0f38, 0x45, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpsravd", .encoding = evexOn(.x66, .x0f38, 0x46, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
            .{ .mnemonic = "vpsravq", .encoding = evexOn(.x66, .x0f38, 0x46, true, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(l, .read, .zero) }, .features = f },
        };
        if (l >= 256) out = out ++ &[_]Entry{
            .{ .mnemonic = "vbroadcastsd", .encoding = evexOn(.x66, .x0f38, 0x19, true, l, .reg), .operands = &.{ x(l, .write, .zero), xr(128, .read, .zero) }, .features = f },
            .{ .mnemonic = "vextractf32x4", .encoding = evexOn(.x66, .x0f3a, 0x19, false, l, .reg), .operands = &.{ xrm(128, .write, .zero), x(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vinsertf32x4", .encoding = evexOn(.x66, .x0f3a, 0x18, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(128, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vextracti32x4", .encoding = evexOn(.x66, .x0f3a, 0x39, false, l, .reg), .operands = &.{ xrm(128, .write, .zero), x(l, .read, .zero), index }, .features = f },
            .{ .mnemonic = "vinserti32x4", .encoding = evexOn(.x66, .x0f3a, 0x38, false, l, .reg), .operands = &.{ x(l, .write, .zero), vvvv(xmm, l, .read), xrm(128, .read, .zero), index }, .features = f },
        };
    }
    const e512 = avx512(512);
    const e128 = avx512(128);
    const bw512: spec.Features = .{ .avx512bw = true };
    const dq512: spec.Features = .{ .avx512dq = true };
    out = out ++ &[_]Entry{
        .{ .mnemonic = "vmovss", .encoding = evexOn(.xf3, .x0f, 0x10, false, 128, .reg), .operands = &.{ x(32, .write, .zero), mem(32, .read) }, .features = e512 },
        .{ .mnemonic = "vmovss", .encoding = evexOn(.xf3, .x0f, 0x11, false, 128, .reg), .operands = &.{ mem(32, .write), x(32, .read, .zero) }, .features = e512 },
        .{ .mnemonic = "vmovsd", .encoding = evexOn(.xf2, .x0f, 0x10, true, 128, .reg), .operands = &.{ x(64, .write, .zero), mem(64, .read) }, .features = e512 },
        .{ .mnemonic = "vmovsd", .encoding = evexOn(.xf2, .x0f, 0x11, true, 128, .reg), .operands = &.{ mem(64, .write), x(64, .read, .zero) }, .features = e512 },
        .{ .mnemonic = "vucomiss", .encoding = evexOn(.none, .x0f, 0x2e, false, 128, .reg), .operands = &.{ x(32, .read, .zero), xrm(32, .read, .zero) }, .implicit = &.{mxcsr_rw}, .flags = arithmetic, .features = e512 },
        .{ .mnemonic = "vucomisd", .encoding = evexOn(.x66, .x0f, 0x2e, true, 128, .reg), .operands = &.{ x(64, .read, .zero), xrm(64, .read, .zero) }, .implicit = &.{mxcsr_rw}, .flags = arithmetic, .features = e512 },
        .{ .mnemonic = "vrndscaless", .encoding = evexOn(.x66, .x0f3a, 0x0a, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(32, .read, .zero), index }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vrndscalesd", .encoding = evexOn(.x66, .x0f3a, 0x0b, true, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(64, .read, .zero), index }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvtss2sd", .encoding = evexOn(.xf3, .x0f, 0x5a, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(32, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvtsd2ss", .encoding = evexOn(.xf2, .x0f, 0x5a, true, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(64, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvtsi2ss", .encoding = evexOn(.xf3, .x0f, 0x2a, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(32, .read) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvtsi2ss", .encoding = evexOn(.xf3, .x0f, 0x2a, true, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(64, .read) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvtsi2sd", .encoding = evexOn(.xf2, .x0f, 0x2a, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(32, .read) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvtsi2sd", .encoding = evexOn(.xf2, .x0f, 0x2a, true, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(64, .read) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvttss2si", .encoding = evexOn(.xf3, .x0f, 0x2c, false, 128, .reg), .operands = &.{ reg(32, .write), xrm(32, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvttss2si", .encoding = evexOn(.xf3, .x0f, 0x2c, true, 128, .reg), .operands = &.{ reg(64, .write), xrm(32, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvttsd2si", .encoding = evexOn(.xf2, .x0f, 0x2c, false, 128, .reg), .operands = &.{ reg(32, .write), xrm(64, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vcvttsd2si", .encoding = evexOn(.xf2, .x0f, 0x2c, true, 128, .reg), .operands = &.{ reg(64, .write), xrm(64, .read, .zero) }, .implicit = &.{mxcsr_rw}, .features = e512 },
        .{ .mnemonic = "vmovd", .encoding = evexOn(.x66, .x0f, 0x6e, false, 128, .reg), .operands = &.{ x(32, .write, .zero), rm(32, .read) }, .features = e512 },
        .{ .mnemonic = "vmovd", .encoding = evexOn(.x66, .x0f, 0x7e, false, 128, .reg), .operands = &.{ rm(32, .write), x(32, .read, .zero) }, .features = e512 },
        .{ .mnemonic = "vmovq", .encoding = evexOn(.x66, .x0f, 0x6e, true, 128, .reg), .operands = &.{ x(64, .write, .zero), rm(64, .read) }, .features = e512 },
        .{ .mnemonic = "vmovq", .encoding = evexOn(.x66, .x0f, 0x7e, true, 128, .reg), .operands = &.{ rm(64, .write), x(64, .read, .zero) }, .features = e512 },
        .{ .mnemonic = "vpshufd", .encoding = evexOn(.x66, .x0f, 0x70, false, 128, .reg), .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero), index }, .features = e128 },
        .{ .mnemonic = "vpunpcklbw", .encoding = evexOn(.x66, .x0f, 0x60, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(128, .read, .zero) }, .features = avx512bw(128) },
        .{ .mnemonic = "vpshufb", .encoding = evexOn(.x66, .x0f38, 0x00, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(128, .read, .zero) }, .features = avx512bw(128) },
        .{ .mnemonic = "vshufpd", .encoding = evexOn(.x66, .x0f, 0xc6, true, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xrm(128, .read, .zero), index }, .features = e128 },
        .{ .mnemonic = "vinsertps", .encoding = evexOn(.x66, .x0f3a, 0x21, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), xr(128, .read, .zero), index }, .features = e512 },
        .{ .mnemonic = "vpextrb", .encoding = evexOn(.x66, .x0f3a, 0x14, false, 128, .reg), .operands = &.{ rmReg(32, .write), x(128, .read, .zero), index }, .features = bw512 },
        .{ .mnemonic = "vpextrw", .encoding = evexOn(.x66, .x0f, 0xc5, false, 128, .reg), .operands = &.{ reg(32, .write), xr(128, .read, .zero), index }, .features = bw512 },
        .{ .mnemonic = "vpextrd", .encoding = evexOn(.x66, .x0f3a, 0x16, false, 128, .reg), .operands = &.{ rm(32, .write), x(128, .read, .zero), index }, .features = dq512 },
        .{ .mnemonic = "vpextrq", .encoding = evexOn(.x66, .x0f3a, 0x16, true, 128, .reg), .operands = &.{ rm(64, .write), x(128, .read, .zero), index }, .features = dq512 },
        .{ .mnemonic = "vpinsrb", .encoding = evexOn(.x66, .x0f3a, 0x20, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rmReg(32, .read), index }, .features = bw512 },
        .{ .mnemonic = "vpinsrw", .encoding = evexOn(.x66, .x0f, 0xc4, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rmReg(32, .read), index }, .features = bw512 },
        .{ .mnemonic = "vpinsrd", .encoding = evexOn(.x66, .x0f3a, 0x22, false, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(32, .read), index }, .features = dq512 },
        .{ .mnemonic = "vpinsrq", .encoding = evexOn(.x66, .x0f3a, 0x22, true, 128, .reg), .operands = &.{ x(128, .write, .zero), vvvv(xmm, 128, .read), rm(64, .read), index }, .features = dq512 },
    };
    break :blk out;
};

fn lanewise(comptime mnemonic: []const u8, comptime map: spec.Map, comptime opcode: u8, comptime features: spec.Features) Entry {
    return .{
        .mnemonic = mnemonic,
        .encoding = .{ .prefix = .x66, .map = map, .opcode = opcode, .modrm = .reg },
        .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero) },
        .features = features,
    };
}

const integral: []const Entry = blk: {
    @setEvalBranchQuota(100_000);
    const insert = x(128, .read_write, .zero);
    const index = imm(8, 8, .zero);
    break :blk &[_]Entry{
        lanewise("paddb", .x0f, 0xfc, sse2),
        lanewise("paddw", .x0f, 0xfd, sse2),
        lanewise("paddd", .x0f, 0xfe, sse2),
        lanewise("psubb", .x0f, 0xf8, sse2),
        lanewise("psubw", .x0f, 0xf9, sse2),
        lanewise("psubd", .x0f, 0xfa, sse2),
        lanewise("pmullw", .x0f, 0xd5, sse2),
        lanewise("pmulld", .x0f38, 0x40, sse4_1),
        lanewise("pand", .x0f, 0xdb, sse2),
        lanewise("pandn", .x0f, 0xdf, sse2),
        lanewise("por", .x0f, 0xeb, sse2),
        lanewise("punpcklbw", .x0f, 0x60, sse2),
        lanewise("pshufb", .x0f38, 0x00, ssse3),
        lanewise("pcmpeqb", .x0f, 0x74, sse2),
        lanewise("pcmpeqw", .x0f, 0x75, sse2),
        lanewise("pcmpeqd", .x0f, 0x76, sse2),
        lanewise("pcmpeqq", .x0f38, 0x29, sse4_1),
        lanewise("pcmpgtb", .x0f, 0x64, sse2),
        lanewise("pcmpgtw", .x0f, 0x65, sse2),
        lanewise("pcmpgtd", .x0f, 0x66, sse2),
        lanewise("pcmpgtq", .x0f38, 0x37, sse4_2),
        lanewise("pminsb", .x0f38, 0x38, sse4_1),
        lanewise("pminsw", .x0f, 0xea, sse2),
        lanewise("pminsd", .x0f38, 0x39, sse4_1),
        lanewise("pminub", .x0f, 0xda, sse2),
        lanewise("pminuw", .x0f38, 0x3a, sse4_1),
        lanewise("pminud", .x0f38, 0x3b, sse4_1),
        lanewise("pmaxsb", .x0f38, 0x3c, sse4_1),
        lanewise("pmaxsw", .x0f, 0xee, sse2),
        lanewise("pmaxsd", .x0f38, 0x3d, sse4_1),
        lanewise("pmaxub", .x0f, 0xde, sse2),
        lanewise("pmaxuw", .x0f38, 0x3e, sse4_1),
        lanewise("pmaxud", .x0f38, 0x3f, sse4_1),
        .{ .mnemonic = "pblendvb", .encoding = .{ .prefix = .x66, .map = .x0f38, .opcode = 0x10, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero) }, .implicit = &.{mask0}, .features = sse4_1 },
        .{ .mnemonic = "blendvps", .encoding = .{ .prefix = .x66, .map = .x0f38, .opcode = 0x14, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero) }, .implicit = &.{mask0}, .features = sse4_1 },
        .{ .mnemonic = "blendvpd", .encoding = .{ .prefix = .x66, .map = .x0f38, .opcode = 0x15, .modrm = .reg }, .operands = &.{ x(128, .read_write, .zero), xrm(128, .read, .zero) }, .implicit = &.{mask0}, .features = sse4_1 },
        .{ .mnemonic = "pshuflw", .encoding = .{ .prefix = .xf2, .map = .x0f, .opcode = 0x70, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero), index }, .features = sse2 },
        .{ .mnemonic = "pshufhw", .encoding = .{ .prefix = .xf3, .map = .x0f, .opcode = 0x70, .modrm = .reg }, .operands = &.{ x(128, .write, .zero), xrm(128, .read, .zero), index }, .features = sse2 },
        .{ .mnemonic = "pextrb", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x14, .modrm = .reg }, .operands = &.{ rmReg(32, .write), x(128, .read, .zero), index }, .features = sse4_1 },
        .{ .mnemonic = "pextrb", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x14, .modrm = .reg }, .operands = &.{ mem(8, .write), x(128, .read, .zero), index }, .features = sse4_1 },
        .{ .mnemonic = "pextrw", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0xc5, .modrm = .reg }, .operands = &.{ reg(32, .write), xr(128, .read, .zero), index }, .features = sse2 },
        .{ .mnemonic = "pmovmskb", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0xd7, .modrm = .reg }, .operands = &.{ reg(32, .write), xr(128, .read, .zero) }, .features = sse2 },
        .{ .mnemonic = "movmskps", .encoding = .{ .map = .x0f, .opcode = 0x50, .modrm = .reg }, .operands = &.{ reg(32, .write), xr(128, .read, .zero) }, .features = sse },
        .{ .mnemonic = "movmskpd", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x50, .modrm = .reg }, .operands = &.{ reg(32, .write), xr(128, .read, .zero) }, .features = sse2 },
        lanewise("packsswb", .x0f, 0x63, sse2),
        .{ .mnemonic = "pextrw", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x15, .modrm = .reg }, .operands = &.{ mem(16, .write), x(128, .read, .zero), index }, .features = sse4_1 },
        .{ .mnemonic = "pextrd", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x16, .modrm = .reg }, .operands = &.{ rm(32, .write), x(128, .read, .zero), index }, .features = sse4_1 },
        .{ .mnemonic = "pextrq", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x16, .w = true, .modrm = .reg }, .operands = &.{ rm(64, .write), x(128, .read, .zero), index }, .features = sse4_1 },
        .{ .mnemonic = "pinsrb", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x20, .modrm = .reg }, .operands = &.{ insert, rmReg(32, .read), index }, .features = sse4_1 },
        .{ .mnemonic = "pinsrb", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x20, .modrm = .reg }, .operands = &.{ insert, mem(8, .read), index }, .features = sse4_1 },
        .{ .mnemonic = "pinsrw", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0xc4, .modrm = .reg }, .operands = &.{ insert, rmReg(32, .read), index }, .features = sse2 },
        .{ .mnemonic = "pinsrw", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0xc4, .modrm = .reg }, .operands = &.{ insert, mem(16, .read), index }, .features = sse2 },
        .{ .mnemonic = "pinsrd", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x22, .modrm = .reg }, .operands = &.{ insert, rm(32, .read), index }, .features = sse4_1 },
        .{ .mnemonic = "pinsrq", .encoding = .{ .prefix = .x66, .map = .x0f3a, .opcode = 0x22, .w = true, .modrm = .reg }, .operands = &.{ insert, rm(64, .read), index }, .features = sse4_1 },
        lanewise("psllw", .x0f, 0xf1, sse2),
        lanewise("psrlw", .x0f, 0xd1, sse2),
        lanewise("psraw", .x0f, 0xe1, sse2),
        lanewise("pslld", .x0f, 0xf2, sse2),
        lanewise("psrld", .x0f, 0xd2, sse2),
        lanewise("psrad", .x0f, 0xe2, sse2),
        lanewise("psllq", .x0f, 0xf3, sse2),
        lanewise("psrlq", .x0f, 0xd3, sse2),
        .{ .mnemonic = "psllw", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x71, .modrm = .{ .digit = 6 } }, .operands = &.{ xr(128, .read_write, .zero), index }, .features = sse2 },
        .{ .mnemonic = "psrlw", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x71, .modrm = .{ .digit = 2 } }, .operands = &.{ xr(128, .read_write, .zero), index }, .features = sse2 },
        .{ .mnemonic = "psraw", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x71, .modrm = .{ .digit = 4 } }, .operands = &.{ xr(128, .read_write, .zero), index }, .features = sse2 },
        .{ .mnemonic = "pslld", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x72, .modrm = .{ .digit = 6 } }, .operands = &.{ xr(128, .read_write, .zero), index }, .features = sse2 },
        .{ .mnemonic = "psrld", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x72, .modrm = .{ .digit = 2 } }, .operands = &.{ xr(128, .read_write, .zero), index }, .features = sse2 },
        .{ .mnemonic = "psrad", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x72, .modrm = .{ .digit = 4 } }, .operands = &.{ xr(128, .read_write, .zero), index }, .features = sse2 },
        .{ .mnemonic = "psllq", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x73, .modrm = .{ .digit = 6 } }, .operands = &.{ xr(128, .read_write, .zero), index }, .features = sse2 },
        .{ .mnemonic = "psrlq", .encoding = .{ .prefix = .x66, .map = .x0f, .opcode = 0x73, .modrm = .{ .digit = 2 } }, .operands = &.{ xr(128, .read_write, .zero), index }, .features = sse2 },
    };
};
