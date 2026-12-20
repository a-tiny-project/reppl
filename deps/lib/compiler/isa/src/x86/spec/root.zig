const std = @import("std");
const table = @import("table.zig");
const encoder = @import("encode.zig");
const decoder = @import("decode.zig");
const ops = @import("ops.zig");

pub const machine = @import("../../machine.zig");

pub const Access = machine.Access;
pub const Upper = machine.Upper;
pub const Defined = machine.Defined;
pub const Extend = machine.Extend;
pub const Kind = machine.Kind;
pub const Control = machine.Control;
pub const Reg = machine.Reg;
pub const Implicit = machine.Implicit;
pub const Slot = machine.Slot;
pub const Bind = machine.Bind;
pub const FlagEffect = machine.FlagEffect;
pub const Arg = machine.Arg;
pub const Address = machine.Address;
pub const Segment = machine.Segment;
pub const Imm = machine.Imm;
pub const Role = machine.Role;
pub const Derived = machine.Derived;
pub const Described = machine.Described;
pub const Range = machine.Range;

pub const Class = enum(u8) {
    gpr = 0,
    xmm = 1,
    mask = 2,
    control = 3,
};

pub const allocatable_classes: usize = 3;
pub const slot_bits: u16 = 64;
pub const address_class: u8 = @backingInt(Class.gpr);
pub const condition_bits: u7 = 4;
pub const frame_offset: Range = .of(32, true);

pub const displacement = ops.displacement;

pub const gpr: u8 = @backingInt(Class.gpr);
pub const xmm: u8 = @backingInt(Class.xmm);
pub const control: u8 = @backingInt(Class.control);
pub const mask: u8 = @backingInt(Class.mask);

pub const Gpr = enum(u4) { rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15 };

pub const rax: Reg = .{ .class = gpr, .index = 0 };
pub const rcx: Reg = .{ .class = gpr, .index = 1 };
pub const rdx: Reg = .{ .class = gpr, .index = 2 };
pub const rsp: Reg = .{ .class = gpr, .index = 4 };
pub const rbp: Reg = .{ .class = gpr, .index = 5 };
pub const r11: Reg = .{ .class = gpr, .index = 11 };
pub const mxcsr: Reg = .{ .class = control, .index = 0 };
pub const fpcw: Reg = .{ .class = control, .index = 1 };

pub const Flag = enum(u3) { cf, pf, af, zf, sf, of };
pub const Flags = machine.Flags(Flag);

pub const Condition = enum(u4) {
    o = 0x0,
    no = 0x1,
    b = 0x2,
    ae = 0x3,
    e = 0x4,
    ne = 0x5,
    be = 0x6,
    a = 0x7,
    s = 0x8,
    ns = 0x9,
    p = 0xa,
    np = 0xb,
    l = 0xc,
    ge = 0xd,
    le = 0xe,
    g = 0xf,

    pub fn reads(self: Condition) Flags.Set {
        return switch (@as(u3, @intCast(@backingInt(self) >> 1))) {
            0 => .initMany(&.{.of}),
            1 => .initMany(&.{.cf}),
            2 => .initMany(&.{.zf}),
            3 => .initMany(&.{ .cf, .zf }),
            4 => .initMany(&.{.sf}),
            5 => .initMany(&.{.pf}),
            6 => .initMany(&.{ .sf, .of }),
            7 => .initMany(&.{ .zf, .sf, .of }),
        };
    }

    pub fn inverse(self: Condition) Condition {
        return @fromBackingInt(@backingInt(self) ^ 1);
    }
};

pub const Features = packed struct(u32) {
    cmov: bool = false,
    sse: bool = false,
    sse2: bool = false,
    sse3: bool = false,
    ssse3: bool = false,
    sse4_1: bool = false,
    sse4_2: bool = false,
    popcnt: bool = false,
    avx: bool = false,
    avx2: bool = false,
    fma: bool = false,
    bmi1: bool = false,
    bmi2: bool = false,
    lzcnt: bool = false,
    avx512f: bool = false,
    avx512vl: bool = false,
    avx512bw: bool = false,
    avx512dq: bool = false,
    reserved: u14 = 0,

    pub fn within(self: Features, available: Features) bool {
        const a: u32 = @bitCast(self);
        const b: u32 = @bitCast(available);
        return a & ~b == 0;
    }

    pub fn merge(self: Features, other: Features) Features {
        const a: u32 = @bitCast(self);
        const b: u32 = @bitCast(other);
        return @bitCast(a | b);
    }

    pub fn bits(self: Features) u32 {
        return @bitCast(self);
    }

    pub fn profile(self: Features) Profile {
        if (v4_features.within(self)) return .x86_64_v4;
        if (v3_features.within(self)) return .x86_64_v3;
        return .x86_64_v2;
    }
};

pub const CpuidRegs = struct {
    eax: u32 = 0,
    ebx: u32 = 0,
    ecx: u32 = 0,
    edx: u32 = 0,
};

pub const xcr0_ymm_mask: u32 = 0x06;
pub const xcr0_zmm_mask: u32 = 0xe6;

pub fn decodeHostCpuid(
    max_leaf: u32,
    leaf1: CpuidRegs,
    leaf7: CpuidRegs,
    max_ext_leaf: u32,
    ext1: CpuidRegs,
    xcr0_lo: u32,
) Features {
    var out: Features = .{};
    if (max_leaf >= 1) {
        out.cmov = (leaf1.edx & (@as(u32, 1) << 15)) != 0;
        out.sse = (leaf1.edx & (@as(u32, 1) << 25)) != 0;
        out.sse2 = (leaf1.edx & (@as(u32, 1) << 26)) != 0;
        out.sse3 = (leaf1.ecx & (@as(u32, 1) << 0)) != 0;
        out.ssse3 = (leaf1.ecx & (@as(u32, 1) << 9)) != 0;
        out.sse4_1 = (leaf1.ecx & (@as(u32, 1) << 19)) != 0;
        out.sse4_2 = (leaf1.ecx & (@as(u32, 1) << 20)) != 0;
        out.popcnt = (leaf1.ecx & (@as(u32, 1) << 23)) != 0;
    }
    const osxsave = max_leaf >= 1 and (leaf1.ecx & (@as(u32, 1) << 27)) != 0;
    const os_ymm = osxsave and (xcr0_lo & xcr0_ymm_mask) == xcr0_ymm_mask;
    const os_zmm = osxsave and (xcr0_lo & xcr0_zmm_mask) == xcr0_zmm_mask;
    if (max_leaf >= 1 and os_ymm) {
        out.avx = (leaf1.ecx & (@as(u32, 1) << 28)) != 0;
        out.fma = (leaf1.ecx & (@as(u32, 1) << 12)) != 0;
    }
    if (max_leaf >= 7) {
        out.bmi1 = (leaf7.ebx & (@as(u32, 1) << 3)) != 0;
        out.bmi2 = (leaf7.ebx & (@as(u32, 1) << 8)) != 0;
        if (os_ymm) out.avx2 = (leaf7.ebx & (@as(u32, 1) << 5)) != 0;
        if (os_zmm) {
            out.avx512f = (leaf7.ebx & (@as(u32, 1) << 16)) != 0;
            out.avx512dq = (leaf7.ebx & (@as(u32, 1) << 17)) != 0;
            out.avx512bw = (leaf7.ebx & (@as(u32, 1) << 30)) != 0;
            out.avx512vl = (leaf7.ebx & (@as(u32, 1) << 31)) != 0;
        }
    }
    if (max_ext_leaf >= 0x8000_0001) {
        out.lzcnt = (ext1.ecx & (@as(u32, 1) << 5)) != 0;
    }
    return out;
}

fn cpuid(leaf: u32, subleaf: u32) CpuidRegs {
    if (comptime @import("builtin").cpu.arch != .x86_64) return .{};
    var eax: u32 = undefined;
    var ebx: u32 = undefined;
    var ecx: u32 = undefined;
    var edx: u32 = undefined;
    asm volatile ("cpuid"
        : [eax] "={eax}" (eax),
          [ebx] "={ebx}" (ebx),
          [ecx] "={ecx}" (ecx),
          [edx] "={edx}" (edx),
        : [leaf] "{eax}" (leaf),
          [subleaf] "{ecx}" (subleaf),
    );
    return .{ .eax = eax, .ebx = ebx, .ecx = ecx, .edx = edx };
}

fn xgetbv0() u32 {
    if (comptime @import("builtin").cpu.arch != .x86_64) return 0;
    var lo: u32 = undefined;
    var hi: u32 = undefined;
    asm volatile ("xgetbv"
        : [lo] "={eax}" (lo),
          [hi] "={edx}" (hi),
        : [idx] "{ecx}" (@as(u32, 0)),
    );
    return if (hi == 0) lo else lo;
}

pub fn detectHost() Features {
    if (comptime @import("builtin").cpu.arch != .x86_64) return .{};
    const leaf0 = cpuid(0, 0);
    const max_leaf = leaf0.eax;
    const leaf1 = if (max_leaf >= 1) cpuid(1, 0) else CpuidRegs{};
    const osxsave = max_leaf >= 1 and (leaf1.ecx & (@as(u32, 1) << 27)) != 0;
    const xcr0 = if (osxsave) xgetbv0() else 0;
    const leaf7 = if (max_leaf >= 7) cpuid(7, 0) else CpuidRegs{};
    const ext0 = cpuid(0x8000_0000, 0);
    const max_ext_leaf = ext0.eax;
    const ext1 = if (max_ext_leaf >= 0x8000_0001) cpuid(0x8000_0001, 0) else CpuidRegs{};
    return decodeHostCpuid(max_leaf, leaf1, leaf7, max_ext_leaf, ext1, xcr0);
}

pub fn hostProfile() Profile {
    return detectHost().profile();
}

pub const baseline: Features = .{ .cmov = true, .sse = true, .sse2 = true };

pub const v2_features: Features = .{
    .cmov = true,
    .sse = true,
    .sse2 = true,
    .sse3 = true,
    .ssse3 = true,
    .sse4_1 = true,
    .sse4_2 = true,
    .popcnt = true,
};

pub const v3_features: Features = .{
    .cmov = true,
    .sse = true,
    .sse2 = true,
    .sse3 = true,
    .ssse3 = true,
    .sse4_1 = true,
    .sse4_2 = true,
    .popcnt = true,
    .avx = true,
    .avx2 = true,
    .fma = true,
    .bmi1 = true,
    .bmi2 = true,
    .lzcnt = true,
};

pub const v4_features: Features = .{
    .cmov = true,
    .sse = true,
    .sse2 = true,
    .sse3 = true,
    .ssse3 = true,
    .sse4_1 = true,
    .sse4_2 = true,
    .popcnt = true,
    .avx = true,
    .avx2 = true,
    .fma = true,
    .bmi1 = true,
    .bmi2 = true,
    .lzcnt = true,
    .avx512f = true,
    .avx512vl = true,
    .avx512bw = true,
    .avx512dq = true,
};

pub const Profile = enum {
    x86_64_v2,
    x86_64_v3,
    x86_64_v4,

    pub fn features(self: Profile) Features {
        return switch (self) {
            .x86_64_v2 => v2_features,
            .x86_64_v3 => v3_features,
            .x86_64_v4 => v4_features,
        };
    }

    pub fn vectorBytes(self: Profile) u32 {
        return switch (self) {
            .x86_64_v2 => 16,
            .x86_64_v3 => 32,
            .x86_64_v4 => 64,
        };
    }
};

pub const Prefix = enum(u2) {
    none = 0,
    x66 = 1,
    xf2 = 2,
    xf3 = 3,

    pub fn pp(self: Prefix) u2 {
        return switch (self) {
            .none => 0,
            .x66 => 1,
            .xf3 => 2,
            .xf2 => 3,
        };
    }

    pub fn fromPp(bits: u2) Prefix {
        return switch (bits) {
            0 => .none,
            1 => .x66,
            2 => .xf3,
            3 => .xf2,
        };
    }

    pub fn byte(self: Prefix) ?u8 {
        return switch (self) {
            .none => null,
            .x66 => 0x66,
            .xf2 => 0xf2,
            .xf3 => 0xf3,
        };
    }
};

pub const Map = enum(u2) {
    legacy = 0,
    x0f = 1,
    x0f38 = 2,
    x0f3a = 3,
};

pub const ModRm = union(enum) {
    none,
    reg,
    digit: u3,
    fixed: u8,
};

pub const Form = enum(u2) {
    legacy = 0,
    vex = 1,
    evex = 2,
};

pub const Length = enum(u2) {
    bits128 = 0,
    bits256 = 1,
    bits512 = 2,

    pub fn of(bits: u16) Length {
        return switch (bits) {
            128 => .bits128,
            256 => .bits256,
            512 => .bits512,
            else => unreachable,
        };
    }
};

pub const Encoding = struct {
    form: Form = .legacy,
    length: Length = .bits128,
    lock: bool = false,
    prefix: Prefix = .none,
    repeat_x66: bool = false,
    map: Map = .legacy,
    opcode: u8,
    w: bool = false,
    modrm: ModRm = .none,
    zeroing: bool = false,
};

pub const Field = enum(u4) {
    modrm_reg,
    modrm_rm,
    vvvv,
    opcode_reg,
    opcode_condition,
    immediate,
    relative,
    aaa,
};

pub const Operand = machine.Operand(Field);

pub const Entry = struct {
    mnemonic: []const u8,
    encoding: Encoding,
    operands: []const Operand = &.{},
    implicit: []const Implicit = &.{},
    flags: Flags = .{},
    features: Features = .{},
    control: Control = .next,

    pub fn name(comptime self: Entry) []const u8 {
        comptime {
            @setEvalBranchQuota(100_000);
            var out: []const u8 = (if (self.encoding.lock) "lock " else "") ++ self.mnemonic;
            var shown: usize = 0;
            for (self.operands) |op| {
                if (op.field == .aaa) {
                    out = out ++ " {k}" ++ (if (self.encoding.zeroing) "{z}" else "");
                    continue;
                }
                const text = ops.operandName(op);
                if (text.len == 0) continue;
                out = out ++ (if (shown == 0) " " else ", ") ++ text;
                shown += 1;
            }
            return out;
        }
    }

    pub fn identifier(comptime self: Entry) [:0]const u8 {
        comptime {
            @setEvalBranchQuota(100_000);
            var out: []const u8 = (if (self.encoding.lock) "lock_" else "") ++ self.mnemonic;
            for (self.operands) |op| {
                const text = if (op.field == .aaa)
                    (if (self.encoding.zeroing) "kz" else "k")
                else
                    ops.operandToken(op);
                if (text.len != 0) out = out ++ "_" ++ text;
            }
            if (self.encoding.form == .evex) out = out ++ "_evex";
            return out ++ "";
        }
    }
};

pub const masked = ops.masked;

comptime {
    @setEvalBranchQuota(1_000_000);
    for (table.entries) |e| {
        if (masked(e) and e.encoding.form != .evex) {
            @compileError(e.identifier() ++ ": a writemask outside EVEX");
        }
        if (e.encoding.zeroing and !masked(e)) {
            @compileError(e.identifier() ++ ": zeroing without a writemask");
        }
        if (e.encoding.zeroing) for (e.operands) |op| {
            if (op.kind == .memory and op.access.writes()) {
                @compileError(e.identifier() ++ ": zeroing into memory");
            }
        };
    }
}

pub const entries: []const Entry = table.entries;

pub const vectorBits = ops.vectorBits;

pub const Id = blk: {
    @setEvalBranchQuota(1_000_000);
    var names: [entries.len][]const u8 = undefined;
    var values: [entries.len]u16 = undefined;
    for (entries, 0..) |e, k| {
        names[k] = e.identifier();
        values[k] = k;
    }
    break :blk @Enum(u16, .exhaustive, &names, &values);
};

pub const entry = ops.entry;
pub const vectorUpper = ops.vectorUpper;
pub const describe = ops.describe;

pub const max_operands = blk: {
    @setEvalBranchQuota(10_000);
    var n: usize = 0;
    for (entries) |e| n = @max(n, e.operands.len);
    break :blk n;
};

pub const Scale = enum(u2) {
    one = 0,
    two = 1,
    four = 2,
    eight = 3,
};

pub const Mem = struct {
    segment: Segment = .none,
    base: ?u4 = null,
    index: ?u4 = null,
    scale: Scale = .one,
    disp: i32 = 0,
    rip: bool = false,
    wide: bool = false,

    pub fn baseDisp(base: u4, disp: i32) Mem {
        return .{ .base = base, .disp = disp };
    }

    pub fn baseIndex(base: u4, index: u4, scale: Scale, disp: i32) Mem {
        return .{ .base = base, .index = index, .scale = scale, .disp = disp };
    }
};

pub const Value = union(enum) {
    none,
    reg: u5,
    mem: Mem,
    imm: i64,
    rel: i32,
    cond: Condition,
};

pub const Inst = struct {
    id: Id,
    operands: [max_operands]Value = @splat(.none),

    pub fn init(id: Id, values: []const Value) Inst {
        var result: Inst = .{ .id = id };
        @memcpy(result.operands[0..values.len], values);
        return result;
    }

    pub fn eql(a: Inst, b: Inst) bool {
        if (a.id != b.id) return false;
        for (a.operands, b.operands) |x, y| {
            if (!std.meta.eql(x, y)) return false;
        }
        return true;
    }
};

pub const max_bytes: usize = 15;

pub const Bytes = struct {
    buffer: [max_bytes]u8 = undefined,
    len: u8 = 0,

    pub fn slice(self: *const Bytes) []const u8 {
        return self.buffer[0..self.len];
    }
};

pub const EncodeError = encoder.Error;
pub const encode = encoder.encode;
pub const compression = encoder.compression;
pub const registers = encoder.registers;
pub const Registers = encoder.Registers;

pub const DecodeError = decoder.Error;
pub const Decoded = decoder.Decoded;
pub const decode = decoder.decode;

pub const relocationAt = ops.relocationAt;
pub const relocation = ops.relocation;
pub const admits = ops.admits;
pub const slots = ops.slots;
pub const flagEffect = ops.flagEffect;
pub const clobbers = ops.clobbers;

pub const Template = machine.Template(Id);
pub const Step = machine.Step(Id);

pub const derive = ops.derive;
pub const single = ops.single;
