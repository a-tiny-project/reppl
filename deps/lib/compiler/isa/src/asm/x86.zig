const std = @import("std");
const spec = @import("../x86/spec/root.zig");
const expr = @import("expr.zig");
const asm_root = @import("root.zig");

pub const Error = error{
    UnknownMnemonic,
    InvalidOperand,
    InvalidRegister,
    InvalidMemory,
    OperandMismatch,
    ImmediateOutOfRange,
    EncodeFailed,
    InvalidExpression,
    UndefinedSymbol,
};

pub const Fixup = struct {
    kind: asm_root.RelocKind,
    byte_offset: u8,
    origin: u8,
    size: u8,
    value: expr.Value,
    is_branch: bool = false,
};

pub const Encoded = struct {
    bytes: [16]u8 = undefined,
    len: u8 = 0,
    fixup: ?Fixup = null,

    pub fn slice(self: *const Encoded) []const u8 {
        return self.bytes[0..self.len];
    }

    fn fromSpec(b: spec.Bytes) Encoded {
        var out: Encoded = .{ .len = b.len };
        @memcpy(out.bytes[0..b.len], b.slice());
        return out;
    }

    fn raw(slice_bytes: []const u8) Encoded {
        var out: Encoded = .{ .len = @intCast(slice_bytes.len) };
        @memcpy(out.bytes[0..slice_bytes.len], slice_bytes);
        return out;
    }
};

const RegClass = enum { gpr, xmm, ymm, zmm, mask, rip, seg, cr, dr };

const RegInfo = struct {
    class: RegClass,
    index: u5,
    bits: u16,
    high8: bool = false,
};

const MemOp = struct {
    mem: spec.Mem,
    disp_expr: ?expr.Value = null,
    got: bool = false,
};

const Operand = union(enum) {
    reg: RegInfo,
    imm: expr.Value,
    mem: MemOp,
    target: struct {
        value: expr.Value,
        plt: bool = false,
    },
};

pub fn encodeLine(line: []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    return encodeLineWith(line, resolver, false);
}

pub fn encodeLineWith(line: []const u8, resolver: ?*const expr.Resolver, short_branch: bool) Error!Encoded {
    var rest = std.mem.trim(u8, line, " \t");
    if (rest.len == 0) return .{};

    var has_lock = false;
    var rep_prefix: ?u8 = null;

    while (true) {
        const tok_end = tokenEnd(rest);
        const tok = rest[0..tok_end];
        var lower_buf: [32]u8 = undefined;
        if (tok.len > lower_buf.len) return error.UnknownMnemonic;
        const lower = std.ascii.lowerString(&lower_buf, tok);
        if (std.mem.eql(u8, lower, "lock")) {
            has_lock = true;
            rest = std.mem.trimStart(u8, rest[tok_end..], " \t");
            continue;
        }
        if (std.mem.eql(u8, lower, "rep") or std.mem.eql(u8, lower, "repe") or std.mem.eql(u8, lower, "repz")) {
            rep_prefix = 0xf3;
            rest = std.mem.trimStart(u8, rest[tok_end..], " \t");
            continue;
        }
        if (std.mem.eql(u8, lower, "repne") or std.mem.eql(u8, lower, "repnz")) {
            rep_prefix = 0xf2;
            rest = std.mem.trimStart(u8, rest[tok_end..], " \t");
            continue;
        }
        break;
    }

    const mn_end = tokenEnd(rest);
    if (mn_end == 0) return error.UnknownMnemonic;
    var mn_buf: [32]u8 = undefined;
    if (mn_end > mn_buf.len) return error.UnknownMnemonic;
    const mn = std.ascii.lowerString(&mn_buf, rest[0..mn_end]);
    const ops_text = std.mem.trim(u8, rest[mn_end..], " \t");

    if (rep_prefix != null or (ops_text.len == 0 and isStringOp(mn))) {
        if (rep_prefix == 0xf3 and ops_text.len == 0 and std.mem.eql(u8, mn, "nop")) return Encoded.raw(&.{ 0xf3, 0x90 });
        if (encodeStringOp(mn, rep_prefix)) |enc| return enc;
        if (rep_prefix != null) return error.UnknownMnemonic;
    }

    var raw_ops: [4][]const u8 = undefined;
    var op_count: usize = 0;
    if (ops_text.len > 0) {
        op_count = try splitOperands(ops_text, &raw_ops);
    }

    if (op_count == 0) {
        return encodeZeroOp(mn);
    }

    if (std.mem.eql(u8, mn, "jmp") or std.mem.eql(u8, mn, "jmpq") or std.mem.eql(u8, mn, "call") or std.mem.eql(u8, mn, "callq")) {
        if (op_count != 1) return error.OperandMismatch;
        const is_call = mn[0] == 'c';
        return encodeBranchOrCall(is_call, raw_ops[0], resolver, short_branch);
    }

    if (mn[0] == 'j' and mn.len >= 2) {
        if (parseCondition(mn[1..])) |cond| {
            if (op_count != 1) return error.OperandMismatch;
            return encodeJcc(cond, raw_ops[0], resolver, short_branch);
        }
    }

    if (std.mem.startsWith(u8, mn, "set") and mn.len >= 4) {
        if (parseCondition(mn[3..])) |cond| {
            if (op_count != 1) return error.OperandMismatch;
            const op0 = try parseOperand(raw_ops[0], resolver, false);
            return encodeRmSingle(.setcc_rm8, op0, .{ .cond = cond });
        }
    }

    if (std.mem.startsWith(u8, mn, "cmov") and mn.len >= 5) {
        if (op_count != 2) return error.OperandMismatch;
        var base_cc = mn[4..];
        var width: ?u16 = null;
        if (base_cc.len >= 2) {
            const last = base_cc[base_cc.len - 1];
            if ((last == 'l' or last == 'q') and parseCondition(base_cc) == null) {
                width = if (last == 'q') 64 else 32;
                base_cc = base_cc[0 .. base_cc.len - 1];
            }
        }
        if (parseCondition(base_cc)) |cond| {
            const src = try parseOperand(raw_ops[0], resolver, false);
            const dst = try parseOperand(raw_ops[1], resolver, false);
            if (dst != .reg or dst.reg.class != .gpr) return error.OperandMismatch;
            const bits = width orelse dst.reg.bits;
            const id: spec.Id = switch (bits) {
                32 => .cmovcc_r32_rm32,
                64 => .cmovcc_r64_rm64,
                else => return error.OperandMismatch,
            };
            return encodeRegRmCond(id, dst.reg.index, src, cond);
        }
    }

    var ops: [4]Operand = undefined;
    for (0..op_count) |k| {
        ops[k] = try parseOperand(raw_ops[k], resolver, false);
    }

    if (std.mem.eql(u8, mn, "stmxcsr")) return encodeMemOnly(.stmxcsr_m32, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "ldmxcsr")) return encodeMemOnly(.ldmxcsr_m32, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "fnstcw")) return encodeMemOnly(.fnstcw_m16, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "fldcw")) return encodeMemOnly(.fldcw_m16, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "clflush")) return encodeMemOnly(.clflush_m8, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "sgdt")) return encodeSysMem(0x01, 0, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "sidt")) return encodeSysMem(0x01, 1, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "lgdt")) return encodeSysMem(0x01, 2, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "lidt")) return encodeSysMem(0x01, 3, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "sldt")) return encodeSysRm16(0x00, 0, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "str")) return encodeSysRm16(0x00, 1, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "lldt")) return encodeSysRm16(0x00, 2, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "ltr")) return encodeSysRm16(0x00, 3, ops[0..op_count]);
    if (std.mem.eql(u8, mn, "inb") or std.mem.eql(u8, mn, "inw") or std.mem.eql(u8, mn, "inl") or
        std.mem.eql(u8, mn, "outb") or std.mem.eql(u8, mn, "outw") or std.mem.eql(u8, mn, "outl"))
    {
        return encodePortIo(mn, ops[0..op_count]);
    }
    if (std.mem.eql(u8, mn, "int")) {
        if (op_count != 1 or ops[0] != .imm or !ops[0].imm.isConstant()) return error.OperandMismatch;
        if (ops[0].imm.constant < 0 or ops[0].imm.constant > 255) return error.ImmediateOutOfRange;
        return Encoded.raw(&.{ 0xcd, @intCast(ops[0].imm.constant) });
    }

    if (encodeExtend(mn, ops[0..op_count])) |res| return res;
    if (encodeSse(mn, ops[0..op_count])) |res| return res;

    if (std.mem.eql(u8, mn, "movabs") or std.mem.eql(u8, mn, "movabsq")) {
        if (op_count != 2 or ops[0] != .imm or ops[1] != .reg or ops[1].reg.class != .gpr) return error.OperandMismatch;
        return encodeMovImm64(ops[1].reg.index, ops[0].imm);
    }

    const split = splitSuffix(mn);
    const stem = split.stem;
    const suffix_bits = split.bits;

    if (std.mem.eql(u8, stem, "push")) {
        if (op_count != 1) return error.OperandMismatch;
        if (ops[0] == .imm) {
            const iv = ops[0].imm;
            if (!iv.isConstant()) return error.InvalidOperand;
            if (fitsSigned8(iv.constant)) {
                const b: u8 = @bitCast(@as(i8, @intCast(iv.constant)));
                return Encoded.raw(&.{ 0x6a, b });
            }
            if (iv.constant < std.math.minInt(i32) or iv.constant > std.math.maxInt(i32)) return error.ImmediateOutOfRange;
            var out: [5]u8 = undefined;
            out[0] = 0x68;
            std.mem.writeInt(i32, out[1..5], @intCast(iv.constant), .little);
            return Encoded.raw(&out);
        }
        if (ops[0] != .reg or ops[0].reg.class != .gpr) return error.OperandMismatch;
        return encodeSpec(.init(.push_r64, &.{.{ .reg = ops[0].reg.index }}), null);
    }
    if (std.mem.eql(u8, stem, "pop")) {
        if (op_count != 1 or ops[0] != .reg or ops[0].reg.class != .gpr) return error.OperandMismatch;
        return encodeSpec(.init(.pop_r64, &.{.{ .reg = ops[0].reg.index }}), null);
    }
    if (std.mem.eql(u8, stem, "lea")) {
        if (op_count != 2 or ops[0] != .mem or ops[1] != .reg or ops[1].reg.class != .gpr) return error.OperandMismatch;
        const bits = suffix_bits orelse ops[1].reg.bits;
        const id: spec.Id = switch (bits) {
            32 => .lea_r32_m,
            64 => .lea_r64_m,
            else => return error.OperandMismatch,
        };
        return encodeRegMem(id, ops[1].reg.index, ops[0].mem);
    }
    if (std.mem.eql(u8, stem, "mov")) {
        if (op_count != 2) return error.OperandMismatch;
        return encodeMov(suffix_bits, ops[0], ops[1]);
    }
    if (std.mem.eql(u8, stem, "xchg")) {
        if (op_count != 2) return error.OperandMismatch;
        return encodeXchg(suffix_bits, ops[0], ops[1]);
    }
    if (std.mem.eql(u8, stem, "xadd")) {
        if (!has_lock or op_count != 2) return error.OperandMismatch;
        return encodeLockMemReg(stem, suffix_bits, ops[0], ops[1]);
    }
    if (std.mem.eql(u8, stem, "cmpxchg")) {
        if (!has_lock or op_count != 2) return error.OperandMismatch;
        return encodeLockMemReg(stem, suffix_bits, ops[0], ops[1]);
    }

    if (aluIndex(stem)) |alu_kind| {
        if (op_count != 2) return error.OperandMismatch;
        if (has_lock) {
            if (ops[1] != .mem) return error.OperandMismatch;
            if (alu_kind == .sub and ops[0] == .imm) {
                const bits = suffix_bits orelse 32;
                if (bits == 32) return encodeLockSubImm(ops[0].imm, ops[1].mem);
            }
            return prependLock(try encodeAlu(alu_kind, suffix_bits, ops[0], ops[1]));
        }
        return encodeAlu(alu_kind, suffix_bits, ops[0], ops[1]);
    }

    if (std.mem.eql(u8, stem, "test")) {
        if (has_lock or op_count != 2) return error.OperandMismatch;
        return encodeTest(suffix_bits, ops[0], ops[1]);
    }

    if (std.mem.eql(u8, stem, "inc") or std.mem.eql(u8, stem, "dec")) {
        if (op_count != 1) return error.OperandMismatch;
        if (has_lock) {
            if (ops[0] != .mem) return error.OperandMismatch;
            return prependLock(try encodeStep(std.mem.eql(u8, stem, "inc"), suffix_bits, ops[0]));
        }
        return encodeStep(std.mem.eql(u8, stem, "inc"), suffix_bits, ops[0]);
    }

    if (std.mem.eql(u8, stem, "not") or std.mem.eql(u8, stem, "neg") or
        std.mem.eql(u8, stem, "mul") or std.mem.eql(u8, stem, "div") or std.mem.eql(u8, stem, "idiv"))
    {
        if (op_count != 1) return error.OperandMismatch;
        if (has_lock) {
            if (ops[0] != .mem or (!std.mem.eql(u8, stem, "not") and !std.mem.eql(u8, stem, "neg"))) return error.OperandMismatch;
            return prependLock(try encodeUnary(stem, suffix_bits, ops[0]));
        }
        return encodeUnary(stem, suffix_bits, ops[0]);
    }

    if (std.mem.eql(u8, stem, "shl") or std.mem.eql(u8, stem, "sal") or
        std.mem.eql(u8, stem, "shr") or std.mem.eql(u8, stem, "sar") or
        std.mem.eql(u8, stem, "rol") or std.mem.eql(u8, stem, "ror"))
    {
        return encodeShift(stem, suffix_bits, ops[0..op_count]);
    }

    if (std.mem.eql(u8, stem, "imul")) {
        return encodeImul(suffix_bits, ops[0..op_count]);
    }

    if (std.mem.eql(u8, stem, "bsf") or std.mem.eql(u8, stem, "bsr") or
        std.mem.eql(u8, stem, "popcnt") or std.mem.eql(u8, stem, "tzcnt") or std.mem.eql(u8, stem, "lzcnt"))
    {
        if (op_count != 2 or ops[1] != .reg or ops[1].reg.class != .gpr) return error.OperandMismatch;
        const bits = suffix_bits orelse ops[1].reg.bits;
        const id: spec.Id = if (std.mem.eql(u8, stem, "bsf"))
            (if (bits == 64) .bsf_r64_rm64 else .bsf_r32_rm32)
        else if (std.mem.eql(u8, stem, "bsr"))
            (if (bits == 64) .bsr_r64_rm64 else .bsr_r32_rm32)
        else if (std.mem.eql(u8, stem, "popcnt"))
            (if (bits == 64) .popcnt_r64_rm64 else .popcnt_r32_rm32)
        else if (std.mem.eql(u8, stem, "tzcnt"))
            (if (bits == 64) .tzcnt_r64_rm64 else .tzcnt_r32_rm32)
        else
            (if (bits == 64) .lzcnt_r64_rm64 else .lzcnt_r32_rm32);
        return encodeRegRm(id, ops[1].reg.index, ops[0]);
    }

    if (std.mem.eql(u8, stem, "bswap")) {
        if (op_count != 1 or ops[0] != .reg or ops[0].reg.class != .gpr) return error.OperandMismatch;
        const bits = suffix_bits orelse ops[0].reg.bits;
        const id: spec.Id = switch (bits) {
            32 => .bswap_r32,
            64 => .bswap_r64,
            else => return error.OperandMismatch,
        };
        return encodeSpec(.init(id, &.{.{ .reg = ops[0].reg.index }}), null);
    }

    return error.UnknownMnemonic;
}

fn tokenEnd(s: []const u8) usize {
    var i: usize = 0;
    while (i < s.len and s[i] != ' ' and s[i] != '\t') i += 1;
    return i;
}

fn prependLock(enc: Encoded) Error!Encoded {
    if (enc.len >= 16) return error.EncodeFailed;
    var out: Encoded = .{ .len = enc.len + 1, .fixup = enc.fixup };
    out.bytes[0] = 0xf0;
    @memcpy(out.bytes[1 .. 1 + enc.len], enc.bytes[0..enc.len]);
    if (out.fixup) |*f| {
        f.byte_offset += 1;
        f.origin += 1;
    }
    return out;
}

fn isStringOp(mn: []const u8) bool {
    const names = [_][]const u8{
        "movsb", "movsw", "movsl", "movsq",
        "stosb", "stosw", "stosl", "stosq",
        "lodsb", "lodsw", "lodsl", "lodsq",
        "cmpsb", "cmpsw", "cmpsl", "cmpsq",
        "scasb", "scasw", "scasl", "scasq",
    };
    for (names) |n| if (std.mem.eql(u8, mn, n)) return true;
    return false;
}

fn encodeStringOp(mn: []const u8, rep: ?u8) ?Encoded {
    var buf: [4]u8 = undefined;
    var n: usize = 0;
    if (rep) |p| {
        buf[n] = p;
        n += 1;
    }
    const op_bytes: []const u8 = if (std.mem.eql(u8, mn, "movsb"))
        &.{0xa4}
    else if (std.mem.eql(u8, mn, "movsw"))
        &.{ 0x66, 0xa5 }
    else if (std.mem.eql(u8, mn, "movsl"))
        &.{0xa5}
    else if (std.mem.eql(u8, mn, "movsq"))
        &.{ 0x48, 0xa5 }
    else if (std.mem.eql(u8, mn, "stosb"))
        &.{0xaa}
    else if (std.mem.eql(u8, mn, "stosw"))
        &.{ 0x66, 0xab }
    else if (std.mem.eql(u8, mn, "stosl"))
        &.{0xab}
    else if (std.mem.eql(u8, mn, "stosq"))
        &.{ 0x48, 0xab }
    else if (std.mem.eql(u8, mn, "lodsb"))
        &.{0xac}
    else if (std.mem.eql(u8, mn, "lodsw"))
        &.{ 0x66, 0xad }
    else if (std.mem.eql(u8, mn, "lodsl"))
        &.{0xad}
    else if (std.mem.eql(u8, mn, "lodsq"))
        &.{ 0x48, 0xad }
    else if (std.mem.eql(u8, mn, "cmpsb"))
        &.{0xa6}
    else if (std.mem.eql(u8, mn, "cmpsw"))
        &.{ 0x66, 0xa7 }
    else if (std.mem.eql(u8, mn, "cmpsl"))
        &.{0xa7}
    else if (std.mem.eql(u8, mn, "cmpsq"))
        &.{ 0x48, 0xa7 }
    else if (std.mem.eql(u8, mn, "scasb"))
        &.{0xae}
    else if (std.mem.eql(u8, mn, "scasw"))
        &.{ 0x66, 0xaf }
    else if (std.mem.eql(u8, mn, "scasl"))
        &.{0xaf}
    else if (std.mem.eql(u8, mn, "scasq"))
        &.{ 0x48, 0xaf }
    else
        return null;
    @memcpy(buf[n..][0..op_bytes.len], op_bytes);
    n += op_bytes.len;
    return Encoded.raw(buf[0..n]);
}

fn encodeZeroOp(mn: []const u8) Error!Encoded {
    if (std.mem.eql(u8, mn, "ret") or std.mem.eql(u8, mn, "retq")) return encodeSpec(.init(.ret, &.{}), null);
    if (std.mem.eql(u8, mn, "leave") or std.mem.eql(u8, mn, "leaveq")) return encodeSpec(.init(.leave, &.{}), null);
    if (std.mem.eql(u8, mn, "ud2")) return encodeSpec(.init(.ud2, &.{}), null);
    if (std.mem.eql(u8, mn, "nop")) return encodeSpec(.init(.nop, &.{}), null);
    if (std.mem.eql(u8, mn, "syscall")) return encodeSpec(.init(.syscall, &.{}), null);
    if (std.mem.eql(u8, mn, "cdq") or std.mem.eql(u8, mn, "cltd")) return encodeSpec(.init(.cdq, &.{}), null);
    if (std.mem.eql(u8, mn, "cqo") or std.mem.eql(u8, mn, "cqto")) return encodeSpec(.init(.cqo, &.{}), null);
    if (std.mem.eql(u8, mn, "mfence")) return encodeSpec(.init(.mfence, &.{}), null);
    if (std.mem.eql(u8, mn, "lfence")) return encodeSpec(.init(.lfence, &.{}), null);
    if (std.mem.eql(u8, mn, "sfence")) return encodeSpec(.init(.sfence, &.{}), null);
    if (std.mem.eql(u8, mn, "vzeroupper")) return encodeSpec(.init(.vzeroupper, &.{}), null);
    if (std.mem.eql(u8, mn, "pause")) return Encoded.raw(&.{ 0xf3, 0x90 });
    if (std.mem.eql(u8, mn, "hlt")) return Encoded.raw(&.{0xf4});
    if (std.mem.eql(u8, mn, "int3")) return Encoded.raw(&.{0xcc});
    if (std.mem.eql(u8, mn, "cli")) return Encoded.raw(&.{0xfa});
    if (std.mem.eql(u8, mn, "sti")) return Encoded.raw(&.{0xfb});
    if (std.mem.eql(u8, mn, "cld")) return Encoded.raw(&.{0xfc});
    if (std.mem.eql(u8, mn, "std")) return Encoded.raw(&.{0xfd});
    if (std.mem.eql(u8, mn, "endbr64")) return Encoded.raw(&.{ 0xf3, 0x0f, 0x1e, 0xfa });
    if (std.mem.eql(u8, mn, "lretq")) return Encoded.raw(&.{ 0x48, 0xcb });
    if (std.mem.eql(u8, mn, "lret") or std.mem.eql(u8, mn, "lretl")) return Encoded.raw(&.{0xcb});
    if (std.mem.eql(u8, mn, "iretq")) return Encoded.raw(&.{ 0x48, 0xcf });
    if (std.mem.eql(u8, mn, "wrmsr")) return Encoded.raw(&.{ 0x0f, 0x30 });
    if (std.mem.eql(u8, mn, "rdtsc")) return Encoded.raw(&.{ 0x0f, 0x31 });
    if (std.mem.eql(u8, mn, "rdtscp")) return Encoded.raw(&.{ 0x0f, 0x01, 0xf9 });
    if (std.mem.eql(u8, mn, "xgetbv")) return Encoded.raw(&.{ 0x0f, 0x01, 0xd0 });
    if (std.mem.eql(u8, mn, "rdmsr")) return Encoded.raw(&.{ 0x0f, 0x32 });
    if (std.mem.eql(u8, mn, "cpuid")) return Encoded.raw(&.{ 0x0f, 0xa2 });
    if (std.mem.eql(u8, mn, "pushf") or std.mem.eql(u8, mn, "pushfq")) return Encoded.raw(&.{0x9c});
    if (std.mem.eql(u8, mn, "popf") or std.mem.eql(u8, mn, "popfq")) return Encoded.raw(&.{0x9d});
    return error.UnknownMnemonic;
}

fn splitOperands(text: []const u8, out: *[4][]const u8) Error!usize {
    var count: usize = 0;
    var depth: usize = 0;
    var start: usize = 0;
    for (text, 0..) |c, i| {
        if (c == '(') depth += 1 else if (c == ')') {
            if (depth == 0) return error.InvalidOperand;
            depth -= 1;
        } else if (c == ',' and depth == 0) {
            if (count >= out.len) return error.OperandMismatch;
            out[count] = std.mem.trim(u8, text[start..i], " \t");
            count += 1;
            start = i + 1;
        }
    }
    if (depth != 0) return error.InvalidOperand;
    if (count >= out.len) return error.OperandMismatch;
    out[count] = std.mem.trim(u8, text[start..], " \t");
    return count + 1;
}

fn parseCondition(s: []const u8) ?spec.Condition {
    const map = [_]struct { []const u8, spec.Condition }{
        .{ "o", .o },
        .{ "no", .no },
        .{ "b", .b },
        .{ "c", .b },
        .{ "nae", .b },
        .{ "ae", .ae },
        .{ "nb", .ae },
        .{ "nc", .ae },
        .{ "e", .e },
        .{ "z", .e },
        .{ "ne", .ne },
        .{ "nz", .ne },
        .{ "be", .be },
        .{ "na", .be },
        .{ "a", .a },
        .{ "nbe", .a },
        .{ "s", .s },
        .{ "ns", .ns },
        .{ "p", .p },
        .{ "pe", .p },
        .{ "np", .np },
        .{ "po", .np },
        .{ "l", .l },
        .{ "nge", .l },
        .{ "ge", .ge },
        .{ "nl", .ge },
        .{ "le", .le },
        .{ "ng", .le },
        .{ "g", .g },
        .{ "nle", .g },
    };
    for (map) |m| if (std.mem.eql(u8, s, m[0])) return m[1];
    return null;
}

fn splitSuffix(mn: []const u8) struct { stem: []const u8, bits: ?u16 } {
    if (mn.len >= 3) {
        const last = mn[mn.len - 1];
        const stem = mn[0 .. mn.len - 1];
        const known = std.mem.eql(u8, stem, "mov") or std.mem.eql(u8, stem, "lea") or
            std.mem.eql(u8, stem, "add") or std.mem.eql(u8, stem, "or") or
            std.mem.eql(u8, stem, "adc") or std.mem.eql(u8, stem, "sbb") or
            std.mem.eql(u8, stem, "and") or std.mem.eql(u8, stem, "sub") or
            std.mem.eql(u8, stem, "xor") or std.mem.eql(u8, stem, "cmp") or
            std.mem.eql(u8, stem, "test") or std.mem.eql(u8, stem, "inc") or
            std.mem.eql(u8, stem, "dec") or std.mem.eql(u8, stem, "not") or
            std.mem.eql(u8, stem, "neg") or std.mem.eql(u8, stem, "mul") or
            std.mem.eql(u8, stem, "div") or std.mem.eql(u8, stem, "idiv") or
            std.mem.eql(u8, stem, "imul") or std.mem.eql(u8, stem, "shl") or
            std.mem.eql(u8, stem, "sal") or std.mem.eql(u8, stem, "shr") or
            std.mem.eql(u8, stem, "sar") or std.mem.eql(u8, stem, "rol") or
            std.mem.eql(u8, stem, "ror") or std.mem.eql(u8, stem, "push") or
            std.mem.eql(u8, stem, "pop") or std.mem.eql(u8, stem, "xchg") or
            std.mem.eql(u8, stem, "xadd") or std.mem.eql(u8, stem, "cmpxchg") or
            std.mem.eql(u8, stem, "bsf") or std.mem.eql(u8, stem, "bsr") or
            std.mem.eql(u8, stem, "popcnt") or std.mem.eql(u8, stem, "tzcnt") or
            std.mem.eql(u8, stem, "lzcnt") or std.mem.eql(u8, stem, "bswap");
        if (known) {
            return switch (last) {
                'b' => .{ .stem = stem, .bits = 8 },
                'w' => .{ .stem = stem, .bits = 16 },
                'l' => .{ .stem = stem, .bits = 32 },
                'q' => .{ .stem = stem, .bits = 64 },
                else => .{ .stem = mn, .bits = null },
            };
        }
    }
    return .{ .stem = mn, .bits = null };
}

fn parseRegister(raw: []const u8) Error!RegInfo {
    const s = std.mem.trim(u8, raw, " \t");
    if (s.len < 2 or s[0] != '%') return error.InvalidRegister;
    var buf: [16]u8 = undefined;
    if (s.len - 1 > buf.len) return error.InvalidRegister;
    const name = std.ascii.lowerString(&buf, s[1..]);

    if (std.mem.eql(u8, name, "rip")) return .{ .class = .rip, .index = 0, .bits = 64 };

    const gpr64 = [_][]const u8{ "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15" };
    const gpr32 = [_][]const u8{ "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d" };
    const gpr16 = [_][]const u8{ "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w" };
    const gpr8 = [_][]const u8{ "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b" };

    for (gpr64, 0..) |n, idx| if (std.mem.eql(u8, name, n)) return .{ .class = .gpr, .index = @intCast(idx), .bits = 64 };
    for (gpr32, 0..) |n, idx| if (std.mem.eql(u8, name, n)) return .{ .class = .gpr, .index = @intCast(idx), .bits = 32 };
    for (gpr16, 0..) |n, idx| if (std.mem.eql(u8, name, n)) return .{ .class = .gpr, .index = @intCast(idx), .bits = 16 };
    for (gpr8, 0..) |n, idx| if (std.mem.eql(u8, name, n)) return .{ .class = .gpr, .index = @intCast(idx), .bits = 8 };

    const gpr8h = [_][]const u8{ "ah", "ch", "dh", "bh" };
    for (gpr8h, 0..) |n, idx| if (std.mem.eql(u8, name, n)) return .{ .class = .gpr, .index = @intCast(4 + idx), .bits = 8, .high8 = true };

    const segs = [_][]const u8{ "es", "cs", "ss", "ds", "fs", "gs" };
    for (segs, 0..) |n, idx| if (std.mem.eql(u8, name, n)) return .{ .class = .seg, .index = @intCast(idx), .bits = 16 };

    if (std.mem.startsWith(u8, name, "cr")) {
        const idx = std.fmt.parseInt(u5, name[2..], 10) catch return error.InvalidRegister;
        if (idx > 15) return error.InvalidRegister;
        return .{ .class = .cr, .index = idx, .bits = 64 };
    }
    if (std.mem.startsWith(u8, name, "dr")) {
        const idx = std.fmt.parseInt(u5, name[2..], 10) catch return error.InvalidRegister;
        if (idx > 15) return error.InvalidRegister;
        return .{ .class = .dr, .index = idx, .bits = 64 };
    }

    if (std.mem.startsWith(u8, name, "xmm")) {
        const idx = std.fmt.parseInt(u5, name[3..], 10) catch return error.InvalidRegister;
        return .{ .class = .xmm, .index = idx, .bits = 128 };
    }
    if (std.mem.startsWith(u8, name, "ymm")) {
        const idx = std.fmt.parseInt(u5, name[3..], 10) catch return error.InvalidRegister;
        return .{ .class = .ymm, .index = idx, .bits = 256 };
    }
    if (std.mem.startsWith(u8, name, "zmm")) {
        const idx = std.fmt.parseInt(u5, name[3..], 10) catch return error.InvalidRegister;
        return .{ .class = .zmm, .index = idx, .bits = 512 };
    }
    if (name.len == 2 and name[0] == 'k' and name[1] >= '0' and name[1] <= '7') {
        return .{ .class = .mask, .index = @intCast(name[1] - '0'), .bits = 64 };
    }
    return error.InvalidRegister;
}

fn parseOperand(raw: []const u8, resolver: ?*const expr.Resolver, is_branch: bool) Error!Operand {
    const s = std.mem.trim(u8, raw, " \t");
    if (s.len == 0) return error.InvalidOperand;

    if (s[0] == '$') {
        const val = try expr.evaluate(std.mem.trim(u8, s[1..], " \t"), resolver);
        return .{ .imm = val };
    }

    if (s[0] == '%' and std.mem.indexOfScalar(u8, s, ':') == null) {
        return .{ .reg = try parseRegister(s) };
    }

    if (is_branch) {
        var text = s;
        var plt = false;
        if (std.mem.endsWith(u8, text, "@PLT") or std.mem.endsWith(u8, text, "@plt")) {
            text = text[0 .. text.len - 4];
            plt = true;
        }
        const val = try expr.evaluate(text, resolver);
        return .{ .target = .{ .value = val, .plt = plt } };
    }

    return .{ .mem = try parseMemory(s, resolver) };
}

fn parseMemory(raw: []const u8, resolver: ?*const expr.Resolver) Error!MemOp {
    var s = std.mem.trim(u8, raw, " \t");
    var m: spec.Mem = .{};
    if (std.mem.startsWith(u8, s, "%fs:") or std.mem.startsWith(u8, s, "%FS:")) {
        m.segment = .fs;
        s = std.mem.trim(u8, s[4..], " \t");
    } else if (std.mem.startsWith(u8, s, "%gs:") or std.mem.startsWith(u8, s, "%GS:")) {
        m.segment = .gs;
        s = std.mem.trim(u8, s[4..], " \t");
    }

    var disp_expr: ?expr.Value = null;
    var got = false;

    const paren_open = findMemParen(s);
    if (paren_open) |open| {
        if (s[s.len - 1] != ')') return error.InvalidMemory;
        const disp_str = std.mem.trim(u8, s[0..open], " \t");
        if (disp_str.len > 0) {
            var dtext = disp_str;
            if (std.mem.endsWith(u8, dtext, "@GOTPCREL") or std.mem.endsWith(u8, dtext, "@gotpcrel")) {
                dtext = dtext[0 .. dtext.len - 9];
                got = true;
            }
            const val = try expr.evaluate(dtext, resolver);
            if (val.isConstant()) {
                m.disp = std.math.cast(i32, val.constant) orelse return error.ImmediateOutOfRange;
            } else {
                disp_expr = val;
            }
        }
        const inside = s[open + 1 .. s.len - 1];
        var parts: [3][]const u8 = .{ "", "", "" };
        var pcount: usize = 0;
        var it = std.mem.splitScalar(u8, inside, ',');
        while (it.next()) |part| {
            if (pcount >= 3) return error.InvalidMemory;
            parts[pcount] = std.mem.trim(u8, part, " \t");
            pcount += 1;
        }
        if (parts[0].len > 0) {
            const base_reg = try parseRegister(parts[0]);
            if (base_reg.class == .rip) {
                m.rip = true;
            } else if (base_reg.class == .gpr and base_reg.bits == 64) {
                m.base = @intCast(base_reg.index);
            } else {
                return error.InvalidMemory;
            }
        }
        if (pcount >= 2 and parts[1].len > 0) {
            const idx_reg = try parseRegister(parts[1]);
            if (idx_reg.class != .gpr or idx_reg.bits != 64) return error.InvalidMemory;
            m.index = @intCast(idx_reg.index);
        }
        if (pcount >= 3 and parts[2].len > 0) {
            const sc = std.fmt.parseInt(u8, parts[2], 10) catch return error.InvalidMemory;
            m.scale = switch (sc) {
                1 => .one,
                2 => .two,
                4 => .four,
                8 => .eight,
                else => return error.InvalidMemory,
            };
        }
    } else {
        const val = try expr.evaluate(s, resolver);
        if (val.isConstant()) {
            m.disp = std.math.cast(i32, val.constant) orelse return error.ImmediateOutOfRange;
        } else {
            disp_expr = val;
        }
    }

    return .{ .mem = m, .disp_expr = disp_expr, .got = got };
}

fn findMemParen(s: []const u8) ?usize {
    if (s.len == 0 or s[s.len - 1] != ')') return null;
    var depth: usize = 0;
    var i: usize = s.len;
    while (i > 0) {
        i -= 1;
        if (s[i] == ')') depth += 1 else if (s[i] == '(') {
            depth -= 1;
            if (depth == 0) {
                const inside = s[i + 1 .. s.len - 1];
                if (std.mem.indexOfScalar(u8, inside, '%') != null or std.mem.indexOfScalar(u8, inside, ',') != null) {
                    return i;
                }
                return null;
            }
        }
    }
    return null;
}

fn encodeSpec(inst: spec.Inst, fixup: ?Fixup) Error!Encoded {
    const bytes = spec.encode(inst) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    enc.fixup = fixup;
    return enc;
}

fn memFixup(m: MemOp, inst_len: u8, trailing_imm_bytes: u8) ?Fixup {
    const d = m.disp_expr orelse return null;
    const at = inst_len - trailing_imm_bytes - 4;
    if (m.mem.rip) {
        return .{
            .kind = if (m.got) .x86_gotpcrel else .x86_rip_disp32,
            .byte_offset = at,
            .origin = inst_len,
            .size = 4,
            .value = d,
        };
    }
    return .{
        .kind = .x86_abs32s,
        .byte_offset = at,
        .origin = 0,
        .size = 4,
        .value = d,
    };
}

fn encodeBranchOrCall(is_call: bool, raw_op: []const u8, resolver: ?*const expr.Resolver, short_branch: bool) Error!Encoded {
    const s = std.mem.trim(u8, raw_op, " \t");
    if (s.len == 0) return error.InvalidOperand;
    if (s[0] == '*') {
        const op = try parseOperand(s[1..], resolver, false);
        const id: spec.Id = if (is_call) .call_rm64 else .jmp_rm64;
        return switch (op) {
            .reg => |r| if (r.class == .gpr and r.bits == 64) encodeSpec(.init(id, &.{.{ .reg = r.index }}), null) else error.OperandMismatch,
            .mem => |m| {
                const bytes = spec.encode(.init(id, &.{.{ .mem = m.mem }})) catch return error.EncodeFailed;
                var enc = Encoded.fromSpec(bytes);
                enc.fixup = memFixup(m, bytes.len, 0);
                return enc;
            },
            else => error.OperandMismatch,
        };
    }
    const op = try parseOperand(s, resolver, true);
    if (op != .target) return error.OperandMismatch;
    if (!is_call and short_branch) {
        var enc = Encoded.raw(&.{ 0xeb, 0x00 });
        enc.fixup = .{
            .kind = .x86_pc32,
            .byte_offset = 1,
            .origin = 2,
            .size = 1,
            .value = op.target.value,
            .is_branch = true,
        };
        return enc;
    }
    const id: spec.Id = if (is_call) .call_rel32 else .jmp_rel32;
    const bytes = spec.encode(.init(id, &.{.{ .rel = 0 }})) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    enc.fixup = .{
        .kind = .x86_plt32,
        .byte_offset = bytes.len - 4,
        .origin = bytes.len,
        .size = 4,
        .value = op.target.value,
        .is_branch = true,
    };
    return enc;
}

fn encodeJcc(cond: spec.Condition, raw_op: []const u8, resolver: ?*const expr.Resolver, short_branch: bool) Error!Encoded {
    const op = try parseOperand(raw_op, resolver, true);
    if (op != .target) return error.OperandMismatch;
    if (short_branch) {
        var enc = Encoded.raw(&.{ 0x70 | @as(u8, @backingInt(cond)), 0x00 });
        enc.fixup = .{
            .kind = .x86_pc32,
            .byte_offset = 1,
            .origin = 2,
            .size = 1,
            .value = op.target.value,
            .is_branch = true,
        };
        return enc;
    }
    const bytes = spec.encode(.init(.jcc_rel32, &.{ .{ .rel = 0 }, .{ .cond = cond } })) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    enc.fixup = .{
        .kind = .x86_pc32,
        .byte_offset = bytes.len - 4,
        .origin = bytes.len,
        .size = 4,
        .value = op.target.value,
        .is_branch = true,
    };
    return enc;
}

fn encodeRmSingle(id: spec.Id, op: Operand, extra: ?spec.Value) Error!Encoded {
    return switch (op) {
        .reg => |r| {
            if (extra) |ex| return encodeSpec(.init(id, &.{ .{ .reg = r.index }, ex }), null);
            return encodeSpec(.init(id, &.{.{ .reg = r.index }}), null);
        },
        .mem => |m| {
            const inst = if (extra) |ex| spec.Inst.init(id, &.{ .{ .mem = m.mem }, ex }) else spec.Inst.init(id, &.{.{ .mem = m.mem }});
            const bytes = spec.encode(inst) catch return error.EncodeFailed;
            var enc = Encoded.fromSpec(bytes);
            enc.fixup = memFixup(m, bytes.len, 0);
            return enc;
        },
        else => error.OperandMismatch,
    };
}

fn encodeMemOnly(id: spec.Id, ops: []const Operand) Error!Encoded {
    if (ops.len != 1 or ops[0] != .mem) return error.OperandMismatch;
    const m = ops[0].mem;
    const bytes = spec.encode(.init(id, &.{.{ .mem = m.mem }})) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    enc.fixup = memFixup(m, bytes.len, 0);
    return enc;
}

fn encodeRawModrmMem(prefix_lock: bool, opcode: []const u8, reg_field: u5, m: MemOp, forbid_rex: bool) Error!Encoded {
    var out: Encoded = .{};
    if (prefix_lock) {
        out.bytes[out.len] = 0xf0;
        out.len += 1;
    }
    var rex: u8 = 0;
    if (reg_field >= 8) rex |= 0x44;
    if (m.mem.base) |b| if (b >= 8) {
        rex |= 0x41;
    };
    if (m.mem.index) |idx| if (idx >= 8) {
        rex |= 0x42;
    };
    if (rex != 0) {
        if (forbid_rex) return error.InvalidOperand;
        out.bytes[out.len] = rex;
        out.len += 1;
    }
    @memcpy(out.bytes[out.len..][0..opcode.len], opcode);
    out.len += @intCast(opcode.len);
    const rf: u8 = @intCast(reg_field & 7);
    if (m.mem.rip) {
        out.bytes[out.len] = (rf << 3) | 5;
        out.len += 1;
        std.mem.writeInt(i32, out.bytes[out.len..][0..4], m.mem.disp, .little);
        out.len += 4;
        if (m.disp_expr) |de| {
            out.fixup = .{ .kind = if (m.got) .x86_gotpcrel else .x86_rip_disp32, .byte_offset = out.len - 4, .origin = out.len, .size = 4, .value = de };
        }
        return out;
    }
    const base_opt = m.mem.base;
    const idx_opt = m.mem.index;
    const need_sib = idx_opt != null or (base_opt != null and (base_opt.? & 7) == 4) or base_opt == null;
    if (base_opt == null and idx_opt == null) {
        out.bytes[out.len] = (rf << 3) | 4;
        out.len += 1;
        out.bytes[out.len] = 0x25;
        out.len += 1;
        std.mem.writeInt(i32, out.bytes[out.len..][0..4], m.mem.disp, .little);
        out.len += 4;
        if (m.disp_expr) |de| {
            out.fixup = .{ .kind = .x86_abs32s, .byte_offset = out.len - 4, .origin = 0, .size = 4, .value = de };
        }
        return out;
    }
    const b = base_opt orelse return error.InvalidMemory;
    const bl: u8 = b & 7;
    const mod: u8 = if (m.disp_expr == null and m.mem.disp == 0 and bl != 5)
        0
    else if (m.disp_expr == null and m.mem.disp >= -128 and m.mem.disp <= 127)
        1
    else
        2;
    out.bytes[out.len] = (mod << 6) | (rf << 3) | (if (need_sib) @as(u8, 4) else bl);
    out.len += 1;
    if (need_sib) {
        const scale_bits: u8 = @backingInt(m.mem.scale);
        const il: u8 = if (idx_opt) |idx| (idx & 7) else 4;
        out.bytes[out.len] = (scale_bits << 6) | (il << 3) | bl;
        out.len += 1;
    }
    if (mod == 1) {
        out.bytes[out.len] = @bitCast(@as(i8, @intCast(m.mem.disp)));
        out.len += 1;
    } else if (mod == 2) {
        std.mem.writeInt(i32, out.bytes[out.len..][0..4], m.mem.disp, .little);
        out.len += 4;
        if (m.disp_expr) |de| {
            out.fixup = .{ .kind = .x86_abs32s, .byte_offset = out.len - 4, .origin = 0, .size = 4, .value = de };
        }
    }
    return out;
}

fn encodeSysMem(op2: u8, ext: u5, ops: []const Operand) Error!Encoded {
    if (ops.len != 1 or ops[0] != .mem) return error.OperandMismatch;
    return encodeRawModrmMem(false, &.{ 0x0f, op2 }, ext, ops[0].mem, false);
}

fn encodeSysRm16(op2: u8, ext: u5, ops: []const Operand) Error!Encoded {
    if (ops.len != 1) return error.OperandMismatch;
    if (ops[0] == .mem) return encodeRawModrmMem(false, &.{ 0x0f, op2 }, ext, ops[0].mem, false);
    if (ops[0] != .reg or ops[0].reg.class != .gpr) return error.OperandMismatch;
    var out: Encoded = .{};
    if ((ext == 0 or ext == 1) and ops[0].reg.bits == 16) {
        out.bytes[out.len] = 0x66;
        out.len += 1;
    }
    if (ops[0].reg.index >= 8) {
        out.bytes[out.len] = 0x41;
        out.len += 1;
    }
    out.bytes[out.len] = 0x0f;
    out.bytes[out.len + 1] = op2;
    out.bytes[out.len + 2] = 0xc0 | (@as(u8, @intCast(ext)) << 3) | @as(u8, @intCast(ops[0].reg.index & 7));
    out.len += 3;
    return out;
}

fn encodePortIo(mn: []const u8, ops: []const Operand) Error!Encoded {
    if (ops.len != 2) return error.OperandMismatch;
    const is_in = mn[0] == 'i';
    const sz = mn[mn.len - 1];
    var out: Encoded = .{};
    if (sz == 'w') {
        out.bytes[out.len] = 0x66;
        out.len += 1;
    }
    const port_op = if (is_in) ops[0] else ops[1];
    const reg_op = if (is_in) ops[1] else ops[0];
    if (reg_op != .reg or reg_op.reg.class != .gpr or reg_op.reg.index != 0 or reg_op.reg.high8) return error.OperandMismatch;
    if (port_op == .imm) {
        if (!port_op.imm.isConstant() or port_op.imm.constant < 0 or port_op.imm.constant > 255) return error.ImmediateOutOfRange;
        out.bytes[out.len] = if (is_in) (if (sz == 'b') 0xe4 else 0xe5) else (if (sz == 'b') 0xe6 else 0xe7);
        out.bytes[out.len + 1] = @intCast(port_op.imm.constant);
        out.len += 2;
        return out;
    }
    if (port_op == .reg and port_op.reg.class == .gpr and port_op.reg.index == 2) {
        out.bytes[out.len] = if (is_in) (if (sz == 'b') 0xec else 0xed) else (if (sz == 'b') 0xee else 0xef);
        out.len += 1;
        return out;
    }
    return error.OperandMismatch;
}

fn encodeRegMem(id: spec.Id, reg_idx: u5, m: MemOp) Error!Encoded {
    const bytes = spec.encode(.init(id, &.{ .{ .reg = reg_idx }, .{ .mem = m.mem } })) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    enc.fixup = memFixup(m, bytes.len, 0);
    return enc;
}

fn encodeRegRm(id: spec.Id, reg_idx: u5, rm: Operand) Error!Encoded {
    return switch (rm) {
        .reg => |r| encodeSpec(.init(id, &.{ .{ .reg = reg_idx }, .{ .reg = r.index } }), null),
        .mem => |m| encodeRegMem(id, reg_idx, m),
        else => error.OperandMismatch,
    };
}

fn encodeRmReg(id: spec.Id, rm: Operand, reg_idx: u5) Error!Encoded {
    return switch (rm) {
        .reg => |r| encodeSpec(.init(id, &.{ .{ .reg = r.index }, .{ .reg = reg_idx } }), null),
        .mem => |m| {
            const bytes = spec.encode(.init(id, &.{ .{ .mem = m.mem }, .{ .reg = reg_idx } })) catch return error.EncodeFailed;
            var enc = Encoded.fromSpec(bytes);
            enc.fixup = memFixup(m, bytes.len, 0);
            return enc;
        },
        else => error.OperandMismatch,
    };
}

fn encodeRegRmCond(id: spec.Id, reg_idx: u5, rm: Operand, cond: spec.Condition) Error!Encoded {
    return switch (rm) {
        .reg => |r| encodeSpec(.init(id, &.{ .{ .reg = reg_idx }, .{ .reg = r.index }, .{ .cond = cond } }), null),
        .mem => |m| {
            const bytes = spec.encode(.init(id, &.{ .{ .reg = reg_idx }, .{ .mem = m.mem }, .{ .cond = cond } })) catch return error.EncodeFailed;
            var enc = Encoded.fromSpec(bytes);
            enc.fixup = memFixup(m, bytes.len, 0);
            return enc;
        },
        else => error.OperandMismatch,
    };
}

fn inferWidth(suffix_bits: ?u16, a: Operand, b: ?Operand) Error!u16 {
    if (suffix_bits) |w| return w;
    if (a == .reg and a.reg.class == .gpr) return a.reg.bits;
    if (b) |op| if (op == .reg and op.reg.class == .gpr) return op.reg.bits;
    return error.OperandMismatch;
}

fn fitsSigned8(v: i64) bool {
    return v >= -128 and v <= 127;
}

fn fitImm8Signed(v: i64, op_bits: u16) Error!i64 {
    if (op_bits == 8) {
        if (v < -128 or v > 255) return error.ImmediateOutOfRange;
        return @as(i8, @bitCast(@as(u8, @truncate(@as(u64, @bitCast(v))))));
    }
    if (!fitsSigned8(v)) return error.ImmediateOutOfRange;
    return v;
}

fn fitImm16Signed(v: i64) Error!i64 {
    if (v < -32768 or v > 65535) return error.ImmediateOutOfRange;
    return @as(i16, @bitCast(@as(u16, @truncate(@as(u64, @bitCast(v))))));
}

fn fitImm16Unsigned(v: i64) Error!i64 {
    if (v < -32768 or v > 65535) return error.ImmediateOutOfRange;
    return @as(u16, @truncate(@as(u64, @bitCast(v))));
}

fn fitImm32Signed(v: i64, op_bits: u16) Error!i64 {
    if (op_bits == 32) {
        if (v < std.math.minInt(i32) or v > std.math.maxInt(u32)) return error.ImmediateOutOfRange;
        return @as(i32, @bitCast(@as(u32, @truncate(@as(u64, @bitCast(v))))));
    }
    if (v < std.math.minInt(i32) or v > std.math.maxInt(i32)) return error.ImmediateOutOfRange;
    return v;
}

fn fitImm32Unsigned(v: i64) Error!i64 {
    if (v < std.math.minInt(i32) or v > std.math.maxInt(u32)) return error.ImmediateOutOfRange;
    return @as(u32, @truncate(@as(u64, @bitCast(v))));
}

fn encodeMovImm64(reg_idx: u5, val: expr.Value) Error!Encoded {
    const imm_v: i64 = if (val.isConstant()) val.constant else 0;
    const bytes = spec.encode(.init(.mov_r64_imm64, &.{ .{ .reg = reg_idx }, .{ .imm = imm_v } })) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    if (!val.isConstant()) {
        enc.fixup = .{
            .kind = .x86_abs64,
            .byte_offset = bytes.len - 8,
            .origin = 0,
            .size = 8,
            .value = val,
        };
    }
    return enc;
}

fn encodeMov(suffix_bits: ?u16, src: Operand, dst: Operand) Error!Encoded {
    if (src == .reg and src.reg.class == .seg) {
        if (dst != .reg or dst.reg.class != .gpr) return error.OperandMismatch;
        var out: Encoded = .{};
        if (suffix_bits == 16 or dst.reg.bits == 16) {
            out.bytes[out.len] = 0x66;
            out.len += 1;
        }
        if (dst.reg.index >= 8) {
            out.bytes[out.len] = 0x41;
            out.len += 1;
        }
        out.bytes[out.len] = 0x8c;
        out.bytes[out.len + 1] = 0xc0 | (@as(u8, @intCast(src.reg.index)) << 3) | @as(u8, @intCast(dst.reg.index & 7));
        out.len += 2;
        return out;
    }
    if (dst == .reg and dst.reg.class == .seg) {
        if (src != .reg or src.reg.class != .gpr) return error.OperandMismatch;
        var out: Encoded = .{};
        if (src.reg.index >= 8) {
            out.bytes[out.len] = 0x41;
            out.len += 1;
        }
        out.bytes[out.len] = 0x8e;
        out.bytes[out.len + 1] = 0xc0 | (@as(u8, @intCast(dst.reg.index)) << 3) | @as(u8, @intCast(src.reg.index & 7));
        out.len += 2;
        return out;
    }
    if (src == .reg and (src.reg.class == .cr or src.reg.class == .dr)) {
        if (dst != .reg or dst.reg.class != .gpr) return error.OperandMismatch;
        var out: Encoded = .{};
        var rex: u8 = 0;
        if (src.reg.index >= 8) rex |= 0x44;
        if (dst.reg.index >= 8) rex |= 0x41;
        if (rex != 0) {
            out.bytes[out.len] = rex;
            out.len += 1;
        }
        out.bytes[out.len] = 0x0f;
        out.bytes[out.len + 1] = if (src.reg.class == .cr) 0x20 else 0x21;
        out.bytes[out.len + 2] = 0xc0 | (@as(u8, @intCast(src.reg.index & 7)) << 3) | @as(u8, @intCast(dst.reg.index & 7));
        out.len += 3;
        return out;
    }
    if (dst == .reg and (dst.reg.class == .cr or dst.reg.class == .dr)) {
        if (src != .reg or src.reg.class != .gpr) return error.OperandMismatch;
        var out: Encoded = .{};
        var rex: u8 = 0;
        if (dst.reg.index >= 8) rex |= 0x44;
        if (src.reg.index >= 8) rex |= 0x41;
        if (rex != 0) {
            out.bytes[out.len] = rex;
            out.len += 1;
        }
        out.bytes[out.len] = 0x0f;
        out.bytes[out.len + 1] = if (dst.reg.class == .cr) 0x22 else 0x23;
        out.bytes[out.len + 2] = 0xc0 | (@as(u8, @intCast(dst.reg.index & 7)) << 3) | @as(u8, @intCast(src.reg.index & 7));
        out.len += 3;
        return out;
    }
    if (src == .imm and dst == .reg and dst.reg.high8) {
        const iv = src.imm;
        if (!iv.isConstant() or iv.constant < -128 or iv.constant > 255) return error.ImmediateOutOfRange;
        const imm_b: u8 = @truncate(@as(u64, @bitCast(iv.constant)));
        return Encoded.raw(&.{ 0xb0 + @as(u8, @intCast(dst.reg.index)), imm_b });
    }
    if (src == .reg and src.reg.class == .xmm) {
        if (dst == .reg and dst.reg.class == .gpr and dst.reg.bits == 64) {
            return encodeRmReg(.movq_rm64_x, dst, src.reg.index);
        }
    }
    if (dst == .reg and dst.reg.class == .xmm) {
        if (src == .reg and src.reg.class == .gpr and src.reg.bits == 64) {
            return encodeRegRm(.movq_x_rm64, dst.reg.index, src);
        }
    }

    const bits = try inferWidth(suffix_bits, src, dst);
    switch (src) {
        .reg => |sr| {
            if (sr.class != .gpr) return error.OperandMismatch;
            const id: spec.Id = switch (bits) {
                8 => .mov_rm8_r8,
                16 => .mov_rm16_r16,
                32 => .mov_rm32_r32,
                64 => .mov_rm64_r64,
                else => return error.OperandMismatch,
            };
            return encodeRmReg(id, dst, sr.index);
        },
        .mem => {
            if (dst != .reg or dst.reg.class != .gpr) return error.OperandMismatch;
            const id: spec.Id = switch (bits) {
                8 => .mov_r8_rm8,
                16 => .mov_r16_rm16,
                32 => .mov_r32_rm32,
                64 => .mov_r64_rm64,
                else => return error.OperandMismatch,
            };
            return encodeRegRm(id, dst.reg.index, src);
        },
        .imm => |iv| {
            if (bits == 64 and dst == .reg and dst.reg.class == .gpr) {
                if (!iv.isConstant() or iv.constant < std.math.minInt(i32) or iv.constant > std.math.maxInt(i32)) {
                    return encodeMovImm64(dst.reg.index, iv);
                }
            }
            if (bits == 32 and dst == .reg and dst.reg.class == .gpr) {
                const imm_v: i64 = if (iv.isConstant()) try fitImm32Unsigned(iv.constant) else 0;
                const bytes = spec.encode(.init(.mov_r32_imm32, &.{ .{ .reg = dst.reg.index }, .{ .imm = imm_v } })) catch return error.EncodeFailed;
                var enc = Encoded.fromSpec(bytes);
                if (!iv.isConstant()) {
                    enc.fixup = .{ .kind = .x86_abs32, .byte_offset = bytes.len - 4, .origin = 0, .size = 4, .value = iv };
                }
                return enc;
            }
            if (bits == 16 and dst == .reg and dst.reg.class == .gpr) {
                const imm_v = if (iv.isConstant()) try fitImm16Unsigned(iv.constant) else return error.InvalidOperand;
                return encodeSpec(.init(.mov_r16_imm16, &.{ .{ .reg = dst.reg.index }, .{ .imm = imm_v } }), null);
            }
            if (bits == 8 and dst == .reg and dst.reg.class == .gpr) {
                if (!iv.isConstant() or iv.constant < -128 or iv.constant > 255) return error.ImmediateOutOfRange;
                const imm_v: i64 = @as(u8, @truncate(@as(u64, @bitCast(iv.constant))));
                return encodeSpec(.init(.mov_r8_imm8, &.{ .{ .reg = dst.reg.index }, .{ .imm = imm_v } }), null);
            }
            const id: spec.Id = switch (bits) {
                8 => .mov_rm8_imm8,
                16 => .mov_rm16_imm16,
                32 => .mov_rm32_imm32,
                64 => .mov_rm64_imm32,
                else => return error.OperandMismatch,
            };
            const imm_bytes: u8 = switch (bits) {
                8 => 1,
                16 => 2,
                32, 64 => 4,
                else => unreachable,
            };
            const imm_v: i64 = if (iv.isConstant()) switch (bits) {
                8 => try fitImm8Signed(iv.constant, 8),
                16 => try fitImm16Signed(iv.constant),
                32 => try fitImm32Signed(iv.constant, 32),
                64 => try fitImm32Signed(iv.constant, 64),
                else => unreachable,
            } else 0;
            const dst_val: spec.Value = switch (dst) {
                .reg => |r| .{ .reg = r.index },
                .mem => |m| .{ .mem = m.mem },
                else => return error.OperandMismatch,
            };
            const bytes = spec.encode(.init(id, &.{ dst_val, .{ .imm = imm_v } })) catch return error.EncodeFailed;
            var enc = Encoded.fromSpec(bytes);
            if (!iv.isConstant()) {
                if (imm_bytes != 4) return error.InvalidOperand;
                enc.fixup = .{ .kind = if (bits == 64) .x86_abs32s else .x86_abs32, .byte_offset = bytes.len - 4, .origin = 0, .size = 4, .value = iv };
            } else if (dst == .mem) {
                enc.fixup = memFixup(dst.mem, bytes.len, imm_bytes);
            }
            return enc;
        },
        .target => return error.OperandMismatch,
    }
}

const AluKind = enum { add, @"or", adc, sbb, @"and", sub, xor, cmp };

fn aluIndex(stem: []const u8) ?AluKind {
    if (std.mem.eql(u8, stem, "add")) return .add;
    if (std.mem.eql(u8, stem, "or")) return .@"or";
    if (std.mem.eql(u8, stem, "adc")) return .adc;
    if (std.mem.eql(u8, stem, "sbb")) return .sbb;
    if (std.mem.eql(u8, stem, "and")) return .@"and";
    if (std.mem.eql(u8, stem, "sub")) return .sub;
    if (std.mem.eql(u8, stem, "xor")) return .xor;
    if (std.mem.eql(u8, stem, "cmp")) return .cmp;
    return null;
}

const AluIds = struct {
    rm_r: [4]spec.Id,
    r_rm: [4]spec.Id,
    rm_imm8: [4]spec.Id,
    rm_immw: [3]spec.Id,
};

fn aluIds(kind: AluKind) AluIds {
    return switch (kind) {
        .add => .{
            .rm_r = .{ .add_rm8_r8, .add_rm16_r16, .add_rm32_r32, .add_rm64_r64 },
            .r_rm = .{ .add_r8_rm8, .add_r16_rm16, .add_r32_rm32, .add_r64_rm64 },
            .rm_imm8 = .{ .add_rm8_imm8, .add_rm16_imm8, .add_rm32_imm8, .add_rm64_imm8 },
            .rm_immw = .{ .add_rm16_imm16, .add_rm32_imm32, .add_rm64_imm32 },
        },
        .@"or" => .{
            .rm_r = .{ .or_rm8_r8, .or_rm16_r16, .or_rm32_r32, .or_rm64_r64 },
            .r_rm = .{ .or_r8_rm8, .or_r16_rm16, .or_r32_rm32, .or_r64_rm64 },
            .rm_imm8 = .{ .or_rm8_imm8, .or_rm16_imm8, .or_rm32_imm8, .or_rm64_imm8 },
            .rm_immw = .{ .or_rm16_imm16, .or_rm32_imm32, .or_rm64_imm32 },
        },
        .adc => .{
            .rm_r = .{ .adc_rm8_r8, .adc_rm16_r16, .adc_rm32_r32, .adc_rm64_r64 },
            .r_rm = .{ .adc_r8_rm8, .adc_r16_rm16, .adc_r32_rm32, .adc_r64_rm64 },
            .rm_imm8 = .{ .adc_rm8_imm8, .adc_rm16_imm8, .adc_rm32_imm8, .adc_rm64_imm8 },
            .rm_immw = .{ .adc_rm16_imm16, .adc_rm32_imm32, .adc_rm64_imm32 },
        },
        .sbb => .{
            .rm_r = .{ .sbb_rm8_r8, .sbb_rm16_r16, .sbb_rm32_r32, .sbb_rm64_r64 },
            .r_rm = .{ .sbb_r8_rm8, .sbb_r16_rm16, .sbb_r32_rm32, .sbb_r64_rm64 },
            .rm_imm8 = .{ .sbb_rm8_imm8, .sbb_rm16_imm8, .sbb_rm32_imm8, .sbb_rm64_imm8 },
            .rm_immw = .{ .sbb_rm16_imm16, .sbb_rm32_imm32, .sbb_rm64_imm32 },
        },
        .@"and" => .{
            .rm_r = .{ .and_rm8_r8, .and_rm16_r16, .and_rm32_r32, .and_rm64_r64 },
            .r_rm = .{ .and_r8_rm8, .and_r16_rm16, .and_r32_rm32, .and_r64_rm64 },
            .rm_imm8 = .{ .and_rm8_imm8, .and_rm16_imm8, .and_rm32_imm8, .and_rm64_imm8 },
            .rm_immw = .{ .and_rm16_imm16, .and_rm32_imm32, .and_rm64_imm32 },
        },
        .sub => .{
            .rm_r = .{ .sub_rm8_r8, .sub_rm16_r16, .sub_rm32_r32, .sub_rm64_r64 },
            .r_rm = .{ .sub_r8_rm8, .sub_r16_rm16, .sub_r32_rm32, .sub_r64_rm64 },
            .rm_imm8 = .{ .sub_rm8_imm8, .sub_rm16_imm8, .sub_rm32_imm8, .sub_rm64_imm8 },
            .rm_immw = .{ .sub_rm16_imm16, .sub_rm32_imm32, .sub_rm64_imm32 },
        },
        .xor => .{
            .rm_r = .{ .xor_rm8_r8, .xor_rm16_r16, .xor_rm32_r32, .xor_rm64_r64 },
            .r_rm = .{ .xor_r8_rm8, .xor_r16_rm16, .xor_r32_rm32, .xor_r64_rm64 },
            .rm_imm8 = .{ .xor_rm8_imm8, .xor_rm16_imm8, .xor_rm32_imm8, .xor_rm64_imm8 },
            .rm_immw = .{ .xor_rm16_imm16, .xor_rm32_imm32, .xor_rm64_imm32 },
        },
        .cmp => .{
            .rm_r = .{ .cmp_rm8_r8, .cmp_rm16_r16, .cmp_rm32_r32, .cmp_rm64_r64 },
            .r_rm = .{ .cmp_r8_rm8, .cmp_r16_rm16, .cmp_r32_rm32, .cmp_r64_rm64 },
            .rm_imm8 = .{ .cmp_rm8_imm8, .cmp_rm16_imm8, .cmp_rm32_imm8, .cmp_rm64_imm8 },
            .rm_immw = .{ .cmp_rm16_imm16, .cmp_rm32_imm32, .cmp_rm64_imm32 },
        },
    };
}

fn widthSlot(bits: u16) Error!usize {
    return switch (bits) {
        8 => 0,
        16 => 1,
        32 => 2,
        64 => 3,
        else => error.OperandMismatch,
    };
}

fn encodeAlu(kind: AluKind, suffix_bits: ?u16, src: Operand, dst: Operand) Error!Encoded {
    const bits = try inferWidth(suffix_bits, src, dst);
    if (bits == 8 and ((src == .reg and src.reg.high8) or (dst == .reg and dst.reg.high8))) {
        const base_op: u8 = @as(u8, @intCast(@backingInt(kind))) << 3;
        if (src == .reg and dst == .reg) {
            if ((!src.reg.high8 and src.reg.index >= 4) or (!dst.reg.high8 and dst.reg.index >= 4)) return error.InvalidOperand;
            return Encoded.raw(&.{ base_op, 0xc0 | (@as(u8, @intCast(src.reg.index)) << 3) | @as(u8, @intCast(dst.reg.index)) });
        }
        if (src == .imm and dst == .reg) {
            if (!src.imm.isConstant() or src.imm.constant < -128 or src.imm.constant > 255) return error.ImmediateOutOfRange;
            const imm_b: u8 = @truncate(@as(u64, @bitCast(src.imm.constant)));
            return Encoded.raw(&.{ 0x80, 0xc0 | base_op | @as(u8, @intCast(dst.reg.index)), imm_b });
        }
        return error.OperandMismatch;
    }
    const slot = try widthSlot(bits);
    const ids = aluIds(kind);
    return switch (src) {
        .reg => |sr| {
            if (sr.class != .gpr) return error.OperandMismatch;
            return encodeRmReg(ids.rm_r[slot], dst, sr.index);
        },
        .mem => {
            if (dst != .reg or dst.reg.class != .gpr) return error.OperandMismatch;
            return encodeRegRm(ids.r_rm[slot], dst.reg.index, src);
        },
        .imm => |iv| {
            if (!iv.isConstant()) return error.InvalidOperand;
            if (kind == .cmp and bits == 8 and dst == .reg and dst.reg.class == .gpr and dst.reg.index == 0 and !dst.reg.high8) {
                const imm_v = try fitImm8Signed(iv.constant, 8);
                return Encoded.raw(&.{ 0x3c, @truncate(@as(u64, @bitCast(imm_v))) });
            }
            const dst_val: spec.Value = switch (dst) {
                .reg => |r| .{ .reg = r.index },
                .mem => |m| .{ .mem = m.mem },
                else => return error.OperandMismatch,
            };
            if (bits == 8 or fitsSigned8(iv.constant)) {
                const imm_v = try fitImm8Signed(iv.constant, bits);
                const bytes = spec.encode(.init(ids.rm_imm8[slot], &.{ dst_val, .{ .imm = imm_v } })) catch return error.EncodeFailed;
                var enc = Encoded.fromSpec(bytes);
                if (dst == .mem) enc.fixup = memFixup(dst.mem, bytes.len, 1);
                return enc;
            }
            const imm_v: i64 = if (bits == 16) try fitImm16Signed(iv.constant) else try fitImm32Signed(iv.constant, bits);
            const imm_bytes: u8 = if (bits == 16) 2 else 4;
            const bytes = spec.encode(.init(ids.rm_immw[slot - 1], &.{ dst_val, .{ .imm = imm_v } })) catch return error.EncodeFailed;
            var enc = Encoded.fromSpec(bytes);
            if (dst == .mem) enc.fixup = memFixup(dst.mem, bytes.len, imm_bytes);
            return enc;
        },
        .target => error.OperandMismatch,
    };
}

fn encodeLockSubImm(iv: expr.Value, m: MemOp) Error!Encoded {
    if (!iv.isConstant()) return error.InvalidOperand;
    if (fitsSigned8(iv.constant)) {
        const bytes = spec.encode(.init(.lock_sub_m32_imm8, &.{ .{ .mem = m.mem }, .{ .imm = iv.constant } })) catch return error.EncodeFailed;
        var enc = Encoded.fromSpec(bytes);
        enc.fixup = memFixup(m, bytes.len, 1);
        return enc;
    }
    const imm_v = try fitImm32Signed(iv.constant, 32);
    const bytes = spec.encode(.init(.lock_sub_m32_imm32, &.{ .{ .mem = m.mem }, .{ .imm = imm_v } })) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    enc.fixup = memFixup(m, bytes.len, 4);
    return enc;
}

fn encodeTest(suffix_bits: ?u16, src: Operand, dst: Operand) Error!Encoded {
    const bits = try inferWidth(suffix_bits, src, dst);
    return switch (src) {
        .reg => |sr| {
            if (sr.class != .gpr) return error.OperandMismatch;
            const id: spec.Id = switch (bits) {
                8 => .test_rm8_r8,
                16 => .test_rm16_r16,
                32 => .test_rm32_r32,
                64 => .test_rm64_r64,
                else => return error.OperandMismatch,
            };
            return encodeRmReg(id, dst, sr.index);
        },
        .imm => |iv| {
            if (!iv.isConstant()) return error.InvalidOperand;
            if (dst == .reg and dst.reg.class == .gpr and dst.reg.index == 0 and !dst.reg.high8) {
                if (bits == 8) {
                    if (iv.constant < -128 or iv.constant > 255) return error.ImmediateOutOfRange;
                    return Encoded.raw(&.{ 0xa8, @truncate(@as(u64, @bitCast(iv.constant))) });
                }
                if (bits == 32) {
                    const imm_v = try fitImm32Signed(iv.constant, 32);
                    var out: [5]u8 = undefined;
                    out[0] = 0xa9;
                    std.mem.writeInt(i32, out[1..5], @intCast(imm_v), .little);
                    return Encoded.raw(&out);
                }
            }
            const dst_val: spec.Value = switch (dst) {
                .reg => |r| .{ .reg = r.index },
                .mem => |m| .{ .mem = m.mem },
                else => return error.OperandMismatch,
            };
            const id: spec.Id = switch (bits) {
                8 => .test_rm8_imm8,
                16 => .test_rm16_imm16,
                32 => .test_rm32_imm32,
                64 => .test_rm64_imm32,
                else => return error.OperandMismatch,
            };
            const imm_bytes: u8 = switch (bits) {
                8 => 1,
                16 => 2,
                32, 64 => 4,
                else => unreachable,
            };
            const imm_v: i64 = switch (bits) {
                8 => blk: {
                    if (iv.constant < -128 or iv.constant > 255) return error.ImmediateOutOfRange;
                    break :blk @as(u8, @truncate(@as(u64, @bitCast(iv.constant))));
                },
                16 => try fitImm16Signed(iv.constant),
                32 => try fitImm32Signed(iv.constant, 32),
                64 => try fitImm32Signed(iv.constant, 64),
                else => unreachable,
            };
            const bytes = spec.encode(.init(id, &.{ dst_val, .{ .imm = imm_v } })) catch return error.EncodeFailed;
            var enc = Encoded.fromSpec(bytes);
            if (dst == .mem) enc.fixup = memFixup(dst.mem, bytes.len, imm_bytes);
            return enc;
        },
        .mem => {
            if (dst != .reg or dst.reg.class != .gpr) return error.OperandMismatch;
            const id: spec.Id = switch (bits) {
                8 => .test_rm8_r8,
                16 => .test_rm16_r16,
                32 => .test_rm32_r32,
                64 => .test_rm64_r64,
                else => return error.OperandMismatch,
            };
            return encodeRmReg(id, src, dst.reg.index);
        },
        .target => error.OperandMismatch,
    };
}

fn encodeStep(is_inc: bool, suffix_bits: ?u16, op: Operand) Error!Encoded {
    const bits = try inferWidth(suffix_bits, op, null);
    const id: spec.Id = switch (bits) {
        8 => if (is_inc) .inc_rm8 else .dec_rm8,
        16 => if (is_inc) .inc_rm16 else .dec_rm16,
        32 => if (is_inc) .inc_rm32 else .dec_rm32,
        64 => if (is_inc) .inc_rm64 else .dec_rm64,
        else => return error.OperandMismatch,
    };
    return encodeRmSingle(id, op, null);
}

fn encodeUnary(stem: []const u8, suffix_bits: ?u16, op: Operand) Error!Encoded {
    const bits = try inferWidth(suffix_bits, op, null);
    const id: spec.Id = if (std.mem.eql(u8, stem, "not")) switch (bits) {
        16 => .not_rm16,
        32 => .not_rm32,
        64 => .not_rm64,
        else => return error.OperandMismatch,
    } else if (std.mem.eql(u8, stem, "neg")) switch (bits) {
        16 => .neg_rm16,
        32 => .neg_rm32,
        64 => .neg_rm64,
        else => return error.OperandMismatch,
    } else if (std.mem.eql(u8, stem, "mul")) switch (bits) {
        16 => .mul_rm16,
        32 => .mul_rm32,
        64 => .mul_rm64,
        else => return error.OperandMismatch,
    } else if (std.mem.eql(u8, stem, "div")) switch (bits) {
        16 => .div_rm16,
        32 => .div_rm32,
        64 => .div_rm64,
        else => return error.OperandMismatch,
    } else switch (bits) {
        16 => .idiv_rm16,
        32 => .idiv_rm32,
        64 => .idiv_rm64,
        else => return error.OperandMismatch,
    };
    return encodeRmSingle(id, op, null);
}

fn encodeShift(stem: []const u8, suffix_bits: ?u16, ops: []const Operand) Error!Encoded {
    const ShiftKind = enum { shl, shr, sar, rol, ror };
    const kind: ShiftKind = if (std.mem.eql(u8, stem, "shl") or std.mem.eql(u8, stem, "sal"))
        .shl
    else if (std.mem.eql(u8, stem, "shr"))
        .shr
    else if (std.mem.eql(u8, stem, "sar"))
        .sar
    else if (std.mem.eql(u8, stem, "rol"))
        .rol
    else
        .ror;

    var count_cl = false;
    var count_imm: i64 = 1;
    var dst: Operand = undefined;
    if (ops.len == 1) {
        dst = ops[0];
    } else if (ops.len == 2) {
        dst = ops[1];
        switch (ops[0]) {
            .reg => |r| {
                if (r.class != .gpr or r.bits != 8 or r.index != 1) return error.OperandMismatch;
                count_cl = true;
            },
            .imm => |iv| {
                if (!iv.isConstant() or iv.constant < 0 or iv.constant > 255) return error.ImmediateOutOfRange;
                count_imm = iv.constant;
            },
            else => return error.OperandMismatch,
        }
    } else {
        return error.OperandMismatch;
    }

    const bits = try inferWidth(suffix_bits, dst, null);
    const dst_val: spec.Value = switch (dst) {
        .reg => |r| .{ .reg = r.index },
        .mem => |m| .{ .mem = m.mem },
        else => return error.OperandMismatch,
    };

    if (count_cl) {
        const id: spec.Id = switch (kind) {
            .shl => switch (bits) {
                16 => .shl_rm16,
                32 => .shl_rm32,
                64 => .shl_rm64,
                else => return error.OperandMismatch,
            },
            .shr => switch (bits) {
                16 => .shr_rm16,
                32 => .shr_rm32,
                64 => .shr_rm64,
                else => return error.OperandMismatch,
            },
            .sar => switch (bits) {
                16 => .sar_rm16,
                32 => .sar_rm32,
                64 => .sar_rm64,
                else => return error.OperandMismatch,
            },
            .rol => switch (bits) {
                16 => .rol_rm16,
                32 => .rol_rm32,
                64 => .rol_rm64,
                else => return error.OperandMismatch,
            },
            .ror => switch (bits) {
                16 => .ror_rm16,
                32 => .ror_rm32,
                64 => .ror_rm64,
                else => return error.OperandMismatch,
            },
        };
        const bytes = spec.encode(.init(id, &.{dst_val})) catch return error.EncodeFailed;
        var enc = Encoded.fromSpec(bytes);
        if (dst == .mem) enc.fixup = memFixup(dst.mem, bytes.len, 0);
        return enc;
    }

    const id: spec.Id = switch (kind) {
        .shl => switch (bits) {
            16 => .shl_rm16_imm8,
            32 => .shl_rm32_imm8,
            64 => .shl_rm64_imm8,
            else => return error.OperandMismatch,
        },
        .shr => switch (bits) {
            16 => .shr_rm16_imm8,
            32 => .shr_rm32_imm8,
            64 => .shr_rm64_imm8,
            else => return error.OperandMismatch,
        },
        .sar => switch (bits) {
            16 => .sar_rm16_imm8,
            32 => .sar_rm32_imm8,
            64 => .sar_rm64_imm8,
            else => return error.OperandMismatch,
        },
        .rol => switch (bits) {
            16 => .rol_rm16_imm8,
            32 => .rol_rm32_imm8,
            64 => .rol_rm64_imm8,
            else => return error.OperandMismatch,
        },
        .ror => switch (bits) {
            16 => .ror_rm16_imm8,
            32 => .ror_rm32_imm8,
            64 => .ror_rm64_imm8,
            else => return error.OperandMismatch,
        },
    };
    const bytes = spec.encode(.init(id, &.{ dst_val, .{ .imm = count_imm } })) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    if (dst == .mem) enc.fixup = memFixup(dst.mem, bytes.len, 1);
    return enc;
}

fn encodeImul(suffix_bits: ?u16, ops: []const Operand) Error!Encoded {
    if (ops.len == 1) {
        const bits = try inferWidth(suffix_bits, ops[0], null);
        const id: spec.Id = switch (bits) {
            16 => .imul_rm16,
            32 => .imul_rm32,
            64 => .imul_rm64,
            else => return error.OperandMismatch,
        };
        return encodeRmSingle(id, ops[0], null);
    }
    if (ops.len == 2) {
        if (ops[1] != .reg or ops[1].reg.class != .gpr) return error.OperandMismatch;
        const bits = suffix_bits orelse ops[1].reg.bits;
        if (ops[0] == .imm) {
            return encodeImul3(bits, ops[0].imm, ops[1], ops[1].reg.index);
        }
        const id: spec.Id = switch (bits) {
            16 => .imul_r16_rm16,
            32 => .imul_r32_rm32,
            64 => .imul_r64_rm64,
            else => return error.OperandMismatch,
        };
        return encodeRegRm(id, ops[1].reg.index, ops[0]);
    }
    if (ops.len == 3) {
        if (ops[0] != .imm or ops[2] != .reg or ops[2].reg.class != .gpr) return error.OperandMismatch;
        const bits = suffix_bits orelse ops[2].reg.bits;
        return encodeImul3(bits, ops[0].imm, ops[1], ops[2].reg.index);
    }
    return error.OperandMismatch;
}

fn encodeImul3(bits: u16, iv: expr.Value, rm: Operand, dst_reg: u5) Error!Encoded {
    if (!iv.isConstant()) return error.InvalidOperand;
    const rm_val: spec.Value = switch (rm) {
        .reg => |r| .{ .reg = r.index },
        .mem => |m| .{ .mem = m.mem },
        else => return error.OperandMismatch,
    };
    if (fitsSigned8(iv.constant)) {
        const id: spec.Id = switch (bits) {
            16 => .imul_r16_rm16_imm8,
            32 => .imul_r32_rm32_imm8,
            64 => .imul_r64_rm64_imm8,
            else => return error.OperandMismatch,
        };
        const bytes = spec.encode(.init(id, &.{ .{ .reg = dst_reg }, rm_val, .{ .imm = iv.constant } })) catch return error.EncodeFailed;
        var enc = Encoded.fromSpec(bytes);
        if (rm == .mem) enc.fixup = memFixup(rm.mem, bytes.len, 1);
        return enc;
    }
    const id: spec.Id = switch (bits) {
        16 => .imul_r16_rm16_imm16,
        32 => .imul_r32_rm32_imm32,
        64 => .imul_r64_rm64_imm32,
        else => return error.OperandMismatch,
    };
    const imm_v: i64 = if (bits == 16) try fitImm16Signed(iv.constant) else try fitImm32Signed(iv.constant, bits);
    const imm_bytes: u8 = if (bits == 16) 2 else 4;
    const bytes = spec.encode(.init(id, &.{ .{ .reg = dst_reg }, rm_val, .{ .imm = imm_v } })) catch return error.EncodeFailed;
    var enc = Encoded.fromSpec(bytes);
    if (rm == .mem) enc.fixup = memFixup(rm.mem, bytes.len, imm_bytes);
    return enc;
}

fn encodeXchg(suffix_bits: ?u16, a: Operand, b: Operand) Error!Encoded {
    const bits = try inferWidth(suffix_bits, a, b);
    const id: spec.Id = switch (bits) {
        8 => .xchg_rm8_r8,
        16 => .xchg_rm16_r16,
        32 => .xchg_rm32_r32,
        64 => .xchg_rm64_r64,
        else => return error.OperandMismatch,
    };
    if (a == .reg and a.reg.class == .gpr) return encodeRmReg(id, b, a.reg.index);
    if (b == .reg and b.reg.class == .gpr) return encodeRmReg(id, a, b.reg.index);
    return error.OperandMismatch;
}

fn encodeLockMemReg(stem: []const u8, suffix_bits: ?u16, src: Operand, dst: Operand) Error!Encoded {
    if (src != .reg or src.reg.class != .gpr or dst != .mem) return error.OperandMismatch;
    const bits = suffix_bits orelse src.reg.bits;
    const is_xadd = std.mem.eql(u8, stem, "xadd");
    if (bits == 8 and src.reg.high8) {
        const op2: u8 = if (is_xadd) 0xc0 else 0xb0;
        return encodeRawModrmMem(true, &.{ 0x0f, op2 }, src.reg.index, dst.mem, true);
    }
    const id: spec.Id = switch (bits) {
        8 => if (is_xadd) .lock_xadd_m8_r8 else .lock_cmpxchg_m8_r8,
        16 => if (is_xadd) .lock_xadd_m16_r16 else .lock_cmpxchg_m16_r16,
        32 => if (is_xadd) .lock_xadd_m32_r32 else .lock_cmpxchg_m32_r32,
        64 => if (is_xadd) .lock_xadd_m64_r64 else .lock_cmpxchg_m64_r64,
        else => return error.OperandMismatch,
    };
    return encodeRmReg(id, dst, src.reg.index);
}

fn encodeExtend(mn: []const u8, ops: []const Operand) ?Error!Encoded {
    const id: spec.Id = if (std.mem.eql(u8, mn, "movzbl") or std.mem.eql(u8, mn, "movzb"))
        .movzx_r32_rm8
    else if (std.mem.eql(u8, mn, "movzbq"))
        .movzx_r64_rm8
    else if (std.mem.eql(u8, mn, "movzwl") or std.mem.eql(u8, mn, "movzw"))
        .movzx_r32_rm16
    else if (std.mem.eql(u8, mn, "movzwq"))
        .movzx_r64_rm16
    else if (std.mem.eql(u8, mn, "movsbl"))
        .movsx_r32_rm8
    else if (std.mem.eql(u8, mn, "movsbq"))
        .movsx_r64_rm8
    else if (std.mem.eql(u8, mn, "movswl"))
        .movsx_r32_rm16
    else if (std.mem.eql(u8, mn, "movswq"))
        .movsx_r64_rm16
    else if (std.mem.eql(u8, mn, "movslq") or std.mem.eql(u8, mn, "movsxd"))
        .movsxd_r64_rm32
    else
        return null;
    if (ops.len != 2 or ops[1] != .reg or ops[1].reg.class != .gpr) return error.OperandMismatch;
    return encodeRegRm(id, ops[1].reg.index, ops[0]);
}

fn encodeSse(mn: []const u8, ops: []const Operand) ?Error!Encoded {
    if (ops.len != 2) return null;
    if (std.mem.eql(u8, mn, "movss")) {
        if (ops[1] == .reg and ops[1].reg.class == .xmm and ops[0] == .mem) return encodeRegMem(.movss_x_m32, ops[1].reg.index, ops[0].mem);
        if (ops[0] == .reg and ops[0].reg.class == .xmm and ops[1] == .mem) return encodeRmReg(.movss_m32_x, ops[1], ops[0].reg.index);
        if (ops[0] == .reg and ops[1] == .reg and ops[0].reg.class == .xmm and ops[1].reg.class == .xmm) return encodeRegRm(.movss_x_x, ops[1].reg.index, ops[0]);
        return error.OperandMismatch;
    }
    if (std.mem.eql(u8, mn, "movsd")) {
        if (ops[1] == .reg and ops[1].reg.class == .xmm and ops[0] == .mem) return encodeRegMem(.movsd_x_m64, ops[1].reg.index, ops[0].mem);
        if (ops[0] == .reg and ops[0].reg.class == .xmm and ops[1] == .mem) return encodeRmReg(.movsd_m64_x, ops[1], ops[0].reg.index);
        if (ops[0] == .reg and ops[1] == .reg and ops[0].reg.class == .xmm and ops[1].reg.class == .xmm) return encodeRegRm(.movsd_x_x, ops[1].reg.index, ops[0]);
        return error.OperandMismatch;
    }
    if (std.mem.eql(u8, mn, "movaps")) {
        if (ops[1] == .reg and ops[1].reg.class == .xmm) return encodeRegRm(.movaps_x_xm128, ops[1].reg.index, ops[0]);
        if (ops[0] == .reg and ops[0].reg.class == .xmm and ops[1] == .mem) return encodeRmReg(.movaps_m128_x, ops[1], ops[0].reg.index);
        return error.OperandMismatch;
    }
    if (std.mem.eql(u8, mn, "movups")) {
        if (ops[1] == .reg and ops[1].reg.class == .xmm) return encodeRegRm(.movups_x_xm128, ops[1].reg.index, ops[0]);
        if (ops[0] == .reg and ops[0].reg.class == .xmm and ops[1] == .mem) return encodeRmReg(.movups_m128_x, ops[1], ops[0].reg.index);
        return error.OperandMismatch;
    }
    if (std.mem.eql(u8, mn, "movdqa")) {
        if (ops[1] == .reg and ops[1].reg.class == .xmm) return encodeRegRm(.movdqa_x_xm128, ops[1].reg.index, ops[0]);
        if (ops[0] == .reg and ops[0].reg.class == .xmm and ops[1] == .mem) return encodeRmReg(.movdqa_m128_x, ops[1], ops[0].reg.index);
        return error.OperandMismatch;
    }
    if (std.mem.eql(u8, mn, "movdqu")) {
        if (ops[1] == .reg and ops[1].reg.class == .xmm) return encodeRegRm(.movdqu_x_xm128, ops[1].reg.index, ops[0]);
        if (ops[0] == .reg and ops[0].reg.class == .xmm and ops[1] == .mem) return encodeRmReg(.movdqu_m128_x, ops[1], ops[0].reg.index);
        return error.OperandMismatch;
    }
    if (std.mem.eql(u8, mn, "movd")) {
        if (ops[1] == .reg and ops[1].reg.class == .xmm and (ops[0] == .mem or (ops[0] == .reg and ops[0].reg.class == .gpr and ops[0].reg.bits == 32))) {
            return encodeRegRm(.movd_x_rm32, ops[1].reg.index, ops[0]);
        }
        if (ops[0] == .reg and ops[0].reg.class == .xmm and (ops[1] == .mem or (ops[1] == .reg and ops[1].reg.class == .gpr and ops[1].reg.bits == 32))) {
            return encodeRmReg(.movd_rm32_x, ops[1], ops[0].reg.index);
        }
        return error.OperandMismatch;
    }
    if (std.mem.eql(u8, mn, "cvttsd2si") or std.mem.eql(u8, mn, "cvttsd2sil") or std.mem.eql(u8, mn, "cvttsd2siq") or
        std.mem.eql(u8, mn, "cvttss2si") or std.mem.eql(u8, mn, "cvttss2sil") or std.mem.eql(u8, mn, "cvttss2siq"))
    {
        if (ops[1] != .reg or ops[1].reg.class != .gpr) return error.OperandMismatch;
        if (ops[0] != .mem and (ops[0] != .reg or ops[0].reg.class != .xmm)) return error.OperandMismatch;
        const is_double = mn[5] == 'd';
        const suffix_bits: ?u16 = switch (mn[mn.len - 1]) {
            'l' => 32,
            'q' => 64,
            else => null,
        };
        const bits = suffix_bits orelse ops[1].reg.bits;
        if (bits != ops[1].reg.bits) return error.OperandMismatch;
        const id: spec.Id = switch (bits) {
            32 => if (is_double) .cvttsd2si_r32_xm64 else .cvttss2si_r32_xm32,
            64 => if (is_double) .cvttsd2si_r64_xm64 else .cvttss2si_r64_xm32,
            else => return error.OperandMismatch,
        };
        return encodeRegRm(id, ops[1].reg.index, ops[0]);
    }
    if (std.mem.eql(u8, mn, "cvtsi2sd") or std.mem.eql(u8, mn, "cvtsi2sdl") or std.mem.eql(u8, mn, "cvtsi2sdq") or
        std.mem.eql(u8, mn, "cvtsi2ss") or std.mem.eql(u8, mn, "cvtsi2ssl") or std.mem.eql(u8, mn, "cvtsi2ssq"))
    {
        if (ops[1] != .reg or ops[1].reg.class != .xmm) return error.OperandMismatch;
        const is_double = mn[7] == 'd';
        const suffix_bits: ?u16 = switch (mn[mn.len - 1]) {
            'l' => 32,
            'q' => 64,
            else => null,
        };
        const bits: u16 = switch (ops[0]) {
            .reg => |r| blk: {
                if (r.class != .gpr) return error.OperandMismatch;
                if (suffix_bits) |sb| if (sb != r.bits) return error.OperandMismatch;
                break :blk r.bits;
            },
            .mem => suffix_bits orelse return error.OperandMismatch,
            else => return error.OperandMismatch,
        };
        const id: spec.Id = switch (bits) {
            32 => if (is_double) .cvtsi2sd_x_rm32 else .cvtsi2ss_x_rm32,
            64 => if (is_double) .cvtsi2sd_x_rm64 else .cvtsi2ss_x_rm64,
            else => return error.OperandMismatch,
        };
        return encodeRegRm(id, ops[1].reg.index, ops[0]);
    }
    const table = [_]struct { []const u8, spec.Id }{
        .{ "addss", .addss_x_xm32 },
        .{ "subss", .subss_x_xm32 },
        .{ "mulss", .mulss_x_xm32 },
        .{ "divss", .divss_x_xm32 },
        .{ "addsd", .addsd_x_xm64 },
        .{ "subsd", .subsd_x_xm64 },
        .{ "mulsd", .mulsd_x_xm64 },
        .{ "divsd", .divsd_x_xm64 },
        .{ "sqrtss", .sqrtss_x_xm32 },
        .{ "sqrtsd", .sqrtsd_x_xm64 },
        .{ "cvtss2sd", .cvtss2sd_x_xm32 },
        .{ "cvtsd2ss", .cvtsd2ss_x_xm64 },
        .{ "ucomiss", .ucomiss_x_xm32 },
        .{ "ucomisd", .ucomisd_x_xm64 },
        .{ "xorps", .xorps_x_xm128 },
        .{ "andps", .andps_x_xm128 },
        .{ "andnps", .andnps_x_xm128 },
        .{ "orps", .orps_x_xm128 },
        .{ "pxor", .pxor_x_xm128 },
        .{ "pand", .pand_x_xm128 },
        .{ "por", .por_x_xm128 },
        .{ "paddq", .paddq_x_xm128 },
        .{ "psubq", .psubq_x_xm128 },
    };
    for (table) |entry| {
        if (std.mem.eql(u8, mn, entry[0])) {
            if (ops[1] != .reg or ops[1].reg.class != .xmm) return error.OperandMismatch;
            return encodeRegRm(entry[1], ops[1].reg.index, ops[0]);
        }
    }
    return null;
}
