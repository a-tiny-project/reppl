const std = @import("std");
const spec = @import("../aarch64/spec/root.zig");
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
    value: expr.Value,
    is_branch: bool = false,
};

pub const Encoded = struct {
    bytes: [4]u8 = undefined,
    len: u8 = 0,
    fixup: ?Fixup = null,

    pub fn slice(self: *const Encoded) []const u8 {
        return self.bytes[0..self.len];
    }

    fn fromSpec(b: spec.Bytes, fixup: ?Fixup) Encoded {
        var out: Encoded = .{ .len = b.len, .fixup = fixup };
        @memcpy(out.bytes[0..b.len], b.slice());
        return out;
    }
};

const RegKind = enum { gpr, fpr, sys };

const RegInfo = struct {
    kind: RegKind,
    index: u5,
    bits: u16,
    is_sp: bool = false,
    is_zr: bool = false,
};

const MemMode = enum { offset, pre, post, indexed };

const RelocMod = enum { none, lo12, got, got_lo12 };

const MemOp = struct {
    mode: MemMode,
    base: u5,
    index: ?u5 = null,
    shift: bool = false,
    offset: i64 = 0,
    reloc_mod: RelocMod = .none,
    reloc_expr: ?expr.Value = null,
};

const ShiftOp = struct {
    kind: u2,
    amount: i64,
    is_uxtx: bool = false,
};

const System = struct { mnemonic: []const u8, suffix: []const u8, register: bool, id: spec.Id };

const system_mnemonics = [_][]const u8{ "dmb", "dsb", "isb", "yield", "mrs", "msr", "dc", "ic", "xpaclri" };

const Hint = struct { word: u32, id: spec.Id };

const hints = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const Hint = &.{};
    for (spec.entries, 0..) |e, k| {
        if (e.operands.len == 0 and e.fixed & 0xfffff01f == 0xd503201f) out = out ++ &[_]Hint{.{ .word = e.fixed, .id = @fromBackingInt(k) }};
    }
    break :blk out;
};

const Atomic = struct { mnemonic: []const u8, bits: u16, id: spec.Id };

const atomics = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const Atomic = &.{};
    for (spec.entries, 0..) |e, k| {
        if (!e.features.lse or e.operands.len != 3) continue;
        if (e.operands[0].kind != .register or e.operands[1].kind != .register or e.operands[2].kind != .memory) continue;
        if (e.operands[0].access != .read or e.operands[1].access != .write) continue;
        out = out ++ &[_]Atomic{.{ .mnemonic = e.mnemonic, .bits = e.operands[0].bits, .id = @fromBackingInt(k) }};
    }
    break :blk out;
};

fn atomicMnemonic(mn: []const u8) bool {
    for (atomics) |atomic| if (std.mem.eql(u8, atomic.mnemonic, mn)) return true;
    return false;
}

fn encodeAtomic(mn: []const u8, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len != 3) return error.OperandMismatch;
    const rs = try parseRegister(ops[0]);
    const rt = try parseRegister(ops[1]);
    if (rs.kind != .gpr or rt.kind != .gpr or rs.is_sp or rt.is_sp or rs.bits != rt.bits) return error.OperandMismatch;
    const m = try parseMemory(ops[2..], resolver);
    if (m.mode != .offset or m.offset != 0 or m.reloc_expr != null) return error.InvalidMemory;
    for (atomics) |atomic| {
        if (atomic.bits != rs.bits or !std.mem.eql(u8, atomic.mnemonic, mn)) continue;
        return encodeInst(.init(atomic.id, &.{ .{ .reg = rs.index }, .{ .reg = rt.index }, .{ .mem = .{ .base = m.base } } }), null);
    }
    return error.OperandMismatch;
}

const Exclusive = struct { mnemonic: []const u8, bits: u16, id: spec.Id };

const exclusive_loads = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const Exclusive = &.{};
    for (spec.entries, 0..) |e, k| {
        if (!std.mem.startsWith(u8, e.mnemonic, "ldxr") and !std.mem.startsWith(u8, e.mnemonic, "ldaxr")) continue;
        out = out ++ &[_]Exclusive{.{ .mnemonic = e.mnemonic, .bits = e.operands[0].bits, .id = @fromBackingInt(k) }};
    }
    break :blk out;
};

const exclusive_stores = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const Exclusive = &.{};
    for (spec.entries, 0..) |e, k| {
        if (!std.mem.startsWith(u8, e.mnemonic, "stxr") and !std.mem.startsWith(u8, e.mnemonic, "stlxr")) continue;
        out = out ++ &[_]Exclusive{.{ .mnemonic = e.mnemonic, .bits = e.operands[1].bits, .id = @fromBackingInt(k) }};
    }
    break :blk out;
};

fn exclusiveLoadMnemonic(mn: []const u8) bool {
    for (exclusive_loads) |entry| if (std.mem.eql(u8, entry.mnemonic, mn)) return true;
    return false;
}

fn exclusiveStoreMnemonic(mn: []const u8) bool {
    for (exclusive_stores) |entry| if (std.mem.eql(u8, entry.mnemonic, mn)) return true;
    return false;
}

fn encodeExclusiveLoad(mn: []const u8, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len != 2) return error.OperandMismatch;
    const rt = try parseRegister(ops[0]);
    if (rt.kind != .gpr or rt.is_sp) return error.OperandMismatch;
    const m = try parseMemory(ops[1..], resolver);
    if (m.mode != .offset or m.offset != 0 or m.reloc_expr != null) return error.InvalidMemory;
    for (exclusive_loads) |entry| {
        if (entry.bits != rt.bits or !std.mem.eql(u8, entry.mnemonic, mn)) continue;
        return encodeInst(.init(entry.id, &.{ .{ .reg = rt.index }, .{ .mem = .{ .base = m.base } } }), null);
    }
    return error.OperandMismatch;
}

fn encodeExclusiveStore(mn: []const u8, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len != 3) return error.OperandMismatch;
    const ws = try parseRegister(ops[0]);
    const rt = try parseRegister(ops[1]);
    if (ws.kind != .gpr or ws.is_sp or ws.bits != 32) return error.OperandMismatch;
    if (rt.kind != .gpr or rt.is_sp) return error.OperandMismatch;
    const m = try parseMemory(ops[2..], resolver);
    if (m.mode != .offset or m.offset != 0 or m.reloc_expr != null) return error.InvalidMemory;
    for (exclusive_stores) |entry| {
        if (entry.bits != rt.bits or !std.mem.eql(u8, entry.mnemonic, mn)) continue;
        return encodeInst(.init(entry.id, &.{ .{ .reg = ws.index }, .{ .reg = rt.index }, .{ .mem = .{ .base = m.base } } }), null);
    }
    return error.OperandMismatch;
}

fn systemMnemonic(mn: []const u8) bool {
    for (system_mnemonics) |name| if (std.mem.eql(u8, name, mn)) return true;
    return false;
}

const systems = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const System = &.{};
    for (spec.entries, 0..) |e, k| {
        for (system_mnemonics) |name| {
            if (std.mem.eql(u8, name, e.mnemonic)) out = out ++ &[_]System{.{ .mnemonic = e.mnemonic, .suffix = e.suffix, .register = e.operands.len != 0, .id = @fromBackingInt(k) }};
        }
    }
    break :blk out;
};

pub fn encodeLine(line: []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    const trimmed = std.mem.trim(u8, line, " \t");
    if (trimmed.len == 0) return .{};

    var mn_end: usize = 0;
    while (mn_end < trimmed.len and trimmed[mn_end] != ' ' and trimmed[mn_end] != '\t') mn_end += 1;
    var mn_buf: [32]u8 = undefined;
    if (mn_end > mn_buf.len) return error.UnknownMnemonic;
    const mn = std.ascii.lowerString(&mn_buf, trimmed[0..mn_end]);
    const ops_text = std.mem.trim(u8, trimmed[mn_end..], " \t");

    if (std.mem.eql(u8, mn, "nop")) {
        if (ops_text.len != 0) return error.OperandMismatch;
        return encodeInst(.init(.nop, &.{}), null);
    }
    if (std.mem.eql(u8, mn, "ret")) {
        if (ops_text.len == 0) return encodeInst(.init(.ret_x, &.{.{ .reg = 30 }}), null);
        const r = try parseRegister(ops_text);
        if (r.kind != .gpr or r.bits != 64 or r.is_sp) return error.OperandMismatch;
        return encodeInst(.init(.ret_x, &.{.{ .reg = r.index }}), null);
    }

    if (std.mem.eql(u8, mn, "b") or std.mem.eql(u8, mn, "bl")) {
        if (ops_text.len == 0) return error.OperandMismatch;
        const val = try expr.evaluate(ops_text, resolver);
        const is_bl = mn.len == 2;
        const id: spec.Id = if (is_bl) .bl_rel26 else .b_rel26;
        return encodeInst(.init(id, &.{.{ .rel = 0 }}), .{
            .kind = if (is_bl) .aarch64_call26 else .aarch64_branch26,
            .value = val,
            .is_branch = true,
        });
    }

    if (std.mem.startsWith(u8, mn, "b.") and mn.len >= 4) {
        if (parseCond(mn[2..])) |cond| {
            if (ops_text.len == 0) return error.OperandMismatch;
            const val = try expr.evaluate(ops_text, resolver);
            return encodeInst(.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = cond } }), .{
                .kind = .aarch64_condbr19,
                .value = val,
                .is_branch = true,
            });
        }
    }

    if (mn[0] == 'b' and mn.len == 3) {
        if (parseCond(mn[1..])) |cond| {
            if (ops_text.len == 0) return error.OperandMismatch;
            const val = try expr.evaluate(ops_text, resolver);
            return encodeInst(.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = cond } }), .{
                .kind = .aarch64_condbr19,
                .value = val,
                .is_branch = true,
            });
        }
    }

    var raw_ops: [6][]const u8 = undefined;
    var op_count: usize = 0;
    if (ops_text.len > 0) {
        op_count = try splitOperands(ops_text, &raw_ops);
    }

    if (std.mem.eql(u8, mn, "hint")) {
        if (op_count != 1) return error.OperandMismatch;
        const imm_v = try parseImmValue(raw_ops[0], resolver);
        if (!imm_v.value.isConstant() or imm_v.value.constant < 0 or imm_v.value.constant > 127) return error.ImmediateOutOfRange;
        const word = 0xd503201f | (@as(u32, @intCast(imm_v.value.constant)) << 5);
        for (hints) |h| if (h.word == word) return encodeInst(.init(h.id, &.{}), null);
        return error.InvalidOperand;
    }

    if (systemMnemonic(mn)) {
        var b: [16]u8 = undefined;
        const leads_with_register = std.mem.eql(u8, mn, "mrs");
        const named = if (op_count == 0) "" else if (leads_with_register) raw_ops[op_count - 1] else raw_ops[0];
        if (named.len > b.len) return error.InvalidOperand;
        const suffix = std.ascii.lowerString(&b, named);
        const register_text: ?[]const u8 = switch (op_count) {
            0, 1 => null,
            2 => if (leads_with_register) raw_ops[0] else raw_ops[1],
            else => return error.OperandMismatch,
        };
        for (systems) |system| {
            if (!std.mem.eql(u8, system.mnemonic, mn) or !std.mem.eql(u8, system.suffix, suffix)) continue;
            if (system.register != (register_text != null)) return error.OperandMismatch;
            const text = register_text orelse return encodeInst(.init(system.id, &.{}), null);
            const rt = try parseRegister(text);
            if (rt.kind != .gpr or rt.bits != 64 or rt.is_sp) return error.OperandMismatch;
            return encodeInst(.init(system.id, &.{.{ .reg = rt.index }}), null);
        }
        return error.InvalidOperand;
    }

    if (std.mem.eql(u8, mn, "br") or std.mem.eql(u8, mn, "blr")) {
        if (op_count != 1) return error.OperandMismatch;
        const rn = try parseRegister(raw_ops[0]);
        if (rn.kind != .gpr or rn.bits != 64 or rn.is_sp) return error.OperandMismatch;
        return encodeInst(.init(if (mn.len == 2) .br_x else .blr_x, &.{.{ .reg = rn.index }}), null);
    }

    if (std.mem.eql(u8, mn, "brk") or std.mem.eql(u8, mn, "svc") or std.mem.eql(u8, mn, "udf")) {
        if (op_count != 1) return error.OperandMismatch;
        const imm_v = try parseImmValue(raw_ops[0], resolver);
        if (!imm_v.value.isConstant()) return error.InvalidOperand;
        const id: spec.Id = if (std.mem.eql(u8, mn, "brk")) .brk_imm16 else if (std.mem.eql(u8, mn, "svc")) .svc_imm16 else .udf_imm16;
        return encodeInst(.init(id, &.{.{ .imm = imm_v.value.constant }}), null);
    }

    if (std.mem.eql(u8, mn, "adr") or std.mem.eql(u8, mn, "adrp")) {
        if (op_count != 2) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        if (rd.kind != .gpr or rd.bits != 64 or rd.is_sp) return error.OperandMismatch;
        const imm_v = try parseImmValue(raw_ops[1], resolver);
        if (std.mem.eql(u8, mn, "adr")) {
            if (imm_v.value.isConstant()) {
                return encodeInst(.init(.adr_x_rel21, &.{ .{ .reg = rd.index }, .{ .rel = imm_v.value.constant } }), null);
            }
            return encodeInst(.init(.adr_x_rel21, &.{ .{ .reg = rd.index }, .{ .rel = 0 } }), .{
                .kind = .aarch64_adr_prel_lo21,
                .value = imm_v.value,
            });
        }
        const kind: asm_root.RelocKind = if (imm_v.reloc_mod == .got) .aarch64_adr_got_page else .aarch64_adr_prel_pg_hi21;
        return encodeInst(.init(.adrp_x_page21, &.{ .{ .reg = rd.index }, .{ .rel = 0 } }), .{
            .kind = kind,
            .value = imm_v.value,
        });
    }

    if (std.mem.eql(u8, mn, "cbz") or std.mem.eql(u8, mn, "cbnz")) {
        if (op_count != 2) return error.OperandMismatch;
        const rt = try parseRegister(raw_ops[0]);
        if (rt.kind != .gpr or rt.is_sp) return error.OperandMismatch;
        const val = try expr.evaluate(raw_ops[1], resolver);
        const id: spec.Id = if (std.mem.eql(u8, mn, "cbz"))
            (if (rt.bits == 64) .cbz_x_rel19 else .cbz_w_rel19)
        else
            (if (rt.bits == 64) .cbnz_x_rel19 else .cbnz_w_rel19);
        return encodeInst(.init(id, &.{ .{ .reg = rt.index }, .{ .rel = 0 } }), .{
            .kind = .aarch64_condbr19,
            .value = val,
            .is_branch = true,
        });
    }

    if (std.mem.eql(u8, mn, "stp") or std.mem.eql(u8, mn, "ldp")) {
        return encodePair(std.mem.eql(u8, mn, "ldp"), raw_ops[0..op_count], resolver);
    }

    if (isLoadStoreMnemonic(mn)) {
        return encodeLoadStore(mn, raw_ops[0..op_count], resolver);
    }

    if (atomicMnemonic(mn)) return encodeAtomic(mn, raw_ops[0..op_count], resolver);
    if (exclusiveLoadMnemonic(mn)) return encodeExclusiveLoad(mn, raw_ops[0..op_count], resolver);
    if (exclusiveStoreMnemonic(mn)) return encodeExclusiveStore(mn, raw_ops[0..op_count], resolver);

    if (std.mem.eql(u8, mn, "mov") or std.mem.eql(u8, mn, "ins")) {
        if (op_count != 2) return error.OperandMismatch;
        if (try parseLane(raw_ops[0], resolver)) |dst| return encodeInsert(dst, raw_ops[1], resolver);
        if (std.mem.eql(u8, mn, "ins")) return error.OperandMismatch;
        return encodeMov(raw_ops[0], raw_ops[1], resolver);
    }

    if (std.mem.eql(u8, mn, "movz") or std.mem.eql(u8, mn, "movn") or std.mem.eql(u8, mn, "movk")) {
        return encodeMoveWide(mn, raw_ops[0..op_count], resolver);
    }

    if (std.mem.eql(u8, mn, "add") or std.mem.eql(u8, mn, "adds") or std.mem.eql(u8, mn, "sub") or std.mem.eql(u8, mn, "subs")) {
        return encodeAddSub(mn, raw_ops[0..op_count], resolver);
    }

    if (std.mem.eql(u8, mn, "cmp") or std.mem.eql(u8, mn, "cmn")) {
        if (op_count < 2 or op_count > 3) return error.OperandMismatch;
        const rn = try parseRegister(raw_ops[0]);
        if (rn.kind != .gpr) return error.OperandMismatch;
        const zero_reg: []const u8 = if (rn.bits == 64) "xzr" else "wzr";
        var synth: [4][]const u8 = undefined;
        synth[0] = zero_reg;
        for (0..op_count) |k| synth[k + 1] = raw_ops[k];
        return encodeAddSub(if (std.mem.eql(u8, mn, "cmp")) "subs" else "adds", synth[0 .. op_count + 1], resolver);
    }

    if (std.mem.eql(u8, mn, "neg") or std.mem.eql(u8, mn, "negs")) {
        if (op_count < 2 or op_count > 3) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        if (rd.kind != .gpr) return error.OperandMismatch;
        const zero_reg: []const u8 = if (rd.bits == 64) "xzr" else "wzr";
        var synth: [4][]const u8 = undefined;
        synth[0] = raw_ops[0];
        synth[1] = zero_reg;
        for (1..op_count) |k| synth[k + 1] = raw_ops[k];
        return encodeAddSub(if (std.mem.eql(u8, mn, "neg")) "sub" else "subs", synth[0 .. op_count + 1], resolver);
    }

    if (std.mem.eql(u8, mn, "and") or std.mem.eql(u8, mn, "ands") or
        std.mem.eql(u8, mn, "orr") or std.mem.eql(u8, mn, "orn") or
        std.mem.eql(u8, mn, "eor") or std.mem.eql(u8, mn, "eon") or
        std.mem.eql(u8, mn, "bic") or std.mem.eql(u8, mn, "bics"))
    {
        return encodeLogical(mn, raw_ops[0..op_count], resolver);
    }

    if (std.mem.eql(u8, mn, "tst")) {
        if (op_count < 2 or op_count > 3) return error.OperandMismatch;
        const rn = try parseRegister(raw_ops[0]);
        if (rn.kind != .gpr) return error.OperandMismatch;
        const zero_reg: []const u8 = if (rn.bits == 64) "xzr" else "wzr";
        var synth: [4][]const u8 = undefined;
        synth[0] = zero_reg;
        for (0..op_count) |k| synth[k + 1] = raw_ops[k];
        return encodeLogical("ands", synth[0 .. op_count + 1], resolver);
    }

    if (std.mem.eql(u8, mn, "mvn")) {
        if (op_count < 2 or op_count > 3) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        if (rd.kind != .gpr) return error.OperandMismatch;
        const zero_reg: []const u8 = if (rd.bits == 64) "xzr" else "wzr";
        var synth: [4][]const u8 = undefined;
        synth[0] = raw_ops[0];
        synth[1] = zero_reg;
        for (1..op_count) |k| synth[k + 1] = raw_ops[k];
        return encodeLogical("orn", synth[0 .. op_count + 1], resolver);
    }

    if (std.mem.eql(u8, mn, "uxtb") or std.mem.eql(u8, mn, "uxth") or std.mem.eql(u8, mn, "uxtw") or
        std.mem.eql(u8, mn, "sxtb") or std.mem.eql(u8, mn, "sxth") or std.mem.eql(u8, mn, "sxtw"))
    {
        if (op_count != 2) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        const rn = try parseRegister(raw_ops[1]);
        if (rd.kind != .gpr or rn.kind != .gpr or rd.is_sp or rn.is_sp or rn.bits != 32) return error.OperandMismatch;
        const imms: i64 = switch (mn[3]) {
            'b' => 7,
            'h' => 15,
            'w' => 31,
            else => unreachable,
        };
        if (mn[3] == 'w' and rd.bits != 64) return error.OperandMismatch;
        const id: spec.Id = if (mn[0] == 'u')
            .ubfm_w_w_imm5_imm5
        else if (rd.bits == 64)
            .sbfm_x_x_imm6_imm6
        else
            .sbfm_w_w_imm5_imm5;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .imm = 0 }, .{ .imm = imms } }), null);
    }

    if (std.mem.eql(u8, mn, "mul")) {
        if (op_count != 3) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        const rn = try parseRegister(raw_ops[1]);
        const rm = try parseRegister(raw_ops[2]);
        if (rd.kind != .gpr or rn.kind != .gpr or rm.kind != .gpr or rd.bits != rn.bits or rd.bits != rm.bits) return error.OperandMismatch;
        const id: spec.Id = if (rd.bits == 64) .madd_x_x_x_x else .madd_w_w_w_w;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .reg = rm.index }, .{ .reg = 31 } }), null);
    }

    if (std.mem.eql(u8, mn, "madd") or std.mem.eql(u8, mn, "msub")) {
        if (op_count != 4) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        const rn = try parseRegister(raw_ops[1]);
        const rm = try parseRegister(raw_ops[2]);
        const ra = try parseRegister(raw_ops[3]);
        if (rd.kind != .gpr or rn.kind != .gpr or rm.kind != .gpr or ra.kind != .gpr) return error.OperandMismatch;
        const is_madd = std.mem.eql(u8, mn, "madd");
        const id: spec.Id = if (rd.bits == 64)
            (if (is_madd) .madd_x_x_x_x else .msub_x_x_x_x)
        else
            (if (is_madd) .madd_w_w_w_w else .msub_w_w_w_w);
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .reg = rm.index }, .{ .reg = ra.index } }), null);
    }

    if (std.mem.eql(u8, mn, "lsl") or std.mem.eql(u8, mn, "lsr") or std.mem.eql(u8, mn, "asr") or std.mem.eql(u8, mn, "ror") or
        std.mem.eql(u8, mn, "lslv") or std.mem.eql(u8, mn, "lsrv") or std.mem.eql(u8, mn, "asrv") or std.mem.eql(u8, mn, "rorv") or
        std.mem.eql(u8, mn, "udiv") or std.mem.eql(u8, mn, "sdiv"))
    {
        return encodeShiftDiv(mn, raw_ops[0..op_count], resolver);
    }

    if (std.mem.eql(u8, mn, "csel") or std.mem.eql(u8, mn, "csinc") or std.mem.eql(u8, mn, "csinv") or std.mem.eql(u8, mn, "csneg")) {
        if (op_count != 4) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        const rn = try parseRegister(raw_ops[1]);
        const rm = try parseRegister(raw_ops[2]);
        const cond = parseCond(raw_ops[3]) orelse return error.InvalidOperand;
        if (rd.kind != .gpr or rn.kind != .gpr or rm.kind != .gpr) return error.OperandMismatch;
        const id: spec.Id = if (std.mem.eql(u8, mn, "csel"))
            (if (rd.bits == 64) .csel_x_x_x_cond else .csel_w_w_w_cond)
        else if (std.mem.eql(u8, mn, "csinc"))
            (if (rd.bits == 64) .csinc_x_x_x_cond else .csinc_w_w_w_cond)
        else if (std.mem.eql(u8, mn, "csinv"))
            (if (rd.bits == 64) .csinv_x_x_x_cond else .csinv_w_w_w_cond)
        else
            (if (rd.bits == 64) .csneg_x_x_x_cond else .csneg_w_w_w_cond);
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .reg = rm.index }, .{ .cond = cond } }), null);
    }

    if (std.mem.eql(u8, mn, "cset")) {
        if (op_count != 2) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        const cond = parseCond(raw_ops[1]) orelse return error.InvalidOperand;
        if (rd.kind != .gpr or rd.is_sp) return error.OperandMismatch;
        const inv: spec.Condition = @fromBackingInt(@backingInt(cond) ^ 1);
        const id: spec.Id = if (rd.bits == 64) .csinc_x_x_x_cond else .csinc_w_w_w_cond;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = 31 }, .{ .reg = 31 }, .{ .cond = inv } }), null);
    }

    if (std.mem.eql(u8, mn, "clz") or std.mem.eql(u8, mn, "rbit") or std.mem.eql(u8, mn, "rev") or std.mem.eql(u8, mn, "rev16")) {
        if (op_count != 2) return error.OperandMismatch;
        const rd = try parseRegister(raw_ops[0]);
        const rn = try parseRegister(raw_ops[1]);
        if (rd.kind != .gpr or rn.kind != .gpr or rd.bits != rn.bits) return error.OperandMismatch;
        const id: spec.Id = if (std.mem.eql(u8, mn, "clz"))
            (if (rd.bits == 64) .clz_x_x else .clz_w_w)
        else if (std.mem.eql(u8, mn, "rbit"))
            (if (rd.bits == 64) .rbit_x_x else .rbit_w_w)
        else if (std.mem.eql(u8, mn, "rev"))
            (if (rd.bits == 64) .rev_x_x else .rev_w_w)
        else
            (if (rd.bits == 64) .rev16_x_x else .rev16_w_w);
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index } }), null);
    }

    if (encodeFp(mn, raw_ops[0..op_count])) |res| return res;

    return error.UnknownMnemonic;
}

fn encodeInst(inst: spec.Inst, fixup: ?Fixup) Error!Encoded {
    const bytes = spec.encode(inst) catch return error.EncodeFailed;
    return Encoded.fromSpec(bytes, fixup);
}

fn splitOperands(text: []const u8, out: *[6][]const u8) Error!usize {
    var count: usize = 0;
    var bracket: usize = 0;
    var paren: usize = 0;
    var start: usize = 0;
    for (text, 0..) |c, i| {
        if (c == '[') bracket += 1 else if (c == ']') {
            if (bracket == 0) return error.InvalidOperand;
            bracket -= 1;
        } else if (c == '(') paren += 1 else if (c == ')') {
            if (paren == 0) return error.InvalidOperand;
            paren -= 1;
        } else if (c == ',' and bracket == 0 and paren == 0) {
            if (count >= out.len) return error.OperandMismatch;
            out[count] = std.mem.trim(u8, text[start..i], " \t");
            count += 1;
            start = i + 1;
        }
    }
    if (bracket != 0 or paren != 0) return error.InvalidOperand;
    if (count >= out.len) return error.OperandMismatch;
    out[count] = std.mem.trim(u8, text[start..], " \t");
    return count + 1;
}

fn parseCond(raw: []const u8) ?spec.Condition {
    const s = std.mem.trim(u8, raw, " \t");
    var buf: [8]u8 = undefined;
    if (s.len > buf.len) return null;
    const lower = std.ascii.lowerString(&buf, s);
    const map = [_]struct { []const u8, spec.Condition }{
        .{ "eq", .eq },
        .{ "ne", .ne },
        .{ "cs", .cs },
        .{ "hs", .cs },
        .{ "cc", .cc },
        .{ "lo", .cc },
        .{ "mi", .mi },
        .{ "pl", .pl },
        .{ "vs", .vs },
        .{ "vc", .vc },
        .{ "hi", .hi },
        .{ "ls", .ls },
        .{ "ge", .ge },
        .{ "lt", .lt },
        .{ "gt", .gt },
        .{ "le", .le },
        .{ "al", .al },
        .{ "nv", .nv },
    };
    for (map) |m| if (std.mem.eql(u8, lower, m[0])) return m[1];
    return null;
}

fn parseRegister(raw: []const u8) Error!RegInfo {
    const s = std.mem.trim(u8, raw, " \t");
    if (s.len < 2) return error.InvalidRegister;
    var buf: [16]u8 = undefined;
    if (s.len > buf.len) return error.InvalidRegister;
    const name = std.ascii.lowerString(&buf, s);

    if (std.mem.eql(u8, name, "sp")) return .{ .kind = .gpr, .index = 31, .bits = 64, .is_sp = true };
    if (std.mem.eql(u8, name, "wsp")) return .{ .kind = .gpr, .index = 31, .bits = 32, .is_sp = true };
    if (std.mem.eql(u8, name, "xzr")) return .{ .kind = .gpr, .index = 31, .bits = 64, .is_zr = true };
    if (std.mem.eql(u8, name, "wzr")) return .{ .kind = .gpr, .index = 31, .bits = 32, .is_zr = true };
    if (std.mem.eql(u8, name, "fp")) return .{ .kind = .gpr, .index = 29, .bits = 64 };
    if (std.mem.eql(u8, name, "lr")) return .{ .kind = .gpr, .index = 30, .bits = 64 };

    const prefix = name[0];
    const num = std.fmt.parseInt(u5, name[1..], 10) catch return error.InvalidRegister;
    return switch (prefix) {
        'x' => if (num <= 30) .{ .kind = .gpr, .index = num, .bits = 64 } else error.InvalidRegister,
        'w' => if (num <= 30) .{ .kind = .gpr, .index = num, .bits = 32 } else error.InvalidRegister,
        'b' => .{ .kind = .fpr, .index = num, .bits = 8 },
        'h' => .{ .kind = .fpr, .index = num, .bits = 16 },
        's' => .{ .kind = .fpr, .index = num, .bits = 32 },
        'd' => .{ .kind = .fpr, .index = num, .bits = 64 },
        'q' => .{ .kind = .fpr, .index = num, .bits = 128 },
        else => error.InvalidRegister,
    };
}

fn tryParseRegister(raw: []const u8) ?RegInfo {
    return parseRegister(raw) catch null;
}

const ImmParsed = struct {
    value: expr.Value,
    reloc_mod: RelocMod = .none,
};

fn parseImmValue(raw: []const u8, resolver: ?*const expr.Resolver) Error!ImmParsed {
    var s = std.mem.trim(u8, raw, " \t");
    if (s.len > 0 and s[0] == '#') {
        s = std.mem.trim(u8, s[1..], " \t");
    }
    var mod: RelocMod = .none;
    if (std.mem.startsWith(u8, s, ":lo12:")) {
        mod = .lo12;
        s = s[6..];
    } else if (std.mem.startsWith(u8, s, ":got_lo12:")) {
        mod = .got_lo12;
        s = s[10..];
    } else if (std.mem.startsWith(u8, s, ":got:")) {
        mod = .got;
        s = s[5..];
    }
    const val = try expr.evaluate(s, resolver);
    return .{ .value = val, .reloc_mod = mod };
}

fn parseShiftModifier(raw: []const u8, resolver: ?*const expr.Resolver) Error!ShiftOp {
    const s = std.mem.trim(u8, raw, " \t");
    var tok_end: usize = 0;
    while (tok_end < s.len and s[tok_end] != ' ' and s[tok_end] != '\t') tok_end += 1;
    var buf: [8]u8 = undefined;
    if (tok_end == 0 or tok_end > buf.len) return error.InvalidOperand;
    const kind_str = std.ascii.lowerString(&buf, s[0..tok_end]);
    const rest = std.mem.trim(u8, s[tok_end..], " \t");
    var amount: i64 = 0;
    if (rest.len > 0) {
        const iv = try parseImmValue(rest, resolver);
        if (!iv.value.isConstant()) return error.InvalidOperand;
        amount = iv.value.constant;
    }
    if (std.mem.eql(u8, kind_str, "lsl")) return .{ .kind = 0, .amount = amount };
    if (std.mem.eql(u8, kind_str, "lsr")) return .{ .kind = 1, .amount = amount };
    if (std.mem.eql(u8, kind_str, "asr")) return .{ .kind = 2, .amount = amount };
    if (std.mem.eql(u8, kind_str, "ror")) return .{ .kind = 3, .amount = amount };
    if (std.mem.eql(u8, kind_str, "uxtx")) return .{ .kind = 0, .amount = amount, .is_uxtx = true };
    return error.InvalidOperand;
}

fn parseMemory(ops: []const []const u8, resolver: ?*const expr.Resolver) Error!MemOp {
    if (ops.len == 0 or ops.len > 2) return error.InvalidMemory;
    const first = std.mem.trim(u8, ops[0], " \t");
    if (first.len < 2 or first[0] != '[') return error.InvalidMemory;

    var pre = false;
    var close: usize = first.len - 1;
    if (first[close] == '!') {
        pre = true;
        if (close < 2) return error.InvalidMemory;
        close -= 1;
    }
    if (first[close] != ']') return error.InvalidMemory;

    const inside = std.mem.trim(u8, first[1..close], " \t");
    var parts: [4][]const u8 = undefined;
    const pcount = try splitOperands(inside, @ptrCast(&parts));
    if (pcount == 0) return error.InvalidMemory;

    const base_reg = try parseRegister(parts[0]);
    if (base_reg.kind != .gpr or base_reg.bits != 64) return error.InvalidMemory;
    const base_idx: u5 = if (base_reg.is_sp) 31 else base_reg.index;

    if (ops.len == 2) {
        if (pre or pcount != 1) return error.InvalidMemory;
        const iv = try parseImmValue(ops[1], resolver);
        if (!iv.value.isConstant()) return error.InvalidMemory;
        return .{ .mode = .post, .base = base_idx, .offset = iv.value.constant };
    }

    if (pcount == 1) {
        if (pre) return error.InvalidMemory;
        return .{ .mode = .offset, .base = base_idx, .offset = 0 };
    }

    if (tryParseRegister(parts[1])) |idx_reg| {
        if (pre or idx_reg.kind != .gpr or idx_reg.bits != 64 or idx_reg.is_sp) return error.InvalidMemory;
        var shift = false;
        if (pcount == 3) {
            const sh = try parseShiftModifier(parts[2], resolver);
            if (sh.kind != 0) return error.InvalidMemory;
            shift = sh.amount != 0;
        } else if (pcount > 3) {
            return error.InvalidMemory;
        }
        return .{ .mode = .indexed, .base = base_idx, .index = idx_reg.index, .shift = shift };
    }

    if (pcount != 2) return error.InvalidMemory;
    const iv = try parseImmValue(parts[1], resolver);
    if (!iv.value.isConstant()) {
        if (pre) return error.InvalidMemory;
        return .{
            .mode = .offset,
            .base = base_idx,
            .offset = 0,
            .reloc_mod = iv.reloc_mod,
            .reloc_expr = iv.value,
        };
    }
    return .{
        .mode = if (pre) .pre else .offset,
        .base = base_idx,
        .offset = iv.value.constant,
    };
}

fn encodePair(is_load: bool, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len < 3 or ops.len > 4) return error.OperandMismatch;
    const rt = try parseRegister(ops[0]);
    const rt2 = try parseRegister(ops[1]);
    if (rt.kind != rt2.kind or rt.bits != rt2.bits or rt.is_sp or rt2.is_sp) return error.OperandMismatch;
    const m = try parseMemory(ops[2..], resolver);
    if (m.mode == .indexed or m.reloc_expr != null) return error.InvalidMemory;

    const id: spec.Id = if (rt.kind == .fpr) switch (rt.bits) {
        64 => switch (m.mode) {
            .offset => if (is_load) .ldp_d_d_mp64 else .stp_d_d_mp64,
            .pre => if (is_load) .ldp_d_d_mpre64 else .stp_d_d_mpre64,
            .post => if (is_load) .ldp_d_d_mpost64 else .stp_d_d_mpost64,
            .indexed => unreachable,
        },
        128 => switch (m.mode) {
            .offset => if (is_load) .ldp_q_q_mp128 else .stp_q_q_mp128,
            .pre => if (is_load) .ldp_q_q_mpre128 else .stp_q_q_mpre128,
            .post => if (is_load) .ldp_q_q_mpost128 else .stp_q_q_mpost128,
            .indexed => unreachable,
        },
        else => return error.OperandMismatch,
    } else if (rt.bits == 64) switch (m.mode) {
        .offset => if (is_load) .ldp_x_x_mp64 else .stp_x_x_mp64,
        .pre => if (is_load) .ldp_x_x_mpre64 else .stp_x_x_mpre64,
        .post => if (is_load) .ldp_x_x_mpost64 else .stp_x_x_mpost64,
        .indexed => unreachable,
    } else return error.OperandMismatch;
    return encodeInst(.init(id, &.{
        .{ .reg = rt.index },
        .{ .reg = rt2.index },
        .{ .mem = .{ .base = m.base, .offset = m.offset } },
    }), null);
}

fn isLoadStoreMnemonic(mn: []const u8) bool {
    const names = [_][]const u8{
        "ldr",  "str",  "ldrb",  "strb",  "ldrh",  "strh",  "ldrsb",  "ldrsh",  "ldrsw",
        "ldur", "stur", "ldurb", "sturb", "ldurh", "sturh", "ldursb", "ldursh", "ldursw",
        "ldar", "stlr", "ldarb", "stlrb", "ldarh", "stlrh",
    };
    for (names) |n| if (std.mem.eql(u8, mn, n)) return true;
    return false;
}

fn encodeLoadStore(mn: []const u8, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len != 2) return error.OperandMismatch;
    const rt = try parseRegister(ops[0]);
    if (rt.is_sp) return error.OperandMismatch;
    const m = try parseMemory(ops[1..], resolver);
    if (m.mode == .pre or m.mode == .post) return error.InvalidMemory;

    if (std.mem.startsWith(u8, mn, "ldar") or std.mem.startsWith(u8, mn, "stlr")) {
        if (m.mode != .offset or m.offset != 0 or m.reloc_expr != null or rt.kind != .gpr) return error.InvalidMemory;
        const id: spec.Id = if (std.mem.eql(u8, mn, "ldarb"))
            .ldarb_w_mb8
        else if (std.mem.eql(u8, mn, "stlrb"))
            .stlrb_w_mb8
        else if (std.mem.eql(u8, mn, "ldarh"))
            .ldarh_w_mb16
        else if (std.mem.eql(u8, mn, "stlrh"))
            .stlrh_w_mb16
        else if (std.mem.eql(u8, mn, "ldar"))
            (if (rt.bits == 64) .ldar_x_mb64 else .ldar_w_mb32)
        else
            (if (rt.bits == 64) .stlr_x_mb64 else .stlr_w_mb32);
        return encodeInst(.init(id, &.{ .{ .reg = rt.index }, .{ .mem = .{ .base = m.base } } }), null);
    }

    const is_unscaled_mn = std.mem.startsWith(u8, mn, "ldur") or std.mem.startsWith(u8, mn, "stur");
    const use_indexed = m.mode == .indexed;
    const access_bits: u16 = if (std.mem.endsWith(u8, mn, "b"))
        8
    else if (std.mem.endsWith(u8, mn, "h"))
        16
    else if (std.mem.endsWith(u8, mn, "sw"))
        32
    else
        rt.bits;
    const step: i64 = @divExact(@as(i64, access_bits), 8);
    const fits_scaled = m.offset >= 0 and @rem(m.offset, step) == 0 and m.offset <= 4095 * step;
    const use_unscaled = is_unscaled_mn or (!use_indexed and m.reloc_expr == null and !fits_scaled);

    const id: spec.Id = selectLoadStoreId(mn, rt, use_indexed, use_unscaled) orelse return error.OperandMismatch;
    const fixup: ?Fixup = if (m.reloc_expr) |re| .{
        .kind = if (m.reloc_mod == .got_lo12)
            .aarch64_ld64_got_lo12_nc
        else switch (access_bits) {
            8 => .aarch64_ldst8_abs_lo12_nc,
            16 => .aarch64_ldst16_abs_lo12_nc,
            32 => .aarch64_ldst32_abs_lo12_nc,
            64 => .aarch64_ldst64_abs_lo12_nc,
            128 => .aarch64_ldst128_abs_lo12_nc,
            else => return error.InvalidMemory,
        },
        .value = re,
    } else null;

    const spec_mem: spec.Mem = if (use_indexed)
        .{ .base = m.base, .index = m.index, .shift = m.shift }
    else
        .{ .base = m.base, .offset = m.offset };

    return encodeInst(.init(id, &.{ .{ .reg = rt.index }, .{ .mem = spec_mem } }), fixup);
}

fn selectLoadStoreId(mn: []const u8, rt: RegInfo, indexed: bool, unscaled: bool) ?spec.Id {
    const is_load = mn[0] == 'l';
    if (rt.kind == .fpr) {
        return switch (rt.bits) {
            32 => if (indexed) (if (is_load) .ldr_s_mi32 else .str_s_mi32) else if (unscaled) (if (is_load) .ldur_s_mu32 else .stur_s_mu32) else (if (is_load) .ldr_s_m32 else .str_s_m32),
            64 => if (indexed) (if (is_load) .ldr_d_mi64 else .str_d_mi64) else if (unscaled) (if (is_load) .ldur_d_mu64 else .stur_d_mu64) else (if (is_load) .ldr_d_m64 else .str_d_m64),
            128 => if (indexed) (if (is_load) .ldr_q_mi128 else .str_q_mi128) else if (unscaled) (if (is_load) .ldur_q_mu128 else .stur_q_mu128) else (if (is_load) .ldr_q_m128 else .str_q_m128),
            else => null,
        };
    }
    if (std.mem.eql(u8, mn, "ldrb") or std.mem.eql(u8, mn, "ldurb")) {
        return if (indexed) .ldrb_w_mi8 else if (unscaled) .ldurb_w_mu8 else .ldrb_w_m8;
    }
    if (std.mem.eql(u8, mn, "strb") or std.mem.eql(u8, mn, "sturb")) {
        return if (indexed) .strb_w_mi8 else if (unscaled) .sturb_w_mu8 else .strb_w_m8;
    }
    if (std.mem.eql(u8, mn, "ldrsb") or std.mem.eql(u8, mn, "ldursb")) {
        return if (rt.bits == 64)
            (if (indexed) .ldrsb_x_mi8 else if (unscaled) .ldursb_x_mu8 else .ldrsb_x_m8)
        else
            (if (indexed) .ldrsb_w_mi8 else if (unscaled) .ldursb_w_mu8 else .ldrsb_w_m8);
    }
    if (std.mem.eql(u8, mn, "ldrh") or std.mem.eql(u8, mn, "ldurh")) {
        return if (indexed) .ldrh_w_mi16 else if (unscaled) .ldurh_w_mu16 else .ldrh_w_m16;
    }
    if (std.mem.eql(u8, mn, "strh") or std.mem.eql(u8, mn, "sturh")) {
        return if (indexed) .strh_w_mi16 else if (unscaled) .sturh_w_mu16 else .strh_w_m16;
    }
    if (std.mem.eql(u8, mn, "ldrsh") or std.mem.eql(u8, mn, "ldursh")) {
        return if (rt.bits == 64)
            (if (indexed) .ldrsh_x_mi16 else if (unscaled) .ldursh_x_mu16 else .ldrsh_x_m16)
        else
            (if (indexed) .ldrsh_w_mi16 else if (unscaled) .ldursh_w_mu16 else .ldrsh_w_m16);
    }
    if (std.mem.eql(u8, mn, "ldrsw") or std.mem.eql(u8, mn, "ldursw")) {
        return if (indexed) .ldrsw_x_mi32 else if (unscaled) .ldursw_x_mu32 else .ldrsw_x_m32;
    }
    if (std.mem.eql(u8, mn, "ldr") or std.mem.eql(u8, mn, "ldur")) {
        return if (rt.bits == 64)
            (if (indexed) .ldr_x_mi64 else if (unscaled) .ldur_x_mu64 else .ldr_x_m64)
        else
            (if (indexed) .ldr_w_mi32 else if (unscaled) .ldur_w_mu32 else .ldr_w_m32);
    }
    if (std.mem.eql(u8, mn, "str") or std.mem.eql(u8, mn, "stur")) {
        return if (rt.bits == 64)
            (if (indexed) .str_x_mi64 else if (unscaled) .stur_x_mu64 else .str_x_m64)
        else
            (if (indexed) .str_w_mi32 else if (unscaled) .stur_w_mu32 else .str_w_m32);
    }
    return null;
}

const Lane = struct { reg: u5, element: u8, index: i64 };

fn parseLane(raw: []const u8, resolver: ?*const expr.Resolver) Error!?Lane {
    if (raw.len == 0 or std.ascii.toLower(raw[0]) != 'v') return null;
    const dot = std.mem.indexOfScalar(u8, raw, '.') orelse return error.InvalidRegister;
    const number = raw[1..dot];
    for (number) |c| if (!std.ascii.isDigit(c)) return error.InvalidRegister;
    const reg = std.fmt.parseInt(u5, number, 10) catch return error.InvalidRegister;
    if (dot + 4 >= raw.len or raw[dot + 2] != '[' or raw[raw.len - 1] != ']') return error.InvalidOperand;
    const index = try expr.evaluate(raw[dot + 3 .. raw.len - 1], resolver);
    if (!index.isConstant()) return error.InvalidOperand;
    return .{ .reg = reg, .element = std.ascii.toLower(raw[dot + 1]), .index = index.constant };
}

const Insert = struct { id: spec.Id, element: u8, gpr_bits: ?u16, range: spec.Range };

const inserts = blk: {
    @setEvalBranchQuota(1_000_000);
    var out: []const Insert = &.{};
    for (spec.entries, 0..) |e, k| {
        if (!std.mem.eql(u8, e.mnemonic, "ins")) continue;
        const lane = e.operands[1];
        const src = e.operands[2];
        out = out ++ &[_]Insert{.{
            .id = @fromBackingInt(k),
            .element = lane.field.element().?[0],
            .gpr_bits = if (src.class == spec.gpr) src.bits else null,
            .range = lane.range(),
        }};
    }
    break :blk out;
};

fn insertForm(dst: Lane, gpr_bits: ?u16) Error!Insert {
    for (inserts) |form| {
        if (dst.element != form.element or gpr_bits != form.gpr_bits) continue;
        if (!form.range.contains(dst.index)) return error.ImmediateOutOfRange;
        return form;
    }
    return error.OperandMismatch;
}

fn encodeInsert(dst: Lane, raw: []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (try parseLane(raw, resolver)) |src| {
        if (src.element != dst.element) return error.OperandMismatch;
        const form = try insertForm(dst, null);
        if (!form.range.contains(src.index)) return error.ImmediateOutOfRange;
        return encodeInst(.init(form.id, &.{ .{ .reg = dst.reg }, .{ .imm = dst.index }, .{ .reg = src.reg }, .{ .imm = src.index } }), null);
    }
    const src = try parseRegister(raw);
    if (src.kind != .gpr or src.is_sp) return error.OperandMismatch;
    const form = try insertForm(dst, src.bits);
    return encodeInst(.init(form.id, &.{ .{ .reg = dst.reg }, .{ .imm = dst.index }, .{ .reg = src.index } }), null);
}

fn encodeMov(dst_raw: []const u8, src_raw: []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    const rd = try parseRegister(dst_raw);
    if (rd.kind != .gpr) return error.OperandMismatch;

    if (tryParseRegister(src_raw)) |rn| {
        if (rn.kind != .gpr or rn.bits != rd.bits) return error.OperandMismatch;
        if (rd.is_sp or rn.is_sp) {
            const id: spec.Id = if (rd.bits == 64) .add_xsp_xsp_imm12_sh else .add_wsp_wsp_imm12_sh;
            return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .imm = 0 }, .{ .imm = 0 } }), null);
        }
        const id: spec.Id = if (rd.bits == 64) .orr_x_x_x_shift_imm6 else .orr_w_w_w_shift_imm5;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = 31 }, .{ .reg = rn.index }, .{ .imm = 0 }, .{ .imm = 0 } }), null);
    }

    if (rd.is_sp) return error.OperandMismatch;
    const iv = try parseImmValue(src_raw, resolver);
    if (!iv.value.isConstant()) return error.InvalidOperand;
    const raw_u64: u64 = @bitCast(iv.value.constant);
    const val_u64: u64 = if (rd.bits == 32) @as(u32, @truncate(raw_u64)) else raw_u64;
    const chunks: usize = if (rd.bits == 64) 4 else 2;

    var hw: usize = 0;
    while (hw < chunks) : (hw += 1) {
        const shift: u6 = @intCast(hw * 16);
        const part = (val_u64 >> shift) & 0xffff;
        if ((part << shift) == val_u64) {
            const id: spec.Id = if (rd.bits == 64) .movz_x_imm16_hw else .movz_w_imm16_hw;
            return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .imm = @intCast(part) }, .{ .imm = @intCast(hw) } }), null);
        }
    }
    const inv_u64: u64 = if (rd.bits == 32) @as(u32, @truncate(~val_u64)) else ~val_u64;
    hw = 0;
    while (hw < chunks) : (hw += 1) {
        const shift: u6 = @intCast(hw * 16);
        const part = (inv_u64 >> shift) & 0xffff;
        if ((part << shift) == inv_u64) {
            const id: spec.Id = if (rd.bits == 64) .movn_x_imm16_hw else .movn_w_imm16_hw;
            return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .imm = @intCast(part) }, .{ .imm = @intCast(hw) } }), null);
        }
    }
    const mask_val: i64 = if (rd.bits == 32) @intCast(val_u64) else @bitCast(val_u64);
    const orr_id: spec.Id = if (rd.bits == 64) .orr_xsp_x_bimm64 else .orr_wsp_w_bimm32;
    return encodeInst(.init(orr_id, &.{ .{ .reg = rd.index }, .{ .reg = 31 }, .{ .imm = mask_val } }), null);
}

fn encodeMoveWide(mn: []const u8, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len < 2 or ops.len > 3) return error.OperandMismatch;
    const rd = try parseRegister(ops[0]);
    if (rd.kind != .gpr or rd.is_sp) return error.OperandMismatch;
    const iv = try parseImmValue(ops[1], resolver);
    if (!iv.value.isConstant()) return error.InvalidOperand;
    var hw: i64 = 0;
    if (ops.len == 3) {
        const sh = try parseShiftModifier(ops[2], resolver);
        if (sh.kind != 0 or @rem(sh.amount, 16) != 0) return error.InvalidOperand;
        hw = @divExact(sh.amount, 16);
    }
    const id: spec.Id = if (std.mem.eql(u8, mn, "movz"))
        (if (rd.bits == 64) .movz_x_imm16_hw else .movz_w_imm16_hw)
    else if (std.mem.eql(u8, mn, "movn"))
        (if (rd.bits == 64) .movn_x_imm16_hw else .movn_w_imm16_hw)
    else
        (if (rd.bits == 64) .movk_x_imm16_hw else .movk_w_imm16_hw);
    return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .imm = iv.value.constant }, .{ .imm = hw } }), null);
}

fn encodeAddSub(mn: []const u8, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len < 3 or ops.len > 4) return error.OperandMismatch;
    const rd = try parseRegister(ops[0]);
    const rn = try parseRegister(ops[1]);
    if (rd.kind != .gpr or rn.kind != .gpr or rd.bits != rn.bits) return error.OperandMismatch;

    const is_sub = mn[0] == 's';
    const sets_flags = mn.len == 4;

    if (tryParseRegister(ops[2])) |rm| {
        if (rm.kind != .gpr or rm.bits != rd.bits or rm.is_sp) return error.OperandMismatch;
        var sh: ShiftOp = .{ .kind = 0, .amount = 0 };
        if (ops.len == 4) sh = try parseShiftModifier(ops[3], resolver);
        if (sh.is_uxtx or rd.is_sp or rn.is_sp) {
            if (rd.bits != 64 or sets_flags) return error.OperandMismatch;
            const id: spec.Id = if (is_sub) .sub_xsp_xsp_x_imm3_uxtx else .add_xsp_xsp_x_imm3_uxtx;
            return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .reg = rm.index }, .{ .imm = sh.amount } }), null);
        }
        const id: spec.Id = if (rd.bits == 64)
            (if (is_sub) (if (sets_flags) .subs_x_x_x_shift_imm6 else .sub_x_x_x_shift_imm6) else (if (sets_flags) .adds_x_x_x_shift_imm6 else .add_x_x_x_shift_imm6))
        else
            (if (is_sub) (if (sets_flags) .subs_w_w_w_shift_imm5 else .sub_w_w_w_shift_imm5) else (if (sets_flags) .adds_w_w_w_shift_imm5 else .add_w_w_w_shift_imm5));
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .reg = rm.index }, .{ .imm = sh.kind }, .{ .imm = sh.amount } }), null);
    }

    const iv = try parseImmValue(ops[2], resolver);
    var sh_bit: i64 = 0;
    if (ops.len == 4) {
        const sh = try parseShiftModifier(ops[3], resolver);
        if (sh.kind != 0 or (sh.amount != 0 and sh.amount != 12)) return error.InvalidOperand;
        sh_bit = if (sh.amount == 12) 1 else 0;
    }

    const id: spec.Id = if (rd.bits == 64)
        (if (is_sub) (if (sets_flags) .subs_x_xsp_imm12_sh else .sub_xsp_xsp_imm12_sh) else (if (sets_flags) .adds_x_xsp_imm12_sh else .add_xsp_xsp_imm12_sh))
    else
        (if (is_sub) (if (sets_flags) .subs_w_wsp_imm12_sh else .sub_wsp_wsp_imm12_sh) else (if (sets_flags) .adds_w_wsp_imm12_sh else .add_wsp_wsp_imm12_sh));

    if (!iv.value.isConstant()) {
        if (iv.reloc_mod != .lo12 and iv.reloc_mod != .got_lo12) return error.InvalidOperand;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .imm = 0 }, .{ .imm = 0 } }), .{
            .kind = .aarch64_add_abs_lo12_nc,
            .value = iv.value,
        });
    }

    var imm12 = iv.value.constant;
    if (sh_bit == 0 and imm12 >= 4096 and (imm12 & 0xfff) == 0 and (imm12 >> 12) <= 4095) {
        imm12 = imm12 >> 12;
        sh_bit = 1;
    }
    return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .imm = imm12 }, .{ .imm = sh_bit } }), null);
}

fn encodeLogical(mn: []const u8, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len < 3 or ops.len > 4) return error.OperandMismatch;
    const rd = try parseRegister(ops[0]);
    const rn = try parseRegister(ops[1]);
    if (rd.kind != .gpr or rn.kind != .gpr or rd.bits != rn.bits or rn.is_sp) return error.OperandMismatch;

    if (tryParseRegister(ops[2])) |rm| {
        if (rm.kind != .gpr or rm.bits != rd.bits or rd.is_sp or rm.is_sp) return error.OperandMismatch;
        var sh: ShiftOp = .{ .kind = 0, .amount = 0 };
        if (ops.len == 4) sh = try parseShiftModifier(ops[3], resolver);
        const id: spec.Id = if (std.mem.eql(u8, mn, "and"))
            (if (rd.bits == 64) .and_x_x_x_shift_imm6 else .and_w_w_w_shift_imm5)
        else if (std.mem.eql(u8, mn, "bic"))
            (if (rd.bits == 64) .bic_x_x_x_shift_imm6 else .bic_w_w_w_shift_imm5)
        else if (std.mem.eql(u8, mn, "orr"))
            (if (rd.bits == 64) .orr_x_x_x_shift_imm6 else .orr_w_w_w_shift_imm5)
        else if (std.mem.eql(u8, mn, "orn"))
            (if (rd.bits == 64) .orn_x_x_x_shift_imm6 else .orn_w_w_w_shift_imm5)
        else if (std.mem.eql(u8, mn, "eor"))
            (if (rd.bits == 64) .eor_x_x_x_shift_imm6 else .eor_w_w_w_shift_imm5)
        else if (std.mem.eql(u8, mn, "eon"))
            (if (rd.bits == 64) .eon_x_x_x_shift_imm6 else .eon_w_w_w_shift_imm5)
        else if (std.mem.eql(u8, mn, "ands"))
            (if (rd.bits == 64) .ands_x_x_x_shift_imm6 else .ands_w_w_w_shift_imm5)
        else
            (if (rd.bits == 64) .bics_x_x_x_shift_imm6 else .bics_w_w_w_shift_imm5);
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .reg = rm.index }, .{ .imm = sh.kind }, .{ .imm = sh.amount } }), null);
    }

    if (ops.len != 3) return error.OperandMismatch;
    const iv = try parseImmValue(ops[2], resolver);
    if (!iv.value.isConstant()) return error.InvalidOperand;
    const imm_v: i64 = if (rd.bits == 32) @as(u32, @truncate(@as(u64, @bitCast(iv.value.constant)))) else iv.value.constant;
    const id: spec.Id = if (std.mem.eql(u8, mn, "and"))
        (if (rd.bits == 64) .and_xsp_x_bimm64 else .and_wsp_w_bimm32)
    else if (std.mem.eql(u8, mn, "orr"))
        (if (rd.bits == 64) .orr_xsp_x_bimm64 else .orr_wsp_w_bimm32)
    else if (std.mem.eql(u8, mn, "eor"))
        (if (rd.bits == 64) .eor_xsp_x_bimm64 else .eor_wsp_w_bimm32)
    else if (std.mem.eql(u8, mn, "ands"))
        (if (rd.bits == 64) .ands_x_x_bimm64 else .ands_w_w_bimm32)
    else
        return error.OperandMismatch;
    return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .imm = imm_v } }), null);
}

fn encodeShiftDiv(mn: []const u8, ops: []const []const u8, resolver: ?*const expr.Resolver) Error!Encoded {
    if (ops.len != 3) return error.OperandMismatch;
    const rd = try parseRegister(ops[0]);
    const rn = try parseRegister(ops[1]);
    if (rd.kind != .gpr or rn.kind != .gpr or rd.bits != rn.bits) return error.OperandMismatch;

    if (tryParseRegister(ops[2])) |rm| {
        if (rm.kind != .gpr or rm.bits != rd.bits) return error.OperandMismatch;
        const id: spec.Id = if (std.mem.eql(u8, mn, "lsl") or std.mem.eql(u8, mn, "lslv"))
            (if (rd.bits == 64) .lslv_x_x_x else .lslv_w_w_w)
        else if (std.mem.eql(u8, mn, "lsr") or std.mem.eql(u8, mn, "lsrv"))
            (if (rd.bits == 64) .lsrv_x_x_x else .lsrv_w_w_w)
        else if (std.mem.eql(u8, mn, "asr") or std.mem.eql(u8, mn, "asrv"))
            (if (rd.bits == 64) .asrv_x_x_x else .asrv_w_w_w)
        else if (std.mem.eql(u8, mn, "ror") or std.mem.eql(u8, mn, "rorv"))
            (if (rd.bits == 64) .rorv_x_x_x else .rorv_w_w_w)
        else if (std.mem.eql(u8, mn, "udiv"))
            (if (rd.bits == 64) .udiv_x_x_x else .udiv_w_w_w)
        else
            (if (rd.bits == 64) .sdiv_x_x_x else .sdiv_w_w_w);
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .reg = rm.index } }), null);
    }

    const iv = try parseImmValue(ops[2], resolver);
    if (!iv.value.isConstant()) return error.InvalidOperand;
    const amt = iv.value.constant;
    const width: i64 = @intCast(rd.bits);
    if (amt < 0 or amt >= width) return error.ImmediateOutOfRange;

    if (std.mem.eql(u8, mn, "lsl")) {
        const immr = @mod(-amt, width);
        const imms = width - 1 - amt;
        const id: spec.Id = if (rd.bits == 64) .ubfm_x_x_imm6_imm6 else .ubfm_w_w_imm5_imm5;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .imm = immr }, .{ .imm = imms } }), null);
    }
    if (std.mem.eql(u8, mn, "lsr")) {
        const id: spec.Id = if (rd.bits == 64) .ubfm_x_x_imm6_imm6 else .ubfm_w_w_imm5_imm5;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .imm = amt }, .{ .imm = width - 1 } }), null);
    }
    if (std.mem.eql(u8, mn, "asr")) {
        const id: spec.Id = if (rd.bits == 64) .sbfm_x_x_imm6_imm6 else .sbfm_w_w_imm5_imm5;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .imm = amt }, .{ .imm = width - 1 } }), null);
    }
    if (std.mem.eql(u8, mn, "ror")) {
        const id: spec.Id = if (rd.bits == 64) .extr_x_x_x_imm6 else .extr_w_w_w_imm5;
        return encodeInst(.init(id, &.{ .{ .reg = rd.index }, .{ .reg = rn.index }, .{ .reg = rn.index }, .{ .imm = amt } }), null);
    }
    return error.OperandMismatch;
}

fn encodeFp(mn: []const u8, ops: []const []const u8) ?Error!Encoded {
    if (std.mem.eql(u8, mn, "fmov")) {
        if (ops.len != 2) return error.OperandMismatch;
        const a = parseRegister(ops[0]) catch return error.InvalidRegister;
        const b = parseRegister(ops[1]) catch return error.InvalidRegister;
        if (a.kind == .fpr and b.kind == .fpr and a.bits == b.bits) {
            return encodeInst(.init(if (a.bits == 64) .fmov_d_d else .fmov_s_s, &.{ .{ .reg = a.index }, .{ .reg = b.index } }), null);
        }
        if (a.kind == .fpr and b.kind == .gpr and a.bits == b.bits) {
            return encodeInst(.init(if (a.bits == 64) .fmov_d_x else .fmov_s_w, &.{ .{ .reg = a.index }, .{ .reg = b.index } }), null);
        }
        if (a.kind == .gpr and b.kind == .fpr and a.bits == b.bits) {
            return encodeInst(.init(if (a.bits == 64) .fmov_x_d else .fmov_w_s, &.{ .{ .reg = a.index }, .{ .reg = b.index } }), null);
        }
        return error.OperandMismatch;
    }
    if (std.mem.eql(u8, mn, "fadd") or std.mem.eql(u8, mn, "fsub") or std.mem.eql(u8, mn, "fmul") or std.mem.eql(u8, mn, "fdiv")) {
        if (ops.len != 3) return error.OperandMismatch;
        const d = parseRegister(ops[0]) catch return error.InvalidRegister;
        const n = parseRegister(ops[1]) catch return error.InvalidRegister;
        const m = parseRegister(ops[2]) catch return error.InvalidRegister;
        if (d.kind != .fpr or n.kind != .fpr or m.kind != .fpr or d.bits != n.bits or d.bits != m.bits) return error.OperandMismatch;
        const id: spec.Id = if (std.mem.eql(u8, mn, "fadd"))
            (if (d.bits == 64) .fadd_d_d_d else .fadd_s_s_s)
        else if (std.mem.eql(u8, mn, "fsub"))
            (if (d.bits == 64) .fsub_d_d_d else .fsub_s_s_s)
        else if (std.mem.eql(u8, mn, "fmul"))
            (if (d.bits == 64) .fmul_d_d_d else .fmul_s_s_s)
        else
            (if (d.bits == 64) .fdiv_d_d_d else .fdiv_s_s_s);
        return encodeInst(.init(id, &.{ .{ .reg = d.index }, .{ .reg = n.index }, .{ .reg = m.index } }), null);
    }
    if (std.mem.eql(u8, mn, "fcmp")) {
        if (ops.len != 2) return error.OperandMismatch;
        const n = parseRegister(ops[0]) catch return error.InvalidRegister;
        const m = parseRegister(ops[1]) catch return error.InvalidRegister;
        if (n.kind != .fpr or m.kind != .fpr or n.bits != m.bits) return error.OperandMismatch;
        return encodeInst(.init(if (n.bits == 64) .fcmp_d_d else .fcmp_s_s, &.{ .{ .reg = n.index }, .{ .reg = m.index } }), null);
    }
    return null;
}
