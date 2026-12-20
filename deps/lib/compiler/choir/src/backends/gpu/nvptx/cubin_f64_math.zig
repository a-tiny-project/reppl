const std = @import("std");
const isa = @import("isa");
const sass = isa.sass;
const abi = @import("gpu_abi");
const exp_ptx = @import("exp.zig");
const exp_data = @import("exp_data.zig");
const log_ptx = @import("log.zig");
const log_data = @import("log_data.zig");

const Allocator = std.mem.Allocator;

pub const exp_constants: []const u64 = &exp_data.constants;
pub const log_constants: []const u64 = &log_data.constants;

const max_v64 = 128;
const max_v32 = 4;
const max_preds = 4;
const max_labels = 64;
const pred_tmp0: sass.Pred = 4;
const pred_tmp1: sass.Pred = 5;
const pred_cc: sass.Pred = 6;

const Reg64 = union(enum) {
    input,
    output,
    scratch: u7,
};

const Operand = union(enum) {
    reg64: Reg64,
    reg32: u3,
    pred: sass.Pred,
    imm: u64,
    symbol,
    mem: struct {
        base: Reg64,
        offset: u32,
    },
    label: u8,
};

const OpKind = enum {
    bra,
    mov_b64,
    mov_f64,
    mov_u64,
    mov_s64,
    ld_const_f64,
    ld_const_u64,
    add_u64,
    add_s64,
    sub_u64,
    sub_s64,
    add_cc_u64,
    addc_cc_u64,
    addc_u64,
    sub_cc_u64,
    subc_u64,
    neg_s64,
    mul_lo_u64,
    mul_hi_u64,
    and_b64,
    or_b64,
    xor_b64,
    shl_b64,
    shr_b64,
    shr_u64,
    shr_s64,
    add_u32,
    sub_u32,
    shl_b32,
    and_b32,
    clz_b64,
    cvt_u32_u64,
    cvt_u64_u32,
    cvt_rn_f64_s64,
    cvt_rni_f64_f64,
    cvt_rzi_s64_f64,
    add_rn_f64,
    sub_rn_f64,
    mul_rn_f64,
    fma_rn_f64,
    neg_f64,
    and_pred,
    or_pred,
    selp_u32,
    selp_b64,
    selp_f64,
    setp_u64,
    setp_s64,
    setp_u32,
    setp_f64,
};

const ParsedInst = struct {
    guard: sass.Guard = sass.Guard.always,
    op: OpKind,
    int_cmp: sass.IntCmp = .eq,
    double_cmp: sass.DoubleCmp = .eq,
    ops: [4]Operand = undefined,
    op_count: u8 = 0,
};

const Storage64 = union(enum) {
    reg: sass.Reg,
    spill: u32,
};

const Program = struct {
    insts: std.ArrayListUnmanaged(ParsedInst) = .empty,
    label_pos: [max_labels]?usize = @splat(null),
    label_count: usize,
    v64_count: usize,
    v32_count: usize,
    fd_count: usize,

    fn deinit(self: *Program, allocator: Allocator) void {
        self.insts.deinit(allocator);
    }
};

pub fn emitExp(emitter: anytype, input_reg: sass.Reg, output_reg: sass.Reg, table_offset: u32) abi.Error!void {
    var writer: std.Io.Writer.Allocating = .init(emitter.allocator);
    defer writer.deinit();
    var scratch: exp_ptx.Scratch = undefined;
    for (&scratch.fd, 0..) |*id, i| id.* = @intCast(i + 2);
    for (&scratch.rd, 0..) |*id, i| id.* = @intCast(i);
    for (&scratch.r, 0..) |*id, i| id.* = @intCast(i);
    for (&scratch.p, 0..) |*id, i| id.* = @intCast(i);
    var labels: exp_ptx.Labels = undefined;
    for (&labels, 0..) |*id, i| id.* = @intCast(i);
    exp_ptx.emitExp(&writer.writer, "CONST_TBL", 0, 1, scratch, labels) catch return error.OutOfMemory;
    try lowerProgram(
        emitter,
        writer.written(),
        "L_exp_",
        exp_ptx.label_count,
        exp_ptx.scratch_f64_count,
        exp_ptx.scratch_u64_count,
        exp_ptx.scratch_u32_count,
        input_reg,
        output_reg,
        table_offset,
    );
}

pub fn emitLog(emitter: anytype, input_reg: sass.Reg, output_reg: sass.Reg, table_offset: u32) abi.Error!void {
    var writer: std.Io.Writer.Allocating = .init(emitter.allocator);
    defer writer.deinit();
    var scratch: log_ptx.Scratch = undefined;
    for (&scratch.fd, 0..) |*id, i| id.* = @intCast(i + 2);
    for (&scratch.rd, 0..) |*id, i| id.* = @intCast(i);
    for (&scratch.r, 0..) |*id, i| id.* = @intCast(i);
    for (&scratch.p, 0..) |*id, i| id.* = @intCast(i);
    var labels: log_ptx.Labels = undefined;
    for (&labels, 0..) |*id, i| id.* = @intCast(i);
    log_ptx.emitLog(&writer.writer, "CONST_TBL", 0, 1, scratch, labels) catch return error.OutOfMemory;
    try lowerProgram(
        emitter,
        writer.written(),
        "L_log_",
        log_ptx.label_count,
        log_ptx.scratch_f64_count,
        log_ptx.scratch_u64_count,
        log_ptx.scratch_u32_count,
        input_reg,
        output_reg,
        table_offset,
    );
}

fn lowerProgram(
    emitter: anytype,
    text: []const u8,
    label_prefix: []const u8,
    label_count: usize,
    fd_count: usize,
    rd_count: usize,
    r_count: usize,
    input_reg: sass.Reg,
    output_reg: sass.Reg,
    table_offset: u32,
) abi.Error!void {
    const allocator = emitter.allocator;
    var prog = try parseProgram(allocator, text, label_prefix, label_count, fd_count, rd_count, r_count);
    defer prog.deinit(allocator);

    var colors: [max_v64]u8 = @splat(0);
    const color_count = try colorVirtuals(allocator, &prog, &colors);

    const tmp_a = try emitter.alloc2();
    defer emitter.regs.free2(tmp_a);
    const tmp_b = try emitter.alloc2();
    defer emitter.regs.free2(tmp_b);
    const tmp_c = try emitter.alloc2();
    defer emitter.regs.free2(tmp_c);
    const tmp_d = try emitter.alloc2();
    defer emitter.regs.free2(tmp_d);
    const tmp_r0 = try emitter.alloc1();
    defer emitter.regs.free1(tmp_r0);
    const tmp_r1 = try emitter.alloc1();
    defer emitter.regs.free1(tmp_r1);

    var phys_r: [max_v32]sass.Reg = @splat(sass.rz);
    var allocated_r: usize = 0;
    defer for (0..allocated_r) |i| emitter.regs.free1(phys_r[i]);
    for (0..r_count) |i| {
        phys_r[i] = try emitter.alloc1();
        allocated_r = i + 1;
    }

    var color_storage: [max_v64]Storage64 = undefined;
    var allocated_colors: usize = 0;
    defer for (0..allocated_colors) |i| {
        switch (color_storage[i]) {
            .reg => |r| emitter.regs.free2(r),
            .spill => {},
        }
    };
    for (0..color_count) |c| {
        if (try emitter.tryAlloc2()) |r| {
            color_storage[c] = .{ .reg = r };
        } else {
            const slot = try emitter.allocFrameSlot(8, 8);
            color_storage[c] = .{ .spill = slot };
        }
        allocated_colors = c + 1;
    }

    var sass_labels: [max_labels]u32 = @splat(0);
    for (0..label_count) |i| {
        sass_labels[i] = emitter.freshLabel();
    }

    var labels_at: std.AutoHashMapUnmanaged(usize, [4]u8) = .{};
    defer labels_at.deinit(allocator);
    var label_counts_at: std.AutoHashMapUnmanaged(usize, u8) = .{};
    defer label_counts_at.deinit(allocator);
    for (0..label_count) |i| {
        const pos = prog.label_pos[i] orelse return error.InvalidArtifact;
        const entry = try labels_at.getOrPut(allocator, pos);
        const cnt_entry = try label_counts_at.getOrPut(allocator, pos);
        if (!entry.found_existing) {
            entry.value_ptr.* = @splat(0);
            cnt_entry.value_ptr.* = 0;
        }
        entry.value_ptr.*[cnt_entry.value_ptr.*] = @intCast(i);
        cnt_entry.value_ptr.* += 1;
    }

    const ctx = LowerCtx(@TypeOf(emitter)){
        .emitter = emitter,
        .input_reg = input_reg,
        .output_reg = output_reg,
        .table_offset = table_offset,
        .colors = colors,
        .color_storage = color_storage,
        .phys_r = phys_r,
        .sass_labels = sass_labels,
        .tmp_a = tmp_a,
        .tmp_b = tmp_b,
        .tmp_c = tmp_c,
        .tmp_d = tmp_d,
        .tmp_r0 = tmp_r0,
        .tmp_r1 = tmp_r1,
    };

    for (prog.insts.items, 0..) |inst, idx| {
        if (label_counts_at.get(idx)) |cnt| {
            const ids = labels_at.get(idx).?;
            for (ids[0..cnt]) |lid| {
                try emitter.pushLabel(sass_labels[lid]);
            }
        }
        try ctx.emitInst(inst);
    }
    if (label_counts_at.get(prog.insts.items.len)) |cnt| {
        const ids = labels_at.get(prog.insts.items.len).?;
        for (ids[0..cnt]) |lid| {
            try emitter.pushLabel(sass_labels[lid]);
        }
    }
}

fn parseProgram(
    allocator: Allocator,
    text: []const u8,
    label_prefix: []const u8,
    label_count: usize,
    fd_count: usize,
    rd_count: usize,
    r_count: usize,
) abi.Error!Program {
    var prog: Program = .{
        .label_count = label_count,
        .v64_count = fd_count + rd_count,
        .v32_count = r_count,
        .fd_count = fd_count,
    };
    errdefer prog.deinit(allocator);

    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |raw| {
        const line = std.mem.trim(u8, raw, " \t\r");
        if (line.len == 0) continue;
        if (std.mem.endsWith(u8, line, ":")) {
            const lid = try parseLabel(line[0 .. line.len - 1], label_prefix, label_count);
            prog.label_pos[lid] = prog.insts.items.len;
            continue;
        }
        const trimmed = std.mem.trimEnd(u8, line, ";");
        const inst = try parseInst(trimmed, label_prefix, label_count, fd_count, rd_count, r_count);
        try prog.insts.append(allocator, inst);
    }
    return prog;
}

fn parseLabel(token: []const u8, prefix: []const u8, label_count: usize) abi.Error!u8 {
    if (!std.mem.startsWith(u8, token, prefix)) return error.InvalidArtifact;
    const id = std.fmt.parseInt(usize, token[prefix.len..], 10) catch return error.InvalidArtifact;
    if (id >= label_count) return error.InvalidArtifact;
    return @intCast(id);
}

fn parseReg64(token: []const u8, fd_count: usize, rd_count: usize) abi.Error!Reg64 {
    if (std.mem.startsWith(u8, token, "%fd")) {
        const n = std.fmt.parseInt(usize, token[3..], 10) catch return error.InvalidArtifact;
        if (n == 0) return .input;
        if (n == 1) return .output;
        if (n < 2 or n - 2 >= fd_count) return error.InvalidArtifact;
        return .{ .scratch = @intCast(n - 2) };
    }
    if (std.mem.startsWith(u8, token, "%rd")) {
        const n = std.fmt.parseInt(usize, token[3..], 10) catch return error.InvalidArtifact;
        if (n >= rd_count) return error.InvalidArtifact;
        return .{ .scratch = @intCast(fd_count + n) };
    }
    return error.InvalidArtifact;
}

fn parsePred(token: []const u8) abi.Error!sass.Pred {
    if (!std.mem.startsWith(u8, token, "%p")) return error.InvalidArtifact;
    const n = std.fmt.parseInt(usize, token[2..], 10) catch return error.InvalidArtifact;
    if (n >= max_preds) return error.InvalidArtifact;
    return @intCast(n);
}

fn parseImm64(token: []const u8) abi.Error!u64 {
    if (std.mem.startsWith(u8, token, "0d") or std.mem.startsWith(u8, token, "0D") or
        std.mem.startsWith(u8, token, "0x") or std.mem.startsWith(u8, token, "0X"))
    {
        return std.fmt.parseInt(u64, token[2..], 16) catch return error.InvalidArtifact;
    }
    if (token.len > 0 and token[0] == '-') {
        const signed = std.fmt.parseInt(i64, token, 10) catch return error.InvalidArtifact;
        return @bitCast(signed);
    }
    return std.fmt.parseInt(u64, token, 10) catch return error.InvalidArtifact;
}

fn parseOperand(
    raw: []const u8,
    label_prefix: []const u8,
    label_count: usize,
    fd_count: usize,
    rd_count: usize,
    r_count: usize,
) abi.Error!Operand {
    const token = std.mem.trim(u8, raw, " \t");
    if (token.len == 0) return error.InvalidArtifact;
    if (token[0] == '[') {
        if (token[token.len - 1] != ']') return error.InvalidArtifact;
        const inner = token[1 .. token.len - 1];
        if (std.mem.indexOfScalar(u8, inner, '+')) |plus| {
            const base = try parseReg64(inner[0..plus], fd_count, rd_count);
            const off = std.fmt.parseInt(u32, inner[plus + 1 ..], 10) catch return error.InvalidArtifact;
            return .{ .mem = .{ .base = base, .offset = off } };
        }
        return .{ .mem = .{ .base = try parseReg64(inner, fd_count, rd_count), .offset = 0 } };
    }
    if (std.mem.startsWith(u8, token, "%fd") or std.mem.startsWith(u8, token, "%rd")) {
        return .{ .reg64 = try parseReg64(token, fd_count, rd_count) };
    }
    if (std.mem.startsWith(u8, token, "%r")) {
        const n = std.fmt.parseInt(usize, token[2..], 10) catch return error.InvalidArtifact;
        if (n >= r_count) return error.InvalidArtifact;
        return .{ .reg32 = @intCast(n) };
    }
    if (std.mem.startsWith(u8, token, "%p")) {
        return .{ .pred = try parsePred(token) };
    }
    if (std.mem.eql(u8, token, "CONST_TBL")) {
        return .symbol;
    }
    if (std.mem.startsWith(u8, token, label_prefix)) {
        return .{ .label = try parseLabel(token, label_prefix, label_count) };
    }
    return .{ .imm = try parseImm64(token) };
}

fn parseIntCmp(name: []const u8) abi.Error!sass.IntCmp {
    if (std.mem.eql(u8, name, "eq")) return .eq;
    if (std.mem.eql(u8, name, "ne")) return .ne;
    if (std.mem.eql(u8, name, "lt")) return .lt;
    if (std.mem.eql(u8, name, "le")) return .le;
    if (std.mem.eql(u8, name, "gt")) return .gt;
    if (std.mem.eql(u8, name, "ge")) return .ge;
    return error.InvalidArtifact;
}

fn parseDoubleCmp(name: []const u8) abi.Error!sass.DoubleCmp {
    if (std.mem.eql(u8, name, "eq")) return .eq;
    if (std.mem.eql(u8, name, "ne")) return .ne;
    if (std.mem.eql(u8, name, "lt")) return .lt;
    if (std.mem.eql(u8, name, "le")) return .le;
    if (std.mem.eql(u8, name, "gt")) return .gt;
    if (std.mem.eql(u8, name, "ge")) return .ge;
    return error.InvalidArtifact;
}

fn parseInst(
    line: []const u8,
    label_prefix: []const u8,
    label_count: usize,
    fd_count: usize,
    rd_count: usize,
    r_count: usize,
) abi.Error!ParsedInst {
    var rest = std.mem.trim(u8, line, " \t");
    var guard = sass.Guard.always;
    if (rest.len > 0 and rest[0] == '@') {
        const sp = std.mem.indexOfAny(u8, rest, " \t") orelse return error.InvalidArtifact;
        const pred_tok = rest[1..sp];
        if (pred_tok.len > 0 and pred_tok[0] == '!') {
            guard = sass.Guard.ifFalse(try parsePred(pred_tok[1..]));
        } else {
            guard = sass.Guard.ifTrue(try parsePred(pred_tok));
        }
        rest = std.mem.trimStart(u8, rest[sp + 1 ..], " \t");
    }

    const op_end = std.mem.indexOfAny(u8, rest, " \t") orelse return error.InvalidArtifact;
    const opcode = rest[0..op_end];
    const args_str = std.mem.trimStart(u8, rest[op_end + 1 ..], " \t");

    var inst: ParsedInst = .{
        .guard = guard,
        .op = undefined,
    };

    if (std.mem.startsWith(u8, opcode, "setp.")) {
        var parts = std.mem.splitScalar(u8, opcode[5..], '.');
        const cmp_name = parts.next() orelse return error.InvalidArtifact;
        const ty_name = parts.next() orelse return error.InvalidArtifact;
        if (parts.next() != null) return error.InvalidArtifact;
        if (std.mem.eql(u8, ty_name, "u64")) {
            inst.op = .setp_u64;
            inst.int_cmp = try parseIntCmp(cmp_name);
        } else if (std.mem.eql(u8, ty_name, "s64")) {
            inst.op = .setp_s64;
            inst.int_cmp = try parseIntCmp(cmp_name);
        } else if (std.mem.eql(u8, ty_name, "u32")) {
            inst.op = .setp_u32;
            inst.int_cmp = try parseIntCmp(cmp_name);
        } else if (std.mem.eql(u8, ty_name, "f64")) {
            inst.op = .setp_f64;
            inst.double_cmp = try parseDoubleCmp(cmp_name);
        } else {
            return error.InvalidArtifact;
        }
    } else {
        inst.op = parseOpKind(opcode) orelse return error.InvalidArtifact;
    }

    var args = std.mem.splitScalar(u8, args_str, ',');
    while (args.next()) |arg| {
        if (inst.op_count >= 4) return error.InvalidArtifact;
        inst.ops[inst.op_count] = try parseOperand(arg, label_prefix, label_count, fd_count, rd_count, r_count);
        inst.op_count += 1;
    }
    return inst;
}

fn parseOpKind(opcode: []const u8) ?OpKind {
    const map = std.StaticStringMap(OpKind).initComptime(.{
        .{ "bra", .bra },
        .{ "mov.b64", .mov_b64 },
        .{ "mov.f64", .mov_f64 },
        .{ "mov.u64", .mov_u64 },
        .{ "mov.s64", .mov_s64 },
        .{ "ld.const.f64", .ld_const_f64 },
        .{ "ld.const.u64", .ld_const_u64 },
        .{ "add.u64", .add_u64 },
        .{ "add.s64", .add_s64 },
        .{ "sub.u64", .sub_u64 },
        .{ "sub.s64", .sub_s64 },
        .{ "add.cc.u64", .add_cc_u64 },
        .{ "addc.cc.u64", .addc_cc_u64 },
        .{ "addc.u64", .addc_u64 },
        .{ "sub.cc.u64", .sub_cc_u64 },
        .{ "subc.u64", .subc_u64 },
        .{ "neg.s64", .neg_s64 },
        .{ "mul.lo.u64", .mul_lo_u64 },
        .{ "mul.hi.u64", .mul_hi_u64 },
        .{ "and.b64", .and_b64 },
        .{ "or.b64", .or_b64 },
        .{ "xor.b64", .xor_b64 },
        .{ "shl.b64", .shl_b64 },
        .{ "shr.b64", .shr_b64 },
        .{ "shr.u64", .shr_u64 },
        .{ "shr.s64", .shr_s64 },
        .{ "add.u32", .add_u32 },
        .{ "sub.u32", .sub_u32 },
        .{ "shl.b32", .shl_b32 },
        .{ "and.b32", .and_b32 },
        .{ "clz.b64", .clz_b64 },
        .{ "cvt.u32.u64", .cvt_u32_u64 },
        .{ "cvt.u64.u32", .cvt_u64_u32 },
        .{ "cvt.rn.f64.s64", .cvt_rn_f64_s64 },
        .{ "cvt.rni.f64.f64", .cvt_rni_f64_f64 },
        .{ "cvt.rzi.s64.f64", .cvt_rzi_s64_f64 },
        .{ "add.rn.f64", .add_rn_f64 },
        .{ "sub.rn.f64", .sub_rn_f64 },
        .{ "mul.rn.f64", .mul_rn_f64 },
        .{ "fma.rn.f64", .fma_rn_f64 },
        .{ "neg.f64", .neg_f64 },
        .{ "and.pred", .and_pred },
        .{ "or.pred", .or_pred },
        .{ "selp.u32", .selp_u32 },
        .{ "selp.b64", .selp_b64 },
        .{ "selp.f64", .selp_f64 },
    });
    return map.get(opcode);
}

fn reg64Bit(r: Reg64) u128 {
    return switch (r) {
        .input, .output => 0,
        .scratch => |id| @as(u128, 1) << id,
    };
}

fn operandReadBit(op: Operand) u128 {
    return switch (op) {
        .reg64 => |r| reg64Bit(r),
        .mem => |m| reg64Bit(m.base),
        else => 0,
    };
}

fn colorVirtuals(allocator: Allocator, prog: *const Program, colors: *[max_v64]u8) abi.Error!usize {
    const n = prog.insts.items.len;
    const live_in = try allocator.alloc(u128, n + 1);
    defer allocator.free(live_in);
    const live_out = try allocator.alloc(u128, n);
    defer allocator.free(live_out);
    const use_mask = try allocator.alloc(u128, n);
    defer allocator.free(use_mask);
    const def_mask = try allocator.alloc(u128, n);
    defer allocator.free(def_mask);
    const kill_mask = try allocator.alloc(u128, n);
    defer allocator.free(kill_mask);

    @memset(live_in, 0);
    @memset(live_out, 0);

    var use_count: [max_v64]u32 = @splat(0);
    for (prog.insts.items, 0..) |inst, i| {
        var u: u128 = 0;
        var d: u128 = 0;
        if (inst.op != .bra and inst.op_count > 0) {
            if (inst.ops[0] == .reg64) {
                d = reg64Bit(inst.ops[0].reg64);
            }
            for (inst.ops[1..inst.op_count]) |arg| {
                u |= operandReadBit(arg);
            }
        }
        const guarded = inst.guard.pred != sass.pt;
        if (guarded and inst.op != .bra) {
            u |= d;
        }
        use_mask[i] = u;
        def_mask[i] = d;
        kill_mask[i] = if (guarded) 0 else d;
        var bits = u | d;
        while (bits != 0) {
            const v: usize = @ctz(bits);
            use_count[v] += 1;
            bits &= bits - 1;
        }
    }

    var changed = true;
    while (changed) {
        changed = false;
        var idx = n;
        while (idx > 0) {
            idx -= 1;
            const inst = prog.insts.items[idx];
            var out: u128 = 0;
            if (inst.op == .bra) {
                const target_pos = prog.label_pos[inst.ops[0].label] orelse return error.InvalidArtifact;
                out |= live_in[target_pos];
                if (inst.guard.pred != sass.pt) {
                    out |= live_in[idx + 1];
                }
            } else {
                out = live_in[idx + 1];
            }
            const in_val = use_mask[idx] | (out & ~kill_mask[idx]);
            if (out != live_out[idx] or in_val != live_in[idx]) {
                live_out[idx] = out;
                live_in[idx] = in_val;
                changed = true;
            }
        }
    }

    var adj: [max_v64]u128 = @splat(0);
    for (0..n) |i| {
        const d = def_mask[i];
        if (d != 0) {
            const v: usize = @ctz(d);
            const others = live_out[i] & ~d;
            adj[v] |= others;
            var it = others;
            while (it != 0) {
                const o: usize = @ctz(it);
                adj[o] |= d;
                it &= it - 1;
            }
        }
    }

    var order: [max_v64]u8 = undefined;
    for (0..prog.v64_count) |i| order[i] = @intCast(i);
    for (1..prog.v64_count) |i| {
        const key = order[i];
        var j = i;
        while (j > 0 and use_count[order[j - 1]] < use_count[key]) : (j -= 1) {
            order[j] = order[j - 1];
        }
        order[j] = key;
    }

    var assigned: [max_v64]bool = @splat(false);
    var color_count: usize = 0;
    for (order[0..prog.v64_count]) |v| {
        var used_colors: u128 = 0;
        var neighbors = adj[v];
        while (neighbors != 0) {
            const nb: usize = @ctz(neighbors);
            if (assigned[nb]) {
                used_colors |= @as(u128, 1) << @as(u7, @intCast(colors[nb]));
            }
            neighbors &= neighbors - 1;
        }
        var c: u8 = 0;
        while ((used_colors & (@as(u128, 1) << @as(u7, @intCast(c)))) != 0) : (c += 1) {}
        colors[v] = c;
        assigned[v] = true;
        if (@as(usize, c) + 1 > color_count) color_count = @as(usize, c) + 1;
    }
    return color_count;
}

fn LowerCtx(comptime EmitterPtr: type) type {
    return struct {
        const Self = @This();

        emitter: EmitterPtr,
        input_reg: sass.Reg,
        output_reg: sass.Reg,
        table_offset: u32,
        colors: [max_v64]u8,
        color_storage: [max_v64]Storage64,
        phys_r: [max_v32]sass.Reg,
        sass_labels: [max_labels]u32,
        tmp_a: sass.Reg,
        tmp_b: sass.Reg,
        tmp_c: sass.Reg,
        tmp_d: sass.Reg,
        tmp_r0: sass.Reg,
        tmp_r1: sass.Reg,

        fn storageOf(self: *const Self, r: Reg64) Storage64 {
            return switch (r) {
                .input => .{ .reg = self.input_reg },
                .output => .{ .reg = self.output_reg },
                .scratch => |id| self.color_storage[self.colors[id]],
            };
        }

        fn load64(self: *const Self, op: Operand, scratch: sass.Reg) abi.Error!sass.Reg {
            return switch (op) {
                .reg64 => |r| switch (self.storageOf(r)) {
                    .reg => |phys| phys,
                    .spill => |off| blk: {
                        try self.emitter.push(.{ .ldl = .{
                            .dst = scratch,
                            .addr = 1,
                            .offset = @intCast(off),
                            .width = .b64,
                        } });
                        break :blk scratch;
                    },
                },
                .imm => |bits| blk: {
                    try self.emitter.emitMovImm64(scratch, bits);
                    break :blk scratch;
                },
                .symbol => blk: {
                    try self.emitter.emitMovImm64(scratch, self.table_offset);
                    break :blk scratch;
                },
                else => error.InvalidArtifact,
            };
        }

        fn dst64(self: *const Self, op: Operand) abi.Error!struct { reg: sass.Reg, spill: ?u32 } {
            const r = switch (op) {
                .reg64 => |reg| reg,
                else => return error.InvalidArtifact,
            };
            return switch (self.storageOf(r)) {
                .reg => |phys| .{ .reg = phys, .spill = null },
                .spill => |off| .{ .reg = self.tmp_d, .spill = off },
            };
        }

        fn commit64(self: *const Self, dst: anytype, guard: sass.Guard) abi.Error!void {
            if (dst.spill) |off| {
                try self.emitter.push(.{ .stl = .{
                    .guard = guard,
                    .addr = 1,
                    .offset = @intCast(off),
                    .src = dst.reg,
                    .width = .b64,
                } });
            }
        }

        fn copy64(self: *const Self, dst: sass.Reg, src: sass.Reg, guard: sass.Guard) abi.Error!void {
            if (dst == src) return;
            try self.emitter.push(.{ .mov_reg = .{ .guard = guard, .dst = dst, .src = src } });
            try self.emitter.push(.{ .mov_reg = .{ .guard = guard, .dst = dst + 1, .src = src + 1 } });
        }

        fn emitInst(self: *const Self, inst: ParsedInst) abi.Error!void {
            const g = inst.guard;
            switch (inst.op) {
                .bra => {
                    try self.emitter.pushBra(g, self.sass_labels[inst.ops[0].label]);
                },
                .mov_b64, .mov_f64, .mov_u64, .mov_s64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    switch (inst.ops[1]) {
                        .imm => |bits| {
                            try self.emitter.push(.{ .mov_imm = .{ .guard = g, .dst = dst.reg, .imm = @truncate(bits) } });
                            try self.emitter.push(.{ .mov_imm = .{ .guard = g, .dst = dst.reg + 1, .imm = @truncate(bits >> 32) } });
                        },
                        .symbol => {
                            try self.emitter.push(.{ .mov_imm = .{ .guard = g, .dst = dst.reg, .imm = self.table_offset } });
                            try self.emitter.push(.{ .mov_imm = .{ .guard = g, .dst = dst.reg + 1, .imm = 0 } });
                        },
                        .reg64 => {
                            const src = try self.load64(inst.ops[1], self.tmp_a);
                            try self.copy64(dst.reg, src, g);
                        },
                        else => return error.InvalidArtifact,
                    }
                    try self.commit64(dst, g);
                },
                .ld_const_f64, .ld_const_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const mem = inst.ops[1].mem;
                    const base = try self.load64(.{ .reg64 = mem.base }, self.tmp_a);
                    const off16 = std.math.cast(u16, mem.offset) orelse return error.InvalidArtifact;
                    try self.emitter.push(.{ .ldc = .{
                        .guard = g,
                        .dst = dst.reg,
                        .base = base,
                        .cbank = .{ .bank = 3, .offset = off16 },
                        .width = .b64,
                    } });
                    try self.commit64(dst, g);
                },
                .add_u64, .add_s64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .iadd3_reg = .{ .guard = g, .dst = dst.reg, .carry_out = pred_tmp0, .ra = a, .rb = b } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(pred_tmp0) } });
                    try self.commit64(dst, g);
                },
                .sub_u64, .sub_s64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .iadd3_reg = .{ .guard = g, .dst = dst.reg, .carry_out = pred_tmp0, .ra = a, .rb = b, .neg_rb = true } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(pred_tmp0), .neg_rb = true } });
                    try self.commit64(dst, g);
                },
                .add_cc_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .iadd3_reg = .{ .guard = g, .dst = dst.reg, .carry_out = pred_cc, .ra = a, .rb = b } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg + 1, .carry_out = pred_cc, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(pred_cc) } });
                    try self.commit64(dst, g);
                },
                .addc_cc_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg, .carry_out = pred_cc, .ra = a, .rb = b, .carry_in = sass.PredArg.of(pred_cc) } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg + 1, .carry_out = pred_cc, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(pred_cc) } });
                    try self.commit64(dst, g);
                },
                .addc_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg, .carry_out = pred_tmp0, .ra = a, .rb = b, .carry_in = sass.PredArg.of(pred_cc) } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(pred_tmp0) } });
                    try self.commit64(dst, g);
                },
                .sub_cc_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .iadd3_reg = .{ .guard = g, .dst = dst.reg, .carry_out = pred_cc, .ra = a, .rb = b, .neg_rb = true } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg + 1, .carry_out = pred_cc, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(pred_cc), .neg_rb = true } });
                    try self.commit64(dst, g);
                },
                .subc_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg, .carry_out = pred_tmp0, .ra = a, .rb = b, .carry_in = sass.PredArg.of(pred_cc), .neg_rb = true } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(pred_tmp0), .neg_rb = true } });
                    try self.commit64(dst, g);
                },
                .neg_s64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const src = try self.load64(inst.ops[1], self.tmp_a);
                    try self.emitter.push(.{ .iadd3_reg = .{ .guard = g, .dst = dst.reg, .carry_out = pred_tmp0, .ra = sass.rz, .rb = src, .neg_rb = true } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = sass.rz, .rb = src + 1, .carry_in = sass.PredArg.of(pred_tmp0), .neg_rb = true } });
                    try self.commit64(dst, g);
                },
                .mul_lo_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    const out = if (dst.reg == a or dst.reg == b) self.tmp_c else dst.reg;
                    try self.emitter.push(.{ .imad_wide_reg = .{ .dst = out, .ra = a, .rb = b, .rc = sass.rz, .signed = false } });
                    try self.emitter.push(.{ .imad_reg = .{ .dst = out + 1, .ra = a, .rb = b + 1, .rc = out + 1, .signed = false } });
                    try self.emitter.push(.{ .imad_reg = .{ .dst = out + 1, .ra = a + 1, .rb = b, .rc = out + 1, .signed = false } });
                    try self.copy64(dst.reg, out, g);
                    try self.commit64(dst, g);
                },
                .mul_hi_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    const out = if (dst.reg == a or dst.reg == b) self.tmp_d else dst.reg;
                    try self.emitter.push(.{ .imad_wide_reg = .{ .dst = self.tmp_c, .ra = a, .rb = b, .rc = sass.rz, .signed = false } });
                    try self.emitter.push(.{ .mov_reg = .{ .dst = self.tmp_r0, .src = self.tmp_c + 1 } });
                    try self.emitter.push(.{ .imad_wide_reg = .{ .dst = self.tmp_c, .ra = a, .rb = b + 1, .rc = sass.rz, .signed = false } });
                    try self.emitter.push(.{ .iadd3_reg = .{ .dst = self.tmp_c, .carry_out = pred_tmp0, .ra = self.tmp_c, .rb = self.tmp_r0 } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .dst = self.tmp_c + 1, .ra = self.tmp_c + 1, .rb = sass.rz, .carry_in = sass.PredArg.of(pred_tmp0) } });
                    try self.emitter.push(.{ .imad_wide_reg = .{ .dst = out, .ra = a + 1, .rb = b, .rc = sass.rz, .signed = false } });
                    try self.emitter.push(.{ .iadd3_reg = .{ .dst = self.tmp_c, .carry_out = pred_tmp0, .ra = self.tmp_c, .rb = out } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .dst = self.tmp_c + 1, .carry_out = pred_tmp1, .ra = self.tmp_c + 1, .rb = out + 1, .carry_in = sass.PredArg.of(pred_tmp0) } });
                    try self.emitter.push(.{ .sel_imm = .{ .dst = self.tmp_r1, .ra = sass.rz, .imm = 1, .pred = sass.PredArg.not(pred_tmp1) } });
                    try self.emitter.push(.{ .imad_wide_reg = .{ .dst = out, .ra = a + 1, .rb = b + 1, .rc = sass.rz, .signed = false } });
                    try self.emitter.push(.{ .iadd3_reg = .{ .dst = out, .carry_out = pred_tmp0, .ra = out, .rb = self.tmp_c + 1 } });
                    try self.emitter.push(.{ .iadd3_x_reg = .{ .dst = out + 1, .ra = out + 1, .rb = self.tmp_r1, .carry_in = sass.PredArg.of(pred_tmp0) } });
                    try self.copy64(dst.reg, out, g);
                    try self.commit64(dst, g);
                },
                .and_b64, .or_b64, .xor_b64 => {
                    const lut: u8 = switch (inst.op) {
                        .and_b64 => 0xc0,
                        .or_b64 => 0xfc,
                        .xor_b64 => 0x3c,
                        else => unreachable,
                    };
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    switch (inst.ops[2]) {
                        .imm => |bits| {
                            try self.emitter.push(.{ .lop3_imm = .{ .guard = g, .dst = dst.reg, .ra = a, .imm = @truncate(bits), .lut = lut } });
                            try self.emitter.push(.{ .lop3_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = a + 1, .imm = @truncate(bits >> 32), .lut = lut } });
                        },
                        else => {
                            const b = try self.load64(inst.ops[2], self.tmp_b);
                            try self.emitter.push(.{ .lop3_reg = .{ .guard = g, .dst = dst.reg, .ra = a, .rb = b, .lut = lut } });
                            try self.emitter.push(.{ .lop3_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = a + 1, .rb = b + 1, .lut = lut } });
                        },
                    }
                    try self.commit64(dst, g);
                },
                .shl_b64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    switch (inst.ops[2]) {
                        .imm => |amt| {
                            if (amt == 0) {
                                try self.copy64(dst.reg, a, g);
                            } else if (amt < 32) {
                                const k: u32 = @intCast(amt);
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = a, .shift = k, .rc = a + 1, .mode = .l_u64_hi } });
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg, .ra = a, .shift = k, .rc = sass.rz, .mode = .l_u32 } });
                            } else if (amt == 32) {
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg + 1, .src = a } });
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg, .src = sass.rz } });
                            } else if (amt < 64) {
                                const k: u32 = @intCast(amt - 32);
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = a, .shift = k, .rc = sass.rz, .mode = .l_u32 } });
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg, .src = sass.rz } });
                            } else {
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg, .src = sass.rz } });
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg + 1, .src = sass.rz } });
                            }
                        },
                        .reg32 => |r_idx| {
                            const sh = self.phys_r[r_idx];
                            try self.emitter.push(.{ .shf_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = a, .shift = sh, .rc = a + 1, .mode = .l_u64_hi } });
                            try self.emitter.push(.{ .shf_reg = .{ .guard = g, .dst = dst.reg, .ra = a, .shift = sh, .rc = sass.rz, .mode = .l_u32 } });
                        },
                        else => return error.InvalidArtifact,
                    }
                    try self.commit64(dst, g);
                },
                .shr_b64, .shr_u64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    switch (inst.ops[2]) {
                        .imm => |amt| {
                            if (amt == 0) {
                                try self.copy64(dst.reg, a, g);
                            } else if (amt < 32) {
                                const k: u32 = @intCast(amt);
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg, .ra = a, .shift = k, .rc = a + 1, .mode = .r_u64 } });
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = sass.rz, .shift = k, .rc = a + 1, .mode = .r_u32_hi } });
                            } else if (amt == 32) {
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg, .src = a + 1 } });
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg + 1, .src = sass.rz } });
                            } else if (amt < 64) {
                                const k: u32 = @intCast(amt - 32);
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg, .ra = sass.rz, .shift = k, .rc = a + 1, .mode = .r_u32_hi } });
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg + 1, .src = sass.rz } });
                            } else {
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg, .src = sass.rz } });
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg + 1, .src = sass.rz } });
                            }
                        },
                        .reg32 => |r_idx| {
                            const sh = self.phys_r[r_idx];
                            try self.emitter.push(.{ .shf_reg = .{ .guard = g, .dst = dst.reg, .ra = a, .shift = sh, .rc = a + 1, .mode = .r_u64 } });
                            try self.emitter.push(.{ .shf_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = sass.rz, .shift = sh, .rc = a + 1, .mode = .r_u32_hi } });
                        },
                        else => return error.InvalidArtifact,
                    }
                    try self.commit64(dst, g);
                },
                .shr_s64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    switch (inst.ops[2]) {
                        .imm => |amt| {
                            if (amt == 0) {
                                try self.copy64(dst.reg, a, g);
                            } else if (amt < 32) {
                                const k: u32 = @intCast(amt);
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg, .ra = a, .shift = k, .rc = a + 1, .mode = .r_s64 } });
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = sass.rz, .shift = k, .rc = a + 1, .mode = .r_s32_hi } });
                            } else if (amt == 32) {
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg, .src = a + 1 } });
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = sass.rz, .shift = 31, .rc = a + 1, .mode = .r_s32_hi } });
                            } else if (amt < 64) {
                                const k: u32 = @intCast(amt - 32);
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg, .ra = sass.rz, .shift = k, .rc = a + 1, .mode = .r_s32_hi } });
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = sass.rz, .shift = 31, .rc = a + 1, .mode = .r_s32_hi } });
                            } else {
                                try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst.reg, .ra = sass.rz, .shift = 31, .rc = a + 1, .mode = .r_s32_hi } });
                                try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg + 1, .src = dst.reg } });
                            }
                        },
                        .reg32 => |r_idx| {
                            const sh = self.phys_r[r_idx];
                            try self.emitter.push(.{ .shf_reg = .{ .guard = g, .dst = dst.reg, .ra = a, .shift = sh, .rc = a + 1, .mode = .r_s64 } });
                            try self.emitter.push(.{ .shf_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = sass.rz, .shift = sh, .rc = a + 1, .mode = .r_s32_hi } });
                        },
                        else => return error.InvalidArtifact,
                    }
                    try self.commit64(dst, g);
                },
                .add_u32 => {
                    const dst = self.phys_r[inst.ops[0].reg32];
                    const a = self.phys_r[inst.ops[1].reg32];
                    switch (inst.ops[2]) {
                        .imm => |imm| try self.emitter.push(.{ .iadd3_imm = .{ .guard = g, .dst = dst, .ra = a, .imm = @truncate(imm) } }),
                        .reg32 => |r_idx| try self.emitter.push(.{ .iadd3_reg = .{ .guard = g, .dst = dst, .ra = a, .rb = self.phys_r[r_idx] } }),
                        else => return error.InvalidArtifact,
                    }
                },
                .sub_u32 => {
                    const dst = self.phys_r[inst.ops[0].reg32];
                    if (inst.ops[1] == .imm and inst.ops[2] == .reg32) {
                        try self.emitter.push(.{ .iadd3_imm = .{
                            .guard = g,
                            .dst = dst,
                            .ra = self.phys_r[inst.ops[2].reg32],
                            .imm = @truncate(inst.ops[1].imm),
                            .neg_ra = true,
                        } });
                    } else if (inst.ops[1] == .reg32 and inst.ops[2] == .imm) {
                        const imm32: u32 = @truncate(inst.ops[2].imm);
                        try self.emitter.push(.{ .iadd3_imm = .{
                            .guard = g,
                            .dst = dst,
                            .ra = self.phys_r[inst.ops[1].reg32],
                            .imm = 0 -% imm32,
                        } });
                    } else if (inst.ops[1] == .reg32 and inst.ops[2] == .reg32) {
                        try self.emitter.push(.{ .iadd3_reg = .{
                            .guard = g,
                            .dst = dst,
                            .ra = self.phys_r[inst.ops[1].reg32],
                            .rb = self.phys_r[inst.ops[2].reg32],
                            .neg_rb = true,
                        } });
                    } else {
                        return error.InvalidArtifact;
                    }
                },
                .shl_b32 => {
                    const dst = self.phys_r[inst.ops[0].reg32];
                    const a = self.phys_r[inst.ops[1].reg32];
                    const amt: u32 = @truncate(inst.ops[2].imm);
                    try self.emitter.push(.{ .shf_imm = .{ .guard = g, .dst = dst, .ra = a, .shift = amt, .rc = sass.rz, .mode = .l_u32 } });
                },
                .and_b32 => {
                    const dst = self.phys_r[inst.ops[0].reg32];
                    const a = self.phys_r[inst.ops[1].reg32];
                    const imm: u32 = @truncate(inst.ops[2].imm);
                    try self.emitter.push(.{ .lop3_imm = .{ .guard = g, .dst = dst, .ra = a, .imm = imm, .lut = 0xc0 } });
                },
                .clz_b64 => {
                    const dst = self.phys_r[inst.ops[0].reg32];
                    const src = try self.load64(inst.ops[1], self.tmp_a);
                    try self.emitter.push(.{ .isetp_reg = .{ .pd0 = pred_tmp0, .ra = src + 1, .rb = sass.rz, .cmp = .ne, .signed = false } });
                    try self.emitter.push(.{ .sel_reg = .{ .dst = self.tmp_r0, .ra = src + 1, .rb = src, .pred = sass.PredArg.of(pred_tmp0) } });
                    try self.emitter.push(.{ .flo_u32 = .{ .dst = self.tmp_r0, .src = self.tmp_r0 } });
                    try self.emitter.push(.{ .iadd3_imm = .{ .dst = self.tmp_r1, .ra = self.tmp_r0, .imm = 31, .neg_ra = true } });
                    try self.emitter.push(.{ .iadd3_imm = .{ .dst = dst, .ra = self.tmp_r0, .imm = 63, .neg_ra = true } });
                    try self.emitter.push(.{ .sel_reg = .{ .dst = dst, .ra = self.tmp_r1, .rb = dst, .pred = sass.PredArg.of(pred_tmp0) } });
                },
                .cvt_u32_u64 => {
                    const dst = self.phys_r[inst.ops[0].reg32];
                    const src = try self.load64(inst.ops[1], self.tmp_a);
                    try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst, .src = src } });
                },
                .cvt_u64_u32 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const src = self.phys_r[inst.ops[1].reg32];
                    try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg, .src = src } });
                    try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg + 1, .src = sass.rz } });
                    try self.commit64(dst, g);
                },
                .cvt_rn_f64_s64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const src = try self.load64(inst.ops[1], self.tmp_a);
                    try self.emitter.push(.{ .i2f = .{ .guard = g, .dst = dst.reg, .src = src, .src_kind = .s64, .dst_width = .f64 } });
                    try self.commit64(dst, g);
                },
                .cvt_rni_f64_f64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const src = try self.load64(inst.ops[1], self.tmp_a);
                    try self.emitter.push(.{ .frnd = .{ .guard = g, .dst = dst.reg, .src = src, .width = .f64, .round = .rn } });
                    try self.commit64(dst, g);
                },
                .cvt_rzi_s64_f64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const src = try self.load64(inst.ops[1], self.tmp_a);
                    try self.emitter.push(.{ .f2i = .{ .guard = g, .dst = dst.reg, .src = src, .src_width = .f64, .dst_kind = .s64, .round = .trunc } });
                    try self.commit64(dst, g);
                },
                .add_rn_f64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .dadd = .{ .guard = g, .dst = dst.reg, .ra = a, .rb = b } });
                    try self.commit64(dst, g);
                },
                .sub_rn_f64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .dadd = .{ .guard = g, .dst = dst.reg, .ra = a, .rb = b, .mod_rb = .{ .neg = true } } });
                    try self.commit64(dst, g);
                },
                .mul_rn_f64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .dmul = .{ .guard = g, .dst = dst.reg, .ra = a, .rb = b } });
                    try self.commit64(dst, g);
                },
                .fma_rn_f64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    const c = try self.load64(inst.ops[3], self.tmp_c);
                    try self.emitter.push(.{ .dfma = .{ .guard = g, .dst = dst.reg, .ra = a, .rb = b, .rc = c } });
                    try self.commit64(dst, g);
                },
                .neg_f64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const src = try self.load64(inst.ops[1], self.tmp_a);
                    if (dst.reg != src) {
                        try self.emitter.push(.{ .mov_reg = .{ .guard = g, .dst = dst.reg, .src = src } });
                    }
                    try self.emitter.push(.{ .lop3_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = src + 1, .imm = 0x8000_0000, .lut = 0x3c } });
                    try self.commit64(dst, g);
                },
                .and_pred => {
                    try self.emitter.push(.{ .plop3 = .{
                        .guard = g,
                        .pd0 = inst.ops[0].pred,
                        .pa = sass.PredArg.of(inst.ops[1].pred),
                        .pb = sass.PredArg.of(inst.ops[2].pred),
                        .lut = 0xc0,
                    } });
                },
                .or_pred => {
                    try self.emitter.push(.{ .plop3 = .{
                        .guard = g,
                        .pd0 = inst.ops[0].pred,
                        .pa = sass.PredArg.of(inst.ops[1].pred),
                        .pb = sass.PredArg.of(inst.ops[2].pred),
                        .lut = 0xfc,
                    } });
                },
                .selp_u32 => {
                    const dst = self.phys_r[inst.ops[0].reg32];
                    const pred = sass.PredArg.of(inst.ops[3].pred);
                    const a_reg: sass.Reg = switch (inst.ops[1]) {
                        .reg32 => |r_idx| self.phys_r[r_idx],
                        .imm => |imm| blk: {
                            try self.emitter.push(.{ .mov_imm = .{ .dst = self.tmp_r0, .imm = @truncate(imm) } });
                            break :blk self.tmp_r0;
                        },
                        else => return error.InvalidArtifact,
                    };
                    switch (inst.ops[2]) {
                        .reg32 => |r_idx| try self.emitter.push(.{ .sel_reg = .{ .guard = g, .dst = dst, .ra = a_reg, .rb = self.phys_r[r_idx], .pred = pred } }),
                        .imm => |imm| try self.emitter.push(.{ .sel_imm = .{ .guard = g, .dst = dst, .ra = a_reg, .imm = @truncate(imm), .pred = pred } }),
                        else => return error.InvalidArtifact,
                    }
                },
                .selp_b64, .selp_f64 => {
                    const dst = try self.dst64(inst.ops[0]);
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const pred = sass.PredArg.of(inst.ops[3].pred);
                    switch (inst.ops[2]) {
                        .imm => |bits| {
                            try self.emitter.push(.{ .sel_imm = .{ .guard = g, .dst = dst.reg, .ra = a, .imm = @truncate(bits), .pred = pred } });
                            try self.emitter.push(.{ .sel_imm = .{ .guard = g, .dst = dst.reg + 1, .ra = a + 1, .imm = @truncate(bits >> 32), .pred = pred } });
                        },
                        else => {
                            const b = try self.load64(inst.ops[2], self.tmp_b);
                            try self.emitter.push(.{ .sel_reg = .{ .guard = g, .dst = dst.reg, .ra = a, .rb = b, .pred = pred } });
                            try self.emitter.push(.{ .sel_reg = .{ .guard = g, .dst = dst.reg + 1, .ra = a + 1, .rb = b + 1, .pred = pred } });
                        },
                    }
                    try self.commit64(dst, g);
                },
                .setp_u64, .setp_s64 => {
                    const pred_dst = inst.ops[0].pred;
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.emitInt64Cmp(pred_dst, a, b, inst.int_cmp, inst.op == .setp_s64);
                },
                .setp_u32 => {
                    const pred_dst = inst.ops[0].pred;
                    const a = self.phys_r[inst.ops[1].reg32];
                    switch (inst.ops[2]) {
                        .imm => |imm| try self.emitter.push(.{ .isetp_imm = .{ .pd0 = pred_dst, .ra = a, .imm = @truncate(imm), .cmp = inst.int_cmp, .signed = false } }),
                        .reg32 => |r_idx| try self.emitter.push(.{ .isetp_reg = .{ .pd0 = pred_dst, .ra = a, .rb = self.phys_r[r_idx], .cmp = inst.int_cmp, .signed = false } }),
                        else => return error.InvalidArtifact,
                    }
                },
                .setp_f64 => {
                    const pred_dst = inst.ops[0].pred;
                    const a = try self.load64(inst.ops[1], self.tmp_a);
                    const b = try self.load64(inst.ops[2], self.tmp_b);
                    try self.emitter.push(.{ .dsetp = .{ .pd0 = pred_dst, .ra = a, .rb = b, .cmp = inst.double_cmp } });
                },
            }
        }
    };
}
