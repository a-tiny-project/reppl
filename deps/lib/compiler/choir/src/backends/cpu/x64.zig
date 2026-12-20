const std = @import("std");
const low = @import("low");

const mcfg = @import("mcfg");
const layout = @import("layout.zig");
const cache_mod = @import("cache.zig");

const Allocator = std.mem.Allocator;
const Builder = mcfg.Builder;
const Operand = mcfg.Operand;
const Location = mcfg.Location;
const Reg = mcfg.Reg;
const VReg = mcfg.function.VReg;
const isa = @import("isa");
const spec = isa.x86.spec;
pub const GPR = spec.Gpr;
const Mem = spec.Mem;
pub const Condition = spec.Condition;
const ops = @import("x64_ops.zig");

pub const gpr: u8 = 0;
pub const xmm: u8 = 1;
pub const mask: u8 = 2;
pub const Profile = spec.Profile;

pub const convention: *const low.abi.ConvTable = &low.abi.x86_64.c;
const frame_gprs = [_]GPR{ .rsp, .rbp };

pub const Op = ops.Op;
pub const pack = ops.pack;
pub const describe = ops.describe;
pub const terminate = ops.terminate;

fn isRemat(op: Op) bool {
    return switch (op) {
        .mov_imm32,
        .mov_simm32,
        .mov_imm64,
        .faddr,
        .incoming_addr,
        .outgoing_addr,
        .global_addr,
        .fzero_xmm,
        .vex_fzero_xmm,
        .evex_fzero_xmm,
        .zero_i128,
        .vex_zero_i128,
        .zero_i256,
        .evex_zero_i128,
        .evex_zero_i256,
        .evex_zero_i512,
        .ones_i128,
        .vex_ones_i128,
        .ones_i256,
        .evex_ones_i128,
        .evex_ones_i256,
        .evex_ones_i512,
        => true,
        else => false,
    };
}

fn isCommutative(op: Op) bool {
    return switch (op) {
        .alu_add,
        .alu_and,
        .alu_or,
        .alu_xor,
        .alu_imul,
        .alu32_add,
        .alu32_and,
        .alu32_or,
        .alu32_xor,
        .alu32_imul,
        .smulh,
        .umulh,
        => true,
        else => false,
    };
}

pub fn inst(b: *Builder, block: u32, op: Op, vregs: []const VReg, imm: i64) !void {
    const desc = describe(op);
    std.debug.assert(!desc.variadic and !desc.terminator);
    std.debug.assert(desc.operands.len == vregs.len);
    var operands: [8]Operand = undefined;
    for (desc.operands, vregs, 0..) |slot, v, k| operands[k] = .{ .vreg = v, .kind = slot.kind, .pos = slot.pos, .constraint = slot.constraint };
    try b.inst(block, .{
        .opcode = @backingInt(op),
        .operands = operands[0..vregs.len],
        .clobbers = desc.clobbered,
        .imm = imm,
        .remat = isRemat(op),
        .commutative = isCommutative(op),
        .flags = desc.flags,
    });
}

pub fn movImm(value: i64) Op {
    if (std.math.cast(u32, value) != null) return .mov_imm32;
    if (std.math.cast(i32, value) != null) return .mov_simm32;
    return .mov_imm64;
}

pub fn byte(value: i64) bool {
    return std.math.cast(i8, value) != null;
}

pub const argument_gprs = blk: {
    const indices = convention.params[gpr];
    var out: [indices.len]GPR = undefined;
    for (indices, 0..) |index, k| out[k] = @fromBackingInt(@intCast(index));
    break :blk out;
};
pub const caller_saved_gprs = managedGprs(false);
pub const callee_saved_gprs = managedGprs(true);
const result_gpr: u8 = convention.results[gpr][0];
const result_xmm: u8 = convention.results[xmm][0];

fn managedGprs(comptime preserved: bool) []const GPR {
    comptime {
        var out: [16]GPR = undefined;
        var n: usize = 0;
        for (0..16) |k| {
            const r: GPR = @fromBackingInt(@intCast(k));
            if (std.mem.indexOfScalar(GPR, &frame_gprs, r) != null) continue;
            if (convention.preserves(.{ .class = gpr, .index = k }) != preserved) continue;
            out[n] = r;
            n += 1;
        }
        const final = out[0..n].*;
        return &final;
    }
}

fn argumentXmm(k: u8) u8 {
    return convention.params[xmm][k];
}

const gpr_order = blk: {
    var order: [caller_saved_gprs.len + callee_saved_gprs.len]u8 = undefined;
    for (caller_saved_gprs, 0..) |r, k| order[k] = @backingInt(r);
    for (callee_saved_gprs, 0..) |r, k| order[caller_saved_gprs.len + k] = @backingInt(r);
    break :blk order;
};
const gpr_order_omit_fp = blk: {
    var order: [caller_saved_gprs.len + callee_saved_gprs.len + 1]u8 = undefined;
    for (caller_saved_gprs, 0..) |r, k| order[k] = @backingInt(r);
    order[caller_saved_gprs.len] = @backingInt(GPR.rbx);
    order[caller_saved_gprs.len + 1] = @backingInt(GPR.rbp);
    var pos: usize = caller_saved_gprs.len + 2;
    for (callee_saved_gprs) |r| {
        if (r == .rbx) continue;
        order[pos] = @backingInt(r);
        pos += 1;
    }
    break :blk order;
};
const xmm_order = blk: {
    var order: [16]u8 = undefined;
    for (0..16) |k| order[k] = k;
    break :blk order;
};

pub const classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &gpr_order },
    .{ .name = "xmm", .register_count = 16, .allocatable = &xmm_order },
};

pub const target: mcfg.Target = .{
    .classes = &classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

pub const omit_fp_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &gpr_order_omit_fp },
    .{ .name = "xmm", .register_count = 16, .allocatable = &xmm_order },
};

pub const omit_fp_target: mcfg.Target = .{
    .classes = &omit_fp_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

const zmm_order = blk: {
    var order: [32]u8 = undefined;
    for (0..32) |k| order[k] = k;
    break :blk order;
};
const mask_order = [_]u8{ 1, 2, 3, 4, 5, 6, 7 };

pub const v3_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &gpr_order, .slot_bytes = 8 },
    .{ .name = "ymm", .register_count = 16, .allocatable = &xmm_order, .slot_bytes = 32 },
};

pub const v3_target: mcfg.Target = .{
    .classes = &v3_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

pub const v3_omit_fp_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &gpr_order_omit_fp, .slot_bytes = 8 },
    .{ .name = "ymm", .register_count = 16, .allocatable = &xmm_order, .slot_bytes = 32 },
};

pub const v3_omit_fp_target: mcfg.Target = .{
    .classes = &v3_omit_fp_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

pub const v4_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &gpr_order, .slot_bytes = 8 },
    .{ .name = "zmm", .register_count = 32, .allocatable = &zmm_order, .slot_bytes = 64 },
    .{ .name = "mask", .register_count = 8, .allocatable = &mask_order, .slot_bytes = 8 },
};

pub const v4_target: mcfg.Target = .{
    .classes = &v4_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

pub const v4_omit_fp_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &gpr_order_omit_fp, .slot_bytes = 8 },
    .{ .name = "zmm", .register_count = 32, .allocatable = &zmm_order, .slot_bytes = 64 },
    .{ .name = "mask", .register_count = 8, .allocatable = &mask_order, .slot_bytes = 8 },
};

pub const v4_omit_fp_target: mcfg.Target = .{
    .classes = &v4_omit_fp_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

pub fn targetFor(comptime profile: Profile) *const mcfg.Target {
    return targetForWith(profile, true);
}

pub fn targetForWith(comptime profile: Profile, comptime frame_pointers: bool) *const mcfg.Target {
    return switch (profile) {
        .x86_64_v2 => if (frame_pointers) &target else &omit_fp_target,
        .x86_64_v3 => if (frame_pointers) &v3_target else &v3_omit_fp_target,
        .x86_64_v4 => if (frame_pointers) &v4_target else &v4_omit_fp_target,
    };
}

pub fn Binding(comptime profile: Profile) type {
    return struct {
        pub const target: mcfg.Target = targetFor(profile).*;
        pub const omit_fp_target: mcfg.Target = targetForWith(profile, false).*;

        pub fn encode(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation) !Code {
            return encodeProfile(gpa, f, a, .word, profile);
        }

        pub fn encodeSlots(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, slot: Slot) !Code {
            return encodeProfile(gpa, f, a, slot, profile);
        }

        pub fn encodeStatic(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, slot: Slot) !Code {
            return encodeWithOptions(gpa, f, a, .{ .slot = slot, .profile = profile, .static = true });
        }

        pub fn encodeConfigured(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, cfg: layout.EncodeConfig) !Code {
            return encodeWithOptions(gpa, f, a, .{
                .slot = cfg.slot,
                .profile = profile,
                .frame_pointers = cfg.frame_pointers,
                .async_unwind = cfg.async_unwind,
                .align_loops = !cfg.optimize_for_size,
                .static = cfg.static,
                .optimize_for_size = cfg.optimize_for_size,
            });
        }
    };
}

pub const v2 = Binding(.x86_64_v2);
pub const v3 = Binding(.x86_64_v3);
pub const v4 = Binding(.x86_64_v4);

const narrow_gprs = [_]u8{ 0, 1, 2, 6, 7, 3, 12 };
const narrow_xmms = [_]u8{ 0, 1, 2 };
pub const narrow_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &narrow_gprs },
    .{ .name = "xmm", .register_count = 16, .allocatable = &narrow_xmms },
};

pub const narrow_target: mcfg.Target = .{
    .classes = &narrow_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

const lean_gprs = [_]u8{ 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
pub const lean_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &lean_gprs },
    .{ .name = "xmm", .register_count = 16, .allocatable = &xmm_order },
};
pub const lean_target: mcfg.Target = .{
    .classes = &lean_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

const lean_omit_fp_gprs = [_]u8{ 0, 1, 2, 6, 7, 8, 9, 10, 11, 5, 12, 13, 14, 15 };
pub const lean_omit_fp_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "gpr", .register_count = 16, .allocatable = &lean_omit_fp_gprs },
    .{ .name = "xmm", .register_count = 16, .allocatable = &xmm_order },
};
pub const lean_omit_fp_target: mcfg.Target = .{
    .classes = &lean_omit_fp_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

pub const SymbolMode = enum { elf, direct_near, direct_far };

pub const EncodeOptions = struct {
    slot: Slot = .word,
    profile: Profile = .x86_64_v2,
    frame_pointers: bool = true,
    async_unwind: bool = false,
    pinned_mask: u16 = 0,
    symbol_mode: SymbolMode = .elf,
    direct_stub_params: ?u8 = null,
    align_loops: bool = true,
    short_branches: bool = true,
    static: bool = false,
    optimize_for_size: bool = false,
};

pub fn callClobbers(returned_gpr: ?u8, returned_xmm: ?u8, buffer: []Reg) []Reg {
    var returned: [2]Reg = undefined;
    var n: usize = 0;
    if (returned_gpr) |r| {
        returned[n] = .{ .class = gpr, .index = r };
        n += 1;
    }
    if (returned_xmm) |r| {
        returned[n] = .{ .class = xmm, .index = r };
        n += 1;
    }
    return clobbersBesides(returned[0..n], buffer, 64);
}

pub fn clobbersBesides(returned: []const Reg, buffer: []Reg, float_bits: u16) []Reg {
    return clobbersUnderProfile(convention, returned, buffer, float_bits, .x86_64_v2);
}

pub fn clobbersUnder(table: *const low.abi.ConvTable, returned: []const Reg, buffer: []Reg, float_bits: u16) []Reg {
    return clobbersUnderProfile(table, returned, buffer, float_bits, .x86_64_v2);
}

pub fn clobbersUnderProfile(table: *const low.abi.ConvTable, returned: []const Reg, buffer: []Reg, float_bits: u16, profile: Profile) []Reg {
    var n: usize = 0;
    for (0..16) |k| {
        const r: GPR = @fromBackingInt(@intCast(k));
        if (std.mem.indexOfScalar(GPR, &frame_gprs, r) != null) continue;
        const reg_r: Reg = .{ .class = gpr, .index = @intCast(k) };
        if (table.preserves(.{ .class = gpr, .index = @intCast(k) })) continue;
        if (contains(returned, reg_r)) continue;
        buffer[n] = reg_r;
        n += 1;
    }
    const xmm_count: usize = if (profile == .x86_64_v4) 32 else 16;
    for (0..xmm_count) |k| {
        const reg_r: Reg = .{ .class = xmm, .index = @intCast(k) };
        if (k < 16 and table.preservesBits(.{ .class = xmm, .index = @intCast(k) }, float_bits)) continue;
        if (contains(returned, reg_r)) continue;
        buffer[n] = reg_r;
        n += 1;
    }
    if (profile == .x86_64_v4) {
        for (1..8) |k| {
            const reg_r: Reg = .{ .class = mask, .index = @intCast(k) };
            if (contains(returned, reg_r)) continue;
            buffer[n] = reg_r;
            n += 1;
        }
    }
    return buffer[0..n];
}

fn contains(regs: []const Reg, r: Reg) bool {
    for (regs) |x| if (x.class == r.class and x.index == r.index) return true;
    return false;
}

pub fn copy(b: *Builder, block: u32, dst: VReg, src: VReg) !void {
    try b.inst(block, .{ .opcode = @backingInt(Op.copy), .copy = true, .operands = &.{ Operand.def(dst), Operand.useAny(src) } });
}

pub const ArgClass = struct { vreg: VReg, class: u8 };

pub const Placed = struct { vreg: VReg, reg: Reg };

pub const incoming_offset: i32 = 16;

fn positional(values: []const ArgClass, buffer: []Placed) []const Placed {
    var g: usize = 0;
    var x: u8 = 0;
    for (values, buffer[0..values.len]) |value, *out| {
        const index: u8 = if (value.class == gpr) blk: {
            const r = argument_gprs[g];
            g += 1;
            break :blk @backingInt(r);
        } else blk: {
            x += 1;
            break :blk argumentXmm(x - 1);
        };
        out.* = .{ .vreg = value.vreg, .reg = .{ .class = value.class, .index = index } };
    }
    return buffer[0..values.len];
}

pub fn args(b: *Builder, block: u32, values: []const ArgClass, objects: u32) !void {
    var buffer: [16]Placed = undefined;
    return argsAt(b, block, positional(values, &buffer), objects);
}

pub fn argsAt(b: *Builder, block: u32, placed: []const Placed, objects: u32) !void {
    var operands: [32]Operand = undefined;
    for (placed, operands[0..placed.len]) |p, *o| o.* = Operand.defFixed(p.vreg, p.reg.index);
    try b.inst(block, .{ .opcode = @backingInt(Op.args), .operands = operands[0..placed.len], .imm = objects });
}

pub fn reserve(b: *Builder, block: u32, objects: u32, outgoing: u32) !void {
    try b.inst(block, .{ .opcode = @backingInt(Op.reserve), .imm = @bitCast(@as(u64, objects) | @as(u64, outgoing) << 32) });
}

pub fn ret(b: *Builder, block: u32, value: ?ArgClass) !void {
    if (value) |v| {
        const index: u8 = if (v.class == gpr) result_gpr else result_xmm;
        return retAt(b, block, &.{.{ .vreg = v.vreg, .reg = .{ .class = v.class, .index = index } }});
    }
    return retAt(b, block, &.{});
}

const max_returned = 40;

pub fn retAt(b: *Builder, block: u32, placed: []const Placed) !void {
    var operands: [max_returned]Operand = undefined;
    if (placed.len > operands.len) return error.Unsupported;
    for (placed, operands[0..placed.len]) |p, *o| o.* = Operand.useFixed(p.vreg, p.reg.index);
    try b.terminate(block, .{ .opcode = @backingInt(Op.ret), .operands = operands[0..placed.len] }, &.{});
}

pub fn callAt(b: *Builder, block: u32, op: Op, results: []const Placed, arguments: []const Placed, imm: i64, float_bits: u16) !void {
    return calling(b, block, convention, op, results, arguments, null, imm, float_bits, .x86_64_v2);
}

pub fn callAtProfile(b: *Builder, block: u32, op: Op, results: []const Placed, arguments: []const Placed, imm: i64, float_bits: u16, profile: Profile) !void {
    return calling(b, block, convention, op, results, arguments, null, imm, float_bits, profile);
}

pub fn callAtTableProfile(b: *Builder, block: u32, table: *const low.abi.ConvTable, op: Op, results: []const Placed, arguments: []const Placed, imm: i64, float_bits: u16, profile: Profile) !void {
    return calling(b, block, table, op, results, arguments, null, imm, float_bits, profile);
}

pub fn callIndirectAt(b: *Builder, block: u32, results: []const Placed, arguments: []const Placed, callee: VReg, float_bits: u16) !void {
    return calling(b, block, convention, .call_indirect, results, arguments, Operand.useAny(callee), 0, float_bits, .x86_64_v2);
}

pub fn callIndirectAtProfile(b: *Builder, block: u32, results: []const Placed, arguments: []const Placed, callee: VReg, float_bits: u16, profile: Profile) !void {
    return calling(b, block, convention, .call_indirect, results, arguments, Operand.useAny(callee), 0, float_bits, profile);
}

pub fn callIndirectAtTableProfile(b: *Builder, block: u32, table: *const low.abi.ConvTable, results: []const Placed, arguments: []const Placed, callee: VReg, float_bits: u16, profile: Profile) !void {
    return calling(b, block, table, .call_indirect, results, arguments, Operand.useAny(callee), 0, float_bits, profile);
}

fn calling(b: *Builder, block: u32, table: *const low.abi.ConvTable, op: Op, results: []const Placed, arguments: []const Placed, callee: ?Operand, imm: i64, float_bits: u16, profile: Profile) !void {
    var operands: [max_returned + 24]Operand = undefined;
    var returned: [max_returned]Reg = undefined;
    if (results.len > returned.len or results.len + arguments.len + 1 > operands.len) return error.Unsupported;
    for (results, operands[0..results.len], returned[0..results.len]) |r, *o, *reg_r| {
        o.* = Operand.defFixed(r.vreg, r.reg.index);
        reg_r.* = r.reg;
    }
    for (arguments, operands[results.len..][0..arguments.len]) |a, *o| o.* = Operand.useFixed(a.vreg, a.reg.index);
    var n = results.len + arguments.len;
    if (callee) |t| {
        operands[n] = t;
        n += 1;
    }
    var clobbers: [64]Reg = undefined;
    try b.inst(block, .{
        .opcode = @backingInt(op),
        .operands = operands[0..n],
        .clobbers = clobbersUnderProfile(table, returned[0..results.len], &clobbers, float_bits, profile),
        .imm = imm,
        .flags = .clobber,
    });
}

pub fn systemCallAt(b: *Builder, block: u32, table: *const low.abi.ConvTable, results: []const Placed, arguments: []const Placed, float_bits: u16) !void {
    return systemCallAtProfile(b, block, table, results, arguments, float_bits, .x86_64_v2);
}

pub fn systemCallAtProfile(b: *Builder, block: u32, table: *const low.abi.ConvTable, results: []const Placed, arguments: []const Placed, float_bits: u16, profile: Profile) !void {
    var operands: [17]Operand = undefined;
    var returned: [8]Reg = undefined;
    for (results, operands[0..results.len], returned[0..results.len]) |r, *o, *reg_r| {
        o.* = Operand.defFixed(r.vreg, r.reg.index);
        reg_r.* = r.reg;
    }
    for (arguments, operands[results.len..][0..arguments.len]) |a, *o| o.* = Operand.useFixed(a.vreg, a.reg.index);
    var clobbers: [64]Reg = undefined;
    try b.inst(block, .{
        .opcode = @backingInt(Op.syscall),
        .operands = operands[0 .. results.len + arguments.len],
        .clobbers = clobbersUnderProfile(table, returned[0..results.len], &clobbers, float_bits, profile),
        .flags = .clobber,
    });
}

pub const tail_target: u8 = @backingInt(GPR.r11);

pub fn jmpDirectAt(b: *Builder, block: u32, arguments: []const Placed, symbol: u32) !void {
    var operands: [16]Operand = undefined;
    for (arguments, operands[0..arguments.len]) |a, *o| o.* = Operand.useFixed(a.vreg, a.reg.index);
    try b.terminate(block, .{ .opcode = @backingInt(Op.jmp_direct), .operands = operands[0..arguments.len], .imm = symbol }, &.{});
}

pub fn jmpIndirectAt(b: *Builder, block: u32, arguments: []const Placed, callee: VReg) !void {
    var operands: [17]Operand = undefined;
    for (arguments, operands[0..arguments.len]) |a, *o| o.* = Operand.useFixed(a.vreg, a.reg.index);
    operands[arguments.len] = Operand.useFixed(callee, tail_target);
    try b.terminate(block, .{ .opcode = @backingInt(Op.jmp_indirect), .operands = operands[0 .. arguments.len + 1] }, &.{});
}

pub const Code = layout.Code;

const Fixup = struct { at: u32, block: u32, short: bool, table: ?u32 = null, absolute: bool = false };

const UniqueTable = struct { block: u32, first: u32, count: u32, at: u32 = 0 };
const TableSite = struct { lea: u32, jump: u32, unique: u32 };

const Literals = struct {
    const Key = struct { op: Op, imm: i64 };
    const Site = struct { at: u32, origin: u32, index: u32 };

    values: std.AutoArrayHashMapUnmanaged(Key, u32) = .empty,
    sites: std.ArrayList(Site) = .empty,

    fn deinit(self: *Literals, gpa: Allocator) void {
        self.values.deinit(gpa);
        self.sites.deinit(gpa);
    }

    fn reference(self: *Literals, gpa: Allocator, op: Op, imm: i64, start: u32, site: isa.machine.Reloc) !void {
        std.debug.assert(site.kind == .relative and site.bytes == 4);
        const entry = try self.values.getOrPut(gpa, .{ .op = op, .imm = imm });
        try self.sites.append(gpa, .{ .at = start + site.at, .origin = start + site.origin, .index = @intCast(entry.index) });
    }

    fn append(self: *Literals, gpa: Allocator, code: *Code) !void {
        if (self.values.count() == 0) return;
        const start = code.bytes.items.len;
        for (self.values.keys(), self.values.values()) |key, *offset| {
            const literal = ops.defRuntime(key.op).?.literal.?;
            code.alignment = @max(code.alignment, @as(u32, @intCast(literal.alignment.toByteUnits())));
            const pos = code.bytes.items.len;
            try code.bytes.appendNTimes(gpa, 0, literal.alignment.forward(pos) - pos);
            offset.* = @intCast(code.bytes.items.len);
            literal.write(key.imm, try code.bytes.addManyAsSlice(gpa, literal.bytes));
        }
        for (self.sites.items) |site| {
            const displacement = @as(i64, self.values.values()[site.index]) - site.origin;
            std.mem.writeInt(i32, code.bytes.items[site.at..][0..4], @intCast(displacement), .little);
        }
        code.literal_bytes = @intCast(code.bytes.items.len - start);
    }
};

const window = 32;

fn fill(bytes: usize) spec.Inst {
    const rax: spec.Mem = .{ .base = 0 };
    const both: spec.Mem = .{ .base = 0, .index = 0 };
    return switch (@min(bytes, 8)) {
        1, 2 => .init(.nop, &.{}),
        3, 6 => .init(.nop_m, &.{.{ .mem = rax }}),
        4 => .init(.nop_m, &.{.{ .mem = both }}),
        5 => .init(.nop_m, &.{.{ .mem = .{ .base = 0, .index = 0, .disp = 1 } }}),
        7 => .init(.nop_m, &.{.{ .mem = .{ .base = 0, .wide = true } }}),
        else => .init(.nop_m, &.{.{ .mem = .{ .base = 0, .index = 0, .wide = true } }}),
    };
}

const Plan = struct {
    blocks: layout.Plan,
    closes: []const u32,
    threaded: []const bool = &.{},
    offsets: ?[]const u32 = null,
    sites: ?[]const u32 = null,
};

const Emitter = struct {
    gpa: Allocator,
    f: *const mcfg.Function,
    a: *const mcfg.Allocation,
    code: *Code,
    fixups: std.ArrayList(Fixup) = .empty,
    literals: Literals = .{},
    unique_tables: std.ArrayList(UniqueTable) = .empty,
    table_sites: std.ArrayList(TableSite) = .empty,
    table_targets: std.ArrayList(u32) = .empty,
    table_of: []u32 = &.{},
    threaded: []const bool = &.{},
    has_locs: bool = false,
    saved: std.ArrayList(GPR) = .empty,
    saved_xmms: std.ArrayList(u4) = .empty,
    frame_bytes: u32 = 0,
    objects_base: i32 = 0,
    slots_base: u32 = 0,
    xmm_save_base: u32 = 0,
    win64_frame: bool = false,
    win64_push_count: u32 = 0,
    plan: *const Plan = undefined,
    sites: std.ArrayList(u32) = .empty,
    emitted: []bool = &.{},
    pads: []u32 = &.{},
    pos: u32 = 0,
    slot: Slot = .word,
    profile: Profile = .x86_64_v2,
    dirty_in: []const bool = &.{},
    ymm_dirty: bool = false,
    options: EncodeOptions = .{},
    effective_fp: bool = true,
    cfi: layout.Cfi = .{ .code_align = 1 },
    cfi_cfa_off: u32 = 8,
    cfi_need_restore: bool = false,

    fn dwarfReg(r: GPR) u8 {
        return switch (r) {
            .rax => 0,
            .rdx => 1,
            .rcx => 2,
            .rbx => 3,
            .rsi => 4,
            .rdi => 5,
            .rbp => 6,
            .rsp => 7,
            .r8 => 8,
            .r9 => 9,
            .r10 => 10,
            .r11 => 11,
            .r12 => 12,
            .r13 => 13,
            .r14 => 14,
            .r15 => 15,
        };
    }

    fn cfiAt(self: *Emitter) !void {
        try self.cfi.advance(self.gpa, &self.code.unwind, @intCast(self.code.bytes.items.len));
    }

    fn slotMem(self: *const Emitter, slot: u32) Mem {
        if (self.win64_frame) {
            return Mem.baseDisp(@backingInt(GPR.rbp), @intCast(self.slots_base + self.slot.bytes() * slot));
        }
        if (!self.effective_fp) {
            return Mem.baseDisp(@backingInt(GPR.rsp), @intCast(self.slots_base + self.slot.bytes() * slot));
        }
        const offset: i32 = @intCast(self.slotsEnd(slot + 1));
        return Mem.baseDisp(@backingInt(GPR.rbp), -offset);
    }

    fn slotsEnd(self: *const Emitter, count: u32) u32 {
        const saved: u32 = @intCast(8 * self.saved.items.len);
        return std.mem.alignForward(u32, saved, self.slot.bytes()) + self.slot.bytes() * count;
    }

    fn classOf(self: *const Emitter, loc: Location) u8 {
        return switch (loc) {
            .reg => |r| r.class,
            .slot => |k| self.a.slot_classes[k],
        };
    }

    fn emitGlobalAddr(self: *Emitter, dst: Location, op: Op, block: u32, imm: i64) !void {
        const locs = [1]Location{dst};
        if (self.options.symbol_mode == .direct_far) {
            const start = self.code.bytes.items.len;
            try self.emit(.mov_r64_imm64, &.{ self.value(dst), .{ .imm = 0 } });
            try self.relocate(start, .mov_r64_imm64, 1, .{ .param = 0, .kind = .absolute, .check = false }, imm);
        } else if (self.options.symbol_mode == .direct_near) {
            const start = self.code.bytes.items.len;
            try self.emit(.mov_r32_imm32, &.{ self.value(dst), .{ .imm = 0 } });
            try self.relocate(start, .mov_r32_imm32, 1, .{ .param = 0, .kind = .absolute, .check = true }, imm);
        } else {
            switch (op) {
                .got_addr => try self.template(if (self.options.static) .global_addr else .got_addr, block, imm, &locs),
                .global_addr => try self.template(.global_addr, block, imm, &locs),
                else => unreachable,
            }
        }
    }

    fn emitRemat(self: *Emitter, dst: Location, inst_id: u32) !void {
        self.code.moves += 1;
        const data = self.f.insts[inst_id];
        const op: Op = @fromBackingInt(data.opcode);
        const locs = [1]Location{dst};
        if (!isRemat(op)) unreachable;
        if (op == .global_addr) return self.emitGlobalAddr(dst, op, 0, data.imm);
        try self.template(op, 0, data.imm, &locs);
    }

    fn move(self: *Emitter, dst: Location, src: mcfg.alloc.Source) !void {
        if (src == .remat) return self.emitRemat(dst, src.remat);
        const src_loc = src.toLocation();
        if (dst.eql(src_loc)) return;
        self.code.moves += 1;
        const to = self.value(dst);
        const from = self.value(src_loc);
        const cls = self.classOf(dst);
        const id: spec.Id = if (cls == gpr)
            (if (dst == .reg and src_loc == .slot) .mov_r64_rm64 else .mov_rm64_r64)
        else if (cls == mask)
            (if (dst == .reg) .kmovq_k_km64 else .kmovq_m64_k)
        else switch (self.profile) {
            .x86_64_v2 => if (dst == .reg) switch (src_loc) {
                .reg => .movaps_x_xm128,
                .slot => switch (self.slot) {
                    .word => .movq_x_rm64,
                    else => .movups_x_xm128,
                },
            } else switch (self.slot) {
                .word => .movq_rm64_x,
                else => .movups_m128_x,
            },
            .x86_64_v3 => if (dst == .reg) switch (src_loc) {
                .reg => if (self.slot == .wide256) .vmovaps_y_ym256 else .vmovaps_x_xm128,
                .slot => switch (self.slot) {
                    .word => .vmovq_x_rm64,
                    .whole => .vmovups_x_xm128,
                    else => .vmovups_y_ym256,
                },
            } else switch (self.slot) {
                .word => .vmovq_rm64_x,
                .whole => .vmovups_m128_x,
                else => .vmovups_m256_y,
            },
            .x86_64_v4 => if (dst == .reg) switch (src_loc) {
                .reg => switch (self.slot) {
                    .word, .whole => .vmovups_x_xm128_evex,
                    .wide256 => .vmovups_y_ym256_evex,
                    .wide512 => .vmovups_z_zm512_evex,
                },
                .slot => switch (self.slot) {
                    .word => .vmovq_x_rm64_evex,
                    .whole => .vmovups_x_xm128_evex,
                    .wide256 => .vmovups_y_ym256_evex,
                    .wide512 => .vmovups_z_zm512_evex,
                },
            } else switch (self.slot) {
                .word => .vmovq_rm64_x_evex,
                .whole => .vmovups_m128_x_evex,
                .wide256 => .vmovups_m256_y_evex,
                .wide512 => .vmovups_m512_z_evex,
            },
        };
        if (self.profile != .x86_64_v2 and cls == xmm and (self.slot == .wide256 or self.slot == .wide512)) {
            self.ymm_dirty = true;
        }
        try self.emit(id, &.{ to, from });
    }

    fn moves(self: *Emitter, list: []const mcfg.alloc.Move) !void {
        for (list) |m| try self.move(m.dst, m.src);
    }

    fn reaches(self: *const Emitter, to: u32, site: u32) bool {
        if (self.emitted[to]) {
            const reach = @as(i64, self.code.block_offsets[to]) - (@as(i64, site) + 2);
            if (reach < -128) return false;
            if (!self.open(to)) return true;
        }
        const offsets = self.plan.offsets orelse return false;
        const sites = self.plan.sites orelse return false;
        const reach = @as(i64, offsets[to]) - (@as(i64, sites[self.sites.items.len]) + 2);
        return reach >= -128 and reach <= 127;
    }

    fn open(self: *const Emitter, to: u32) bool {
        if (!self.options.align_loops) return false;
        const to_pos = self.plan.blocks.rank[to];
        for (self.plan.closes[to_pos + 1 .. self.pos + 1]) |last| {
            if (last > self.pos) return true;
        }
        return false;
    }

    fn settle(self: *Emitter, head: u32) !void {
        const code = self.code;
        const head_pos = self.plan.blocks.rank[head];
        const start = code.block_offsets[head];
        const size: u32 = @intCast(code.bytes.items.len - start);
        var pad: u32 = 0;
        if (self.plan.offsets == null) {
            var least = size;
            for (self.fixups.items) |fixup| {
                if (fixup.at >= start and !fixup.short) least -|= 4;
            }
            for (self.pads[head_pos + 1 .. self.pos + 1]) |inside| least -|= inside;
            if (least >= window) return;
            pad = @min(window - 1, size);
        } else {
            if (size >= window) return;
            code.alignment = window;
            if (start % window + size < window) return;
            pad = window - start % window;
        }
        const into = try code.bytes.addManyAt(self.gpa, start, pad);
        var at: usize = 0;
        while (at < pad) {
            const nop = try spec.encode(fill(pad - at));
            @memcpy(into[at..][0..nop.len], nop.slice());
            at += nop.len;
        }
        self.pads[head_pos] += pad;
        for (self.plan.blocks.order[head_pos .. self.pos + 1]) |b| code.block_offsets[b] += pad;
        for (self.fixups.items) |*fixup| {
            if (fixup.at >= start) fixup.at += pad;
        }
        for (self.literals.sites.items) |*site| {
            if (site.at >= start) {
                site.at += pad;
                site.origin += pad;
            }
        }
        for (self.table_sites.items) |*t| {
            if (t.lea >= start) t.lea += pad;
            if (t.jump >= start) t.jump += pad;
        }
        for (self.sites.items) |*site| {
            if (site.* >= start) site.* += pad;
        }
        for (code.relocs.items) |*reloc| {
            if (reloc.offset >= start) reloc.offset += pad;
        }
    }

    fn transfer(self: *Emitter, cond: ?Condition, block: u32) !void {
        const to = self.plan.blocks.forward[block];
        const site: u32 = @intCast(self.code.bytes.items.len);
        const short = self.reaches(to, site);
        if (self.options.short_branches or self.options.align_loops) try self.sites.append(self.gpa, site);
        if (short) {
            try self.transferTo(.jcc_rel8, .jmp_rel8, cond);
            try self.fixups.append(self.gpa, .{ .at = @intCast(self.code.bytes.items.len - 1), .block = to, .short = true });
        } else {
            try self.transferTo(.jcc_rel32, .jmp_rel32, cond);
            try self.fixups.append(self.gpa, .{ .at = @intCast(self.code.bytes.items.len - 4), .block = to, .short = false });
        }
        if (self.options.align_loops and self.emitted[to] and self.plan.closes[self.plan.blocks.rank[to]] == self.pos + 1) try self.settle(to);
    }

    fn transferTo(self: *Emitter, conditional: spec.Id, always: spec.Id, cond: ?Condition) !void {
        if (cond) |c| return self.emit(conditional, &.{ .{ .rel = 0 }, .{ .cond = c } });
        try self.emit(always, &.{.{ .rel = 0 }});
    }

    fn jump(self: *Emitter, block: u32) !void {
        try self.transfer(null, block);
    }

    fn jcc(self: *Emitter, cond: Condition, block: u32) !void {
        try self.transfer(cond, block);
    }

    fn following(self: *const Emitter, block: u32) u32 {
        return self.plan.blocks.following(block);
    }

    fn prologue(self: *Emitter) !void {
        var used: u16 = 0;
        var used_xmm: u16 = 0;
        for (self.f.insts, 0..) |data, i| {
            if (self.a.isElided(@intCast(i))) continue;
            for (self.a.operand_locs[data.operands.start..data.operands.end()]) |loc| self.markUsed(&used, &used_xmm, loc);
        }
        for (self.a.moves) |m| {
            if (m.src == .reg) self.markUsed(&used, &used_xmm, .{ .reg = m.src.reg });
            self.markUsed(&used, &used_xmm, m.dst);
        }
        if (self.f.win64_unwind or self.f.seh_unwind) {
            self.win64_frame = true;
            const gpr_mask: u16 = if (self.f.preserved_gpr_mask != 0)
                self.f.preserved_gpr_mask & ~((@as(u16, 1) << @backingInt(GPR.rsp)) | (@as(u16, 1) << @backingInt(GPR.rbp)))
            else
                (@as(u16, 1) << @backingInt(GPR.rbx)) | (@as(u16, 1) << @backingInt(GPR.rdi)) | (@as(u16, 1) << @backingInt(GPR.rsi)) |
                    (@as(u16, 1) << @backingInt(GPR.r12)) | (@as(u16, 1) << @backingInt(GPR.r13)) | (@as(u16, 1) << @backingInt(GPR.r14)) | (@as(u16, 1) << @backingInt(GPR.r15));
            for (0..16) |k| {
                const bit = @as(u16, 1) << @intCast(k);
                if (gpr_mask & bit == 0 or self.options.pinned_mask & bit != 0) continue;
                if (used & bit != 0) try self.saved.append(self.gpa, @fromBackingInt(@as(u4, @intCast(k))));
            }
            const xmm_mask: u16 = if (self.f.preserved_xmm_mask != 0) self.f.preserved_xmm_mask else 0xffc0;
            for (6..16) |k| {
                const bit = @as(u16, 1) << @intCast(k);
                if (xmm_mask & bit == 0) continue;
                if (used_xmm & bit != 0) try self.saved_xmms.append(self.gpa, @intCast(k));
            }
            var objects: u32 = 0;
            var outgoing: u32 = 0;
            for (self.f.insts) |data| {
                const op: Op = @fromBackingInt(data.opcode);
                switch (op) {
                    .args => objects = @max(objects, @as(u32, @intCast(data.imm))),
                    .reserve => {
                        const extent: u64 = @bitCast(data.imm);
                        objects = @max(objects, @as(u32, @truncate(extent)));
                        outgoing = @max(outgoing, @as(u32, @intCast(extent >> 32)));
                    },
                    else => {},
                }
            }
            const push_count: u32 = 1 + @as(u32, @intCast(self.saved.items.len));
            self.win64_push_count = push_count;
            const area = std.mem.alignForward(u32, outgoing, 16);
            self.objects_base = @intCast(area);
            self.slots_base = std.mem.alignForward(u32, area + objects, self.slot.bytes());
            self.xmm_save_base = std.mem.alignForward(u32, self.slots_base + self.slot.bytes() * self.a.slotCount(), 16);
            const raw = self.xmm_save_base + 16 * @as(u32, @intCast(self.saved_xmms.items.len));
            const aligned_raw = std.mem.alignForward(u32, @max(raw, 8), 16);
            const stack_bytes: u32 = if (push_count % 2 == 0)
                aligned_raw + 8
            else
                @max(aligned_raw, 16);
            self.frame_bytes = stack_bytes;
            self.code.frame_bytes = 8 * push_count + stack_bytes;

            var push_offs: [8]u8 = undefined;
            try self.emit(.push_r64, &.{named(.rbp)});
            push_offs[0] = @intCast(self.code.bytes.items.len);
            for (self.saved.items, 0..) |r, idx| {
                try self.emit(.push_r64, &.{named(r)});
                push_offs[idx + 1] = @intCast(self.code.bytes.items.len);
            }
            if (stack_bytes <= 0x7f) {
                try self.emit(.sub_rm64_imm8, &.{ named(.rsp), .{ .imm = stack_bytes } });
            } else {
                try self.emit(.sub_rm64_imm32, &.{ named(.rsp), .{ .imm = stack_bytes } });
            }
            const alloc_off: u8 = @intCast(self.code.bytes.items.len);
            try self.emit(.mov_rm64_r64, &.{ named(.rbp), named(.rsp) });
            const frame_off: u8 = @intCast(self.code.bytes.items.len);
            var xmm_offs: [10]u8 = undefined;
            for (self.saved_xmms.items, 0..) |xreg, idx| {
                const disp: i32 = @intCast(self.xmm_save_base + 16 * @as(u32, @intCast(idx)));
                try self.emit(.movaps_m128_x, &.{ .{ .mem = Mem.baseDisp(@backingInt(GPR.rbp), disp) }, .{ .reg = xreg } });
                xmm_offs[idx] = @intCast(self.code.bytes.items.len);
            }
            if (self.f.seh_unwind) {
                const prologue_bytes: u8 = @intCast(self.code.bytes.items.len);
                var codes: [34]u16 = undefined;
                var slot_count: u8 = 0;
                var xi = self.saved_xmms.items.len;
                while (xi > 0) {
                    xi -= 1;
                    const xreg = self.saved_xmms.items[xi];
                    const off_units: u16 = @intCast((self.xmm_save_base + 16 * @as(u32, @intCast(xi))) / 16);
                    codes[slot_count] = @as(u16, xmm_offs[xi]) | (@as(u16, 8 | (@as(u8, xreg) << 4)) << 8);
                    codes[slot_count + 1] = off_units;
                    slot_count += 2;
                }
                codes[slot_count] = @as(u16, frame_off) | (@as(u16, 3) << 8);
                slot_count += 1;
                if (stack_bytes <= 128) {
                    const info: u8 = @intCast((stack_bytes - 8) / 8);
                    codes[slot_count] = @as(u16, alloc_off) | (@as(u16, 2 | (info << 4)) << 8);
                    slot_count += 1;
                } else if (stack_bytes < 512 * 1024) {
                    codes[slot_count] = @as(u16, alloc_off) | (@as(u16, 1) << 8);
                    codes[slot_count + 1] = @intCast(stack_bytes / 8);
                    slot_count += 2;
                } else {
                    codes[slot_count] = @as(u16, alloc_off) | (@as(u16, 1 | (1 << 4)) << 8);
                    codes[slot_count + 1] = @truncate(stack_bytes);
                    codes[slot_count + 2] = @truncate(stack_bytes >> 16);
                    slot_count += 3;
                }
                var gi = self.saved.items.len;
                while (gi > 0) {
                    gi -= 1;
                    const reg_num: u8 = @backingInt(self.saved.items[gi]);
                    codes[slot_count] = @as(u16, push_offs[gi + 1]) | (@as(u16, reg_num << 4) << 8);
                    slot_count += 1;
                }
                codes[slot_count] = @as(u16, push_offs[0]) | (@as(u16, @as(u8, @backingInt(GPR.rbp)) << 4) << 8);
                slot_count += 1;
                const padded = (slot_count + 1) & ~@as(u8, 1);
                try self.code.unwind.ensureUnusedCapacity(self.gpa, 4 + @as(usize, padded) * 2);
                self.code.unwind.appendAssumeCapacity(1);
                self.code.unwind.appendAssumeCapacity(prologue_bytes);
                self.code.unwind.appendAssumeCapacity(slot_count);
                self.code.unwind.appendAssumeCapacity(@backingInt(GPR.rbp));
                for (codes[0..slot_count]) |c| {
                    var cb: [2]u8 = undefined;
                    std.mem.writeInt(u16, &cb, c, .little);
                    self.code.unwind.appendSliceAssumeCapacity(&cb);
                }
                if (padded != slot_count) {
                    self.code.unwind.appendSliceAssumeCapacity(&.{ 0, 0 });
                }
            }
            return;
        }
        var objects: u32 = 0;
        var outgoing: u32 = 0;
        var has_calls = false;
        var has_frame_addr = false;
        for (self.f.insts) |data| {
            const op: Op = @fromBackingInt(data.opcode);
            switch (op) {
                .args => objects = @max(objects, @as(u32, @intCast(data.imm))),
                .reserve => {
                    const extent: u64 = @bitCast(data.imm);
                    objects = @max(objects, @as(u32, @truncate(extent)));
                    outgoing = @max(outgoing, @as(u32, @intCast(extent >> 32)));
                },
                .incoming_addr => if (data.imm == 0) {
                    has_frame_addr = true;
                },
                .call, .call_direct, .call_indirect, .syscall, .thread_call, .thread_call_v4, .thread_gd_call, .thread_gd_call_v4 => has_calls = true,
                else => {},
            }
        }
        const keep_fp_requested = self.options.frame_pointers or self.f.bare_entry or has_frame_addr;
        const preserved_candidates: []const GPR = if (keep_fp_requested) callee_saved_gprs else &.{ .rbx, .rbp, .r12, .r13, .r14, .r15 };
        for (preserved_candidates) |r| {
            const bit = @as(u16, 1) << @backingInt(r);
            if (self.options.pinned_mask & bit != 0) continue;
            if (used & bit != 0) try self.saved.append(self.gpa, r);
        }
        const slot_count = self.a.slotCount();
        const frameless_leaf = !self.f.bare_entry and !has_frame_addr and !has_calls and self.saved.items.len == 0 and slot_count == 0 and objects == 0 and outgoing == 0;
        self.effective_fp = keep_fp_requested and !frameless_leaf;
        if (self.effective_fp) std.debug.assert(used & (@as(u16, 1) << @backingInt(GPR.rbp)) == 0);
        self.code.bare_entry = self.f.bare_entry;
        self.cfi_cfa_off = 8;
        if (self.f.bare_entry) {
            try self.cfi.undefinedReg(self.gpa, &self.code.unwind, 16);
            try self.emit(.sub_rm64_imm8, &.{ named(.rsp), .{ .imm = 8 } });
            self.cfi_cfa_off = 16;
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, self.cfi_cfa_off);
            }
        }
        if (self.effective_fp) {
            try self.emit(.push_r64, &.{named(.rbp)});
            self.cfi_cfa_off += 8;
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, self.cfi_cfa_off);
                try self.cfi.offset(self.gpa, &self.code.unwind, 6, -@as(i32, @intCast(self.cfi_cfa_off)));
            }
            try self.emit(.mov_rm64_r64, &.{ named(.rbp), named(.rsp) });
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfaRegister(self.gpa, &self.code.unwind, 6);
            }
            for (self.saved.items, 0..) |r, k| {
                try self.emit(.push_r64, &.{named(r)});
                if (self.options.async_unwind) {
                    try self.cfiAt();
                    try self.cfi.offset(self.gpa, &self.code.unwind, dwarfReg(r), -@as(i32, @intCast(self.cfi_cfa_off + 8 * @as(u32, @intCast(k + 1)))));
                }
            }
            const saved: u32 = @intCast(8 * self.saved.items.len);
            const area = std.mem.alignForward(u32, outgoing, 16);
            const below = std.mem.alignForward(u32, self.slotsEnd(slot_count), 16) + std.mem.alignForward(u32, objects, 16) + area;
            self.objects_base = -@as(i32, @intCast(below)) + @as(i32, @intCast(area));
            const frame: u32 = below - saved;
            self.frame_bytes = frame;
            self.code.frame_bytes = 8 + below;
            if (frame != 0) {
                if (byte(frame)) {
                    try self.emit(.sub_rm64_imm8, &.{ named(.rsp), .{ .imm = frame } });
                } else {
                    try self.emit(.sub_rm64_imm32, &.{ named(.rsp), .{ .imm = frame } });
                }
            }
            if (!self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfa(self.gpa, &self.code.unwind, 6, self.cfi_cfa_off);
                try self.cfi.offset(self.gpa, &self.code.unwind, 6, -@as(i32, @intCast(self.cfi_cfa_off)));
                for (self.saved.items, 0..) |r, k| {
                    try self.cfi.offset(self.gpa, &self.code.unwind, dwarfReg(r), -@as(i32, @intCast(self.cfi_cfa_off + 8 * @as(u32, @intCast(k + 1)))));
                }
            }
            return;
        }
        const base_off = self.cfi_cfa_off;
        for (self.saved.items) |r| {
            try self.emit(.push_r64, &.{named(r)});
            self.cfi_cfa_off += 8;
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, self.cfi_cfa_off);
                try self.cfi.offset(self.gpa, &self.code.unwind, dwarfReg(r), -@as(i32, @intCast(self.cfi_cfa_off)));
            }
        }
        const saved: u32 = @intCast(8 * self.saved.items.len);
        if (slot_count == 0 and objects == 0 and outgoing == 0 and !has_calls) {
            self.frame_bytes = 0;
            self.objects_base = 0;
            self.slots_base = 0;
            self.code.frame_bytes = saved;
            if (!self.options.async_unwind and self.saved.items.len != 0) {
                try self.cfiAt();
                try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, self.cfi_cfa_off);
                for (self.saved.items, 0..) |r, k| {
                    try self.cfi.offset(self.gpa, &self.code.unwind, dwarfReg(r), -@as(i32, @intCast(base_off + 8 * @as(u32, @intCast(k + 1)))));
                }
            }
            return;
        }
        const area = std.mem.alignForward(u32, outgoing, 16);
        self.objects_base = @intCast(area);
        self.slots_base = area + std.mem.alignForward(u32, objects, self.slot.bytes());
        const raw = self.slots_base + self.slot.bytes() * slot_count;
        const pad = (16 - (raw + 8 + saved) % 16) % 16;
        const frame = raw + pad;
        self.frame_bytes = frame;
        self.code.frame_bytes = saved + frame;
        if (frame != 0) {
            if (byte(frame)) {
                try self.emit(.sub_rm64_imm8, &.{ named(.rsp), .{ .imm = frame } });
            } else {
                try self.emit(.sub_rm64_imm32, &.{ named(.rsp), .{ .imm = frame } });
            }
            self.cfi_cfa_off += frame;
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, self.cfi_cfa_off);
            }
        }
        if (!self.options.async_unwind and (self.saved.items.len != 0 or frame != 0)) {
            try self.cfiAt();
            try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, self.cfi_cfa_off);
            for (self.saved.items, 0..) |r, k| {
                try self.cfi.offset(self.gpa, &self.code.unwind, dwarfReg(r), -@as(i32, @intCast(base_off + 8 * @as(u32, @intCast(k + 1)))));
            }
        }
    }

    fn markUsed(self: *const Emitter, used: *u16, used_xmm: *u16, loc: Location) void {
        _ = self;
        switch (loc) {
            .reg => |r| if (r.class == gpr) {
                used.* |= @as(u16, 1) << @intCast(r.index);
            } else if (r.class == xmm and r.index < 16) {
                used_xmm.* |= @as(u16, 1) << @intCast(r.index);
            },
            .slot => {},
        }
    }

    fn isWideSlot(self: *const Emitter) bool {
        return self.profile != .x86_64_v2 and (self.slot == .wide256 or self.slot == .wide512);
    }

    fn isWideMove(self: *const Emitter, dst: Location, src: mcfg.alloc.Source) bool {
        if (src == .remat) return ops.usesWide(@fromBackingInt(self.f.insts[src.remat].opcode));
        const src_loc = src.toLocation();
        if (dst.eql(src_loc)) return false;
        return self.classOf(dst) == xmm and self.isWideSlot();
    }

    fn hasXmm(self: *const Emitter, locs: []const Location) bool {
        for (locs) |loc| if (self.classOf(loc) == xmm) return true;
        return false;
    }

    fn hasXmmUse(self: *const Emitter, span: mcfg.function.Span, locs: []const Location) bool {
        const ops_list = self.f.operands[span.start..span.end()];
        for (ops_list, locs) |op, loc| {
            if (op.kind == .use and self.classOf(loc) == xmm) return true;
        }
        return false;
    }

    fn hasXmmDef(self: *const Emitter, span: mcfg.function.Span, locs: []const Location) bool {
        const ops_list = self.f.operands[span.start..span.end()];
        for (ops_list, locs) |op, loc| {
            if (op.kind == .def and self.classOf(loc) == xmm) return true;
        }
        return false;
    }

    fn emitZeroupper(self: *Emitter) !void {
        try self.emit(.vzeroupper, &.{});
        self.ymm_dirty = false;
    }

    fn epilogue(self: *Emitter, locs: []const Location) !void {
        if (self.ymm_dirty and !self.hasXmm(locs)) try self.emitZeroupper();
        try self.restore();
        try self.emit(.ret, &.{});
    }

    fn restore(self: *Emitter) !void {
        if (self.win64_frame) {
            var xi = self.saved_xmms.items.len;
            while (xi > 0) {
                xi -= 1;
                const xreg = self.saved_xmms.items[xi];
                const disp: i32 = @intCast(self.xmm_save_base + 16 * @as(u32, @intCast(xi)));
                try self.emit(.movaps_x_xm128, &.{ .{ .reg = xreg }, .{ .mem = Mem.baseDisp(@backingInt(GPR.rbp), disp) } });
            }
            if (self.frame_bytes <= 0x7f) {
                try self.emit(.add_rm64_imm8, &.{ named(.rsp), .{ .imm = self.frame_bytes } });
            } else {
                try self.emit(.add_rm64_imm32, &.{ named(.rsp), .{ .imm = self.frame_bytes } });
            }
            var gi = self.saved.items.len;
            while (gi > 0) {
                gi -= 1;
                try self.emit(.pop_r64, &.{named(self.saved.items[gi])});
            }
            try self.emit(.pop_r64, &.{named(.rbp)});
            return;
        }
        if (!self.effective_fp and self.frame_bytes == 0 and self.saved.items.len == 0) return;
        const base_off: u32 = if (self.f.bare_entry) 16 else 8;
        if (self.options.async_unwind) {
            try self.cfiAt();
            try self.cfi.rememberState(self.gpa, &self.code.unwind);
            self.cfi_need_restore = true;
        }
        if (!self.effective_fp) {
            var cur_off = self.cfi_cfa_off;
            if (self.frame_bytes != 0) {
                if (byte(self.frame_bytes)) {
                    try self.emit(.add_rm64_imm8, &.{ named(.rsp), .{ .imm = self.frame_bytes } });
                } else {
                    try self.emit(.add_rm64_imm32, &.{ named(.rsp), .{ .imm = self.frame_bytes } });
                }
                cur_off -= self.frame_bytes;
                if (self.options.async_unwind) {
                    try self.cfiAt();
                    try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, cur_off);
                }
            }
            var k = self.saved.items.len;
            while (k > 0) {
                k -= 1;
                const r = self.saved.items[k];
                try self.emit(.pop_r64, &.{named(r)});
                cur_off -= 8;
                if (self.options.async_unwind) {
                    try self.cfiAt();
                    try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, cur_off);
                    try self.cfi.sameValue(self.gpa, &self.code.unwind, dwarfReg(r));
                }
            }
            return;
        }
        if (self.saved.items.len == 0) {
            try self.emit(.leave, &.{});
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfa(self.gpa, &self.code.unwind, 7, base_off);
                try self.cfi.sameValue(self.gpa, &self.code.unwind, 6);
            }
            return;
        }
        const offset: i32 = @intCast(8 * self.saved.items.len);
        try self.emit(.lea_r64_m, &.{ named(.rsp), .{ .mem = Mem.baseDisp(@backingInt(GPR.rbp), -offset) } });
        var k = self.saved.items.len;
        while (k > 0) {
            k -= 1;
            const r = self.saved.items[k];
            try self.emit(.pop_r64, &.{named(r)});
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.sameValue(self.gpa, &self.code.unwind, dwarfReg(r));
            }
        }
        try self.emit(.pop_r64, &.{named(.rbp)});
        if (self.options.async_unwind) {
            try self.cfiAt();
            try self.cfi.defCfa(self.gpa, &self.code.unwind, 7, base_off);
            try self.cfi.sameValue(self.gpa, &self.code.unwind, 6);
        }
    }

    fn emit(self: *Emitter, id: spec.Id, values: []const spec.Value) !void {
        const bytes = try spec.encode(spec.Inst.init(id, values));
        try self.code.bytes.appendSlice(self.gpa, bytes.slice());
        self.code.instructions += 1;
    }

    fn locations(self: *const Emitter, i: u32) []const Location {
        const span = self.f.insts[i].operands;
        return self.a.operand_locs[span.start..span.end()];
    }

    fn arithmetic(op: Op) bool {
        return switch (op) {
            .alu_add, .alu_sub, .alu_imul, .alu_xor, .alu_or, .alu_and => true,
            else => false,
        };
    }

    fn foldIncoming(self: *Emitter, i: u32, end: u32) !bool {
        const load = self.f.insts[i];
        if (self.f.blocks.len != 1 or self.f.insts[end - 1].opcode != @backingInt(Op.ret) or end - i < 4) return false;
        const c = i + 1;
        const j = i + 2;
        const k = i + 3;
        if (self.f.insts[k].opcode != @backingInt(Op.incoming_load_8) or self.a.isElided(k)) return false;
        if (self.a.gapMoves(k).len != 0 or self.f.insts[k].flags != .none) return false;
        const op: Op = @fromBackingInt(self.f.insts[j].opcode);
        if (self.f.insts[c].opcode != @backingInt(Op.copy) or !arithmetic(op)) return false;
        if (self.a.isElided(j) or self.a.gapMoves(c).len != 0 or self.a.gapMoves(j).len != 0) return false;
        if (self.f.loc(i) != 0 or self.f.loc(c) != 0) return false;
        if (load.flags != .none or self.f.insts[c].flags != .none or self.f.insts[j].flags == .use) return false;
        for (self.f.insts[i .. k + 1]) |data| if (data.predicated or data.clobbers.len != 0) return false;
        if (!self.a.isElided(c) and !self.locations(c)[0].eql(self.locations(c)[1])) return false;
        const temp = self.locations(i)[0];
        const locs = self.locations(j);
        if (temp != .reg or temp.reg.class != gpr or locs[0] != .reg or temp.eql(locs[0])) return false;
        if (std.mem.indexOfScalar(GPR, caller_saved_gprs, @fromBackingInt(gprReg(temp))) == null) return false;
        if (!locs[0].eql(locs[1]) or !locs[2].eql(temp)) return false;
        const loaded = self.f.instOperands(i)[0].vreg;
        if (self.f.instOperands(j)[2].vreg != loaded or self.f.instOperands(c)[1].vreg == loaded) return false;
        if (self.f.instOperands(j)[1].vreg != self.f.instOperands(c)[0].vreg) return false;
        if (!self.locations(k)[0].eql(temp)) return false;
        const addr = comptime ops.def(.incoming_load_8).?.forms[0].template.steps[0].args[1].address;
        const id = ops.defRuntime(op).?.forms[0].template.steps[0].id;
        try self.code.mark(self.gpa, self.f, j);
        try self.emit(id, &.{ self.value(locs[0]), .{ .mem = self.address(.incoming_load_8, addr, load.imm, &.{}) } });
        return true;
    }

    fn instruction(self: *Emitter, block: u32, i: u32) !void {
        const op: Op = @fromBackingInt(self.f.insts[i].opcode);
        if (op == .jump) return self.leave(block);
        try self.emitNonJump(block, i);
    }

    fn emitNonJump(self: *Emitter, block: u32, i: u32) !void {
        const data = self.f.insts[i];
        const span = data.operands;
        const locs = self.a.operand_locs[span.start..span.end()];
        const op: Op = @fromBackingInt(data.opcode);
        switch (op) {
            .copy => try self.move(locs[0], mcfg.alloc.Source.fromLocation(locs[1])),
            .args, .reserve => {},
            .jump => unreachable,
            .ret => try self.epilogue(locs),
            .call => {
                if (self.ymm_dirty and !self.hasXmmUse(span, locs)) try self.emitZeroupper();
                try self.emit(.mov_r64_imm64, &.{ named(.r11), .{ .imm = data.imm } });
                try self.emit(.call_rm64, &.{named(.r11)});
                if (self.isWideSlot() and self.hasXmmDef(span, locs)) self.ymm_dirty = true;
            },
            .call_direct => {
                if (self.ymm_dirty and !self.hasXmmUse(span, locs)) try self.emitZeroupper();
                if (self.options.symbol_mode == .direct_far) {
                    const start = self.code.bytes.items.len;
                    try self.emit(.mov_r64_imm64, &.{ named(.r11), .{ .imm = 0 } });
                    try self.relocate(start, .mov_r64_imm64, 1, .{ .param = 0, .kind = .absolute, .check = false }, data.imm);
                    try self.emit(.call_rm64, &.{named(.r11)});
                } else {
                    const start = self.code.bytes.items.len;
                    try self.emit(.call_rel32, &.{.{ .rel = 0 }});
                    try self.relocate(start, .call_rel32, 0, .{ .param = 0, .kind = .relative }, data.imm);
                }
                if (self.isWideSlot() and self.hasXmmDef(span, locs)) self.ymm_dirty = true;
            },
            .call_indirect => {
                if (self.ymm_dirty and !self.hasXmmUse(span, locs)) try self.emitZeroupper();
                try self.emit(.call_rm64, &.{self.value(locs[locs.len - 1])});
                if (self.isWideSlot() and self.hasXmmDef(span, locs)) self.ymm_dirty = true;
            },
            .syscall => try self.emit(.syscall, &.{}),
            .nop_imm32 => try self.emit(.nop_m, &.{.{ .mem = .{ .base = 0, .index = 0, .disp = @intCast(data.imm), .wide = true } }}),
            .pause => try self.emit(.pause, &.{}),
            .thread_call, .thread_call_v4 => {
                try self.template(.thread_descriptor, block, ops.pack(.thread_descriptor, &.{data.imm}), &.{.{ .reg = .{ .class = gpr, .index = ops.rdi } }});
                try self.emit(.call_rm64, &.{.{ .mem = .baseDisp(ops.rdi, 0) }});
            },
            .thread_gd_call, .thread_gd_call_v4 => {
                if (self.ymm_dirty) try self.emitZeroupper();
                const lea_start = self.code.bytes.items.len;
                try self.emit(.tlsgd_lea_r64_m, &.{ named(.rdi), .{ .mem = .{ .rip = true } } });
                try self.relocate(lea_start, .tlsgd_lea_r64_m, 1, .{ .param = 0, .kind = .relative, .got = false, .thread = true }, data.imm);
                const call_start = self.code.bytes.items.len;
                try self.emit(.tlsgd_call_rel32, &.{.{ .rel = 0 }});
                try self.relocate(call_start, .tlsgd_call_rel32, 0, .{ .param = 0, .kind = .relative }, cache_mod.tls_get_addr_sym);
            },
            .jmp_indirect => {
                if (self.ymm_dirty and !self.hasXmm(locs)) try self.emitZeroupper();
                try self.restore();
                try self.emit(.jmp_rm64, &.{.{ .reg = tail_target }});
            },
            .jmp_direct => {
                if (self.ymm_dirty and !self.hasXmm(locs)) try self.emitZeroupper();
                try self.restore();
                if (self.options.symbol_mode == .direct_far) {
                    const start = self.code.bytes.items.len;
                    try self.emit(.mov_r64_imm64, &.{ named(.r11), .{ .imm = 0 } });
                    try self.relocate(start, .mov_r64_imm64, 1, .{ .param = 0, .kind = .absolute, .check = false }, data.imm);
                    try self.emit(.jmp_rm64, &.{named(.r11)});
                } else {
                    const start = self.code.bytes.items.len;
                    try self.emit(.jmp_rel32, &.{.{ .rel = 0 }});
                    try self.relocate(start, .jmp_rel32, 0, .{ .param = 0, .kind = .relative }, data.imm);
                }
            },
            .jump_table => try self.jumpTable(block, locs[0]),
            .cmp32_imm_jcc3 => {
                if (data.imm == 0) {
                    try self.emit(.test_rm32_r32, &.{ self.value(locs[0]), self.value(locs[0]) });
                } else if (byte(data.imm)) {
                    try self.emit(.cmp_rm32_imm8, &.{ self.value(locs[0]), .{ .imm = data.imm } });
                } else {
                    try self.emit(.cmp_rm32_imm32, &.{ self.value(locs[0]), .{ .imm = data.imm } });
                }
                try self.branch3(block);
            },
            .got_addr, .global_addr => |o| try self.emitGlobalAddr(locs[0], o, block, data.imm),
            else => |o| try self.template(o, block, data.imm, locs),
        }
    }

    fn template(self: *Emitter, op: Op, block: u32, imm: i64, locs: []const Location) !void {
        if (self.profile != .x86_64_v2 and ops.usesWide(op)) self.ymm_dirty = true;
        const d = ops.defRuntime(op).?;
        for (d.forms[0 .. d.forms.len - 1]) |form| {
            if (registers(locs)) return self.steps(op, form.template, block, imm, locs);
        }
        return self.steps(op, d.forms[d.forms.len - 1].template, block, imm, locs);
    }

    fn registers(locs: []const Location) bool {
        for (locs) |loc| if (loc != .reg) return false;
        return true;
    }

    fn steps(self: *Emitter, op: Op, t: spec.Template, block: u32, imm: i64, locs: []const Location) !void {
        var passing: ?usize = null;
        for (t.steps) |s| {
            const e = spec.describe(s.id);
            const branches = for (s.args) |arg| {
                if (arg == .target) break true;
            } else false;
            if (branches) {
                const cond = for (s.args, e.operands) |arg, operand| {
                    if (operand.kind == .condition) break arg.imm;
                } else unreachable;
                try self.branch(block, @fromBackingInt(@as(u4, @intCast(immediate(op, cond, imm)))));
            } else {
                var values: [spec.max_operands]spec.Value = @splat(.none);
                for (s.args, e.operands, 0..) |arg, operand, k| values[k] = switch (arg) {
                    .read, .write, .clear => |n| self.value(locs[n]),
                    .rw => |rw| self.value(locs[rw.write]),
                    .register, .reserved => |r| .{ .reg = @intCast(r.index) },
                    .address => |a| .{ .mem = self.address(op, a, imm, locs) },
                    .imm => |v| switch (operand.kind) {
                        .condition => .{ .cond = @fromBackingInt(@as(u4, @intCast(immediate(op, v, imm)))) },
                        .relative => .{ .rel = @intCast(immediate(op, v, imm)) },
                        else => .{ .imm = immediate(op, v, imm) },
                    },
                    .target => unreachable,
                    .past => .{ .rel = 0 },
                };
                var id = s.id;
                if ((id == .cmp_rm64_imm8 or id == .cmp_rm32_imm8) and values[0] == .reg and values[1] == .imm and values[1].imm == 0 and symbolOf(s.args[1]) == null) {
                    id = if (id == .cmp_rm64_imm8) .test_rm64_r64 else .test_rm32_r32;
                    values[1] = values[0];
                }
                const start = self.code.bytes.items.len;
                const bytes = try spec.encode(.{ .id = id, .operands = values });
                try self.code.bytes.appendSlice(self.gpa, bytes.slice());
                self.code.instructions += 1;
                for (s.args) |arg| if (arg == .past) {
                    passing = self.code.bytes.items.len;
                };
                for (s.args, 0..) |arg, k| if (symbolOf(arg)) |sym| {
                    if (ops.defRuntime(op).?.literal != null) {
                        try self.literals.reference(self.gpa, op, imm, @intCast(start), spec.relocationAt(s.id, k, sym, bytes.len));
                    } else {
                        try self.relocate(start, s.id, k, sym, ops.unpackRuntime(op, sym.param, imm));
                    }
                };
            }
        }
        if (passing) |at| {
            self.code.bytes.items[at - 1] = @intCast(self.code.bytes.items.len - at);
        }
    }

    fn relocate(self: *Emitter, start: usize, id: spec.Id, operand: usize, symbol: isa.machine.Symbol, id_value: i64) !void {
        const len: u8 = @intCast(self.code.bytes.items.len - start);
        try self.code.relocs.append(self.gpa, .{ .offset = @intCast(start), .symbol = @intCast(id_value), .site = spec.relocationAt(id, operand, symbol, len), .branch = spec.describe(id).control.branches() });
    }

    fn symbolOf(arg: isa.machine.Arg) ?isa.machine.Symbol {
        return switch (arg) {
            .imm => |v| if (v == .symbol) v.symbol else null,
            .address => |a| if (a.disp == .symbol) a.disp.symbol else null,
            else => null,
        };
    }

    fn immediate(op: Op, v: isa.machine.Imm, imm: i64) i64 {
        return switch (v) {
            .literal => |n| n,
            .param => |k| ops.unpackRuntime(op, k, imm),
            .symbol => 0,
        };
    }

    fn reg(loc: Location) u5 {
        return @intCast(loc.reg.index);
    }

    fn gprReg(loc: Location) u4 {
        return @intCast(loc.reg.index);
    }

    fn named(r: GPR) spec.Value {
        return .{ .reg = @backingInt(r) };
    }

    fn value(self: *const Emitter, loc: Location) spec.Value {
        return switch (loc) {
            .reg => .{ .reg = reg(loc) },
            .slot => |k| .{ .mem = self.slotMem(k) },
        };
    }

    fn address(self: *const Emitter, op: Op, a: isa.machine.Address, imm: i64, locs: []const Location) spec.Mem {
        var m: spec.Mem = .{ .segment = a.segment, .scale = @fromBackingInt(@as(u2, @intCast(a.scale))), .disp = @intCast(immediate(op, a.disp, imm)) };
        if (a.base) |b| switch (b) {
            .operand => |n| m.base = gprReg(locs[n]),
            .register => |r| {
                if (self.win64_frame and r.index == 5) {
                    m.base = 5;
                    m.disp += @as(i32, @intCast(self.frame_bytes + 8 * self.win64_push_count)) - 8;
                } else if (!self.effective_fp and r.index == 5) {
                    m.base = 4;
                    m.disp += @as(i32, @intCast(self.frame_bytes + 8 * @as(u32, @intCast(self.saved.items.len)))) - 8;
                } else {
                    m.base = @intCast(r.index);
                }
            },
            .pc => m.rip = true,
            .frame => {
                m.base = if (self.win64_frame or self.effective_fp) 5 else 4;
                m.disp += self.objects_base;
            },
        };
        if (a.index) |n| m.index = gprReg(locs[n]);
        return m;
    }

    fn leave(self: *Emitter, block: u32) !void {
        const f = self.f;
        const edge_index = f.blocks[block].succs.start;
        try self.moves(self.a.edgeMoves(edge_index));
        const target_block = self.plan.blocks.forward[f.edges[edge_index].target];
        if (target_block == self.following(block)) return;
        if (self.threaded.len != 0 and self.threaded[target_block]) {
            try self.moves(layout.entryMoves(f, self.a, target_block));
            const tb = f.blocks[target_block];
            for (tb.insts.start..tb.insts.end()) |i| {
                if (self.a.isElided(@intCast(i))) {
                    try self.moves(self.a.gapMoves(@intCast(i)));
                    continue;
                }
                if (self.has_locs) try self.code.mark(self.gpa, f, @intCast(i));
                try self.moves(self.a.gapMoves(@intCast(i)));
                try self.emitNonJump(target_block, @intCast(i));
            }
            return;
        }
        try self.jump(target_block);
    }

    fn branch(self: *Emitter, block: u32, cond: Condition) !void {
        const succs = self.f.blockSuccs(block);
        const taken = self.plan.blocks.forward[succs[0].target];
        const other = self.plan.blocks.forward[succs[1].target];
        const next = self.following(block);
        if (taken == next) {
            try self.jcc(cond.inverse(), other);
        } else {
            try self.jcc(cond, taken);
            if (other != next) try self.jump(other);
        }
    }

    fn jumpTable(self: *Emitter, block: u32, index: Location) !void {
        const succs = self.f.blockSuccs(block);
        const span: i64 = @intCast(succs.len - 1);
        if (byte(span)) {
            try self.emit(.cmp_rm64_imm8, &.{ self.value(index), .{ .imm = span } });
        } else {
            try self.emit(.cmp_rm64_imm32, &.{ self.value(index), .{ .imm = span } });
        }
        try self.jcc(.ae, succs[0].target);
        var lea: u32 = undefined;
        var site: u32 = undefined;
        if (self.options.static and !self.options.optimize_for_size) {
            site = @intCast(self.code.bytes.items.len);
            try self.emit(.jmp_rm64, &.{.{ .mem = .{ .index = gprReg(index), .scale = .eight } }});
            lea = @intCast(self.code.bytes.items.len - 4);
        } else {
            try self.emit(.lea_r64_m, &.{ named(.r11), .{ .mem = .{ .rip = true } } });
            lea = @intCast(self.code.bytes.items.len - 4);
            try self.emit(.movsxd_r64_rm32, &.{ named(.r10), .{ .mem = Mem.baseIndex(@backingInt(GPR.r11), gprReg(index), .four, 0) } });
            try self.emit(.add_r64_rm64, &.{ named(.r11), named(.r10) });
            site = @intCast(self.code.bytes.items.len);
            try self.emit(.jmp_rm64, &.{named(.r11)});
        }
        const unique_idx: u32 = if (self.table_of[block] != std.math.maxInt(u32))
            self.table_of[block]
        else blk: {
            const first: u32 = @intCast(self.table_targets.items.len);
            for (succs[1..]) |s| try self.table_targets.append(self.gpa, self.plan.blocks.forward[s.target]);
            const idx: u32 = @intCast(self.unique_tables.items.len);
            try self.unique_tables.append(self.gpa, .{ .block = block, .first = first, .count = @intCast(succs.len - 1) });
            self.table_of[block] = idx;
            break :blk idx;
        };
        try self.table_sites.append(self.gpa, .{ .lea = lea, .jump = site, .unique = unique_idx });
    }

    fn computeDirtyIn(self: *const Emitter) ![]bool {
        if (self.profile == .x86_64_v2 or self.f.blocks.len == 0) return &.{};
        const n = self.f.blocks.len;
        var any_wide = false;
        const entry_wide = self.isWideSlot() and (self.f.wide_entry or blk: {
            const b0 = self.f.blocks[0];
            for (b0.insts.start..b0.insts.end()) |i| {
                const data = self.f.insts[i];
                if (@as(Op, @fromBackingInt(data.opcode)) == .args) {
                    const locs = self.a.operand_locs[data.operands.start..data.operands.end()];
                    if (self.hasXmm(locs)) break :blk true;
                }
            }
            break :blk false;
        });
        if (entry_wide) any_wide = true;
        if (!any_wide) {
            for (self.f.insts) |data| {
                const op: Op = @fromBackingInt(data.opcode);
                if (ops.usesWide(op)) {
                    any_wide = true;
                    break;
                }
            }
        }
        if (!any_wide and self.isWideSlot()) {
            for (self.a.moves) |m| {
                if (self.isWideMove(m.dst, m.src)) {
                    any_wide = true;
                    break;
                }
            }
        }
        if (!any_wide) return &.{};
        const dirty_in = try self.gpa.alloc(bool, n);
        errdefer self.gpa.free(dirty_in);
        const gen = try self.gpa.alloc(bool, n);
        defer self.gpa.free(gen);
        const kill = try self.gpa.alloc(bool, n);
        defer self.gpa.free(kill);
        @memset(dirty_in, false);
        dirty_in[0] = entry_wide;
        for (self.f.blocks, 0..) |blk_data, b_idx| {
            var dirty = false;
            var cleared = false;
            for (layout.entryMoves(self.f, self.a, @intCast(b_idx))) |m| {
                if (self.isWideMove(m.dst, m.src)) dirty = true;
            }
            for (blk_data.insts.start..blk_data.insts.end()) |i| {
                for (self.a.gapMoves(@intCast(i))) |m| {
                    if (self.isWideMove(m.dst, m.src)) dirty = true;
                }
                if (self.a.isElided(@intCast(i))) continue;
                const data = self.f.insts[i];
                const span = data.operands;
                const locs = self.a.operand_locs[span.start..span.end()];
                const op: Op = @fromBackingInt(data.opcode);
                switch (op) {
                    .copy => if (self.isWideMove(locs[0], mcfg.alloc.Source.fromLocation(locs[1]))) {
                        dirty = true;
                    },
                    .jump => {
                        const edge_index = blk_data.succs.start;
                        for (self.a.edgeMoves(edge_index)) |m| {
                            if (self.isWideMove(m.dst, m.src)) dirty = true;
                        }
                    },
                    .call, .call_direct, .call_indirect => {
                        if (!self.hasXmmUse(span, locs)) {
                            dirty = false;
                            cleared = true;
                        }
                        if (self.isWideSlot() and self.hasXmmDef(span, locs)) dirty = true;
                    },
                    else => if (ops.usesWide(op)) {
                        dirty = true;
                    },
                }
            }
            gen[b_idx] = dirty;
            kill[b_idx] = cleared and !dirty;
        }
        var changed = true;
        while (changed) {
            changed = false;
            for (0..n) |b_idx| {
                if (!(gen[b_idx] or (dirty_in[b_idx] and !kill[b_idx]))) continue;
                for (self.f.blockSuccs(@intCast(b_idx))) |s| {
                    if (!dirty_in[s.target]) {
                        dirty_in[s.target] = true;
                        changed = true;
                    }
                }
            }
        }
        return dirty_in;
    }

    fn branch3(self: *Emitter, block: u32) !void {
        const succs = self.f.blockSuccs(block);
        const gt = self.plan.blocks.forward[succs[0].target];
        const eq = self.plan.blocks.forward[succs[1].target];
        const lt = self.plan.blocks.forward[succs[2].target];
        const next = self.following(block);
        if (gt == next) {
            try self.jcc(.e, eq);
            try self.jcc(.l, lt);
        } else if (eq == next) {
            try self.jcc(.g, gt);
            try self.jcc(.l, lt);
        } else if (lt == next) {
            try self.jcc(.g, gt);
            try self.jcc(.e, eq);
        } else {
            try self.jcc(.g, gt);
            try self.jcc(.e, eq);
            try self.jump(lt);
        }
    }
};

pub const Slot = layout.Slot;

pub fn encode(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation) !Code {
    return encodeWithOptions(gpa, f, a, .{});
}

pub fn encodeSlots(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, slot: Slot) !Code {
    return encodeWithOptions(gpa, f, a, .{ .slot = slot });
}

pub fn encodeStatic(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, slot: Slot) !Code {
    return encodeWithOptions(gpa, f, a, .{ .slot = slot, .static = true });
}

pub fn encodeConfigured(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, cfg: layout.EncodeConfig) !Code {
    return encodeWithOptions(gpa, f, a, .{
        .slot = cfg.slot,
        .frame_pointers = cfg.frame_pointers,
        .async_unwind = cfg.async_unwind,
        .align_loops = !cfg.optimize_for_size,
        .static = cfg.static,
        .optimize_for_size = cfg.optimize_for_size,
    });
}

pub fn encodeProfile(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, slot: Slot, profile: Profile) !Code {
    return encodeWithOptions(gpa, f, a, .{ .slot = slot, .profile = profile });
}

fn nonElidedCount(a: *const mcfg.Allocation, span: mcfg.function.Span) u32 {
    if (a.elided.len == 0) return span.len;
    var count: u32 = 0;
    for (span.start..span.end()) |i| {
        if (!a.elided[i]) count += 1;
    }
    return count;
}

fn computeThreaded(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, blocks: *const layout.Plan) ![]bool {
    const n = f.blocks.len;
    if (n < 18) return &.{};
    var has_candidate = false;
    for (1..n) |b| {
        if (blocks.skip[b] or f.blocks[b].cold) continue;
        const span = f.blocks[b].insts;
        if (span.len == 0 or nonElidedCount(a, span) > 8) continue;
        if (@as(Op, @fromBackingInt(f.insts[span.end() - 1].opcode)) == .jump_table and f.blockSuccs(@intCast(b)).len >= 17) {
            has_candidate = true;
            break;
        }
    }
    if (!has_candidate) return &.{};
    const preds = try gpa.alloc(u32, n);
    defer gpa.free(preds);
    @memset(preds, 0);
    for (blocks.order) |from| {
        if (blocks.skip[from]) continue;
        const span = f.blocks[from].insts;
        if (span.len == 0) continue;
        if (@as(Op, @fromBackingInt(f.insts[span.end() - 1].opcode)) != .jump) continue;
        const to = blocks.forward[f.edges[f.blocks[from].succs.start].target];
        preds[to] += 1;
    }
    var any = false;
    const threaded = try gpa.alloc(bool, n);
    errdefer gpa.free(threaded);
    @memset(threaded, false);
    for (1..n) |b| {
        if (blocks.skip[b] or f.blocks[b].cold) continue;
        if (preds[b] < 16 or preds[b] > 512) continue;
        const span = f.blocks[b].insts;
        if (span.len == 0 or nonElidedCount(a, span) > 8) continue;
        if (@as(Op, @fromBackingInt(f.insts[span.end() - 1].opcode)) != .jump_table) continue;
        if (f.blockSuccs(@intCast(b)).len < 17) continue;
        var ok = true;
        for (span.start..span.end() - 1) |i| {
            if (a.isElided(@intCast(i))) continue;
            const op: Op = @fromBackingInt(f.insts[i].opcode);
            switch (op) {
                .call, .call_direct, .call_indirect, .syscall, .args, .reserve, .ret, .jmp_direct, .jmp_indirect, .thread_call, .thread_call_v4, .thread_gd_call, .thread_gd_call_v4, .jump_table, .jump, .cmp32_imm_jcc3 => {
                    ok = false;
                    break;
                },
                else => {
                    if (ops.describe(op).terminator) {
                        ok = false;
                        break;
                    }
                },
            }
        }
        if (ok) {
            threaded[b] = true;
            any = true;
        }
    }
    if (!any) {
        gpa.free(threaded);
        return &.{};
    }
    return threaded;
}

pub fn encodeWithOptions(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, options: EncodeOptions) !Code {
    var pass_opts = options;
    if (pass_opts.optimize_for_size) pass_opts.align_loops = false;
    var blocks = try layout.Plan.init(gpa, f, a, @backingInt(Op.jump));
    defer blocks.deinit(gpa);
    const threaded = if (pass_opts.optimize_for_size) &.{} else try computeThreaded(gpa, f, a, &blocks);
    defer if (threaded.len != 0) gpa.free(threaded);
    const closes: []u32 = if (pass_opts.align_loops) blk: {
        const buf = try gpa.alloc(u32, f.blocks.len);
        @memset(buf, 0);
        for (blocks.order, 0..) |from, from_pos| {
            if (blocks.skip[from]) continue;
            const span = f.blocks[from].insts;
            const is_jump = span.len != 0 and @as(Op, @fromBackingInt(f.insts[span.end() - 1].opcode)) == .jump;
            for (f.blockSuccs(from)) |succ| {
                const to = blocks.forward[succ.target];
                if (is_jump and threaded.len != 0 and threaded[to]) continue;
                const to_pos = blocks.rank[to];
                if (to_pos <= from_pos) buf[to_pos] = @intCast(from_pos + 1);
            }
        }
        break :blk buf;
    } else &.{};
    defer if (pass_opts.align_loops) gpa.free(closes);
    var plan: Plan = .{ .blocks = blocks, .closes = closes, .threaded = threaded };
    var first = try pass(gpa, f, a, &plan, pass_opts);
    if (!pass_opts.short_branches and !pass_opts.align_loops) {
        return first.code;
    }
    defer first.code.deinit(gpa);
    defer gpa.free(first.sites);
    plan.offsets = first.code.block_offsets;
    plan.sites = first.sites;
    const second = try pass(gpa, f, a, &plan, pass_opts);
    gpa.free(second.sites);
    return second.code;
}

fn pass(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, plan: *const Plan, options: EncodeOptions) !struct { code: Code, sites: []u32 } {
    var code: Code = .{};
    if (options.optimize_for_size) code.alignment = 1;
    errdefer code.deinit(gpa);
    try code.bytes.ensureTotalCapacity(gpa, f.insts.len * 6 + 32);
    code.block_offsets = try gpa.alloc(u32, f.blocks.len);
    code.block_instructions = try gpa.alloc(u32, f.blocks.len);
    code.block_moves = try gpa.alloc(u32, f.blocks.len);
    const emitted = try gpa.alloc(bool, f.blocks.len);
    defer gpa.free(emitted);
    @memset(emitted, false);
    const table_of = try gpa.alloc(u32, f.blocks.len);
    defer gpa.free(table_of);
    @memset(table_of, std.math.maxInt(u32));
    const pads: []u32 = if (options.align_loops) blk: {
        const buf = try gpa.alloc(u32, f.blocks.len);
        @memset(buf, 0);
        break :blk buf;
    } else &.{};
    defer if (options.align_loops) gpa.free(pads);
    var e: Emitter = .{ .gpa = gpa, .f = f, .a = a, .code = &code, .plan = plan, .emitted = emitted, .table_of = table_of, .pads = pads, .slot = options.slot, .profile = options.profile, .options = options };
    defer e.fixups.deinit(gpa);
    defer e.literals.deinit(gpa);
    defer e.unique_tables.deinit(gpa);
    defer e.table_sites.deinit(gpa);
    defer e.table_targets.deinit(gpa);
    defer e.saved.deinit(gpa);
    defer e.saved_xmms.deinit(gpa);
    errdefer e.sites.deinit(gpa);
    const dirty_in = try e.computeDirtyIn();
    defer if (dirty_in.len != 0) gpa.free(dirty_in);
    e.dirty_in = dirty_in;
    e.threaded = if (dirty_in.len == 0) plan.threaded else &.{};
    if (options.direct_stub_params) |n| {
        if (n == 1) {
            try e.emit(.mov_r64_rm64, &.{ Emitter.named(.rdi), .{ .mem = Mem.baseDisp(@backingInt(GPR.rdi), 0) } });
        } else if (n > 1) {
            try e.emit(.mov_rm64_r64, &.{ Emitter.named(.rax), Emitter.named(.rdi) });
            for (argument_gprs[0..n], 0..) |r, k| {
                try e.emit(.mov_r64_rm64, &.{ Emitter.named(r), .{ .mem = Mem.baseDisp(@backingInt(GPR.rax), @intCast(8 * k)) } });
            }
        }
        code.direct = @intCast(code.bytes.items.len);
    }
    try e.prologue();
    const has_locs = f.locs.len != 0;
    e.has_locs = has_locs;
    for (plan.blocks.order, 0..) |b, pos| {
        code.block_offsets[b] = @intCast(code.bytes.items.len);
        const start_insts = code.instructions;
        const start_moves = code.moves;
        emitted[b] = true;
        e.pos = @intCast(pos);
        if (plan.blocks.skip[b]) {
            code.block_instructions[b] = 0;
            code.block_moves[b] = 0;
            continue;
        }
        if (e.cfi_need_restore) {
            try e.cfiAt();
            try e.cfi.restoreState(gpa, &code.unwind);
            e.cfi_need_restore = false;
        }
        e.ymm_dirty = if (e.dirty_in.len != 0) e.dirty_in[b] else false;
        try e.moves(layout.entryMoves(f, a, b));
        const block = f.blocks[b];
        var i = block.insts.start;
        while (i < block.insts.end()) : (i += 1) {
            if (a.isElided(i)) {
                try e.moves(a.gapMoves(i));
                continue;
            }
            if (has_locs) try code.mark(gpa, f, i);
            try e.moves(a.gapMoves(i));
            if (f.insts[i].opcode == @backingInt(Op.incoming_load_8) and try e.foldIncoming(i, block.insts.end())) {
                i += 2;
                continue;
            }
            try e.instruction(b, i);
        }
        code.block_instructions[b] = code.instructions - start_insts;
        code.block_moves[b] = code.moves - start_moves;
    }
    const use_abs_tables = options.static and !options.optimize_for_size;
    const entry: u32 = if (use_abs_tables) 8 else 4;
    for (e.unique_tables.items) |*t| {
        while (code.bytes.items.len % entry != 0) {
            const nop = try spec.encode(fill(entry - code.bytes.items.len % entry));
            try code.bytes.appendSlice(gpa, nop.slice());
        }
        t.at = @intCast(code.bytes.items.len);
        for (e.table_targets.items[t.first..][0..t.count]) |to| {
            try e.fixups.append(gpa, .{ .at = @intCast(code.bytes.items.len), .block = to, .short = false, .table = t.at, .absolute = use_abs_tables });
            try code.bytes.appendNTimes(gpa, 0, entry);
        }
    }
    try e.literals.append(gpa, &code);
    for (e.table_sites.items) |s| {
        const t = e.unique_tables.items[s.unique];
        if (use_abs_tables) {
            std.mem.writeInt(i32, code.bytes.items[s.lea..][0..4], @intCast(t.at), .little);
            try code.relocs.append(gpa, .{ .offset = s.jump, .symbol = Code.Reloc.own, .addend = t.at, .site = .{ .kind = .absolute, .at = @intCast(s.lea - s.jump), .bytes = 4, .pieces = .{ .{ .len = 32 }, .{}, .{}, .{} }, .signed = true } });
        } else {
            std.mem.writeInt(i32, code.bytes.items[s.lea..][0..4], @intCast(@as(i64, t.at) - (@as(i64, s.lea) + 4)), .little);
        }
        try code.tables.append(gpa, .{ .jump = s.jump, .at = t.at, .count = t.count, .absolute = use_abs_tables });
    }
    for (e.fixups.items) |fixup| {
        const target_offset: i64 = code.block_offsets[fixup.block];
        if (fixup.absolute) {
            std.mem.writeInt(u64, code.bytes.items[fixup.at..][0..8], @intCast(target_offset), .little);
            try code.relocs.append(gpa, .{ .offset = fixup.at, .symbol = Code.Reloc.own, .addend = target_offset, .site = .{ .kind = .absolute, .bytes = 8, .pieces = .{ .{ .len = 64 }, .{}, .{}, .{} } } });
        } else if (fixup.table) |base| {
            std.mem.writeInt(i32, code.bytes.items[fixup.at..][0..4], @intCast(target_offset - base), .little);
        } else if (fixup.short) {
            const next: i64 = fixup.at + 1;
            code.bytes.items[fixup.at] = @bitCast(@as(i8, @intCast(target_offset - next)));
        } else {
            const next: i64 = fixup.at + 4;
            std.mem.writeInt(i32, code.bytes.items[fixup.at..][0..4], @intCast(target_offset - next), .little);
        }
    }
    return .{ .code = code, .sites = if (options.short_branches or options.align_loops) try e.sites.toOwnedSlice(gpa) else &.{} };
}
