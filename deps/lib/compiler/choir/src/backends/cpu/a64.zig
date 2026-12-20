const std = @import("std");
const isa = @import("isa");
const layout = @import("layout.zig");
const ops = @import("a64_ops.zig");
const conventions = @import("convention.zig");
const select = @import("select");
const low = @import("low");

const spec = isa.aarch64.spec;
const mcfg = @import("mcfg");

const Allocator = std.mem.Allocator;
const Builder = mcfg.Builder;
const Operand = mcfg.Operand;
const Location = mcfg.Location;
const Reg = mcfg.Reg;
const VReg = mcfg.function.VReg;
pub const Condition = spec.Condition;

pub const gpr: u8 = 0;
pub const fpr: u8 = 1;

pub const Op = ops.Op;
pub const pack = ops.pack;
pub const describe = ops.describe;
pub const terminate = ops.terminate;

fn isRemat(op: Op) bool {
    return switch (op) {
        .mov_bitmask,
        .movz_1,
        .movz_2,
        .movn_1,
        .movn_2,
        .faddr,
        .incoming_addr,
        .outgoing_addr,
        .global_addr,
        .fzero_f32,
        .fzero_f64,
        .movi_16b,
        .movi_8h,
        .movi_4s,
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
        .flags = desc.flags,
    });
}

pub const argument_count = @min(convention.params[gpr].len, convention.params[fpr].len);
pub const scratch: u8 = ops.x16.index;
pub const frame_pointer: u8 = 29;
pub const link: u8 = 30;
pub const zero: u8 = 31;
const sp: u8 = 31;

const gpr_order = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28 };
const gpr_order_omit_fp = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29 };
const fpr_order = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 8, 9, 10, 11, 12, 13, 14, 15 };

pub const convention: *const low.abi.ConvTable = &low.abi.aarch64.choir;

fn calleeSaved(class: u8, index: u8) bool {
    return convention.preserves(.{ .class = class, .index = index });
}

fn argumentRegister(class: u8, n: u8) u8 {
    return convention.params[class][n];
}

fn resultRegister(class: u8) u8 {
    return convention.results[class][0];
}

pub const classes = [_]mcfg.function.ClassDesc{
    .{ .name = "x", .register_count = 32, .allocatable = &gpr_order },
    .{ .name = "v", .register_count = 32, .allocatable = &fpr_order },
};

pub const target: mcfg.Target = .{
    .classes = &classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

pub const omit_fp_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "x", .register_count = 32, .allocatable = &gpr_order_omit_fp },
    .{ .name = "v", .register_count = 32, .allocatable = &fpr_order },
};

pub const omit_fp_target: mcfg.Target = .{
    .classes = &omit_fp_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

const narrow_gprs = [_]u8{ 9, 10, 11, 12, 13, 14, 15 };
const narrow_fprs = [_]u8{ 0, 1, 2 };
pub const narrow_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "x", .register_count = 32, .allocatable = &narrow_gprs },
    .{ .name = "v", .register_count = 32, .allocatable = &narrow_fprs },
};

pub const narrow_target: mcfg.Target = .{
    .classes = &narrow_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

const lean_gpr_order = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28 };
pub const lean_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "x", .register_count = 32, .allocatable = &lean_gpr_order },
    .{ .name = "v", .register_count = 32, .allocatable = &fpr_order },
};
pub const lean_target: mcfg.Target = .{
    .classes = &lean_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

pub const SymbolMode = enum { elf, direct_near, direct_far };

pub const EncodeOptions = struct {
    slot: Slot = .word,
    frame_pointers: bool = true,
    async_unwind: bool = false,
    pinned_mask: u32 = 0,
    symbol_mode: SymbolMode = .elf,
    direct_stub_params: ?u8 = null,
    optimize_for_size: bool = false,
};

pub fn callClobbers(result: ?Arg, buffer: []Reg) []Reg {
    if (result) |r| return clobbersBesides(&.{.{ .class = r.class, .index = resultRegister(r.class) }}, buffer, 64);
    return clobbersBesides(&.{}, buffer, 64);
}

pub fn clobbersBesides(returned: []const Reg, buffer: []Reg, float_bits: u16) []Reg {
    return clobbersUnder(convention, returned, buffer, float_bits);
}

pub fn clobbersUnder(table: *const low.abi.ConvTable, returned: []const Reg, buffer: []Reg, float_bits: u16) []Reg {
    var n: usize = 0;
    for (0..32) |k| {
        for ([_]u8{ gpr, fpr }) |class| {
            const index: u8 = @intCast(k);
            if (class == gpr and index > 15) continue;
            if (table.preservesBits(.{ .class = class, .index = index }, if (class == fpr) float_bits else 64)) continue;
            if (contains(returned, .{ .class = class, .index = index })) continue;
            buffer[n] = .{ .class = class, .index = index };
            n += 1;
        }
    }
    return buffer[0..n];
}

fn contains(regs: []const Reg, r: Reg) bool {
    for (regs) |x| if (x.class == r.class and x.index == r.index) return true;
    return false;
}

pub const Arg = struct { vreg: VReg, class: u8 };

pub const Placed = struct { vreg: VReg, reg: Reg };

pub const incoming_offset: i32 = 16;

fn positional(values: []const Arg, buffer: []Placed) []const Placed {
    var counts: [2]u8 = .{ 0, 0 };
    for (values, buffer[0..values.len]) |value, *out| {
        out.* = .{ .vreg = value.vreg, .reg = .{ .class = value.class, .index = argumentRegister(value.class, counts[value.class]) } };
        counts[value.class] += 1;
    }
    return buffer[0..values.len];
}

pub fn args(b: *Builder, block: u32, values: []const Arg, objects: u32) !void {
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

pub fn ret(b: *Builder, block: u32, value: ?Arg) !void {
    if (value) |v| return retAt(b, block, &.{.{ .vreg = v.vreg, .reg = .{ .class = v.class, .index = resultRegister(v.class) } }});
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
    return calling(b, block, op, results, arguments, null, imm, float_bits);
}

pub fn callIndirectAt(b: *Builder, block: u32, results: []const Placed, arguments: []const Placed, callee: VReg, float_bits: u16) !void {
    return calling(b, block, .call_indirect, results, arguments, Operand.use(callee), 0, float_bits);
}

pub fn systemCallAt(b: *Builder, block: u32, table: *const low.abi.ConvTable, carry: bool, results: []const Placed, arguments: []const Placed, float_bits: u16) !void {
    var operands: [17]Operand = undefined;
    var returned: [8]Reg = undefined;
    for (results, operands[0..results.len], returned[0..results.len]) |r, *o, *reg| {
        o.* = Operand.defFixed(r.vreg, r.reg.index);
        reg.* = r.reg;
    }
    var n = results.len;
    var staged: ?Operand = null;
    for (arguments) |a| {
        if (a.reg.class == gpr and a.reg.index == scratch) {
            if (!carry or staged != null) return error.Unsupported;
            staged = Operand.use(a.vreg);
            continue;
        }
        operands[n] = Operand.useFixed(a.vreg, a.reg.index);
        n += 1;
    }
    if (carry) {
        operands[n] = staged orelse return error.Unsupported;
        n += 1;
    }
    var clobbers: [64]Reg = undefined;
    try b.inst(block, .{
        .opcode = @backingInt(if (carry) Op.syscall_carry else Op.syscall),
        .operands = operands[0..n],
        .clobbers = clobbersUnder(table, returned[0..results.len], &clobbers, float_bits),
        .flags = .clobber,
    });
}

pub const tail_target: u8 = 9;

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

fn calling(b: *Builder, block: u32, op: Op, results: []const Placed, arguments: []const Placed, callee: ?Operand, imm: i64, float_bits: u16) !void {
    var operands: [max_returned + 24]Operand = undefined;
    var returned: [max_returned]Reg = undefined;
    if (results.len > returned.len or results.len + arguments.len + 1 > operands.len) return error.Unsupported;
    for (results, operands[0..results.len], returned[0..results.len]) |r, *o, *reg| {
        o.* = Operand.defFixed(r.vreg, r.reg.index);
        reg.* = r.reg;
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
        .clobbers = clobbersBesides(returned[0..results.len], &clobbers, float_bits),
        .imm = imm,
        .flags = .clobber,
    });
}

pub fn Machine(comptime platform_target: *const low.abi.Target) type {
    return struct {
        const abi = low.abi;
        const Error = select.Error;
        const Base = conventions.Base;

        pub const Placed = a64.Placed;
        pub const platform: *const abi.Target = platform_target;
        pub const gpr = a64.gpr;
        pub const vector = a64.fpr;

        const a64 = @import("a64.zig");

        pub fn place(r: abi.Reg) Reg {
            return .{ .class = if (r.class == abi.int) a64.gpr else a64.fpr, .index = r.index };
        }

        fn framed(comptime prefix: []const u8, size: u32) Error!Op {
            return switch (size) {
                1 => @field(Op, prefix ++ "1"),
                2 => @field(Op, prefix ++ "2"),
                4 => @field(Op, prefix ++ "4"),
                8 => @field(Op, prefix ++ "8"),
                else => error.Unsupported,
            };
        }

        pub fn load(b: *Builder, block: u32, dst: u32, at: Base, disp: u32, size: u32) Error!void {
            return switch (at) {
                .pointer => |p| pointerAccess(b, block, false, @intCast(size), dst, p, null, disp),
                .incoming => inst(b, block, try framed("incoming_load_", size), &.{dst}, incoming_offset + @as(i64, disp)),
                .outgoing, .frame => error.Unsupported,
            };
        }

        pub fn store(b: *Builder, block: u32, value: u32, at: Base, disp: u32, size: u32) Error!void {
            return switch (at) {
                .pointer => |p| pointerAccess(b, block, true, @intCast(size), value, p, null, disp),
                .outgoing => inst(b, block, try framed("outgoing_store_", size), &.{value}, disp),
                .incoming, .frame => error.Unsupported,
            };
        }

        pub fn loadVector(b: *Builder, block: u32, dst: u32, addr: u32, size: u32) Error!void {
            if (size != 16) return error.Unsupported;
            return inst(b, block, .mload_i128, &.{ dst, addr }, 0);
        }

        pub fn storeVector(b: *Builder, block: u32, value: u32, addr: u32, size: u32) Error!void {
            if (size != 16) return error.Unsupported;
            return inst(b, block, .mstore_i128, &.{ value, addr }, 0);
        }

        pub fn address(b: *Builder, block: u32, dst: u32, at: Base, disp: u32) Error!void {
            return switch (at) {
                .incoming => inst(b, block, .incoming_addr, &.{dst}, incoming_offset + @as(i64, disp)),
                .frame => inst(b, block, .faddr, &.{dst}, disp),
                .outgoing => inst(b, block, .outgoing_addr, &.{dst}, disp),
                .pointer => error.Unsupported,
            };
        }

        pub fn shiftLeft(b: *Builder, block: u32, dst: u32, src: u32, amount: u32) Error!void {
            return inst(b, block, .ubfm, &.{ dst, src }, pack(.ubfm, &.{ (64 - amount) % 64, 63 - amount }));
        }

        pub fn shiftRight(b: *Builder, block: u32, dst: u32, src: u32, amount: u32) Error!void {
            return inst(b, block, .ubfm, &.{ dst, src }, pack(.ubfm, &.{ amount, 63 }));
        }

        pub fn merge(b: *Builder, block: u32, dst: u32, x: u32, y: u32) Error!void {
            return inst(b, block, .alu_orr, &.{ dst, x, y }, 0);
        }

        pub fn toInteger(b: *Builder, block: u32, dst: u32, src: u32) Error!void {
            return inst(b, block, .fmov_xd, &.{ dst, src }, 0);
        }

        pub fn toVector(b: *Builder, block: u32, dst: u32, src: u32) Error!void {
            return inst(b, block, .fmov_dx, &.{ dst, src }, 0);
        }

        pub fn constant(b: *Builder, block: u32, dst: u32, value: i64) Error!void {
            return a64.load(b, block, dst, value);
        }

        pub fn argsAt(b: *Builder, block: u32, placed: []const a64.Placed, objects: u32) Error!void {
            return a64.argsAt(b, block, placed, objects);
        }

        pub fn retAt(b: *Builder, block: u32, placed: []const a64.Placed) Error!void {
            return a64.retAt(b, block, placed);
        }

        pub fn reserve(b: *Builder, block: u32, objects: u32, outgoing: u32) Error!void {
            return a64.reserve(b, block, objects, outgoing);
        }

        pub fn callAt(b: *Builder, block: u32, defs: []const a64.Placed, uses: []const a64.Placed, symbol: u32, float_bits: u16) Error!void {
            return a64.callAt(b, block, .call_direct, defs, uses, symbol, float_bits);
        }

        pub fn callIndirectAt(b: *Builder, block: u32, defs: []const a64.Placed, uses: []const a64.Placed, callee: u32, float_bits: u16) Error!void {
            return a64.callIndirectAt(b, block, defs, uses, callee, float_bits);
        }

        pub fn tailAt(b: *Builder, block: u32, uses: []const a64.Placed, symbol: u32) Error!void {
            return a64.jmpDirectAt(b, block, uses, symbol);
        }

        pub fn tailIndirectAt(b: *Builder, block: u32, uses: []const a64.Placed, callee: u32) Error!void {
            return a64.jmpIndirectAt(b, block, uses, callee);
        }

        pub fn syscallAt(b: *Builder, block: u32, defs: []const a64.Placed, uses: []const a64.Placed, float_bits: u16) Error!void {
            const table = platform.conventions[low.module.conv_syscall];
            return a64.systemCallAt(b, block, table, table == &abi.aarch64.darwin_syscall, defs, uses, float_bits);
        }

        pub fn stackPtrAt(b: *Builder, block: u32, dst: u32) Error!void {
            return inst(b, block, .mov_from_sp, &.{dst}, 0);
        }
    };
}

pub const Planned = struct { op: Op, imm: i64 };

fn chunk(value: u64, k: usize) u16 {
    return @truncate(value >> @intCast(16 * k));
}

fn chunks(value: u64, empty: u16) u32 {
    var n: u32 = 0;
    for (0..4) |k| {
        if (chunk(value, k) != empty) n += 1;
    }
    return n;
}

const movz = [ops.wide_chunks]Op{ .movz_1, .movz_2, .movz_3, .movz_4 };
const movn = [ops.wide_chunks]Op{ .movn_1, .movn_2, .movn_3, .movn_4 };

pub fn constant(value: i64) Planned {
    const bits: u64 = @bitCast(value);
    if (spec.bitmask64(value) and chunks(bits, 0) > 1 and chunks(bits, 0xffff) > 1) return .{ .op = .mov_bitmask, .imm = pack(.mov_bitmask, &.{value}) };
    const inverted = chunks(bits, 0xffff) < chunks(bits, 0);
    const empty: u16 = if (inverted) 0xffff else 0;
    var values: [4]i64 = .{ 0, 0, 0, 0 };
    var positions: [4]i64 = .{ 0, 0, 0, 0 };
    var n: usize = 0;
    for (0..4) |k| {
        const c = chunk(bits, k);
        if (c == empty) continue;
        values[n] = if (n == 0 and inverted) ~c else c;
        positions[n] = @intCast(k);
        n += 1;
    }
    n = @max(n, 1);
    const op = (if (inverted) movn else movz)[n - 1];
    if (n == 4) return .{ .op = op, .imm = pack(op, &values) };
    var list: [6]i64 = undefined;
    for (0..n) |k| {
        list[2 * k] = values[k];
        list[2 * k + 1] = positions[k];
    }
    return .{ .op = op, .imm = pack(op, list[0 .. 2 * n]) };
}

const Arithmetic = struct { negative: bool, imm12: i64, sh: i64 };

fn arithmetic(value: i64) ?Arithmetic {
    const magnitude = @abs(value);
    if (magnitude < (1 << 12)) return .{ .negative = value < 0, .imm12 = @intCast(magnitude), .sh = 0 };
    if (magnitude < (1 << 24) and magnitude & 0xfff == 0) return .{ .negative = value < 0, .imm12 = @intCast(magnitude >> 12), .sh = 1 };
    return null;
}

pub fn fitsArithmetic(value: i64) bool {
    return arithmetic(value) != null;
}

pub fn addImmediate(value: i64, add: Op, sub: Op) ?Planned {
    const a = arithmetic(value) orelse return null;
    const op = if (a.negative) sub else add;
    return .{ .op = op, .imm = pack(op, &.{ a.imm12, a.sh }) };
}

pub fn compareImmediate(value: i64) ?Planned {
    if (value == std.math.minInt(i64)) return null;
    return addImmediate(-value, .cmn_imm, .cmp_imm);
}

pub fn logicImmediate(value: i64) bool {
    return spec.bitmask64(value);
}

pub fn condition(c: Condition) i64 {
    return @backingInt(c);
}

pub fn set(b: *Builder, block: u32, d: VReg, c: Condition) !void {
    try inst(b, block, .csinc_zr, &.{d}, condition(c.invert()));
}

pub fn load(b: *Builder, block: u32, d: VReg, value: i64) !void {
    const p = constant(value);
    try inst(b, block, p.op, &.{d}, p.imm);
}

fn sized(comptime prefix: []const u8, size: u8) Op {
    return switch (size) {
        1 => @field(Op, prefix ++ "1"),
        2 => @field(Op, prefix ++ "2"),
        4 => @field(Op, prefix ++ "4"),
        8 => @field(Op, prefix ++ "8"),
        else => unreachable,
    };
}

pub fn pointerAccess(b: *Builder, block: u32, store: bool, size: u8, value: VReg, base: VReg, index: ?VReg, disp: i64) !void {
    if (index) |i| {
        if (disp == 0) return inst(b, block, if (store) sized("mstore_idx_", size) else sized("mload_idx_", size), &.{ value, base, i }, 0);
        if (addImmediate(disp, if (store) sized("mstore_idx_add_", size) else sized("mload_idx_add_", size), if (store) sized("mstore_idx_sub_", size) else sized("mload_idx_sub_", size))) |p| {
            return inst(b, block, p.op, &.{ value, base, i }, p.imm);
        }
        const c = try b.vreg(gpr);
        const at = try b.vreg(gpr);
        try load(b, block, c, disp);
        try inst(b, block, .alu_add, &.{ at, base, c }, 0);
        return inst(b, block, if (store) sized("mstore_idx_", size) else sized("mload_idx_", size), &.{ value, at, i }, 0);
    }
    const direct = if (store) sized("mstore_", size) else sized("mload_", size);
    if (ops.admits(direct, 0, disp)) return inst(b, block, direct, &.{ value, base }, pack(direct, &.{disp}));
    if (addImmediate(disp, if (store) sized("mstore_add_", size) else sized("mload_add_", size), if (store) sized("mstore_sub_", size) else sized("mload_sub_", size))) |p| {
        return inst(b, block, p.op, &.{ value, base }, p.imm);
    }
    const c = try b.vreg(gpr);
    try load(b, block, c, disp);
    try inst(b, block, registerOffset(store, size), &.{ value, base, c }, 0);
}

fn registerOffset(store: bool, size: u8) Op {
    return switch (size) {
        1 => if (store) .mstore_idx_1 else .mload_idx_1,
        2 => if (store) .mstore_off_2 else .mload_off_2,
        4 => if (store) .mstore_off_4 else .mload_off_4,
        8 => if (store) .mstore_off_8 else .mload_off_8,
        else => unreachable,
    };
}

pub fn frameAccess(b: *Builder, block: u32, store: bool, size: u8, value: VReg, index: ?VReg, offset: i64) !void {
    if (index) |i| {
        const op = if (store) sized("fstore_idx_", size) else sized("fload_idx_", size);
        return inst(b, block, op, &.{ value, i }, pack(op, &.{offset}));
    }
    const op = if (store) sized("fstore_", size) else sized("fload_", size);
    try inst(b, block, op, &.{value}, pack(op, &.{offset}));
}

pub const max_saved_bytes: u32 = 20 * 8;
pub const max_sp_preserve_offset: u32 = 8 * 4095;

pub fn requiresFramePointer(f: *const mcfg.Function) bool {
    var outgoing: u32 = 0;
    for (f.insts) |data| {
        const op: Op = @fromBackingInt(data.opcode);
        switch (op) {
            .reserve => {
                const extent: u64 = @bitCast(data.imm);
                outgoing = @max(outgoing, @as(u32, @intCast(extent >> 32)));
            },
            .incoming_addr => if (data.imm == 0) return true,
            else => {},
        }
    }
    return std.mem.alignForward(u64, outgoing, 16) + max_saved_bytes > max_sp_preserve_offset;
}

pub const Code = layout.Code;

const Fixup = struct { at: u32, block: u32, inst: spec.Inst, operand: u8, table: ?u32 = null };

const PendingTable = struct { adr: u32, jump: u32, first: u32, count: u32 };

const table_entry: u8 = 17;

fn here(index: u8) Location {
    return .{ .reg = .{ .class = gpr, .index = index } };
}

const Emitter = struct {
    gpa: Allocator,
    f: *const mcfg.Function,
    a: *const mcfg.Allocation,
    code: *Code,
    plan: *const layout.Plan,
    fixups: std.ArrayList(Fixup) = .empty,
    tables: std.ArrayList(PendingTable) = .empty,
    table_targets: std.ArrayList(u32) = .empty,
    saved: std.ArrayList(Reg) = .empty,
    frame_bytes: u32 = 0,
    outgoing: u32 = 0,
    slots_base: u32 = 0,
    objects_base: u32 = 0,
    saved_base: u32 = 0,
    slot: Slot = .word,
    options: EncodeOptions = .{},
    effective_fp: bool = true,
    leaf: bool = false,
    long_branches: bool = false,
    cfi: layout.Cfi = .{ .code_align = 4 },
    cfi_need_restore: bool = false,

    fn cfiAt(self: *Emitter) !void {
        try self.cfi.advance(self.gpa, &self.code.unwind, @intCast(self.code.bytes.items.len));
    }

    fn put(self: *Emitter, i: spec.Inst) !void {
        const bytes = try spec.encode(i);
        try self.code.bytes.appendSlice(self.gpa, bytes.slice());
        self.code.instructions += 1;
    }

    fn emit(self: *Emitter, id: spec.Id, values: []const spec.Value) !void {
        try self.put(spec.Inst.init(id, values));
    }

    fn run(self: *Emitter, comptime op: Op, imm: i64, locs: []const Location) !void {
        try self.steps(op, comptime ops.def(op).?.forms[0].template, 0, imm, locs);
    }

    fn runAny(self: *Emitter, comptime candidates: []const Op, p: Planned, locs: []const Location) !void {
        inline for (candidates) |op| {
            if (p.op == op) return self.run(op, p.imm, locs);
        }
        unreachable;
    }

    fn materialize(self: *Emitter, rd: u8, value: i64) !void {
        try self.runAny(&(movz ++ movn ++ [_]Op{.mov_bitmask}), constant(value), &.{here(rd)});
    }

    fn addInto(self: *Emitter, rd: u8, rn: u8, value: i64) !void {
        if (addImmediate(value, .add_imm, .sub_imm)) |p| return self.runAny(&.{ .add_imm, .sub_imm }, p, &.{ here(rd), here(rn) });
        try self.materialize(scratch, value);
        try self.emit(.add_xsp_xsp_x_imm3_uxtx, &.{ .{ .reg = @intCast(rd) }, .{ .reg = @intCast(rn) }, .{ .reg = scratch }, .{ .imm = 0 } });
    }

    fn slotOffset(self: *const Emitter, slot: u32) u32 {
        return self.slots_base + self.slot.bytes() * slot;
    }

    fn incomingBaseOffset(self: *const Emitter, imm: i64) struct { base: u8, offset: i64 } {
        if (self.effective_fp) return .{ .base = frame_pointer, .offset = imm };
        return .{ .base = sp, .offset = @as(i64, self.frame_bytes) + imm - incoming_offset };
    }

    fn slotId(self: *const Emitter, store: bool, class: u8) spec.Id {
        return switch (self.slot) {
            .word => wordId(store, class),
            .whole => if (class == gpr) wordId(store, class) else if (store) .str_q_m128 else .ldr_q_m128,
            .wide256, .wide512 => unreachable,
        };
    }

    fn wordId(store: bool, class: u8) spec.Id {
        if (class == gpr) return if (store) .str_x_m64 else .ldr_x_m64;
        return if (store) .str_d_m64 else .ldr_d_m64;
    }

    fn pairId(store: bool, class: u8) spec.Id {
        if (class == gpr) return if (store) .stp_x_x_mp64 else .ldp_x_x_mp64;
        return if (store) .stp_d_d_mp64 else .ldp_d_d_mp64;
    }

    fn wordUnscaledId(store: bool, class: u8) spec.Id {
        if (class == gpr) return if (store) .stur_x_mu64 else .ldur_x_mu64;
        return if (store) .stur_d_mu64 else .ldur_d_mu64;
    }

    fn preserve(self: *Emitter, store: bool, saved: Reg, offset: u32) !void {
        if (offset <= 8 * 4095) {
            try self.emit(wordId(store, saved.class), &.{ .{ .reg = @intCast(saved.index) }, .{ .mem = .baseOffset(sp, offset) } });
            return;
        }
        std.debug.assert(self.effective_fp);
        const below_record = @as(i64, offset) - @as(i64, self.frame_bytes);
        try self.emit(wordUnscaledId(store, saved.class), &.{ .{ .reg = @intCast(saved.index) }, .{ .mem = .baseOffset(frame_pointer, below_record) } });
    }

    fn preservePair(self: *Emitter, store: bool, first: Reg, second: Reg, offset: u32) !void {
        if (offset <= 504) {
            try self.emit(pairId(store, first.class), &.{ .{ .reg = @intCast(first.index) }, .{ .reg = @intCast(second.index) }, .{ .mem = .baseOffset(sp, offset) } });
            return;
        }
        if (!self.effective_fp) {
            try self.preserve(store, first, offset);
            try self.preserve(store, second, offset + 8);
            return;
        }
        const below_record = @as(i64, offset) - @as(i64, self.frame_bytes);
        try self.emit(pairId(store, first.class), &.{ .{ .reg = @intCast(first.index) }, .{ .reg = @intCast(second.index) }, .{ .mem = .baseOffset(frame_pointer, below_record) } });
    }

    fn slotScale(self: *const Emitter, class: u8) u32 {
        return if (class == gpr) 8 else self.slot.bytes();
    }

    fn classOf(self: *const Emitter, loc: Location) u8 {
        return switch (loc) {
            .reg => |q| q.class,
            .slot => |k| self.a.slot_classes[k],
        };
    }

    fn spill(self: *Emitter, store: bool, class: u8, rt: u8, offset: u32) !void {
        try self.emit(self.slotId(store, class), &.{ .{ .reg = @intCast(rt) }, .{ .mem = .baseOffset(sp, offset) } });
    }

    fn slotAccess(self: *Emitter, store: bool, class: u8, rt: u8, slot: u32) !void {
        const offset = self.slotOffset(slot);
        if (offset / self.slotScale(class) < (1 << 12)) return self.spill(store, class, rt, offset);
        try self.materialize(scratch, offset);
        try self.emit(.add_xsp_xsp_x_imm3_uxtx, &.{ .{ .reg = scratch }, .{ .reg = sp }, .{ .reg = scratch }, .{ .imm = 0 } });
        try self.emit(self.slotId(store, class), &.{ .{ .reg = @intCast(rt) }, .{ .mem = .baseOffset(scratch, 0) } });
    }

    fn emitRemat(self: *Emitter, dst: Location, inst_id: u32) !void {
        @setEvalBranchQuota(10_000);
        self.code.moves += 1;
        const data = self.f.insts[inst_id];
        const op: Op = @fromBackingInt(data.opcode);
        const locs = [1]Location{dst};
        switch (op) {
            .faddr => try self.addInto(reg(dst), sp, @as(i64, self.objects_base) + data.imm),
            .incoming_addr => {
                const inc = self.incomingBaseOffset(data.imm);
                try self.addInto(reg(dst), inc.base, inc.offset);
            },
            .outgoing_addr => try self.addInto(reg(dst), sp, data.imm),
            .global_addr => {
                if (self.options.symbol_mode != .elf) {
                    try self.emitAbs64(reg(dst), data.imm);
                } else {
                    try self.steps(.global_addr, comptime ops.def(.global_addr).?.forms[0].template, 0, data.imm, &locs);
                }
            },
            inline else => |o| if (comptime isRemat(o))
                try self.steps(o, comptime ops.def(o).?.forms[0].template, 0, data.imm, &locs)
            else
                unreachable,
        }
    }

    fn move(self: *Emitter, dst: Location, src: mcfg.alloc.Source) !void {
        if (src == .remat) return self.emitRemat(dst, src.remat);
        const src_loc = src.toLocation();
        if (dst.eql(src_loc)) return;
        self.code.moves += 1;
        const class = self.classOf(dst);
        switch (dst) {
            .reg => switch (src_loc) {
                .reg => if (class == gpr)
                    try self.emit(.orr_x_x_x_shift_imm6, &.{ .{ .reg = reg(dst) }, .{ .reg = zero }, .{ .reg = reg(src_loc) }, .{ .imm = 0 }, .{ .imm = 0 } })
                else switch (self.slot) {
                    .word => try self.emit(.fmov_d_d, &.{ .{ .reg = reg(dst) }, .{ .reg = reg(src_loc) } }),
                    .whole => try self.emit(.orr_q_q_q_16b, &.{ .{ .reg = reg(dst) }, .{ .reg = reg(src_loc) }, .{ .reg = reg(src_loc) } }),
                    .wide256, .wide512 => unreachable,
                },
                .slot => |k| try self.slotAccess(false, class, reg(dst), k),
            },
            .slot => |k| try self.slotAccess(true, class, reg(src_loc), k),
        }
    }

    fn moves(self: *Emitter, list: []const mcfg.alloc.Move) !void {
        var k: usize = 0;
        while (k < list.len) {
            if (self.slot == .word and k + 1 < list.len) {
                if (try self.tryPairMove(list[k], list[k + 1])) {
                    k += 2;
                    continue;
                }
            }
            try self.move(list[k].dst, list[k].src);
            k += 1;
        }
    }

    fn tryPairMove(self: *Emitter, first: mcfg.alloc.Move, second: mcfg.alloc.Move) !bool {
        if (first.src == .remat or second.src == .remat) return false;
        const s0 = first.src.toLocation();
        const s1 = second.src.toLocation();
        if (first.dst.eql(s0) or second.dst.eql(s1)) return false;
        const c0 = self.classOf(first.dst);
        if (c0 != self.classOf(second.dst)) return false;
        if (first.dst == .slot and second.dst == .slot and s0 == .reg and s1 == .reg) {
            const o0 = self.slotOffset(first.dst.slot);
            const o1 = self.slotOffset(second.dst.slot);
            if (o1 == o0 + 8 and o0 <= 504) {
                self.code.moves += 2;
                try self.emit(pairId(true, c0), &.{ .{ .reg = reg(s0) }, .{ .reg = reg(s1) }, .{ .mem = .baseOffset(sp, o0) } });
                return true;
            }
            if (o0 == o1 + 8 and o1 <= 504) {
                self.code.moves += 2;
                try self.emit(pairId(true, c0), &.{ .{ .reg = reg(s1) }, .{ .reg = reg(s0) }, .{ .mem = .baseOffset(sp, o1) } });
                return true;
            }
            return false;
        }
        if (first.dst == .reg and second.dst == .reg and s0 == .slot and s1 == .slot) {
            const r0 = reg(first.dst);
            const r1 = reg(second.dst);
            if (r0 == r1) return false;
            const o0 = self.slotOffset(s0.slot);
            const o1 = self.slotOffset(s1.slot);
            if (o1 == o0 + 8 and o0 <= 504) {
                self.code.moves += 2;
                try self.emit(pairId(false, c0), &.{ .{ .reg = r0 }, .{ .reg = r1 }, .{ .mem = .baseOffset(sp, o0) } });
                return true;
            }
            if (o0 == o1 + 8 and o1 <= 504) {
                self.code.moves += 2;
                try self.emit(pairId(false, c0), &.{ .{ .reg = r1 }, .{ .reg = r0 }, .{ .mem = .baseOffset(sp, o1) } });
                return true;
            }
        }
        return false;
    }

    fn prologue(self: *Emitter) !void {
        var used: [2]u32 = .{ 0, 0 };
        for (self.f.insts, 0..) |data, i| {
            if (self.a.isElided(@intCast(i))) continue;
            for (self.a.operand_locs[data.operands.start..data.operands.end()]) |loc| markUsed(&used, loc);
        }
        for (self.a.moves) |m| {
            if (m.src == .reg) markUsed(&used, .{ .reg = m.src.reg });
            markUsed(&used, m.dst);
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
                .call, .call_direct, .call_far, .call_indirect, .thread_call, .syscall, .syscall_carry => has_calls = true,
                else => {},
            }
        }
        self.outgoing = std.mem.alignForward(u32, outgoing, 16);
        const keep_fp_requested = self.options.frame_pointers or self.f.bare_entry or has_frame_addr or @as(u64, self.outgoing) + max_saved_bytes > max_sp_preserve_offset;
        for ([_]u8{ gpr, fpr }) |class| {
            for (0..32) |k| {
                const index: u8 = @intCast(k);
                if (class == gpr and index == frame_pointer and keep_fp_requested) continue;
                if (class == gpr and self.options.pinned_mask & (@as(u32, 1) << @intCast(index)) != 0) continue;
                if (calleeSaved(class, index) and used[class] & (@as(u32, 1) << @intCast(index)) != 0) try self.saved.append(self.gpa, .{ .class = class, .index = index });
            }
            if (class == gpr and !keep_fp_requested and has_calls) {
                try self.saved.append(self.gpa, .{ .class = gpr, .index = link });
            }
        }
        const slots_bytes = std.mem.alignForward(u32, self.slot.bytes() * self.a.slotCount(), 16);
        const objects_bytes = std.mem.alignForward(u32, objects, 16);
        const saved_bytes: u32 = @intCast(8 * self.saved.items.len);
        self.code.bare_entry = self.f.bare_entry;
        if (self.f.bare_entry) try self.cfi.undefinedReg(self.gpa, &self.code.unwind, link);
        if (!self.f.bare_entry and !has_frame_addr and !has_calls and self.saved.items.len == 0 and self.outgoing == 0 and slots_bytes == 0 and objects_bytes == 0) {
            self.effective_fp = false;
            self.leaf = true;
            self.slots_base = 0;
            self.objects_base = 0;
            self.saved_base = 0;
            self.frame_bytes = 0;
            self.code.frame_bytes = 0;
            return;
        }
        self.effective_fp = keep_fp_requested;
        if (self.effective_fp) std.debug.assert(used[gpr] & (@as(u32, 1) << frame_pointer) == 0);
        if (self.effective_fp) {
            self.slots_base = self.outgoing;
            self.objects_base = self.slots_base + slots_bytes;
            self.saved_base = self.objects_base + objects_bytes;
            self.frame_bytes = std.mem.alignForward(u32, self.saved_base + saved_bytes, 16);
            self.code.frame_bytes = 16 + self.frame_bytes;
            try self.emit(.stp_x_x_mpre64, &.{ .{ .reg = frame_pointer }, .{ .reg = link }, .{ .mem = .baseOffset(sp, -16) } });
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, 16);
                try self.cfi.offset(self.gpa, &self.code.unwind, frame_pointer, -16);
                try self.cfi.offset(self.gpa, &self.code.unwind, link, -8);
            }
            try self.run(.add_imm, 0, &.{ here(frame_pointer), here(sp) });
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfaRegister(self.gpa, &self.code.unwind, frame_pointer);
            }
            if (self.frame_bytes != 0) try self.adjustStack(false);
            var k: usize = 0;
            while (k < self.saved.items.len) {
                const off = self.saved_base + 8 * @as(u32, @intCast(k));
                const pair = k + 1 < self.saved.items.len and self.saved.items[k].class == self.saved.items[k + 1].class;
                if (pair) try self.preservePair(true, self.saved.items[k], self.saved.items[k + 1], off) else try self.preserve(true, self.saved.items[k], off);
                const n: usize = if (pair) 2 else 1;
                if (self.options.async_unwind) {
                    try self.cfiAt();
                    for (self.saved.items[k..][0..n], 0..) |saved, j| {
                        if (saved.class == gpr) try self.cfi.offset(self.gpa, &self.code.unwind, saved.index, -@as(i32, @intCast(16 + self.frame_bytes - off - 8 * @as(u32, @intCast(j)))));
                    }
                }
                k += n;
            }
            if (!self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfa(self.gpa, &self.code.unwind, frame_pointer, 16);
                try self.cfi.offset(self.gpa, &self.code.unwind, frame_pointer, -16);
                try self.cfi.offset(self.gpa, &self.code.unwind, link, -8);
                for (self.saved.items, 0..) |saved, idx| {
                    const off = self.saved_base + 8 * @as(u32, @intCast(idx));
                    if (saved.class == gpr) try self.cfi.offset(self.gpa, &self.code.unwind, saved.index, -@as(i32, @intCast(16 + self.frame_bytes - off)));
                }
            }
            return;
        }
        self.saved_base = self.outgoing;
        self.slots_base = self.saved_base + std.mem.alignForward(u32, saved_bytes, 16);
        self.objects_base = self.slots_base + slots_bytes;
        self.frame_bytes = std.mem.alignForward(u32, self.objects_base + objects_bytes, 16);
        self.code.frame_bytes = self.frame_bytes;
        if (self.frame_bytes != 0) {
            try self.adjustStack(false);
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, self.frame_bytes);
            }
        }
        var k: usize = 0;
        while (k < self.saved.items.len) {
            const off = self.saved_base + 8 * @as(u32, @intCast(k));
            const pair = k + 1 < self.saved.items.len and self.saved.items[k].class == self.saved.items[k + 1].class;
            if (pair) try self.preservePair(true, self.saved.items[k], self.saved.items[k + 1], off) else try self.preserve(true, self.saved.items[k], off);
            const n: usize = if (pair) 2 else 1;
            if (self.options.async_unwind) {
                try self.cfiAt();
                for (self.saved.items[k..][0..n], 0..) |saved, j| {
                    if (saved.class == gpr) try self.cfi.offset(self.gpa, &self.code.unwind, saved.index, -@as(i32, @intCast(self.frame_bytes - off - 8 * @as(u32, @intCast(j)))));
                }
            }
            k += n;
        }
        if (!self.options.async_unwind and self.frame_bytes != 0) {
            try self.cfiAt();
            try self.cfi.defCfaOffset(self.gpa, &self.code.unwind, self.frame_bytes);
            for (self.saved.items, 0..) |saved, idx| {
                const off = self.saved_base + 8 * @as(u32, @intCast(idx));
                if (saved.class == gpr) try self.cfi.offset(self.gpa, &self.code.unwind, saved.index, -@as(i32, @intCast(self.frame_bytes - off)));
            }
        }
    }

    fn adjustStack(self: *Emitter, release: bool) !void {
        const bytes: i64 = self.frame_bytes;
        if (addImmediate(if (release) bytes else -bytes, .add_imm, .sub_imm)) |p| return self.runAny(&.{ .add_imm, .sub_imm }, p, &.{ here(sp), here(sp) });
        try self.materialize(scratch, bytes);
        try self.emit(if (release) .add_xsp_xsp_x_imm3_uxtx else .sub_xsp_xsp_x_imm3_uxtx, &.{ .{ .reg = sp }, .{ .reg = sp }, .{ .reg = scratch }, .{ .imm = 0 } });
    }

    fn markUsed(used: *[2]u32, loc: Location) void {
        switch (loc) {
            .reg => |q| used[q.class] |= @as(u32, 1) << @intCast(q.index),
            .slot => {},
        }
    }

    fn restore(self: *Emitter) !void {
        if (self.leaf) return;
        if (self.options.async_unwind) {
            try self.cfiAt();
            try self.cfi.rememberState(self.gpa, &self.code.unwind);
            self.cfi_need_restore = true;
        }
        var k: usize = 0;
        while (k < self.saved.items.len) {
            const off = self.saved_base + 8 * @as(u32, @intCast(k));
            if (k + 1 < self.saved.items.len and self.saved.items[k].class == self.saved.items[k + 1].class) {
                try self.preservePair(false, self.saved.items[k], self.saved.items[k + 1], off);
                k += 2;
            } else {
                try self.preserve(false, self.saved.items[k], off);
                k += 1;
            }
        }
        if (self.effective_fp) {
            try self.run(.add_imm, 0, &.{ here(sp), here(frame_pointer) });
            try self.emit(.ldp_x_x_mpost64, &.{ .{ .reg = frame_pointer }, .{ .reg = link }, .{ .mem = .baseOffset(sp, 16) } });
            if (self.options.async_unwind) {
                try self.cfiAt();
                try self.cfi.defCfa(self.gpa, &self.code.unwind, sp, 0);
                try self.cfi.sameValue(self.gpa, &self.code.unwind, frame_pointer);
                try self.cfi.sameValue(self.gpa, &self.code.unwind, link);
                for (self.saved.items) |saved| {
                    if (saved.class == gpr) try self.cfi.sameValue(self.gpa, &self.code.unwind, saved.index);
                }
            }
            return;
        }
        if (self.frame_bytes != 0) try self.adjustStack(true);
        if (self.options.async_unwind) {
            try self.cfiAt();
            try self.cfi.defCfa(self.gpa, &self.code.unwind, sp, 0);
            for (self.saved.items) |saved| {
                if (saved.class == gpr) try self.cfi.sameValue(self.gpa, &self.code.unwind, saved.index);
            }
        }
    }

    fn emitAbs64(self: *Emitter, rd: u5, symbol: i64) !void {
        const start0 = self.code.bytes.items.len;
        try self.emit(.movz_x_imm16_hw, &.{ .{ .reg = rd }, .{ .imm = 0 }, .{ .imm = 0 } });
        try self.relocate(start0, .movz_x_imm16_hw, 1, .{ .param = 0, .kind = .absolute, .shift = 0, .check = false }, symbol);
        inline for (.{ 1, 2, 3 }) |k| {
            const start = self.code.bytes.items.len;
            try self.emit(.movk_x_imm16_hw, &.{ .{ .reg = rd }, .{ .imm = 0 }, .{ .imm = k } });
            try self.relocate(start, .movk_x_imm16_hw, 1, .{ .param = 0, .kind = .absolute, .shift = 16 * k, .check = false }, symbol);
        }
    }

    fn epilogue(self: *Emitter) !void {
        try self.restore();
        try self.emit(.ret_x, &.{.{ .reg = link }});
    }

    const PairAccess = struct {
        store: bool,
        class: u8,
        rt: u5,
        base: u5,
        offset: i64,
    };

    fn pairAccessOf(self: *const Emitter, i: u32) ?PairAccess {
        const data = self.f.insts[i];
        const op: Op = @fromBackingInt(data.opcode);
        const locs = self.a.operand_locs[data.operands.start..data.operands.end()];
        return switch (op) {
            .mload_8 => .{ .store = false, .class = gpr, .rt = reg(locs[0]), .base = reg(locs[1]), .offset = ops.unpack(.mload_8, 0, data.imm) },
            .mstore_8 => .{ .store = true, .class = gpr, .rt = reg(locs[0]), .base = reg(locs[1]), .offset = ops.unpack(.mstore_8, 0, data.imm) },
            .mclear_8 => .{ .store = true, .class = gpr, .rt = spec.zr.index, .base = reg(locs[0]), .offset = ops.unpack(.mclear_8, 0, data.imm) },
            .mload_f64 => .{ .store = false, .class = fpr, .rt = reg(locs[0]), .base = reg(locs[1]), .offset = ops.unpack(.mload_f64, 0, data.imm) },
            .mstore_f64 => .{ .store = true, .class = fpr, .rt = reg(locs[0]), .base = reg(locs[1]), .offset = ops.unpack(.mstore_f64, 0, data.imm) },
            .fload_8 => .{ .store = false, .class = gpr, .rt = reg(locs[0]), .base = sp, .offset = @as(i64, self.objects_base) + data.imm },
            .fstore_8 => .{ .store = true, .class = gpr, .rt = reg(locs[0]), .base = sp, .offset = @as(i64, self.objects_base) + data.imm },
            .fclear_8 => .{ .store = true, .class = gpr, .rt = spec.zr.index, .base = sp, .offset = @as(i64, self.objects_base) + data.imm },
            .fload_f64 => .{ .store = false, .class = fpr, .rt = reg(locs[0]), .base = sp, .offset = @as(i64, self.objects_base) + data.imm },
            .fstore_f64 => .{ .store = true, .class = fpr, .rt = reg(locs[0]), .base = sp, .offset = @as(i64, self.objects_base) + data.imm },
            .incoming_load_8 => blk: {
                const inc = self.incomingBaseOffset(data.imm);
                break :blk .{ .store = false, .class = gpr, .rt = reg(locs[0]), .base = @intCast(inc.base), .offset = inc.offset };
            },
            .outgoing_store_8 => .{ .store = true, .class = gpr, .rt = reg(locs[0]), .base = sp, .offset = data.imm },
            else => null,
        };
    }

    fn tryPairInst(self: *Emitter, first_inst: u32, second_inst: u32) !bool {
        const a0 = self.pairAccessOf(first_inst) orelse return false;
        const a1 = self.pairAccessOf(second_inst) orelse return false;
        if (a0.store != a1.store or a0.class != a1.class or a0.base != a1.base) return false;
        if (!a0.store) {
            if (a0.rt == a1.rt) return false;
            if (a0.class == gpr and a0.rt == a0.base) return false;
        }
        var lo: i64 = undefined;
        var r_lo: u5 = undefined;
        var r_hi: u5 = undefined;
        if (a1.offset == a0.offset + 8) {
            lo = a0.offset;
            r_lo = a0.rt;
            r_hi = a1.rt;
        } else if (a0.offset == a1.offset + 8) {
            lo = a1.offset;
            r_lo = a1.rt;
            r_hi = a0.rt;
        } else return false;
        if (@rem(lo, 8) != 0 or lo < -512 or lo > 504) return false;
        try self.emit(pairId(a0.store, a0.class), &.{ .{ .reg = r_lo }, .{ .reg = r_hi }, .{ .mem = .baseOffset(a0.base, lo) } });
        return true;
    }

    fn instruction(self: *Emitter, block: u32, i: u32) !void {
        @setEvalBranchQuota(10_000);
        const data = self.f.insts[i];
        const span = data.operands;
        const locs = self.a.operand_locs[span.start..span.end()];
        const op: Op = @fromBackingInt(data.opcode);
        switch (op) {
            .copy => try self.move(locs[0], mcfg.alloc.Source.fromLocation(locs[1])),
            .args, .reserve => {},
            .incoming_addr => {
                const inc = self.incomingBaseOffset(data.imm);
                try self.addInto(reg(locs[0]), inc.base, inc.offset);
            },
            .outgoing_addr => try self.addInto(reg(locs[0]), sp, data.imm),
            .incoming_load_1, .incoming_load_2, .incoming_load_4, .incoming_load_8 => {
                const inc = self.incomingBaseOffset(data.imm);
                try self.framed(op, reg(locs[0]), inc.base, inc.offset);
            },
            .outgoing_store_1, .outgoing_store_2, .outgoing_store_4, .outgoing_store_8 => try self.framed(op, reg(locs[0]), sp, data.imm),
            .jump => try self.leave(block),
            .ret => try self.epilogue(),
            .faddr => try self.addInto(reg(locs[0]), sp, @as(i64, self.objects_base) + data.imm),
            .call => {
                try self.materialize(scratch, data.imm);
                try self.emit(.blr_x, &.{.{ .reg = scratch }});
            },
            .call_direct => {
                if (self.options.symbol_mode == .direct_far) {
                    try self.emitAbs64(scratch, data.imm);
                    try self.emit(.blr_x, &.{.{ .reg = scratch }});
                } else {
                    const start = self.code.bytes.items.len;
                    try self.emit(.bl_rel26, &.{.{ .rel = 0 }});
                    try self.relocate(start, .bl_rel26, 0, .{ .param = 0, .kind = .relative }, data.imm);
                }
            },
            .call_far => {
                try self.run(.got_addr, pack(.got_addr, &.{data.imm}), &.{here(scratch)});
                try self.emit(.blr_x, &.{.{ .reg = scratch }});
            },
            .call_indirect => try self.emit(.blr_x, &.{.{ .reg = reg(locs[locs.len - 1]) }}),
            .thread_call => {
                try self.run(.thread_descriptor, pack(.thread_descriptor, &.{data.imm}), &.{here(0)});
                try self.emit(.ldr_x_m64, &.{ .{ .reg = scratch }, .{ .mem = .baseOffset(0, 0) } });
                try self.emit(.blr_x, &.{.{ .reg = scratch }});
            },
            .syscall => try self.emit(.svc_imm16, &.{.{ .imm = 0 }}),
            .syscall_carry => {
                try self.emit(.orr_x_x_x_shift_imm6, &.{ .{ .reg = scratch }, .{ .reg = zero }, .{ .reg = reg(locs[locs.len - 1]) }, .{ .imm = 0 }, .{ .imm = 0 } });
                try self.emit(.svc_imm16, &.{.{ .imm = 0x80 }});
                try self.emit(.csneg_x_x_x_cond, &.{ .{ .reg = 0 }, .{ .reg = 0 }, .{ .reg = 0 }, .{ .cond = .cc } });
            },
            .jmp_indirect => {
                try self.restore();
                try self.emit(.br_x, &.{.{ .reg = tail_target }});
            },
            .jmp_direct => {
                try self.restore();
                if (self.options.symbol_mode == .direct_far) {
                    try self.emitAbs64(scratch, data.imm);
                    try self.emit(.br_x, &.{.{ .reg = scratch }});
                } else {
                    const start = self.code.bytes.items.len;
                    try self.emit(.b_rel26, &.{.{ .rel = 0 }});
                    try self.relocate(start, .b_rel26, 0, .{ .param = 0, .kind = .relative }, data.imm);
                }
            },
            .jump_table => try self.jumpTable(block, reg(locs[0])),
            .cmp32_imm_jcc3 => {
                const lhs = reg(locs[0]);
                if (data.imm >= 0 and data.imm < 4096) {
                    try self.emit(.subs_w_wsp_imm12_sh, &.{ .{ .reg = zero }, .{ .reg = lhs }, .{ .imm = data.imm }, .{ .imm = 0 } });
                } else if (data.imm < 0 and data.imm > -4096) {
                    try self.emit(.adds_w_wsp_imm12_sh, &.{ .{ .reg = zero }, .{ .reg = lhs }, .{ .imm = -data.imm }, .{ .imm = 0 } });
                } else {
                    try self.materialize(scratch, data.imm);
                    try self.emit(.subs_w_w_w_shift_imm5, &.{ .{ .reg = zero }, .{ .reg = lhs }, .{ .reg = scratch }, .{ .imm = 0 }, .{ .imm = 0 } });
                }
                try self.branch3(block);
            },
            .got_addr, .global_addr => |o| {
                if (self.options.symbol_mode != .elf) {
                    try self.emitAbs64(reg(locs[0]), data.imm);
                } else {
                    switch (o) {
                        .got_addr => try self.steps(.got_addr, comptime ops.def(.got_addr).?.forms[0].template, block, data.imm, locs),
                        .global_addr => try self.steps(.global_addr, comptime ops.def(.global_addr).?.forms[0].template, block, data.imm, locs),
                        else => unreachable,
                    }
                }
            },
            inline else => |o| try self.steps(o, comptime ops.def(o).?.forms[0].template, block, data.imm, locs),
        }
    }

    fn framed(self: *Emitter, op: Op, rt: u5, base: u8, offset: i64) !void {
        const access: struct { id: spec.Id, size: u8 } = switch (op) {
            .incoming_load_1 => .{ .id = .ldrb_w_m8, .size = 1 },
            .incoming_load_2 => .{ .id = .ldrh_w_m16, .size = 2 },
            .incoming_load_4 => .{ .id = .ldr_w_m32, .size = 4 },
            .incoming_load_8 => .{ .id = .ldr_x_m64, .size = 8 },
            .outgoing_store_1 => .{ .id = .strb_w_m8, .size = 1 },
            .outgoing_store_2 => .{ .id = .strh_w_m16, .size = 2 },
            .outgoing_store_4 => .{ .id = .str_w_m32, .size = 4 },
            .outgoing_store_8 => .{ .id = .str_x_m64, .size = 8 },
            else => unreachable,
        };
        var at: u8 = base;
        var disp = offset;
        if (disp < 0 or @rem(disp, access.size) != 0 or @divExact(disp, access.size) >= (1 << 12)) {
            try self.addInto(scratch, base, disp);
            at = scratch;
            disp = 0;
        }
        try self.emit(access.id, &.{ .{ .reg = rt }, .{ .mem = .baseOffset(@intCast(at), disp) } });
    }

    fn steps(self: *Emitter, comptime op: Op, comptime t: spec.Template, block: u32, imm: i64, locs: []const Location) !void {
        inline for (t.steps) |s| {
            const e = comptime spec.entry(s.id);
            var values: [e.operands.len]spec.Value = undefined;
            var target_operand: ?u8 = null;
            inline for (s.args, e.operands, 0..) |arg, operand, k| values[k] = switch (arg) {
                .read, .write, .clear => |n| .{ .reg = reg(locs[n]) },
                .rw => |rw| .{ .reg = reg(locs[rw.write]) },
                .register, .reserved => |r| .{ .reg = physical(r) },
                .address => |a| .{ .mem = try self.address(op, operand, a, imm, locs) },
                .imm => |v| switch (operand.kind) {
                    .condition => .{ .cond = @fromBackingInt(@as(u4, @intCast(immediate(op, v, imm)))) },
                    .relative => .{ .rel = immediate(op, v, imm) },
                    else => .{ .imm = immediate(op, v, imm) },
                },
                .target => blk: {
                    target_operand = k;
                    break :blk .{ .rel = 0 };
                },
                .past => @compileError(@tagName(s.id) ++ ": no aarch64 op passes over its own steps"),
            };
            const i = spec.Inst.init(s.id, &values);
            const start = self.code.bytes.items.len;
            if (target_operand) |k| try self.branch(block, i, k) else try self.put(i);
            inline for (s.args, 0..) |arg, k| if (comptime symbolOf(arg)) |sym| {
                try self.relocate(start, s.id, k, sym, ops.unpack(op, sym.param, imm));
            };
        }
    }

    fn symbolOf(comptime arg: isa.machine.Arg) ?isa.machine.Symbol {
        return switch (arg) {
            .imm => |v| if (v == .symbol) v.symbol else null,
            .address => |a| if (a.disp == .symbol) a.disp.symbol else null,
            else => null,
        };
    }

    fn immediate(comptime op: Op, comptime v: isa.machine.Imm, imm: i64) i64 {
        return switch (v) {
            .literal => |n| n,
            .param => |k| ops.unpack(op, k, imm),
            .symbol => 0,
        };
    }

    fn relocate(self: *Emitter, start: usize, comptime id: spec.Id, comptime operand: usize, comptime symbol: isa.machine.Symbol, id_value: i64) !void {
        try self.code.relocs.append(self.gpa, .{ .offset = @intCast(start), .symbol = @intCast(id_value), .site = spec.relocation(id, operand, symbol, 4), .branch = comptime spec.entry(id).control.branches() });
    }

    fn reg(loc: Location) u5 {
        return @intCast(loc.reg.index);
    }

    fn physical(comptime r: spec.Reg) u5 {
        return if (r.class == spec.stack) sp else @intCast(r.index);
    }

    fn address(self: *Emitter, comptime op: Op, comptime operand: spec.Operand, comptime a: isa.machine.Address, imm: i64, locs: []const Location) !spec.Mem {
        if (comptime a.segment != .none) @compileError(@tagName(op) ++ ": aarch64 has no segment override");
        if (comptime a.index != null and a.scale != 0 and a.scale != spec.accessScale(operand)) @compileError(@tagName(op) ++ ": an index is scaled by the access size or not at all");
        var m: spec.Mem = .{ .base = undefined, .offset = immediate(op, a.disp, imm) };
        if (a.index) |n| {
            m.index = reg(locs[n]);
            m.shift = a.scale != 0;
        }
        if (comptime a.disp == .symbol and a.base.? == .frame) @compileError(@tagName(op) ++ ": a symbol is not a frame offset");
        switch (a.base.?) {
            .operand => |n| m.base = reg(locs[n]),
            .register => |r| m.base = physical(r),
            .pc => @compileError(@tagName(op) ++ ": aarch64 has no pc-relative address operand"),
            .frame => {
                m.base = sp;
                m.offset += self.objects_base;
                const direct = if (a.index == null) (comptime spec.displacement(operand)).contains(m.offset) else m.offset == 0;
                if (!direct) {
                    try self.addInto(scratch, sp, m.offset);
                    m.base = scratch;
                    m.offset = 0;
                }
            },
        }
        return m;
    }

    fn leave(self: *Emitter, block: u32) !void {
        const f = self.f;
        const edge_index = f.blocks[block].succs.start;
        try self.moves(self.a.edgeMoves(edge_index));
        const to = self.plan.forward[f.edges[edge_index].target];
        if (to != self.plan.following(block)) try self.branchTo(spec.Inst.init(.b_rel26, &.{.{ .rel = 0 }}), 0, to);
    }

    fn branchTo(self: *Emitter, i: spec.Inst, operand: u8, block: u32) !void {
        if (self.long_branches and i.id != .b_rel26) {
            var inv = inverse(i);
            inv.operands[operand] = .{ .rel = 8 };
            try self.put(inv);
            const jump = spec.Inst.init(.b_rel26, &.{.{ .rel = 0 }});
            try self.fixups.append(self.gpa, .{ .at = @intCast(self.code.bytes.items.len), .block = block, .inst = jump, .operand = 0 });
            try self.put(jump);
            return;
        }
        try self.fixups.append(self.gpa, .{ .at = @intCast(self.code.bytes.items.len), .block = block, .inst = i, .operand = operand });
        try self.put(i);
    }

    fn inverse(i: spec.Inst) spec.Inst {
        var out = i;
        switch (i.id) {
            .b_rel19_cond => out.operands[1] = .{ .cond = i.operands[1].cond.invert() },
            .cbz_x_rel19 => out.id = .cbnz_x_rel19,
            .cbnz_x_rel19 => out.id = .cbz_x_rel19,
            .cbz_w_rel19 => out.id = .cbnz_w_rel19,
            .cbnz_w_rel19 => out.id = .cbz_w_rel19,
            else => unreachable,
        }
        return out;
    }

    fn branch(self: *Emitter, block: u32, i: spec.Inst, operand: u8) !void {
        const succs = self.f.blockSuccs(block);
        const taken = self.plan.forward[succs[0].target];
        const other = self.plan.forward[succs[1].target];
        const next = self.plan.following(block);
        if (taken == next) {
            try self.branchTo(inverse(i), operand, other);
        } else {
            try self.branchTo(i, operand, taken);
            if (other != next) try self.branchTo(spec.Inst.init(.b_rel26, &.{.{ .rel = 0 }}), 0, other);
        }
    }

    fn jumpTable(self: *Emitter, block: u32, index: u5) !void {
        const succs = self.f.blockSuccs(block);
        const span: i64 = @intCast(succs.len - 1);
        if (span < 4096) {
            try self.emit(.subs_x_xsp_imm12_sh, &.{ .{ .reg = zero }, .{ .reg = index }, .{ .imm = span }, .{ .imm = 0 } });
        } else {
            try self.materialize(scratch, span);
            try self.emit(.subs_x_x_x_shift_imm6, &.{ .{ .reg = zero }, .{ .reg = index }, .{ .reg = scratch }, .{ .imm = 0 }, .{ .imm = 0 } });
        }
        try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .cs } }), 0, self.plan.forward[succs[0].target]);
        const adr: u32 = @intCast(self.code.bytes.items.len);
        try self.emit(.adr_x_rel21, &.{ .{ .reg = scratch }, .{ .rel = if (self.long_branches) 16 else 0 } });
        try self.emit(.ldrsw_x_mi32, &.{ .{ .reg = table_entry }, .{ .mem = .baseIndex(scratch, index, true) } });
        try self.emit(.add_x_x_x_shift_imm6, &.{ .{ .reg = scratch }, .{ .reg = scratch }, .{ .reg = table_entry }, .{ .imm = 0 }, .{ .imm = 0 } });
        const site: u32 = @intCast(self.code.bytes.items.len);
        try self.emit(.br_x, &.{.{ .reg = scratch }});
        if (self.long_branches) {
            const at: u32 = @intCast(self.code.bytes.items.len);
            for (succs[1..]) |s| {
                try self.fixups.append(self.gpa, .{ .at = @intCast(self.code.bytes.items.len), .block = self.plan.forward[s.target], .inst = undefined, .operand = 0, .table = at });
                try self.code.bytes.appendNTimes(self.gpa, 0, 4);
            }
            try self.code.tables.append(self.gpa, .{ .jump = site, .at = at, .count = @intCast(succs.len - 1) });
            return;
        }
        const first: u32 = @intCast(self.table_targets.items.len);
        for (succs[1..]) |s| try self.table_targets.append(self.gpa, self.plan.forward[s.target]);
        try self.tables.append(self.gpa, .{ .adr = adr, .jump = site, .first = first, .count = @intCast(succs.len - 1) });
    }

    fn branch3(self: *Emitter, block: u32) !void {
        const succs = self.f.blockSuccs(block);
        const gt = self.plan.forward[succs[0].target];
        const eq = self.plan.forward[succs[1].target];
        const lt = self.plan.forward[succs[2].target];
        const next = self.plan.following(block);
        if (gt == next) {
            try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .eq } }), 0, eq);
            try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .lt } }), 0, lt);
        } else if (eq == next) {
            try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .gt } }), 0, gt);
            try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .lt } }), 0, lt);
        } else if (lt == next) {
            try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .gt } }), 0, gt);
            try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .eq } }), 0, eq);
        } else {
            try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .gt } }), 0, gt);
            try self.branchTo(spec.Inst.init(.b_rel19_cond, &.{ .{ .rel = 0 }, .{ .cond = .eq } }), 0, eq);
            try self.branchTo(spec.Inst.init(.b_rel26, &.{.{ .rel = 0 }}), 0, lt);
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

pub fn encodeConfigured(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, cfg: layout.EncodeConfig) !Code {
    return encodeWithOptions(gpa, f, a, .{
        .slot = cfg.slot,
        .frame_pointers = cfg.frame_pointers,
        .async_unwind = cfg.async_unwind,
        .optimize_for_size = cfg.optimize_for_size,
    });
}

pub fn encodeWithOptions(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, options: EncodeOptions) !Code {
    return encodePass(gpa, f, a, options, false) catch |err| switch (err) {
        error.BranchOutOfRange => return encodePass(gpa, f, a, options, true),
        else => return err,
    };
}

fn encodePass(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, options: EncodeOptions, long_branches: bool) !Code {
    var plan = try layout.Plan.init(gpa, f, a, @backingInt(Op.jump));
    defer plan.deinit(gpa);
    var code: Code = .{};
    if (options.optimize_for_size) code.alignment = 4;
    errdefer code.deinit(gpa);
    code.block_offsets = try gpa.alloc(u32, f.blocks.len);
    code.block_instructions = try gpa.alloc(u32, f.blocks.len);
    code.block_moves = try gpa.alloc(u32, f.blocks.len);
    var e: Emitter = .{ .gpa = gpa, .f = f, .a = a, .code = &code, .plan = &plan, .slot = options.slot, .options = options, .long_branches = long_branches };
    defer e.fixups.deinit(gpa);
    defer e.tables.deinit(gpa);
    defer e.table_targets.deinit(gpa);
    defer e.saved.deinit(gpa);
    if (options.direct_stub_params) |n| {
        if (n == 1) {
            try e.emit(.ldr_x_m64, &.{ .{ .reg = 0 }, .{ .mem = .baseOffset(0, 0) } });
        } else if (n > 1) {
            try e.emit(.orr_x_x_x_shift_imm6, &.{ .{ .reg = 9 }, .{ .reg = zero }, .{ .reg = 0 }, .{ .imm = 0 }, .{ .imm = 0 } });
            for (0..n) |k| {
                try e.emit(.ldr_x_m64, &.{ .{ .reg = @intCast(k) }, .{ .mem = .baseOffset(9, @intCast(8 * k)) } });
            }
        }
        code.direct = @intCast(code.bytes.items.len);
    }
    try e.prologue();
    for (plan.order) |b| {
        code.block_offsets[b] = @intCast(code.bytes.items.len);
        const start_insts = code.instructions;
        const start_moves = code.moves;
        if (plan.skip[b]) {
            code.block_instructions[b] = 0;
            code.block_moves[b] = 0;
            continue;
        }
        if (e.cfi_need_restore) {
            try e.cfiAt();
            try e.cfi.restoreState(gpa, &code.unwind);
            e.cfi_need_restore = false;
        }
        try e.moves(layout.entryMoves(f, a, b));
        const block = f.blocks[b];
        var i: u32 = block.insts.start;
        while (i < block.insts.end()) {
            if (a.isElided(i)) {
                try e.moves(a.gapMoves(i));
                i += 1;
                continue;
            }
            try code.mark(gpa, f, i);
            try e.moves(a.gapMoves(i));
            if (i + 1 < block.insts.end() and !a.isElided(i + 1) and a.gapMoves(i + 1).len == 0) {
                if (try e.tryPairInst(i, i + 1)) {
                    i += 2;
                    continue;
                }
            }
            try e.instruction(b, i);
            i += 1;
        }
        code.block_instructions[b] = code.instructions - start_insts;
        code.block_moves[b] = code.moves - start_moves;
    }
    for (e.tables.items) |t| {
        const at: u32 = @intCast(code.bytes.items.len);
        const adr = spec.encode(spec.Inst.init(.adr_x_rel21, &.{ .{ .reg = scratch }, .{ .rel = @as(i64, at) - t.adr } })) catch return error.BranchOutOfRange;
        @memcpy(code.bytes.items[t.adr..][0..4], adr.slice());
        for (e.table_targets.items[t.first..][0..t.count]) |to| {
            try e.fixups.append(gpa, .{ .at = @intCast(code.bytes.items.len), .block = to, .inst = undefined, .operand = 0, .table = at });
            try code.bytes.appendNTimes(gpa, 0, 4);
        }
        try code.tables.append(gpa, .{ .jump = t.jump, .at = at, .count = t.count });
    }
    for (e.fixups.items) |fixup| {
        if (fixup.table) |base| {
            std.mem.writeInt(i32, code.bytes.items[fixup.at..][0..4], @intCast(@as(i64, code.block_offsets[fixup.block]) - base), .little);
            continue;
        }
        var patched = fixup.inst;
        patched.operands[fixup.operand] = .{ .rel = @as(i64, code.block_offsets[fixup.block]) - fixup.at };
        const bytes = spec.encode(patched) catch |err| return switch (err) {
            error.ImmediateOutOfRange => error.BranchOutOfRange,
            else => err,
        };
        @memcpy(code.bytes.items[fixup.at..][0..4], bytes.slice());
    }
    return code;
}
