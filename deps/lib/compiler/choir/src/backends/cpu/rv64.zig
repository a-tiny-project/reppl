const std = @import("std");
const isa = @import("isa");
const layout = @import("layout.zig");
const ops = @import("rv64_ops.zig");
const conventions = @import("convention.zig");
const select = @import("select");
const low = @import("low");

const spec = isa.riscv64.spec;
const mcfg = @import("mcfg");

const Allocator = std.mem.Allocator;
const Builder = mcfg.Builder;
const Operand = mcfg.Operand;
const Location = mcfg.Location;
const Reg = mcfg.Reg;
const VReg = mcfg.function.VReg;

pub const gpr: u8 = 0;
pub const fpr: u8 = 1;

pub const Op = ops.Op;
pub const pack = ops.pack;
pub const describe = ops.describe;
pub const terminate = ops.terminate;

fn isRemat(op: Op, imm: i64) bool {
    return switch (op) {
        .mov_i64 => imm >= std.math.minInt(i32) and imm <= std.math.maxInt(i32),
        .fconst_f32, .fconst_f64 => imm == 0,
        .faddr, .incoming_addr, .outgoing_addr, .global_addr => true,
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
        .remat = isRemat(op, imm),
        .flags = desc.flags,
    });
}

pub const argument_count = @min(convention.params[gpr].len, convention.params[fpr].len);
pub const zero: u8 = 0;
pub const link: u8 = 1;
pub const sp: u8 = 2;
pub const frame_pointer: u8 = 8;
pub const tail_target: u8 = 29;
pub const scratch1: u8 = ops.t5.index;
pub const scratch2: u8 = ops.t6.index;
pub const fp_scratch: u8 = ops.ft11.index;

const gpr_order = [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17, 5, 6, 7, 28, 29, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27 };
const fpr_order = [_]u8{ 10, 11, 12, 13, 14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 28, 29, 30, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27 };

pub const convention: *const low.abi.ConvTable = &low.abi.riscv64.choir;

fn calleeSaved(class: u8, index: u8) bool {
    if (class == gpr and index == frame_pointer) return false;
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
    .{ .name = "f", .register_count = 32, .allocatable = &fpr_order },
};

pub const target: mcfg.Target = .{
    .classes = &classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
};

const narrow_gprs = [_]u8{ 5, 6, 7, 28, 29, 9, 18 };
const narrow_fprs = [_]u8{ 0, 1, 2 };
pub const narrow_classes = [_]mcfg.function.ClassDesc{
    .{ .name = "x", .register_count = 32, .allocatable = &narrow_gprs },
    .{ .name = "f", .register_count = 32, .allocatable = &narrow_fprs },
};

pub const narrow_target: mcfg.Target = .{
    .classes = &narrow_classes,
    .copy_opcode = @backingInt(Op.copy),
    .jump_opcode = @backingInt(Op.jump),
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
    for (gpr_order) |index| {
        if (table.preservesBits(.{ .class = gpr, .index = index }, 64)) continue;
        if (contains(returned, .{ .class = gpr, .index = index })) continue;
        buffer[n] = .{ .class = gpr, .index = index };
        n += 1;
    }
    for (fpr_order) |index| {
        if (table.preservesBits(.{ .class = fpr, .index = index }, float_bits)) continue;
        if (contains(returned, .{ .class = fpr, .index = index })) continue;
        buffer[n] = .{ .class = fpr, .index = index };
        n += 1;
    }
    return buffer[0..n];
}

fn contains(regs: []const Reg, r: Reg) bool {
    for (regs) |x| if (x.class == r.class and x.index == r.index) return true;
    return false;
}

pub const Arg = struct { vreg: VReg, class: u8 };

pub const Placed = struct { vreg: VReg, reg: Reg };

pub const incoming_offset: i32 = 0;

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

pub fn systemCallAt(b: *Builder, block: u32, table: *const low.abi.ConvTable, results: []const Placed, arguments: []const Placed, float_bits: u16) !void {
    var operands: [17]Operand = undefined;
    var returned: [8]Reg = undefined;
    for (results, operands[0..results.len], returned[0..results.len]) |r, *o, *reg_out| {
        o.* = Operand.defFixed(r.vreg, r.reg.index);
        reg_out.* = r.reg;
    }
    var n = results.len;
    for (arguments) |a| {
        operands[n] = Operand.useFixed(a.vreg, a.reg.index);
        n += 1;
    }
    var clobbers: [64]Reg = undefined;
    try b.inst(block, .{
        .opcode = @backingInt(Op.syscall),
        .operands = operands[0..n],
        .clobbers = clobbersUnder(table, returned[0..results.len], &clobbers, float_bits),
        .flags = .clobber,
    });
}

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
    for (results, operands[0..results.len], returned[0..results.len]) |r, *o, *reg_out| {
        o.* = Operand.defFixed(r.vreg, r.reg.index);
        reg_out.* = r.reg;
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

        pub const Placed = rv64.Placed;
        pub const platform: *const abi.Target = platform_target;
        pub const gpr = rv64.gpr;
        pub const vector = rv64.fpr;

        const rv64 = @import("rv64.zig");

        pub fn place(r: abi.Reg) Reg {
            return .{ .class = if (r.class == abi.int) rv64.gpr else rv64.fpr, .index = r.index };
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
                .pointer => |p| pointerAccess(b, block, false, @intCast(size), dst, p, disp),
                .incoming => inst(b, block, try framed("incoming_load_", size), &.{dst}, incoming_offset + @as(i64, disp)),
                .outgoing, .frame => error.Unsupported,
            };
        }

        pub fn store(b: *Builder, block: u32, value: u32, at: Base, disp: u32, size: u32) Error!void {
            return switch (at) {
                .pointer => |p| pointerAccess(b, block, true, @intCast(size), value, p, disp),
                .outgoing => inst(b, block, try framed("outgoing_store_", size), &.{value}, disp),
                .incoming, .frame => error.Unsupported,
            };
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
            return inst(b, block, .sll_imm, &.{ dst, src }, pack(.sll_imm, &.{@as(i64, amount)}));
        }

        pub fn shiftRight(b: *Builder, block: u32, dst: u32, src: u32, amount: u32) Error!void {
            return inst(b, block, .srl_imm, &.{ dst, src }, pack(.srl_imm, &.{@as(i64, amount)}));
        }

        pub fn merge(b: *Builder, block: u32, dst: u32, x: u32, y: u32) Error!void {
            return inst(b, block, .alu_or, &.{ dst, x, y }, 0);
        }

        pub fn toInteger(b: *Builder, block: u32, dst: u32, src: u32) Error!void {
            return inst(b, block, .fmv_xd, &.{ dst, src }, 0);
        }

        pub fn toVector(b: *Builder, block: u32, dst: u32, src: u32) Error!void {
            return inst(b, block, .fmv_dx, &.{ dst, src }, 0);
        }

        pub fn toVectorSized(b: *Builder, block: u32, dst: u32, src: u32, size: u32) Error!void {
            if (size == 4) return inst(b, block, .fmv_wx, &.{ dst, src }, 0);
            return inst(b, block, .fmv_dx, &.{ dst, src }, 0);
        }

        pub fn constant(b: *Builder, block: u32, dst: u32, value: i64) Error!void {
            return rv64.load(b, block, dst, value);
        }

        pub fn argsAt(b: *Builder, block: u32, placed: []const rv64.Placed, objects: u32) Error!void {
            return rv64.argsAt(b, block, placed, objects);
        }

        pub fn retAt(b: *Builder, block: u32, placed: []const rv64.Placed) Error!void {
            return rv64.retAt(b, block, placed);
        }

        pub fn reserve(b: *Builder, block: u32, objects: u32, outgoing: u32) Error!void {
            return rv64.reserve(b, block, objects, outgoing);
        }

        pub fn callAt(b: *Builder, block: u32, defs: []const rv64.Placed, uses: []const rv64.Placed, symbol: u32, float_bits: u16) Error!void {
            return rv64.callAt(b, block, .call_direct, defs, uses, symbol, float_bits);
        }

        pub fn callIndirectAt(b: *Builder, block: u32, defs: []const rv64.Placed, uses: []const rv64.Placed, callee: u32, float_bits: u16) Error!void {
            return rv64.callIndirectAt(b, block, defs, uses, callee, float_bits);
        }

        pub fn tailAt(b: *Builder, block: u32, uses: []const rv64.Placed, symbol: u32) Error!void {
            return rv64.jmpDirectAt(b, block, uses, symbol);
        }

        pub fn tailIndirectAt(b: *Builder, block: u32, uses: []const rv64.Placed, callee: u32) Error!void {
            return rv64.jmpIndirectAt(b, block, uses, callee);
        }

        pub fn syscallAt(b: *Builder, block: u32, defs: []const rv64.Placed, uses: []const rv64.Placed, float_bits: u16) Error!void {
            const table = platform.conventions[low.module.conv_syscall];
            return rv64.systemCallAt(b, block, table, defs, uses, float_bits);
        }
    };
}

pub fn load(b: *Builder, block: u32, d: VReg, value: i64) !void {
    try inst(b, block, .mov_i64, &.{d}, value);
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

pub fn pointerAccess(b: *Builder, block: u32, store: bool, size: u8, value: VReg, base_reg: VReg, disp: i64) !void {
    const direct = if (store) sized("mstore_", size) else sized("mload_", size);
    if (disp >= -2048 and disp <= 2047) return inst(b, block, direct, &.{ value, base_reg }, pack(direct, &.{disp}));
    const c = try b.vreg(gpr);
    const at = try b.vreg(gpr);
    try load(b, block, c, disp);
    try inst(b, block, .alu_add, &.{ at, base_reg, c }, 0);
    try inst(b, block, direct, &.{ value, at }, pack(direct, &.{0}));
}

pub const Code = layout.Code;

const Fixup = struct { at: u32, block: u32, inst: spec.Inst, operand: u8 };

const Emitter = struct {
    gpa: Allocator,
    f: *const mcfg.Function,
    a: *const mcfg.Allocation,
    code: *Code,
    plan: *const layout.Plan,
    long_branches: bool = false,
    fixups: std.ArrayList(Fixup) = .empty,
    saved: std.ArrayList(Reg) = .empty,
    frame_bytes: u32 = 0,
    total_frame: u32 = 0,
    outgoing: u32 = 0,
    objects_base: u32 = 0,
    saved_base: u32 = 0,

    fn put(self: *Emitter, i: spec.Inst) !void {
        const bytes = try spec.encode(i);
        try self.code.bytes.appendSlice(self.gpa, bytes.slice());
        self.code.instructions += 1;
    }

    fn emit(self: *Emitter, id: spec.Id, values: []const spec.Value) !void {
        try self.put(spec.Inst.init(id, values));
    }

    fn fits12(v: i64) bool {
        return v >= -2048 and v <= 2047;
    }

    fn materialize(self: *Emitter, rd: u5, value: i64) !void {
        if (fits12(value)) {
            try self.emit(.addi_x_x_imm12, &.{ .{ .reg = rd }, .{ .reg = zero }, .{ .imm = value } });
            return;
        }
        if (value >= std.math.minInt(i32) and value <= std.math.maxInt(i32)) {
            const v32: i32 = @intCast(value);
            const lo: i32 = @as(i12, @truncate(v32));
            const hi32: i32 = v32 -% lo;
            try self.emit(.lui_x_imm20, &.{ .{ .reg = rd }, .{ .imm = @as(i64, hi32) } });
            if (lo != 0) {
                try self.emit(.addiw_w_w_imm12, &.{ .{ .reg = rd }, .{ .reg = rd }, .{ .imm = @as(i64, lo) } });
            }
            return;
        }
        const lo12: i64 = @as(i12, @truncate(value));
        if (lo12 == 0) {
            const tz: u6 = @intCast(@ctz(@as(u64, @bitCast(value))));
            try self.materialize(rd, value >> tz);
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = rd }, .{ .reg = rd }, .{ .imm = @as(i64, tz) } });
            return;
        }
        const rest: i64 = (value -% lo12) >> 12;
        try self.materialize(rd, rest);
        try self.emit(.slli_x_x_imm6, &.{ .{ .reg = rd }, .{ .reg = rd }, .{ .imm = 12 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = rd }, .{ .reg = rd }, .{ .imm = lo12 } });
    }

    fn addInto(self: *Emitter, rd: u5, rn: u5, value: i64) !void {
        if (fits12(value)) {
            try self.emit(.addi_x_x_imm12, &.{ .{ .reg = rd }, .{ .reg = rn }, .{ .imm = value } });
            return;
        }
        const tmp: u5 = if (rn == scratch1) scratch2 else scratch1;
        try self.materialize(tmp, value);
        try self.emit(.add_x_x_x, &.{ .{ .reg = rd }, .{ .reg = rn }, .{ .reg = tmp } });
    }

    fn accessBase(self: *Emitter, id: spec.Id, rt: u5, base_reg: u5, offset: i64) !void {
        if (fits12(offset)) {
            try self.emit(id, &.{ .{ .reg = rt }, .{ .mem = .baseOffset(base_reg, offset) } });
            return;
        }
        const tmp: u5 = if (base_reg == scratch1) scratch2 else scratch1;
        try self.materialize(tmp, offset);
        try self.emit(.add_x_x_x, &.{ .{ .reg = tmp }, .{ .reg = base_reg }, .{ .reg = tmp } });
        try self.emit(id, &.{ .{ .reg = rt }, .{ .mem = .baseOffset(tmp, 0) } });
    }

    fn slotOffset(self: *const Emitter, slot_index: u32) i64 {
        return @as(i64, self.outgoing) + 8 * @as(i64, slot_index);
    }

    fn wordId(store: bool, class: u8) spec.Id {
        if (class == gpr) return if (store) .sd_x_ms64 else .ld_x_ml64;
        return if (store) .fsd_fd_ms64 else .fld_fd_ml64;
    }

    fn preserve(self: *Emitter, store: bool, saved: Reg, offset: i64) !void {
        try self.accessBase(wordId(store, saved.class), @intCast(saved.index), sp, offset);
    }

    fn classOf(self: *const Emitter, loc: Location) u8 {
        return switch (loc) {
            .reg => |q| q.class,
            .slot => |k| self.a.slot_classes[k],
        };
    }

    fn emitRemat(self: *Emitter, dst: Location, inst_id: u32) !void {
        self.code.moves += 1;
        const data = self.f.insts[inst_id];
        const op: Op = @fromBackingInt(data.opcode);
        const locs = [1]Location{dst};
        switch (op) {
            .mov_i64 => try self.materialize(reg(dst), data.imm),
            .fconst_f32 => {
                try self.emit(.fmv_w_x_fs_w, &.{ .{ .reg = reg(dst) }, .{ .reg = zero } });
            },
            .fconst_f64 => {
                try self.emit(.fmv_d_x_fd_x, &.{ .{ .reg = reg(dst) }, .{ .reg = zero } });
            },
            .faddr => try self.addInto(reg(dst), sp, @as(i64, self.objects_base) + data.imm),
            .incoming_addr => try self.addInto(reg(dst), frame_pointer, data.imm),
            .outgoing_addr => try self.addInto(reg(dst), sp, data.imm),
            .global_addr => try self.steps(.global_addr, comptime ops.def(.global_addr).?.forms[0].template, 0, data.imm, &locs),
            else => unreachable,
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
                    try self.emit(.addi_x_x_imm12, &.{ .{ .reg = reg(dst) }, .{ .reg = reg(src_loc) }, .{ .imm = 0 } })
                else
                    try self.emit(.fsgnj_d_fd_fd_fd, &.{ .{ .reg = reg(dst) }, .{ .reg = reg(src_loc) }, .{ .reg = reg(src_loc) } }),
                .slot => |k| try self.accessBase(wordId(false, class), reg(dst), sp, self.slotOffset(k)),
            },
            .slot => |k| try self.accessBase(wordId(true, class), reg(src_loc), sp, self.slotOffset(k)),
        }
    }

    fn moves(self: *Emitter, list: []const mcfg.alloc.Move) !void {
        for (list) |m| try self.move(m.dst, m.src);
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
        for ([_]u8{ gpr, fpr }) |class| {
            for (0..32) |k| {
                const index: u8 = @intCast(k);
                if (calleeSaved(class, index) and used[class] & (@as(u32, 1) << @intCast(index)) != 0) {
                    try self.saved.append(self.gpa, .{ .class = class, .index = index });
                }
            }
        }
        var objects: u32 = 0;
        var outgoing: u32 = 0;
        for (self.f.insts) |data| {
            if (data.opcode == @backingInt(Op.args)) objects = @max(objects, @as(u32, @intCast(data.imm)));
            if (data.opcode == @backingInt(Op.reserve)) {
                const extent: u64 = @bitCast(data.imm);
                objects = @max(objects, @as(u32, @truncate(extent)));
                outgoing = @max(outgoing, @as(u32, @intCast(extent >> 32)));
            }
        }
        self.outgoing = std.mem.alignForward(u32, outgoing, 16);
        self.objects_base = self.outgoing + std.mem.alignForward(u32, 8 * self.a.slotCount(), 16);
        self.saved_base = self.objects_base + std.mem.alignForward(u32, objects, 16);
        self.frame_bytes = std.mem.alignForward(u32, self.saved_base + 8 * @as(u32, @intCast(self.saved.items.len)), 16);
        self.total_frame = 16 + self.frame_bytes;
        self.code.frame_bytes = self.total_frame;

        try self.adjustStack(false);
        try self.accessBase(.sd_x_ms64, link, sp, @as(i64, self.total_frame) - 8);
        try self.accessBase(.sd_x_ms64, frame_pointer, sp, @as(i64, self.total_frame) - 16);
        try self.addInto(frame_pointer, sp, @as(i64, self.total_frame));
        for (self.saved.items, 0..) |saved, k| {
            try self.preserve(true, saved, @as(i64, self.saved_base) + 8 * @as(i64, @intCast(k)));
        }
    }

    fn adjustStack(self: *Emitter, release: bool) !void {
        const delta: i64 = if (release) @as(i64, self.total_frame) else -@as(i64, self.total_frame);
        if (fits12(delta)) {
            try self.emit(.addi_x_x_imm12, &.{ .{ .reg = sp }, .{ .reg = sp }, .{ .imm = delta } });
            return;
        }
        try self.materialize(scratch1, @as(i64, self.total_frame));
        try self.emit(if (release) .add_x_x_x else .sub_x_x_x, &.{ .{ .reg = sp }, .{ .reg = sp }, .{ .reg = scratch1 } });
    }

    fn markUsed(used: *[2]u32, loc: Location) void {
        switch (loc) {
            .reg => |q| used[q.class] |= @as(u32, 1) << @intCast(q.index),
            .slot => {},
        }
    }

    fn restore(self: *Emitter) !void {
        for (self.saved.items, 0..) |saved, k| {
            try self.preserve(false, saved, @as(i64, self.saved_base) + 8 * @as(i64, @intCast(k)));
        }
        try self.accessBase(.ld_x_ml64, link, sp, @as(i64, self.total_frame) - 8);
        try self.accessBase(.ld_x_ml64, frame_pointer, sp, @as(i64, self.total_frame) - 16);
        try self.adjustStack(true);
    }

    fn epilogue(self: *Emitter) !void {
        try self.restore();
        try self.emit(.jalr_x_x_imm12, &.{ .{ .reg = zero }, .{ .reg = link }, .{ .imm = 0 } });
    }

    fn emitClz(self: *Emitter, dst: u5, src: u5, is_32: bool) !void {
        if (is_32) {
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = 32 } });
        } else {
            try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = 0 } });
        }
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = zero }, .{ .imm = if (is_32) 32 else 64 } });
        try self.emit(.beq_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = 24 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = zero }, .{ .imm = 0 } });
        try self.emit(.blt_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = 16 } });
        try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch1 }, .{ .reg = scratch1 }, .{ .imm = 1 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 1 } });
        try self.emit(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = -12 } });
    }

    fn emitCtz(self: *Emitter, dst: u5, src: u5, is_32: bool) !void {
        if (is_32) {
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = 32 } });
            try self.emit(.srli_x_x_imm6, &.{ .{ .reg = scratch1 }, .{ .reg = scratch1 }, .{ .imm = 32 } });
        } else {
            try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = 0 } });
        }
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = zero }, .{ .imm = if (is_32) 32 else 64 } });
        try self.emit(.beq_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = 28 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = zero }, .{ .imm = 0 } });
        try self.emit(.andi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = scratch1 }, .{ .imm = 1 } });
        try self.emit(.bne_x_x_rel12, &.{ .{ .reg = scratch2 }, .{ .reg = zero }, .{ .rel = 16 } });
        try self.emit(.srli_x_x_imm6, &.{ .{ .reg = scratch1 }, .{ .reg = scratch1 }, .{ .imm = 1 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 1 } });
        try self.emit(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = -16 } });
    }

    fn emitPopcnt(self: *Emitter, dst: u5, src: u5, is_32: bool) !void {
        if (is_32) {
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = 32 } });
            try self.emit(.srli_x_x_imm6, &.{ .{ .reg = scratch1 }, .{ .reg = scratch1 }, .{ .imm = 32 } });
        } else {
            try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = 0 } });
        }
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = zero }, .{ .imm = 0 } });
        try self.emit(.beq_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = 20 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = scratch1 }, .{ .imm = -1 } });
        try self.emit(.and_x_x_x, &.{ .{ .reg = scratch1 }, .{ .reg = scratch1 }, .{ .reg = scratch2 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 1 } });
        try self.emit(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = -16 } });
    }

    fn emitBswap(self: *Emitter, dst: u5, tmp: u5, src: u5, is_32: bool) !void {
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = 0 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = zero }, .{ .imm = 0 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = zero }, .{ .imm = if (is_32) 4 else 8 } });
        try self.emit(.andi_x_x_imm12, &.{ .{ .reg = tmp }, .{ .reg = scratch1 }, .{ .imm = 0xff } });
        try self.emit(.slli_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 8 } });
        try self.emit(.or_x_x_x, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .reg = tmp } });
        try self.emit(.srli_x_x_imm6, &.{ .{ .reg = scratch1 }, .{ .reg = scratch1 }, .{ .imm = 8 } });
        try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .imm = -1 } });
        try self.emit(.bne_x_x_rel12, &.{ .{ .reg = scratch2 }, .{ .reg = zero }, .{ .rel = -20 } });
        if (is_32) {
            try self.emit(.addiw_w_w_imm12, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 0 } });
        }
    }

    fn emitFloatRound(self: *Emitter, dst: u5, src: u5, is_f32: bool, rm: i64) !void {
        if (is_f32) {
            try self.materialize(scratch1, 0x4b00_0000);
            try self.emit(.fmv_w_x_fs_w, &.{ .{ .reg = dst }, .{ .reg = scratch1 } });
            try self.emit(.fsgnjx_s_fs_fs_fs, &.{ .{ .reg = fp_scratch }, .{ .reg = src }, .{ .reg = src } });
            try self.emit(.flt_s_x_fs_fs, &.{ .{ .reg = scratch1 }, .{ .reg = fp_scratch }, .{ .reg = dst } });
            try self.emit(.beq_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = 20 } });
            try self.emit(.fcvt_l_s_x_fs_rm, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = rm } });
            try self.emit(.fcvt_s_l_fs_x_rm, &.{ .{ .reg = dst }, .{ .reg = scratch1 }, .{ .imm = 7 } });
            try self.emit(.fsgnj_s_fs_fs_fs, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .reg = src } });
            try self.emit(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = 24 } });
            try self.emit(.feq_s_x_fs_fs, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .reg = src } });
            try self.emit(.beq_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = 12 } });
            try self.emit(.fsgnj_d_fd_fd_fd, &.{ .{ .reg = dst }, .{ .reg = src }, .{ .reg = src } });
            try self.emit(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = 8 } });
            try self.emit(.fadd_s_fs_fs_fs_rm, &.{ .{ .reg = dst }, .{ .reg = src }, .{ .reg = src }, .{ .imm = 7 } });
        } else {
            try self.materialize(scratch1, 0x4330_0000_0000_0000);
            try self.emit(.fmv_d_x_fd_x, &.{ .{ .reg = dst }, .{ .reg = scratch1 } });
            try self.emit(.fsgnjx_d_fd_fd_fd, &.{ .{ .reg = fp_scratch }, .{ .reg = src }, .{ .reg = src } });
            try self.emit(.flt_d_x_fd_fd, &.{ .{ .reg = scratch1 }, .{ .reg = fp_scratch }, .{ .reg = dst } });
            try self.emit(.beq_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = 20 } });
            try self.emit(.fcvt_l_d_x_fd_rm, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .imm = rm } });
            try self.emit(.fcvt_d_l_fd_x_rm, &.{ .{ .reg = dst }, .{ .reg = scratch1 }, .{ .imm = 7 } });
            try self.emit(.fsgnj_d_fd_fd_fd, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .reg = src } });
            try self.emit(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = 24 } });
            try self.emit(.feq_d_x_fd_fd, &.{ .{ .reg = scratch1 }, .{ .reg = src }, .{ .reg = src } });
            try self.emit(.beq_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = 12 } });
            try self.emit(.fsgnj_d_fd_fd_fd, &.{ .{ .reg = dst }, .{ .reg = src }, .{ .reg = src } });
            try self.emit(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = 8 } });
            try self.emit(.fadd_d_fd_fd_fd_rm, &.{ .{ .reg = dst }, .{ .reg = src }, .{ .reg = src }, .{ .imm = 7 } });
        }
    }

    fn emitCasWord(self: *Emitter, dst: u5, addr: u5, expected: u5, desired: u5, is_32: bool, ordered: bool) !void {
        const aqrl: i64 = if (ordered) 3 else 0;
        try self.emit(if (is_32) .lr_w_w_ma32_aqrl else .lr_d_x_ma64_aqrl, &.{ .{ .reg = dst }, .{ .mem = .baseOffset(addr, 0) }, .{ .imm = aqrl } });
        try self.emit(.bne_x_x_rel12, &.{ .{ .reg = dst }, .{ .reg = expected }, .{ .rel = 12 } });
        try self.emit(if (is_32) .sc_w_w_w_ma32_aqrl else .sc_d_x_x_ma64_aqrl, &.{ .{ .reg = scratch1 }, .{ .reg = desired }, .{ .mem = .baseOffset(addr, 0) }, .{ .imm = aqrl } });
        try self.emit(.bne_x_x_rel12, &.{ .{ .reg = scratch1 }, .{ .reg = zero }, .{ .rel = -12 } });
    }

    fn emitCasSubword(self: *Emitter, dst: u5, tmp1: u5, tmp2: u5, addr: u5, expected: u5, desired: u5, bits: u6, ordered: bool) !void {
        const aqrl: i64 = if (ordered) 3 else 0;
        try self.emit(.andi_x_x_imm12, &.{ .{ .reg = scratch1 }, .{ .reg = addr }, .{ .imm = -4 } });
        try self.emit(.andi_x_x_imm12, &.{ .{ .reg = tmp1 }, .{ .reg = addr }, .{ .imm = 3 } });
        try self.emit(.slli_x_x_imm6, &.{ .{ .reg = tmp1 }, .{ .reg = tmp1 }, .{ .imm = 3 } });
        const loop_start = self.code.bytes.items.len;
        try self.emit(.lr_w_w_ma32_aqrl, &.{ .{ .reg = tmp2 }, .{ .mem = .baseOffset(scratch1, 0) }, .{ .imm = aqrl } });
        try self.emit(.srlw_w_w_w, &.{ .{ .reg = dst }, .{ .reg = tmp2 }, .{ .reg = tmp1 } });
        if (bits == 8) {
            try self.emit(.andi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 0xff } });
            try self.emit(.andi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = expected }, .{ .imm = 0xff } });
        } else {
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 48 } });
            try self.emit(.srli_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 48 } });
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = expected }, .{ .imm = 48 } });
            try self.emit(.srli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .imm = 48 } });
        }
        const bne_pos = self.code.bytes.items.len;
        try self.emit(.bne_x_x_rel12, &.{ .{ .reg = dst }, .{ .reg = scratch2 }, .{ .rel = 0 } });
        try self.emit(.sllw_w_w_w, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .reg = tmp1 } });
        try self.emit(.xor_x_x_x, &.{ .{ .reg = tmp2 }, .{ .reg = tmp2 }, .{ .reg = scratch2 } });
        if (bits == 8) {
            try self.emit(.andi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = desired }, .{ .imm = 0xff } });
        } else {
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = desired }, .{ .imm = 48 } });
            try self.emit(.srli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .imm = 48 } });
        }
        try self.emit(.sllw_w_w_w, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .reg = tmp1 } });
        try self.emit(.or_x_x_x, &.{ .{ .reg = tmp2 }, .{ .reg = tmp2 }, .{ .reg = scratch2 } });
        try self.emit(.sc_w_w_w_ma32_aqrl, &.{ .{ .reg = scratch2 }, .{ .reg = tmp2 }, .{ .mem = .baseOffset(scratch1, 0) }, .{ .imm = aqrl } });
        const retry_rel: i64 = @as(i64, @intCast(loop_start)) - @as(i64, @intCast(self.code.bytes.items.len));
        try self.emit(.bne_x_x_rel12, &.{ .{ .reg = scratch2 }, .{ .reg = zero }, .{ .rel = retry_rel } });
        const done_pos = self.code.bytes.items.len;
        const bne_inst = spec.Inst.init(.bne_x_x_rel12, &.{ .{ .reg = dst }, .{ .reg = scratch2 }, .{ .rel = @as(i64, @intCast(done_pos)) - @as(i64, @intCast(bne_pos)) } });
        const bne_bytes = try spec.encode(bne_inst);
        @memcpy(self.code.bytes.items[bne_pos..][0..4], bne_bytes.slice());
    }

    fn emitRmwSubword(self: *Emitter, dst: u5, tmp1: u5, tmp2: u5, addr: u5, value: u5, rmw_code: i64, bits: u6, ordered: bool) !void {
        const aqrl: i64 = if (ordered) 3 else 0;
        const mask: i64 = if (bits == 8) 0xff else 0xffff;
        const rmw_op: low.op.Rmw = @fromBackingInt(@as(u4, @intCast(rmw_code)));
        try self.emit(.andi_x_x_imm12, &.{ .{ .reg = scratch1 }, .{ .reg = addr }, .{ .imm = -4 } });
        try self.emit(.andi_x_x_imm12, &.{ .{ .reg = tmp1 }, .{ .reg = addr }, .{ .imm = 3 } });
        try self.emit(.slli_x_x_imm6, &.{ .{ .reg = tmp1 }, .{ .reg = tmp1 }, .{ .imm = 3 } });
        const loop_start = self.code.bytes.items.len;
        try self.emit(.lr_w_w_ma32_aqrl, &.{ .{ .reg = tmp2 }, .{ .mem = .baseOffset(scratch1, 0) }, .{ .imm = aqrl } });
        try self.emit(.srlw_w_w_w, &.{ .{ .reg = dst }, .{ .reg = tmp2 }, .{ .reg = tmp1 } });
        if (bits == 8) {
            try self.emit(.andi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 0xff } });
        } else {
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 48 } });
            try self.emit(.srli_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 48 } });
        }
        switch (rmw_op) {
            .xchg => try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = value }, .{ .imm = 0 } }),
            .add => try self.emit(.add_x_x_x, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .reg = value } }),
            .@"and" => try self.emit(.and_x_x_x, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .reg = value } }),
            .@"or" => try self.emit(.or_x_x_x, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .reg = value } }),
            .xor => try self.emit(.xor_x_x_x, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .reg = value } }),
            .umin, .umax => {
                if (bits == 8) {
                    try self.emit(.andi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = value }, .{ .imm = 0xff } });
                } else {
                    try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = value }, .{ .imm = 48 } });
                    try self.emit(.srli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .imm = 48 } });
                }
                const cmp_id: spec.Id = if (rmw_op == .umin) .bltu_x_x_rel12 else .bgeu_x_x_rel12;
                try self.emit(cmp_id, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .rel = 8 } });
                try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .imm = 0 } });
            },
            .smin, .smax => {
                const shift: i64 = if (bits == 8) 56 else 48;
                try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = value }, .{ .imm = shift } });
                try self.emit(.srai_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .imm = shift } });
                try self.emit(.slli_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = shift } });
                try self.emit(.srai_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = shift } });
                const cmp_id: spec.Id = if (rmw_op == .smin) .blt_x_x_rel12 else .bge_x_x_rel12;
                try self.emit(cmp_id, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .rel = 8 } });
                try self.emit(.addi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = dst }, .{ .imm = 0 } });
                if (bits == 8) {
                    try self.emit(.andi_x_x_imm12, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 0xff } });
                } else {
                    try self.emit(.slli_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 48 } });
                    try self.emit(.srli_x_x_imm6, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .imm = 48 } });
                }
            },
            else => unreachable,
        }
        if (bits == 8) {
            try self.emit(.andi_x_x_imm12, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .imm = 0xff } });
        } else {
            try self.emit(.slli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .imm = 48 } });
            try self.emit(.srli_x_x_imm6, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .imm = 48 } });
        }
        try self.emit(.sllw_w_w_w, &.{ .{ .reg = scratch2 }, .{ .reg = scratch2 }, .{ .reg = tmp1 } });
        try self.emit(.srlw_w_w_w, &.{ .{ .reg = tmp2 }, .{ .reg = tmp2 }, .{ .reg = zero } });
        const keep_mask_imm = mask;
        _ = keep_mask_imm;
        try self.emit(.sllw_w_w_w, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .reg = tmp1 } });
        try self.emit(.xor_x_x_x, &.{ .{ .reg = tmp2 }, .{ .reg = tmp2 }, .{ .reg = dst } });
        try self.emit(.or_x_x_x, &.{ .{ .reg = tmp2 }, .{ .reg = tmp2 }, .{ .reg = scratch2 } });
        try self.emit(.srlw_w_w_w, &.{ .{ .reg = dst }, .{ .reg = dst }, .{ .reg = tmp1 } });
        try self.emit(.sc_w_w_w_ma32_aqrl, &.{ .{ .reg = scratch2 }, .{ .reg = tmp2 }, .{ .mem = .baseOffset(scratch1, 0) }, .{ .imm = aqrl } });
        const retry_rel: i64 = @as(i64, @intCast(loop_start)) - @as(i64, @intCast(self.code.bytes.items.len));
        try self.emit(.bne_x_x_rel12, &.{ .{ .reg = scratch2 }, .{ .reg = zero }, .{ .rel = retry_rel } });
    }

    fn instruction(self: *Emitter, block: u32, i: u32) !void {
        const data = self.f.insts[i];
        const span = data.operands;
        const locs = self.a.operand_locs[span.start..span.end()];
        const op: Op = @fromBackingInt(data.opcode);
        switch (op) {
            .copy => try self.move(locs[0], mcfg.alloc.Source.fromLocation(locs[1])),
            .args, .reserve => {},
            .mov_i64 => try self.materialize(reg(locs[0]), data.imm),
            .fconst_f32 => {
                const bits32: i32 = @bitCast(@as(u32, @truncate(@as(u64, @bitCast(data.imm)))));
                try self.materialize(scratch1, @as(i64, bits32));
                try self.emit(.fmv_w_x_fs_w, &.{ .{ .reg = reg(locs[0]) }, .{ .reg = scratch1 } });
            },
            .fconst_f64 => {
                try self.materialize(scratch1, data.imm);
                try self.emit(.fmv_d_x_fd_x, &.{ .{ .reg = reg(locs[0]) }, .{ .reg = scratch1 } });
            },
            .clz32 => try self.emitClz(reg(locs[0]), reg(locs[1]), true),
            .clz64 => try self.emitClz(reg(locs[0]), reg(locs[1]), false),
            .ctz32 => try self.emitCtz(reg(locs[0]), reg(locs[1]), true),
            .ctz64 => try self.emitCtz(reg(locs[0]), reg(locs[1]), false),
            .popcnt32 => try self.emitPopcnt(reg(locs[0]), reg(locs[1]), true),
            .popcnt64 => try self.emitPopcnt(reg(locs[0]), reg(locs[1]), false),
            .bswap32 => try self.emitBswap(reg(locs[0]), reg(locs[1]), reg(locs[2]), true),
            .bswap64 => try self.emitBswap(reg(locs[0]), reg(locs[1]), reg(locs[2]), false),
            .ffloor_f32 => try self.emitFloatRound(reg(locs[0]), reg(locs[1]), true, 2),
            .fceil_f32 => try self.emitFloatRound(reg(locs[0]), reg(locs[1]), true, 3),
            .ftrunc_f32 => try self.emitFloatRound(reg(locs[0]), reg(locs[1]), true, 1),
            .fnearest_f32 => try self.emitFloatRound(reg(locs[0]), reg(locs[1]), true, 0),
            .ffloor_f64 => try self.emitFloatRound(reg(locs[0]), reg(locs[1]), false, 2),
            .fceil_f64 => try self.emitFloatRound(reg(locs[0]), reg(locs[1]), false, 3),
            .ftrunc_f64 => try self.emitFloatRound(reg(locs[0]), reg(locs[1]), false, 1),
            .fnearest_f64 => try self.emitFloatRound(reg(locs[0]), reg(locs[1]), false, 0),
            .cas32 => try self.emitCasWord(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), true, false),
            .cas32_ord => try self.emitCasWord(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), true, true),
            .cas64 => try self.emitCasWord(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), false, false),
            .cas64_ord => try self.emitCasWord(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), false, true),
            .cas8 => try self.emitCasSubword(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), reg(locs[4]), reg(locs[5]), 8, false),
            .cas8_ord => try self.emitCasSubword(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), reg(locs[4]), reg(locs[5]), 8, true),
            .cas16 => try self.emitCasSubword(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), reg(locs[4]), reg(locs[5]), 16, false),
            .cas16_ord => try self.emitCasSubword(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), reg(locs[4]), reg(locs[5]), 16, true),
            .amo8 => try self.emitRmwSubword(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), reg(locs[4]), data.imm, 8, false),
            .amo8_ord => try self.emitRmwSubword(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), reg(locs[4]), data.imm, 8, true),
            .amo16 => try self.emitRmwSubword(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), reg(locs[4]), data.imm, 16, false),
            .amo16_ord => try self.emitRmwSubword(reg(locs[0]), reg(locs[1]), reg(locs[2]), reg(locs[3]), reg(locs[4]), data.imm, 16, true),
            .incoming_addr => try self.addInto(reg(locs[0]), frame_pointer, data.imm),
            .outgoing_addr => try self.addInto(reg(locs[0]), sp, data.imm),
            .incoming_load_1, .incoming_load_2, .incoming_load_4, .incoming_load_8 => try self.framed(op, reg(locs[0]), frame_pointer, data.imm),
            .outgoing_store_1, .outgoing_store_2, .outgoing_store_4, .outgoing_store_8 => try self.framed(op, reg(locs[0]), sp, data.imm),
            .jump => try self.leave(block),
            .ret => try self.epilogue(),
            .faddr => try self.addInto(reg(locs[0]), sp, @as(i64, self.objects_base) + data.imm),
            .call => {
                try self.materialize(scratch1, data.imm);
                try self.emit(.jalr_x_x_imm12, &.{ .{ .reg = link }, .{ .reg = scratch1 }, .{ .imm = 0 } });
            },
            .call_direct => {
                const start = self.code.bytes.items.len;
                try self.emit(.jal_x_rel20, &.{ .{ .reg = link }, .{ .rel = 0 } });
                try self.relocate(start, .jal_x_rel20, 1, .{ .param = 0, .kind = .relative }, data.imm, true);
            },
            .call_far => {
                try self.steps(.got_addr, comptime ops.def(.got_addr).?.forms[0].template, block, pack(.got_addr, &.{data.imm}), &.{.{ .reg = .{ .class = gpr, .index = scratch1 } }});
                try self.emit(.jalr_x_x_imm12, &.{ .{ .reg = link }, .{ .reg = scratch1 }, .{ .imm = 0 } });
            },
            .call_indirect => try self.emit(.jalr_x_x_imm12, &.{ .{ .reg = link }, .{ .reg = reg(locs[locs.len - 1]) }, .{ .imm = 0 } }),
            .syscall => try self.emit(.ecall, &.{}),
            .jmp_indirect => {
                try self.restore();
                try self.emit(.jalr_x_x_imm12, &.{ .{ .reg = zero }, .{ .reg = tail_target }, .{ .imm = 0 } });
            },
            .jmp_direct => {
                try self.restore();
                const start = self.code.bytes.items.len;
                try self.emit(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = 0 } });
                try self.relocate(start, .jal_x_rel20, 1, .{ .param = 0, .kind = .relative }, data.imm, true);
            },
            inline else => |o| try self.steps(o, comptime ops.def(o).?.forms[0].template, block, data.imm, locs),
        }
    }

    fn framed(self: *Emitter, op: Op, rt: u5, base_reg: u5, offset: i64) !void {
        const id: spec.Id = switch (op) {
            .incoming_load_1 => .lbu_x_ml8,
            .incoming_load_2 => .lhu_x_ml16,
            .incoming_load_4 => .lw_x_ml32,
            .incoming_load_8 => .ld_x_ml64,
            .outgoing_store_1 => .sb_x_ms8,
            .outgoing_store_2 => .sh_x_ms16,
            .outgoing_store_4 => .sw_x_ms32,
            .outgoing_store_8 => .sd_x_ms64,
            else => unreachable,
        };
        try self.accessBase(id, rt, base_reg, offset);
    }

    fn steps(self: *Emitter, comptime op: Op, comptime t: spec.Template, block: u32, imm: i64, locs: []const Location) !void {
        inline for (t.steps, 0..) |s, step_index| {
            const e = comptime spec.entry(s.id);
            var values: [e.operands.len]spec.Value = undefined;
            var target_operand: ?u8 = null;
            inline for (s.args, e.operands, 0..) |arg, operand, k| values[k] = switch (arg) {
                .read, .write, .clear => |n| .{ .reg = reg(locs[n]) },
                .rw => |rw| .{ .reg = reg(locs[rw.write]) },
                .register, .reserved => |r| .{ .reg = @intCast(r.index) },
                .address => |a| .{ .mem = try self.address(op, operand, a, imm, locs) },
                .imm => |v| switch (operand.kind) {
                    .relative => .{ .rel = immediate(op, v, imm) },
                    else => .{ .imm = immediate(op, v, imm) },
                },
                .target => blk: {
                    target_operand = k;
                    break :blk .{ .rel = 0 };
                },
                .past => .{ .rel = @as(i64, @intCast(t.steps.len - step_index)) * 4 },
            };
            const i = spec.Inst.init(s.id, &values);
            const start = self.code.bytes.items.len;
            if (target_operand) |k| try self.branch(block, i, k) else try self.put(i);
            inline for (s.args, 0..) |arg, k| if (comptime symbolOf(arg)) |sym| {
                try self.relocate(start, s.id, k, sym, ops.unpack(op, sym.param, imm), comptime spec.entry(s.id).control.branches());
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

    fn relocate(self: *Emitter, start: usize, comptime id: spec.Id, comptime operand: usize, comptime symbol: isa.machine.Symbol, id_value: i64, is_branch: bool) !void {
        try self.code.relocs.append(self.gpa, .{
            .offset = @intCast(start),
            .symbol = @intCast(id_value),
            .site = spec.relocation(id, operand, symbol, 4),
            .branch = is_branch,
        });
    }

    fn reg(loc: Location) u5 {
        return @intCast(loc.reg.index);
    }

    fn address(self: *Emitter, comptime op: Op, comptime operand: spec.Operand, comptime a: isa.machine.Address, imm: i64, locs: []const Location) !spec.Mem {
        if (comptime a.segment != .none) @compileError(@tagName(op) ++ ": riscv64 has no segment override");
        if (comptime a.index != null) @compileError(@tagName(op) ++ ": riscv64 has no indexed address operand");
        var m: spec.Mem = .{ .base = undefined, .offset = immediate(op, a.disp, imm) };
        if (comptime a.disp == .symbol and a.base.? == .frame) @compileError(@tagName(op) ++ ": a symbol is not a frame offset");
        switch (a.base.?) {
            .operand => |n| m.base = reg(locs[n]),
            .register => |r| m.base = @intCast(r.index),
            .pc => @compileError(@tagName(op) ++ ": riscv64 has no pc-relative address operand"),
            .frame => {
                m.base = sp;
                m.offset += self.objects_base;
                if (!(comptime spec.displacement(operand)).contains(m.offset)) {
                    try self.addInto(scratch1, sp, m.offset);
                    m.base = scratch1;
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
        if (to != self.plan.following(block)) try self.branchTo(spec.Inst.init(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = 0 } }), 1, to);
    }

    fn branchTo(self: *Emitter, i: spec.Inst, operand: u8, block: u32) !void {
        if (self.long_branches and i.id != .jal_x_rel20) {
            var inv = inverse(i);
            inv.operands[operand] = .{ .rel = 8 };
            try self.put(inv);
            const jal = spec.Inst.init(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = 0 } });
            try self.fixups.append(self.gpa, .{ .at = @intCast(self.code.bytes.items.len), .block = block, .inst = jal, .operand = 1 });
            try self.put(jal);
            return;
        }
        try self.fixups.append(self.gpa, .{ .at = @intCast(self.code.bytes.items.len), .block = block, .inst = i, .operand = operand });
        try self.put(i);
    }

    fn inverse(i: spec.Inst) spec.Inst {
        var out = i;
        out.id = switch (i.id) {
            .beq_x_x_rel12 => .bne_x_x_rel12,
            .bne_x_x_rel12 => .beq_x_x_rel12,
            .blt_x_x_rel12 => .bge_x_x_rel12,
            .bge_x_x_rel12 => .blt_x_x_rel12,
            .bltu_x_x_rel12 => .bgeu_x_x_rel12,
            .bgeu_x_x_rel12 => .bltu_x_x_rel12,
            else => unreachable,
        };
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
            if (other != next) try self.branchTo(spec.Inst.init(.jal_x_rel20, &.{ .{ .reg = zero }, .{ .rel = 0 } }), 1, other);
        }
    }
};

pub const Slot = layout.Slot;

pub fn encode(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation) !Code {
    return encodeSlots(gpa, f, a, .word);
}

pub fn encodeSlots(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, slot: Slot) !Code {
    _ = slot;
    return encodePass(gpa, f, a, false) catch |err| switch (err) {
        error.BranchOutOfRange => return encodePass(gpa, f, a, true),
        else => return err,
    };
}

fn encodePass(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, long_branches: bool) !Code {
    var plan = try layout.Plan.init(gpa, f, a, @backingInt(Op.jump));
    defer plan.deinit(gpa);
    var code: Code = .{};
    errdefer code.deinit(gpa);
    code.block_offsets = try gpa.alloc(u32, f.blocks.len);
    code.block_instructions = try gpa.alloc(u32, f.blocks.len);
    code.block_moves = try gpa.alloc(u32, f.blocks.len);
    var e: Emitter = .{ .gpa = gpa, .f = f, .a = a, .code = &code, .plan = &plan, .long_branches = long_branches };
    defer e.fixups.deinit(gpa);
    defer e.saved.deinit(gpa);
    try e.prologue();
    for (f.blocks, 0..) |block, b| {
        layout.blockStart(&code, b);
        if (plan.skip[b]) continue;
        try e.moves(layout.entryMoves(f, a, @intCast(b)));
        for (block.insts.start..block.insts.end()) |i| {
            if (a.isElided(@intCast(i))) {
                try e.moves(a.gapMoves(@intCast(i)));
                continue;
            }
            try code.mark(gpa, f, @intCast(i));
            try e.moves(a.gapMoves(@intCast(i)));
            try e.instruction(@intCast(b), @intCast(i));
        }
    }
    layout.finishCounts(&code, f.blocks.len);
    for (e.fixups.items) |fixup| {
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
