const std = @import("std");
const function = @import("function.zig");
const alloc_mod = @import("alloc.zig");

const Allocator = std.mem.Allocator;
const Function = function.Function;
const Target = function.Target;
const Location = function.Location;
const Reg = function.Reg;
const Allocation = alloc_mod.Allocation;

pub const Op = enum(u16) {
    copy,
    jump,
    args,
    iconst,
    add,
    sub,
    mul,
    xor,
    add_any,
    add_tied,
    add_early,
    load,
    store,
    call,
    cvt,
    cmp,
    br_flags,
    br_lt,
    ret,
    set_if,
};

pub const memory_words = 16;

pub const Config = struct {
    int_registers: u8 = 6,
    float_registers: u8 = 4,
    int_caller_saved: u8 = 3,
    float_caller_saved: u8 = 4,
};

pub const Machine = struct {
    config: Config,
    int_order: [64]u8,
    float_order: [64]u8,
    classes: [2]function.ClassDesc,
    target: Target,

    pub fn init(self: *Machine, config: Config) void {
        self.config = config;
        for (0..64) |k| {
            self.int_order[k] = @intCast(k);
            self.float_order[k] = @intCast(k);
        }
        self.classes = .{
            .{ .name = "int", .register_count = config.int_registers, .allocatable = self.int_order[0..config.int_registers] },
            .{ .name = "float", .register_count = config.float_registers, .allocatable = self.float_order[0..config.float_registers] },
        };
        self.target = .{
            .classes = &self.classes,
            .copy_opcode = @backingInt(Op.copy),
            .jump_opcode = @backingInt(Op.jump),
        };
    }

    pub fn callClobbers(self: *const Machine, buffer: []Reg) []Reg {
        var n: usize = 0;
        for (1..self.config.int_caller_saved) |k| {
            buffer[n] = .{ .class = 0, .index = @intCast(k) };
            n += 1;
        }
        for (0..self.config.float_caller_saved) |k| {
            buffer[n] = .{ .class = 1, .index = @intCast(k) };
            n += 1;
        }
        return buffer[0..n];
    }
};

pub const Event = struct {
    kind: enum { store, call, ret, fuel },
    a: u64,
    b: u64,
};

pub const Trace = struct {
    events: std.ArrayList(Event) = .empty,

    pub fn deinit(self: *Trace, gpa: Allocator) void {
        self.events.deinit(gpa);
    }

    pub fn eql(self: *const Trace, other: *const Trace) bool {
        if (self.events.items.len != other.events.items.len) return false;
        for (self.events.items, other.events.items) |x, y| {
            if (x.kind != y.kind or x.a != y.a or x.b != y.b) return false;
        }
        return true;
    }
};

pub fn mix(imm: i64, args: []const u64) u64 {
    var h: u64 = @bitCast(imm);
    h ^= 0x9e3779b97f4a7c15;
    for (args) |x| {
        h = (h ^ x) *% 0xff51afd7ed558ccd;
        h ^= h >> 29;
    }
    return h;
}

fn compute(op: Op, imm: i64, x: u64, y: u64) u64 {
    return switch (op) {
        .add, .add_any, .add_tied, .add_early => x +% y,
        .sub => x -% y,
        .mul => x *% y,
        .xor => x ^ y,
        .cvt => x,
        .iconst => @bitCast(imm),
        else => unreachable,
    };
}

pub fn runVirtual(gpa: Allocator, f: *const Function, inputs: []const u64, fuel: u64, trace: *Trace) !void {
    const values = try gpa.alloc(u64, f.vregCount());
    defer gpa.free(values);
    @memset(values, 0xaaaa_aaaa_aaaa_aaaa);
    var memory: [memory_words]u64 = @splat(0);
    var flags = false;
    var block: u32 = 0;
    var steps: u64 = 0;
    var params_buf: std.ArrayList(u64) = .empty;
    defer params_buf.deinit(gpa);
    while (true) {
        const data = f.blocks[block];
        var next: ?u32 = null;
        var succ_index: u32 = 0;
        for (data.insts.start..data.insts.end()) |inst| {
            steps += 1;
            if (steps > fuel) {
                try trace.events.append(gpa, .{ .kind = .fuel, .a = 0, .b = 0 });
                return;
            }
            const d = f.insts[inst];
            const ops = f.instOperands(@intCast(inst));
            const op: Op = @fromBackingInt(@intCast(d.opcode));
            switch (op) {
                .copy => values[ops[0].vreg] = values[ops[1].vreg],
                .jump => next = 0,
                .args => for (ops, 0..) |o, k| {
                    values[o.vreg] = if (k < inputs.len) inputs[k] else 0;
                },
                .iconst => values[ops[0].vreg] = @bitCast(d.imm),
                .add, .sub, .mul, .xor, .add_any, .add_tied, .add_early => {
                    values[ops[0].vreg] = compute(op, d.imm, values[ops[1].vreg], values[ops[2].vreg]);
                },
                .cvt => values[ops[0].vreg] = compute(op, d.imm, values[ops[1].vreg], 0),
                .load => values[ops[0].vreg] = memory[@as(u64, @bitCast(d.imm)) % memory_words],
                .store => {
                    const addr = @as(u64, @bitCast(d.imm)) % memory_words;
                    memory[addr] = values[ops[0].vreg];
                    try trace.events.append(gpa, .{ .kind = .store, .a = addr, .b = values[ops[0].vreg] });
                },
                .call => {
                    var args: [8]u64 = undefined;
                    var n: usize = 0;
                    for (ops) |o| {
                        if (o.kind != .use) continue;
                        args[n] = values[o.vreg];
                        n += 1;
                    }
                    const result = mix(d.imm, args[0..n]);
                    try trace.events.append(gpa, .{ .kind = .call, .a = mix(0, args[0..n]), .b = result });
                    values[ops[0].vreg] = result;
                },
                .cmp => flags = values[ops[0].vreg] < values[ops[1].vreg],
                .br_flags => {
                    succ_index = if (flags) 0 else 1;
                    next = 0;
                },
                .br_lt => {
                    succ_index = if (values[ops[0].vreg] < values[ops[1].vreg]) 0 else 1;
                    next = 0;
                },
                .ret => {
                    try trace.events.append(gpa, .{ .kind = .ret, .a = values[ops[0].vreg], .b = 0 });
                    return;
                },
                .set_if => if (values[ops[1].vreg] != 0) {
                    values[ops[0].vreg] = values[ops[2].vreg];
                },
            }
        }
        std.debug.assert(next != null);
        const edge = f.blockSuccs(block)[succ_index];
        params_buf.clearRetainingCapacity();
        for (f.edgeArgs(edge)) |arg| try params_buf.append(gpa, values[arg]);
        for (f.blockParams(edge.target), params_buf.items) |p, value| values[p] = value;
        block = edge.target;
    }
}

pub fn runAllocated(
    gpa: Allocator,
    f: *const Function,
    a: *const Allocation,
    target: *const Target,
    inputs: []const u64,
    fuel: u64,
    trace: *Trace,
) !void {
    const reg_total = target.registerTotal();
    const homes = try gpa.alloc(u64, reg_total + a.slotCount());
    defer gpa.free(homes);
    for (homes, 0..) |*h, k| h.* = 0xdead_0000_0000_0000 | k;
    var poison: u64 = 0xc10b_0000_0000_0000;
    const home = struct {
        fn of(t: *const Target, total: u32, loc: Location) usize {
            return switch (loc) {
                .reg => |r| t.registerBase(r.class) + r.index,
                .slot => |k| total + k,
            };
        }
    }.of;
    const apply = struct {
        fn run(h: []u64, func: *const Function, t: *const Target, total: u32, move: alloc_mod.Move) void {
            const val: u64 = switch (move.src) {
                .reg, .slot => h[home(t, total, move.src.toLocation())],
                .remat => |inst_id| blk: {
                    const inst_data = func.insts[inst_id];
                    const remat_op: Op = @fromBackingInt(@intCast(inst_data.opcode));
                    break :blk switch (remat_op) {
                        .iconst => @bitCast(inst_data.imm),
                        else => unreachable,
                    };
                },
            };
            h[home(t, total, move.dst)] = val;
        }
    }.run;
    var memory: [memory_words]u64 = @splat(0);
    var flags = false;
    var block: u32 = 0;
    var steps: u64 = 0;
    for (inputs, 0..) |value, k| {
        if (k < target.classes[0].register_count) homes[k] = value;
    }
    while (true) {
        const data = f.blocks[block];
        var succ_index: u32 = 0;
        for (data.insts.start..data.insts.end()) |inst| {
            for (a.gapMoves(@intCast(inst))) |move| apply(homes, f, target, reg_total, move);
            if (a.isElided(@intCast(inst))) continue;
            steps += 1;
            if (steps > fuel) {
                try trace.events.append(gpa, .{ .kind = .fuel, .a = 0, .b = 0 });
                return;
            }
            const d = f.insts[inst];
            const span = d.operands;
            const ops = f.operands[span.start..span.end()];
            const locs = a.operand_locs[span.start..span.end()];
            const op: Op = @fromBackingInt(@intCast(d.opcode));
            const get = struct {
                fn read(h: []u64, t: *const Target, total: u32, loc: Location) u64 {
                    return h[home(t, total, loc)];
                }
            }.read;
            var vals: [16]u64 = undefined;
            for (ops, locs, 0..) |o, loc, k| {
                if (o.kind == .use and o.pos == .early) vals[k] = get(homes, target, reg_total, loc);
            }
            for (ops, locs) |o, loc| {
                if (o.kind == .def and o.pos == .early) {
                    poison +%= 1;
                    homes[home(target, reg_total, loc)] = poison;
                }
            }
            for (ops, locs, 0..) |o, loc, k| {
                if (o.kind == .use and o.pos == .late) vals[k] = get(homes, target, reg_total, loc);
            }
            var result: ?u64 = null;
            switch (op) {
                .copy => result = vals[1],
                .jump => {},
                .args => {
                    for (ops, locs, 0..) |_, loc, k| {
                        if (k < inputs.len) homes[home(target, reg_total, loc)] = inputs[k] else homes[home(target, reg_total, loc)] = 0;
                    }
                },
                .iconst => result = @bitCast(d.imm),
                .add, .sub, .mul, .xor, .add_any, .add_tied, .add_early => {
                    result = compute(op, d.imm, vals[1], vals[2]);
                },
                .cvt => result = compute(op, d.imm, vals[1], 0),
                .load => result = memory[@as(u64, @bitCast(d.imm)) % memory_words],
                .store => {
                    const addr = @as(u64, @bitCast(d.imm)) % memory_words;
                    const value = vals[0];
                    memory[addr] = value;
                    try trace.events.append(gpa, .{ .kind = .store, .a = addr, .b = value });
                },
                .call => {
                    var args: [8]u64 = undefined;
                    var n: usize = 0;
                    for (ops, 0..) |o, k| {
                        if (o.kind != .use) continue;
                        args[n] = vals[k];
                        n += 1;
                    }
                    const value = mix(d.imm, args[0..n]);
                    try trace.events.append(gpa, .{ .kind = .call, .a = mix(0, args[0..n]), .b = value });
                    for (f.instClobbers(@intCast(inst))) |clobber| {
                        poison +%= 1;
                        homes[home(target, reg_total, .{ .reg = clobber })] = poison;
                    }
                    result = value;
                },
                .cmp => flags = vals[0] < vals[1],
                .br_flags => succ_index = if (flags) 0 else 1,
                .br_lt => succ_index = if (vals[0] < vals[1]) 0 else 1,
                .ret => {
                    try trace.events.append(gpa, .{ .kind = .ret, .a = vals[0], .b = 0 });
                    return;
                },
                .set_if => if (vals[1] != 0) {
                    result = vals[2];
                },
            }
            if (result) |value| homes[home(target, reg_total, locs[0])] = value;
        }
        const edge_index = data.succs.start + succ_index;
        for (a.edgeMoves(edge_index)) |move| apply(homes, f, target, reg_total, move);
        block = f.edges[edge_index].target;
    }
}

const gen = @import("gen.zig");
const Operand = function.Operand;
const Builder = function.Builder;

pub const Lowering = struct {
    machine: *const Machine,

    pub fn isa(self: *Lowering) gen.Isa {
        return .{ .context = self, .emitFn = emit };
    }

    fn op(b: *Builder, block: u32, opcode: Op, operands: []const Operand, imm: i64) !void {
        try b.inst(block, .{ .opcode = @backingInt(opcode), .operands = operands, .imm = imm });
    }

    fn emit(context: *anyopaque, b: *Builder, block: u32, inst: gen.Inst) anyerror!void {
        const self: *Lowering = @ptrCast(@alignCast(context));
        switch (inst) {
            .args => |defs| {
                var operands: [8]Operand = undefined;
                for (defs, 0..) |d, k| operands[k] = Operand.defFixed(d, @intCast(k));
                try op(b, block, .args, operands[0..defs.len], 0);
            },
            .iconst => |c| try b.inst(block, .{ .opcode = @backingInt(Op.iconst), .operands = &.{Operand.def(c.d)}, .imm = c.value, .remat = true }),
            .binop => |o| switch (o.kind) {
                .add => try op(b, block, .add, &.{ Operand.def(o.d), Operand.use(o.x), Operand.use(o.y) }, 0),
                .sub => try op(b, block, .sub, &.{ Operand.def(o.d), Operand.use(o.x), Operand.use(o.y) }, 0),
                .mul => try op(b, block, .mul, &.{ Operand.def(o.d), Operand.use(o.x), Operand.use(o.y) }, 0),
                .xor => try op(b, block, .xor, &.{ Operand.def(o.d), Operand.use(o.x), Operand.use(o.y) }, 0),
                .add_any => try op(b, block, .add_any, &.{ Operand.def(o.d), Operand.use(o.x), Operand.useAny(o.y) }, 0),
                .add_tied => try op(b, block, .add_tied, &.{ Operand.defTied(o.d, 1), Operand.use(o.x), Operand.use(o.y) }, 0),
                .add_early => try op(b, block, .add_early, &.{ Operand.defEarly(o.d), Operand.use(o.x), Operand.useLate(o.y) }, 0),
            },
            .cvt => |c| try op(b, block, .cvt, &.{ Operand.def(c.d), Operand.use(c.x) }, 0),
            .load => |l| try op(b, block, .load, &.{Operand.def(l.d)}, l.addr),
            .store => |st| try op(b, block, .store, &.{Operand.use(st.x)}, st.addr),
            .call => |c| {
                var operands: [9]Operand = undefined;
                operands[0] = Operand.defFixed(c.d, 0);
                for (c.args, 0..) |arg, k| operands[1 + k] = Operand.useFixed(arg, @intCast(k));
                var clobbers: [128]Reg = undefined;
                try b.inst(block, .{
                    .opcode = @backingInt(Op.call),
                    .operands = operands[0 .. 1 + c.args.len],
                    .clobbers = self.machine.callClobbers(&clobbers),
                    .imm = c.imm,
                });
            },
            .branch => |br| {
                if (br.flags) {
                    try b.inst(block, .{ .opcode = @backingInt(Op.cmp), .operands = &.{ Operand.use(br.x), Operand.use(br.y) }, .flags = .def });
                    try b.terminate(block, .{ .opcode = @backingInt(Op.br_flags), .flags = .use }, &.{ br.then, br.otherwise });
                } else {
                    try b.terminate(block, .{ .opcode = @backingInt(Op.br_lt), .operands = &.{ Operand.use(br.x), Operand.use(br.y) } }, &.{ br.then, br.otherwise });
                }
            },
            .jump => |succ| try b.terminate(block, .{ .opcode = @backingInt(Op.jump) }, &.{succ}),
            .ret => |x| try b.terminate(block, .{ .opcode = @backingInt(Op.ret), .operands = &.{Operand.useFixed(x, 0)} }, &.{}),
        }
    }
};
