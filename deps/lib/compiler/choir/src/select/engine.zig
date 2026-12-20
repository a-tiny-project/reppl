const std = @import("std");
const low = @import("low");
const mcfg = @import("mcfg");

const Allocator = std.mem.Allocator;
const Value = low.Value;
const Function = low.Function;
const VReg = mcfg.function.VReg;
const BlockId = mcfg.function.BlockId;
const Succ = mcfg.function.Succ;

pub const max_captures = 6;
pub const partner_window = 8;

pub const Fit = struct {
    bits: u7 = 64,
    signed: bool = true,
    exact: ?i64 = null,
    multiple: u8 = 1,
    predicate: ?*const fn (i64) bool = null,

    pub fn holds(self: Fit, value: i64) bool {
        if (self.exact) |wanted| return value == wanted;
        if (self.predicate) |admits| if (!admits(value)) return false;
        if (self.multiple > 1 and @rem(value, self.multiple) != 0) return false;
        if (self.bits >= 64) return true;
        const shift: u6 = @intCast(self.bits);
        if (self.signed) {
            const half = @as(i64, 1) << (shift - 1);
            return value >= -half and value < half;
        }
        return value >= 0 and value < (@as(i64, 1) << shift);
    }
};

pub const Pat = union(enum) {
    any: u8,
    konst: u8,
    slot: u8,
    non_iconst: u8,
    node: Node,

    pub const Node = struct {
        op: low.Op,
        ty: ?low.Type = null,
        of: ?[]const low.Type = null,
        among: ?[]const low.Type = null,
        value: ?u8 = null,
        width: ?u8 = null,
        sign: ?bool = null,
        guarded: ?bool = null,
        defined: ?bool = null,
        orders: []const low.op.Ordering = &.{.plain},
        rmw: ?[]const low.op.Rmw = null,
        args: []const Pat = &.{},
    };
};

pub fn any(comptime k: u8) Pat {
    return .{ .any = k };
}

pub fn nonIconst(comptime k: u8) Pat {
    return .{ .non_iconst = k };
}

pub fn konst(comptime k: u8) Pat {
    return .{ .konst = k };
}

pub fn slot(comptime k: u8) Pat {
    return .{ .slot = k };
}

pub fn node(comptime op: low.Op, comptime ty: ?low.Type, comptime args: []const Pat) Pat {
    return .{ .node = .{ .op = op, .ty = ty, .args = args } };
}

pub fn valued(comptime op: low.Op, comptime ty: ?low.Type, comptime capture: u8) Pat {
    return .{ .node = .{ .op = op, .ty = ty, .value = capture } };
}

pub fn icmp(comptime cond: u8, comptime of: []const low.Type, comptime args: []const Pat) Pat {
    return .{ .node = .{ .op = .icmp, .value = cond, .of = of, .args = args } };
}

pub fn fcmp(comptime cond: u8, comptime of: []const low.Type, comptime args: []const Pat) Pat {
    return .{ .node = .{ .op = .fcmp, .value = cond, .of = of, .args = args } };
}

fn addressedOnly(arena: Allocator, f: *const Function, uses: []const u32) Allocator.Error![]bool {
    const offsets = try arena.alloc(u32, uses.len);
    @memset(offsets, 0);
    for (0..f.instCount()) |n| {
        const i: Value = @intCast(n);
        if (f.op(i) == .ptr_add) offsets[f.b(i)] += 1;
    }
    const out = try arena.alloc(bool, uses.len);
    for (out, offsets, uses) |*o, k, u| o.* = u != 0 and k == u;
    return out;
}

pub fn exactly(comptime capture: u8, comptime value: i64) Bound {
    return .{ .capture = capture, .fit = .{ .exact = value } };
}

pub const LaneConstant = struct { name: []const u8, lane: Pat, fit: Bound };
pub const Ones = LaneConstant;

pub fn ones(comptime capture: u8) [3]Ones {
    return laneConstant(capture, -1);
}

pub fn laneConstant(comptime capture: u8, comptime value: i64) [3]LaneConstant {
    const low8 = struct {
        fn holds(v: i64) bool {
            return (v & 0xff) == (value & 0xff);
        }
    }.holds;
    const low16 = struct {
        fn holds(v: i64) bool {
            return (v & 0xffff) == (value & 0xffff);
        }
    }.holds;
    return .{
        .{ .name = "", .lane = konst(capture), .fit = exactly(capture, value) },
        .{ .name = " of 8-bit lanes", .lane = node(.trunc, .i8, &.{konst(capture)}), .fit = .{ .capture = capture, .fit = .{ .predicate = low8 } } },
        .{ .name = " of 16-bit lanes", .lane = node(.trunc, .i16, &.{konst(capture)}), .fit = .{ .capture = capture, .fit = .{ .predicate = low16 } } },
    };
}

pub fn load(comptime ty: ?low.Type, comptime width: u8, comptime address: Pat) Pat {
    return .{ .node = .{ .op = .load, .ty = ty, .width = width, .args = &.{address} } };
}

pub fn store(comptime width: u8, comptime value: Pat, comptime address: Pat) Pat {
    return .{ .node = .{ .op = .store, .width = width, .args = &.{ value, address } } };
}

pub const Reg = union(enum) {
    result,
    partner,
    cap: u8,
    temp: u8,
};

pub const Imm = union(enum) {
    cap: u8,
    lit: i64,
    cond: u8,
    inverse: u8,
    sum: [2]u8,
    map: Map,
    map2: Map2,

    pub const Map = struct {
        capture: u8,
        function: *const fn (i64) i64,
    };

    pub const Map2 = struct {
        a: u8,
        b: u8,
        function: *const fn (i64, i64) i64,
    };
};

pub const Bound = struct {
    capture: u8,
    fit: Fit,
};

pub fn Rule(comptime Op: type) type {
    return struct {
        name: []const u8 = "",
        match: Pat,
        partner: ?Pat = null,
        emit: Op,
        regs: []const Reg = &.{},
        imms: []const Imm = &.{},
        fits: []const Bound = &.{},
        zero: ?Zero = null,
        zero_emit: ?Op = null,
        zero_read: ?ZeroRead = null,
        leaves: ?Leaves = null,
        flag_only: ?FlagOnly = null,
        flagged: ?Flagged = null,

        pub const Zero = enum { result, partner };
        pub const ZeroRead = struct {
            value: u8,
            constant: u8,
            cond: u8,
            emit: Op,
            regs: []const Reg = &.{},
            invert: bool = false,
        };
        pub const Leaves = struct { who: Zero, cond: Imm };
        pub const FlagOnly = struct { emit: Op, regs: []const Reg, imms: []const Imm = &.{} };
        pub const Flagged = struct { capture: u8, emit: Op, regs: []const Reg = &.{}, when: low.op.IntCond = .ne };
    };
}

pub const Covers = struct {
    op: low.Op,
    ty: ?low.Type = null,
    rmw: low.legal.Rmws = 0,
    conds: low.legal.Conds = 0,
};

pub const Arg = struct { vreg: VReg, class: u8, ty: low.Type };

pub const Callee = union(enum) {
    symbol: low.SymbolId,
    value: Arg,
};

pub const Reason = enum { no_rule, results, convention, terminator, type, class, slot_align };

pub const Refusal = struct {
    inst: Value,
    op: low.Op,
    name: []const u8,
    reason: Reason,
};

pub const Error = error{ OutOfMemory, Unsupported } || mcfg.function.Error;

fn nodes(comptime pat: Pat) u32 {
    return switch (pat) {
        .any, .non_iconst => 0,
        .konst, .slot => 1,
        .node => |n| blk: {
            if (n.defined != null and n.op != .symbol_addr and n.op != .tls_addr)
                @compileError("only a symbol or thread-local address asks whether its symbol is defined");
            if (n.rmw != null and n.op != .atomic_rmw)
                @compileError("only an atomic read-modify-write has a kind");
            if (n.value != null) switch (n.op) {
                .icmp, .fcmp, .fconst, .iconst, .slot_addr, .symbol_addr, .tls_addr, .extract, .insert, .shuffle, .reduce, .prefetch => {},
                else => @compileError("no immediate to capture on " ++ @tagName(n.op)),
            };
            var total: u32 = 1;
            for (n.args) |arg| total += nodes(arg);
            break :blk total;
        },
    };
}

const Operands = struct {
    order: [16]u8 = @splat(0),
    len: u8 = 0,
    rank: [max_captures]?u8 = @splat(null),
    distinct: u8 = 0,

    fn of(pat: Pat) Operands {
        var self: Operands = .{};
        self.walk(pat);
        return self;
    }

    fn walk(self: *Operands, pat: Pat) void {
        switch (pat) {
            .any, .non_iconst => |k| {
                if (self.rank[k] == null) {
                    self.rank[k] = self.distinct;
                    self.distinct += 1;
                }
                self.order[self.len] = self.rank[k].?;
                self.len += 1;
            },
            .konst, .slot => {},
            .node => |n| for (n.args) |arg| self.walk(arg),
        }
    }

    fn repeated(self: Operands) u32 {
        return self.len - self.distinct;
    }

    fn eql(x: Operands, y: Operands) bool {
        return std.mem.eql(u8, x.order[0..x.len], y.order[0..y.len]);
    }
};

fn sameShape(x: Pat, y: Pat, fx: *const [max_captures]Fit, fy: *const [max_captures]Fit) bool {
    if (std.meta.activeTag(x) != std.meta.activeTag(y)) return false;
    return switch (x) {
        .any, .non_iconst, .slot => true,
        .konst => |k| std.meta.eql(fx[k], fy[y.konst]),
        .node => |n| blk: {
            const o = y.node;
            if (n.op != o.op or n.ty != o.ty or n.width != o.width or n.sign != o.sign or n.guarded != o.guarded or n.defined != o.defined or !std.mem.eql(low.op.Ordering, n.orders, o.orders) or n.args.len != o.args.len) break :blk false;
            if ((n.value == null) != (o.value == null)) break :blk false;
            if (n.value) |c| if (valueFitCompared(n.op) and !std.meta.eql(fx[c], fy[o.value.?])) break :blk false;
            if ((n.of == null) != (o.of == null)) break :blk false;
            if (n.of) |types| if (!std.mem.eql(low.Type, types, o.of.?)) break :blk false;
            if ((n.among == null) != (o.among == null)) break :blk false;
            if (n.among) |types| if (!std.mem.eql(low.Type, types, o.among.?)) break :blk false;
            if ((n.rmw == null) != (o.rmw == null)) break :blk false;
            if (n.rmw) |kinds| if (!std.mem.eql(low.op.Rmw, kinds, o.rmw.?)) break :blk false;
            for (n.args, o.args) |a, b| if (!sameShape(a, b, fx, fy)) break :blk false;
            break :blk true;
        },
    };
}

fn valueFitCompared(op: low.Op) bool {
    return op == .iconst or op == .fcmp or op == .icmp or op == .extract or op == .insert or op == .shuffle or op == .reduce or op == .prefetch;
}

fn fitKey(f: Fit) u64 {
    const exact: u64 = if (f.exact) |e| @as(u64, @bitCast(e)) *% 0x9e3779b97f4a7c15 else 0;
    return exact ^ (@as(u64, f.bits) | @as(u64, @intFromBool(f.signed)) << 7 | @as(u64, f.multiple) << 8 | @as(u64, @intFromBool(f.exact != null)) << 16 | @as(u64, @intFromBool(f.predicate != null)) << 17);
}

fn shapeKey(pat: Pat, fits: *const [max_captures]Fit) u64 {
    switch (pat) {
        .any => return 1,
        .non_iconst => return 4,
        .slot => return 2,
        .konst => |k| return 3 ^ fitKey(fits[k]) << 2,
        .node => |n| {
            var word: u64 = @as(u64, @backingInt(n.op)) << 48;
            if (n.ty) |t| word |= (@as(u64, @backingInt(t)) + 1) << 39;
            if (n.width) |w| word |= (@as(u64, w) + 1) << 30;
            if (n.sign) |b| word |= (@as(u64, @intFromBool(b)) + 1) << 28;
            if (n.guarded) |b| word |= (@as(u64, @intFromBool(b)) + 1) << 26;
            if (n.defined) |b| word |= (@as(u64, @intFromBool(b)) + 1) << 24;
            word |= @as(u64, @min(n.orders.len, 15)) << 20 | @as(u64, @min(n.args.len, 15)) << 16;
            if (n.of) |types| word |= (@as(u64, @min(types.len, 30)) + 1) << 11;
            if (n.among) |types| word |= (@as(u64, @min(types.len, 30)) + 1) << 6;
            if (n.rmw) |kinds| word |= (@as(u64, @min(kinds.len, 30)) + 1) << 1;
            if (n.value != null) word |= 1;
            var h = word *% 0x100000001b3;
            if (n.value) |c| if (valueFitCompared(n.op)) {
                h = (h ^ fitKey(fits[c])) *% 0x100000001b3;
            };
            for (n.args) |a| h = (h ^ shapeKey(a, fits)) *% 0x100000001b3;
            return h;
        },
    }
}

fn plainArgs(pat: Pat) bool {
    return switch (pat) {
        .any, .non_iconst => false,
        .konst, .slot => false,
        .node => |n| blk: {
            for (n.args) |arg| if (arg != .any) break :blk false;
            break :blk true;
        },
    };
}

fn commutes(op: low.Op) bool {
    return switch (op) {
        .add, .mul, .@"and", .@"or", .xor, .saddo, .uaddo, .smulo, .umulo, .umulh, .smulh => true,
        else => false,
    };
}

const none_u16: u16 = std.math.maxInt(u16);
const overlay_flag: u16 = 0x8000;
const op_any: u8 = 0xff;
const op_other: u8 = 0xfe;
const no_cap: u4 = 15;
const reg_result: u8 = 0;
const reg_partner: u8 = 1;
const reg_cap_base: u8 = 2;
const reg_temp_base: u8 = 2 + max_captures;
const max_emit_regs: usize = 12;
const max_emit_imms: usize = 8;

const NodeFlags = packed struct(u16) {
    has_ty: bool = false,
    value_cap: u4 = no_cap,
    sign: u2 = 0,
    guarded: u2 = 0,
    defined: u2 = 0,
    args_len: u4 = 0,
    has_rmw: bool = false,
};

const CompactNode = struct {
    args_start: u16,
    flags: NodeFlags,
    op: u8,
    ty: u8,
    width: u8,
    orders: u8,
    of_idx: u8,
    among_idx: u8,
    rmw_idx: u8,
    pad: u8 = 0,
};

pub fn CompactRule(comptime Op: type) type {
    return struct {
        match_node: u16,
        emit: Op,
        fit_set: u16,
        regs_start: u16,
        imms_start: u16,
        extra: u16,
        regs_len: u8,
        imms_len: u8,
    };
}

fn CompactZeroRead(comptime Op: type) type {
    return struct {
        emit: Op,
        regs_start: u16,
        regs_len: u8,
        value: u8,
        constant: u8,
        cond: u8,
        invert: bool,
    };
}

const CompactLeaves = struct {
    who: u8,
    cond_imm: u16,
};

fn CompactFlagOnly(comptime Op: type) type {
    return struct {
        emit: Op,
        regs_start: u16,
        imms_start: u16,
        regs_len: u8,
        imms_len: u8,
    };
}

fn CompactFlagged(comptime Op: type) type {
    return struct {
        emit: Op,
        regs_start: u16,
        regs_len: u8,
        capture: u8,
    };
}

fn Extra(comptime Op: type) type {
    return struct {
        partner_node: u16 = none_u16,
        zero_emit: Op = undefined,
        zero_read: u16 = none_u16,
        leaves: u16 = none_u16,
        flag_only: u16 = none_u16,
        flagged: u16 = none_u16,
        zero: u8 = 0,
        has_zero_emit: bool = false,
    };
}

pub fn RuleSet(comptime Op: type) type {
    return struct {
        rules: []const CompactRule(Op),
        filters: []const RootFilter,
        nodes: []const CompactNode,
        pat_args: []const u16,
        type_masks: []const [4]u64,
        rmw_masks: []const u16,
        fits: []const Fit,
        fit_sets: []const [max_captures]u16,
        regs: []const u8,
        imms: []const Imm,
        extras: []const Extra(Op),
        zero_reads: []const CompactZeroRead(Op),
        leaves: []const CompactLeaves,
        flag_onlys: []const CompactFlagOnly(Op),
        flaggeds: []const CompactFlagged(Op),
        ops_mask: u128,
        max_regs: u8,
        max_imms: u8,
    };
}

pub fn Table(comptime Op: type) type {
    return struct {
        set: RuleSet(Op),
        dispatch_offsets: [low.Op.core_count * type_buckets + 1]u16,
        dispatch_rules: []const u16,
        partnered_offsets: [low.Op.core_count + 1]u16,
        partnered_rules: []const u16,
    };
}

fn encodeOptBool(b: ?bool) u2 {
    return if (b) |v| (if (v) 2 else 1) else 0;
}

fn encodeOrders(orders: []const low.op.Ordering) u8 {
    var mask: u8 = 0;
    for (orders) |o| mask |= @as(u8, 1) << @backingInt(o);
    return mask;
}

fn typesToMask(types: []const low.Type) [4]u64 {
    var mask: [4]u64 = @splat(0);
    for (types) |t| {
        const raw: u8 = @backingInt(t);
        mask[raw >> 6] |= @as(u64, 1) << @as(u6, @truncate(raw));
    }
    return mask;
}

fn typeMaskHas(mask: *const [4]u64, ty: low.Type) bool {
    const raw: u8 = @backingInt(ty);
    return (mask[raw >> 6] & (@as(u64, 1) << @as(u6, @truncate(raw)))) != 0;
}

fn encodeReg(reg: Reg) u8 {
    return switch (reg) {
        .result => reg_result,
        .partner => reg_partner,
        .cap => |c| blk: {
            if (c >= max_captures) @compileError("register capture out of bounds");
            break :blk reg_cap_base + c;
        },
        .temp => |class| blk: {
            if (class > 255 - reg_temp_base) @compileError("register temp class out of bounds");
            break :blk reg_temp_base + class;
        },
    };
}

fn fitEql(a: Fit, b: Fit) bool {
    return a.bits == b.bits and a.signed == b.signed and a.exact == b.exact and a.multiple == b.multiple and a.predicate == b.predicate;
}

fn immKey(imm: Imm) u64 {
    const tag: u64 = @backingInt(imm);
    const body: u64 = switch (imm) {
        .cap => |c| c,
        .lit => |v| @bitCast(v),
        .cond => |c| c,
        .inverse => |c| c,
        .sum => |both| @as(u64, both[0]) | (@as(u64, both[1]) << 8),
        .map => |m| m.capture,
        .map2 => |m| @as(u64, m.a) | (@as(u64, m.b) << 8),
    };
    return (tag *% 0x9e3779b97f4a7c15) ^ (body *% 0x100000001b3);
}

fn immEql(a: Imm, b: Imm) bool {
    if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
    return switch (a) {
        .cap => |x| x == b.cap,
        .lit => |x| x == b.lit,
        .cond => |x| x == b.cond,
        .inverse => |x| x == b.inverse,
        .sum => |x| x[0] == b.sum[0] and x[1] == b.sum[1],
        .map => |x| x.capture == b.map.capture and x.function == b.map.function,
        .map2 => |x| x.a == b.map2.a and x.b == b.map2.b and x.function == b.map2.function,
    };
}

fn nodeHash(n: CompactNode) u64 {
    var h: u64 = n.args_start;
    h = (h ^ @as(u16, @bitCast(n.flags))) *% 0x100000001b3;
    h = (h ^ n.op) *% 0x100000001b3;
    h = (h ^ n.ty) *% 0x100000001b3;
    h = (h ^ n.width) *% 0x100000001b3;
    h = (h ^ n.orders) *% 0x100000001b3;
    h = (h ^ n.of_idx) *% 0x100000001b3;
    h = (h ^ n.among_idx) *% 0x100000001b3;
    h = (h ^ n.rmw_idx) *% 0x100000001b3;
    return h;
}

fn nodeEql(a: CompactNode, b: CompactNode) bool {
    return a.args_start == b.args_start and
        @as(u16, @bitCast(a.flags)) == @as(u16, @bitCast(b.flags)) and
        a.op == b.op and a.ty == b.ty and a.width == b.width and a.orders == b.orders and
        a.of_idx == b.of_idx and a.among_idx == b.among_idx and a.rmw_idx == b.rmw_idx;
}

fn fitSetHash(s: [max_captures]u16) u64 {
    var h: u64 = 0xcbf29ce484222325;
    for (s) |x| h = (h ^ x) *% 0x100000001b3;
    return h;
}

fn isKonstPat(code: u16) bool {
    return code >= max_captures and code < 2 * max_captures;
}

fn runtimeOpTag(o: low.Op) u8 {
    const raw = @backingInt(o);
    return if (raw < low.Op.core_count) @intCast(raw) else op_other;
}

pub fn Compiled(comptime T: type) type {
    return struct {
        rule: Rule(T.Op),
        fits: [max_captures]Fit,
        nodes: u32,
        bits: u32,
    };
}

const Facts = struct {
    fits: [max_captures]Fit,
    nodes: u32,
    bits: u32,
    rank: u64,
    shape: u64,
};

fn ruleFacts(comptime Op: type, comptime params: anytype, comptime operandCount: anytype, comptime zero: anytype, comptime flags: anytype, comptime r: Rule(Op)) Facts {
    comptime {
        @setEvalBranchQuota(100_000);
        if (r.match != .node) @compileError("rule " ++ r.name ++ ": a pattern is rooted at an operation");
        const emitted = params(r.emit);
        if (emitted.len != r.imms.len) @compileError("rule " ++ r.name ++ ": " ++ @tagName(r.emit) ++ " takes a different number of immediates");
        if (operandCount(r.emit) != r.regs.len) @compileError("rule " ++ r.name ++ ": " ++ @tagName(r.emit) ++ " takes a different number of registers");
        if (r.zero) |described| {
            const z = zero(r.emit) orelse @compileError("rule " ++ r.name ++ ": " ++ @tagName(r.emit) ++ " leaves no zero flag describing a value it writes");
            const holder: Reg = if (described == .result) .result else .partner;
            if (z.operand >= r.regs.len or !std.meta.eql(r.regs[z.operand], holder)) @compileError("rule " ++ r.name ++ ": the zero flag of " ++ @tagName(r.emit) ++ " describes another operand than the " ++ @tagName(described));
            const pattern = if (described == .result) r.match else r.partner orelse @compileError("rule " ++ r.name ++ ": the zero flag describes a partner the rule does not have");
            const ty = pattern.node.ty orelse @compileError("rule " ++ r.name ++ ": the value the zero flag describes has no type");
            if (ty != .i1 and z.bits != ty.bits()) @compileError(std.fmt.comptimePrint("rule {s}: {s} sets the zero flag from {d} bits of a {d}-bit value", .{ r.name, @tagName(r.emit), z.bits, ty.bits() }));
        }
        if (r.zero_emit) |ze| {
            if (r.zero != null or r.leaves != null or r.flag_only != null) @compileError("rule " ++ r.name ++ ": zero_emit conflicts with zero, leaves, or flag_only");
            if (r.match.node.op.isTerminator()) @compileError("rule " ++ r.name ++ ": terminator cannot use zero_emit");
            const z = zero(ze) orelse @compileError("rule " ++ r.name ++ ": zero_emit " ++ @tagName(ze) ++ " leaves no zero flag describing a value it writes");
            if (z.operand >= r.regs.len or !std.meta.eql(r.regs[z.operand], .result)) @compileError("rule " ++ r.name ++ ": the zero flag of zero_emit " ++ @tagName(ze) ++ " does not describe the result");
            const ty = r.match.node.ty orelse @compileError("rule " ++ r.name ++ ": zero_emit match has no type");
            if (ty == .i1 or z.bits != ty.bits()) @compileError(std.fmt.comptimePrint("rule {s}: zero_emit {s} sets the zero flag from {d} bits of a {d}-bit value", .{ r.name, @tagName(ze), z.bits, ty.bits() }));
            if (operandCount(ze) != r.regs.len) @compileError("rule " ++ r.name ++ ": zero_emit " ++ @tagName(ze) ++ " takes a different number of registers");
            const ze_params = params(ze);
            if (ze_params.len != emitted.len) @compileError("rule " ++ r.name ++ ": zero_emit " ++ @tagName(ze) ++ " takes a different number of immediates");
            for (emitted, ze_params) |a, b| if (!std.meta.eql(a, b)) @compileError("rule " ++ r.name ++ ": zero_emit " ++ @tagName(ze) ++ " parameter mismatch");
            if (flags(ze) != .def) @compileError("rule " ++ r.name ++ ": zero_emit " ++ @tagName(ze) ++ " does not define flags");
        }
        if (r.zero_read) |zr| {
            if (r.match.node.op.isTerminator()) {
                if (zr.regs.len != 0) @compileError("rule " ++ r.name ++ ": terminator zero_read " ++ @tagName(zr.emit) ++ " takes no registers");
            } else {
                if (operandCount(zr.emit) != zr.regs.len) @compileError("rule " ++ r.name ++ ": zero_read " ++ @tagName(zr.emit) ++ " takes a different number of registers");
                if (flags(zr.emit) != .use) @compileError("rule " ++ r.name ++ ": non-terminator zero_read " ++ @tagName(zr.emit) ++ " must read flags without modifying them");
            }
            if (params(zr.emit).len != 1) @compileError("rule " ++ r.name ++ ": zero_read " ++ @tagName(zr.emit) ++ " must take one condition immediate");
        }
        if (r.leaves) |l| {
            if (l.who == .partner and r.partner == null) @compileError("rule " ++ r.name ++ ": leaves describes a partner the rule does not have");
            if (flags(r.emit) != .def) @compileError("rule " ++ r.name ++ ": " ++ @tagName(r.emit) ++ " does not define flags");
        }
        if (r.flag_only) |fo| {
            if (r.leaves == null) @compileError("rule " ++ r.name ++ ": flag_only requires leaves");
            if (flags(fo.emit) != .def) @compileError("rule " ++ r.name ++ ": flag_only " ++ @tagName(fo.emit) ++ " does not define flags");
            if (operandCount(fo.emit) != fo.regs.len) @compileError("rule " ++ r.name ++ ": flag_only " ++ @tagName(fo.emit) ++ " takes a different number of registers");
            if (params(fo.emit).len != fo.imms.len) @compileError("rule " ++ r.name ++ ": flag_only " ++ @tagName(fo.emit) ++ " takes a different number of immediates");
        }
        if (r.flagged) |fl| {
            if (r.match.node.op.isTerminator()) {
                if (fl.regs.len != 0) @compileError("rule " ++ r.name ++ ": terminator flagged " ++ @tagName(fl.emit) ++ " takes no registers");
            } else {
                if (operandCount(fl.emit) != fl.regs.len) @compileError("rule " ++ r.name ++ ": flagged " ++ @tagName(fl.emit) ++ " takes a different number of registers");
                if (flags(fl.emit) != .use) @compileError("rule " ++ r.name ++ ": non-terminator flagged " ++ @tagName(fl.emit) ++ " must read flags without modifying them");
            }
            if (params(fl.emit).len != 1) @compileError("rule " ++ r.name ++ ": flagged " ++ @tagName(fl.emit) ++ " must take one condition immediate");
        }
        var fits: [max_captures]Fit = @splat(.{});
        for (r.imms, emitted) |imm, p| switch (imm) {
            .cap => |c| fits[c] = p,
            else => {},
        };
        for (r.fits) |bound| fits[bound.capture] = bound.fit;
        var bits: u32 = 0;
        for (fits) |f| bits += if (f.exact != null) 0 else if (f.predicate != null) @min(f.bits, 16) else f.bits;
        const count = nodes(r.match) + if (r.partner) |p| nodes(p) else 0;
        const shape = shapeKey(r.match, &fits) *% 0x100000001b3 ^ if (r.partner) |p| shapeKey(p, &fits) else 0;
        return .{ .fits = fits, .nodes = count, .bits = bits, .rank = rank(r.match, count, bits), .shape = shape };
    }
}

pub fn compile(comptime T: type, comptime rules: []const Rule(T.Op)) []const Compiled(T) {
    comptime {
        @setEvalBranchQuota(20_000_000);
        if (rules.len > 1 << 16) @compileError("a selector takes at most 65536 rules");
        var unordered: [rules.len]Compiled(T) = undefined;
        var ops: [rules.len]u16 = undefined;
        var keys: [rules.len]u64 = undefined;
        var fingerprints: [rules.len]u64 = undefined;
        for (rules, &unordered, &ops, &keys, &fingerprints, 0..) |r, *c, *op, *key, *h, k| {
            const f = ruleFacts(T.Op, T.params, T.operandCount, T.zero, T.flags, r);
            c.* = .{ .rule = r, .fits = f.fits, .nodes = f.nodes, .bits = f.bits };
            op.* = @intCast(f.rank >> 48);
            key.* = (f.rank & 0xffff_ffff_ffff) << 16 | k;
            h.* = f.shape;
        }
        var sorted: [rules.len]u64 = undefined;
        sortByOp(&ops, &keys, &sorted);
        var out: [rules.len]Compiled(T) = undefined;
        var groups: [rules.len]u64 = undefined;
        var shapes: [rules.len]u64 = undefined;
        for (&out, &groups, &shapes, sorted) |*c, *g, *h, key| {
            const k: u16 = @truncate(key);
            c.* = unordered[k];
            g.* = @as(u64, @backingInt(c.rule.match.node.op)) << 48 | @as(u64, c.nodes) << 24 | c.bits;
            h.* = fingerprints[k];
        }
        for (0..out.len) |a| for (a + 1..out.len) |b| {
            if (groups[a] != groups[b]) break;
            if (shapes[a] != shapes[b]) continue;
            const x = &out[a];
            const y = &out[b];
            if (!Operands.of(x.rule.match).eql(.of(y.rule.match))) continue;
            if ((x.rule.partner == null) != (y.rule.partner == null)) continue;
            if (x.rule.partner) |px| if (!sameShape(px, y.rule.partner.?, &x.fits, &y.fits)) continue;
            if (sameShape(x.rule.match, y.rule.match, &x.fits, &y.fits)) {
                @compileError("rules " ++ x.rule.name ++ " and " ++ y.rule.name ++ " match the same trees");
            }
        };
        const final = out;
        return &final;
    }
}

fn compileOrdered(comptime T: type, comptime rules: []const Rule(T.Op), comptime allow_partner: bool) struct {
    order: [rules.len]u16,
    fits: [rules.len][max_captures]Fit,
} {
    comptime {
        @setEvalBranchQuota(20_000_000);
        if (low.Op.core_count >= op_other) @compileError("core_count exceeds u8 filter tag space");
        if (low.Op.core_count > 128) @compileError("core_count exceeds u128 ops_mask");
        if (rules.len >= overlay_flag) @compileError("a selector takes at most 32767 rules");
        var fits_arr: [rules.len][max_captures]Fit = undefined;
        var nodes_arr: [rules.len]u32 = undefined;
        var bits_arr: [rules.len]u32 = undefined;
        var ops: [rules.len]u16 = undefined;
        var keys: [rules.len]u64 = undefined;
        var fingerprints: [rules.len]u64 = undefined;
        for (rules, &fits_arr, &nodes_arr, &bits_arr, &ops, &keys, &fingerprints, 0..) |r, *ft, *nc, *bc, *op, *key, *h, k| {
            if (!allow_partner and r.partner != null) @compileError("rule " ++ r.name ++ ": overlay rules cannot have a partner");
            const f = ruleFacts(T.Op, T.params, T.operandCount, T.zero, T.flags, r);
            ft.* = f.fits;
            nc.* = f.nodes;
            bc.* = f.bits;
            op.* = @intCast(f.rank >> 48);
            key.* = (f.rank & 0xffff_ffff_ffff) << 16 | k;
            h.* = f.shape;
        }
        var sorted: [rules.len]u64 = undefined;
        if (rules.len > 0) sortByOp(&ops, &keys, &sorted);
        var order: [rules.len]u16 = undefined;
        var groups: [rules.len]u64 = undefined;
        var shapes: [rules.len]u64 = undefined;
        for (&order, &groups, &shapes, sorted) |*ord, *g, *h, key| {
            const k: u16 = @truncate(key);
            ord.* = k;
            g.* = @as(u64, @backingInt(rules[k].match.node.op)) << 48 | @as(u64, nodes_arr[k]) << 24 | bits_arr[k];
            h.* = fingerprints[k];
        }
        for (0..order.len) |a| for (a + 1..order.len) |b| {
            if (groups[a] != groups[b]) break;
            if (shapes[a] != shapes[b]) continue;
            const ka = order[a];
            const kb = order[b];
            const rx = rules[ka];
            const ry = rules[kb];
            if (!Operands.of(rx.match).eql(.of(ry.match))) continue;
            if ((rx.partner == null) != (ry.partner == null)) continue;
            if (rx.partner) |px| if (!sameShape(px, ry.partner.?, &fits_arr[ka], &fits_arr[kb])) continue;
            if (sameShape(rx.match, ry.match, &fits_arr[ka], &fits_arr[kb])) {
                @compileError("rules " ++ rx.name ++ " and " ++ ry.name ++ " match the same trees");
            }
        };
        return .{ .order = order, .fits = fits_arr };
    }
}

fn buildRuleSet(comptime T: type, comptime rules: []const Rule(T.Op), comptime ordered: anytype) RuleSet(T.Op) {
    comptime {
        @setEvalBranchQuota(30_000_000);
        const Op = T.Op;
        const small = rules.len <= 16;
        const node_cap: usize = if (small) 64 else 16384;
        const node_hash_cap: usize = if (small) 128 else 32768;
        const arg_cap: usize = if (small) 64 else 16384;
        const arg_hash_cap: usize = if (small) 128 else 32768;
        const fit_cap: usize = if (small) 32 else 1024;
        const fit_set_cap: usize = if (small) 32 else 2048;
        const fit_set_hash_cap: usize = if (small) 64 else 4096;
        const reg_cap: usize = if (small) 64 else 4096;
        const reg_hash_cap: usize = if (small) 128 else 8192;
        const imm_cap: usize = if (small) 64 else 4096;
        const imm_hash_cap: usize = if (small) 128 else 8192;
        const extra_cap: usize = @max(rules.len, 1);

        const SpanBucket = struct { start: u16 = 0, len: u8 = 0, used: bool = false };

        const Builder = struct {
            nodes_buf: [node_cap]CompactNode = undefined,
            nodes_len: usize = 0,
            node_buckets: [node_hash_cap]u16 = @splat(0),

            args_buf: [arg_cap]u16 = undefined,
            args_len: usize = 0,
            arg_buckets: [arg_hash_cap]SpanBucket = @splat(.{}),

            type_masks_buf: [255][4]u64 = undefined,
            type_masks_len: usize = 0,

            rmw_masks_buf: [255]u16 = undefined,
            rmw_masks_len: usize = 0,

            fits_buf: [fit_cap]Fit = undefined,
            fits_len: usize = 0,

            fit_sets_buf: [fit_set_cap][max_captures]u16 = undefined,
            fit_sets_len: usize = 0,
            fit_set_buckets: [fit_set_hash_cap]u16 = @splat(0),

            regs_buf: [reg_cap]u8 = undefined,
            regs_len: usize = 0,
            reg_buckets: [reg_hash_cap]SpanBucket = @splat(.{}),

            imms_buf: [imm_cap]Imm = undefined,
            imms_len: usize = 0,
            imm_buckets: [imm_hash_cap]SpanBucket = @splat(.{}),

            extras_buf: [extra_cap]Extra(Op) = undefined,
            extras_len: usize = 0,
            zero_reads_buf: [extra_cap]CompactZeroRead(Op) = undefined,
            zero_reads_len: usize = 0,
            leaves_buf: [extra_cap]CompactLeaves = undefined,
            leaves_len: usize = 0,
            flag_onlys_buf: [extra_cap]CompactFlagOnly(Op) = undefined,
            flag_onlys_len: usize = 0,
            flaggeds_buf: [extra_cap]CompactFlagged(Op) = undefined,
            flaggeds_len: usize = 0,

            fn internTypeMask(self: *@This(), types: []const low.Type) u8 {
                const mask = typesToMask(types);
                for (self.type_masks_buf[0..self.type_masks_len], 0..) |existing, idx| {
                    if (std.mem.eql(u64, &existing, &mask)) return @intCast(idx + 1);
                }
                if (self.type_masks_len >= 255) @compileError("too many distinct type masks");
                self.type_masks_buf[self.type_masks_len] = mask;
                self.type_masks_len += 1;
                return @intCast(self.type_masks_len);
            }

            fn internRmwMask(self: *@This(), kinds: []const low.op.Rmw) u8 {
                const mask = low.legal.rmws(kinds);
                for (self.rmw_masks_buf[0..self.rmw_masks_len], 0..) |existing, idx| {
                    if (existing == mask) return @intCast(idx);
                }
                if (self.rmw_masks_len >= 255) @compileError("too many distinct rmw masks");
                const idx = self.rmw_masks_len;
                self.rmw_masks_buf[idx] = mask;
                self.rmw_masks_len += 1;
                return @intCast(idx);
            }

            fn internFit(self: *@This(), fit: Fit) u16 {
                for (self.fits_buf[0..self.fits_len], 0..) |existing, idx| {
                    if (fitEql(existing, fit)) return @intCast(idx);
                }
                if (self.fits_len >= fit_cap) @compileError("too many distinct Fit values");
                const idx = self.fits_len;
                self.fits_buf[idx] = fit;
                self.fits_len += 1;
                return @intCast(idx);
            }

            fn internFitSet(self: *@This(), fits: [max_captures]Fit) u16 {
                var set: [max_captures]u16 = undefined;
                for (fits, &set) |f, *dst| dst.* = self.internFit(f);
                const mask = fit_set_hash_cap - 1;
                var slot_idx: usize = @intCast(fitSetHash(set) & mask);
                while (self.fit_set_buckets[slot_idx] != 0) : (slot_idx = (slot_idx + 1) & mask) {
                    const existing_idx = self.fit_set_buckets[slot_idx] - 1;
                    if (std.mem.eql(u16, &self.fit_sets_buf[existing_idx], &set)) return existing_idx;
                }
                if (self.fit_sets_len >= fit_set_cap) @compileError("too many distinct Fit sets");
                const idx: u16 = @intCast(self.fit_sets_len);
                self.fit_sets_buf[idx] = set;
                self.fit_sets_len += 1;
                self.fit_set_buckets[slot_idx] = idx + 1;
                return idx;
            }

            fn internRegs(self: *@This(), regs: []const Reg) struct { start: u16, len: u8 } {
                if (regs.len == 0) return .{ .start = 0, .len = 0 };
                if (regs.len > max_emit_regs) @compileError("rule register count exceeds max_emit_regs");
                var encoded: [max_emit_regs]u8 = undefined;
                var h: u64 = @as(u64, 0xcbf29ce484222325) ^ @as(u64, regs.len);
                for (regs, 0..) |r, idx| {
                    const code = encodeReg(r);
                    encoded[idx] = code;
                    h = (h ^ code) *% 0x100000001b3;
                }
                const mask = reg_hash_cap - 1;
                var slot_idx: usize = @intCast(h & mask);
                while (self.reg_buckets[slot_idx].used) : (slot_idx = (slot_idx + 1) & mask) {
                    const b = self.reg_buckets[slot_idx];
                    if (b.len == regs.len and std.mem.eql(u8, self.regs_buf[b.start..][0..b.len], encoded[0..regs.len])) {
                        return .{ .start = b.start, .len = b.len };
                    }
                }
                if (self.regs_len + regs.len > reg_cap) @compileError("regs pool overflow");
                const start: u16 = @intCast(self.regs_len);
                for (encoded[0..regs.len], 0..) |code, idx| self.regs_buf[start + idx] = code;
                self.regs_len += regs.len;
                self.reg_buckets[slot_idx] = .{ .start = start, .len = @intCast(regs.len), .used = true };
                return .{ .start = start, .len = @intCast(regs.len) };
            }

            fn internImms(self: *@This(), imms: []const Imm) struct { start: u16, len: u8 } {
                if (imms.len == 0) return .{ .start = 0, .len = 0 };
                if (imms.len > max_emit_imms) @compileError("rule immediate count exceeds max_emit_imms");
                var h: u64 = @as(u64, 0xcbf29ce484222325) ^ @as(u64, imms.len);
                for (imms) |imm| h = (h ^ immKey(imm)) *% 0x100000001b3;
                const mask = imm_hash_cap - 1;
                var slot_idx: usize = @intCast(h & mask);
                while (self.imm_buckets[slot_idx].used) : (slot_idx = (slot_idx + 1) & mask) {
                    const b = self.imm_buckets[slot_idx];
                    if (b.len == imms.len) {
                        var match_all = true;
                        for (self.imms_buf[b.start..][0..b.len], imms) |x, y| {
                            if (!immEql(x, y)) {
                                match_all = false;
                                break;
                            }
                        }
                        if (match_all) return .{ .start = b.start, .len = b.len };
                    }
                }
                if (self.imms_len + imms.len > imm_cap) @compileError("imms pool overflow");
                const start: u16 = @intCast(self.imms_len);
                for (imms, 0..) |imm, idx| self.imms_buf[start + idx] = imm;
                self.imms_len += imms.len;
                self.imm_buckets[slot_idx] = .{ .start = start, .len = @intCast(imms.len), .used = true };
                return .{ .start = start, .len = @intCast(imms.len) };
            }

            fn internPatArgs(self: *@This(), args: []const u16) u16 {
                if (args.len == 0) return 0;
                var h: u64 = @as(u64, 0xcbf29ce484222325) ^ @as(u64, args.len);
                for (args) |a| h = (h ^ a) *% 0x100000001b3;
                const mask = arg_hash_cap - 1;
                var slot_idx: usize = @intCast(h & mask);
                while (self.arg_buckets[slot_idx].used) : (slot_idx = (slot_idx + 1) & mask) {
                    const b = self.arg_buckets[slot_idx];
                    if (b.len == args.len and std.mem.eql(u16, self.args_buf[b.start..][0..b.len], args)) {
                        return b.start;
                    }
                }
                if (self.args_len + args.len > arg_cap) @compileError("pat_args pool overflow");
                const start: u16 = @intCast(self.args_len);
                for (args, 0..) |a, idx| self.args_buf[start + idx] = a;
                self.args_len += args.len;
                self.arg_buckets[slot_idx] = .{ .start = start, .len = @intCast(args.len), .used = true };
                return start;
            }

            fn internNode(self: *@This(), n: Pat.Node) u16 {
                if (!n.op.isCore()) @compileError("pattern node must match a core op");
                if (n.args.len > 15) @compileError("pattern node exceeds 15 args");
                if (n.width) |w| if (w == 0) @compileError("pattern width cannot be zero");
                var arg_codes: [15]u16 = undefined;
                for (n.args, 0..) |arg, idx| arg_codes[idx] = self.internPat(arg);
                const args_start = self.internPatArgs(arg_codes[0..n.args.len]);
                const val_cap: u4 = if (n.value) |c| blk: {
                    if (c >= max_captures) @compileError("value capture out of bounds");
                    break :blk @intCast(c);
                } else no_cap;
                const compact: CompactNode = .{
                    .args_start = args_start,
                    .flags = .{
                        .has_ty = n.ty != null,
                        .value_cap = val_cap,
                        .sign = encodeOptBool(n.sign),
                        .guarded = encodeOptBool(n.guarded),
                        .defined = encodeOptBool(n.defined),
                        .args_len = @intCast(n.args.len),
                        .has_rmw = n.rmw != null,
                    },
                    .op = @intCast(@backingInt(n.op)),
                    .ty = if (n.ty) |t| @backingInt(t) else 0,
                    .width = n.width orelse 0,
                    .orders = encodeOrders(n.orders),
                    .of_idx = if (n.of) |types| self.internTypeMask(types) else 0,
                    .among_idx = if (n.among) |types| self.internTypeMask(types) else 0,
                    .rmw_idx = if (n.rmw) |kinds| self.internRmwMask(kinds) else 0,
                };
                const mask = node_hash_cap - 1;
                var slot_idx: usize = @intCast(nodeHash(compact) & mask);
                while (self.node_buckets[slot_idx] != 0) : (slot_idx = (slot_idx + 1) & mask) {
                    const existing_idx = self.node_buckets[slot_idx] - 1;
                    if (nodeEql(self.nodes_buf[existing_idx], compact)) return existing_idx;
                }
                if (self.nodes_len >= node_cap or self.nodes_len >= 65535 - 4 * max_captures) @compileError("nodes pool overflow");
                const idx: u16 = @intCast(self.nodes_len);
                self.nodes_buf[idx] = compact;
                self.nodes_len += 1;
                self.node_buckets[slot_idx] = idx + 1;
                return idx;
            }

            fn internPat(self: *@This(), pat: Pat) u16 {
                return switch (pat) {
                    .any => |k| blk: {
                        if (k >= max_captures) @compileError("capture out of bounds");
                        break :blk k;
                    },
                    .konst => |k| blk: {
                        if (k >= max_captures) @compileError("capture out of bounds");
                        break :blk max_captures + k;
                    },
                    .slot => |k| blk: {
                        if (k >= max_captures) @compileError("capture out of bounds");
                        break :blk 2 * max_captures + k;
                    },
                    .non_iconst => |k| blk: {
                        if (k >= max_captures) @compileError("capture out of bounds");
                        break :blk 3 * max_captures + k;
                    },
                    .node => |n| 4 * max_captures + self.internNode(n),
                };
            }
        };

        var b: Builder = .{};
        var out_rules: [rules.len]CompactRule(Op) = undefined;
        var out_filters: [rules.len]RootFilter = undefined;
        var ops_mask: u128 = 0;
        var max_r: u8 = 0;
        var max_i: u8 = 0;

        for (ordered.order, &out_rules, &out_filters) |orig_idx, *cr, *rf| {
            const r = rules[orig_idx];
            const fit_set = b.internFitSet(ordered.fits[orig_idx]);
            const match_node = b.internNode(r.match.node);
            const regs_span = b.internRegs(r.regs);
            const imms_span = b.internImms(r.imms);
            max_r = @max(max_r, regs_span.len);
            max_i = @max(max_i, imms_span.len);
            ops_mask |= @as(u128, 1) << @intCast(@backingInt(r.match.node.op));
            rf.* = rootFilter(r.match.node);

            var extra_idx: u16 = none_u16;
            if (r.partner != null or r.zero != null or r.zero_emit != null or r.zero_read != null or r.leaves != null or r.flag_only != null or r.flagged != null) {
                var ex: Extra(Op) = .{};
                if (r.partner) |p| ex.partner_node = b.internNode(p.node);
                if (r.zero) |z| ex.zero = if (z == .result) 1 else 2;
                if (r.zero_emit) |ze| {
                    ex.zero_emit = ze;
                    ex.has_zero_emit = true;
                }
                if (r.zero_read) |zr| {
                    const zr_regs = b.internRegs(zr.regs);
                    max_r = @max(max_r, zr_regs.len);
                    ex.zero_read = @intCast(b.zero_reads_len);
                    b.zero_reads_buf[b.zero_reads_len] = .{
                        .emit = zr.emit,
                        .regs_start = zr_regs.start,
                        .regs_len = zr_regs.len,
                        .value = zr.value,
                        .constant = zr.constant,
                        .cond = zr.cond,
                        .invert = zr.invert,
                    };
                    b.zero_reads_len += 1;
                }
                if (r.leaves) |lv| {
                    const cond_span = b.internImms(&.{lv.cond});
                    ex.leaves = @intCast(b.leaves_len);
                    b.leaves_buf[b.leaves_len] = .{
                        .who = if (lv.who == .result) 1 else 2,
                        .cond_imm = cond_span.start,
                    };
                    b.leaves_len += 1;
                }
                if (r.flag_only) |fo| {
                    const fo_regs = b.internRegs(fo.regs);
                    const fo_imms = b.internImms(fo.imms);
                    max_r = @max(max_r, fo_regs.len);
                    max_i = @max(max_i, fo_imms.len);
                    ex.flag_only = @intCast(b.flag_onlys_len);
                    b.flag_onlys_buf[b.flag_onlys_len] = .{
                        .emit = fo.emit,
                        .regs_start = fo_regs.start,
                        .imms_start = fo_imms.start,
                        .regs_len = fo_regs.len,
                        .imms_len = fo_imms.len,
                    };
                    b.flag_onlys_len += 1;
                }
                if (r.flagged) |fl| {
                    const fl_regs = b.internRegs(fl.regs);
                    max_r = @max(max_r, fl_regs.len);
                    ex.flagged = @intCast(b.flaggeds_len);
                    b.flaggeds_buf[b.flaggeds_len] = .{
                        .emit = fl.emit,
                        .regs_start = fl_regs.start,
                        .regs_len = fl_regs.len,
                        .capture = fl.capture,
                    };
                    b.flaggeds_len += 1;
                }
                extra_idx = @intCast(b.extras_len);
                b.extras_buf[b.extras_len] = ex;
                b.extras_len += 1;
            }

            cr.* = .{
                .match_node = match_node,
                .emit = r.emit,
                .fit_set = fit_set,
                .regs_start = regs_span.start,
                .imms_start = imms_span.start,
                .extra = extra_idx,
                .regs_len = regs_span.len,
                .imms_len = imms_span.len,
            };
        }

        const final_rules = out_rules;
        const final_filters = out_filters;
        const final_nodes: [b.nodes_len]CompactNode = b.nodes_buf[0..b.nodes_len].*;
        const final_args: [b.args_len]u16 = b.args_buf[0..b.args_len].*;
        const final_type_masks: [b.type_masks_len][4]u64 = b.type_masks_buf[0..b.type_masks_len].*;
        const final_rmw_masks: [b.rmw_masks_len]u16 = b.rmw_masks_buf[0..b.rmw_masks_len].*;
        const final_fits: [b.fits_len]Fit = b.fits_buf[0..b.fits_len].*;
        const final_fit_sets: [b.fit_sets_len][max_captures]u16 = b.fit_sets_buf[0..b.fit_sets_len].*;
        const final_regs: [b.regs_len]u8 = b.regs_buf[0..b.regs_len].*;
        const final_imms: [b.imms_len]Imm = b.imms_buf[0..b.imms_len].*;
        const final_extras: [b.extras_len]Extra(Op) = b.extras_buf[0..b.extras_len].*;
        const final_zero_reads: [b.zero_reads_len]CompactZeroRead(Op) = b.zero_reads_buf[0..b.zero_reads_len].*;
        const final_leaves: [b.leaves_len]CompactLeaves = b.leaves_buf[0..b.leaves_len].*;
        const final_flag_onlys: [b.flag_onlys_len]CompactFlagOnly(Op) = b.flag_onlys_buf[0..b.flag_onlys_len].*;
        const final_flaggeds: [b.flaggeds_len]CompactFlagged(Op) = b.flaggeds_buf[0..b.flaggeds_len].*;

        return .{
            .rules = &final_rules,
            .filters = &final_filters,
            .nodes = &final_nodes,
            .pat_args = &final_args,
            .type_masks = &final_type_masks,
            .rmw_masks = &final_rmw_masks,
            .fits = &final_fits,
            .fit_sets = &final_fit_sets,
            .regs = &final_regs,
            .imms = &final_imms,
            .extras = &final_extras,
            .zero_reads = &final_zero_reads,
            .leaves = &final_leaves,
            .flag_onlys = &final_flag_onlys,
            .flaggeds = &final_flaggeds,
            .ops_mask = ops_mask,
            .max_regs = max_r,
            .max_imms = max_i,
        };
    }
}

pub fn compileOverlay(comptime T: type, comptime rules: []const Rule(T.Op)) RuleSet(T.Op) {
    comptime {
        const ordered = compileOrdered(T, rules, false);
        return buildRuleSet(T, rules, ordered);
    }
}

pub fn compileTable(comptime T: type, comptime rules: []const Rule(T.Op)) Table(T.Op) {
    comptime {
        @setEvalBranchQuota(30_000_000);
        const ordered = compileOrdered(T, rules, true);
        const set = buildRuleSet(T, rules, ordered);
        const op_count = low.Op.core_count;

        var count: [op_count * type_buckets]u16 = @splat(0);
        var masks: [rules.len]u32 = undefined;
        for (ordered.order, &masks) |orig_idx, *mask| {
            const n = rules[orig_idx].match.node;
            mask.* = bucketMask(n);
            const o = @backingInt(n.op);
            var rest = mask.*;
            while (rest != 0) : (rest &= rest - 1) count[o * type_buckets + @ctz(rest)] += 1;
        }
        var dispatch_offsets: [op_count * type_buckets + 1]u16 = undefined;
        var total: u16 = 0;
        for (count, 0..) |n, idx| {
            dispatch_offsets[idx] = total;
            total += n;
        }
        dispatch_offsets[op_count * type_buckets] = total;

        var flat: [total]u16 = undefined;
        var cursor: [op_count * type_buckets]u16 = dispatch_offsets[0 .. op_count * type_buckets].*;
        for (ordered.order, masks, 0..) |orig_idx, mask, k| {
            const o = @backingInt(rules[orig_idx].match.node.op);
            var rest = mask;
            while (rest != 0) : (rest &= rest - 1) {
                const bucket = o * type_buckets + @ctz(rest);
                flat[cursor[bucket]] = @intCast(k);
                cursor[bucket] += 1;
            }
        }
        const final_dispatch = flat;

        var p_count: [op_count]u16 = @splat(0);
        for (ordered.order) |orig_idx| {
            if (rules[orig_idx].partner) |p| p_count[@backingInt(p.node.op)] += 1;
        }
        var partnered_offsets: [op_count + 1]u16 = undefined;
        var p_total: u16 = 0;
        for (p_count, 0..) |n, idx| {
            partnered_offsets[idx] = p_total;
            p_total += n;
        }
        partnered_offsets[op_count] = p_total;
        var p_flat: [p_total]u16 = undefined;
        var p_cursor: [op_count]u16 = partnered_offsets[0..op_count].*;
        for (ordered.order, 0..) |orig_idx, k| {
            if (rules[orig_idx].partner) |p| {
                const o = @backingInt(p.node.op);
                p_flat[p_cursor[o]] = @intCast(k);
                p_cursor[o] += 1;
            }
        }
        const final_partnered = p_flat;

        return .{
            .set = set,
            .dispatch_offsets = dispatch_offsets,
            .dispatch_rules = &final_dispatch,
            .partnered_offsets = partnered_offsets,
            .partnered_rules = &final_partnered,
        };
    }
}

fn sortByOp(ops: []const u16, keys: []const u64, sorted: []u64) void {
    var start: [low.Op.core_count + 1]u32 = @splat(0);
    for (ops) |op| start[op + 1] += 1;
    for (1..start.len) |o| start[o] += start[o - 1];
    var cursor = start;
    for (ops, keys) |op, key| {
        sorted[cursor[op]] = key;
        cursor[op] += 1;
    }
    var scratch: [keys.len]u64 = undefined;
    for (start[0 .. start.len - 1], start[1..]) |lo, hi| if (hi - lo > 1) sortKeys(sorted[lo..hi], scratch[lo..hi]);
}

fn sortKeys(keys: []u64, scratch: []u64) void {
    var from = keys;
    var to = scratch;
    var width: usize = 1;
    while (width < keys.len) : (width *= 2) {
        var lo: usize = 0;
        while (lo < keys.len) : (lo += 2 * width) {
            const mid: usize = @min(lo + width, keys.len);
            const hi: usize = @min(lo + 2 * width, keys.len);
            var i: usize = lo;
            var j: usize = mid;
            for (to[lo..hi]) |*out| {
                if (j == hi or (i < mid and from[i] < from[j])) {
                    out.* = from[i];
                    i += 1;
                } else {
                    out.* = from[j];
                    j += 1;
                }
            }
        }
        const done = to;
        to = from;
        from = done;
    }
    if (from.ptr != keys.ptr) @memcpy(keys, from);
}

fn rank(match: Pat, count: u32, fit_bits: u32) u64 {
    const op: u16 = @backingInt(match.node.op);
    const nodes_first: u16 = ~@as(u16, @intCast(count));
    const bits: u16 = @intCast(fit_bits);
    const repeated_first: u15 = ~@as(u15, @intCast(Operands.of(match).repeated()));
    const undefined_last: u1 = @intFromBool(!asksDefined(match));
    return @as(u64, op) << 48 | @as(u64, nodes_first) << 32 | @as(u64, bits) << 16 | @as(u64, repeated_first) << 1 | undefined_last;
}

fn asksDefined(pat: Pat) bool {
    return pat == .node and pat.node.defined != null;
}

fn weak(o: low.op.Ordering) bool {
    return o == .plain or o == .relaxed;
}

fn join(x: low.op.Ordering, y: low.op.Ordering) low.op.Ordering {
    if (weak(y) or x == y) return x;
    if (weak(x)) return y;
    if (x == .seq_cst or y == .seq_cst) return .seq_cst;
    return .acq_rel;
}

fn orderedMask(f: *const Function, v: Value, mask: u8) bool {
    return switch (f.op(v)) {
        .load, .store => (mask & (@as(u8, 1) << @backingInt(f.memFlags(v).ordering))) != 0,
        .atomic_rmw => (mask & (@as(u8, 1) << @backingInt(@as(low.op.RmwFlags, @bitCast(f.aux(v))).ordering))) != 0,
        .cmpxchg => blk: {
            const flags: low.op.CasFlags = @bitCast(f.aux(v));
            break :blk (mask & (@as(u8, 1) << @backingInt(join(flags.success, flags.failure)))) != 0;
        },
        .fence => (mask & (@as(u8, 1) << @as(u3, @intCast(f.aux(v))))) != 0,
        else => true,
    };
}

pub fn hooked(o: low.Op) bool {
    return switch (o) {
        .param, .br, .ret, .call, .call_indirect, .tail_call, .tail_call_indirect, .proj => true,
        else => false,
    };
}

fn judgedByOperand(op: low.Op) bool {
    return switch (op.family()) {
        .icmp, .fcmp, .overflow, .store, .reduce, .bitmask => true,
        else => op == .sitofp or op == .uitofp,
    };
}

fn kindsOf(n: Pat.Node) low.legal.Rmws {
    const kinds = n.rmw orelse return std.math.maxInt(low.legal.Rmws);
    return low.legal.rmws(kinds);
}

fn condsOf(n: Pat.Node, fits: []const Bound) low.legal.Conds {
    var out: low.legal.Conds = std.math.maxInt(low.legal.Conds);
    const capture = n.value orelse return out;
    for (fits) |bound| {
        if (bound.capture != capture) continue;
        var admitted: low.legal.Conds = 0;
        for (0..@bitSizeOf(low.legal.Conds)) |c| {
            if (bound.fit.holds(@intCast(c))) admitted |= @as(low.legal.Conds, 1) << @intCast(c);
        }
        out &= admitted;
    }
    return out;
}

pub fn covers(comptime T: type, rules: []const Rule(T.Op), want: Covers) bool {
    {
        var kinds: low.legal.Rmws = 0;
        var conditions: low.legal.Conds = 0;
        var linkages: u2 = 0;
        for (rules) |r| {
            if (r.partner != null or !plainArgs(r.match)) continue;
            const n = r.match.node;
            if (n.op != want.op) continue;
            const typed = if (want.ty) |t| blk: {
                if (judgedByOperand(n.op)) {
                    const types = n.of orelse break :blk true;
                    break :blk std.mem.indexOfScalar(low.Type, types, t) != null;
                }
                if (n.among) |types| if (std.mem.indexOfScalar(low.Type, types, t) == null) break :blk false;
                break :blk n.ty == null or n.ty.? == t;
            } else true;
            if (!typed) continue;
            if (want.conds != 0) {
                conditions |= condsOf(n, r.fits);
                if (want.conds & ~conditions == 0) return true;
                continue;
            }
            if (n.defined) |defined| {
                linkages |= if (defined) 1 else 2;
                if (linkages == 3) return true;
                continue;
            }
            if (n.op != .atomic_rmw) return true;
            kinds |= kindsOf(n);
        }
        return want.op == .atomic_rmw and want.rmw & ~kinds == 0;
    }
}

pub fn requireCoverage(comptime T: type, comptime rules: []const Rule(T.Op), comptime wanted: []const Covers) void {
    comptime {
        @setEvalBranchQuota(10_000_000);
        for (wanted) |want| {
            if (!covers(T, rules, want)) {
                @compileError("no rule with plain operands covers " ++ @tagName(want.op) ++ if (want.ty) |t| " at " ++ @tagName(t) else "");
            }
        }
    }
}

pub fn uncovered(comptime T: type, comptime rules: []const Rule(T.Op), comptime row: low.legal.Target) []const Covers {
    comptime {
        @setEvalBranchQuota(10_000_000);
        var out: []const Covers = &.{};
        for (low.legal.pairs(row)) |pair| {
            if (hooked(pair.op)) continue;
            const conds: low.legal.Conds = if (!pair.ty.isVector()) 0 else switch (pair.op) {
                .icmp => row.lane_icmp,
                .fcmp => row.lane_fcmp,
                .reduce => row.lane_reduce & if (pair.ty.element().isFloat())
                    low.legal.conds(&[_]low.op.ReduceKind{ .add, .mul, .fmin, .fmax })
                else
                    low.legal.conds(&[_]low.op.ReduceKind{ .add, .mul, .smin, .smax, .umin, .umax, .@"and", .@"or", .xor }),
                else => 0,
            };
            const want: Covers = .{ .op = pair.op, .ty = pair.ty, .rmw = if (pair.op == .atomic_rmw) row.rmw else 0, .conds = conds };
            if (!covers(T, rules, want)) out = out ++ &[_]Covers{want};
        }
        return out;
    }
}

const Captures = struct {
    values: [max_captures]Value = @splat(low.none),
    constants: [max_captures]i64 = @splat(0),
    constant_seen: [max_captures]bool = @splat(false),
    root: Value = low.none,
    partner: Value = low.none,
};

const State = enum(u8) { pending, root, covered, dead, special };

const Special = union(enum) {
    none,
    branch3: struct {
        lhs: Value,
        threshold: i32,
        gt: low.function.Edge,
        eq: low.function.Edge,
        lt: low.function.Edge,
    },
    mem_rmw: struct {
        base: Value,
        disp: i32,
        delta: i32,
        is_sub: bool,
        locked: bool,
    },
    cmp_sp_mem: struct {
        base: Value,
        disp: i32,
        cond: low.op.IntCond,
    },
    pinned_cmp_sp: struct {
        disp: i32,
        cond: low.op.IntCond,
    },
    pinned_load: struct {
        size: u8,
        disp: i32,
    },
    const_div_rem: struct {
        op: low.Op,
        ty: low.Type,
        lhs: Value,
        divisor: i64,
    },
    copy_val: Value,
    jump_table,
};

const type_buckets = 17;

fn typeBucket(t: low.Type) usize {
    const v = @backingInt(t);
    return if (v < type_buckets - 1) v else type_buckets - 1;
}

fn bucketMask(n: Pat.Node) u32 {
    const keyed: ?[]const low.Type = if (judgedByOperand(n.op)) n.of else if (n.ty) |*t| t[0..1] else n.among;
    const types = keyed orelse return (1 << type_buckets) - 1;
    var mask: u32 = 0;
    for (types) |t| mask |= @as(u32, 1) << @intCast(typeBucket(t));
    return mask;
}

const RootFilterFlags = packed struct(u8) {
    has_ty: bool = false,
    sign: u2 = 0,
    commutes_root: bool = false,
    grand_either0: bool = false,
    grand_either1: bool = false,
    pad: u2 = 0,
};

const RootFilter = struct {
    ty: u8 = 0,
    width: u8 = 0,
    arg0_op: u8 = op_any,
    arg1_op: u8 = op_any,
    grand: [2][2]u8 = @splat(@splat(op_any)),
    flags: RootFilterFlags = .{},
};

fn argOpTag(pat: Pat) u8 {
    return switch (pat) {
        .any, .non_iconst => op_any,
        .konst => @intCast(@backingInt(low.Op.iconst)),
        .slot => @intCast(@backingInt(low.Op.slot_addr)),
        .node => |n| @intCast(@backingInt(n.op)),
    };
}

fn rootFilter(n: Pat.Node) RootFilter {
    var out: RootFilter = .{
        .ty = if (n.ty) |t| @backingInt(t) else 0,
        .width = n.width orelse 0,
        .arg0_op = if (n.args.len >= 1) argOpTag(n.args[0]) else op_any,
        .arg1_op = if (n.args.len >= 2) argOpTag(n.args[1]) else op_any,
        .flags = .{
            .has_ty = n.ty != null,
            .sign = encodeOptBool(n.sign),
            .commutes_root = n.args.len == 2 and commutes(n.op),
        },
    };
    for (n.args[0..@min(n.args.len, 2)], 0..) |arg, a| if (arg == .node) {
        const child = arg.node;
        for (child.args[0..@min(child.args.len, 2)], 0..) |grand, g| out.grand[a][g] = argOpTag(grand);
        const either = child.args.len == 2 and commutes(child.op);
        if (a == 0) out.flags.grand_either0 = either else out.flags.grand_either1 = either;
    };
    return out;
}

fn grandchildrenFit(rf: *const RootFilter, grand: *const [2][2]u8) bool {
    const either = [2]bool{ rf.flags.grand_either0, rf.flags.grand_either1 };
    for (rf.grand, grand, either) |wanted, seen, commutes_child| for (wanted, 0..) |op, g| {
        if (op == op_any) continue;
        if (commutes_child) {
            if (seen[0] != op and seen[1] != op) return false;
        } else if (seen[g] != op) return false;
    };
    return true;
}

fn filterMatches(rf: *const RootFilter, i_ty: low.Type, i_width: u8, i_sign: bool, arg0_op: u8, arg1_op: u8, grand: *const [2][2]u8) bool {
    if (rf.flags.has_ty and @backingInt(i_ty) != rf.ty) return false;
    if (rf.width != 0 and i_width != rf.width) return false;
    if (rf.flags.sign != 0 and i_sign != (rf.flags.sign == 2)) return false;
    if (rf.flags.commutes_root) {
        if (rf.arg0_op != op_any and arg0_op != rf.arg0_op and arg1_op != rf.arg0_op) return false;
        if (rf.arg1_op != op_any and arg0_op != rf.arg1_op and arg1_op != rf.arg1_op) return false;
    } else {
        if (rf.arg0_op != op_any and arg0_op != rf.arg0_op) return false;
        if (rf.arg1_op != op_any and arg1_op != rf.arg1_op) return false;
        if (!grandchildrenFit(rf, grand)) return false;
    }
    return true;
}

pub fn Selector(comptime T: type, comptime rules: []const Rule(T.Op)) type {
    const compiled_table = compileTable(T, rules);
    const CoreEngine = Engine(T);
    return struct {
        pub const rule_count = rules.len;

        pub fn names() [rules.len][]const u8 {
            comptime {
                @setEvalBranchQuota(20_000_000);
                const ordered = compileOrdered(T, rules, true);
                var out: [rules.len][]const u8 = undefined;
                for (ordered.order, &out) |orig_idx, *dst| dst.* = rules[orig_idx].name;
                return out;
            }
        }

        pub fn run(gpa: Allocator, m: *const low.Module, f: *const Function, target: *const mcfg.Target, refusal: *?Refusal) Error!mcfg.Function {
            return CoreEngine.run(gpa, m, f, target, &compiled_table, null, {}, refusal);
        }
    };
}

pub fn Engine(comptime T: type) type {
    const Config = if (@hasDecl(T, "Config")) T.Config else void;
    return struct {
        gpa: Allocator,
        arena: Allocator,
        m: *const low.Module,
        f: *const Function,
        table: *const Table(T.Op),
        overlay: ?*const RuleSet(T.Op),
        b: mcfg.Builder,
        uses: []u32,
        addressed: []bool,
        state: []State,
        chosen: []u16,
        captured: []u32,
        captures: std.ArrayList(Captures) = .empty,
        block_of: []u32,
        writes_before: []u32,
        vregs: []VReg,
        flag_of: Value = low.none,
        flag_block: BlockId = 0,
        flag_cond: i64 = 0,
        zero_of: Value = low.none,
        zero_block: BlockId = 0,
        offsets: []u32,
        unread: []bool,
        pred_count: []u32,
        sole_pred: []u32,
        special: []Special,
        elided_block: []bool,
        mcfg_block: []BlockId,
        zero_ext32: []bool,
        pinned_op: ?low.Op = null,
        sp_op: ?low.Op = null,
        tls_load_op: ?low.Op = null,
        tls_inc_op: ?low.Op = null,
        objects: u32 = 0,
        frame_independent: ?bool = null,
        binding: T.State,
        refusal: *?Refusal,

        const Self = @This();

        fn classOf(self: *const Self, ty: low.Type) ?u8 {
            return if (comptime @hasDecl(T, "classFor")) T.classFor(&self.binding, ty) else T.class(ty);
        }

        fn ruleAt(self: *const Self, k: u16) struct { set: *const RuleSet(T.Op), rule: *const CompactRule(T.Op) } {
            if ((k & overlay_flag) != 0) {
                const ov = self.overlay.?;
                return .{ .set = ov, .rule = &ov.rules[k & ~overlay_flag] };
            }
            return .{ .set = &self.table.set, .rule = &self.table.set.rules[k] };
        }

        const Trial = struct {
            caps: Captures = undefined,
            folded: [16]Value = undefined,
            const_splats: u16 = 0,
            count: u8 = 0,

            inline fn init() Trial {
                var t: Trial = undefined;
                t.count = 0;
                t.const_splats = 0;
                t.caps.values = @splat(low.none);
                t.caps.constant_seen = @splat(false);
                t.caps.root = low.none;
                t.caps.partner = low.none;
                return t;
            }

            fn capture(self: *Trial, k: u16, v: Value) bool {
                if (self.caps.values[k] != low.none) return self.caps.values[k] == v;
                self.caps.values[k] = v;
                return true;
            }

            fn fold(self: *Trial, v: Value) bool {
                if (self.count == self.folded.len) return false;
                self.folded[self.count] = v;
                self.count += 1;
                return true;
            }

            fn foldConstSplat(self: *Trial, v: Value) bool {
                if (self.count == self.folded.len) return false;
                self.const_splats |= @as(u16, 1) << @intCast(self.count);
                self.folded[self.count] = v;
                self.count += 1;
                return true;
            }
        };

        fn refuse(self: *Self, i: Value, reason: Reason) Error {
            self.refusal.* = .{ .inst = i, .op = self.f.op(i), .name = self.m.opName(self.f.op(i)), .reason = reason };
            return error.Unsupported;
        }

        fn width(self: *const Self, i: Value) u8 {
            const f = self.f;
            return switch (f.op(i)) {
                .load => if (f.b(i) == 0) f.ty(i).bytes() else @as(low.Type, @fromBackingInt(@as(u8, @intCast(f.b(i))))).bytes(),
                .store => if (f.ty(i) == .none) f.ty(f.a(i)).bytes() else f.ty(i).bytes(),
                else => 0,
            };
        }

        fn packShuffleMask128(f: *const Function, v: Value) ?i64 {
            const dst = f.ty(v);
            const elem_bytes = dst.element().bytes();
            const n = dst.lanes();
            var bytes: [16]u8 = undefined;
            for (0..n) |k| {
                const lane = f.shuffleLane(v, @intCast(k));
                if (lane >= n) return null;
                for (0..elem_bytes) |b| {
                    bytes[k * elem_bytes + b] = lane * elem_bytes + @as(u8, @intCast(b));
                }
            }
            var out: u64 = 0;
            for (0..8) |k| {
                const packed_byte: u8 = bytes[2 * k] | (bytes[2 * k + 1] << 4);
                out |= @as(u64, packed_byte) << @intCast(k * 8);
            }
            return @bitCast(out);
        }

        fn packShuffleLanes(f: *const Function, v: Value) ?i64 {
            const dst = f.ty(v);
            const n = dst.lanes();
            if (n > 16) return null;
            var out: u64 = 0;
            for (0..n) |k| {
                const lane = f.shuffleLane(v, @intCast(k));
                if (lane >= n) return null;
                out |= @as(u64, lane) << @intCast(4 * k);
            }
            return @bitCast(out);
        }

        fn constant(f: *const Function, v: Value) i64 {
            return switch (f.ty(v)) {
                .i64, .ptr => f.iconstSigned(v),
                .i32 => @as(i32, @bitCast(@as(u32, @truncate(f.iconstValue(v))))),
                else => @bitCast(f.iconstValue(v)),
            };
        }

        fn undisturbed(self: *const Self, from: Value, to: Value) bool {
            return from >= to or self.undisturbedFrom(from + 1, to);
        }

        fn usedBetween(self: *const Self, v: Value, to: Value) bool {
            const f = self.f;
            var i = v + 1;
            while (i < to) : (i += 1) {
                if (self.state[i] == .dead) continue;
                const o = f.op(i);
                if (o.isTerminator()) return true;
                for (0..f.operandCount(i)) |k| if (f.operand(i, @intCast(k)) == v) return true;
            }
            return false;
        }

        fn pair(self: *Self, k: u16, trial: *Trial, earlier: Value, later: Value) Error!bool {
            if (!self.usedBetween(earlier, later)) {
                self.state[earlier] = .covered;
                try self.commit(later, k, trial);
                return true;
            }
            if (!self.available(trial, earlier)) return false;
            self.state[later] = .covered;
            try self.commit(earlier, k, trial);
            return true;
        }

        fn available(self: *const Self, trial: *const Trial, at: Value) bool {
            for (trial.caps.values) |v| {
                if (v == low.none) continue;
                if (self.block_of[v] == self.block_of[at] and v >= at) return false;
            }
            return true;
        }

        fn matchesPat(self: *const Self, set: *const RuleSet(T.Op), pat_code: u16, fit_set: *const [max_captures]u16, v: Value, root: Value, trial: *Trial) bool {
            const f = self.f;
            if (pat_code < max_captures) return trial.capture(pat_code, v);
            if (pat_code < 2 * max_captures) {
                const k = pat_code - max_captures;
                if (f.op(v) != .iconst) return false;
                const value = constant(f, v);
                if (!set.fits[fit_set[k]].holds(value)) return false;
                if (trial.caps.constant_seen[k] and trial.caps.constants[k] != value) return false;
                trial.caps.constants[k] = value;
                trial.caps.constant_seen[k] = true;
                return trial.fold(v);
            }
            if (pat_code < 3 * max_captures) {
                const k = pat_code - 2 * max_captures;
                if (f.op(v) != .slot_addr) return false;
                trial.caps.constants[k] = self.offsets[f.a(v)];
                return trial.fold(v);
            }
            if (pat_code < 4 * max_captures) return f.op(v) != .iconst and trial.capture(pat_code - 3 * max_captures, v);
            const node_idx = pat_code - 4 * max_captures;
            return self.matchesNode(set, &set.nodes[node_idx], fit_set, false, v, root, trial);
        }

        fn matchesNode(self: *const Self, set: *const RuleSet(T.Op), n: *const CompactNode, fit_set: *const [max_captures]u16, comptime is_root: bool, v: Value, root: Value, trial: *Trial) bool {
            const f = self.f;
            const op: low.Op = @fromBackingInt(n.op);
            if (f.op(v) != op) return false;
            if (n.flags.has_ty and @backingInt(f.ty(v)) != n.ty) return false;
            if (n.among_idx != 0 and !typeMaskHas(&set.type_masks[n.among_idx - 1], f.ty(v))) return false;
            if (n.width != 0 and self.width(v) != n.width) return false;
            if (n.flags.sign != 0 and f.memFlags(v).sign != (n.flags.sign == 2)) return false;
            if (n.flags.guarded != 0 and f.isGuarded(v) != (n.flags.guarded == 2)) return false;
            if (n.flags.defined != 0 and (self.m.symbol(f.a(v)).linkage != .import) != (n.flags.defined == 2)) return false;
            if (!orderedMask(f, v, n.orders)) return false;
            if (n.flags.has_rmw) {
                const flags: low.op.RmwFlags = @bitCast(f.aux(v));
                if ((set.rmw_masks[n.rmw_idx] & (@as(u16, 1) << @backingInt(flags.rmw))) == 0) return false;
            }
            if (n.of_idx != 0 and !typeMaskHas(&set.type_masks[n.of_idx - 1], f.ty(f.operand(v, 0)))) return false;
            const args = set.pat_args[n.args_start..][0..n.flags.args_len];
            if (!is_root) {
                if (op == .splat and args.len == 1 and isKonstPat(args[0])) {
                    if (f.operandCount(v) != 1) return false;
                    const child = f.operand(v, 0);
                    if (f.op(child) != .iconst) return false;
                    const k = args[0] - max_captures;
                    const value = constant(f, child);
                    if (!set.fits[fit_set[k]].holds(value)) return false;
                    if (trial.caps.constant_seen[k] and trial.caps.constants[k] != value) return false;
                    trial.caps.constants[k] = value;
                    trial.caps.constant_seen[k] = true;
                    return trial.foldConstSplat(v);
                }
                const multi_ok = switch (op) {
                    .ptr_add => true,
                    .shl => args.len == 2 and isKonstPat(args[1]) and self.addressed[v],
                    .splat => f.op(f.a(v)) == .trunc and f.op(f.a(f.a(v))) == .iconst,
                    .trunc => args.len == 1 and isKonstPat(args[0]),
                    else => false,
                };
                if ((!multi_ok and self.uses[v] != 1) or (multi_ok and self.uses[v] == 0) or self.block_of[v] != self.block_of[root] or self.state[v] != .pending) return false;
                switch (op.effect()) {
                    .pure => {},
                    .reads => if (!self.undisturbed(v, root)) return false,
                    else => return false,
                }
                if (!trial.fold(v)) return false;
            }
            if (n.flags.value_cap != no_cap) {
                const c = n.flags.value_cap;
                switch (op) {
                    .icmp => {
                        const cond: i64 = @backingInt(f.intCond(v));
                        if (!set.fits[fit_set[c]].holds(cond)) return false;
                        trial.caps.constants[c] = cond;
                    },
                    .fcmp => {
                        const cond: i64 = @backingInt(f.floatCond(v));
                        if (!set.fits[fit_set[c]].holds(cond)) return false;
                        trial.caps.constants[c] = cond;
                    },
                    .fconst => {
                        const bits: i64 = @bitCast(f.fconstBits(v));
                        if (!set.fits[fit_set[c]].holds(bits)) return false;
                        trial.caps.constants[c] = bits;
                    },
                    .iconst => {
                        const value = constant(f, v);
                        if (!set.fits[fit_set[c]].holds(value)) return false;
                        trial.caps.constants[c] = value;
                    },
                    .slot_addr => trial.caps.constants[c] = self.offsets[f.a(v)],
                    .symbol_addr, .tls_addr => trial.caps.constants[c] = f.a(v),
                    .extract, .insert => {
                        const lane: i64 = f.aux(v);
                        if (!set.fits[fit_set[c]].holds(lane)) return false;
                        trial.caps.constants[c] = lane;
                    },
                    .shuffle => {
                        const vs = f.operandList(v);
                        const src = f.ty(vs[0]);
                        const dst = f.ty(v);
                        const val: i64 = if (low.legal.isBlend(f, v)) |bits|
                            @bitCast(bits)
                        else if (src == dst and dst.bytes() == 16)
                            packShuffleMask128(f, v) orelse return false
                        else if (src == dst and dst.bytes() > 16)
                            packShuffleLanes(f, v) orelse return false
                        else
                            low.legal.isQuarterSlice(f, v) orelse return false;
                        if (!set.fits[fit_set[c]].holds(val)) return false;
                        trial.caps.constants[c] = val;
                    },
                    .prefetch => {
                        const flags: i64 = f.aux(v);
                        if (!set.fits[fit_set[c]].holds(flags)) return false;
                        trial.caps.constants[c] = flags;
                    },
                    .reduce => {
                        const kind: i64 = @backingInt(f.reduceKind(v));
                        if (!set.fits[fit_set[c]].holds(kind)) return false;
                        trial.caps.constants[c] = kind;
                    },
                    else => unreachable,
                }
            }
            if (args.len == 0) return true;
            if (f.operandCount(v) != args.len) return false;
            const saved = trial.*;
            var ok = true;
            for (args, 0..) |arg, k| {
                if (ok) ok = self.matchesPat(set, arg, fit_set, f.operand(v, @intCast(k)), root, trial);
            }
            if (ok) return true;
            if (args.len == 2 and commutes(op)) {
                trial.* = saved;
                return self.matchesPat(set, args[0], fit_set, f.operand(v, 1), root, trial) and
                    self.matchesPat(set, args[1], fit_set, f.operand(v, 0), root, trial);
            }
            return false;
        }

        fn commit(self: *Self, at: Value, k: u16, trial: *const Trial) Error!void {
            if (self.state[at] == .covered) self.state[at] = .pending;
            for (trial.folded[0..trial.count], 0..) |v, idx| {
                self.uses[v] -= 1;
                if (self.uses[v] == 0) {
                    const prev = self.state[v];
                    self.state[v] = if (self.f.op(v) == .iconst or self.f.op(v) == .slot_addr) .dead else .covered;
                    if (prev == .pending and (trial.const_splats & (@as(u16, 1) << @intCast(idx))) != 0) {
                        const child = self.f.operand(v, 0);
                        self.uses[child] -= 1;
                        if (self.uses[child] == 0) self.state[child] = .dead;
                    }
                } else if (self.f.op(v) != .iconst and self.f.op(v) != .slot_addr and (trial.const_splats & (@as(u16, 1) << @intCast(idx))) == 0) {
                    for (0..self.f.operandCount(v)) |op_k| {
                        self.uses[self.f.operand(v, @intCast(op_k))] += 1;
                    }
                }
            }
            self.state[at] = .root;
            self.chosen[at] = k;
            self.captured[at] = @intCast(self.captures.items.len);
            try self.captures.append(self.arena, trial.caps);
        }

        fn attemptFrom(self: *Self, set: *const RuleSet(T.Op), idx: u16, chosen_code: u16, i: Value) Error!bool {
            const r = &set.rules[idx];
            const fit_set = &set.fit_sets[r.fit_set];
            if (r.extra != none_u16) {
                const partner_idx = set.extras[r.extra].partner_node;
                if (partner_idx != none_u16) {
                    const second = &set.nodes[partner_idx];
                    const second_op: low.Op = @fromBackingInt(second.op);
                    const first = self.f.block(self.block_of[i]).first;
                    var other = i;
                    var scanned: u32 = 0;
                    while (other > first and scanned < partner_window) : (scanned += 1) {
                        other -= 1;
                        if (self.state[other] != .pending or self.f.op(other) != second_op) continue;
                        var trial: Trial = .init();
                        if (!self.matchesNode(set, &set.nodes[r.match_node], fit_set, true, i, i, &trial)) return false;
                        if (!self.matchesNode(set, second, fit_set, true, other, other, &trial)) continue;
                        trial.caps.root = i;
                        trial.caps.partner = other;
                        if (try self.pair(chosen_code, &trial, other, i)) return true;
                    }
                    return false;
                }
            }
            var trial: Trial = .init();
            if (!self.matchesNode(set, &set.nodes[r.match_node], fit_set, true, i, i, &trial)) return false;
            trial.caps.root = i;
            try self.commit(i, chosen_code, &trial);
            return true;
        }

        fn attemptSwapped(self: *Self, k: u16, i: Value) Error!bool {
            const set = &self.table.set;
            const r = &set.rules[k];
            if (r.extra == none_u16) return false;
            const partner_idx = set.extras[r.extra].partner_node;
            if (partner_idx == none_u16) return false;
            const second = &set.nodes[partner_idx];
            if (self.f.op(i) != @as(low.Op, @fromBackingInt(second.op))) return false;
            const match_node = &set.nodes[r.match_node];
            const match_op: low.Op = @fromBackingInt(match_node.op);
            const fit_set = &set.fit_sets[r.fit_set];
            const first = self.f.block(self.block_of[i]).first;
            var other = i;
            var scanned: u32 = 0;
            while (other > first and scanned < partner_window) : (scanned += 1) {
                other -= 1;
                if (self.state[other] != .pending or self.f.op(other) != match_op) continue;
                var trial: Trial = .init();
                if (!self.matchesNode(set, match_node, fit_set, true, other, other, &trial)) continue;
                if (!self.matchesNode(set, second, fit_set, true, i, i, &trial)) return false;
                trial.caps.root = other;
                trial.caps.partner = i;
                if (try self.pair(k, &trial, other, i)) return true;
            }
            return false;
        }

        inline fn isPinned(self: *const Self, v: Value) bool {
            return if (self.pinned_op) |p| self.f.op(v) == p else false;
        }

        fn tryPinnedLoad(self: *Self, i: Value) bool {
            if (comptime !@hasDecl(T, "pinnedLoad")) return false;
            const f = self.f;
            const cur_block = self.block_of[i];
            const ty = f.ty(i);
            switch (ty) {
                .i1, .i8, .i16, .i32, .i64, .ptr => {},
                else => return false,
            }
            const flags = f.memFlags(i);
            if (flags.sign or (flags.ordering != .plain and flags.ordering != .relaxed)) return false;
            const sz = self.width(i);
            if (sz != 1 and sz != 2 and sz != 4 and sz != 8) return false;
            const addr = f.a(i);
            var base_v = addr;
            var disp: i32 = 0;
            var folded_ptr: Value = low.none;
            var folded_off: Value = low.none;
            if (!self.isPinned(addr)) {
                if (f.op(addr) != .ptr_add or self.uses[addr] != 1 or self.block_of[addr] != cur_block or self.state[addr] != .pending) return false;
                const b = f.operand(addr, 0);
                const off = f.operand(addr, 1);
                if (!self.isPinned(b) or f.op(off) != .iconst) return false;
                disp = std.math.cast(i32, constant(f, off)) orelse return false;
                base_v = b;
                folded_ptr = addr;
                folded_off = off;
            }
            if (comptime @hasDecl(T, "pinnedLoadFits")) {
                if (!T.pinnedLoadFits(sz, disp)) return false;
            }
            if (folded_ptr != low.none) {
                self.state[folded_ptr] = .covered;
                self.uses[folded_off] -= 1;
                if (self.uses[folded_off] == 0) self.state[folded_off] = .dead;
            }
            self.uses[base_v] -= 1;
            if (self.uses[base_v] == 0) self.state[base_v] = .dead;
            self.special[i] = .{ .pinned_load = .{ .size = sz, .disp = disp } };
            self.state[i] = .special;
            return true;
        }

        fn undisturbedFrom(self: *const Self, from: Value, to: Value) bool {
            return from >= to or self.writes_before[to] == self.writes_before[from];
        }

        fn unwrapPtr(f: *const Function, v: Value) Value {
            var cur = v;
            while (f.op(cur) == .int_to_ptr) cur = f.a(cur);
            return cur;
        }

        fn sameAddress(f: *const Function, a: Value, b: Value) bool {
            const ua = unwrapPtr(f, a);
            const ub = unwrapPtr(f, b);
            if (ua == ub) return true;
            if (f.op(ua) == .ptr_add and f.op(ub) == .ptr_add) {
                const da = f.operand(ua, 1);
                const db = f.operand(ub, 1);
                if (f.op(da) == .iconst and f.op(db) == .iconst and constant(f, da) == constant(f, db)) {
                    return sameAddress(f, f.operand(ua, 0), f.operand(ub, 0));
                }
            }
            return false;
        }

        fn foldDisplaced(self: *Self, addr: Value, cur_block: BlockId) struct { base: Value, disp: i32 } {
            const f = self.f;
            if (f.op(addr) == .ptr_add and self.uses[addr] == 1 and self.block_of[addr] == cur_block and self.state[addr] == .pending) {
                const off = f.operand(addr, 1);
                if (f.op(off) == .iconst) {
                    if (std.math.cast(i32, constant(f, off))) |disp| {
                        self.state[addr] = .covered;
                        self.uses[off] -= 1;
                        if (self.uses[off] == 0) self.state[off] = .dead;
                        return .{ .base = f.operand(addr, 0), .disp = disp };
                    }
                }
            }
            return .{ .base = addr, .disp = 0 };
        }

        fn tryBranch3(self: *Self, i: Value) bool {
            if (comptime !@hasDecl(T, "branch3")) return false;
            const f = self.f;
            const cur_block = self.block_of[i];
            const cond = f.a(i);
            if (f.op(cond) != .icmp or f.intCond(cond) != .sgt) return false;
            if (self.uses[cond] != 1 or self.block_of[cond] != cur_block or self.state[cond] != .pending) return false;
            const lhs = f.operand(cond, 0);
            const k1 = f.operand(cond, 1);
            if (f.ty(lhs) != .i32 or f.op(k1) != .iconst) return false;
            const threshold = std.math.cast(i32, constant(f, k1)) orelse return false;
            const gt_edge = f.succ(i, 0);
            const mid_edge = f.succ(i, 1);
            if (mid_edge.args.len != 0) return false;
            const mid = mid_edge.block;
            if (mid == cur_block or mid == gt_edge.block or self.pred_count[mid] != 1) return false;
            const mid_blk = f.block(mid);
            if (mid_blk.params != 0) return false;
            const mid_term = mid_blk.terminator();
            if (f.op(mid_term) != .cond_br) return false;
            const eq_cond = f.a(mid_term);
            if (f.op(eq_cond) != .icmp or f.intCond(eq_cond) != .eq) return false;
            if (self.uses[eq_cond] != 1 or self.block_of[eq_cond] != mid) return false;
            if (f.operand(eq_cond, 0) != lhs) return false;
            const k2 = f.operand(eq_cond, 1);
            if (f.op(k2) != .iconst or constant(f, k2) != threshold) return false;
            for (mid_blk.first..mid_blk.end()) |j_usize| {
                const j: Value = @intCast(j_usize);
                if (j == mid_term or j == eq_cond or j == k2) continue;
                if (self.state[j] != .dead) return false;
            }
            if (self.block_of[k2] == mid and self.uses[k2] != 1) return false;
            self.elided_block[mid] = true;
            for (mid_blk.first..mid_blk.end()) |j_usize| self.state[j_usize] = .dead;
            self.uses[lhs] -= 1;
            self.state[cond] = .covered;
            self.uses[k1] -= 1;
            if (self.uses[k1] == 0) self.state[k1] = .dead;
            if (self.block_of[k2] != mid) {
                self.uses[k2] -= 1;
                if (self.uses[k2] == 0) self.state[k2] = .dead;
            }
            self.special[i] = .{ .branch3 = .{
                .lhs = lhs,
                .threshold = threshold,
                .gt = gt_edge,
                .eq = f.succ(mid_term, 0),
                .lt = f.succ(mid_term, 1),
            } };
            self.state[i] = .special;
            return true;
        }

        fn tryCmpSpMem(self: *Self, i: Value) bool {
            if (comptime !@hasDecl(T, "cmpSpMem")) return false;
            const f = self.f;
            const cur_block = self.block_of[i];
            const cond = f.a(i);
            if (f.op(cond) != .icmp or self.uses[cond] != 1 or self.block_of[cond] != cur_block or self.state[cond] != .pending) return false;
            const lhs = f.operand(cond, 0);
            const rhs = f.operand(cond, 1);
            if (f.ty(lhs) != .i64 or f.ty(rhs) != .i64) return false;
            if (f.op(lhs) != .ptr_to_int or self.uses[lhs] != 1 or self.block_of[lhs] != cur_block or self.state[lhs] != .pending) return false;
            const sp = f.a(lhs);
            if (self.sp_op == null or f.op(sp) != self.sp_op.?) return false;
            if (self.uses[sp] != 1 or self.block_of[sp] != cur_block or self.state[sp] != .pending) return false;
            if (f.op(rhs) != .load or self.width(rhs) != 8 or self.uses[rhs] != 1 or self.block_of[rhs] != cur_block or self.state[rhs] != .pending) return false;
            const ordering = f.memFlags(rhs).ordering;
            if (ordering != .plain and ordering != .relaxed) return false;
            if (!self.undisturbed(rhs, i)) return false;
            const addr = self.foldDisplaced(f.a(rhs), cur_block);
            self.state[cond] = .covered;
            self.state[lhs] = .covered;
            self.state[sp] = .dead;
            self.state[rhs] = .covered;
            if (comptime @hasDecl(T, "pinnedCmpSp")) {
                if (self.isPinned(addr.base)) {
                    self.uses[addr.base] -= 1;
                    if (self.uses[addr.base] == 0) self.state[addr.base] = .dead;
                    self.special[i] = .{ .pinned_cmp_sp = .{ .disp = addr.disp, .cond = f.intCond(cond) } };
                    self.state[i] = .special;
                    return true;
                }
            }
            self.special[i] = .{ .cmp_sp_mem = .{ .base = addr.base, .disp = addr.disp, .cond = f.intCond(cond) } };
            self.state[i] = .special;
            return true;
        }

        fn tryMemRmw(self: *Self, i: Value) bool {
            if (comptime !@hasDecl(T, "memRmw")) return false;
            const f = self.f;
            const cur_block = self.block_of[i];
            const o = f.op(i);
            if (o == .atomic_rmw) {
                if (self.uses[i] != 0 or f.ty(i) != .i32) return false;
                const flags: low.op.RmwFlags = @bitCast(f.aux(i));
                if (flags.rmw != .sub) return false;
                const rhs = f.operand(i, 1);
                if (f.op(rhs) != .iconst) return false;
                const delta = std.math.cast(i32, constant(f, rhs)) orelse return false;
                const addr = self.foldDisplaced(f.operand(i, 0), cur_block);
                self.uses[rhs] -= 1;
                if (self.uses[rhs] == 0) self.state[rhs] = .dead;
                self.special[i] = .{ .mem_rmw = .{ .base = addr.base, .disp = addr.disp, .delta = delta, .is_sub = true, .locked = true } };
                self.state[i] = .special;
                return true;
            }
            if (o != .store or self.width(i) != 4) return false;
            const ord = f.memFlags(i).ordering;
            if (ord != .plain and ord != .relaxed) return false;
            const val = f.operand(i, 0);
            const addr_s = f.operand(i, 1);
            if (f.ty(val) != .i32 or self.uses[val] != 1 or self.block_of[val] != cur_block or self.state[val] != .pending) return false;
            const vop = f.op(val);
            if (vop != .add and vop != .sub) return false;
            var rc = f.operand(val, 0);
            var k = f.operand(val, 1);
            if (vop == .add and f.op(rc) == .iconst and f.op(k) == .load) {
                const tmp = rc;
                rc = k;
                k = tmp;
            }
            if (f.op(rc) != .load or self.width(rc) != 4 or f.op(k) != .iconst) return false;
            const load_ord = f.memFlags(rc).ordering;
            if (load_ord != .plain and load_ord != .relaxed) return false;
            const delta = std.math.cast(i32, constant(f, k)) orelse return false;
            if (!sameAddress(f, f.a(rc), addr_s)) return false;
            const load_block = self.block_of[rc];
            const clean = if (load_block == cur_block)
                self.undisturbed(rc, i)
            else if (self.pred_count[cur_block] == 1 and self.sole_pred[cur_block] == load_block)
                self.undisturbed(rc, f.block(load_block).terminator()) and self.undisturbedFrom(f.block(cur_block).first, i)
            else
                false;
            if (!clean) return false;
            const addr = self.foldDisplaced(addr_s, cur_block);
            self.state[val] = .covered;
            self.uses[rc] -= 1;
            self.uses[k] -= 1;
            if (self.uses[k] == 0) self.state[k] = .dead;
            self.special[i] = .{ .mem_rmw = .{ .base = addr.base, .disp = addr.disp, .delta = delta, .is_sub = vop == .sub, .locked = false } };
            self.state[i] = .special;
            return true;
        }

        fn tryConstDivRem(self: *Self, i: Value) bool {
            if (comptime !@hasDecl(T, "constDivRem") and !@hasDecl(T, "constDivRemFor")) return false;
            const f = self.f;
            const o = f.op(i);
            const ty = f.ty(i);
            if (ty != .i32 and ty != .i64) return false;
            const lhs = f.operand(i, 0);
            const rhs = f.operand(i, 1);
            if (f.op(rhs) != .iconst) return false;
            const d = constant(f, rhs);
            switch (o) {
                .udiv, .urem => {
                    const du: u64 = if (ty == .i32) @as(u32, @truncate(@as(u64, @bitCast(d)))) else @bitCast(d);
                    if (du == 0) return false;
                },
                .sdiv, .srem => {
                    const ds: i64 = if (ty == .i32) @as(i32, @truncate(d)) else d;
                    if (ds == 0) return false;
                    if (ds == -1 and !f.isGuarded(i)) return false;
                },
                else => return false,
            }
            self.uses[rhs] -= 1;
            if (self.uses[rhs] == 0) self.state[rhs] = .dead;
            self.special[i] = .{ .const_div_rem = .{ .op = o, .ty = ty, .lhs = lhs, .divisor = d } };
            self.state[i] = .special;
            return true;
        }

        fn choose(self: *Self, i: Value) Error!void {
            const f = self.f;
            const o = f.op(i);
            if (!o.isCore()) {
                if (self.pinned_op != null and o == self.pinned_op.?) {
                    if (comptime @hasDecl(T, "pinnedRead")) return;
                    return self.refuse(i, .no_rule);
                }
                if (((self.tls_load_op != null and o == self.tls_load_op.?) or (self.tls_inc_op != null and o == self.tls_inc_op.?)) and f.operandCount(i) == 1) {
                    const off = f.operand(i, 0);
                    if (f.op(off) == .iconst) {
                        self.uses[off] -= 1;
                        if (self.uses[off] == 0) self.state[off] = .dead;
                    }
                    if (comptime @hasDecl(T, "tlsIntrinsic") or @hasDecl(T, "tlsIntrinsicFor")) return;
                }
                if (comptime @hasDecl(T, "intrinsic")) return;
                return self.refuse(i, .no_rule);
            }
            if (o == .@"switch" and @hasDecl(T, "jumpTable")) {
                self.special[i] = .jump_table;
                self.state[i] = .special;
                return;
            }
            if (o == .cond_br) {
                if (self.tryBranch3(i)) return;
                if (self.tryCmpSpMem(i)) return;
            }
            if (o == .load) {
                if (self.tryPinnedLoad(i)) return;
            }
            if (o == .store or o == .atomic_rmw) {
                if (self.tryMemRmw(i)) return;
            }
            if (o == .sdiv or o == .udiv or o == .srem or o == .urem) {
                if (self.tryConstDivRem(i)) return;
            }
            if (o == .zext and f.ty(i) == .i64 and f.ty(f.a(i)) == .i32) {
                if (comptime @hasDecl(T, "zeroExtends32") and @hasDecl(T, "emitCopy")) {
                    if (self.zero_ext32[f.a(i)]) {
                        self.special[i] = .{ .copy_val = f.a(i) };
                        self.state[i] = .special;
                        return;
                    }
                }
            }
            const o_idx = @backingInt(o);
            const p_lo = self.table.partnered_offsets[o_idx];
            const p_hi = self.table.partnered_offsets[o_idx + 1];
            for (self.table.partnered_rules[p_lo..p_hi]) |k| {
                if (try self.attemptSwapped(k, i)) return;
            }
            const i_ty = f.ty(i);
            const i_width = self.width(i);
            const i_sign = if (o == .load) f.memFlags(i).sign else false;
            const n_args = f.operandCount(i);
            const arg0_op: u8 = if (n_args >= 1) runtimeOpTag(f.op(f.operand(i, 0))) else op_other;
            const arg1_op: u8 = if (n_args >= 2) runtimeOpTag(f.op(f.operand(i, 1))) else op_other;
            var grand: [2][2]u8 = @splat(@splat(op_other));
            for (0..@min(n_args, 2)) |a| {
                const child = f.operand(i, @intCast(a));
                for (0..@min(f.operandCount(child), 2)) |g| grand[a][g] = runtimeOpTag(f.op(f.operand(child, @intCast(g))));
            }
            if (self.overlay) |ov| {
                if ((ov.ops_mask & (@as(u128, 1) << @intCast(o_idx))) != 0) {
                    for (ov.rules, ov.filters, 0..) |r, *rf, idx| {
                        if (ov.nodes[r.match_node].op != o_idx) continue;
                        if (!filterMatches(rf, i_ty, i_width, i_sign, arg0_op, arg1_op, &grand)) continue;
                        if (try self.attemptFrom(ov, @intCast(idx), overlay_flag | @as(u16, @intCast(idx)), i)) return;
                    }
                }
            }
            const bucket = typeBucket(if (judgedByOperand(o)) f.ty(f.operand(i, 0)) else i_ty);
            const slot_idx = o_idx * type_buckets + bucket;
            const d_lo = self.table.dispatch_offsets[slot_idx];
            const d_hi = self.table.dispatch_offsets[slot_idx + 1];
            const set = &self.table.set;
            for (self.table.dispatch_rules[d_lo..d_hi]) |k| {
                if (!filterMatches(&set.filters[k], i_ty, i_width, i_sign, arg0_op, arg1_op, &grand)) continue;
                if (try self.attemptFrom(set, k, k, i)) return;
            }
            return self.refuse(i, .no_rule);
        }

        const structural = hooked;

        fn vreg(self: *Self, v: Value) Error!VReg {
            if (self.vregs[v] != mcfg.function.none) return self.vregs[v];
            const class = self.classOf(self.f.ty(v)) orelse return self.refuse(v, .type);
            const made = try self.b.vreg(class);
            self.vregs[v] = made;
            return made;
        }

        fn argOf(self: *Self, v: Value) Error!Arg {
            return .{ .vreg = try self.vreg(v), .class = self.classOf(self.f.ty(v)) orelse return self.refuse(v, .type), .ty = self.f.ty(v) };
        }

        fn succ(self: *Self, edge: low.function.Edge) Error!Succ {
            const first = self.f.block(edge.block).first;
            const args = try self.arena.alloc(VReg, edge.args.len);
            var kept: usize = 0;
            for (edge.args, first..) |v, param| {
                if (self.unread[param]) continue;
                args[kept] = try self.vreg(v);
                kept += 1;
            }
            return .{ .target = self.mcfg_block[edge.block], .args = args[0..kept] };
        }

        fn resolveRegs(self: *Self, codes: []const u8, caps: *const Captures, out: *[max_emit_regs]VReg) Error![]VReg {
            const regs = out[0..codes.len];
            for (codes, 0..) |code, n| regs[n] = if (code == reg_result)
                try self.vreg(caps.root)
            else if (code == reg_partner)
                try self.vreg(caps.partner)
            else if (code < reg_temp_base)
                try self.vreg(caps.values[code - reg_cap_base])
            else
                try self.b.vreg(code - reg_temp_base);
            return regs;
        }

        fn evalImm(imm: Imm, caps: *const Captures) i64 {
            return switch (imm) {
                .cap => |c| caps.constants[c],
                .lit => |value| value,
                .cond => |c| T.condition(@fromBackingInt(@as(u8, @intCast(caps.constants[c])))),
                .inverse => |c| T.condition(@as(low.op.IntCond, @fromBackingInt(@as(u8, @intCast(caps.constants[c])))).inverted()),
                .sum => |both| caps.constants[both[0]] +% caps.constants[both[1]],
                .map => |map| map.function(caps.constants[map.capture]),
                .map2 => |m| m.function(caps.constants[m.a], caps.constants[m.b]),
            };
        }

        fn onlyFlagReadersUseFlag(self: *const Self, at: Value, flag_val: Value) bool {
            const total_uses = self.uses[flag_val];
            if (total_uses == 0) return false;
            const f = self.f;
            const b = f.block(self.block_of[at]);
            const term = b.terminator();
            var matched_uses: u32 = 0;
            var j = at + 1;
            while (j < b.end()) : (j += 1) {
                if (self.state[j] == .dead or self.state[j] == .covered) continue;
                if (self.state[j] == .root) {
                    const entry = self.ruleAt(self.chosen[j]);
                    const nr = entry.rule;
                    if (nr.extra != none_u16) {
                        const fl_idx = entry.set.extras[nr.extra].flagged;
                        if (fl_idx != none_u16) {
                            const alt = entry.set.flaggeds[fl_idx];
                            const ncaps = &self.captures.items[self.captured[j]];
                            if (ncaps.values[alt.capture] == flag_val) {
                                var reads_as_val = false;
                                for (entry.set.regs[alt.regs_start..][0..alt.regs_len]) |code| {
                                    if (code >= reg_cap_base and code < reg_temp_base and ncaps.values[code - reg_cap_base] == flag_val) {
                                        reads_as_val = true;
                                        break;
                                    }
                                }
                                if (j == term and !reads_as_val) {
                                    for (0..f.succCount(j)) |sn| {
                                        const edge = f.succ(j, @intCast(sn));
                                        const first = f.block(edge.block).first;
                                        for (edge.args, first..) |ev, param| {
                                            if (!self.unread[param] and ev == flag_val) {
                                                reads_as_val = true;
                                                break;
                                            }
                                        }
                                        if (reads_as_val) break;
                                    }
                                }
                                if (!reads_as_val) {
                                    matched_uses += 1;
                                    if (j == term) break;
                                    const ef = T.flags(alt.emit);
                                    if (ef != .none and ef != .use) break;
                                    continue;
                                }
                            }
                        }
                    }
                    if (j == term) break;
                    if (T.flags(nr.emit) != .none) break;
                } else {
                    if (j == term) break;
                    const o = f.op(j);
                    if (o != .param and o != .proj) break;
                }
            }
            return matched_uses == total_uses;
        }

        fn hasFutureFlagReader(self: *const Self, at: Value, flag_val: Value) bool {
            if (flag_val == low.none) return false;
            const f = self.f;
            const b = f.block(self.block_of[at]);
            const term = b.terminator();
            var j = at + 1;
            while (j < b.end()) : (j += 1) {
                if (self.state[j] == .dead or self.state[j] == .covered) continue;
                if (self.state[j] == .root) {
                    const entry = self.ruleAt(self.chosen[j]);
                    const nr = entry.rule;
                    if (nr.extra != none_u16) {
                        const fl_idx = entry.set.extras[nr.extra].flagged;
                        if (fl_idx != none_u16) {
                            const alt = entry.set.flaggeds[fl_idx];
                            const ncaps = &self.captures.items[self.captured[j]];
                            if (ncaps.values[alt.capture] == flag_val) return true;
                        }
                    }
                    if (j == term) break;
                    if (T.flags(nr.emit) != .none and T.flags(nr.emit) != .use) break;
                } else if (self.state[j] == .special) {
                    if (j == term) break;
                    switch (self.special[j]) {
                        .pinned_load, .copy_val => {},
                        else => break,
                    }
                } else {
                    if (j == term) break;
                    const o = f.op(j);
                    if (o != .param and o != .proj) break;
                }
            }
            return false;
        }

        fn hasZeroFlagConsumer(self: *const Self, at: Value, val: Value) bool {
            if (comptime !@hasDecl(T, "zeroCondition")) return false;
            const f = self.f;
            const b = f.block(self.block_of[at]);
            const term = b.terminator();
            var j = at + 1;
            while (j < b.end()) : (j += 1) {
                if (self.state[j] == .dead or self.state[j] == .covered) continue;
                if (self.state[j] == .root) {
                    const entry = self.ruleAt(self.chosen[j]);
                    const nr = entry.rule;
                    if (nr.extra != none_u16) {
                        const zr_idx = entry.set.extras[nr.extra].zero_read;
                        if (zr_idx != none_u16) {
                            const zr = entry.set.zero_reads[zr_idx];
                            const ncaps = &self.captures.items[self.captured[j]];
                            if (ncaps.values[zr.value] == val and ncaps.constants[zr.constant] == 0) {
                                const cond: low.op.IntCond = @fromBackingInt(@as(u8, @intCast(ncaps.constants[zr.cond])));
                                if (T.zeroCondition(cond) != null) return true;
                            }
                        }
                    }
                    if (j == term) break;
                    if (T.flags(nr.emit) != .none and T.flags(nr.emit) != .use) break;
                } else if (self.state[j] == .special) {
                    if (j == term) break;
                    switch (self.special[j]) {
                        .pinned_load, .copy_val => {},
                        else => break,
                    }
                } else {
                    if (j == term) break;
                    const o = f.op(j);
                    if (o != .param and o != .proj) break;
                }
            }
            return false;
        }

        fn emit(self: *Self, k: u16, block: BlockId, i: Value) Error!void {
            const entry = self.ruleAt(k);
            const set = entry.set;
            const r = entry.rule;
            const match_op: low.Op = @fromBackingInt(set.nodes[r.match_node].op);
            const is_term = match_op.isTerminator();
            const caps = &self.captures.items[self.captured[i]];
            const ex: ?*const Extra(T.Op) = if (r.extra != none_u16) &set.extras[r.extra] else null;
            if (comptime @hasField(T.Op, "copy")) {
                if (r.emit == .copy and r.regs_len == 2 and set.regs[r.regs_start] == reg_result and
                    set.regs[r.regs_start + 1] >= reg_cap_base and set.regs[r.regs_start + 1] < reg_temp_base and
                    (ex == null or (ex.?.zero == 0 and ex.?.leaves == none_u16)) and !is_term)
                {
                    const src = caps.values[set.regs[r.regs_start + 1] - reg_cap_base];
                    if (self.vregs[caps.root] == mcfg.function.none and self.classOf(self.f.ty(caps.root)) == self.classOf(self.f.ty(src))) {
                        self.vregs[caps.root] = try self.vreg(src);
                        return;
                    }
                }
            }
            if (ex) |extra| {
                if (extra.flagged != none_u16) {
                    const alternative = set.flaggeds[extra.flagged];
                    if (self.flag_of != low.none and self.flag_block == block and self.flag_of == caps.values[alternative.capture]) {
                        const f = self.f;
                        const imm = T.pack(alternative.emit, &.{self.flag_cond});
                        if (is_term) {
                            var succs: [2]Succ = undefined;
                            const count = f.succCount(i);
                            if (count > succs.len) return self.refuse(i, .terminator);
                            for (0..count) |n| succs[n] = try self.succ(f.succ(i, @intCast(n)));
                            return T.terminate(&self.b, block, alternative.emit, &.{}, imm, succs[0..count]) catch |err| switch (err) {
                                error.Unsupported => return self.refuse(i, .class),
                                else => |e| return e,
                            };
                        }
                        var registers: [max_emit_regs]VReg = undefined;
                        const regs = try self.resolveRegs(set.regs[alternative.regs_start..][0..alternative.regs_len], caps, &registers);
                        T.inst(&self.b, block, alternative.emit, regs, imm) catch |err| switch (err) {
                            error.Unsupported => return self.refuse(i, .class),
                            else => |e| return e,
                        };
                        const ef = T.flags(alternative.emit);
                        if (ef != .none and ef != .use) {
                            self.flag_of = low.none;
                            self.zero_of = low.none;
                        }
                        return;
                    }
                }
                if (comptime @hasDecl(T, "zeroCondition")) {
                    if (extra.zero_read != none_u16) {
                        const zr = set.zero_reads[extra.zero_read];
                        if (self.zero_of != low.none and self.zero_block == block and self.zero_of == caps.values[zr.value] and caps.constants[zr.constant] == 0) {
                            const cond: low.op.IntCond = @fromBackingInt(@as(u8, @intCast(caps.constants[zr.cond])));
                            if (T.zeroCondition(cond)) |zcc| {
                                if (is_term) {
                                    const f = self.f;
                                    var succs: [2]Succ = undefined;
                                    const count = f.succCount(i);
                                    if (count > succs.len) return self.refuse(i, .terminator);
                                    for (0..count) |n| succs[n] = try self.succ(f.succ(i, @intCast(n)));
                                    return T.terminate(&self.b, block, zr.emit, &.{}, T.pack(zr.emit, &.{zcc}), succs[0..count]) catch |err| switch (err) {
                                        error.Unsupported => return self.refuse(i, .class),
                                        else => |e| return e,
                                    };
                                }
                                if (extra.flag_only != none_u16 and extra.leaves != none_u16) {
                                    const leaves = set.leaves[extra.leaves];
                                    const flag_val = if (leaves.who == 1) caps.root else caps.partner;
                                    if (self.onlyFlagReadersUseFlag(i, flag_val)) {
                                        self.flag_of = flag_val;
                                        self.flag_block = block;
                                        self.flag_cond = zcc;
                                        return;
                                    }
                                }
                                const use_cc = if (zr.invert) T.zeroCondition(cond.inverted()).? else zcc;
                                var registers: [max_emit_regs]VReg = undefined;
                                const regs = try self.resolveRegs(set.regs[zr.regs_start..][0..zr.regs_len], caps, &registers);
                                T.inst(&self.b, block, zr.emit, regs, T.pack(zr.emit, &.{use_cc})) catch |err| switch (err) {
                                    error.Unsupported => return self.refuse(i, .class),
                                    else => |e| return e,
                                };
                                if (extra.leaves != none_u16) {
                                    const leaves = set.leaves[extra.leaves];
                                    self.flag_of = if (leaves.who == 1) caps.root else caps.partner;
                                    self.flag_block = block;
                                    self.flag_cond = zcc;
                                }
                                return;
                            }
                        }
                    }
                }
                if (extra.flag_only != none_u16) {
                    const fo = set.flag_onlys[extra.flag_only];
                    const leaves = set.leaves[extra.leaves];
                    const flag_val = if (leaves.who == 1) caps.root else caps.partner;
                    if (self.onlyFlagReadersUseFlag(i, flag_val)) {
                        var registers: [max_emit_regs]VReg = undefined;
                        const regs = try self.resolveRegs(set.regs[fo.regs_start..][0..fo.regs_len], caps, &registers);
                        var immediates: [max_emit_imms]i64 = undefined;
                        const imms = immediates[0..fo.imms_len];
                        for (set.imms[fo.imms_start..][0..fo.imms_len], 0..) |imm, n| imms[n] = evalImm(imm, caps);
                        const packed_imm = T.pack(fo.emit, imms);
                        T.inst(&self.b, block, fo.emit, regs, packed_imm) catch |err| switch (err) {
                            error.Unsupported => return self.refuse(i, .class),
                            else => |e| return e,
                        };
                        self.flag_of = flag_val;
                        self.flag_block = block;
                        self.flag_cond = evalImm(set.imms[leaves.cond_imm], caps);
                        self.zero_of = low.none;
                        return;
                    }
                }
            }
            var emit_op = r.emit;
            var upgraded_zero = false;
            if (ex) |extra| {
                if (extra.has_zero_emit) {
                    const live_flag = if (self.flag_block == block) self.flag_of else low.none;
                    if (!self.hasFutureFlagReader(i, live_flag) and self.hasZeroFlagConsumer(i, caps.root)) {
                        emit_op = extra.zero_emit;
                        upgraded_zero = true;
                    }
                }
            }
            var registers: [max_emit_regs]VReg = undefined;
            const regs = try self.resolveRegs(set.regs[r.regs_start..][0..r.regs_len], caps, &registers);
            var immediates: [max_emit_imms]i64 = undefined;
            const imms = immediates[0..r.imms_len];
            for (set.imms[r.imms_start..][0..r.imms_len], 0..) |imm, n| imms[n] = evalImm(imm, caps);
            const packed_imm = T.pack(emit_op, imms);
            if (is_term) {
                const f = self.f;
                var succs: [2]Succ = undefined;
                const count = f.succCount(i);
                if (count > succs.len) return self.refuse(i, .terminator);
                for (0..count) |n| succs[n] = try self.succ(f.succ(i, @intCast(n)));
                T.terminate(&self.b, block, emit_op, regs, packed_imm, succs[0..count]) catch |err| switch (err) {
                    error.Unsupported => return self.refuse(i, .class),
                    else => |e| return e,
                };
            } else {
                T.inst(&self.b, block, emit_op, regs, packed_imm) catch |err| switch (err) {
                    error.Unsupported => return self.refuse(i, .class),
                    else => |e| return e,
                };
                if (upgraded_zero) {
                    self.flag_of = low.none;
                    self.zero_of = caps.root;
                    self.zero_block = block;
                } else if (ex != null and ex.?.zero != 0) {
                    const target_val = if (ex.?.zero == 1) caps.root else caps.partner;
                    if (self.f.ty(target_val) == .i1) {
                        self.flag_of = target_val;
                        self.flag_block = block;
                        self.flag_cond = T.condition(.ne);
                        self.zero_of = low.none;
                    } else {
                        self.flag_of = low.none;
                        self.zero_of = target_val;
                        self.zero_block = block;
                    }
                } else if (ex != null and ex.?.leaves != none_u16) {
                    const leaves = set.leaves[ex.?.leaves];
                    self.flag_of = if (leaves.who == 1) caps.root else caps.partner;
                    self.flag_block = block;
                    self.flag_cond = evalImm(set.imms[leaves.cond_imm], caps);
                    self.zero_of = low.none;
                } else if (T.flags(emit_op) != .none and T.flags(emit_op) != .use) {
                    self.flag_of = low.none;
                    self.zero_of = low.none;
                }
            }
        }

        fn emitSpecial(self: *Self, block: BlockId, i: Value) Error!void {
            switch (self.special[i]) {
                .none => unreachable,
                .jump_table => {
                    if (comptime !@hasDecl(T, "jumpTable")) unreachable;
                    const f = self.f;
                    const cases = f.succCount(i) - 1;
                    var span: u64 = 0;
                    for (0..cases) |k| span = @max(span, f.caseValue(i, @intCast(k)) + 1);
                    const succs = try self.arena.alloc(Succ, span + 1);
                    @memset(succs, try self.succ(f.succ(i, 0)));
                    for (0..cases) |k| succs[f.caseValue(i, @intCast(k)) + 1] = try self.succ(f.succ(i, @intCast(k + 1)));
                    const index = try self.vreg(f.a(i));
                    T.jumpTable(&self.b, block, index, succs) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .class),
                        else => |e| return e,
                    };
                },
                .branch3 => |b3| {
                    if (comptime !@hasDecl(T, "branch3")) unreachable;
                    const lhs = try self.vreg(b3.lhs);
                    const succs = [3]Succ{ try self.succ(b3.gt), try self.succ(b3.eq), try self.succ(b3.lt) };
                    T.branch3(&self.b, block, lhs, b3.threshold, &succs) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .class),
                        else => |e| return e,
                    };
                },
                .mem_rmw => |rmw| {
                    if (comptime !@hasDecl(T, "memRmw")) unreachable;
                    const base = try self.vreg(rmw.base);
                    T.memRmw(&self.b, block, base, rmw.disp, rmw.delta, rmw.is_sub, rmw.locked) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .class),
                        else => |e| return e,
                    };
                    self.flag_of = low.none;
                    self.zero_of = low.none;
                },
                .cmp_sp_mem => |cm| {
                    if (comptime !@hasDecl(T, "cmpSpMem")) unreachable;
                    const base = try self.vreg(cm.base);
                    const succs = [2]Succ{ try self.succ(self.f.succ(i, 0)), try self.succ(self.f.succ(i, 1)) };
                    T.cmpSpMem(&self.b, block, base, cm.disp, cm.cond, &succs) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .class),
                        else => |e| return e,
                    };
                },
                .pinned_cmp_sp => |cm| {
                    if (comptime !@hasDecl(T, "pinnedCmpSp")) unreachable;
                    const succs = [2]Succ{ try self.succ(self.f.succ(i, 0)), try self.succ(self.f.succ(i, 1)) };
                    T.pinnedCmpSp(&self.b, block, cm.disp, cm.cond, &succs) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .class),
                        else => |e| return e,
                    };
                },
                .pinned_load => |pl| {
                    if (comptime !@hasDecl(T, "pinnedLoad")) unreachable;
                    const dst = try self.vreg(i);
                    T.pinnedLoad(&self.b, block, dst, pl.size, pl.disp) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .class),
                        else => |e| return e,
                    };
                },
                .const_div_rem => |cdr| {
                    if (comptime !@hasDecl(T, "constDivRem") and !@hasDecl(T, "constDivRemFor")) unreachable;
                    const dst = try self.vreg(i);
                    const lhs = try self.vreg(cdr.lhs);
                    const res = if (comptime @hasDecl(T, "constDivRemFor"))
                        T.constDivRemFor(&self.b, &self.binding, block, cdr.op, cdr.ty, dst, lhs, cdr.divisor)
                    else
                        T.constDivRem(&self.b, block, cdr.op, cdr.ty, dst, lhs, cdr.divisor);
                    res catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .class),
                        else => |e| return e,
                    };
                    self.flag_of = low.none;
                    self.zero_of = low.none;
                },
                .copy_val => |src| {
                    if (comptime !@hasDecl(T, "emitCopy")) unreachable;
                    const dst = try self.vreg(i);
                    const s = try self.vreg(src);
                    T.emitCopy(&self.b, block, dst, s) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .class),
                        else => |e| return e,
                    };
                },
            }
        }

        fn tailCandidate(self: *Self, i: Value, sig: low.SigId) bool {
            if (comptime !@hasDecl(T, "canTailCall")) return false;
            const f = self.f;
            if (!f.callFlags(i).may_tail or self.objects != 0) return false;
            const last = f.terminator(self.block_of[i]);
            if (last != i + 1 or f.op(last) != .ret) return false;
            const ret = f.operandList(last);
            if (ret.len == 0) {
                if (f.ty(i) != .none) return false;
            } else if (ret.len != 1 or ret[0] != i) return false;
            if (!T.canTailCall(self.m, f.sig, sig)) return false;
            if (self.frame_independent == null) self.frame_independent = for (f.insts.items(.op)) |op| {
                if (!op.isCore() or op == .slot_addr or op == .frame_addr) break false;
            } else true;
            return self.frame_independent.?;
        }

        fn emitStructural(self: *Self, block: BlockId, i: Value) Error!void {
            const f = self.f;
            switch (f.op(i)) {
                .param, .proj => {},
                .br => try T.jump(&self.b, block, try self.succ(f.succ(i, 0))),
                .ret => {
                    const values = f.operandList(i);
                    const args = try self.arena.alloc(Arg, values.len);
                    for (values, args) |v, *a| a.* = try self.argOf(v);
                    T.ret(&self.b, &self.binding, block, self.m, f.sig, args) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .convention),
                        else => |e| return e,
                    };
                },
                .call, .call_indirect, .tail_call, .tail_call_indirect => {
                    const indirect = f.op(i) == .call_indirect or f.op(i) == .tail_call_indirect;
                    const listed = f.operandList(i);
                    const values = if (indirect) listed[1..] else listed;
                    const args = try self.arena.alloc(Arg, values.len);
                    for (values, args) |v, *a| a.* = try self.argOf(v);
                    const callee: Callee = if (indirect) .{ .value = try self.argOf(listed[0]) } else .{ .symbol = f.callee(i) };
                    const sig = f.callSig(self.m, i);
                    if (f.op(i).isTerminator() or self.tailCandidate(i, sig)) {
                        if (comptime !@hasDecl(T, "tailCall")) return self.refuse(i, .convention);
                        T.tailCall(&self.b, &self.binding, block, self.m, sig, callee, args) catch |err| switch (err) {
                            error.Unsupported => return self.refuse(i, .convention),
                            else => |e| return e,
                        };
                        if (!f.op(i).isTerminator()) self.state[i + 1] = .covered;
                        return;
                    }
                    const count: usize = switch (f.ty(i)) {
                        .none => 0,
                        .multi => self.m.sig(sig).results.len,
                        else => 1,
                    };
                    const results = try self.arena.alloc(Arg, count);
                    if (f.ty(i) == .multi) {
                        for (results, 0..) |*r, k| r.* = try self.argOf(i + 1 + @as(u32, @intCast(k)));
                    } else if (count == 1) results[0] = try self.argOf(i);
                    T.call(&self.b, &self.binding, block, self.m, sig, callee, results, args) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .convention),
                        else => |e| return e,
                    };
                    self.flag_of = low.none;
                    self.zero_of = low.none;
                },
                else => |o| {
                    if (o.isCore()) unreachable;
                    if (self.pinned_op != null and o == self.pinned_op.?) {
                        if (comptime !@hasDecl(T, "pinnedRead")) return self.refuse(i, .convention);
                        T.pinnedRead(&self.b, block, try self.vreg(i)) catch |err| switch (err) {
                            error.Unsupported => return self.refuse(i, .convention),
                            else => |e| return e,
                        };
                        return;
                    }
                    if ((self.tls_load_op != null and o == self.tls_load_op.?) or (self.tls_inc_op != null and o == self.tls_inc_op.?)) {
                        if (comptime !@hasDecl(T, "tlsIntrinsic") and !@hasDecl(T, "tlsIntrinsicFor")) return self.refuse(i, .convention);
                        if (f.operandCount(i) != 1 or f.op(f.operand(i, 0)) != .iconst) return self.refuse(i, .convention);
                        const disp = std.math.cast(i32, constant(f, f.operand(i, 0))) orelse return self.refuse(i, .convention);
                        const result: ?Arg = if (f.ty(i) == .none) null else try self.argOf(i);
                        const res = if (comptime @hasDecl(T, "tlsIntrinsicFor"))
                            T.tlsIntrinsicFor(&self.b, &self.binding, block, self.tls_inc_op != null and o == self.tls_inc_op.?, result, disp)
                        else
                            T.tlsIntrinsic(&self.b, block, self.tls_inc_op != null and o == self.tls_inc_op.?, result, disp);
                        res catch |err| switch (err) {
                            error.Unsupported => return self.refuse(i, .convention),
                            else => |e| return e,
                        };
                        self.flag_of = low.none;
                        self.zero_of = low.none;
                        return;
                    }
                    const name = self.m.opName(o);
                    if (comptime !@hasDecl(T, "intrinsic")) unreachable;
                    const values = f.operandList(i);
                    const args = try self.arena.alloc(Arg, values.len);
                    for (values, args) |v, *a| a.* = try self.argOf(v);
                    const result: ?Arg = if (f.ty(i) == .none) null else try self.argOf(i);
                    T.intrinsic(&self.b, &self.binding, block, self.m, name, result, args) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(i, .convention),
                        else => |e| return e,
                    };
                    self.flag_of = low.none;
                    self.zero_of = low.none;
                },
            }
        }

        pub fn run(gpa: Allocator, m: *const low.Module, f: *const Function, target: *const mcfg.Target, table: *const Table(T.Op), overlay: ?*const RuleSet(T.Op), config: Config, refusal: *?Refusal) Error!mcfg.Function {
            var arena_state = mcfg.scratch.Working.init(gpa);
            defer arena_state.deinit();
            const arena = arena_state.allocator();
            const count = f.instCount();
            const blocks = f.blockCount();
            var self: Self = .{
                .gpa = gpa,
                .arena = arena,
                .m = m,
                .f = f,
                .table = table,
                .overlay = overlay,
                .b = mcfg.Builder.init(gpa),
                .uses = try f.useCounts(arena),
                .addressed = &.{},
                .state = try arena.alloc(State, count),
                .chosen = try arena.alloc(u16, count),
                .captured = try arena.alloc(u32, count),
                .block_of = try arena.alloc(u32, count),
                .writes_before = try arena.alloc(u32, count + 1),
                .vregs = try arena.alloc(VReg, count),
                .offsets = try arena.alloc(u32, f.slots.len),
                .unread = try arena.alloc(bool, count),
                .pred_count = try arena.alloc(u32, blocks),
                .sole_pred = try arena.alloc(u32, blocks),
                .special = try arena.alloc(Special, count),
                .elided_block = try arena.alloc(bool, blocks),
                .mcfg_block = try arena.alloc(BlockId, blocks),
                .zero_ext32 = if (comptime @hasDecl(T, "zeroExtends32") and @hasDecl(T, "emitCopy")) try arena.alloc(bool, count) else &.{},
                .pinned_op = m.findIntrinsic("lean.pinned"),
                .sp_op = m.findIntrinsic("lean.sp"),
                .tls_load_op = m.findIntrinsic("lean.tls_load"),
                .tls_inc_op = m.findIntrinsic("lean.tls_inc"),
                .binding = if (comptime @hasDecl(T, "initState")) T.initState(config) else .{},
                .refusal = refusal,
            };
            defer self.b.deinit();
            if (@hasDecl(T, "begin")) T.begin(&self.binding, f);
            @memset(self.state, .pending);
            @memset(self.vregs, mcfg.function.none);
            @memset(self.unread, false);
            @memset(self.pred_count, 0);
            @memset(self.sole_pred, 0);
            @memset(self.special, .none);
            @memset(self.elided_block, false);
            self.addressed = try addressedOnly(arena, f, self.uses);
            if (comptime @hasDecl(T, "zeroExtends32") and @hasDecl(T, "emitCopy")) {
                @memset(self.zero_ext32, false);
                for (0..blocks) |id| {
                    const block = f.block(@intCast(id));
                    if (id != 0) {
                        for (block.first..block.first + block.params) |p| {
                            if (f.ty(@intCast(p)) == .i32) self.zero_ext32[p] = true;
                        }
                    }
                    for (block.first + block.params..block.end()) |inst_idx| {
                        self.zero_ext32[inst_idx] = T.zeroExtends32(f, @intCast(inst_idx));
                    }
                }
                var ze_changed = true;
                while (ze_changed) {
                    ze_changed = false;
                    for (0..blocks) |id| {
                        const last = f.terminator(@intCast(id));
                        for (0..f.succCount(last)) |k| {
                            const edge = f.succ(last, @intCast(k));
                            if (edge.block == 0) continue;
                            for (edge.args, f.block(edge.block).first..) |v, param| {
                                if (self.zero_ext32[param] and !self.zero_ext32[v]) {
                                    self.zero_ext32[param] = false;
                                    ze_changed = true;
                                }
                            }
                        }
                    }
                }
            }
            for (1..blocks) |n| {
                const block = f.block(@intCast(n));
                for (block.first..block.first + block.params) |param| self.unread[param] = self.uses[param] == 0;
            }
            for (0..blocks) |n| {
                const last = f.terminator(@intCast(n));
                for (0..f.succCount(last)) |k| {
                    const edge = f.succ(last, @intCast(k));
                    self.pred_count[edge.block] += 1;
                    self.sole_pred[edge.block] = @intCast(n);
                    for (edge.args, f.block(edge.block).first..) |v, param| {
                        if (self.unread[param]) self.uses[v] -= 1;
                    }
                }
            }
            if (f.slots.len != 0) {
                const frame_align_log2 = if (comptime @hasDecl(T, "frameAlignLog2")) T.frameAlignLog2(&self.binding) else T.frame_align_log2;
                const addressed = try arena.alloc(bool, f.slots.len);
                @memset(addressed, false);
                for (self.uses, 0..) |uses, i| {
                    if (uses == 0 or f.op(@intCast(i)) != .slot_addr) continue;
                    if (f.slots[f.a(@intCast(i))].align_log2 > frame_align_log2) return self.refuse(@intCast(i), .slot_align);
                    addressed[f.a(@intCast(i))] = true;
                }
                for (f.slots, self.offsets, addressed) |s, *offset, used| {
                    offset.* = 0;
                    if (!used) continue;
                    offset.* = std.mem.alignForward(u32, self.objects, @as(u32, 1) << @intCast(s.align_log2));
                    self.objects = offset.* + s.size;
                }
            }
            for (0..blocks) |id| {
                const block = f.block(@intCast(id));
                @memset(self.block_of[block.first..block.end()], @intCast(id));
            }
            self.writes_before[0] = 0;
            for (0..count) |i| self.writes_before[i + 1] = self.writes_before[i] + @intFromBool(switch (m.opEffect(f.op(@intCast(i)))) {
                .pure, .reads => false,
                else => true,
            });

            var dce_id = blocks;
            while (dce_id > 0) {
                dce_id -= 1;
                const block = f.block(dce_id);
                var j = block.end();
                while (j > block.first) {
                    j -= 1;
                    const o = f.op(j);
                    if (self.m.opEffect(o) == .pure and self.uses[j] == 0 and o != .param) {
                        self.state[j] = .dead;
                        for (0..f.operandCount(j)) |k| {
                            const opnd = f.operand(j, @intCast(k));
                            if (self.uses[opnd] > 0) self.uses[opnd] -= 1;
                        }
                    }
                }
            }

            var id = blocks;
            while (id > 0) {
                id -= 1;
                const block = f.block(id);
                var i = block.end();
                while (i > block.first) {
                    i -= 1;
                    if (self.state[i] != .pending) continue;
                    const o = f.op(i);
                    if (self.m.opEffect(o) == .pure and self.uses[i] == 0 and o != .param) {
                        self.state[i] = .dead;
                        continue;
                    }
                    if (structural(o)) continue;
                    try self.choose(i);
                }
            }

            for (0..blocks) |n| {
                self.mcfg_block[n] = if (self.elided_block[n]) mcfg.function.none else try self.b.block();
            }
            for (0..blocks) |n| {
                if (self.elided_block[n]) continue;
                const block_id: BlockId = @intCast(n);
                const out_block = self.mcfg_block[n];
                const block = f.block(block_id);
                self.flag_of = low.none;
                self.zero_of = low.none;
                var i = block.first;
                if (block_id == 0) {
                    const args = try arena.alloc(?Arg, block.params);
                    for (args, block.first..) |*a, param| a.* = if (self.uses[param] == 0) null else try self.argOf(@intCast(param));
                    T.entry(&self.b, &self.binding, out_block, self.m, f.sig, args, self.objects) catch |err| switch (err) {
                        error.Unsupported => return self.refuse(block.first, .convention),
                        else => |e| return e,
                    };
                } else {
                    for (block.first..block.first + block.params) |param| {
                        if (!self.unread[param]) try self.b.param(out_block, try self.vreg(@intCast(param)));
                    }
                }
                i += block.params;
                while (i < block.end()) : (i += 1) {
                    self.b.at(f.loc(i));
                    switch (self.state[i]) {
                        .dead, .covered => {},
                        .root => try self.emit(self.chosen[i], out_block, i),
                        .special => try self.emitSpecial(out_block, i),
                        .pending => try self.emitStructural(out_block, i),
                    }
                }
                self.b.at(0);
                if (block.cold) self.b.markCold(out_block);
            }
            return self.b.finish(gpa, target);
        }
    };
}
