const std = @import("std");
const op_mod = @import("op.zig");
const function_mod = @import("function.zig");
const legal = @import("legal.zig");

const Op = op_mod.Op;
const Type = op_mod.Type;
const IntCond = op_mod.IntCond;
const none = function_mod.none;

pub const max_captures = 6;
pub const max_const_captures = 4;
pub const max_cond_captures = 2;

pub const ENode = struct {
    op: Op,
    ty: Type,
    aux: u8 = 0,
    arity: u8 = 0,
    a: u32 = 0,
    b: u32 = 0,
    c: u32 = 0,

    pub fn operand(self: ENode, idx: u8) u32 {
        return switch (idx) {
            0 => self.a,
            1 => self.b,
            2 => self.c,
            else => unreachable,
        };
    }

    pub fn iconst(ty: Type, bits: u64) ENode {
        const masked = bits & ty.mask();
        return .{ .op = .iconst, .ty = ty, .a = @truncate(masked), .b = @truncate(masked >> 32) };
    }

    pub fn unary(op: Op, ty: Type, x: u32) ENode {
        return .{ .op = op, .ty = ty, .arity = 1, .a = x };
    }

    pub fn binary(op: Op, ty: Type, x: u32, y: u32) ENode {
        return .{ .op = op, .ty = ty, .arity = 2, .a = x, .b = y };
    }

    pub fn icmpNode(cond: IntCond, ty: Type, x: u32, y: u32) ENode {
        return .{ .op = .icmp, .ty = ty, .aux = @backingInt(cond), .arity = 2, .a = x, .b = y };
    }

    pub fn selectNode(ty: Type, cond: u32, x: u32, y: u32) ENode {
        return .{ .op = .select, .ty = ty, .arity = 3, .a = cond, .b = x, .c = y };
    }

    pub fn iconstBits(self: ENode) u64 {
        return @as(u64, self.a) | (@as(u64, self.b) << 32);
    }

    pub fn intCond(self: ENode) IntCond {
        return @fromBackingInt(@intCast(self.aux));
    }

    pub fn hash(self: ENode) u64 {
        const header: u64 = @as(u64, @backingInt(self.op)) |
            (@as(u64, @backingInt(self.ty)) << 16) |
            (@as(u64, self.aux) << 24) |
            (@as(u64, self.arity) << 32);
        const ab: u64 = @as(u64, self.a) | (@as(u64, self.b) << 32);
        var h: u64 = header ^ 0x9e3779b97f4a7c15;
        h = (h ^ (h >> 30)) *% 0xbf58476d1ce4e5b9;
        h ^= ab;
        h = (h ^ (h >> 27)) *% 0x94d049bb133111eb;
        h ^= @as(u64, self.c);
        return h ^ (h >> 31);
    }

    pub fn eql(x: ENode, y: ENode) bool {
        return x.op == y.op and x.ty == y.ty and x.aux == y.aux and x.arity == y.arity and x.a == y.a and x.b == y.b and x.c == y.c;
    }
};

pub const KnownBits = struct {
    zero: u64 = 0,
    one: u64 = 0,
    sign_bits: u8 = 1,

    pub fn constant(ty: Type, bits: u64) KnownBits {
        const mask = ty.mask();
        const val = bits & mask;
        const n = ty.bits();
        if (n == 0) return .{};
        const sign: u64 = @as(u64, 1) << @intCast(n - 1);
        const top_set = (val & sign) != 0;
        const extended: u64 = if (top_set) val | ~mask else val;
        const sb: u8 = if (top_set) @intCast(@clz(~extended)) else @intCast(@clz(extended));
        const clamped: u8 = if (sb > 64 - n) sb - (64 - n) else 1;
        return .{ .zero = (~val) & mask, .one = val, .sign_bits = @max(clamped, 1) };
    }

    pub fn isConstant(self: KnownBits, ty: Type) ?u64 {
        if (!ty.isInt()) return null;
        const mask = ty.mask();
        if (((self.zero | self.one) & mask) == mask) return self.one & mask;
        return null;
    }

    pub fn refine(self: KnownBits, other: KnownBits) KnownBits {
        return .{
            .zero = self.zero | other.zero,
            .one = self.one | other.one,
            .sign_bits = @max(self.sign_bits, other.sign_bits),
        };
    }
};

pub fn isCommutative(op: Op) bool {
    return switch (op) {
        .add, .mul, .@"and", .@"or", .xor, .uaddo, .saddo, .umulo, .smulo, .umulh, .smulh, .uadd_sat, .sadd_sat, .smin, .smax, .umin, .umax => true,
        else => false,
    };
}

pub const TypeClass = enum(u8) {
    any,
    scalar_int,
    scalar_wide_int,
    scalar_i1,
    scalar_float,
    ptr,
    int_like,
    wide_int_like,
    scalar,

    pub fn matches(self: TypeClass, ty: Type) bool {
        return switch (self) {
            .any => true,
            .scalar_int => ty.isInt(),
            .scalar_wide_int => ty.isWideInt(),
            .scalar_i1 => ty == .i1,
            .scalar_float => ty.isFloat(),
            .ptr => ty == .ptr,
            .int_like => ty.element().isInt(),
            .wide_int_like => ty.element().isWideInt(),
            .scalar => ty.isScalar(),
        };
    }
};

pub const Pat = union(enum) {
    any: u8,
    konst: u8,
    node: Node,

    pub const Node = struct {
        op: Op,
        ty: TypeClass = .any,
        cond: ?u8 = null,
        args: []const Pat = &.{},
    };
};

pub fn v(comptime idx: u8) Pat {
    return .{ .any = idx };
}

pub fn k(comptime idx: u8) Pat {
    return .{ .konst = idx };
}

pub fn pnode(comptime op: Op, comptime ty: TypeClass, comptime args: []const Pat) Pat {
    return .{ .node = .{ .op = op, .ty = ty, .args = args } };
}

pub fn picmp(comptime cond_cap: u8, comptime args: []const Pat) Pat {
    return .{ .node = .{ .op = .icmp, .ty = .scalar_i1, .cond = cond_cap, .args = args } };
}

pub const CondEq = struct { cap: u8, want: IntCond };
pub const ConstVar = struct { konst: u8, var_: u8 };
pub const ShiftMask = struct { shift: u8, mask: u8 };
pub const CondVarConst = struct { cond: u8, var_: u8, konst: u8 };

pub const Guard = union(enum) {
    root_is_pointer_width,
    is_zero: u8,
    is_one: u8,
    is_all_ones: u8,
    is_nonzero: u8,
    is_not_all_ones: u8,
    is_pow2_gt1: u8,
    is_lea_mul: u8,
    is_scaled_lea_mul: u8,
    is_pow2_minus1_gt3: u8,
    is_shift_zero: u8,
    is_shift_nonzero: u8,
    is_shift_ge_width: u8,
    shift_sum_lt_width: [2]u8,
    shift_sum_ge_width: [2]u8,
    is_rotate_pair: [2]u8,
    is_width_const: u8,
    is_smin: u8,
    is_smax: u8,
    const_eq: [2]u8,
    const_and_zero: [2]u8,
    const_or_all_ones: [2]u8,
    cond_eq: CondEq,
    cond_eq_or_ne: u8,
    cond_reflexive_true: u8,
    cond_reflexive_false: u8,
    var_eq_type: [2]u8,
    var_same_type_as_root: u8,
    var_wider_than_root: u8,
    var_narrower_than_root: u8,
    var_is_i1: u8,
    var_is_scalar_int: u8,
    var_is_wide_int: u8,
    const_covers_var_mask: ConstVar,
    const_disjoint_var_mask: ConstVar,
    const_eq_var_mask: ConstVar,
    const_covers_root_mask: u8,
    const_disjoint_root_mask: u8,
    const_shift_ge_root_bits: u8,
    lshr_shl_mask_fits: u8,
    shl_shr_mask_fits: u8,
    const_covers_lshr_bits: ShiftMask,
    const_covers_shl_bits: ShiftMask,
    var_not_const: u8,
    const_fits_i32: u8,
    const_neg_fits_i32: u8,
    is_sib_shift: u8,
    is_wide_shift: u8,
    const_shl_fits_i32: [2]u8,
    const_neg_shl_fits_i32: [2]u8,
    const_sum_fits_i32: [2]u8,
    const_no_u64_wrap: [2]u8,
    icmp_zext_fits: CondVarConst,
    icmp_zext_above_true: CondVarConst,
    icmp_zext_above_false: CondVarConst,
};

pub const ImmExpr = union(enum) {
    zero,
    one,
    all_ones,
    width_minus_1,
    cap: u8,
    add: [2]u8,
    sub: [2]u8,
    mul: [2]u8,
    @"and": [2]u8,
    @"or": [2]u8,
    xor: [2]u8,
    not: u8,
    neg: u8,
    log2: u8,
    log2_minus1: u8,
    log2_plus1: u8,
    mod_width: u8,
    shift_sum: [2]u8,
    rot_add: [2]u8,
    rot_sub: [2]u8,
    shl_const: [2]u8,
    neg_shl_const: [2]u8,
    lshr_mask: u8,
    shl_mask: u8,
    width_sub_mod: u8,
    scaled_lea_shift: u8,
    scaled_lea_base_shift: u8,
};

pub const TyExpr = enum(u8) {
    root,
    i1,
    i64,
    ptr,
    var0,
    var1,
};

pub const CondExpr = union(enum) {
    none,
    lit: IntCond,
    cap: u8,
    inverted: u8,
    swapped: u8,
    to_unsigned: u8,
};

pub const Rhs = union(enum) {
    var_: u8,
    konst: struct { expr: ImmExpr, ty: TyExpr = .root },
    node: Node,

    pub const Node = struct {
        op: Op,
        ty: TyExpr = .root,
        cond: CondExpr = .none,
        args: []const Rhs = &.{},
    };
};

pub fn rvar(comptime idx: u8) Rhs {
    return .{ .var_ = idx };
}

pub fn rconst(comptime expr: ImmExpr) Rhs {
    return .{ .konst = .{ .expr = expr } };
}

pub fn rconstTy(comptime expr: ImmExpr, comptime ty: TyExpr) Rhs {
    return .{ .konst = .{ .expr = expr, .ty = ty } };
}

pub fn rnode(comptime op: Op, comptime args: []const Rhs) Rhs {
    return .{ .node = .{ .op = op, .args = args } };
}

pub fn rnodeTy(comptime op: Op, comptime ty: TyExpr, comptime args: []const Rhs) Rhs {
    return .{ .node = .{ .op = op, .ty = ty, .args = args } };
}

pub fn ricmp(comptime cond: CondExpr, comptime args: []const Rhs) Rhs {
    return .{ .node = .{ .op = .icmp, .ty = .i1, .cond = cond, .args = args } };
}

pub const Rule = struct {
    name: []const u8,
    lhs: Pat,
    guards: []const Guard = &.{},
    rhs: Rhs,
    preserves_facts: bool = true,
    allow_post_legalize: bool = true,
};

pub const Captures = struct {
    vars: [max_captures]u32 = @splat(none),
    consts: [max_const_captures]u64 = @splat(0),
    const_types: [max_const_captures]Type = @splat(.none),
    const_seen: [max_const_captures]bool = @splat(false),
    conds: [max_cond_captures]IntCond = @splat(.eq),
    cond_seen: [max_cond_captures]bool = @splat(false),
    root_ty: Type = .none,
};

const ArgKind = enum(u8) { any, konst, op };

pub const RootFilter = struct {
    ty: TypeClass,
    arg0_kind: ArgKind,
    arg0_op: Op,
    arg1_kind: ArgKind,
    arg1_op: Op,
    commutes_root: bool,
    same_args_root: bool,
    preserves_facts: bool,
    allow_post_legalize: bool,
};

pub const CompiledRule = struct {
    rule: Rule,
    specificity: u32,
    filter: RootFilter,
};

fn expectedArity(op: Op) u8 {
    return switch (op.shape()) {
        .leaf => 0,
        .unary => 1,
        .binary => 2,
        .list => op_mod.arity(op.family()) orelse 0,
        else => 0,
    };
}

fn collectPat(comptime pat: Pat, vars: *[max_captures]bool, consts: *[max_const_captures]bool, conds: *[max_cond_captures]bool) u32 {
    return switch (pat) {
        .any => |idx| blk: {
            if (idx >= max_captures) @compileError("capture index out of range");
            const rep: u32 = if (vars[idx]) 2 else 0;
            vars[idx] = true;
            break :blk rep;
        },
        .konst => |idx| blk: {
            if (idx >= max_const_captures) @compileError("constant capture index out of range");
            consts[idx] = true;
            break :blk 3;
        },
        .node => |n| blk: {
            if (!n.op.isCore()) @compileError("rewrite pattern requires core op");
            if (n.args.len != expectedArity(n.op)) @compileError("rewrite pattern arity mismatch on " ++ @tagName(n.op));
            if (n.cond) |c| {
                if (n.op != .icmp) @compileError("cond capture only allowed on icmp");
                if (c >= max_cond_captures) @compileError("cond capture index out of range");
                conds[c] = true;
            }
            var score: u32 = 4;
            for (n.args) |arg| score += collectPat(arg, vars, consts, conds);
            break :blk score;
        },
    };
}

fn checkVar(comptime name: []const u8, comptime idx: u8, vars: *const [max_captures]bool) void {
    if (idx >= max_captures or !vars[idx]) @compileError("rule " ++ name ++ ": unbound variable capture");
}

fn checkConst(comptime name: []const u8, comptime idx: u8, consts: *const [max_const_captures]bool) void {
    if (idx >= max_const_captures or !consts[idx]) @compileError("rule " ++ name ++ ": unbound constant capture");
}

fn checkCond(comptime name: []const u8, comptime idx: u8, conds: *const [max_cond_captures]bool) void {
    if (idx >= max_cond_captures or !conds[idx]) @compileError("rule " ++ name ++ ": unbound condition capture");
}

fn checkGuard(comptime name: []const u8, comptime g: Guard, vars: *const [max_captures]bool, consts: *const [max_const_captures]bool, conds: *const [max_cond_captures]bool) void {
    switch (g) {
        .is_zero, .is_one, .is_all_ones, .is_nonzero, .is_not_all_ones, .is_pow2_gt1, .is_lea_mul, .is_scaled_lea_mul, .is_pow2_minus1_gt3, .is_shift_zero, .is_shift_nonzero, .is_shift_ge_width, .is_width_const, .is_smin, .is_smax, .const_covers_root_mask, .const_disjoint_root_mask, .const_shift_ge_root_bits, .lshr_shl_mask_fits, .shl_shr_mask_fits, .const_fits_i32, .const_neg_fits_i32, .is_sib_shift, .is_wide_shift => |c| checkConst(name, c, consts),
        .shift_sum_lt_width, .shift_sum_ge_width, .is_rotate_pair, .const_eq, .const_and_zero, .const_or_all_ones, .const_no_u64_wrap, .const_shl_fits_i32, .const_neg_shl_fits_i32, .const_sum_fits_i32 => |pair| {
            checkConst(name, pair[0], consts);
            checkConst(name, pair[1], consts);
        },
        .root_is_pointer_width => {},
        .cond_eq => |e| checkCond(name, e.cap, conds),
        .cond_eq_or_ne, .cond_reflexive_true, .cond_reflexive_false => |c| checkCond(name, c, conds),
        .var_eq_type => |pair| {
            checkVar(name, pair[0], vars);
            checkVar(name, pair[1], vars);
        },
        .var_same_type_as_root, .var_wider_than_root, .var_narrower_than_root, .var_is_i1, .var_is_scalar_int, .var_is_wide_int, .var_not_const => |idx| checkVar(name, idx, vars),
        .const_covers_var_mask, .const_disjoint_var_mask, .const_eq_var_mask => |e| {
            checkConst(name, e.konst, consts);
            checkVar(name, e.var_, vars);
        },
        .const_covers_lshr_bits, .const_covers_shl_bits => |e| {
            checkConst(name, e.shift, consts);
            checkConst(name, e.mask, consts);
        },
        .icmp_zext_fits, .icmp_zext_above_true, .icmp_zext_above_false => |e| {
            checkCond(name, e.cond, conds);
            checkVar(name, e.var_, vars);
            checkConst(name, e.konst, consts);
        },
    }
}

fn checkImm(comptime name: []const u8, comptime e: ImmExpr, consts: *const [max_const_captures]bool) void {
    switch (e) {
        .zero, .one, .all_ones, .width_minus_1 => {},
        .cap, .not, .neg, .log2, .log2_minus1, .log2_plus1, .mod_width, .lshr_mask, .shl_mask, .width_sub_mod, .scaled_lea_shift, .scaled_lea_base_shift => |c| checkConst(name, c, consts),
        .add, .sub, .mul, .@"and", .@"or", .xor, .shift_sum, .rot_add, .rot_sub, .shl_const, .neg_shl_const => |pair| {
            checkConst(name, pair[0], consts);
            checkConst(name, pair[1], consts);
        },
    }
}

fn checkRhs(comptime name: []const u8, comptime rhs: Rhs, vars: *const [max_captures]bool, consts: *const [max_const_captures]bool, conds: *const [max_cond_captures]bool) void {
    switch (rhs) {
        .var_ => |idx| checkVar(name, idx, vars),
        .konst => |kc| checkImm(name, kc.expr, consts),
        .node => |n| {
            if (!n.op.isCore()) @compileError("rule " ++ name ++ ": rhs op must be core");
            if (n.args.len != expectedArity(n.op)) @compileError("rule " ++ name ++ ": rhs arity mismatch on " ++ @tagName(n.op));
            switch (n.cond) {
                .none, .lit => {},
                .cap, .inverted, .swapped, .to_unsigned => |c| checkCond(name, c, conds),
            }
            for (n.args) |arg| checkRhs(name, arg, vars, consts, conds);
        },
    }
}

fn makeFilter(comptime r: Rule) RootFilter {
    const n = r.lhs.node;
    const kindOf = struct {
        fn f(p: Pat) struct { ArgKind, Op } {
            return switch (p) {
                .any => .{ .any, .iconst },
                .konst => .{ .konst, .iconst },
                .node => |inner| .{ .op, inner.op },
            };
        }
    }.f;
    const a0 = if (n.args.len >= 1) kindOf(n.args[0]) else .{ ArgKind.any, Op.iconst };
    const a1 = if (n.args.len >= 2) kindOf(n.args[1]) else .{ ArgKind.any, Op.iconst };
    const same = n.args.len == 2 and n.args[0] == .any and n.args[1] == .any and n.args[0].any == n.args[1].any;
    return .{
        .ty = n.ty,
        .arg0_kind = a0[0],
        .arg0_op = a0[1],
        .arg1_kind = a1[0],
        .arg1_op = a1[1],
        .commutes_root = n.args.len == 2 and (isCommutative(n.op) or n.op == .icmp),
        .same_args_root = same,
        .preserves_facts = r.preserves_facts,
        .allow_post_legalize = r.allow_post_legalize,
    };
}

pub const OpChildMask = struct {
    op_bit: u128,
    allow_mask: u64,
};

pub const OpFilter = struct {
    all: u64 = 0,
    preserves_facts: u64 = 0,
    post_legalize: u64 = 0,
    not_same_args: u64 = 0,
    commutes: bool = false,
    ty_masks: [8]u64 = @splat(0),
    const_a0_missing: u64 = 0,
    const_a1_missing: u64 = 0,
    no_a0_op: u64 = 0,
    no_a1_op: u64 = 0,
    both_op_comm: u64 = 0,
    a0_relevant: u128 = 0,
    a1_relevant: u128 = 0,
    a0_start: u16 = 0,
    a0_len: u8 = 0,
    a1_start: u16 = 0,
    a1_len: u8 = 0,
};

const type_buckets: [256]u3 = blk: {
    @setEvalBranchQuota(100_000);
    var t: [256]u3 = @splat(0);
    for (0..256) |i| {
        const ty: Type = @fromBackingInt(@intCast(i));
        t[i] = if (ty == .i1)
            1
        else if (ty.isWideInt())
            2
        else if (ty.isFloat())
            3
        else if (ty == .ptr)
            4
        else if (ty.isVector())
            if (ty.element() == .i1) 5 else if (ty.element().isWideInt()) 6 else 7
        else
            0;
    }
    break :blk t;
};

pub fn typeBucket(ty: Type) u3 {
    return type_buckets[@backingInt(ty)];
}

fn bucketMatches(tc: TypeClass, bucket: u3) bool {
    return switch (tc) {
        .any => true,
        .scalar_int => bucket == 1 or bucket == 2,
        .scalar_wide_int => bucket == 2,
        .scalar_i1 => bucket == 1,
        .scalar_float => bucket == 3,
        .ptr => bucket == 4,
        .int_like => bucket == 1 or bucket == 2 or bucket == 5 or bucket == 6,
        .wide_int_like => bucket == 2 or bucket == 6,
        .scalar => bucket >= 1 and bucket <= 4,
    };
}

pub fn CompiledTable(comptime rule_list: []const Rule) type {
    comptime {
        @setEvalBranchQuota(20_000_000);
        var built: [rule_list.len]CompiledRule = undefined;
        for (rule_list, 0..) |r, idx| {
            if (r.lhs != .node) @compileError("rule " ++ r.name ++ ": lhs root must be a node");
            var vars: [max_captures]bool = @splat(false);
            var consts: [max_const_captures]bool = @splat(false);
            var conds: [max_cond_captures]bool = @splat(false);
            const score = collectPat(r.lhs, &vars, &consts, &conds) + @as(u32, @intCast(r.guards.len));
            for (r.guards) |g| checkGuard(r.name, g, &vars, &consts, &conds);
            checkRhs(r.name, r.rhs, &vars, &consts, &conds);
            built[idx] = .{
                .rule = r,
                .specificity = score,
                .filter = makeFilter(r),
            };
        }
        var sorted: [rule_list.len]CompiledRule = undefined;
        var keys: [rule_list.len]u64 = undefined;
        for (built, 0..) |c, idx| {
            const op_key: u64 = @backingInt(c.rule.lhs.node.op);
            const spec_key: u64 = ~@as(u32, c.specificity);
            keys[idx] = (op_key << 48) | (spec_key << 16) | @as(u64, idx);
        }
        const final_keys = keys;
        for (built, final_keys, 0..) |c, key, idx| {
            var pos: usize = 0;
            for (final_keys, 0..) |other, j| {
                if (other < key or (other == key and j < idx)) pos += 1;
            }
            sorted[pos] = c;
        }
        var ranges: [Op.core_count][2]u16 = @splat(.{ 0, 0 });
        for (sorted, 0..) |c, idx| {
            const o = @backingInt(c.rule.lhs.node.op);
            if (ranges[o][1] == 0) ranges[o][0] = @intCast(idx);
            ranges[o][1] += 1;
        }
        var filters: [Op.core_count]OpFilter = @splat(.{});
        var child_buf: [rule_list.len * 2]OpChildMask = undefined;
        var child_len: usize = 0;
        for (0..Op.core_count) |o| {
            const start = ranges[o][0];
            const len = ranges[o][1];
            if (len == 0) continue;
            if (len > 64) @compileError("more than 64 rewrite rules for one op");
            var f: OpFilter = .{};
            f.all = if (len == 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(len)) - 1;
            f.commutes = sorted[start].filter.commutes_root;
            var a0_map: [Op.core_count]u64 = @splat(0);
            var a1_map: [Op.core_count]u64 = @splat(0);
            for (0..len) |bit| {
                const rf = sorted[start + bit].filter;
                const m: u64 = @as(u64, 1) << @intCast(bit);
                if (rf.preserves_facts) f.preserves_facts |= m;
                if (rf.allow_post_legalize) f.post_legalize |= m;
                if (!rf.same_args_root) f.not_same_args |= m;
                for (0..8) |bk| {
                    if (bucketMatches(rf.ty, @intCast(bk))) f.ty_masks[bk] |= m;
                }
                if (!f.commutes) {
                    if (rf.arg0_kind != .konst) f.const_a0_missing |= m;
                    if (rf.arg1_kind != .konst) f.const_a1_missing |= m;
                    if (rf.arg0_kind != .op) {
                        f.no_a0_op |= m;
                    } else {
                        const co = @backingInt(rf.arg0_op);
                        a0_map[co] |= m;
                        f.a0_relevant |= @as(u128, 1) << @intCast(co);
                    }
                    if (rf.arg1_kind != .op) {
                        f.no_a1_op |= m;
                    } else {
                        const co = @backingInt(rf.arg1_op);
                        a1_map[co] |= m;
                        f.a1_relevant |= @as(u128, 1) << @intCast(co);
                    }
                } else {
                    const c0 = rf.arg0_kind == .konst;
                    const c1 = rf.arg1_kind == .konst;
                    if (!c0 and !c1) f.const_a0_missing |= m;
                    if (!(c0 and c1)) f.const_a1_missing |= m;
                    const o0 = rf.arg0_kind == .op;
                    const o1 = rf.arg1_kind == .op;
                    if (!o0 and !o1) {
                        f.no_a0_op |= m;
                    } else if (o0 and !o1) {
                        const co = @backingInt(rf.arg0_op);
                        a0_map[co] |= m;
                        f.a0_relevant |= @as(u128, 1) << @intCast(co);
                    } else if (!o0 and o1) {
                        const co = @backingInt(rf.arg1_op);
                        a0_map[co] |= m;
                        f.a0_relevant |= @as(u128, 1) << @intCast(co);
                    } else {
                        f.both_op_comm |= m;
                        const co0 = @backingInt(rf.arg0_op);
                        const co1 = @backingInt(rf.arg1_op);
                        a0_map[co0] |= m;
                        f.a0_relevant |= @as(u128, 1) << @intCast(co0);
                        a1_map[co1] |= m;
                        f.a1_relevant |= @as(u128, 1) << @intCast(co1);
                    }
                }
            }
            if (f.commutes) f.no_a1_op = f.all & ~f.both_op_comm;
            f.a0_start = @intCast(child_len);
            for (0..Op.core_count) |co| {
                if (a0_map[co] != 0) {
                    child_buf[child_len] = .{ .op_bit = @as(u128, 1) << @intCast(co), .allow_mask = a0_map[co] };
                    child_len += 1;
                }
            }
            f.a0_len = @intCast(child_len - f.a0_start);
            f.a1_start = @intCast(child_len);
            for (0..Op.core_count) |co| {
                if (a1_map[co] != 0) {
                    child_buf[child_len] = .{ .op_bit = @as(u128, 1) << @intCast(co), .allow_mask = a1_map[co] };
                    child_len += 1;
                }
            }
            f.a1_len = @intCast(child_len - f.a1_start);
            filters[o] = f;
        }
        const final_sorted = sorted;
        const final_ranges = ranges;
        const final_filters = filters;
        var final_children: [child_len]OpChildMask = undefined;
        for (0..child_len) |i| final_children[i] = child_buf[i];
        const children_const = final_children;
        return struct {
            pub const entries = final_sorted;
            pub const op_ranges = final_ranges;
            pub const op_filters = final_filters;
            pub const child_masks = children_const;
        };
    }
}

pub fn candidateMask(
    comptime Table: type,
    enode: ENode,
    held: bool,
    post_legalize: bool,
    a_const: bool,
    b_const: bool,
    a_ops: u128,
    b_ops: u128,
) u64 {
    const f = Table.op_filters[@backingInt(enode.op)];
    var mask: u64 = f.ty_masks[typeBucket(enode.ty)];
    if (mask == 0) return 0;
    if (held) mask &= f.preserves_facts;
    if (post_legalize) mask &= f.post_legalize;
    if (enode.arity == 2 and enode.a != enode.b) mask &= f.not_same_args;
    if (mask == 0) return 0;
    if (!f.commutes) {
        if (!a_const) mask &= f.const_a0_missing;
        if (!b_const) mask &= f.const_a1_missing;
        if (mask == 0) return 0;
        if ((a_ops & f.a0_relevant) == 0) {
            mask &= f.no_a0_op;
        } else {
            var allow = f.no_a0_op;
            for (Table.child_masks[f.a0_start..][0..f.a0_len]) |cm| {
                if ((a_ops & cm.op_bit) != 0) allow |= cm.allow_mask;
            }
            mask &= allow;
        }
        if (mask == 0) return 0;
        if ((b_ops & f.a1_relevant) == 0) {
            mask &= f.no_a1_op;
        } else {
            var allow = f.no_a1_op;
            for (Table.child_masks[f.a1_start..][0..f.a1_len]) |cm| {
                if ((b_ops & cm.op_bit) != 0) allow |= cm.allow_mask;
            }
            mask &= allow;
        }
        return mask;
    }
    if (!a_const and !b_const) {
        mask &= f.const_a0_missing;
    } else if (!a_const or !b_const) {
        mask &= f.const_a1_missing;
    }
    if (mask == 0) return 0;
    const both_ops = a_ops | b_ops;
    if ((both_ops & f.a0_relevant) == 0) {
        mask &= f.no_a0_op;
    } else {
        var allow = f.no_a0_op;
        for (Table.child_masks[f.a0_start..][0..f.a0_len]) |cm| {
            if ((both_ops & cm.op_bit) != 0) allow |= cm.allow_mask;
        }
        mask &= allow;
    }
    if ((mask & f.both_op_comm) != 0) {
        var allow = f.no_a1_op;
        if ((both_ops & f.a1_relevant) != 0) {
            for (Table.child_masks[f.a1_start..][0..f.a1_len]) |cm| {
                if ((both_ops & cm.op_bit) != 0) allow |= cm.allow_mask;
            }
        }
        mask &= allow;
    }
    return mask;
}

pub const standard_rules = blk: {
    @setEvalBranchQuota(100_000);
    break :blk [_]Rule{
        .{
            .name = "add-zero",
            .lhs = pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "add-self-shl",
            .lhs = pnode(.add, .scalar_wide_int, &.{ v(0), v(0) }),
            .rhs = rnode(.shl, &.{ rvar(0), rconst(.one) }),
        },
        .{
            .name = "add-add-const",
            .lhs = pnode(.add, .scalar_wide_int, &.{ pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.add, &.{ rvar(0), rconst(.{ .add = .{ 0, 1 } }) }),
        },
        .{
            .name = "add-sub-const",
            .lhs = pnode(.add, .scalar_wide_int, &.{ pnode(.sub, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.add, &.{ rvar(0), rconst(.{ .sub = .{ 1, 0 } }) }),
        },
        .{
            .name = "add-sub-cancel",
            .lhs = pnode(.add, .scalar_wide_int, &.{ pnode(.sub, .scalar_wide_int, &.{ v(0), v(1) }), v(1) }),
            .rhs = rvar(0),
        },
        .{
            .name = "add-sub-add-cancel",
            .lhs = pnode(.add, .scalar_wide_int, &.{
                v(2),
                pnode(.sub, .scalar_wide_int, &.{ v(0), pnode(.add, .scalar_wide_int, &.{ v(1), v(2) }) }),
            }),
            .rhs = rnode(.sub, &.{ rvar(0), rvar(1) }),
            .preserves_facts = false,
        },
        .{
            .name = "add-sub-offset-cancel",
            .lhs = pnode(.add, .scalar_wide_int, &.{
                pnode(.sub, .scalar_wide_int, &.{
                    v(0),
                    pnode(.ptr_to_int, .scalar_wide_int, &.{pnode(.ptr_add, .ptr, &.{ v(1), v(2) })}),
                }),
                v(2),
            }),
            .guards = &.{.root_is_pointer_width},
            .rhs = rnode(.sub, &.{ rvar(0), rnode(.ptr_to_int, &.{rvar(1)}) }),
            .preserves_facts = false,
        },
        .{
            .name = "add-neg-rhs",
            .lhs = pnode(.add, .scalar_wide_int, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ k(0), v(1) }) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rnode(.sub, &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "add-not-one",
            .lhs = pnode(.add, .scalar_wide_int, &.{ pnode(.xor, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{ .{ .is_all_ones = 0 }, .{ .is_one = 1 } },
            .rhs = rnode(.sub, &.{ rconst(.zero), rvar(0) }),
        },
        .{
            .name = "add-disjoint-or-shl-lshr-rot",
            .lhs = pnode(.add, .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }), pnode(.lshr, .scalar_wide_int, &.{ v(0), k(1) }) }),
            .guards = &.{.{ .is_rotate_pair = .{ 0, 1 } }},
            .rhs = rnode(.rotr, &.{ rvar(0), rconst(.{ .mod_width = 1 }) }),
            .preserves_facts = false,
        },

        .{
            .name = "sub-zero",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "sub-self",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ v(0), v(0) }),
            .rhs = rconst(.zero),
        },
        .{
            .name = "sub-all-ones-not",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rnode(.xor, &.{ rvar(0), rconst(.all_ones) }),
        },
        .{
            .name = "sub-add-const",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.add, &.{ rvar(0), rconst(.{ .sub = .{ 0, 1 } }) }),
        },
        .{
            .name = "sub-sub-const",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ pnode(.sub, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.sub, &.{ rvar(0), rconst(.{ .add = .{ 0, 1 } }) }),
        },
        .{
            .name = "sub-const-sub-const",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ k(0), pnode(.sub, .scalar_wide_int, &.{ k(1), v(0) }) }),
            .rhs = rnode(.add, &.{ rvar(0), rconst(.{ .sub = .{ 0, 1 } }) }),
        },
        .{
            .name = "sub-const-add-const",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ k(0), pnode(.add, .scalar_wide_int, &.{ v(0), k(1) }) }),
            .rhs = rnode(.sub, &.{ rconst(.{ .sub = .{ 0, 1 } }), rvar(0) }),
        },
        .{
            .name = "sub-const-sub-rhs",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ k(0), pnode(.sub, .scalar_wide_int, &.{ v(0), k(1) }) }),
            .rhs = rnode(.sub, &.{ rconst(.{ .add = .{ 0, 1 } }), rvar(0) }),
        },
        .{
            .name = "sub-neg-sub",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ k(0), pnode(.sub, .scalar_wide_int, &.{ v(0), v(1) }) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rnode(.sub, &.{ rvar(1), rvar(0) }),
        },
        .{
            .name = "sub-neg-rhs",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ k(0), v(1) }) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rnode(.add, &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "sub-add-cancel",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ pnode(.add, .scalar_wide_int, &.{ v(0), v(1) }), v(1) }),
            .rhs = rvar(0),
        },
        .{
            .name = "sub-self-add",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ v(0), pnode(.add, .scalar_wide_int, &.{ v(0), v(1) }) }),
            .rhs = rnode(.sub, &.{ rconst(.zero), rvar(1) }),
        },
        .{
            .name = "sub-self-sub",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ v(0), v(1) }) }),
            .rhs = rvar(1),
        },

        .{
            .name = "mul-zero",
            .lhs = pnode(.mul, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "mul-one",
            .lhs = pnode(.mul, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_one = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "mul-neg-one",
            .lhs = pnode(.mul, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rnode(.sub, &.{ rconst(.zero), rvar(0) }),
            .preserves_facts = false,
        },
        .{
            .name = "mul-pow2-shl",
            .lhs = pnode(.mul, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_pow2_gt1 = 0 }},
            .rhs = rnode(.shl, &.{ rvar(0), rconst(.{ .log2 = 0 }) }),
        },
        .{
            .name = "mul-lea-2k-plus-1",
            .lhs = pnode(.mul, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_lea_mul = 0 }},
            .rhs = rnode(.add, &.{ rnode(.shl, &.{ rvar(0), rconst(.{ .log2_minus1 = 0 }) }), rvar(0) }),
        },
        .{
            .name = "mul-2k-minus-1",
            .lhs = pnode(.mul, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_pow2_minus1_gt3 = 0 }},
            .rhs = rnode(.sub, &.{ rnode(.shl, &.{ rvar(0), rconst(.{ .log2_plus1 = 0 }) }), rvar(0) }),
            .preserves_facts = false,
        },
        .{
            .name = "mul-mul-const",
            .lhs = pnode(.mul, .scalar_wide_int, &.{ pnode(.mul, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.mul, &.{ rvar(0), rconst(.{ .mul = .{ 0, 1 } }) }),
        },

        .{
            .name = "and-zero",
            .lhs = pnode(.@"and", .scalar_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "and-all-ones",
            .lhs = pnode(.@"and", .scalar_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "and-self",
            .lhs = pnode(.@"and", .int_like, &.{ v(0), v(0) }),
            .rhs = rvar(0),
        },
        .{
            .name = "and-and-const",
            .lhs = pnode(.@"and", .scalar_int, &.{ pnode(.@"and", .scalar_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.@"and", &.{ rvar(0), rconst(.{ .@"and" = .{ 0, 1 } }) }),
        },
        .{
            .name = "and-and-idem",
            .lhs = pnode(.@"and", .int_like, &.{ pnode(.@"and", .int_like, &.{ v(0), v(1) }), v(1) }),
            .rhs = rnode(.@"and", &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "and-absorb-or",
            .lhs = pnode(.@"and", .int_like, &.{ v(0), pnode(.@"or", .int_like, &.{ v(0), v(1) }) }),
            .rhs = rvar(0),
        },
        .{
            .name = "and-not-self",
            .lhs = pnode(.@"and", .scalar_int, &.{ v(0), pnode(.xor, .scalar_int, &.{ v(0), k(0) }) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "and-demorgan",
            .lhs = pnode(.@"and", .scalar_int, &.{ pnode(.xor, .scalar_int, &.{ v(0), k(0) }), pnode(.xor, .scalar_int, &.{ v(1), k(1) }) }),
            .guards = &.{ .{ .is_all_ones = 0 }, .{ .is_all_ones = 1 } },
            .rhs = rnode(.xor, &.{ rnode(.@"or", &.{ rvar(0), rvar(1) }), rconst(.all_ones) }),
            .preserves_facts = false,
        },
        .{
            .name = "and-or-disjoint-const",
            .lhs = pnode(.@"and", .scalar_int, &.{ pnode(.@"or", .scalar_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .const_and_zero = .{ 0, 1 } }},
            .rhs = rnode(.@"and", &.{ rvar(0), rconst(.{ .cap = 1 }) }),
        },
        .{
            .name = "and-xor-disjoint-const",
            .lhs = pnode(.@"and", .scalar_int, &.{ pnode(.xor, .scalar_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .const_and_zero = .{ 0, 1 } }},
            .rhs = rnode(.@"and", &.{ rvar(0), rconst(.{ .cap = 1 }) }),
        },
        .{
            .name = "and-zext-redundant-mask",
            .lhs = pnode(.@"and", .scalar_wide_int, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{.{ .const_covers_var_mask = .{ .konst = 0, .var_ = 0 } }},
            .rhs = rnode(.zext, &.{rvar(0)}),
        },
        .{
            .name = "and-zext-disjoint-mask",
            .lhs = pnode(.@"and", .scalar_wide_int, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{.{ .const_disjoint_var_mask = .{ .konst = 0, .var_ = 0 } }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "and-sext-low-mask",
            .lhs = pnode(.@"and", .scalar_wide_int, &.{ pnode(.sext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{.{ .const_eq_var_mask = .{ .konst = 0, .var_ = 0 } }},
            .rhs = rnode(.zext, &.{rvar(0)}),
        },
        .{
            .name = "and-lshr-redundant-mask",
            .lhs = pnode(.@"and", .scalar_wide_int, &.{ pnode(.lshr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .const_covers_lshr_bits = .{ .shift = 0, .mask = 1 } }},
            .rhs = rnode(.lshr, &.{ rvar(0), rconst(.{ .mod_width = 0 }) }),
        },
        .{
            .name = "and-shl-redundant-mask",
            .lhs = pnode(.@"and", .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .const_covers_shl_bits = .{ .shift = 0, .mask = 1 } }},
            .rhs = rnode(.shl, &.{ rvar(0), rconst(.{ .mod_width = 0 }) }),
        },

        .{
            .name = "or-zero",
            .lhs = pnode(.@"or", .scalar_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "or-all-ones",
            .lhs = pnode(.@"or", .scalar_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rconst(.all_ones),
        },
        .{
            .name = "or-self",
            .lhs = pnode(.@"or", .int_like, &.{ v(0), v(0) }),
            .rhs = rvar(0),
        },
        .{
            .name = "or-or-const",
            .lhs = pnode(.@"or", .scalar_int, &.{ pnode(.@"or", .scalar_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.@"or", &.{ rvar(0), rconst(.{ .@"or" = .{ 0, 1 } }) }),
        },
        .{
            .name = "or-or-idem",
            .lhs = pnode(.@"or", .int_like, &.{ pnode(.@"or", .int_like, &.{ v(0), v(1) }), v(1) }),
            .rhs = rnode(.@"or", &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "or-absorb-and",
            .lhs = pnode(.@"or", .int_like, &.{ v(0), pnode(.@"and", .int_like, &.{ v(0), v(1) }) }),
            .rhs = rvar(0),
        },
        .{
            .name = "or-not-self",
            .lhs = pnode(.@"or", .scalar_int, &.{ v(0), pnode(.xor, .scalar_int, &.{ v(0), k(0) }) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rconst(.all_ones),
        },
        .{
            .name = "or-demorgan",
            .lhs = pnode(.@"or", .scalar_int, &.{ pnode(.xor, .scalar_int, &.{ v(0), k(0) }), pnode(.xor, .scalar_int, &.{ v(1), k(1) }) }),
            .guards = &.{ .{ .is_all_ones = 0 }, .{ .is_all_ones = 1 } },
            .rhs = rnode(.xor, &.{ rnode(.@"and", &.{ rvar(0), rvar(1) }), rconst(.all_ones) }),
            .preserves_facts = false,
        },
        .{
            .name = "or-and-cover-const",
            .lhs = pnode(.@"or", .scalar_int, &.{ pnode(.@"and", .scalar_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .const_or_all_ones = .{ 0, 1 } }},
            .rhs = rnode(.@"or", &.{ rvar(0), rconst(.{ .cap = 1 }) }),
        },
        .{
            .name = "or-and-const-combine",
            .lhs = pnode(.@"or", .scalar_int, &.{ pnode(.@"and", .scalar_int, &.{ v(0), k(0) }), pnode(.@"and", .scalar_int, &.{ v(0), k(1) }) }),
            .rhs = rnode(.@"and", &.{ rvar(0), rconst(.{ .@"or" = .{ 0, 1 } }) }),
        },
        .{
            .name = "or-shl-lshr-rot-const",
            .lhs = pnode(.@"or", .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }), pnode(.lshr, .scalar_wide_int, &.{ v(0), k(1) }) }),
            .guards = &.{.{ .is_rotate_pair = .{ 0, 1 } }},
            .rhs = rnode(.rotr, &.{ rvar(0), rconst(.{ .mod_width = 1 }) }),
            .preserves_facts = false,
        },
        .{
            .name = "or-lshr-shl-rotr-var-zero",
            .lhs = pnode(.@"or", .scalar_wide_int, &.{ pnode(.lshr, .scalar_wide_int, &.{ v(0), v(1) }), pnode(.shl, .scalar_wide_int, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ k(0), v(1) }) }) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rnode(.rotr, &.{ rvar(0), rvar(1) }),
            .preserves_facts = false,
        },
        .{
            .name = "or-lshr-shl-rotr-var-width",
            .lhs = pnode(.@"or", .scalar_wide_int, &.{ pnode(.lshr, .scalar_wide_int, &.{ v(0), v(1) }), pnode(.shl, .scalar_wide_int, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ k(0), v(1) }) }) }),
            .guards = &.{.{ .is_width_const = 0 }},
            .rhs = rnode(.rotr, &.{ rvar(0), rvar(1) }),
            .preserves_facts = false,
        },
        .{
            .name = "or-shl-lshr-rotl-var-zero",
            .lhs = pnode(.@"or", .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), v(1) }), pnode(.lshr, .scalar_wide_int, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ k(0), v(1) }) }) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rnode(.rotl, &.{ rvar(0), rvar(1) }),
            .preserves_facts = false,
        },
        .{
            .name = "or-shl-lshr-rotl-var-width",
            .lhs = pnode(.@"or", .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), v(1) }), pnode(.lshr, .scalar_wide_int, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ k(0), v(1) }) }) }),
            .guards = &.{.{ .is_width_const = 0 }},
            .rhs = rnode(.rotl, &.{ rvar(0), rvar(1) }),
            .preserves_facts = false,
        },

        .{
            .name = "xor-zero",
            .lhs = pnode(.xor, .scalar_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "xor-self",
            .lhs = pnode(.xor, .scalar_int, &.{ v(0), v(0) }),
            .rhs = rconst(.zero),
        },
        .{
            .name = "xor-xor-const",
            .lhs = pnode(.xor, .scalar_int, &.{ pnode(.xor, .scalar_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.xor, &.{ rvar(0), rconst(.{ .xor = .{ 0, 1 } }) }),
        },
        .{
            .name = "xor-xor-cancel",
            .lhs = pnode(.xor, .int_like, &.{ pnode(.xor, .int_like, &.{ v(0), v(1) }), v(1) }),
            .rhs = rvar(0),
        },
        .{
            .name = "xor-not-self",
            .lhs = pnode(.xor, .scalar_int, &.{ v(0), pnode(.xor, .scalar_int, &.{ v(0), k(0) }) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rconst(.all_ones),
        },
        .{
            .name = "xor-icmp-invert",
            .lhs = pnode(.xor, .scalar_i1, &.{ picmp(0, &.{ v(0), v(1) }), k(0) }),
            .guards = &.{.{ .is_one = 0 }},
            .rhs = ricmp(.{ .inverted = 0 }, &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "xor-add-neg1-not",
            .lhs = pnode(.xor, .scalar_wide_int, &.{ pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{ .{ .is_all_ones = 0 }, .{ .is_all_ones = 1 } },
            .rhs = rnode(.sub, &.{ rconst(.zero), rvar(0) }),
        },
        .{
            .name = "xor-disjoint-shl-lshr-rot",
            .lhs = pnode(.xor, .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }), pnode(.lshr, .scalar_wide_int, &.{ v(0), k(1) }) }),
            .guards = &.{.{ .is_rotate_pair = .{ 0, 1 } }},
            .rhs = rnode(.rotr, &.{ rvar(0), rconst(.{ .mod_width = 1 }) }),
            .preserves_facts = false,
        },

        .{
            .name = "shl-zero-amt",
            .lhs = pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_shift_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "shl-zero-lhs",
            .lhs = pnode(.shl, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "shl-mod-amt",
            .lhs = pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_shift_ge_width = 0 }},
            .rhs = rnode(.shl, &.{ rvar(0), rconst(.{ .mod_width = 0 }) }),
        },
        .{
            .name = "shl-shl-sum",
            .lhs = pnode(.shl, .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .shift_sum_lt_width = .{ 0, 1 } }},
            .rhs = rnode(.shl, &.{ rvar(0), rconst(.{ .shift_sum = .{ 0, 1 } }) }),
        },
        .{
            .name = "shl-shl-zero",
            .lhs = pnode(.shl, .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .shift_sum_ge_width = .{ 0, 1 } }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "shl-lshr-same-and",
            .lhs = pnode(.shl, .scalar_wide_int, &.{ pnode(.lshr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{ .{ .const_eq = .{ 0, 1 } }, .{ .is_shift_nonzero = 0 }, .{ .shl_shr_mask_fits = 0 } },
            .rhs = rnode(.@"and", &.{ rvar(0), rconst(.{ .shl_mask = 0 }) }),
            .preserves_facts = false,
        },
        .{
            .name = "shl-ashr-same-and",
            .lhs = pnode(.shl, .scalar_wide_int, &.{ pnode(.ashr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{ .{ .const_eq = .{ 0, 1 } }, .{ .is_shift_nonzero = 0 }, .{ .shl_shr_mask_fits = 0 } },
            .rhs = rnode(.@"and", &.{ rvar(0), rconst(.{ .shl_mask = 0 }) }),
            .preserves_facts = false,
        },
        .{
            .name = "shl-add-const-distrib",
            .lhs = pnode(.shl, .scalar_wide_int, &.{ pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{ .{ .is_shift_nonzero = 1 }, .{ .var_not_const = 0 }, .{ .const_fits_i32 = 0 } },
            .rhs = rnode(.add, &.{ rnode(.shl, &.{ rvar(0), rconst(.{ .mod_width = 1 }) }), rconst(.{ .shl_const = .{ 0, 1 } }) }),
            .preserves_facts = false,
        },

        .{
            .name = "lshr-zero-amt",
            .lhs = pnode(.lshr, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_shift_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "lshr-zero-lhs",
            .lhs = pnode(.lshr, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "lshr-mod-amt",
            .lhs = pnode(.lshr, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_shift_ge_width = 0 }},
            .rhs = rnode(.lshr, &.{ rvar(0), rconst(.{ .mod_width = 0 }) }),
        },
        .{
            .name = "lshr-lshr-sum",
            .lhs = pnode(.lshr, .scalar_wide_int, &.{ pnode(.lshr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .shift_sum_lt_width = .{ 0, 1 } }},
            .rhs = rnode(.lshr, &.{ rvar(0), rconst(.{ .shift_sum = .{ 0, 1 } }) }),
        },
        .{
            .name = "lshr-lshr-zero",
            .lhs = pnode(.lshr, .scalar_wide_int, &.{ pnode(.lshr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .shift_sum_ge_width = .{ 0, 1 } }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "lshr-shl-same-and",
            .lhs = pnode(.lshr, .scalar_wide_int, &.{ pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{ .{ .const_eq = .{ 0, 1 } }, .{ .is_shift_nonzero = 0 }, .{ .lshr_shl_mask_fits = 0 } },
            .rhs = rnode(.@"and", &.{ rvar(0), rconst(.{ .lshr_mask = 0 }) }),
        },

        .{
            .name = "ashr-zero-amt",
            .lhs = pnode(.ashr, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_shift_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "ashr-zero-lhs",
            .lhs = pnode(.ashr, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "ashr-all-ones-lhs",
            .lhs = pnode(.ashr, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rconst(.all_ones),
        },
        .{
            .name = "ashr-mod-amt",
            .lhs = pnode(.ashr, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_shift_ge_width = 0 }},
            .rhs = rnode(.ashr, &.{ rvar(0), rconst(.{ .mod_width = 0 }) }),
        },
        .{
            .name = "ashr-ashr-sum",
            .lhs = pnode(.ashr, .scalar_wide_int, &.{ pnode(.ashr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .shift_sum_lt_width = .{ 0, 1 } }},
            .rhs = rnode(.ashr, &.{ rvar(0), rconst(.{ .shift_sum = .{ 0, 1 } }) }),
        },
        .{
            .name = "ashr-ashr-clamp",
            .lhs = pnode(.ashr, .scalar_wide_int, &.{ pnode(.ashr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .shift_sum_ge_width = .{ 0, 1 } }},
            .rhs = rnode(.ashr, &.{ rvar(0), rconst(.width_minus_1) }),
        },

        .{
            .name = "rotl-zero-amt",
            .lhs = pnode(.rotl, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_shift_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "rotl-zero-lhs",
            .lhs = pnode(.rotl, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "rotl-all-ones-lhs",
            .lhs = pnode(.rotl, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rconst(.all_ones),
        },
        .{
            .name = "rotl-rotl-combine",
            .lhs = pnode(.rotl, .scalar_wide_int, &.{ pnode(.rotl, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.rotl, &.{ rvar(0), rconst(.{ .rot_add = .{ 0, 1 } }) }),
        },
        .{
            .name = "rotl-rotr-combine",
            .lhs = pnode(.rotl, .scalar_wide_int, &.{ pnode(.rotr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.rotr, &.{ rvar(0), rconst(.{ .rot_sub = .{ 0, 1 } }) }),
        },

        .{
            .name = "rotr-zero-amt",
            .lhs = pnode(.rotr, .scalar_wide_int, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_shift_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "rotr-zero-lhs",
            .lhs = pnode(.rotr, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "rotr-all-ones-lhs",
            .lhs = pnode(.rotr, .scalar_wide_int, &.{ k(0), v(0) }),
            .guards = &.{.{ .is_all_ones = 0 }},
            .rhs = rconst(.all_ones),
        },
        .{
            .name = "rotr-rotr-combine",
            .lhs = pnode(.rotr, .scalar_wide_int, &.{ pnode(.rotr, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.rotr, &.{ rvar(0), rconst(.{ .rot_add = .{ 0, 1 } }) }),
        },
        .{
            .name = "rotr-rotl-combine",
            .lhs = pnode(.rotr, .scalar_wide_int, &.{ pnode(.rotl, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.rotr, &.{ rvar(0), rconst(.{ .rot_sub = .{ 1, 0 } }) }),
        },

        .{
            .name = "bswap-bswap",
            .lhs = pnode(.bswap, .wide_int_like, &.{pnode(.bswap, .wide_int_like, &.{v(0)})}),
            .rhs = rvar(0),
        },

        .{
            .name = "zext-zext",
            .lhs = pnode(.zext, .scalar_wide_int, &.{pnode(.zext, .scalar_wide_int, &.{v(0)})}),
            .rhs = rnode(.zext, &.{rvar(0)}),
        },
        .{
            .name = "sext-sext",
            .lhs = pnode(.sext, .scalar_wide_int, &.{pnode(.sext, .scalar_wide_int, &.{v(0)})}),
            .rhs = rnode(.sext, &.{rvar(0)}),
        },
        .{
            .name = "sext-zext",
            .lhs = pnode(.sext, .scalar_wide_int, &.{pnode(.zext, .scalar_wide_int, &.{v(0)})}),
            .rhs = rnode(.zext, &.{rvar(0)}),
        },
        .{
            .name = "trunc-trunc",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.trunc, .scalar_int, &.{v(0)})}),
            .rhs = rnode(.trunc, &.{rvar(0)}),
        },
        .{
            .name = "trunc-zext-same",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.zext, .scalar_wide_int, &.{v(0)})}),
            .guards = &.{.{ .var_same_type_as_root = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "trunc-zext-narrower",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.zext, .scalar_wide_int, &.{v(0)})}),
            .guards = &.{.{ .var_wider_than_root = 0 }},
            .rhs = rnode(.trunc, &.{rvar(0)}),
        },
        .{
            .name = "trunc-zext-wider",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.zext, .scalar_wide_int, &.{v(0)})}),
            .guards = &.{.{ .var_narrower_than_root = 0 }},
            .rhs = rnode(.zext, &.{rvar(0)}),
        },
        .{
            .name = "trunc-sext-same",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.sext, .scalar_wide_int, &.{v(0)})}),
            .guards = &.{.{ .var_same_type_as_root = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "trunc-sext-narrower",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.sext, .scalar_wide_int, &.{v(0)})}),
            .guards = &.{.{ .var_wider_than_root = 0 }},
            .rhs = rnode(.trunc, &.{rvar(0)}),
        },
        .{
            .name = "trunc-sext-wider",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.sext, .scalar_wide_int, &.{v(0)})}),
            .guards = &.{.{ .var_narrower_than_root = 0 }},
            .rhs = rnode(.sext, &.{rvar(0)}),
        },
        .{
            .name = "trunc-and-redundant",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.@"and", .scalar_wide_int, &.{ v(0), k(0) })}),
            .guards = &.{.{ .const_covers_root_mask = 0 }},
            .rhs = rnode(.trunc, &.{rvar(0)}),
        },
        .{
            .name = "trunc-and-zero",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.@"and", .scalar_wide_int, &.{ v(0), k(0) })}),
            .guards = &.{.{ .const_disjoint_root_mask = 0 }},
            .rhs = rconst(.zero),
        },
        .{
            .name = "trunc-or-disjoint",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.@"or", .scalar_wide_int, &.{ v(0), k(0) })}),
            .guards = &.{.{ .const_disjoint_root_mask = 0 }},
            .rhs = rnode(.trunc, &.{rvar(0)}),
        },
        .{
            .name = "trunc-or-cover",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.@"or", .scalar_wide_int, &.{ v(0), k(0) })}),
            .guards = &.{.{ .const_covers_root_mask = 0 }},
            .rhs = rconst(.all_ones),
        },
        .{
            .name = "trunc-xor-disjoint",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.xor, .scalar_wide_int, &.{ v(0), k(0) })}),
            .guards = &.{.{ .const_disjoint_root_mask = 0 }},
            .rhs = rnode(.trunc, &.{rvar(0)}),
        },
        .{
            .name = "trunc-shl-zero",
            .lhs = pnode(.trunc, .scalar_int, &.{pnode(.shl, .scalar_wide_int, &.{ v(0), k(0) })}),
            .guards = &.{.{ .const_shift_ge_root_bits = 0 }},
            .rhs = rconst(.zero),
        },

        .{
            .name = "bitcast-bitcast",
            .lhs = pnode(.bitcast, .any, &.{pnode(.bitcast, .any, &.{v(0)})}),
            .guards = &.{.{ .var_same_type_as_root = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "ptr-to-int-int-to-ptr",
            .lhs = pnode(.ptr_to_int, .scalar_wide_int, &.{pnode(.int_to_ptr, .ptr, &.{v(0)})}),
            .rhs = rvar(0),
        },
        .{
            .name = "fneg-fneg",
            .lhs = pnode(.fneg, .any, &.{pnode(.fneg, .any, &.{v(0)})}),
            .rhs = rvar(0),
        },
        .{
            .name = "fabs-fabs",
            .lhs = pnode(.fabs, .any, &.{pnode(.fabs, .any, &.{v(0)})}),
            .rhs = rnode(.fabs, &.{rvar(0)}),
        },
        .{
            .name = "fabs-fneg",
            .lhs = pnode(.fabs, .any, &.{pnode(.fneg, .any, &.{v(0)})}),
            .rhs = rnode(.fabs, &.{rvar(0)}),
        },

        .{
            .name = "ptr-add-zero",
            .lhs = pnode(.ptr_add, .ptr, &.{ v(0), k(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "ptr-add-ptr-add-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ pnode(.ptr_add, .ptr, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .const_no_u64_wrap = .{ 0, 1 } }},
            .rhs = rnode(.ptr_add, &.{ rvar(0), rconstTy(.{ .add = .{ 0, 1 } }, .i64) }),
        },
        .{
            .name = "ptr-add-ptr-add-const-wrap",
            .lhs = pnode(.ptr_add, .ptr, &.{ pnode(.ptr_add, .ptr, &.{ v(0), k(0) }), k(1) }),
            .rhs = rnode(.ptr_add, &.{ rvar(0), rconstTy(.{ .add = .{ 0, 1 } }, .i64) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-reassoc-inner-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ pnode(.ptr_add, .ptr, &.{ v(0), k(0) }), v(1) }),
            .guards = &.{ .{ .var_not_const = 1 }, .{ .is_nonzero = 0 }, .{ .const_fits_i32 = 0 } },
            .rhs = rnode(.ptr_add, &.{ rnode(.ptr_add, &.{ rvar(0), rvar(1) }), rconstTy(.{ .cap = 0 }, .i64) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-add-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ v(0), pnode(.add, .scalar_wide_int, &.{ v(1), k(0) }) }),
            .guards = &.{ .{ .var_not_const = 1 }, .{ .is_nonzero = 0 }, .{ .const_fits_i32 = 0 } },
            .rhs = rnode(.ptr_add, &.{ rnode(.ptr_add, &.{ rvar(0), rconstTy(.{ .cap = 0 }, .i64) }), rvar(1) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-sub-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ v(1), k(0) }) }),
            .guards = &.{ .{ .var_not_const = 1 }, .{ .is_nonzero = 0 }, .{ .const_neg_fits_i32 = 0 } },
            .rhs = rnode(.ptr_add, &.{ rnode(.ptr_add, &.{ rvar(0), rconstTy(.{ .neg = 0 }, .i64) }), rvar(1) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-shl-add-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ v(0), pnode(.shl, .scalar_wide_int, &.{ pnode(.add, .scalar_wide_int, &.{ v(1), k(0) }), k(1) }) }),
            .guards = &.{ .{ .var_not_const = 1 }, .{ .is_nonzero = 0 }, .{ .is_sib_shift = 1 }, .{ .const_shl_fits_i32 = .{ 0, 1 } } },
            .rhs = rnode(.ptr_add, &.{ rnode(.ptr_add, &.{ rvar(0), rconstTy(.{ .shl_const = .{ 0, 1 } }, .i64) }), rnodeTy(.shl, .i64, &.{ rvar(1), rconstTy(.{ .cap = 1 }, .i64) }) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-shl-sub-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ v(0), pnode(.shl, .scalar_wide_int, &.{ pnode(.sub, .scalar_wide_int, &.{ v(1), k(0) }), k(1) }) }),
            .guards = &.{ .{ .var_not_const = 1 }, .{ .is_nonzero = 0 }, .{ .is_sib_shift = 1 }, .{ .const_neg_shl_fits_i32 = .{ 0, 1 } } },
            .rhs = rnode(.ptr_add, &.{ rnode(.ptr_add, &.{ rvar(0), rconstTy(.{ .neg_shl_const = .{ 0, 1 } }, .i64) }), rnodeTy(.shl, .i64, &.{ rvar(1), rconstTy(.{ .cap = 1 }, .i64) }) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-wide-shl-add-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ v(0), pnode(.shl, .scalar_wide_int, &.{ pnode(.add, .scalar_wide_int, &.{ v(1), k(0) }), k(1) }) }),
            .guards = &.{ .{ .var_not_const = 1 }, .{ .is_nonzero = 0 }, .{ .is_wide_shift = 1 }, .{ .const_shl_fits_i32 = .{ 0, 1 } } },
            .rhs = rnode(.ptr_add, &.{ rnode(.ptr_add, &.{ rvar(0), rnodeTy(.shl, .i64, &.{ rvar(1), rconstTy(.{ .cap = 1 }, .i64) }) }), rconstTy(.{ .shl_const = .{ 0, 1 } }, .i64) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-wide-shl-sub-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ v(0), pnode(.shl, .scalar_wide_int, &.{ pnode(.sub, .scalar_wide_int, &.{ v(1), k(0) }), k(1) }) }),
            .guards = &.{ .{ .var_not_const = 1 }, .{ .is_nonzero = 0 }, .{ .is_wide_shift = 1 }, .{ .const_neg_shl_fits_i32 = .{ 0, 1 } } },
            .rhs = rnode(.ptr_add, &.{ rnode(.ptr_add, &.{ rvar(0), rnodeTy(.shl, .i64, &.{ rvar(1), rconstTy(.{ .cap = 1 }, .i64) }) }), rconstTy(.{ .neg_shl_const = .{ 0, 1 } }, .i64) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-const-offset-const",
            .lhs = pnode(.ptr_add, .ptr, &.{ pnode(.ptr_add, .ptr, &.{ pnode(.ptr_add, .ptr, &.{ v(0), k(0) }), v(1) }), k(1) }),
            .guards = &.{ .{ .var_not_const = 1 }, .{ .const_sum_fits_i32 = .{ 0, 1 } } },
            .rhs = rnode(.ptr_add, &.{ rnode(.ptr_add, &.{ rvar(0), rvar(1) }), rconstTy(.{ .add = .{ 0, 1 } }, .i64) }),
            .preserves_facts = false,
        },
        .{
            .name = "ptr-add-mul-scaled-lea",
            .lhs = pnode(.ptr_add, .ptr, &.{ v(0), pnode(.mul, .scalar_wide_int, &.{ v(1), k(0) }) }),
            .guards = &.{.{ .is_scaled_lea_mul = 0 }},
            .rhs = rnode(.ptr_add, &.{ rvar(0), rnodeTy(.shl, .i64, &.{ rnodeTy(.add, .i64, &.{ rnodeTy(.shl, .i64, &.{ rvar(1), rconstTy(.{ .scaled_lea_base_shift = 0 }, .i64) }), rvar(1) }), rconstTy(.{ .scaled_lea_shift = 0 }, .i64) }) }),
        },

        .{
            .name = "icmp-self-true",
            .lhs = picmp(0, &.{ v(0), v(0) }),
            .guards = &.{.{ .cond_reflexive_true = 0 }},
            .rhs = rconstTy(.one, .i1),
        },
        .{
            .name = "icmp-self-false",
            .lhs = picmp(0, &.{ v(0), v(0) }),
            .guards = &.{.{ .cond_reflexive_false = 0 }},
            .rhs = rconstTy(.zero, .i1),
        },
        .{
            .name = "icmp-ult-zero",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ult } }, .{ .is_zero = 0 } },
            .rhs = rconstTy(.zero, .i1),
        },
        .{
            .name = "icmp-uge-zero",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .uge } }, .{ .is_zero = 0 } },
            .rhs = rconstTy(.one, .i1),
        },
        .{
            .name = "icmp-ugt-max",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ugt } }, .{ .is_all_ones = 0 } },
            .rhs = rconstTy(.zero, .i1),
        },
        .{
            .name = "icmp-ule-max",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ule } }, .{ .is_all_ones = 0 } },
            .rhs = rconstTy(.one, .i1),
        },
        .{
            .name = "icmp-slt-min",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .slt } }, .{ .is_smin = 0 } },
            .rhs = rconstTy(.zero, .i1),
        },
        .{
            .name = "icmp-sge-min",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .sge } }, .{ .is_smin = 0 } },
            .rhs = rconstTy(.one, .i1),
        },
        .{
            .name = "icmp-sgt-max",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .sgt } }, .{ .is_smax = 0 } },
            .rhs = rconstTy(.zero, .i1),
        },
        .{
            .name = "icmp-sle-max",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .sle } }, .{ .is_smax = 0 } },
            .rhs = rconstTy(.one, .i1),
        },
        .{
            .name = "icmp-ule-zero",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ule } }, .{ .is_zero = 0 } },
            .rhs = ricmp(.{ .lit = .eq }, &.{ rvar(0), rconstTy(.zero, .var0) }),
        },
        .{
            .name = "icmp-ugt-zero",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ugt } }, .{ .is_zero = 0 } },
            .rhs = ricmp(.{ .lit = .ne }, &.{ rvar(0), rconstTy(.zero, .var0) }),
        },
        .{
            .name = "icmp-ult-one",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ult } }, .{ .is_one = 0 }, .{ .var_is_wide_int = 0 } },
            .rhs = ricmp(.{ .lit = .eq }, &.{ rvar(0), rconstTy(.zero, .var0) }),
            .preserves_facts = false,
        },
        .{
            .name = "icmp-uge-one",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .uge } }, .{ .is_one = 0 }, .{ .var_is_wide_int = 0 } },
            .rhs = ricmp(.{ .lit = .ne }, &.{ rvar(0), rconstTy(.zero, .var0) }),
            .preserves_facts = false,
        },
        .{
            .name = "icmp-i1-eq-one",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .eq } }, .{ .is_one = 0 } },
            .rhs = rvar(0),
        },
        .{
            .name = "icmp-i1-ne-zero",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .ne } }, .{ .is_zero = 0 } },
            .rhs = rvar(0),
        },
        .{
            .name = "icmp-i1-eq-zero",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .eq } }, .{ .is_zero = 0 } },
            .rhs = rnodeTy(.xor, .i1, &.{ rvar(0), rconstTy(.one, .i1) }),
        },
        .{
            .name = "icmp-i1-ne-one",
            .lhs = picmp(0, &.{ v(0), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .ne } }, .{ .is_one = 0 } },
            .rhs = rnodeTy(.xor, .i1, &.{ rvar(0), rconstTy(.one, .i1) }),
        },
        .{
            .name = "icmp-ne-zext-i1-zero",
            .lhs = picmp(0, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .ne } }, .{ .is_zero = 0 } },
            .rhs = rvar(0),
        },
        .{
            .name = "icmp-eq-zext-i1-one",
            .lhs = picmp(0, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .eq } }, .{ .is_one = 0 } },
            .rhs = rvar(0),
        },
        .{
            .name = "icmp-eq-zext-i1-zero",
            .lhs = picmp(0, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .eq } }, .{ .is_zero = 0 } },
            .rhs = rnodeTy(.xor, .i1, &.{ rvar(0), rconstTy(.one, .i1) }),
        },
        .{
            .name = "icmp-ne-zext-i1-one",
            .lhs = picmp(0, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .ne } }, .{ .is_one = 0 } },
            .rhs = rnodeTy(.xor, .i1, &.{ rvar(0), rconstTy(.one, .i1) }),
        },
        .{
            .name = "icmp-ne-sext-i1-zero",
            .lhs = picmp(0, &.{ pnode(.sext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .ne } }, .{ .is_zero = 0 } },
            .rhs = rvar(0),
        },
        .{
            .name = "icmp-eq-sext-i1-all-ones",
            .lhs = picmp(0, &.{ pnode(.sext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .eq } }, .{ .is_all_ones = 0 } },
            .rhs = rvar(0),
        },
        .{
            .name = "icmp-eq-sext-i1-zero",
            .lhs = picmp(0, &.{ pnode(.sext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .eq } }, .{ .is_zero = 0 } },
            .rhs = rnodeTy(.xor, .i1, &.{ rvar(0), rconstTy(.one, .i1) }),
        },
        .{
            .name = "icmp-ne-sext-i1-all-ones",
            .lhs = picmp(0, &.{ pnode(.sext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_i1 = 0 }, .{ .cond_eq = .{ .cap = 0, .want = .ne } }, .{ .is_all_ones = 0 } },
            .rhs = rnodeTy(.xor, .i1, &.{ rvar(0), rconstTy(.one, .i1) }),
        },
        .{
            .name = "icmp-zext-above-true",
            .lhs = picmp(0, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{.{ .icmp_zext_above_true = .{ .cond = 0, .var_ = 0, .konst = 0 } }},
            .rhs = rconstTy(.one, .i1),
        },
        .{
            .name = "icmp-zext-above-false",
            .lhs = picmp(0, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{.{ .icmp_zext_above_false = .{ .cond = 0, .var_ = 0, .konst = 0 } }},
            .rhs = rconstTy(.zero, .i1),
        },
        .{
            .name = "icmp-zext-shrink",
            .lhs = picmp(0, &.{ pnode(.zext, .scalar_wide_int, &.{v(0)}), k(0) }),
            .guards = &.{ .{ .var_is_wide_int = 0 }, .{ .icmp_zext_fits = .{ .cond = 0, .var_ = 0, .konst = 0 } } },
            .rhs = ricmp(.{ .to_unsigned = 0 }, &.{ rvar(0), rconstTy(.{ .cap = 0 }, .var0) }),
            .preserves_facts = false,
            .allow_post_legalize = false,
        },
        .{
            .name = "icmp-eq-ne-xor-const",
            .lhs = picmp(0, &.{ pnode(.xor, .scalar_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .cond_eq_or_ne = 0 }},
            .rhs = ricmp(.{ .cap = 0 }, &.{ rvar(0), rconstTy(.{ .xor = .{ 0, 1 } }, .var0) }),
        },
        .{
            .name = "icmp-eq-ne-add-const",
            .lhs = picmp(0, &.{ pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .cond_eq_or_ne = 0 }},
            .rhs = ricmp(.{ .cap = 0 }, &.{ rvar(0), rconstTy(.{ .sub = .{ 1, 0 } }, .var0) }),
        },
        .{
            .name = "icmp-eq-ne-sub-const",
            .lhs = picmp(0, &.{ pnode(.sub, .scalar_wide_int, &.{ v(0), k(0) }), k(1) }),
            .guards = &.{.{ .cond_eq_or_ne = 0 }},
            .rhs = ricmp(.{ .cap = 0 }, &.{ rvar(0), rconstTy(.{ .add = .{ 0, 1 } }, .var0) }),
        },
        .{
            .name = "icmp-eq-ne-sub-zero",
            .lhs = picmp(0, &.{ pnode(.sub, .scalar_wide_int, &.{ v(0), v(1) }), k(0) }),
            .guards = &.{ .{ .cond_eq_or_ne = 0 }, .{ .is_zero = 0 } },
            .rhs = ricmp(.{ .cap = 0 }, &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "icmp-eq-ne-xor-zero",
            .lhs = picmp(0, &.{ pnode(.xor, .scalar_int, &.{ v(0), v(1) }), k(0) }),
            .guards = &.{ .{ .cond_eq_or_ne = 0 }, .{ .is_zero = 0 } },
            .rhs = ricmp(.{ .cap = 0 }, &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "icmp-uge-self-add-const",
            .lhs = picmp(0, &.{ v(0), pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .uge } }, .{ .is_nonzero = 0 } },
            .rhs = ricmp(.{ .lit = .uge }, &.{ rvar(0), rconstTy(.{ .neg = 0 }, .var0) }),
        },
        .{
            .name = "icmp-ult-self-add-const",
            .lhs = picmp(0, &.{ v(0), pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ult } }, .{ .is_nonzero = 0 } },
            .rhs = ricmp(.{ .lit = .ult }, &.{ rvar(0), rconstTy(.{ .neg = 0 }, .var0) }),
        },
        .{
            .name = "icmp-ule-add-const-self",
            .lhs = picmp(0, &.{ pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }), v(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ule } }, .{ .is_nonzero = 0 } },
            .rhs = ricmp(.{ .lit = .uge }, &.{ rvar(0), rconstTy(.{ .neg = 0 }, .var0) }),
        },
        .{
            .name = "icmp-ugt-add-const-self",
            .lhs = picmp(0, &.{ pnode(.add, .scalar_wide_int, &.{ v(0), k(0) }), v(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ugt } }, .{ .is_nonzero = 0 } },
            .rhs = ricmp(.{ .lit = .ult }, &.{ rvar(0), rconstTy(.{ .neg = 0 }, .var0) }),
        },
        .{
            .name = "icmp-ule-self-sub-const",
            .lhs = picmp(0, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ v(0), k(0) }) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ule } }, .{ .is_nonzero = 0 } },
            .rhs = ricmp(.{ .lit = .ult }, &.{ rvar(0), rconstTy(.{ .cap = 0 }, .var0) }),
        },
        .{
            .name = "icmp-ugt-self-sub-const",
            .lhs = picmp(0, &.{ v(0), pnode(.sub, .scalar_wide_int, &.{ v(0), k(0) }) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ugt } }, .{ .is_nonzero = 0 } },
            .rhs = ricmp(.{ .lit = .uge }, &.{ rvar(0), rconstTy(.{ .cap = 0 }, .var0) }),
        },
        .{
            .name = "icmp-uge-sub-const-self",
            .lhs = picmp(0, &.{ pnode(.sub, .scalar_wide_int, &.{ v(0), k(0) }), v(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .uge } }, .{ .is_nonzero = 0 } },
            .rhs = ricmp(.{ .lit = .ult }, &.{ rvar(0), rconstTy(.{ .cap = 0 }, .var0) }),
        },
        .{
            .name = "icmp-ult-sub-const-self",
            .lhs = picmp(0, &.{ pnode(.sub, .scalar_wide_int, &.{ v(0), k(0) }), v(0) }),
            .guards = &.{ .{ .cond_eq = .{ .cap = 0, .want = .ult } }, .{ .is_nonzero = 0 } },
            .rhs = ricmp(.{ .lit = .uge }, &.{ rvar(0), rconstTy(.{ .cap = 0 }, .var0) }),
        },
        .{
            .name = "sub-or-and-xor",
            .lhs = pnode(.sub, .scalar_wide_int, &.{ pnode(.@"or", .scalar_wide_int, &.{ v(0), v(1) }), pnode(.@"and", .scalar_wide_int, &.{ v(0), v(1) }) }),
            .rhs = rnode(.xor, &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "add-xor-and-or",
            .lhs = pnode(.add, .scalar_wide_int, &.{ pnode(.xor, .scalar_wide_int, &.{ v(0), v(1) }), pnode(.@"and", .scalar_wide_int, &.{ v(0), v(1) }) }),
            .rhs = rnode(.@"or", &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "add-or-and-add",
            .lhs = pnode(.add, .scalar_wide_int, &.{ pnode(.@"or", .scalar_wide_int, &.{ v(0), v(1) }), pnode(.@"and", .scalar_wide_int, &.{ v(0), v(1) }) }),
            .rhs = rnode(.add, &.{ rvar(0), rvar(1) }),
        },

        .{
            .name = "select-true",
            .lhs = pnode(.select, .scalar, &.{ k(0), v(0), v(1) }),
            .guards = &.{.{ .is_one = 0 }},
            .rhs = rvar(0),
        },
        .{
            .name = "select-false",
            .lhs = pnode(.select, .scalar, &.{ k(0), v(0), v(1) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rvar(1),
        },
        .{
            .name = "select-same",
            .lhs = pnode(.select, .any, &.{ v(0), v(1), v(1) }),
            .rhs = rvar(1),
        },
        .{
            .name = "select-not-cond",
            .lhs = pnode(.select, .scalar, &.{ pnode(.xor, .scalar_i1, &.{ v(0), k(0) }), v(1), v(2) }),
            .guards = &.{.{ .is_one = 0 }},
            .rhs = rnode(.select, &.{ rvar(0), rvar(2), rvar(1) }),
        },
        .{
            .name = "select-i1-id",
            .lhs = pnode(.select, .scalar_i1, &.{ v(0), k(0), k(1) }),
            .guards = &.{ .{ .is_one = 0 }, .{ .is_zero = 1 } },
            .rhs = rvar(0),
        },
        .{
            .name = "select-i1-not",
            .lhs = pnode(.select, .scalar_i1, &.{ v(0), k(0), k(1) }),
            .guards = &.{ .{ .is_zero = 0 }, .{ .is_one = 1 } },
            .rhs = rnode(.xor, &.{ rvar(0), rconst(.one) }),
        },
        .{
            .name = "select-i1-or",
            .lhs = pnode(.select, .scalar_i1, &.{ v(0), k(0), v(1) }),
            .guards = &.{.{ .is_one = 0 }},
            .rhs = rnode(.@"or", &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "select-i1-and",
            .lhs = pnode(.select, .scalar_i1, &.{ v(0), v(1), k(0) }),
            .guards = &.{.{ .is_zero = 0 }},
            .rhs = rnode(.@"and", &.{ rvar(0), rvar(1) }),
        },
        .{
            .name = "select-1-0-zext",
            .lhs = pnode(.select, .scalar_wide_int, &.{ v(0), k(0), k(1) }),
            .guards = &.{ .{ .is_one = 0 }, .{ .is_zero = 1 } },
            .rhs = rnode(.zext, &.{rvar(0)}),
        },
        .{
            .name = "select-0-1-zext-not",
            .lhs = pnode(.select, .scalar_wide_int, &.{ v(0), k(0), k(1) }),
            .guards = &.{ .{ .is_zero = 0 }, .{ .is_one = 1 } },
            .rhs = rnode(.zext, &.{rnodeTy(.xor, .i1, &.{ rvar(0), rconstTy(.one, .i1) })}),
        },
        .{
            .name = "select-neg1-0-sext",
            .lhs = pnode(.select, .scalar_wide_int, &.{ v(0), k(0), k(1) }),
            .guards = &.{ .{ .is_all_ones = 0 }, .{ .is_zero = 1 } },
            .rhs = rnode(.sub, &.{ rconst(.zero), rnode(.zext, &.{rvar(0)}) }),
            .preserves_facts = false,
        },
        .{
            .name = "select-0-neg1-sext-not",
            .lhs = pnode(.select, .scalar_wide_int, &.{ v(0), k(0), k(1) }),
            .guards = &.{ .{ .is_zero = 0 }, .{ .is_all_ones = 1 } },
            .rhs = rnode(.sub, &.{ rconst(.zero), rnode(.zext, &.{rnodeTy(.xor, .i1, &.{ rvar(0), rconstTy(.one, .i1) })}) }),
            .preserves_facts = false,
        },
        .{
            .name = "select-same-cond-true",
            .lhs = pnode(.select, .scalar, &.{ v(0), pnode(.select, .scalar, &.{ v(0), v(1), v(2) }), v(3) }),
            .rhs = rnode(.select, &.{ rvar(0), rvar(1), rvar(3) }),
        },
        .{
            .name = "select-same-cond-false",
            .lhs = pnode(.select, .scalar, &.{ v(0), v(1), pnode(.select, .scalar, &.{ v(0), v(2), v(3) }) }),
            .rhs = rnode(.select, &.{ rvar(0), rvar(1), rvar(3) }),
        },
        .{
            .name = "select-icmp-eq-self",
            .lhs = pnode(.select, .scalar_int, &.{ picmp(0, &.{ v(0), v(1) }), v(1), v(0) }),
            .guards = &.{.{ .cond_eq = .{ .cap = 0, .want = .eq } }},
            .rhs = rvar(0),
        },
        .{
            .name = "select-icmp-ne-self",
            .lhs = pnode(.select, .scalar_int, &.{ picmp(0, &.{ v(0), v(1) }), v(0), v(1) }),
            .guards = &.{.{ .cond_eq = .{ .cap = 0, .want = .ne } }},
            .rhs = rvar(0),
        },
    };
};

pub const Standard = CompiledTable(&standard_rules);

fn signedMaxOf(ty: Type) u64 {
    return ty.mask() >> 1;
}

fn signedMinOf(ty: Type) u64 {
    const n = ty.bits();
    if (n == 0) return 0;
    return @as(u64, 1) << @intCast(n - 1);
}

fn fitsSignedI32(bits: u64, ty: Type) bool {
    const s = function_mod.signExtend(bits, ty);
    return s >= std.math.minInt(i32) and s <= std.math.maxInt(i32);
}

pub fn evalGuard(ctx: anytype, g: Guard, caps: *const Captures) bool {
    return switch (g) {
        .root_is_pointer_width => ctx.pointerBits() == caps.root_ty.bits(),
        .is_zero => |c| caps.consts[c] == 0,
        .is_one => |c| caps.consts[c] == 1,
        .is_all_ones => |c| caps.consts[c] == caps.const_types[c].mask(),
        .is_nonzero => |c| caps.consts[c] != 0,
        .is_not_all_ones => |c| caps.consts[c] != caps.const_types[c].mask(),
        .is_pow2_gt1 => |c| caps.consts[c] > 1 and std.math.isPowerOfTwo(caps.consts[c]),
        .is_lea_mul => |c| caps.consts[c] == 3 or caps.consts[c] == 5 or caps.consts[c] == 9,
        .is_scaled_lea_mul => |c| blk: {
            const val = caps.consts[c];
            break :blk val == 12 or val == 20 or val == 24 or val == 36 or val == 40 or val == 72;
        },
        .is_pow2_minus1_gt3 => |c| blk: {
            const val = caps.consts[c];
            break :blk val == 7 or val == 15 or val == 31;
        },
        .is_shift_zero => |c| (caps.consts[c] & (caps.const_types[c].bits() - 1)) == 0,
        .is_shift_nonzero => |c| (caps.consts[c] & (caps.const_types[c].bits() - 1)) != 0,
        .is_shift_ge_width => |c| caps.consts[c] >= caps.const_types[c].bits(),
        .shift_sum_lt_width => |pair| blk: {
            const w: u64 = caps.root_ty.bits();
            const k1 = caps.consts[pair[0]] & (w - 1);
            const k2 = caps.consts[pair[1]] & (w - 1);
            break :blk k1 + k2 < w;
        },
        .shift_sum_ge_width => |pair| blk: {
            const w: u64 = caps.root_ty.bits();
            const k1 = caps.consts[pair[0]] & (w - 1);
            const k2 = caps.consts[pair[1]] & (w - 1);
            break :blk k1 + k2 >= w;
        },
        .is_rotate_pair => |pair| blk: {
            const w: u64 = caps.root_ty.bits();
            const k1 = caps.consts[pair[0]] & (w - 1);
            const k2 = caps.consts[pair[1]] & (w - 1);
            break :blk k1 != 0 and k1 + k2 == w;
        },
        .is_width_const => |c| (caps.consts[c] & caps.const_types[c].mask()) == (@as(u64, caps.const_types[c].bits()) & caps.const_types[c].mask()),
        .is_smin => |c| caps.consts[c] == signedMinOf(caps.const_types[c]),
        .is_smax => |c| caps.consts[c] == signedMaxOf(caps.const_types[c]),
        .const_eq => |pair| caps.consts[pair[0]] == caps.consts[pair[1]],
        .const_and_zero => |pair| (caps.consts[pair[0]] & caps.consts[pair[1]]) == 0,
        .const_or_all_ones => |pair| ((caps.consts[pair[0]] | caps.consts[pair[1]]) & caps.root_ty.mask()) == caps.root_ty.mask(),
        .cond_eq => |e| caps.conds[e.cap] == e.want,
        .cond_eq_or_ne => |c| caps.conds[c] == .eq or caps.conds[c] == .ne,
        .cond_reflexive_true => |c| switch (caps.conds[c]) {
            .eq, .ule, .uge, .sle, .sge => true,
            else => false,
        },
        .cond_reflexive_false => |c| switch (caps.conds[c]) {
            .ne, .ult, .ugt, .slt, .sgt => true,
            else => false,
        },
        .var_eq_type => |pair| ctx.classType(caps.vars[pair[0]]) == ctx.classType(caps.vars[pair[1]]),
        .var_same_type_as_root => |idx| ctx.classType(caps.vars[idx]) == caps.root_ty,
        .var_wider_than_root => |idx| ctx.classType(caps.vars[idx]).bits() > caps.root_ty.bits(),
        .var_narrower_than_root => |idx| ctx.classType(caps.vars[idx]).bits() < caps.root_ty.bits(),
        .var_is_i1 => |idx| ctx.classType(caps.vars[idx]) == .i1,
        .var_is_scalar_int => |idx| ctx.classType(caps.vars[idx]).isInt(),
        .var_is_wide_int => |idx| ctx.classType(caps.vars[idx]).isWideInt(),
        .const_covers_var_mask => |e| blk: {
            const m = ctx.classType(caps.vars[e.var_]).mask();
            break :blk (caps.consts[e.konst] & m) == m;
        },
        .const_disjoint_var_mask => |e| blk: {
            const m = ctx.classType(caps.vars[e.var_]).mask();
            break :blk (caps.consts[e.konst] & m) == 0;
        },
        .const_eq_var_mask => |e| caps.consts[e.konst] == ctx.classType(caps.vars[e.var_]).mask(),
        .const_covers_root_mask => |c| (caps.consts[c] & caps.root_ty.mask()) == caps.root_ty.mask(),
        .const_disjoint_root_mask => |c| (caps.consts[c] & caps.root_ty.mask()) == 0,
        .const_shift_ge_root_bits => |c| (caps.consts[c] & (caps.const_types[c].bits() - 1)) >= caps.root_ty.bits(),
        .lshr_shl_mask_fits => |c| blk: {
            const w: u64 = caps.root_ty.bits();
            const shift: u6 = @intCast(caps.consts[c] & (w - 1));
            const m = caps.root_ty.mask() >> shift;
            break :blk m <= std.math.maxInt(i32);
        },
        .shl_shr_mask_fits => |c| blk: {
            const w: u64 = caps.root_ty.bits();
            const shift: u6 = @intCast(caps.consts[c] & (w - 1));
            const m = (caps.root_ty.mask() << shift) & caps.root_ty.mask();
            break :blk fitsSignedI32(m, caps.root_ty);
        },
        .const_covers_lshr_bits => |e| blk: {
            const w: u64 = caps.root_ty.bits();
            const shift: u6 = @intCast(caps.consts[e.shift] & (w - 1));
            const active = caps.root_ty.mask() >> shift;
            break :blk (caps.consts[e.mask] & active) == active;
        },
        .const_covers_shl_bits => |e| blk: {
            const w: u64 = caps.root_ty.bits();
            const shift: u6 = @intCast(caps.consts[e.shift] & (w - 1));
            const active = (caps.root_ty.mask() << shift) & caps.root_ty.mask();
            break :blk (caps.consts[e.mask] & active) == active;
        },
        .var_not_const => |idx| ctx.classConst(caps.vars[idx]) == null,
        .const_fits_i32 => |c| fitsSignedI32(caps.consts[c], caps.const_types[c]),
        .const_neg_fits_i32 => |c| fitsSignedI32((0 -% caps.consts[c]) & caps.const_types[c].mask(), caps.const_types[c]),
        .is_sib_shift => |c| blk: {
            const w = caps.const_types[c].bits();
            const s = caps.consts[c] & (w - 1);
            break :blk s >= 1 and s <= 3;
        },
        .is_wide_shift => |c| blk: {
            const w = caps.const_types[c].bits();
            const s = caps.consts[c] & (w - 1);
            break :blk s >= 4 and s <= 6;
        },
        .const_shl_fits_i32 => |p| blk: {
            const ct = caps.const_types[p[0]];
            if (ct != .i64) break :blk false;
            const shift: u6 = @intCast(caps.consts[p[1]] & 63);
            break :blk fitsSignedI32(caps.consts[p[0]] << shift, .i64);
        },
        .const_neg_shl_fits_i32 => |p| blk: {
            const ct = caps.const_types[p[0]];
            if (ct != .i64) break :blk false;
            const shift: u6 = @intCast(caps.consts[p[1]] & 63);
            break :blk fitsSignedI32(0 -% (caps.consts[p[0]] << shift), .i64);
        },
        .const_sum_fits_i32 => |p| blk: {
            if (caps.const_types[p[0]] != .i64 or caps.const_types[p[1]] != .i64) break :blk false;
            break :blk fitsSignedI32(caps.consts[p[0]] +% caps.consts[p[1]], .i64);
        },
        .const_no_u64_wrap => |pair| (@as(u128, caps.consts[pair[0]]) + @as(u128, caps.consts[pair[1]])) <= std.math.maxInt(u64),
        .icmp_zext_fits => |e| blk: {
            const vt = ctx.classType(caps.vars[e.var_]);
            break :blk caps.consts[e.konst] <= vt.mask();
        },
        .icmp_zext_above_true => |e| blk: {
            const vt = ctx.classType(caps.vars[e.var_]);
            const ct = caps.const_types[e.konst];
            const val = caps.consts[e.konst];
            if (val <= vt.mask()) break :blk false;
            const neg = val > signedMaxOf(ct);
            break :blk switch (caps.conds[e.cond]) {
                .ne, .ult, .ule => true,
                .slt, .sle => !neg,
                .sgt, .sge => neg,
                else => false,
            };
        },
        .icmp_zext_above_false => |e| blk: {
            const vt = ctx.classType(caps.vars[e.var_]);
            const ct = caps.const_types[e.konst];
            const val = caps.consts[e.konst];
            if (val <= vt.mask()) break :blk false;
            const neg = val > signedMaxOf(ct);
            break :blk switch (caps.conds[e.cond]) {
                .eq, .ugt, .uge => true,
                .sgt, .sge => !neg,
                .slt, .sle => neg,
                else => false,
            };
        },
    };
}

pub fn evalImm(expr: ImmExpr, ty: Type, caps: *const Captures) u64 {
    const mask = ty.mask();
    const w: u64 = ty.bits();
    const raw: u64 = switch (expr) {
        .zero => 0,
        .one => 1,
        .all_ones => mask,
        .width_minus_1 => w - 1,
        .cap => |c| caps.consts[c],
        .add => |p| caps.consts[p[0]] +% caps.consts[p[1]],
        .sub => |p| caps.consts[p[0]] -% caps.consts[p[1]],
        .mul => |p| caps.consts[p[0]] *% caps.consts[p[1]],
        .@"and" => |p| caps.consts[p[0]] & caps.consts[p[1]],
        .@"or" => |p| caps.consts[p[0]] | caps.consts[p[1]],
        .xor => |p| caps.consts[p[0]] ^ caps.consts[p[1]],
        .not => |c| ~caps.consts[c],
        .neg => |c| 0 -% caps.consts[c],
        .log2 => |c| std.math.log2_int(u64, caps.consts[c]),
        .log2_minus1 => |c| std.math.log2_int(u64, caps.consts[c] - 1),
        .log2_plus1 => |c| std.math.log2_int(u64, caps.consts[c] + 1),
        .mod_width => |c| caps.consts[c] & (w - 1),
        .shift_sum => |p| (caps.consts[p[0]] & (w - 1)) + (caps.consts[p[1]] & (w - 1)),
        .rot_add => |p| ((caps.consts[p[0]] & (w - 1)) + (caps.consts[p[1]] & (w - 1))) & (w - 1),
        .rot_sub => |p| ((caps.consts[p[0]] & (w - 1)) -% (caps.consts[p[1]] & (w - 1))) & (w - 1),
        .shl_const => |p| caps.consts[p[0]] << @intCast(caps.consts[p[1]] & (w - 1)),
        .neg_shl_const => |p| 0 -% (caps.consts[p[0]] << @intCast(caps.consts[p[1]] & (w - 1))),
        .lshr_mask => |c| mask >> @intCast(caps.consts[c] & (w - 1)),
        .shl_mask => |c| mask << @intCast(caps.consts[c] & (w - 1)),
        .width_sub_mod => |c| (w - (caps.consts[c] & (w - 1))) & (w - 1),
        .scaled_lea_shift => |c| @ctz(caps.consts[c]),
        .scaled_lea_base_shift => |c| std.math.log2_int(u64, (caps.consts[c] >> @intCast(@ctz(caps.consts[c]))) - 1),
    };
    return raw & mask;
}

pub fn evalTy(ctx: anytype, expr: TyExpr, caps: *const Captures) Type {
    return switch (expr) {
        .root => caps.root_ty,
        .i1 => .i1,
        .i64 => .i64,
        .ptr => .ptr,
        .var0 => ctx.classType(caps.vars[0]),
        .var1 => ctx.classType(caps.vars[1]),
    };
}

pub fn evalCond(expr: CondExpr, caps: *const Captures) u8 {
    return switch (expr) {
        .none => 0,
        .lit => |c| @backingInt(c),
        .cap => |idx| @backingInt(caps.conds[idx]),
        .inverted => |idx| @backingInt(caps.conds[idx].inverted()),
        .swapped => |idx| @backingInt(caps.conds[idx].swapped()),
        .to_unsigned => |idx| @backingInt(switch (caps.conds[idx]) {
            .slt => IntCond.ult,
            .sle => IntCond.ule,
            .sgt => IntCond.ugt,
            .sge => IntCond.uge,
            else => |other| other,
        }),
    };
}

fn matchPat(ctx: anytype, pat: *const Pat, cid: u32, caps: *Captures) bool {
    switch (pat.*) {
        .any => |idx| {
            if (caps.vars[idx] != none) return caps.vars[idx] == cid;
            caps.vars[idx] = cid;
            return true;
        },
        .konst => |idx| {
            const val = ctx.classConst(cid) orelse return false;
            const ty = ctx.classType(cid);
            if (!ty.isInt()) return false;
            if (caps.const_seen[idx]) return caps.consts[idx] == val and caps.const_types[idx] == ty;
            caps.consts[idx] = val;
            caps.const_types[idx] = ty;
            caps.const_seen[idx] = true;
            return true;
        },
        .node => |*n| {
            if (!n.ty.matches(ctx.classType(cid))) return false;
            var buf: [8]ENode = undefined;
            const list = ctx.classNodesBuf(cid, &buf);
            for (list) |enode| {
                const saved = caps.*;
                if (matchNode(ctx, n, enode, caps)) return true;
                caps.* = saved;
            }
            return false;
        },
    }
}

pub fn matchNode(ctx: anytype, pat: *const Pat.Node, enode: ENode, caps: *Captures) bool {
    if (enode.op != pat.op) return false;
    if (!pat.ty.matches(enode.ty)) return false;
    if (enode.arity != pat.args.len) return false;
    const saved = caps.*;
    if (pat.cond) |c| {
        const cond = enode.intCond();
        if (caps.cond_seen[c]) {
            if (caps.conds[c] != cond) return false;
        } else {
            caps.conds[c] = cond;
            caps.cond_seen[c] = true;
        }
    }
    var ok = true;
    for (pat.args, 0..) |*arg, idx| {
        if (!matchPat(ctx, arg, enode.operand(@intCast(idx)), caps)) {
            ok = false;
            break;
        }
    }
    if (ok) return true;
    if (pat.args.len == 2 and (isCommutative(enode.op) or enode.op == .icmp)) {
        caps.* = saved;
        if (pat.cond) |c| {
            const cond = enode.intCond().swapped();
            if (caps.cond_seen[c]) {
                if (caps.conds[c] != cond) return false;
            } else {
                caps.conds[c] = cond;
                caps.cond_seen[c] = true;
            }
        }
        if (matchPat(ctx, &pat.args[0], enode.b, caps) and matchPat(ctx, &pat.args[1], enode.a, caps)) return true;
    }
    caps.* = saved;
    return false;
}

pub fn quickFilter(ctx: anytype, filter: RootFilter, enode: ENode, held: bool, post_legalize: bool) bool {
    if (held and !filter.preserves_facts) return false;
    if (post_legalize and !filter.allow_post_legalize) return false;
    if (!filter.ty.matches(enode.ty)) return false;
    if (filter.same_args_root and enode.a != enode.b) return false;
    if (!filter.commutes_root) {
        if (filter.arg0_kind == .konst and ctx.classConst(enode.a) == null) return false;
        if (filter.arg1_kind == .konst and ctx.classConst(enode.b) == null) return false;
        if (filter.arg0_kind == .op and !ctx.classHasOp(enode.a, filter.arg0_op)) return false;
        if (filter.arg1_kind == .op and !ctx.classHasOp(enode.b, filter.arg1_op)) return false;
    } else {
        if (filter.arg0_kind == .konst and filter.arg1_kind == .konst) {
            if (ctx.classConst(enode.a) == null or ctx.classConst(enode.b) == null) return false;
        } else if (filter.arg0_kind == .konst or filter.arg1_kind == .konst) {
            if (ctx.classConst(enode.a) == null and ctx.classConst(enode.b) == null) return false;
        }
        if (filter.arg0_kind == .op and filter.arg1_kind == .op) {
            const direct = ctx.classHasOp(enode.a, filter.arg0_op) and ctx.classHasOp(enode.b, filter.arg1_op);
            const swapped = ctx.classHasOp(enode.b, filter.arg0_op) and ctx.classHasOp(enode.a, filter.arg1_op);
            if (!direct and !swapped) return false;
        } else if (filter.arg0_kind == .op) {
            if (!ctx.classHasOp(enode.a, filter.arg0_op) and !ctx.classHasOp(enode.b, filter.arg0_op)) return false;
        } else if (filter.arg1_kind == .op) {
            if (!ctx.classHasOp(enode.a, filter.arg1_op) and !ctx.classHasOp(enode.b, filter.arg1_op)) return false;
        }
    }
    return true;
}

pub fn legalOnTarget(target: ?*const legal.Target, op: Op, ty: Type, arg0_ty: Type) bool {
    const t = target orelse return true;
    const judged_ty: Type = switch (op.family()) {
        .icmp, .fcmp, .overflow, .extract, .reduce, .bitmask => arg0_ty,
        else => switch (op) {
            .sitofp, .uitofp => arg0_ty,
            else => ty,
        },
    };
    if (!t.nativeAt(op, judged_ty)) return false;
    if (op == .sext and arg0_ty == .i1) return false;
    const narrow_ty = ty == .i8 or ty == .i16;
    const narrow_arg0 = arg0_ty == .i8 or arg0_ty == .i16;
    if (ty.isValue() and !legal.has(t.values, ty)) {
        if (!(op == .trunc and narrow_ty and legal.has(t.values, arg0_ty))) return false;
    }
    if (arg0_ty.isValue() and !legal.has(t.values, arg0_ty)) {
        if (!((op == .zext or op == .sext) and narrow_arg0 and !narrow_ty)) return false;
    }
    return true;
}

pub fn instantiate(ctx: anytype, rhs: *const Rhs, caps: *const Captures, target: ?*const legal.Target) !?u32 {
    switch (rhs.*) {
        .var_ => |idx| return caps.vars[idx],
        .konst => |kc| {
            const ty = evalTy(ctx, kc.ty, caps);
            if (target) |t| {
                if (!legal.has(t.values, ty) or !t.nativeAt(.iconst, ty)) return null;
            }
            const bits = evalImm(kc.expr, ty, caps);
            return try ctx.internConst(ty, bits);
        },
        .node => |*n| {
            const ty = evalTy(ctx, n.ty, caps);
            var args: [3]u32 = .{ 0, 0, 0 };
            for (n.args, 0..) |*arg, idx| {
                args[idx] = (try instantiate(ctx, arg, caps, target)) orelse return null;
            }
            const arg0_ty: Type = if (n.args.len != 0) ctx.classType(args[0]) else ty;
            if (!legalOnTarget(target, n.op, ty, arg0_ty)) return null;
            const aux = evalCond(n.cond, caps);
            const built: ENode = .{
                .op = n.op,
                .ty = ty,
                .aux = aux,
                .arity = @intCast(n.args.len),
                .a = args[0],
                .b = args[1],
                .c = args[2],
            };
            return try ctx.internNode(built);
        },
    }
}
