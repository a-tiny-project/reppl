const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const loops = @import("loops.zig");
const eval = @import("eval.zig");
const fact_mod = @import("fact/root.zig");
const legal = @import("legal.zig");
const rewrite = @import("rewrite.zig");

const Allocator = std.mem.Allocator;
const Op = op_mod.Op;
const Type = op_mod.Type;
const Module = module_mod.Module;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Builder = builder_mod.Builder;
const ENode = rewrite.ENode;
const KnownBits = rewrite.KnownBits;
const none = function_mod.none;

pub const Error = builder_mod.Error;

pub const max_nodes_per_class: u8 = 8;
pub const max_rewrite_depth: u8 = 4;

pub const Options = struct {
    target: ?*const legal.Target = null,
    pointer_bits: ?u8 = null,
};

pub const Report = struct {
    folded: u32 = 0,
    rewritten: u32 = 0,
    gvn: u32 = 0,
    known_bits: u32 = 0,
    dce: u32 = 0,

    pub fn any(self: Report) bool {
        return self.folded != 0 or self.rewritten != 0 or self.gvn != 0 or self.known_bits != 0 or self.dce != 0;
    }

    pub fn add(self: *Report, other: Report) void {
        self.folded += other.folded;
        self.rewritten += other.rewritten;
        self.gvn += other.gvn;
        self.known_bits += other.known_bits;
        self.dce += other.dce;
    }
};

pub fn room(f: *const Function) usize {
    return (16 << 10) + 512 * @as(usize, f.instCount());
}

const ENodeContext = struct {
    pub fn hash(_: ENodeContext, key: ENode) u64 {
        return key.hash();
    }
    pub fn eql(_: ENodeContext, x: ENode, y: ENode) bool {
        return x.eql(y);
    }
};

const LeafKey = struct {
    op: Op,
    ty: Type,
    a: u32,
    b: u32,
};

const LeafKeyContext = struct {
    pub fn hash(_: LeafKeyContext, k: LeafKey) u64 {
        const x: u64 = (@as(u64, @backingInt(k.op)) << 48) | (@as(u64, @backingInt(k.ty)) << 32) | k.a;
        const h = (x ^ (@as(u64, k.b) *% 0x9e3779b97f4a7c15)) *% 0xbf58476d1ce4e5b9;
        return h ^ (h >> 32);
    }
    pub fn eql(_: LeafKeyContext, x: LeafKey, y: LeafKey) bool {
        return x.op == y.op and x.ty == y.ty and x.a == y.a and x.b == y.b;
    }
};

const PoolNode = struct {
    node: ENode,
    next: u32,
};

const TrailEntry = struct {
    key: ENode,
    prev: u32,
};

const Class = struct {
    ty: Type,
    first_node: u32 = none,
    node_count: u8 = 0,
    is_const: bool = false,
    is_fconst: bool = false,
    const_bits: u64 = 0,
    known: KnownBits = .{},
    best_node: ENode = .{ .op = .iconst, .ty = .none },
    best_cost: u32 = std.math.maxInt(u32),
    best_depth: u16 = 0,
    best_is_leaf: bool = false,
    is_remat_leaf: bool = false,
    reshaped: bool = false,
    has_mem_fact: bool = false,
    origin_inst: Value = none,
    def_block: BlockId = 0,
    avail_block: BlockId = 0,
    loop_depth: u16 = 0,
    call_epoch: u32 = 0,
    redirect: u32 = none,
    op_mask: u128 = 0,
};

fn isCheapToRecompute(op: Op) bool {
    return switch (op) {
        .add, .sub, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .zext, .sext, .trunc, .ptr_add, .icmp, .bitcast, .ptr_to_int, .int_to_ptr, .fneg, .fabs => true,
        else => false,
    };
}

fn opCost(op: Op, ty: Type, arg0_ty: Type) u32 {
    if (op == .iconst or op == .fconst) return 1;
    if (op == .slot_addr or op == .symbol_addr) return 1;
    if (op == .ptr_to_int or op == .int_to_ptr) return 1;
    if (op == .zext and arg0_ty == .i1) return 1;
    if (op == .trunc and arg0_ty == .i64 and ty == .i32) return 1;
    return switch (op) {
        .add, .sub, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .rotl, .rotr, .ptr_add, .zext, .sext, .trunc, .icmp, .fneg, .fabs, .bitcast => 2,
        .clz, .ctz, .popcnt, .bswap, .fcmp, .splat, .extract, .insert, .shuffle => 3,
        .select => 4,
        .mul, .fadd, .fsub, .fmul, .fmin, .fmax, .fcopysign, .fpromote, .fdemote, .sitofp, .uitofp, .fptosi_sat, .fptoui_sat, .ffloor, .fceil, .ftrunc, .fnearest, .umulh, .smulh, .reduce => 5,
        .fma => 6,
        .udiv, .sdiv, .urem, .srem, .fdiv, .fsqrt, .fptosi, .fptoui => 20,
        else => 4,
    };
}

fn isRematConstOp(op: Op) bool {
    return op == .iconst or op == .fconst or op == .slot_addr or op == .symbol_addr;
}

fn fitsSignedI32(bits: u64, ty: Type) bool {
    const s = function_mod.signExtend(bits, ty);
    return s >= std.math.minInt(i32) and s <= std.math.maxInt(i32);
}

const Graph = struct {
    a: Allocator,
    m: *const Module,
    f: *const Function,
    tree: *const dom.Tree,
    target: ?*const legal.Target,
    pointer_bits: ?u8,
    has_facts: bool,
    support: []const bool = &.{},
    classes: std.ArrayList(Class) = .empty,
    pool: std.ArrayList(PoolNode) = .empty,
    gvn: std.HashMapUnmanaged(ENode, u32, ENodeContext, std.hash_map.default_max_load_percentage) = .empty,
    const_map: std.HashMapUnmanaged(LeafKey, u32, LeafKeyContext, 80) = .empty,
    trail: std.ArrayList(TrailEntry) = .empty,
    val_class: []u32,
    pinned: []bool,
    pinned_pair: []bool,
    loop_depth: []u16,
    dom_depth: []u32,
    first_child: []u32,
    next_sibling: []u32,
    cur_block: BlockId = 0,
    cur_inst: Value = none,
    cur_call_epoch: u32 = 0,
    rewrite_depth: u8 = 0,
    report: Report = .{},

    pub fn classType(self: *const Graph, cid: u32) Type {
        return self.classes.items[self.resolve(cid)].ty;
    }

    pub fn classConst(self: *const Graph, cid: u32) ?u64 {
        const c = self.classes.items[self.resolve(cid)];
        return if (c.is_const) c.const_bits else null;
    }

    pub fn classHasOp(self: *const Graph, cid: u32, op: Op) bool {
        const bit = @as(u128, 1) << @intCast(@backingInt(op));
        return (self.classes.items[self.resolve(cid)].op_mask & bit) != 0;
    }

    const NodeSlice = struct {
        buf: [max_nodes_per_class]ENode = undefined,
        len: usize = 0,
    };

    fn collectNodes(self: *const Graph, cid: u32) NodeSlice {
        var out: NodeSlice = .{};
        var idx = self.classes.items[self.resolve(cid)].first_node;
        while (idx != none and out.len < max_nodes_per_class) {
            const entry = self.pool.items[idx];
            out.buf[out.len] = entry.node;
            out.len += 1;
            idx = entry.next;
        }
        return out;
    }

    const QueryCtx = struct {
        g: *Graph,

        pub fn pointerBits(self: *const QueryCtx) ?u8 {
            return self.g.pointer_bits;
        }

        pub fn classType(self: *const QueryCtx, cid: u32) Type {
            return self.g.classType(cid);
        }

        pub fn classConst(self: *const QueryCtx, cid: u32) ?u64 {
            return self.g.classConst(cid);
        }

        pub fn classHasOp(self: *const QueryCtx, cid: u32, op: Op) bool {
            return self.g.classHasOp(cid, op);
        }

        pub fn classNodesBuf(self: *const QueryCtx, cid: u32, out: *[max_nodes_per_class]ENode) []const ENode {
            var len: usize = 0;
            var idx = self.g.classes.items[self.g.resolve(cid)].first_node;
            while (idx != none and len < max_nodes_per_class) {
                const entry = self.g.pool.items[idx];
                out[len] = entry.node;
                len += 1;
                idx = entry.next;
            }
            return out[0..len];
        }

        pub fn internConst(self: *QueryCtx, ty: Type, bits: u64) Allocator.Error!u32 {
            return self.g.internConst(ty, bits);
        }

        pub fn internNode(self: *QueryCtx, node: ENode) Allocator.Error!u32 {
            return self.g.internPure(node, self.g.cur_block, self.g.cur_inst, true);
        }
    };

    fn resolve(self: *const Graph, cid: u32) u32 {
        var c = cid;
        while (self.classes.items[c].redirect != none) c = self.classes.items[c].redirect;
        return c;
    }

    fn newOpaqueClass(self: *Graph, ty: Type, inst: Value, blk: BlockId) Allocator.Error!u32 {
        const cid: u32 = @intCast(self.classes.items.len);
        const has_mem_fact = self.has_facts and ty == .ptr and inst != none and self.f.fact(inst) != null;
        try self.classes.append(self.a, .{
            .ty = ty,
            .best_cost = 0,
            .best_is_leaf = true,
            .has_mem_fact = has_mem_fact,
            .origin_inst = inst,
            .def_block = blk,
            .avail_block = blk,
            .loop_depth = self.loop_depth[blk],
        });
        return cid;
    }

    fn addNodeToClass(self: *Graph, cid: u32, node: ENode) Allocator.Error!void {
        const cls = &self.classes.items[cid];
        if (cls.node_count >= max_nodes_per_class) return;
        var scan = cls.first_node;
        while (scan != none) : (scan = self.pool.items[scan].next) {
            if (self.pool.items[scan].node.eql(node)) return;
        }
        const pid: u32 = @intCast(self.pool.items.len);
        try self.pool.append(self.a, .{ .node = node, .next = cls.first_node });
        const c = &self.classes.items[cid];
        c.first_node = pid;
        c.node_count += 1;
        c.op_mask |= @as(u128, 1) << @intCast(@backingInt(node.op));
    }

    fn bindGvn(self: *Graph, key: ENode, cid: u32) Allocator.Error!void {
        const slot = try self.gvn.getOrPut(self.a, key);
        const prev = if (slot.found_existing) slot.value_ptr.* else none;
        try self.trail.append(self.a, .{ .key = key, .prev = prev });
        slot.value_ptr.* = cid;
    }

    fn popScope(self: *Graph, mark: usize) void {
        while (self.trail.items.len > mark) {
            const entry = self.trail.pop().?;
            if (entry.prev == none) {
                _ = self.gvn.remove(entry.key);
            } else {
                self.gvn.putAssumeCapacity(entry.key, entry.prev);
            }
        }
    }

    fn internConst(self: *Graph, ty: Type, bits: u64) Allocator.Error!u32 {
        const masked = bits & ty.mask();
        const lo: u32 = @truncate(masked);
        const hi: u32 = @truncate(masked >> 32);
        const key: LeafKey = .{ .op = .iconst, .ty = ty, .a = lo, .b = hi };
        if (self.const_map.get(key)) |existing| return existing;
        const cid: u32 = @intCast(self.classes.items.len);
        const enode = ENode.iconst(ty, masked);
        try self.classes.append(self.a, .{
            .ty = ty,
            .is_const = true,
            .const_bits = masked,
            .known = KnownBits.constant(ty, masked),
            .best_node = enode,
            .best_cost = 1,
            .is_remat_leaf = true,
            .origin_inst = self.cur_inst,
            .def_block = 0,
            .avail_block = 0,
            .loop_depth = 0,
        });
        try self.addNodeToClass(cid, enode);
        try self.const_map.put(self.a, key, cid);
        return cid;
    }

    fn internFconst(self: *Graph, ty: Type, bits: u64) Allocator.Error!u32 {
        const lo: u32 = @truncate(bits);
        const hi: u32 = @truncate(bits >> 32);
        const key: LeafKey = .{ .op = .fconst, .ty = ty, .a = lo, .b = hi };
        if (self.const_map.get(key)) |existing| return existing;
        const cid: u32 = @intCast(self.classes.items.len);
        const enode: ENode = .{ .op = .fconst, .ty = ty, .a = lo, .b = hi };
        try self.classes.append(self.a, .{
            .ty = ty,
            .is_fconst = true,
            .const_bits = bits,
            .best_node = enode,
            .best_cost = 1,
            .is_remat_leaf = true,
            .origin_inst = self.cur_inst,
            .def_block = 0,
            .avail_block = 0,
            .loop_depth = 0,
        });
        try self.addNodeToClass(cid, enode);
        try self.const_map.put(self.a, key, cid);
        return cid;
    }

    fn internRematLeaf(self: *Graph, op: Op, ty: Type, id: u32) Allocator.Error!u32 {
        const has_fact = self.has_facts and self.cur_inst != none and self.f.fact(self.cur_inst) != null;
        const key: LeafKey = .{ .op = op, .ty = ty, .a = id, .b = 0 };
        if (!has_fact) {
            if (self.const_map.get(key)) |existing| return existing;
        }
        const cid: u32 = @intCast(self.classes.items.len);
        const enode: ENode = .{ .op = op, .ty = ty, .a = id };
        const blk: BlockId = if (has_fact) self.cur_block else 0;
        try self.classes.append(self.a, .{
            .ty = ty,
            .best_node = enode,
            .best_cost = 1,
            .is_remat_leaf = !has_fact,
            .has_mem_fact = has_fact and ty == .ptr,
            .origin_inst = self.cur_inst,
            .def_block = blk,
            .avail_block = blk,
            .loop_depth = if (has_fact) self.loop_depth[blk] else 0,
        });
        try self.addNodeToClass(cid, enode);
        if (!has_fact) try self.const_map.put(self.a, key, cid);
        return cid;
    }

    fn canonicalize(self: *const Graph, raw: ENode) ENode {
        var n = raw;
        if (n.arity >= 1) n.a = self.resolve(n.a);
        if (n.arity >= 2) n.b = self.resolve(n.b);
        if (n.arity >= 3) n.c = self.resolve(n.c);
        if (n.arity == 2) {
            if (rewrite.isCommutative(n.op)) {
                const a_const = self.classes.items[n.a].is_const;
                const b_const = self.classes.items[n.b].is_const;
                if ((a_const and !b_const) or (!a_const and !b_const and n.a > n.b)) {
                    std.mem.swap(u32, &n.a, &n.b);
                }
            } else if (n.op == .icmp) {
                const a_const = self.classes.items[n.a].is_const;
                const b_const = self.classes.items[n.b].is_const;
                if ((a_const and !b_const) or (!a_const and !b_const and n.a > n.b)) {
                    std.mem.swap(u32, &n.a, &n.b);
                    n.aux = @backingInt(n.intCond().swapped());
                }
            } else if (n.op == .fcmp and n.a > n.b) {
                const fcond: op_mod.FloatCond = @fromBackingInt(@intCast(n.aux));
                std.mem.swap(u32, &n.a, &n.b);
                n.aux = @backingInt(fcond.swapped());
            }
        }
        return n;
    }

    fn tryConstFold(self: *Graph, n: ENode) Allocator.Error!?u32 {
        const t = n.ty;
        if (n.op == .select and t.isScalar()) {
            const cond_cls = self.classes.items[n.a];
            if (cond_cls.is_const) return if (cond_cls.const_bits != 0) n.b else n.c;
            return null;
        }
        if (n.op == .fneg or n.op == .fabs) {
            if (!t.isFloat()) return null;
            const a_cls = self.classes.items[n.a];
            if (!a_cls.is_fconst) return null;
            const sign_bit: u64 = if (t == .f32) @as(u64, 1) << 31 else @as(u64, 1) << 63;
            const res = if (n.op == .fneg) a_cls.const_bits ^ sign_bit else a_cls.const_bits & ~sign_bit;
            return try self.internFconst(t, res);
        }
        if (n.op == .bitcast) {
            const a_cls = self.classes.items[n.a];
            if (t.isWideInt() and a_cls.is_fconst and self.target == null) return try self.internConst(t, a_cls.const_bits);
            if (t.isFloat() and a_cls.is_const) return try self.internFconst(t, a_cls.const_bits);
            return null;
        }
        switch (n.op.family()) {
            .int_binary => {
                if (!t.isInt()) return null;
                const ca = self.classes.items[n.a];
                const cb = self.classes.items[n.b];
                if (!ca.is_const or !cb.is_const) return null;
                if (eval.intArith(n.op, t, ca.const_bits, cb.const_bits)) |r| {
                    return try self.internConst(t, r);
                }
            },
            .int_unary => {
                if (!t.isInt()) return null;
                const ca = self.classes.items[n.a];
                if (!ca.is_const) return null;
                return try self.internConst(t, eval.intUnary(n.op, t, ca.const_bits));
            },
            .convert => {
                if (n.op != .zext and n.op != .sext and n.op != .trunc) return null;
                if (!t.isInt()) return null;
                const ca = self.classes.items[n.a];
                if (!ca.is_const or !ca.ty.isInt()) return null;
                if (self.target) |tgt| {
                    if (!legal.has(tgt.values, t)) return null;
                }
                return try self.internConst(t, eval.intConvert(n.op, t, ca.ty, ca.const_bits));
            },
            .icmp => {
                const ca = self.classes.items[n.a];
                const cb = self.classes.items[n.b];
                if (!ca.ty.isInt() or !ca.is_const or !cb.is_const) return null;
                return try self.internConst(.i1, @intFromBool(eval.intCompare(n.intCond(), ca.ty, ca.const_bits, cb.const_bits)));
            },
            .overflow => {
                const ca = self.classes.items[n.a];
                const cb = self.classes.items[n.b];
                if (!ca.ty.isWideInt() or !ca.is_const or !cb.is_const) return null;
                return try self.internConst(.i1, @intFromBool(eval.overflows(n.op, ca.ty, ca.const_bits, cb.const_bits)));
            },
            else => {},
        }
        return null;
    }

    fn deriveKnown(self: *const Graph, n: ENode) KnownBits {
        const t = n.ty;
        if (!t.isInt()) return .{};
        const mask = t.mask();
        const w = t.bits();
        switch (n.op) {
            .iconst => return KnownBits.constant(t, n.iconstBits()),
            .@"and" => {
                const ka = self.classes.items[n.a].known;
                const kb = self.classes.items[n.b].known;
                const z = (ka.zero | kb.zero) & mask;
                const o = (ka.one & kb.one) & mask;
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, 1) };
            },
            .@"or" => {
                const ka = self.classes.items[n.a].known;
                const kb = self.classes.items[n.b].known;
                const z = (ka.zero & kb.zero) & mask;
                const o = (ka.one | kb.one) & mask;
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, 1) };
            },
            .xor => {
                const ka = self.classes.items[n.a].known;
                const kb = self.classes.items[n.b].known;
                const z = ((ka.zero & kb.zero) | (ka.one & kb.one)) & mask;
                const o = ((ka.zero & kb.one) | (ka.one & kb.zero)) & mask;
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, 1) };
            },
            .zext => {
                const ca = self.classes.items[n.a];
                if (!ca.ty.isInt()) return .{};
                const src_mask = ca.ty.mask();
                const z = (ca.known.zero & src_mask) | (mask & ~src_mask);
                const o = ca.known.one & src_mask;
                const sb: u8 = w - ca.ty.bits();
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, @max(sb, 1)) };
            },
            .sext => {
                const ca = self.classes.items[n.a];
                if (!ca.ty.isInt()) return .{};
                const src_w = ca.ty.bits();
                const src_mask = ca.ty.mask();
                const sign_bit: u64 = @as(u64, 1) << @intCast(src_w - 1);
                var z = ca.known.zero & src_mask;
                var o = ca.known.one & src_mask;
                if ((ca.known.zero & sign_bit) != 0) z |= mask & ~src_mask;
                if ((ca.known.one & sign_bit) != 0) o |= mask & ~src_mask;
                const sb: u8 = @min(w, ca.known.sign_bits + (w - src_w));
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, sb) };
            },
            .trunc => {
                const ca = self.classes.items[n.a];
                if (!ca.ty.isInt()) return .{};
                const z = ca.known.zero & mask;
                const o = ca.known.one & mask;
                const diff = ca.ty.bits() - w;
                const sb: u8 = if (ca.known.sign_bits > diff) ca.known.sign_bits - diff else 1;
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, sb) };
            },
            .shl => {
                const cb = self.classes.items[n.b];
                if (!cb.is_const) return .{};
                const shift: u6 = @intCast(cb.const_bits & (w - 1));
                const ka = self.classes.items[n.a].known;
                const low_zeros: u64 = if (shift == 0) 0 else (@as(u64, 1) << shift) - 1;
                const z = ((ka.zero << shift) | low_zeros) & mask;
                const o = (ka.one << shift) & mask;
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, 1) };
            },
            .lshr => {
                const cb = self.classes.items[n.b];
                if (!cb.is_const) return .{};
                const shift: u6 = @intCast(cb.const_bits & (w - 1));
                const ka = self.classes.items[n.a].known;
                const high_zeros: u64 = mask & ~(mask >> shift);
                const z = ((ka.zero >> shift) | high_zeros) & mask;
                const o = (ka.one >> shift) & mask;
                const sb: u8 = if (shift > 0) @intCast(shift) else ka.sign_bits;
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, sb) };
            },
            .ashr => {
                const cb = self.classes.items[n.b];
                if (!cb.is_const) return .{};
                const shift: u6 = @intCast(cb.const_bits & (w - 1));
                const ka = self.classes.items[n.a].known;
                const sign_bit: u64 = @as(u64, 1) << @intCast(w - 1);
                const high_mask: u64 = mask & ~(mask >> shift);
                var z = (ka.zero >> shift) & mask;
                var o = (ka.one >> shift) & mask;
                if ((ka.zero & sign_bit) != 0) z |= high_mask;
                if ((ka.one & sign_bit) != 0) o |= high_mask;
                const sb: u8 = @min(w, ka.sign_bits + @as(u8, shift));
                return .{ .zero = z, .one = o, .sign_bits = signBitsFromKnown(t, z, o, sb) };
            },
            else => return .{},
        }
    }

    fn signBitsFromKnown(ty: Type, z: u64, o: u64, base: u8) u8 {
        const w = ty.bits();
        if (w == 0) return 1;
        const sign_bit: u64 = @as(u64, 1) << @intCast(w - 1);
        const pad: u8 = 64 - w;
        var extra: u8 = 1;
        if ((z & sign_bit) != 0) {
            const top = (z << @intCast(pad));
            extra = @intCast(@clz(~top));
        } else if ((o & sign_bit) != 0) {
            const top = (o << @intCast(pad));
            extra = @intCast(@clz(~top));
        }
        return @min(w, @max(base, @max(extra, 1)));
    }

    fn tryKnownSimplify(self: *Graph, n: ENode, kb: KnownBits) Allocator.Error!?u32 {
        if (n.ty.isInt()) {
            if (kb.isConstant(n.ty)) |val| {
                if (self.target == null or legal.has(self.target.?.values, n.ty)) {
                    self.report.known_bits += 1;
                    return try self.internConst(n.ty, val);
                }
            }
        }
        if (n.op == .@"and" and n.ty.isInt()) {
            const cb = self.classes.items[n.b];
            if (cb.is_const) {
                const mask = n.ty.mask();
                const ka = self.classes.items[n.a].known;
                if (((ka.zero | cb.const_bits) & mask) == mask) {
                    self.report.known_bits += 1;
                    return n.a;
                }
                if (self.rewrite_depth < max_rewrite_depth and (self.classHasOp(n.a, .@"or") or self.classHasOp(n.a, .xor))) {
                    const m = cb.const_bits & mask;
                    const inner = self.collectNodes(n.a);
                    for (inner.buf[0..inner.len]) |in_node| {
                        if (in_node.op != .@"or" and in_node.op != .xor) continue;
                        const ia = self.resolve(in_node.a);
                        const ib = self.resolve(in_node.b);
                        const keep: ?u32 = if ((self.classes.items[ia].known.zero & m) == m)
                            ib
                        else if ((self.classes.items[ib].known.zero & m) == m)
                            ia
                        else
                            null;
                        if (keep) |kept| {
                            self.report.known_bits += 1;
                            self.rewrite_depth += 1;
                            defer self.rewrite_depth -= 1;
                            return try self.internPure(ENode.binary(.@"and", n.ty, kept, n.b), self.cur_block, none, true);
                        }
                    }
                }
            }
        }
        if (n.op == .lshr and n.ty.isInt()) {
            const cb = self.classes.items[n.b];
            if (cb.is_const) {
                const w = n.ty.bits();
                const shift: u6 = @intCast(cb.const_bits & (w - 1));
                if (shift > 0) {
                    const mask = n.ty.mask();
                    if (self.classHasOp(n.a, .shl)) {
                        const top_mask = mask & ~(mask >> shift);
                        const inner = self.collectNodes(n.a);
                        for (inner.buf[0..inner.len]) |in_node| {
                            if (in_node.op != .shl) continue;
                            const inner_amt = self.classes.items[self.resolve(in_node.b)];
                            if (!inner_amt.is_const or (inner_amt.const_bits & (w - 1)) != shift) continue;
                            const src = self.resolve(in_node.a);
                            if ((self.classes.items[src].known.zero & top_mask) == top_mask) {
                                self.report.known_bits += 1;
                                return src;
                            }
                        }
                    }
                    if (self.rewrite_depth < max_rewrite_depth and (self.classHasOp(n.a, .@"or") or self.classHasOp(n.a, .xor))) {
                        const hi_mask = (mask >> shift) << shift;
                        const inner = self.collectNodes(n.a);
                        for (inner.buf[0..inner.len]) |in_node| {
                            if (in_node.op != .@"or" and in_node.op != .xor) continue;
                            const ia = self.resolve(in_node.a);
                            const ib = self.resolve(in_node.b);
                            const keep: ?u32 = if ((self.classes.items[ia].known.zero & hi_mask) == hi_mask)
                                ib
                            else if ((self.classes.items[ib].known.zero & hi_mask) == hi_mask)
                                ia
                            else
                                null;
                            if (keep) |kept| {
                                self.report.known_bits += 1;
                                self.rewrite_depth += 1;
                                defer self.rewrite_depth -= 1;
                                return try self.internPure(ENode.binary(.lshr, n.ty, kept, n.b), self.cur_block, none, true);
                            }
                        }
                    }
                }
            }
        }
        if (n.op == .trunc and n.ty.isInt() and self.rewrite_depth < max_rewrite_depth) {
            if (self.classHasOp(n.a, .@"or") or self.classHasOp(n.a, .xor)) {
                const mask = n.ty.mask();
                const inner = self.collectNodes(n.a);
                for (inner.buf[0..inner.len]) |in_node| {
                    if (in_node.op != .@"or" and in_node.op != .xor) continue;
                    const ia = self.resolve(in_node.a);
                    const ib = self.resolve(in_node.b);
                    const keep: ?u32 = if ((self.classes.items[ia].known.zero & mask) == mask)
                        ib
                    else if ((self.classes.items[ib].known.zero & mask) == mask)
                        ia
                    else
                        null;
                    if (keep) |kept| {
                        self.report.known_bits += 1;
                        self.rewrite_depth += 1;
                        defer self.rewrite_depth -= 1;
                        return try self.internPure(ENode.unary(.trunc, n.ty, kept), self.cur_block, none, true);
                    }
                }
            }
        }
        if (n.op == .@"or" and n.ty.isInt()) {
            const cb = self.classes.items[n.b];
            if (cb.is_const) {
                const ka = self.classes.items[n.a].known;
                if ((ka.one & cb.const_bits) == cb.const_bits) {
                    self.report.known_bits += 1;
                    return n.a;
                }
            }
        }
        if (n.op == .ashr and n.ty.isWideInt()) {
            const cb = self.classes.items[n.b];
            if (cb.is_const) {
                const w = n.ty.bits();
                const shift: u8 = @intCast(cb.const_bits & (w - 1));
                if (shift > 0 and self.classHasOp(n.a, .shl)) {
                    const inner = self.collectNodes(n.a);
                    for (inner.buf[0..inner.len]) |in_node| {
                        if (in_node.op != .shl) continue;
                        const inner_amt = self.classes.items[in_node.b];
                        if (!inner_amt.is_const) continue;
                        if ((inner_amt.const_bits & (w - 1)) != shift) continue;
                        if (self.classes.items[in_node.a].known.sign_bits >= shift + 1) {
                            self.report.known_bits += 1;
                            return in_node.a;
                        }
                    }
                }
            }
        }
        if (n.op == .icmp and n.ty == .i1) {
            const ca = self.classes.items[n.a];
            const cb = self.classes.items[n.b];
            if (ca.ty.isInt()) {
                const diff = ((ca.known.one & cb.known.zero) | (ca.known.zero & cb.known.one)) & ca.ty.mask();
                if (diff != 0) {
                    const cond = n.intCond();
                    if (cond == .eq) {
                        self.report.known_bits += 1;
                        return try self.internConst(.i1, 0);
                    }
                    if (cond == .ne) {
                        self.report.known_bits += 1;
                        return try self.internConst(.i1, 1);
                    }
                }
            }
        }
        return null;
    }

    fn computeAvailBlock(self: *const Graph, n: ENode) BlockId {
        var deepest: BlockId = 0;
        var deepest_d: u32 = 0;
        for (0..n.arity) |k| {
            const op_blk = self.classes.items[n.operand(@intCast(k))].avail_block;
            const d = self.dom_depth[self.tree.rank[op_blk]];
            if (d > deepest_d) {
                deepest_d = d;
                deepest = op_blk;
            }
        }
        return deepest;
    }

    fn nodeCost(self: *const Graph, n: ENode, cur_loop: u16) struct { cost: u32, depth: u16 } {
        const arg0_ty: Type = if (n.arity >= 1) self.classes.items[n.a].ty else n.ty;
        const own_cost = opCost(n.op, n.ty, arg0_ty);
        var total = own_cost;
        var max_d: u16 = 0;
        for (0..n.arity) |k| {
            const c = self.classes.items[n.operand(@intCast(k))];
            if (c.best_is_leaf) continue;
            if (c.is_const or c.is_fconst) continue;
            total +|= c.best_cost;
            max_d = @max(max_d, c.best_depth);
        }
        if ((n.op == .add or n.op == .sub) and n.arity == 2) {
            const ca = self.classes.items[n.a];
            const cb = self.classes.items[n.b];
            if (ca.best_node.op == .shl and ca.best_node.arity == 2 and ca.best_node.a == n.b and !cb.best_is_leaf and !cb.is_const) {
                total -|= cb.best_cost;
            } else if (n.op == .add and cb.best_node.op == .shl and cb.best_node.arity == 2 and cb.best_node.a == n.a and !ca.best_is_leaf and !ca.is_const) {
                total -|= ca.best_cost;
            }
        }
        if (n.op == .ptr_add and n.arity == 2) {
            const rhs_cls = self.classes.items[n.b];
            if (rhs_cls.is_const and fitsSignedI32(rhs_cls.const_bits, .i64)) {
                total = @max(1, total - own_cost);
            } else if (rhs_cls.best_node.op == .shl and rhs_cls.best_node.arity == 2) {
                const sh = self.classes.items[rhs_cls.best_node.b];
                if (sh.is_const and sh.const_bits >= 1 and sh.const_bits <= 3 and total > 2) total -= 2;
            }
        }
        const avail = self.computeAvailBlock(n);
        if (self.loop_depth[avail] < cur_loop and total > 1) {
            total -= 1;
        }
        return .{ .cost = total, .depth = max_d + 1 };
    }

    fn internPure(self: *Graph, raw: ENode, blk: BlockId, origin: Value, from_rewrite: bool) Allocator.Error!u32 {
        const n0 = self.canonicalize(raw);
        const held = origin != none and origin < self.support.len and self.support[origin];
        const has_mem_fact = self.has_facts and n0.ty == .ptr and origin != none and self.f.fact(origin) != null;
        if (try self.tryConstFold(n0)) |folded_cid| {
            const rf = self.resolve(folded_cid);
            if (!(self.has_facts and n0.ty == .ptr and !has_mem_fact and self.classes.items[rf].has_mem_fact)) {
                if (!from_rewrite) self.report.folded += 1;
                return folded_cid;
            }
        }
        if (self.gvn.get(n0)) |existing| reuse: {
            const resolved = self.resolve(existing);
            const ex = self.classes.items[resolved];
            if (held and (ex.reshaped or self.classes.items[existing].reshaped)) break :reuse;
            if (self.has_facts and n0.ty == .ptr and ex.has_mem_fact != has_mem_fact) break :reuse;
            const allow_reuse = if (!isCheapToRecompute(n0.op))
                true
            else if (ex.call_epoch != self.cur_call_epoch)
                false
            else if (ex.def_block == blk or self.loop_depth[blk] > ex.loop_depth)
                true
            else
                self.dom_depth[self.tree.rank[blk]] <= self.dom_depth[self.tree.rank[ex.def_block]] + 1;
            if (allow_reuse) {
                if (!from_rewrite and !isRematConstOp(n0.op)) self.report.gvn += 1;
                return resolved;
            }
        }
        const kb = self.deriveKnown(n0);
        if (!held) if (try self.tryKnownSimplify(n0, kb)) |simpler| {
            return simpler;
        };
        const avail = self.computeAvailBlock(n0);
        const cur_loop = self.loop_depth[blk];
        const base_score = self.nodeCost(n0, cur_loop);
        const cid: u32 = @intCast(self.classes.items.len);
        var reshaped = false;
        for (0..n0.arity) |k| reshaped = reshaped or self.classes.items[n0.operand(@intCast(k))].reshaped;
        try self.classes.append(self.a, .{
            .ty = n0.ty,
            .known = kb,
            .reshaped = reshaped,
            .has_mem_fact = has_mem_fact,
            .best_node = n0,
            .best_cost = base_score.cost,
            .best_depth = base_score.depth,
            .origin_inst = origin,
            .def_block = blk,
            .avail_block = avail,
            .loop_depth = cur_loop,
            .call_epoch = self.cur_call_epoch,
        });
        try self.addNodeToClass(cid, n0);

        if (self.rewrite_depth < max_rewrite_depth) {
            const range = rewrite.Standard.op_ranges[@backingInt(n0.op)];
            if (range[1] != 0) {
                const a_cls = if (n0.arity >= 1) self.classes.items[n0.a] else Class{ .ty = .none };
                const b_cls = if (n0.arity >= 2) self.classes.items[n0.b] else Class{ .ty = .none };
                var mask = rewrite.candidateMask(
                    rewrite.Standard,
                    n0,
                    held,
                    self.target != null,
                    a_cls.is_const,
                    b_cls.is_const,
                    a_cls.op_mask,
                    b_cls.op_mask,
                );
                if (mask != 0) {
                    self.rewrite_depth += 1;
                    defer self.rewrite_depth -= 1;
                    var qctx: QueryCtx = .{ .g = self };
                    var best_redirect: u32 = none;
                    while (mask != 0) {
                        const bit: u6 = @intCast(@ctz(mask));
                        mask &= mask - 1;
                        const entry = rewrite.Standard.entries[range[0] + bit];
                        var caps: rewrite.Captures = .{ .root_ty = n0.ty };
                        if (!rewrite.matchNode(&qctx, &entry.rule.lhs.node, n0, &caps)) continue;
                        var ok = true;
                        for (entry.rule.guards) |g| {
                            if (!rewrite.evalGuard(&qctx, g, &caps)) {
                                ok = false;
                                break;
                            }
                        }
                        if (!ok) continue;
                        const cand_opt = try rewrite.instantiate(&qctx, &entry.rule.rhs, &caps, self.target);
                        const cand = cand_opt orelse continue;
                        const rcand = self.resolve(cand);
                        if (rcand == cid) continue;
                        const cand_cls = self.classes.items[rcand];
                        if (self.has_facts and n0.ty == .ptr and !has_mem_fact and cand_cls.has_mem_fact) continue;
                        const cur_cls = &self.classes.items[cid];
                        cur_cls.known = cur_cls.known.refine(cand_cls.known);
                        if (!entry.filter.preserves_facts or cand_cls.reshaped) cur_cls.reshaped = true;
                        const prefer_direct = switch (entry.rule.rhs) {
                            .var_, .konst => true,
                            .node => false,
                        };
                        if (prefer_direct or cand_cls.best_is_leaf or cand_cls.is_const or cand_cls.is_fconst) {
                            if (cand_cls.best_cost <= cur_cls.best_cost) {
                                best_redirect = rcand;
                                cur_cls.best_cost = cand_cls.best_cost;
                                cur_cls.best_depth = cand_cls.best_depth;
                                break;
                            }
                        }
                        const cand_node = cand_cls.best_node;
                        const cand_score = self.nodeCost(cand_node, cur_loop);
                        try self.addNodeToClass(cid, cand_node);
                        const cur_after = &self.classes.items[cid];
                        const strictly_better = cand_score.cost < cur_after.best_cost or
                            (cand_score.cost == cur_after.best_cost and cand_score.depth < cur_after.best_depth) or
                            (cand_score.cost == cur_after.best_cost and cand_score.depth == cur_after.best_depth and isOneWayCanonical(n0, cand_node));
                        if (strictly_better) {
                            cur_after.best_node = cand_node;
                            cur_after.best_cost = cand_score.cost;
                            cur_after.best_depth = cand_score.depth;
                            cur_after.avail_block = self.computeAvailBlock(cand_node);
                            best_redirect = none;
                            if (!from_rewrite) self.report.rewritten += 1;
                        }
                        if (self.classes.items[cid].node_count >= max_nodes_per_class) break;
                    }
                    if (best_redirect != none) {
                        self.classes.items[cid].redirect = best_redirect;
                        if (!from_rewrite) self.report.rewritten += 1;
                        try self.bindGvn(n0, if (self.classes.items[cid].reshaped) cid else best_redirect);
                        return best_redirect;
                    }
                }
            }
        }
        try self.bindGvn(n0, cid);
        const chosen = self.classes.items[cid].best_node;
        if (!chosen.eql(n0)) {
            try self.bindGvn(chosen, cid);
        }
        return cid;
    }

    fn isOneWayCanonical(orig: ENode, cand: ENode) bool {
        if (orig.op == .add and orig.a == orig.b and cand.op == .shl) return true;
        if (orig.op == .sub and cand.op == .xor) return true;
        if (orig.op == .icmp and cand.op == .icmp) {
            const oc = orig.intCond();
            const cc = cand.intCond();
            if ((oc == .ule or oc == .ugt or oc == .ult or oc == .uge) and (cc == .eq or cc == .ne)) return true;
        }
        if (orig.op == .ptr_add and cand.op == .ptr_add) {
            if (!orig.eql(cand)) return true;
        }
        return false;
    }

    fn tryDivRemPure(self: *Graph, i: Value, blk: BlockId) Allocator.Error!?u32 {
        const f = self.f;
        const o = f.op(i);
        const t = f.ty(i);
        if (!t.isWideInt()) return null;
        const lhs = self.resolve(self.val_class[f.a(i)]);
        const rhs = self.resolve(self.val_class[f.b(i)]);
        const cb = self.classes.items[rhs];
        if (!cb.is_const) return null;
        const divisor = cb.const_bits;
        if (divisor == 0) return null;
        const ca = self.classes.items[lhs];
        if (ca.is_const) {
            if (eval.intArith(o, t, ca.const_bits, divisor)) |r| {
                self.report.folded += 1;
                return try self.internConst(t, r);
            }
            return null;
        }
        if (divisor == 1) {
            self.report.rewritten += 1;
            return switch (o) {
                .udiv, .sdiv => lhs,
                .urem, .srem => try self.internConst(t, 0),
                else => unreachable,
            };
        }
        if (o == .srem and divisor == t.mask() and !f.isGuarded(i)) {
            self.report.rewritten += 1;
            return try self.internConst(t, 0);
        }
        if ((o == .udiv or o == .urem) and std.math.isPowerOfTwo(divisor)) {
            if (o == .udiv) {
                if (!rewrite.legalOnTarget(self.target, .lshr, t, t)) return null;
                const shift = try self.internConst(t, std.math.log2_int(u64, divisor));
                self.report.rewritten += 1;
                return try self.internPure(ENode.binary(.lshr, t, lhs, shift), blk, i, true);
            } else {
                if (!rewrite.legalOnTarget(self.target, .@"and", t, t)) return null;
                const mask = try self.internConst(t, divisor - 1);
                self.report.rewritten += 1;
                return try self.internPure(ENode.binary(.@"and", t, lhs, mask), blk, i, true);
            }
        }
        return null;
    }

    fn recordLoadKnown(self: *Graph, cid: u32, i: Value) void {
        const f = self.f;
        if (f.b(i) == 0) return;
        const res_ty = f.ty(i);
        const mem_ty = f.memoryType(i);
        if (!res_ty.isWideInt() or !mem_ty.isInt() or mem_ty.bits() >= res_ty.bits()) return;
        const flags = f.memFlags(i);
        const diff = res_ty.bits() - mem_ty.bits();
        if (!flags.sign) {
            const z = res_ty.mask() & ~mem_ty.mask();
            self.classes.items[cid].known = .{ .zero = z, .one = 0, .sign_bits = @max(diff, 1) };
        } else {
            self.classes.items[cid].known = .{ .zero = 0, .one = 0, .sign_bits = diff + 1 };
        }
    }

    fn processBlock(self: *Graph, blk: BlockId) Allocator.Error!void {
        const f = self.f;
        const b = f.blocks[blk];
        const mark = self.trail.items.len;
        const saved_epoch = self.cur_call_epoch;
        defer self.cur_call_epoch = saved_epoch;
        self.cur_block = blk;

        for (b.first..b.first + b.params) |n| {
            const p: Value = @intCast(n);
            self.val_class[p] = try self.newOpaqueClass(f.ty(p), p, blk);
        }

        var n: u32 = b.first + b.params;
        const term = b.terminator();
        while (n < term) : (n += 1) {
            const i: Value = n;
            self.cur_inst = i;
            if (self.target) |tgt| {
                if (legal.makesMask(tgt, f, i)) {
                    self.pinned[i] = true;
                    self.pinned[i + 1] = true;
                    self.pinned_pair[i] = true;
                    self.val_class[i] = try self.newOpaqueClass(f.ty(i), i, blk);
                    self.val_class[i + 1] = try self.newOpaqueClass(f.ty(i + 1), i + 1, blk);
                    n += 1;
                    continue;
                }
            }
            const o = f.op(i);
            const t = f.ty(i);
            if (!o.isCore() or o == .proj or o == .frame_addr or f.isGuarded(i)) {
                if ((o == .udiv or o == .urem or o == .sdiv or o == .srem) and f.isGuarded(i)) {
                    if (try self.tryDivRemPure(i, blk)) |cid| {
                        self.val_class[i] = cid;
                        continue;
                    }
                }
                self.pinned[i] = true;
                const cid = try self.newOpaqueClass(t, i, blk);
                self.val_class[i] = cid;
                continue;
            }
            if (o == .udiv or o == .urem or o == .sdiv or o == .srem) {
                if (try self.tryDivRemPure(i, blk)) |cid| {
                    self.val_class[i] = cid;
                    continue;
                }
                self.pinned[i] = true;
                self.val_class[i] = try self.newOpaqueClass(t, i, blk);
                continue;
            }
            if (o.effect() != .pure) {
                self.pinned[i] = true;
                const cid = try self.newOpaqueClass(t, i, blk);
                self.val_class[i] = cid;
                if (o == .load) self.recordLoadKnown(cid, i);
                if (o == .call or o == .call_indirect or o == .tail_call or o == .tail_call_indirect) {
                    self.cur_call_epoch += 1;
                }
                continue;
            }
            switch (o) {
                .iconst => self.val_class[i] = try self.internConst(t, f.iconstValue(i)),
                .fconst => self.val_class[i] = try self.internFconst(t, f.fconstBits(i)),
                .slot_addr => self.val_class[i] = try self.internRematLeaf(.slot_addr, .ptr, f.a(i)),
                .symbol_addr => self.val_class[i] = try self.internRematLeaf(.symbol_addr, .ptr, f.a(i)),
                .tls_addr => {
                    const enode: ENode = .{ .op = .tls_addr, .ty = .ptr, .a = f.a(i) };
                    self.val_class[i] = try self.internPure(enode, blk, i, false);
                },
                else => {
                    const enode: ENode = switch (o.shape()) {
                        .unary => .{ .op = o, .ty = t, .aux = f.aux(i), .arity = 1, .a = self.resolve(self.val_class[f.a(i)]) },
                        .binary => .{ .op = o, .ty = t, .aux = f.aux(i), .arity = 2, .a = self.resolve(self.val_class[f.a(i)]), .b = self.resolve(self.val_class[f.b(i)]) },
                        .list => blk2: {
                            const vs = f.operandList(i);
                            if (vs.len != 3 or o == .shuffle) {
                                self.pinned[i] = true;
                                self.val_class[i] = try self.newOpaqueClass(t, i, blk);
                                continue;
                            }
                            break :blk2 .{
                                .op = o,
                                .ty = t,
                                .aux = f.aux(i),
                                .arity = 3,
                                .a = self.resolve(self.val_class[vs[0]]),
                                .b = self.resolve(self.val_class[vs[1]]),
                                .c = self.resolve(self.val_class[vs[2]]),
                            };
                        },
                        else => {
                            self.pinned[i] = true;
                            self.val_class[i] = try self.newOpaqueClass(t, i, blk);
                            continue;
                        },
                    };
                    self.val_class[i] = try self.internPure(enode, blk, i, false);
                },
            }
        }

        const r = self.tree.rank[blk];
        var child = self.first_child[r];
        while (child != none) : (child = self.next_sibling[child]) {
            try self.processBlock(self.tree.order[child]);
        }
        self.popScope(mark);
    }

    fn domLca(self: *const Graph, x: BlockId, y: BlockId) BlockId {
        if (x == y) return x;
        var a_r = self.tree.rank[x];
        var b_r = self.tree.rank[y];
        while (a_r != b_r) {
            if (self.dom_depth[a_r] > self.dom_depth[b_r]) {
                a_r = self.tree.idom[a_r];
            } else if (self.dom_depth[b_r] > self.dom_depth[a_r]) {
                b_r = self.tree.idom[b_r];
            } else {
                a_r = self.tree.idom[a_r];
                b_r = self.tree.idom[b_r];
            }
        }
        return self.tree.order[a_r];
    }
};

fn computeLoopDepths(a: Allocator, f: *const Function, tree: *const dom.Tree) Allocator.Error![]u16 {
    const depth = try a.alloc(u16, f.blockCount());
    @memset(depth, 0);
    if (f.blockCount() <= 1) return depth;
    const forest = try loops.find(a, f, tree) orelse return depth;
    for (tree.order) |blk| depth[blk] = std.math.lossyCast(u16, forest.blockDepth(blk));
    return depth;
}

const Elaborator = struct {
    a: Allocator,
    g: *Graph,
    b: *Builder,
    live: []bool,
    address_only: []bool,
    place_block: []BlockId,
    emitted: []Value,
    orig_map: []Value,
    fresh_block: []BlockId,
    placed_head: []u32,
    placed_next: []u32,
    local_leaves: std.HashMapUnmanaged(LeafKey, Value, LeafKeyContext, 80) = .empty,
    scratch: std.ArrayList(u32) = .empty,

    fn isRematMemAddr(self: *const Elaborator, cid: u32) bool {
        const cls = self.g.classes.items[cid];
        if (cls.has_mem_fact or !self.address_only[cid]) return false;
        if (cls.best_is_leaf or cls.is_remat_leaf or cls.best_node.op != .ptr_add) return false;
        const rhs = self.g.classes.items[cls.best_node.b];
        return rhs.is_const and fitsSignedI32(rhs.const_bits, .i64);
    }

    fn markClassLive(self: *Elaborator, raw_cid: u32, use_blk: BlockId, is_mem_addr: bool) Allocator.Error!void {
        const cid = self.g.resolve(raw_cid);
        const cls = self.g.classes.items[cid];
        if (!is_mem_addr) self.address_only[cid] = false;
        if (cls.best_is_leaf or cls.is_remat_leaf) {
            self.live[cid] = true;
            return;
        }
        const prev_place = self.place_block[cid];
        var next_place = if (prev_place == none) use_blk else self.g.domLca(prev_place, use_blk);
        while (next_place != 0) {
            const r = self.g.tree.rank[next_place];
            const parent_r = self.g.tree.idom[r];
            const parent_blk = self.g.tree.order[parent_r];
            if (!self.g.tree.dominates(cls.avail_block, parent_blk)) break;
            const hoist_loop = self.g.loop_depth[next_place] > cls.loop_depth;
            const straight_pull = next_place != cls.def_block and
                self.g.tree.dominates(cls.def_block, parent_blk) and
                self.g.loop_depth[parent_blk] <= self.g.loop_depth[next_place] and
                self.g.f.succCount(self.g.f.terminator(parent_blk)) == 1;
            if (!hoist_loop and !straight_pull) break;
            next_place = parent_blk;
        }
        if (!self.g.tree.dominates(cls.avail_block, next_place)) next_place = cls.def_block;
        self.place_block[cid] = next_place;
        if (self.live[cid]) return;
        self.live[cid] = true;
        const node = cls.best_node;
        for (0..node.arity) |k| {
            try self.markClassLive(node.operand(@intCast(k)), next_place, node.op == .ptr_add and k == 0);
        }
    }

    fn propagatePlacements(self: *Elaborator) void {
        if (self.g.f.blockCount() <= 1) return;
        var changed = true;
        var iter: u32 = 0;
        while (changed and iter < 4) : (iter += 1) {
            changed = false;
            var cid: usize = self.g.classes.items.len;
            while (cid > 0) {
                cid -= 1;
                if (!self.live[cid]) continue;
                const cls = self.g.classes.items[cid];
                if (cls.best_is_leaf or cls.is_remat_leaf) continue;
                const my_blk = self.place_block[cid];
                if (my_blk == none) continue;
                const node = cls.best_node;
                for (0..node.arity) |k| {
                    const op_cid = self.g.resolve(node.operand(@intCast(k)));
                    const op_cls = self.g.classes.items[op_cid];
                    if (op_cls.best_is_leaf or op_cls.is_remat_leaf) continue;
                    const old_p = self.place_block[op_cid];
                    var new_p = if (old_p == none) my_blk else self.g.domLca(old_p, my_blk);
                    while (new_p != 0) {
                        const r = self.g.tree.rank[new_p];
                        const parent_blk = self.g.tree.order[self.g.tree.idom[r]];
                        if (!self.g.tree.dominates(op_cls.avail_block, parent_blk)) break;
                        const hoist_loop = self.g.loop_depth[new_p] > op_cls.loop_depth;
                        const straight_pull = new_p != op_cls.def_block and
                            self.g.tree.dominates(op_cls.def_block, parent_blk) and
                            self.g.loop_depth[parent_blk] <= self.g.loop_depth[new_p] and
                            self.g.f.succCount(self.g.f.terminator(parent_blk)) == 1;
                        if (!hoist_loop and !straight_pull) break;
                        new_p = parent_blk;
                    }
                    if (!self.g.tree.dominates(op_cls.avail_block, new_p)) new_p = op_cls.def_block;
                    if (new_p != old_p) {
                        self.place_block[op_cid] = new_p;
                        changed = true;
                    }
                }
            }
        }
    }

    fn emitNode(self: *Elaborator, n: ENode, loc_inst: Value) Error!Value {
        const b = self.b;
        const f = self.g.f;
        const loc = if (loc_inst != none) f.loc(loc_inst) else 0;
        const parent_loc = b.here;
        b.at(loc);
        defer b.at(parent_loc);
        return switch (n.op) {
            .iconst => b.iconstBits(n.ty, n.iconstBits()),
            .fconst => b.fconstBits(n.ty, n.iconstBits()),
            .slot_addr => b.slotAddr(n.a),
            .symbol_addr => b.symbolAddr(n.a),
            .tls_addr => b.tlsAddr(n.a),
            .select => b.select(try self.materialize(n.a), try self.materialize(n.b), try self.materialize(n.c)),
            .fma => b.fma(try self.materialize(n.a), try self.materialize(n.b), try self.materialize(n.c)),
            else => switch (n.op.shape()) {
                .unary => b.emit(.{ .op = n.op, .ty = n.ty, .aux = n.aux, .a = try self.materialize(n.a) }),
                .binary => b.emit(.{ .op = n.op, .ty = n.ty, .aux = n.aux, .a = try self.materialize(n.a), .b = try self.materialize(n.b) }),
                else => unreachable,
            },
        };
    }

    fn materialize(self: *Elaborator, raw_cid: u32) Error!Value {
        const cid = self.g.resolve(raw_cid);
        const cls = self.g.classes.items[cid];
        if (cls.is_remat_leaf) {
            const n = cls.best_node;
            const key: LeafKey = .{ .op = n.op, .ty = n.ty, .a = n.a, .b = n.b };
            if (self.local_leaves.get(key)) |v| return v;
            const emitted = try self.emitNode(n, cls.origin_inst);
            try self.local_leaves.put(self.a, key, emitted);
            return emitted;
        }
        if (self.emitted[cid] != none) return self.emitted[cid];
        const v = try self.emitNode(cls.best_node, cls.origin_inst);
        if (!self.isRematMemAddr(cid)) self.emitted[cid] = v;
        return v;
    }

    fn emitPinned(self: *Elaborator, i: Value) Error!Value {
        const f = self.g.f;
        const b = self.b;
        var inst = f.inst(i);
        const start = self.scratch.items.len;
        defer self.scratch.shrinkRetainingCapacity(start);
        if (!inst.op.isCore()) {
            for (f.operandList(i)) |u| try self.scratch.append(self.a, try self.materialize(self.g.val_class[u]));
            b.at(f.loc(i));
            defer b.at(0);
            inst.a = try b.words(self.scratch.items[start..]);
            return b.emit(inst);
        }
        switch (inst.op.shape()) {
            .leaf => {},
            .unary => inst.a = try self.materialize(self.g.val_class[inst.a]),
            .binary => {
                inst.a = try self.materialize(self.g.val_class[inst.a]);
                inst.b = try self.materialize(self.g.val_class[inst.b]);
            },
            .list => {
                for (f.operandList(i)) |u| try self.scratch.append(self.a, try self.materialize(self.g.val_class[u]));
                for (f.extraTail(i)) |w| try self.scratch.append(self.a, w);
                inst.a = try b.words(self.scratch.items[start..]);
            },
            .call => {
                try self.scratch.append(self.a, f.extra[inst.a]);
                for (f.operandList(i)) |u| try self.scratch.append(self.a, try self.materialize(self.g.val_class[u]));
                inst.a = try b.words(self.scratch.items[start..]);
            },
            .proj => inst.a = self.orig_map[inst.a],
            .br, .cond_br, .switch_ => unreachable,
        }
        b.at(f.loc(i));
        defer b.at(0);
        return b.emit(inst);
    }

    fn emitEdge(self: *Elaborator, e: function_mod.Edge) Error!builder_mod.Target {
        const args = try self.a.alloc(Value, e.args.len);
        for (e.args, args) |u, *out| out.* = try self.materialize(self.g.val_class[u]);
        return .{ .block = self.fresh_block[e.block], .args = args };
    }

    fn emitTerminator(self: *Elaborator, term: Value) Error!void {
        const f = self.g.f;
        const b = self.b;
        switch (f.op(term)) {
            .br => {
                const target = try self.emitEdge(f.succ(term, 0));
                b.at(f.loc(term));
                defer b.at(0);
                return b.br(target);
            },
            .cond_br => {
                const c = try self.materialize(self.g.val_class[f.a(term)]);
                const t = try self.emitEdge(f.succ(term, 0));
                const e = try self.emitEdge(f.succ(term, 1));
                b.at(f.loc(term));
                defer b.at(0);
                return b.condBr(c, t, e);
            },
            .@"switch" => {
                const x = try self.materialize(self.g.val_class[f.a(term)]);
                const n = f.succCount(term);
                const def = try self.emitEdge(f.succ(term, 0));
                const cases = try self.a.alloc(builder_mod.Case, n - 1);
                var cit = f.switchCases(term);
                for (cases) |*case| {
                    const sc = cit.next().?;
                    case.* = .{ .value = sc.value, .target = try self.emitEdge(sc.edge) };
                }
                b.at(f.loc(term));
                defer b.at(0);
                return b.switch_(x, def, cases);
            },
            else => {
                _ = try self.emitPinned(term);
            },
        }
    }

    fn markAllLive(self: *Elaborator) Allocator.Error!u32 {
        const f = self.g.f;
        const tree = self.g.tree;
        for (tree.order) |blk| {
            const bb = f.blocks[blk];
            var n = bb.first + bb.params;
            const term = bb.terminator();
            while (n < term) : (n += 1) {
                const i: Value = n;
                if (!self.g.pinned[i]) continue;
                if (self.g.pinned_pair[i]) {
                    try self.markClassLive(self.g.val_class[f.a(i)], blk, false);
                    try self.markClassLive(self.g.val_class[f.b(i)], blk, false);
                    n += 1;
                    continue;
                }
                const op_i = f.op(i);
                if (op_i == .proj) continue;
                var oit = f.operands(i);
                var k: u32 = 0;
                while (oit.next()) |u| : (k += 1) {
                    const is_addr = (op_i == .load and k == 0) or (op_i == .store and k == 1);
                    try self.markClassLive(self.g.val_class[u], blk, is_addr);
                }
            }
            var toit = f.operands(term);
            while (toit.next()) |u| try self.markClassLive(self.g.val_class[u], blk, false);
            var sit = f.successors(term);
            while (sit.next()) |e| {
                for (e.args) |arg| try self.markClassLive(self.g.val_class[arg], blk, false);
            }
        }
        var dead_pure: u32 = 0;
        for (tree.order) |blk| {
            const bb = f.blocks[blk];
            for (bb.first + bb.params..bb.terminator()) |n| {
                const i: Value = @intCast(n);
                if (self.g.pinned[i]) continue;
                const cid = self.g.resolve(self.g.val_class[i]);
                if (!self.live[cid]) dead_pure += 1;
            }
        }
        return dead_pure;
    }

    fn build(self: *Elaborator, dead_pure: u32) Error!Function {
        const f = self.g.f;
        const b = self.b;
        const tree = self.g.tree;

        self.propagatePlacements();
        self.g.report.dce = dead_pure;

        var c_idx: usize = self.g.classes.items.len;
        while (c_idx > 0) {
            c_idx -= 1;
            if (!self.live[c_idx]) continue;
            const cls = self.g.classes.items[c_idx];
            if (cls.best_is_leaf or cls.is_remat_leaf or self.isRematMemAddr(@intCast(c_idx))) continue;
            const pblk = self.place_block[c_idx];
            if (pblk == none) continue;
            self.placed_next[c_idx] = self.placed_head[pblk];
            self.placed_head[pblk] = @intCast(c_idx);
        }

        b.begin(self.g.m, f.sig);
        for (tree.order) |blk| self.fresh_block[blk] = try b.block();
        for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);

        for (tree.order) |blk| {
            const bb = f.blocks[blk];
            try b.start(self.fresh_block[blk]);
            if (bb.cold) b.markCold(self.fresh_block[blk]);
            self.local_leaves.clearRetainingCapacity();

            for (bb.first..bb.first + bb.params) |n| {
                const p: Value = @intCast(n);
                const nv = try b.param(f.ty(p));
                self.orig_map[p] = nv;
                self.emitted[self.g.resolve(self.g.val_class[p])] = nv;
            }

            var n = bb.first + bb.params;
            const term = bb.terminator();
            while (n < term) : (n += 1) {
                const i: Value = n;
                if (self.g.pinned_pair[i]) {
                    const a_val = try self.materialize(self.g.val_class[f.a(i)]);
                    const b_val = try self.materialize(self.g.val_class[f.b(i)]);
                    var cmp_inst = f.inst(i);
                    cmp_inst.a = a_val;
                    cmp_inst.b = b_val;
                    b.at(f.loc(i));
                    const nv0 = try b.emit(cmp_inst);
                    var sext_inst = f.inst(i + 1);
                    sext_inst.a = nv0;
                    b.at(f.loc(i + 1));
                    const nv1 = try b.emit(sext_inst);
                    b.at(0);
                    self.orig_map[i] = nv0;
                    self.orig_map[i + 1] = nv1;
                    self.emitted[self.g.resolve(self.g.val_class[i])] = nv0;
                    self.emitted[self.g.resolve(self.g.val_class[i + 1])] = nv1;
                    n += 1;
                    continue;
                }
                if (self.g.pinned[i]) {
                    const nv = try self.emitPinned(i);
                    self.orig_map[i] = nv;
                    self.emitted[self.g.resolve(self.g.val_class[i])] = nv;
                    continue;
                }
                const cid = self.g.resolve(self.g.val_class[i]);
                if (self.live[cid]) {
                    const cls = self.g.classes.items[cid];
                    if (!cls.best_is_leaf and !cls.is_remat_leaf and !self.isRematMemAddr(cid) and self.place_block[cid] == blk and self.emitted[cid] == none) {
                        self.orig_map[i] = try self.materialize(cid);
                    }
                }
            }

            var p_cid = self.placed_head[blk];
            while (p_cid != none) : (p_cid = self.placed_next[p_cid]) {
                if (self.emitted[p_cid] == none) _ = try self.materialize(p_cid);
            }

            try self.emitTerminator(term);
        }

        if (f.facts.len != 0) {
            var fact_map: std.AutoHashMapUnmanaged(Value, fact_mod.Fact) = .empty;
            for (f.facts) |stated| {
                var nv = self.orig_map[stated.value];
                if (nv == none and self.g.val_class[stated.value] != none) {
                    const cid = self.g.resolve(self.g.val_class[stated.value]);
                    nv = self.emitted[cid];
                }
                if (nv == none) continue;
                const nt = b.typeOf(nv) orelse continue;
                if (stated.fact.kind == .range and !nt.isInt()) continue;
                if (stated.fact.kind == .mem and nt != .ptr) continue;
                const slot = try fact_map.getOrPut(self.a, nv);
                if (slot.found_existing) {
                    const prev = slot.value_ptr.*;
                    if (prev.kind == stated.fact.kind and (prev.kind == .range or (prev.object == stated.fact.object and prev.id == stated.fact.id))) {
                        const lo = @max(prev.lo, stated.fact.lo);
                        const hi = @min(prev.hi, stated.fact.hi);
                        if (lo <= hi) {
                            var merged = prev;
                            merged.lo = lo;
                            merged.hi = hi;
                            slot.value_ptr.* = merged;
                        }
                    }
                } else {
                    slot.value_ptr.* = stated.fact;
                }
            }
            var fit = fact_map.iterator();
            while (fit.next()) |entry| {
                try b.fact(entry.key_ptr.*, entry.value_ptr.*);
            }
        }

        return b.finish();
    }
};

pub fn runOn(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, options: Options, report: ?*Report) Error!?Function {
    const insts = f.instCount();
    const blocks = f.blockCount();
    if (insts == 0 or blocks == 0) {
        if (report) |r| r.* = .{};
        return null;
    }

    const reachable: usize = tree.order.len;
    const dom_depth = try a.alloc(u32, reachable);
    const first_child = try a.alloc(u32, reachable);
    const next_sibling = try a.alloc(u32, reachable);
    @memset(dom_depth, 0);
    @memset(first_child, none);
    @memset(next_sibling, none);
    var r_idx: usize = reachable;
    while (r_idx > 1) {
        r_idx -= 1;
        const p = tree.idom[r_idx];
        next_sibling[r_idx] = first_child[p];
        first_child[p] = @intCast(r_idx);
    }
    for (1..reachable) |k| dom_depth[k] = dom_depth[tree.idom[k]] + 1;

    const loop_depth = try computeLoopDepths(a, f, tree);
    var has_reachable_facts = false;
    if (f.facts.len != 0) {
        const home = try a.alloc(BlockId, insts);
        for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));
        for (f.facts) |stated| {
            if (tree.rank[home[stated.value]] != none) {
                has_reachable_facts = true;
                break;
            }
        }
    }
    const val_class = try a.alloc(u32, insts);
    @memset(val_class, none);
    const pinned = try a.alloc(bool, insts);
    @memset(pinned, false);
    const pinned_pair = try a.alloc(bool, insts);
    @memset(pinned_pair, false);

    var g: Graph = .{
        .a = a,
        .m = m,
        .f = f,
        .tree = tree,
        .target = options.target,
        .pointer_bits = if (options.target) |t| t.pointer_bits else options.pointer_bits,
        .has_facts = has_reachable_facts,
        .support = if (has_reachable_facts) try fact_mod.support(a, m, f) else &.{},
        .val_class = val_class,
        .pinned = pinned,
        .pinned_pair = pinned_pair,
        .loop_depth = loop_depth,
        .dom_depth = dom_depth,
        .first_child = first_child,
        .next_sibling = next_sibling,
    };
    try g.classes.ensureTotalCapacityPrecise(a, insts * 2 + 16);
    try g.pool.ensureTotalCapacityPrecise(a, insts * 2 + 16);
    try g.gvn.ensureTotalCapacity(a, insts);
    try g.trail.ensureTotalCapacityPrecise(a, insts);

    try g.processBlock(0);

    const n_classes = g.classes.items.len;
    const live = try a.alloc(bool, n_classes);
    @memset(live, false);
    const address_only = try a.alloc(bool, n_classes);
    @memset(address_only, true);
    const place_block = try a.alloc(BlockId, n_classes);
    @memset(place_block, none);
    const emitted = try a.alloc(Value, n_classes);
    @memset(emitted, none);
    const orig_map = try a.alloc(Value, insts);
    @memset(orig_map, none);
    const fresh_block = try a.alloc(BlockId, blocks);
    @memset(fresh_block, none);
    const placed_head = try a.alloc(u32, blocks);
    @memset(placed_head, none);
    const placed_next = try a.alloc(u32, n_classes);
    @memset(placed_next, none);

    var elab: Elaborator = .{
        .a = a,
        .g = &g,
        .b = b,
        .live = live,
        .address_only = address_only,
        .place_block = place_block,
        .emitted = emitted,
        .orig_map = orig_map,
        .fresh_block = fresh_block,
        .placed_head = placed_head,
        .placed_next = placed_next,
    };

    const dead_pure = try elab.markAllLive();
    if (!g.report.any() and dead_pure == 0) {
        if (report) |r| r.* = .{};
        return null;
    }

    const next = try elab.build(dead_pure);
    if (next.eql(m, f, m)) {
        if (report) |r| r.* = .{};
        return null;
    }
    if (g.has_facts and next.facts.len < f.facts.len) {
        var r2: Report = .{};
        const tree2 = try dom.Tree.init(a, &next);
        if (try runOn(a, m, b, &next, &tree2, options, &r2)) |settled| {
            g.report.add(r2);
            if (report) |r| r.* = g.report;
            return settled;
        }
    }
    if (report) |r| r.* = g.report;
    return next;
}

pub fn function(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, options: Options, report: ?*Report) Error!bool {
    var b = Builder.init(a);
    const tree = try dom.Tree.init(a, f);
    const next = try runOn(a, m, &b, f, &tree, options, report) orelse return false;
    try f.assign(gpa, &next);
    return true;
}

pub fn module(gpa: Allocator, m: *Module, options: Options, report: ?*Report) Error!void {
    var total: Report = .{};
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    for (m.symbols.items) |s| {
        if (s.kind != .function or s.def == none) continue;
        _ = scratch.clearRetainingCapacityLimit(4 << 20);
        var one: Report = .{};
        _ = try function(gpa, scratch.allocator(), m, &m.bodies.items[s.def], options, &one);
        total.add(one);
    }
    if (report) |r| r.* = total;
}
