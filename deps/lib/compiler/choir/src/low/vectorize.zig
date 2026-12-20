const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const loops = @import("loops.zig");
const unroll = @import("unroll.zig");
const slp = @import("slp.zig");
const @"inline" = @import("inline.zig");
const promote = @import("promote.zig");
const dse = @import("dse.zig");
const legal = @import("legal.zig");
const simplify = @import("simplify.zig");
const discipline = @import("discipline/root.zig");
const Producer = @import("producer.zig").Producer;

const Allocator = std.mem.Allocator;
const Op = op_mod.Op;
const Type = op_mod.Type;
const ReduceKind = op_mod.ReduceKind;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const Error = builder_mod.Error;

pub const Report = struct {
    loops: u32 = 0,
    checks: u32 = 0,

    pub fn add(self: *Report, other: Report) void {
        self.loops += other.loops;
        self.checks += other.checks;
    }
};

const max_checks = 8;

const Kind = enum { outside, invariant, index, address, vector, reduction, update, step, other };

const Affine = struct {
    base: Value = none,
    coef: i64 = 0,
    off: i64 = 0,
    sym: Value = none,
    scale: i64 = 0,

    fn sameStart(x: Affine, y: Affine) bool {
        return x.base == y.base and x.sym == y.sym and (x.sym == none or x.scale == y.scale);
    }
};

const Access = struct {
    inst: Value,
    at: Affine,
    store: bool,
};

const Reduction = struct {
    param: Value,
    update: Value,
    op: Op,
    kind: ReduceKind,
};

const Check = struct { earlier: Affine, later: Affine };

const Plan = struct {
    header: BlockId,
    body: []const BlockId,
    entry: BlockId,
    entry_succ: u32,
    induction: Value,
    bound: Value,
    compared: Value,
    cond: Value,
    signed: bool,
    loop: u32,
    lanes: u8,
    width: u8,
    reductions: []const Reduction,
    checks: []const Check,
};

const Loop = struct {
    f: *const Function,
    target: *const legal.Target,
    forest: *const loops.Forest,
    l: u32,
    home: []const BlockId,
    uses: []const u32,
    kind: []Kind,
    affine: []Affine,

    fn inLoop(self: *const Loop, v: Value) bool {
        return self.forest.contains(self.l, self.home[v]);
    }

    fn constant(self: *const Loop, v: Value) ?i64 {
        if (self.f.op(v) != .iconst) return null;
        return @bitCast(self.f.iconstValue(v));
    }

    fn scalarOf(self: *const Loop, v: Value) Kind {
        if (!self.inLoop(v)) return .outside;
        return self.kind[v];
    }

    fn data(k: Kind) bool {
        return k == .outside or k == .invariant;
    }

    fn indexOf(self: *const Loop, v: Value) ?Affine {
        return switch (self.scalarOf(v)) {
            .index, .step => self.affine[v],
            .outside, .invariant => if (self.constant(v)) |c| .{ .off = c } else if (self.f.ty(v).isInt()) .{ .sym = v, .scale = 1 } else null,
            else => null,
        };
    }

    fn sum(x: Affine, y: Affine, sign: i64) ?Affine {
        if (x.base != none or y.base != none) return null;
        if (x.sym != none and y.sym != none) return null;
        const coef = std.math.add(i64, x.coef, std.math.mul(i64, sign, y.coef) catch return null) catch return null;
        const off = std.math.add(i64, x.off, std.math.mul(i64, sign, y.off) catch return null) catch return null;
        if (y.sym != none) return .{ .coef = coef, .off = off, .sym = y.sym, .scale = std.math.mul(i64, sign, y.scale) catch return null };
        return .{ .coef = coef, .off = off, .sym = x.sym, .scale = x.scale };
    }

    fn scaled(x: Affine, k: i64) ?Affine {
        if (x.base != none) return null;
        return .{
            .coef = std.math.mul(i64, x.coef, k) catch return null,
            .off = std.math.mul(i64, x.off, k) catch return null,
            .sym = x.sym,
            .scale = std.math.mul(i64, x.scale, k) catch return null,
        };
    }

    fn classify(self: *Loop, v: Value) Kind {
        const f = self.f;
        const o = f.op(v);
        if (o == .iconst or o == .fconst) return .invariant;
        if (!o.isCore()) return .other;
        switch (o) {
            .add, .sub, .mul, .shl => {
                const x = f.a(v);
                const y = f.b(v);
                const kx = self.scalarOf(x);
                const ky = self.scalarOf(y);
                if (data(kx) and data(ky)) return .invariant;
                if (kx == .index or kx == .step or ky == .index or ky == .step) {
                    const ax = self.indexOf(x) orelse return .other;
                    const ay = self.indexOf(y) orelse return .other;
                    const r: ?Affine = switch (o) {
                        .add => sum(ax, ay, 1),
                        .sub => sum(ax, ay, -1),
                        .mul => if (self.constant(y)) |c| scaled(ax, c) else if (self.constant(x)) |c| scaled(ay, c) else null,
                        .shl => if (self.constant(y)) |c| (if (c >= 0 and c < 32) scaled(ax, @as(i64, 1) << @intCast(c)) else null) else null,
                        else => unreachable,
                    };
                    self.affine[v] = r orelse return .other;
                    return .index;
                }
            },
            .ptr_add => {
                const p = f.a(v);
                const q = f.b(v);
                const kp = self.scalarOf(p);
                const kq = self.scalarOf(q);
                if (data(kp) and data(kq)) return .invariant;
                if (kq == .index or kq == .step or data(kq)) {
                    const at = self.indexOf(q) orelse return .other;
                    if (data(kp)) {
                        if (at.sym != none and at.coef == 0) return .other;
                        self.affine[v] = .{ .base = p, .coef = at.coef, .off = at.off, .sym = at.sym, .scale = at.scale };
                        return .address;
                    }
                    if (kp == .address) {
                        const inner = self.affine[p];
                        const s = sum(.{ .coef = inner.coef, .off = inner.off, .sym = inner.sym, .scale = inner.scale }, at, 1) orelse return .other;
                        self.affine[v] = .{ .base = inner.base, .coef = s.coef, .off = s.off, .sym = s.sym, .scale = s.scale };
                        return .address;
                    }
                }
                return .other;
            },
            else => {},
        }
        if (o.effect() == .pure and !f.isGuarded(v) and o.shape() != .list and o.shape() != .call and o.shape() != .proj) {
            const unary = o.shape() == .unary;
            const binary = o.shape() == .binary;
            if (unary and data(self.scalarOf(f.a(v)))) return .invariant;
            if (binary and data(self.scalarOf(f.a(v))) and data(self.scalarOf(f.b(v)))) return .invariant;
        }
        return switch (o) {
            .load => {
                const flags = f.memFlags(v);
                if (f.b(v) != 0 or flags.@"volatile" or flags.ordering != .plain) return .other;
                if (self.scalarOf(f.a(v)) != .address) return .other;
                return .vector;
            },
            .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .fadd, .fsub, .fmul, .fdiv, .fmin, .fmax => {
                const kx = self.scalarOf(f.a(v));
                const ky = self.scalarOf(f.b(v));
                if (kx == .reduction or ky == .reduction) return .update;
                if ((kx == .vector or data(kx)) and (ky == .vector or data(ky)) and (kx == .vector or ky == .vector)) return .vector;
                return .other;
            },
            .fneg, .fabs, .fsqrt => if (self.scalarOf(f.a(v)) == .vector) .vector else .other,
            else => .other,
        };
    }
};

fn reduceKind(o: Op) ?ReduceKind {
    return switch (o) {
        .add => .add,
        .mul => .mul,
        .@"and" => .@"and",
        .@"or" => .@"or",
        .xor => .xor,
        else => null,
    };
}

fn identity(o: Op) i128 {
    return switch (o) {
        .mul => 1,
        .@"and" => -1,
        else => 0,
    };
}

const Need = struct { op: Op, ty: Type };

fn lanesFor(target: *const legal.Target, width: u8, needs: []const Need, max_trips: ?u64) ?u8 {
    for ([_]u8{ 16, 8, 4, 2 }) |n| {
        if (max_trips) |bound| if (n > bound) continue;
        if (@as(u32, n) * width > 64) continue;
        const fits = for (needs) |need| {
            if (!Type.admitsVector(need.ty, n)) break false;
            const vt = Type.vector(need.ty, n);
            if (!target.keeps(vt) or !target.nativeAt(need.op, vt)) break false;
        } else true;
        if (fits) return n;
    }
    return null;
}

fn plan(
    a: Allocator,
    f: *const Function,
    target: *const legal.Target,
    forest: *const loops.Forest,
    l: u32,
    home: []const BlockId,
    uses: []const u32,
    kind: []Kind,
    affine: []Affine,
    fn_sym: SymbolId,
    dq: discipline.Query,
) Allocator.Error!?Plan {
    if (!forest.natural[l]) return null;
    const h = forest.headers[l];
    const max_trips = if (fn_sym != none) dq.loopTripBound(fn_sym, h) else null;
    if (max_trips != null and max_trips.? < 2) return null;
    for (forest.loopBlocks(l)) |blk| {
        if (forest.innermost[blk] != l) return null;
    }
    var entry: BlockId = none;
    var latch: BlockId = none;
    for (forest.predecessors(h)) |p| {
        if (forest.contains(l, p)) {
            if (latch != none) return null;
            latch = p;
        } else {
            if (entry != none) return null;
            entry = p;
        }
    }
    if (entry == none or latch == none) return null;
    const entry_term = f.terminator(entry);
    var entry_succ: u32 = none;
    for (0..f.succCount(entry_term)) |k| {
        if (f.succ(entry_term, @intCast(k)).block != h) continue;
        if (entry_succ != none) return null;
        entry_succ = @intCast(k);
    }
    const head_term = f.terminator(h);
    if (f.op(head_term) != .cond_br) return null;
    const e0 = f.succ(head_term, 0);
    const e1 = f.succ(head_term, 1);
    const continue_on_true = forest.contains(l, e0.block);
    const into = if (continue_on_true) e0 else e1;
    const out = if (continue_on_true) e1 else e0;
    if (!forest.contains(l, into.block) or forest.contains(l, out.block) or into.args.len != 0) return null;

    var body: std.ArrayList(BlockId) = .empty;
    var blk = into.block;
    while (true) {
        if (blk == h or f.blocks[blk].params != 0 or forest.predecessors(blk).len != 1) return null;
        try body.append(a, blk);
        const term = f.terminator(blk);
        if (f.op(term) != .br) return null;
        const next = f.succ(term, 0);
        if (next.block == h) break;
        if (next.args.len != 0) return null;
        blk = next.block;
        if (body.items.len > 64) return null;
    }
    if (body.items[body.items.len - 1] != latch) return null;
    if (forest.loopSize(l) != body.items.len + 1) return null;
    const back = f.succ(f.terminator(latch), 0);

    var loop: Loop = .{ .f = f, .target = target, .forest = forest, .l = l, .home = home, .uses = uses, .kind = kind, .affine = affine };
    const hb = f.blocks[h];
    var induction: Value = none;
    var reductions: std.ArrayList(Reduction) = .empty;
    for (hb.first..hb.first + hb.params, back.args) |n, arg| {
        const p: Value = @intCast(n);
        const t = f.ty(p);
        if (f.op(arg) == .add and loop.inLoop(arg) and t.isInt() and !t.isVector() and
            ((f.a(arg) == p and loop.constant(f.b(arg)) == 1) or (f.b(arg) == p and loop.constant(f.a(arg)) == 1)))
        {
            if (induction != none) return null;
            induction = p;
            kind[p] = .index;
            affine[p] = .{ .coef = 1 };
            kind[arg] = .step;
            affine[arg] = .{ .coef = 1, .off = 1 };
            continue;
        }
        const ro = f.op(arg);
        const rk = reduceKind(ro) orelse return null;
        if (!t.isInt() or t.isVector() or !loop.inLoop(arg) or uses[arg] != 1) return null;
        if (f.a(arg) != p and f.b(arg) != p) return null;
        if (f.a(arg) == f.b(arg)) return null;
        kind[p] = .reduction;
        try reductions.append(a, .{ .param = p, .update = arg, .op = ro, .kind = rk });
    }
    if (induction == none) return null;
    for (reductions.items) |r| {
        var used: u32 = 0;
        for (body.items) |bb| {
            for (f.blocks[bb].first + f.blocks[bb].params..f.blocks[bb].terminator()) |n| {
                const v: Value = @intCast(n);
                var it = f.uses(v);
                while (it.next()) |u| {
                    if (u == r.param) used += 1;
                }
            }
        }
        if (used != 1) return null;
    }

    const cond = f.a(head_term);
    if (f.op(cond) != .icmp or home[cond] != h) return null;
    var cc = f.intCond(cond);
    if (!continue_on_true) cc = cc.inverted();
    var compared = f.a(cond);
    var bound = f.b(cond);
    if (cc == .ugt or cc == .sgt) {
        compared = f.b(cond);
        bound = f.a(cond);
        cc = cc.swapped();
    }
    if (cc != .ult and cc != .slt) return null;
    if (loop.inLoop(bound)) return null;

    for (hb.first + hb.params..hb.terminator()) |n| {
        const v: Value = @intCast(n);
        if (v == cond) continue;
        const k = loop.classify(v);
        if (k != .index and k != .invariant) return null;
        kind[v] = k;
    }
    const ct = loop.indexOf(compared) orelse return null;
    if (compared != induction and !(loop.scalarOf(compared) == .index and ct.coef == 1 and ct.sym == none and ct.base == none)) return null;

    var accesses: std.ArrayList(Access) = .empty;
    var types: std.ArrayList(Type) = .empty;
    var ops: std.ArrayList(Need) = .empty;
    var width: u8 = 0;
    for (body.items) |bb| {
        const block = f.blocks[bb];
        for (block.first..block.terminator()) |n| {
            const v: Value = @intCast(n);
            if (kind[v] == .step) continue;
            var k: Kind = undefined;
            if (f.op(v) == .store) {
                const flags = f.memFlags(v);
                if (f.ty(v) != .none or flags.@"volatile" or flags.ordering != .plain) return null;
                if (loop.scalarOf(f.b(v)) != .address) return null;
                const sk = loop.scalarOf(f.a(v));
                if (sk != .vector and !Loop.data(sk)) return null;
                const t = f.ty(f.a(v));
                if (t.isVector() or !(t == .i32 or t == .i64 or t == .f32 or t == .f64)) return null;
                if (affine[f.b(v)].coef != t.bytes()) return null;
                try accesses.append(a, .{ .inst = v, .at = affine[f.b(v)], .store = true });
                try types.append(a, t);
                k = .other;
                kind[v] = .vector;
            } else {
                k = loop.classify(v);
                if (k == .other) return null;
                kind[v] = k;
            }
            switch (k) {
                .vector => {
                    const t = f.ty(v);
                    if (t.isVector() or !(t == .i32 or t == .i64 or t == .f32 or t == .f64)) return null;
                    try types.append(a, t);
                    if (f.op(v) == .load) {
                        if (affine[f.a(v)].coef != t.bytes()) return null;
                        try accesses.append(a, .{ .inst = v, .at = affine[f.a(v)], .store = false });
                    } else try ops.append(a, .{ .op = f.op(v), .ty = t });
                },
                .update => {
                    const r = for (reductions.items) |r| {
                        if (r.update == v) break r;
                    } else return null;
                    const other = if (f.a(v) == r.param) f.b(v) else f.a(v);
                    const ko = loop.scalarOf(other);
                    if (ko != .vector and !Loop.data(ko)) return null;
                    try types.append(a, f.ty(v));
                    try ops.append(a, .{ .op = f.op(v), .ty = f.ty(v) });
                },
                else => {},
            }
            if (k == .vector or k == .update or f.op(v) == .store) {
                const t = types.items[types.items.len - 1];
                if (width == 0) width = t.bytes();
                if (width != t.bytes()) return null;
            }
        }
    }
    for (reductions.items) |r| {
        if (kind[r.update] != .update) return null;
    }
    if (accesses.items.len == 0 or width == 0) return null;
    var needs: std.ArrayList(Need) = .empty;
    for (types.items) |t| {
        try needs.append(a, .{ .op = .load, .ty = t });
        try needs.append(a, .{ .op = .store, .ty = t });
        try needs.append(a, .{ .op = .splat, .ty = t });
    }
    for (ops.items) |o| try needs.append(a, o);
    const lanes = lanesFor(target, width, needs.items, max_trips) orelse return null;
    const span: i64 = @as(i64, lanes) * width;

    var checks: std.ArrayList(Check) = .empty;
    for (accesses.items, 0..) |p, i| {
        for (accesses.items[i + 1 ..]) |q| {
            if (!p.store and !q.store) continue;
            if (Affine.sameStart(p.at, q.at)) {
                const d = q.at.off - p.at.off;
                if (d > 0 and d < span) return null;
                continue;
            }
            if (fn_sym != none and dq.disjoint(fn_sym, p.at.base, q.at.base)) continue;
            try checks.append(a, .{ .earlier = p.at, .later = q.at });
        }
    }
    if (checks.items.len > max_checks) return null;

    return .{
        .header = h,
        .body = body.items,
        .entry = entry,
        .entry_succ = entry_succ,
        .induction = induction,
        .bound = bound,
        .compared = compared,
        .cond = cond,
        .signed = cc == .slt,
        .loop = l,
        .lanes = lanes,
        .width = width,
        .reductions = reductions.items,
        .checks = checks.items,
    };
}

fn startAddress(b: *Builder, inner: []const Value, at: Affine) Error!Value {
    var x = try b.convert(.ptr_to_int, .i64, inner[at.base]);
    if (at.sym != none) {
        var s = inner[at.sym];
        if (b.typeOf(s).? != .i64) s = try b.convert(.sext, .i64, s);
        x = try b.binary(.add, x, try b.binary(.mul, s, try b.iconst(.i64, at.scale)));
    }
    if (at.off != 0) x = try b.binary(.add, x, try b.iconst(.i64, at.off));
    return x;
}

const Operands = struct {
    forest: *const loops.Forest,
    home: []const BlockId,
    kind: []const Kind,
    loop: u32,

    fn of(self: Operands, u: Value) Kind {
        return if (self.forest.contains(self.loop, self.home[u])) self.kind[u] else .outside;
    }
};

fn rewrite(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, forest: *const loops.Forest, home: []const BlockId, plans: []const Plan, kind: []const Kind, report: *Report) Error!Function {
    const blocks = f.blockCount();
    b.begin(m, f.sig);
    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    for (tree.order) |blk| fresh[blk] = try b.block();
    const Blocks = struct { pre: BlockId, head: BlockId, body: BlockId, exit: BlockId, checks: []BlockId };
    const extra = try a.alloc(Blocks, plans.len);
    for (plans, extra) |p, *x| {
        x.pre = try b.block();
        x.checks = try a.alloc(BlockId, p.checks.len);
        for (x.checks) |*c| c.* = try b.block();
        x.head = try b.block();
        x.body = try b.block();
        x.exit = try b.block();
    }
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    const map = try a.alloc(Value, f.instCount());
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;
    for (tree.order) |blk| {
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
        for (old.first + old.params..old.terminator()) |n| map[n] = try simplify.copyMapped(a, b, f, @intCast(n), map, &scratch);
        const term = old.terminator();
        dests.clearRetainingCapacity();
        for (0..f.succCount(term)) |k| {
            var d = fresh[f.succ(term, @intCast(k)).block];
            for (plans, extra) |p, x| {
                if (p.entry == blk and p.entry_succ == k) d = x.pre;
            }
            try dests.append(a, d);
        }
        try simplify.emitTerminator(a, b, f, term, map, dests.items, &scratch);
    }

    const inner = try a.alloc(Value, f.instCount());
    const vec = try a.alloc(Value, f.instCount());
    for (plans, extra) |p, x| {
        const own: Operands = .{ .forest = forest, .home = home, .kind = kind, .loop = p.loop };
        @memcpy(inner, map);
        @memset(vec, none);
        const hb = f.blocks[p.header];
        const at_loc = f.loc(f.terminator(p.header));
        try b.start(x.pre);
        b.at(at_loc);
        const incoming = try a.alloc(Value, hb.params);
        for (incoming, 0..) |*v, k| v.* = try b.param(f.ty(hb.first + @as(u32, @intCast(k))));
        for (hb.first + hb.params..hb.terminator()) |n| {
            if (kind[n] == .invariant) inner[n] = try simplify.copyMapped(a, b, f, @intCast(n), inner, &scratch);
        }
        for (p.body) |bb| {
            const block = f.blocks[bb];
            for (block.first..block.terminator()) |n| {
                if (kind[n] == .invariant) inner[n] = try simplify.copyMapped(a, b, f, @intCast(n), inner, &scratch);
            }
        }
        b.at(at_loc);
        var splats: std.AutoHashMapUnmanaged(Value, Value) = .empty;
        for (p.body) |bb| {
            const block = f.blocks[bb];
            for (block.first..block.terminator()) |n| {
                const v: Value = @intCast(n);
                if (kind[v] != .vector and kind[v] != .update) continue;
                const operands: []const Value = switch (f.op(v)) {
                    .load => &.{},
                    .store => &.{f.a(v)},
                    else => if (f.op(v).shape() == .unary) &.{f.a(v)} else &.{ f.a(v), f.b(v) },
                };
                for (operands) |u| {
                    if (own.of(u) == .vector or own.of(u) == .reduction) continue;
                    if (splats.contains(u)) continue;
                    try splats.put(a, u, try b.splat(Type.vector(f.ty(u), p.lanes), inner[u]));
                }
            }
        }
        const head_targets = try a.alloc(Value, hb.params);
        for (head_targets, 0..) |*v, k| {
            const param: Value = hb.first + @as(u32, @intCast(k));
            v.* = incoming[k];
            for (p.reductions) |r| {
                if (r.param == param) v.* = try b.splat(Type.vector(f.ty(param), p.lanes), try b.iconst(f.ty(param), identity(r.op)));
            }
        }
        for (hb.first..hb.first + hb.params, incoming) |n, v| inner[n] = v;
        for (p.checks, 0..) |c, k| {
            if (k > 0) try b.start(x.checks[k - 1]);
            b.at(at_loc);
            const d = try b.binary(.sub, try startAddress(b, inner, c.later), try startAddress(b, inner, c.earlier));
            const reach = @as(i64, p.lanes) * p.width;
            const safe = try b.icmp(.uge, try b.binary(.sub, d, try b.iconst(.i64, 1)), try b.iconst(.i64, reach - 1));
            try b.condBr(safe, .{ .block = x.checks[k] }, .{ .block = fresh[p.header], .args = incoming });
            report.checks += 1;
        }
        if (p.checks.len > 0) try b.start(x.checks[p.checks.len - 1]);
        b.at(at_loc);
        const i_type = f.ty(p.induction);
        const reach: i128 = p.lanes - 1;
        const least: i128 = if (p.signed) -(@as(i128, 1) << @intCast(i_type.bits() - 1)) + reach else reach;
        const room = try b.icmp(if (p.signed) .sge else .uge, inner[p.bound], try b.iconst(i_type, least));
        const limit = try b.binary(.sub, inner[p.bound], try b.iconst(i_type, reach));
        try b.condBr(room, .{ .block = x.head, .args = head_targets }, .{ .block = fresh[p.header], .args = incoming });

        try b.start(x.head);
        const vparams = try a.alloc(Value, hb.params);
        for (vparams, 0..) |*v, k| {
            const param: Value = hb.first + @as(u32, @intCast(k));
            const is_red = for (p.reductions) |r| {
                if (r.param == param) break true;
            } else false;
            v.* = try b.param(if (is_red) Type.vector(f.ty(param), p.lanes) else f.ty(param));
            if (!is_red) inner[param] = v.*;
        }
        for (hb.first + hb.params..hb.terminator()) |n| {
            if (n != p.cond) inner[n] = try simplify.copyMapped(a, b, f, @intCast(n), inner, &scratch);
        }
        b.at(at_loc);
        const fits = try b.icmp(if (p.signed) .slt else .ult, inner[p.compared], limit);
        try b.condBr(fits, .{ .block = x.body }, .{ .block = x.exit });

        try b.start(x.body);
        const next = try a.alloc(Value, hb.params);
        for (p.body) |bb| {
            const block = f.blocks[bb];
            for (block.first..block.terminator()) |n| {
                const v: Value = @intCast(n);
                b.at(f.loc(v));
                switch (kind[v]) {
                    .index, .address, .step => inner[v] = try simplify.copyMapped(a, b, f, v, inner, &scratch),
                    .vector => switch (f.op(v)) {
                        .load => vec[v] = try b.load(Type.vector(f.ty(v), p.lanes), inner[f.a(v)], f.memFlags(v)),
                        .store => {
                            const value = if (own.of(f.a(v)) == .vector) vec[f.a(v)] else splats.get(f.a(v)).?;
                            try b.store(value, inner[f.b(v)], f.memFlags(v));
                        },
                        else => {
                            const x0 = if (own.of(f.a(v)) == .vector) vec[f.a(v)] else splats.get(f.a(v)).?;
                            if (f.op(v).shape() == .unary) {
                                vec[v] = try b.unary(f.op(v), x0);
                            } else {
                                const x1 = if (own.of(f.b(v)) == .vector) vec[f.b(v)] else splats.get(f.b(v)).?;
                                vec[v] = try b.binary(f.op(v), x0, x1);
                            }
                        },
                    },
                    .update => {
                        const r = for (p.reductions) |r| {
                            if (r.update == v) break r;
                        } else unreachable;
                        const k = r.param - hb.first;
                        const other = if (f.a(v) == r.param) f.b(v) else f.a(v);
                        const y = if (own.of(other) == .vector) vec[other] else splats.get(other).?;
                        next[k] = try b.binary(r.op, vparams[k], y);
                    },
                    else => {},
                }
            }
        }
        b.at(at_loc);
        for (next, 0..) |*v, k| {
            const param: Value = hb.first + @as(u32, @intCast(k));
            if (param == p.induction) v.* = try b.binary(.add, vparams[k], try b.iconst(i_type, p.lanes));
        }
        try b.br(.{ .block = x.head, .args = next });

        try b.start(x.exit);
        b.at(at_loc);
        const resume_args = try a.alloc(Value, hb.params);
        for (resume_args, 0..) |*v, k| {
            const param: Value = hb.first + @as(u32, @intCast(k));
            v.* = vparams[k];
            for (p.reductions) |r| {
                if (r.param == param) v.* = try b.binary(r.op, incoming[k], try b.reduce(r.kind, vparams[k]));
            }
        }
        try b.br(.{ .block = fresh[p.header], .args = resume_args });
        b.at(0);
        report.loops += 1;
    }
    for (f.facts) |stated| {
        if (map[stated.value] != none) try b.fact(map[stated.value], stated.fact);
    }
    return try b.finish();
}

pub fn run(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, target: *const legal.Target, report: *Report) Error!?Function {
    return runWith(a, m, b, f, tree, target, none, .empty, report);
}

pub fn runWith(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, target: *const legal.Target, fn_sym: SymbolId, dq: discipline.Query, report: *Report) Error!?Function {
    const forest = try loops.find(a, f, tree) orelse return null;
    const insts = f.instCount();
    const home = try a.alloc(BlockId, insts);
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));
    const uses = try f.useCounts(a);
    const kind = try a.alloc(Kind, insts);
    @memset(kind, .other);
    const affine = try a.alloc(Affine, insts);
    @memset(affine, .{});
    var plans: std.ArrayList(Plan) = .empty;
    for (0..forest.headers.len) |l| {
        if (try plan(a, f, target, &forest, @intCast(l), home, uses, kind, affine, fn_sym, dq)) |p| try plans.append(a, p);
    }
    if (plans.items.len == 0) return null;
    return try rewrite(a, m, b, f, tree, &forest, home, plans.items, kind, report);
}

pub fn function(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, target: *const legal.Target, report: ?*Report) Error!bool {
    return functionWith(gpa, a, m, none, f, target, .empty, report);
}

pub fn functionWith(gpa: Allocator, a: Allocator, m: *const Module, fn_sym: SymbolId, f: *Function, target: *const legal.Target, dq: discipline.Query, report: ?*Report) Error!bool {
    var b = Builder.init(a);
    const tree = try dom.Tree.init(a, f);
    var one: Report = .{};
    const next = try runWith(a, m, &b, f, &tree, target, fn_sym, dq, &one) orelse return false;
    var settled = next;
    try f.assign(gpa, &settled);
    if (report) |r| r.add(one);
    return true;
}

const BumpScope = struct {
    const retain_limit: usize = 4 << 20;

    fn enter(ctx: *anyopaque) Allocator {
        const bump: *alloc_arena.Bump = @ptrCast(@alignCast(ctx));
        return bump.allocator();
    }

    fn leave(ctx: *anyopaque) void {
        const bump: *alloc_arena.Bump = @ptrCast(@alignCast(ctx));
        _ = bump.clearRetainingCapacityLimit(retain_limit);
    }

    fn of(bump: *alloc_arena.Bump) simplify.Scope {
        return .{ .ctx = bump, .enter = enter, .leave = leave };
    }
};

fn isCompactLeaf(f: *const Function) bool {
    if (f.blockCount() != 1 or f.instCount() > 160) return false;
    const bb = f.blocks[0];
    for (bb.first + bb.params..bb.terminator()) |n| {
        const o = f.op(@intCast(n));
        if (!o.isCore()) return false;
        switch (o) {
            .call, .call_indirect, .tail_call, .tail_call_indirect, .frame_addr, .atomic_rmw, .cmpxchg, .fence => return false,
            else => {},
        }
    }
    return true;
}

fn isStraightLineStoreLeaf(f: *const Function) bool {
    if (f.blockCount() != 1 or f.instCount() > 240) return false;
    const bb = f.blocks[0];
    var stores: u32 = 0;
    for (bb.first + bb.params..bb.terminator()) |n| {
        const o = f.op(@intCast(n));
        if (!o.isCore()) return false;
        switch (o) {
            .call, .call_indirect, .tail_call, .tail_call_indirect, .frame_addr, .atomic_rmw, .cmpxchg, .fence => return false,
            .store => stores += 1,
            else => {},
        }
    }
    return stores >= 4;
}

pub fn module(gpa: Allocator, m: *Module, target: *const legal.Target, report: ?*Report) Error!void {
    return moduleWithProducer(gpa, m, target, .{}, report);
}

pub fn moduleWithProducer(gpa: Allocator, m: *Module, target: *const legal.Target, producer: Producer, report: ?*Report) Error!void {
    const has_acquire = m.findIntrinsic(discipline.primitives.acquire_name) != null;
    var pb = Builder.init(gpa);
    defer pb.deinit();
    var arena = alloc_arena.Bump.init(gpa);
    defer arena.deinit();
    var pass = alloc_arena.Bump.init(gpa);
    defer pass.deinit();
    const scope = BumpScope.of(&pass);

    if (m.bodies.items.len > 1) {
        const saved = try gpa.alloc(bool, m.symbols.items.len);
        defer gpa.free(saved);
        var any_candidate = false;
        for (m.symbols.items, 0..) |*s, idx| {
            saved[idx] = s.inlinable;
            if (s.kind == .function and s.def != none and s.inlinable and isStraightLineStoreLeaf(&m.bodies.items[s.def])) {
                any_candidate = true;
            } else {
                s.inlinable = false;
            }
        }
        defer for (m.symbols.items, saved) |*s, was| {
            s.inlinable = was;
        };
        if (any_candidate) {
            const touched = try gpa.alloc(bool, m.bodies.items.len);
            defer gpa.free(touched);
            try @"inline".module(gpa, m, .{ .weight = 160 }, touched, null);
            for (m.symbols.items, 0..) |s, sym_idx| {
                if (s.kind != .function or s.def == none or s.def >= touched.len or !touched[s.def]) continue;
                const sym_id: SymbolId = @intCast(sym_idx);
                const body = &m.bodies.items[s.def];
                _ = try promote.functionInPlace(gpa, &arena, m, &pb, body, null);
                {
                    var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
                    defer if (fq) |*q| q.deinit(gpa);
                    const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
                    _ = try dse.functionInPlace(gpa, &arena, m, &pb, body, sym_id, .{ .producer = producer, .discipline = dq }, null);
                }
                {
                    var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
                    defer if (fq) |*q| q.deinit(gpa);
                    const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
                    _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
                    _ = pass.clearRetainingCapacityLimit(BumpScope.retain_limit);
                    _ = try simplify.functionScoped(gpa, arena.allocator(), scope, m, sym_id, body, dq, null);
                }
            }
        }
    }

    const compacted = try gpa.alloc(bool, m.symbols.items.len);
    defer gpa.free(compacted);
    @memset(compacted, false);
    var any_compacted = false;

    for (m.symbols.items, 0..) |s, sym_idx| {
        if (s.kind != .function or s.def == none) continue;
        const sym_id: SymbolId = @intCast(sym_idx);
        const body = &m.bodies.items[s.def];
        const a = arena.allocator();

        var unrolled_const = false;
        for (0..4) |_| {
            _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
            if (!try unroll.constantFunction(gpa, a, m, body, .{}, null)) break;
            unrolled_const = true;
            var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
            defer if (fq) |*q| q.deinit(gpa);
            const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
            _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
            _ = pass.clearRetainingCapacityLimit(BumpScope.retain_limit);
            _ = try simplify.functionScoped(gpa, a, scope, m, sym_id, body, dq, null);
        }
        if (unrolled_const) {
            _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
            _ = try unroll.mergeLinearFunction(gpa, a, m, body);
            _ = try promote.functionInPlace(gpa, &arena, m, &pb, body, null);
            {
                var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
                defer if (fq) |*q| q.deinit(gpa);
                const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
                _ = try dse.functionInPlace(gpa, &arena, m, &pb, body, sym_id, .{ .producer = producer, .discipline = dq }, null);
            }
            {
                var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
                defer if (fq) |*q| q.deinit(gpa);
                const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
                _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
                _ = pass.clearRetainingCapacityLimit(BumpScope.retain_limit);
                _ = try simplify.functionScoped(gpa, a, scope, m, sym_id, body, dq, null);
            }
            _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
            _ = try unroll.mergeLinearFunction(gpa, a, m, body);
        }

        _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
        const slp_changed = try slp.function(gpa, a, m, body, target, null);
        if (slp_changed) {
            _ = try promote.functionInPlace(gpa, &arena, m, &pb, body, null);
            {
                var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
                defer if (fq) |*q| q.deinit(gpa);
                const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
                _ = try dse.functionInPlace(gpa, &arena, m, &pb, body, sym_id, .{ .producer = producer, .discipline = dq }, null);
            }
            {
                var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
                defer if (fq) |*q| q.deinit(gpa);
                const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
                _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
                _ = pass.clearRetainingCapacityLimit(BumpScope.retain_limit);
                _ = try simplify.functionScoped(gpa, a, scope, m, sym_id, body, dq, null);
            }
        }
        if ((unrolled_const or slp_changed) and s.inlinable and isCompactLeaf(body)) {
            compacted[sym_idx] = true;
            any_compacted = true;
        }

        {
            var fq = try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, true);
            defer fq.deinit(gpa);
            _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
            _ = try functionWith(gpa, a, m, sym_id, body, target, fq.asQuery(), report);
        }

        _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
        const sr_changed = try unroll.strengthReduceFunction(gpa, a, m, body, null);
        const rt_changed = blk_rt: {
            var fq = try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, true);
            defer fq.deinit(gpa);
            _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
            break :blk_rt try unroll.runtimeFunctionWith(gpa, a, m, sym_id, body, .{}, fq.asQuery(), null);
        };
        if (sr_changed or rt_changed) {
            var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
            defer if (fq) |*q| q.deinit(gpa);
            const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
            _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
            _ = pass.clearRetainingCapacityLimit(BumpScope.retain_limit);
            _ = try simplify.functionScoped(gpa, a, scope, m, sym_id, body, dq, null);
        }
    }

    if (any_compacted and m.bodies.items.len > 1) {
        const saved = try gpa.alloc(bool, m.symbols.items.len);
        defer gpa.free(saved);
        for (m.symbols.items, 0..) |*s, idx| {
            saved[idx] = s.inlinable;
            s.inlinable = saved[idx] and compacted[idx];
        }
        defer for (m.symbols.items, saved) |*s, was| {
            s.inlinable = was;
        };
        const touched = try gpa.alloc(bool, m.bodies.items.len);
        defer gpa.free(touched);
        try @"inline".module(gpa, m, .{ .weight = 220 }, touched, null);
        for (m.symbols.items, 0..) |s, sym_idx| {
            if (s.kind != .function or s.def == none or s.def >= touched.len or !touched[s.def]) continue;
            const sym_id: SymbolId = @intCast(sym_idx);
            const body = &m.bodies.items[s.def];
            _ = try promote.functionInPlace(gpa, &arena, m, &pb, body, null);
            {
                var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
                defer if (fq) |*q| q.deinit(gpa);
                const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
                _ = try dse.functionInPlace(gpa, &arena, m, &pb, body, sym_id, .{ .producer = producer, .discipline = dq }, null);
            }
            {
                var fq = if (has_acquire) try discipline.analyzeFunctionCustodyAndLoops(gpa, m, sym_id, body, null, false) else null;
                defer if (fq) |*q| q.deinit(gpa);
                const dq: discipline.Query = if (fq) |*q| q.asQuery() else .empty;
                _ = arena.clearRetainingCapacityLimit(BumpScope.retain_limit);
                _ = pass.clearRetainingCapacityLimit(BumpScope.retain_limit);
                _ = try simplify.functionScoped(gpa, arena.allocator(), scope, m, sym_id, body, dq, null);
            }
        }
    }
}
