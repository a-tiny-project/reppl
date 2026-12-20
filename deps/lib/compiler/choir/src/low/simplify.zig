const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const loops = @import("loops.zig");
const eval = @import("eval.zig");
const aegraph = @import("aegraph.zig");
const discipline = @import("discipline/root.zig");

const Allocator = std.mem.Allocator;
const Op = op_mod.Op;
const Module = module_mod.Module;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const Error = builder_mod.Error;

pub const Report = struct {
    determined: u32 = 0,
    decided: u32 = 0,
    passed: u32 = 0,
    blocks: u32 = 0,
    params: u32 = 0,
    insts: u32 = 0,
    recast: u32 = 0,
    hoisted: u32 = 0,
    merged: u32 = 0,
    split: u32 = 0,
    if_converted: u32 = 0,
    dead_loops: u32 = 0,
    aegraph: u32 = 0,
    rounds: u32 = 0,

    fn any(self: Report) bool {
        return self.determined != 0 or self.decided != 0 or self.passed != 0 or self.blocks != 0 or self.params != 0 or self.insts != 0 or self.recast != 0 or self.hoisted != 0 or self.merged != 0 or self.split != 0 or self.if_converted != 0 or self.dead_loops != 0 or self.aegraph != 0;
    }

    pub fn add(self: *Report, other: Report) void {
        inline for (@typeInfo(Report).@"struct".field_names) |name| @field(self, name) += @field(other, name);
    }
};

const Arg = struct {
    v: Value,
    bits: ?u64 = null,

    fn eql(x: Arg, y: Arg) bool {
        if (x.bits) |p| return y.bits != null and y.bits.? == p;
        return y.bits == null and x.v == y.v;
    }
};

const Known = struct {
    bits: u64,
    block: BlockId,
    next: u32,
};

const Frame = struct {
    block: BlockId,
    args: []Arg,
};

const Way = struct {
    from: BlockId = 0,
    block: BlockId,
    args: []Arg,
    frames: []const Frame = &.{},
    slot: u32 = 0,

    fn eql(x: Way, y: Way) bool {
        if (x.block != y.block or x.frames.len != 0 or y.frames.len != 0) return false;
        for (x.args, y.args) |p, q| {
            if (!p.eql(q)) return false;
        }
        return true;
    }
};

const Phi = struct {
    block: BlockId,
    of: Value,
    args: []Arg,
    live: bool = false,
    as: Value = none,
};

const Entering = struct {
    from: BlockId,
    k: u32,
    edge_at: u32,
};

const Plan = struct {
    ways: []Way = &.{},
    straight: bool = false,
};

const ValueHashContext = struct {
    pub fn hash(_: ValueHashContext, k: Value) u64 {
        const x: u64 = k;
        return (x *% 0x9e3779b97f4a7c15) ^ (x >> 16);
    }
    pub fn eql(_: ValueHashContext, x: Value, y: Value) bool {
        return x == y;
    }
};

const U64HashContext = struct {
    pub fn hash(_: U64HashContext, k: u64) u64 {
        const x = k *% 0x9e3779b97f4a7c15;
        return x ^ (x >> 32);
    }
    pub fn eql(_: U64HashContext, x: u64, y: u64) bool {
        return x == y;
    }
};

const Pass = struct {
    a: Allocator,
    m: *const Module,
    f: *const Function,
    b: *Builder,
    tree: *const dom.Tree,
    rep: []Value,
    bits: []u64,
    constant: std.DynamicBitSetUnmanaged,
    noted: std.DynamicBitSetUnmanaged,
    heads: std.HashMapUnmanaged(Value, u32, ValueHashContext, 80) = .empty,
    known: std.ArrayList(Known) = .empty,
    home: []BlockId,
    preds: []const Entering,
    pred_start: []const u32,
    incoming: []u32,
    header: []bool,
    headers: bool,
    passable: []bool,
    bypassable: []bool,
    passed: []bool,
    phis: std.ArrayList(Phi) = .empty,
    reads: std.HashMapUnmanaged(u64, Arg, U64HashContext, 80) = .empty,
    frames: std.ArrayList(Frame) = .empty,
    plans: []Plan,
    live: std.DynamicBitSetUnmanaged,
    work: std.ArrayList(Value) = .empty,
    into_start: []u32 = &.{},
    into_ways: []*const Way = &.{},
    phis_of: []std.ArrayList(u32) = &.{},
    order: std.ArrayList(BlockId) = .empty,
    fresh: []BlockId = &.{},
    map: []Value = &.{},
    uses: []u32,
    recast: []Value = &.{},
    slice_head: []Value = &.{},
    slice_next: []Value = &.{},
    way_seen: []u32 = &.{},
    way_multi: []u32 = &.{},
    scratch: std.ArrayList(u32) = .empty,
    report: Report = .{},

    fn intoOf(self: *const Pass, blk: BlockId) []const *const Way {
        return self.into_ways[self.into_start[blk]..self.into_start[blk + 1]];
    }

    fn rootOf(self: *const Pass, operand: Value) Value {
        const first = self.rep[operand];
        if (first == operand) return operand;
        var v = first;
        while (self.rep[v] != v) v = self.rep[v];
        return v;
    }

    fn resolve(self: *const Pass, operand: Value, at: BlockId) Arg {
        const v = self.rootOf(operand);
        if (self.constant.isSet(v)) return .{ .v = v, .bits = self.bits[v] };
        if (self.known.items.len == 0 or !self.noted.isSet(v)) return .{ .v = v };
        var k = self.heads.get(v).?;
        while (k != none) : (k = self.known.items[k].next) {
            const e = self.known.items[k];
            if (self.tree.dominates(e.block, at)) return .{ .v = v, .bits = e.bits };
        }
        return .{ .v = v };
    }

    fn onEdgeAt(self: *const Pass, from: BlockId, term: Value, k: u32, edge_at: u32, operand: Value) Arg {
        const f = self.f;
        const r = self.resolve(operand, from);
        if (r.bits != null) return r;
        switch (f.op(term)) {
            .cond_br => if (self.rootOf(f.a(term)) == r.v) return .{ .v = r.v, .bits = @intFromBool(k == 0) },
            .@"switch" => if (k != 0 and self.rootOf(f.a(term)) == r.v) return .{ .v = r.v, .bits = f.switchCaseValueAtEdge(edge_at) & f.ty(r.v).mask() },
            else => {},
        }
        return r;
    }

    fn isZero(self: *const Pass, operand: Value, at: BlockId) bool {
        const y = self.resolve(operand, at);
        if (y.bits) |z| return z == 0;
        if (self.f.op(y.v) != .splat) return false;
        const e = self.resolve(self.f.a(y.v), at);
        return e.bits != null and e.bits.? == 0;
    }

    fn settle(self: *Pass, i: Value, value: u64) void {
        self.constant.set(i);
        self.bits[i] = value;
        self.report.determined += 1;
    }

    fn stands(self: *Pass, i: Value, for_: Value) void {
        self.rep[i] = for_;
        self.report.determined += 1;
    }

    fn determine(self: *Pass, i: Value, at: BlockId) void {
        const f = self.f;
        const o = f.op(i);
        if (!o.isCore()) return;
        const t = f.ty(i);
        if (o == .iconst) return;
        if (o.effect() != .pure or f.isGuarded(i)) return;
        if (o == .extract) {
            const lane = f.aux(i);
            var cur = self.resolve(f.a(i), at).v;
            var steps: u8 = 0;
            while (steps < 32) : (steps += 1) {
                const co = f.op(cur);
                if (co == .splat) {
                    const elem = self.resolve(f.a(cur), at);
                    if (elem.bits) |r| if (t.isInt()) return self.settle(i, r);
                    self.stands(i, elem.v);
                    return;
                } else if (co == .insert) {
                    if (f.aux(cur) == lane) {
                        const elem = self.resolve(f.b(cur), at);
                        if (elem.bits) |r| if (t.isInt()) return self.settle(i, r);
                        self.stands(i, elem.v);
                        return;
                    }
                    cur = self.resolve(f.a(cur), at).v;
                } else break;
            }
            return;
        }
        if (o == .insert and t.isVector()) {
            const lanes = t.lanes();
            if (lanes <= 16) {
                var filled: u32 = 0;
                const full: u32 = (@as(u32, 1) << @intCast(lanes)) - 1;
                var src_vec: Value = none;
                var cur: Value = i;
                var steps: u8 = 0;
                var ok = true;
                while (steps < 32 and filled != full) : (steps += 1) {
                    const co = f.op(cur);
                    if (co == .insert) {
                        const ln = f.aux(cur);
                        const bit: u32 = @as(u32, 1) << @intCast(ln);
                        if ((filled & bit) == 0) {
                            const ev = self.resolve(f.b(cur), at).v;
                            if (f.op(ev) != .extract or f.aux(ev) != ln) {
                                ok = false;
                                break;
                            }
                            const sv = self.resolve(f.a(ev), at).v;
                            if (f.ty(sv) != t or (src_vec != none and src_vec != sv)) {
                                ok = false;
                                break;
                            }
                            src_vec = sv;
                            filled |= bit;
                        }
                        cur = self.resolve(f.a(cur), at).v;
                    } else if (co == .splat) {
                        const missing = full ^ filled;
                        if (missing == 0 or (missing & (missing - 1)) != 0) {
                            ok = false;
                            break;
                        }
                        const ln: u32 = @ctz(missing);
                        const ev = self.resolve(f.a(cur), at).v;
                        if (f.op(ev) != .extract or f.aux(ev) != ln) {
                            ok = false;
                            break;
                        }
                        const sv = self.resolve(f.a(ev), at).v;
                        if (f.ty(sv) != t or (src_vec != none and src_vec != sv)) {
                            ok = false;
                            break;
                        }
                        src_vec = sv;
                        filled = full;
                        break;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if (ok and filled == full and src_vec != none) {
                    self.stands(i, src_vec);
                    return;
                }
            }
            return;
        }
        if (o == .icmp and f.intCond(i) == .ne) {
            const x = self.resolve(f.a(i), at).v;
            if (f.op(x) == .zext and f.ty(f.a(x)).element() == .i1 and self.isZero(f.b(i), at)) {
                return self.stands(i, self.resolve(f.a(x), at).v);
            }
        }
        switch (o.family()) {
            .int_binary => {
                if (o == .smin or o == .smax or o == .umin or o == .umax) {
                    const xv = self.resolve(f.a(i), at);
                    const yv = self.resolve(f.b(i), at);
                    if (xv.eql(yv)) {
                        if (xv.bits) |r| if (t.isInt()) return self.settle(i, r);
                        self.stands(i, xv.v);
                        return;
                    }
                }
                if (!t.isInt()) return;
                const mask = t.mask();
                const x = self.resolve(f.a(i), at);
                const y = self.resolve(f.b(i), at);
                if (x.bits != null and y.bits != null) {
                    if (eval.intArith(o, t, x.bits.?, y.bits.?)) |r| self.settle(i, r);
                    return;
                }
                const c = y.bits orelse x.bits orelse return;
                const other = if (y.bits != null) x.v else y.v;
                switch (o) {
                    .add, .xor => if (c == 0) self.stands(i, other),
                    .sub => if (c == 0 and y.bits != null) self.stands(i, other),
                    .@"or" => if (c == 0) self.stands(i, other) else if (c == mask) self.settle(i, mask),
                    .@"and" => if (c == mask) self.stands(i, other) else if (c == 0) self.settle(i, 0),
                    .mul => if (c == 1) self.stands(i, other) else if (c == 0) self.settle(i, 0),
                    .shl, .lshr, .ashr, .rotl, .rotr => if (y.bits != null and c & (t.bits() - 1) == 0) self.stands(i, other),
                    .umin => if (c == 0) self.settle(i, 0) else if (c == mask) self.stands(i, other),
                    .umax => if (c == mask) self.settle(i, mask) else if (c == 0) self.stands(i, other),
                    .smin => {
                        const smax_u = mask >> 1;
                        const smin_u = smax_u + 1;
                        if (c == smin_u) self.settle(i, smin_u) else if (c == smax_u) self.stands(i, other);
                    },
                    .smax => {
                        const smax_u = mask >> 1;
                        const smin_u = smax_u + 1;
                        if (c == smax_u) self.settle(i, smax_u) else if (c == smin_u) self.stands(i, other);
                    },
                    else => {},
                }
            },
            .int_unary => {
                if (!t.isInt()) return;
                if (self.resolve(f.a(i), at).bits) |x| self.settle(i, eval.intUnary(o, t, x));
            },
            .convert => {
                const xt = f.ty(f.a(i));
                if (!t.isInt() or !xt.isInt()) return;
                switch (o) {
                    .zext, .sext, .trunc => if (self.resolve(f.a(i), at).bits) |x| self.settle(i, eval.intConvert(o, t, xt, x)),
                    else => {},
                }
            },
            .select => {
                const vs = f.operandList(i);
                const x = self.resolve(vs[1], at);
                const y = self.resolve(vs[2], at);
                const kept = if (self.resolve(vs[0], at).bits) |c| (if (c != 0) x else y) else if (x.eql(y)) x else return;
                if (kept.bits) |r| {
                    if (t.isInt()) return self.settle(i, r);
                }
                self.stands(i, kept.v);
            },
            .overflow, .icmp => {
                const xt = f.ty(f.a(i));
                if (!xt.isInt()) return;
                const x = self.resolve(f.a(i), at);
                const y = self.resolve(f.b(i), at);
                const p = x.bits orelse return;
                const q = y.bits orelse return;
                const holds = if (o.family() == .icmp) eval.intCompare(f.intCond(i), xt, p, q) else eval.overflows(o, xt, p, q);
                self.settle(i, @intFromBool(holds));
            },
            else => {},
        }
    }

    fn guarding(self: *const Pass, blk: BlockId) bool {
        const b = self.f.blocks[blk];
        if (self.incoming[blk] != 1 or b.params == 0) return false;
        const e = self.preds[self.pred_start[blk]];
        const term = self.f.terminator(e.from);
        if (self.f.succCount(term) <= 1) return false;
        if (self.f.facts.len != 0) {
            for (b.first..b.first + b.params) |p| {
                if (self.f.fact(@intCast(p)) != null) return true;
            }
        }
        const args = self.f.edgeAt(e.edge_at).args;
        return switch (self.f.op(term)) {
            .cond_br => blk2: {
                const c = self.f.a(term);
                if (self.f.op(c) != .icmp) break :blk2 false;
                const a = self.f.a(c);
                const y = self.f.b(c);
                for (args) |arg| if (arg == a or arg == y) break :blk2 true;
                break :blk2 false;
            },
            .@"switch" => blk2: {
                if (e.k == 0) break :blk2 false;
                const x = self.f.a(term);
                for (args) |arg| if (arg == x) break :blk2 true;
                break :blk2 false;
            },
            else => false,
        };
    }

    fn same(self: *Pass, p: Value, blk: BlockId) void {
        const f = self.f;
        if (f.facts.len != 0 and f.fact(p) != null) return;
        const j = p - f.blocks[blk].first;
        var one: ?Arg = null;
        var one_ok = true;
        var raw: ?Value = null;
        var raw_ok = true;
        for (self.preds[self.pred_start[blk]..self.pred_start[blk + 1]]) |e| {
            const arg = f.edgeAt(e.edge_at).args[j];
            const base = self.resolve(arg, e.from);
            const r = self.onEdgeAt(e.from, f.terminator(e.from), e.k, e.edge_at, arg);
            if (one_ok and !(r.bits == null and r.v == p)) {
                if (one) |seen| {
                    if (!seen.eql(r)) one_ok = false;
                } else one = r;
            }
            if (raw_ok and !(base.bits == null and base.v == p)) {
                if (base.bits != null) {
                    raw_ok = false;
                } else if (raw) |seen| {
                    if (seen != base.v) raw_ok = false;
                } else raw = base.v;
            }
            if (!one_ok and !raw_ok) return;
        }
        if (one_ok) {
            if (one) |r| {
                if (r.bits) |c| self.settle(p, c) else self.stands(p, r.v);
                return;
            }
        }
        if (raw_ok) {
            if (raw) |v| self.stands(p, v);
        }
    }

    fn note(self: *Pass, v: Value, value: u64, block: BlockId) Allocator.Error!void {
        const at: u32 = @intCast(self.known.items.len);
        const slot = try self.heads.getOrPut(self.a, v);
        try self.known.append(self.a, .{ .bits = value, .block = block, .next = if (slot.found_existing) slot.value_ptr.* else none });
        slot.value_ptr.* = at;
        self.noted.set(v);
    }

    fn values(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const ops = f.insts.items(.op);
        const tys = f.insts.items(.ty);
        for (ops, tys, 0..) |o, t, n| {
            if (o != .iconst or !t.isInt()) continue;
            const i: Value = @intCast(n);
            self.constant.set(i);
            self.bits[i] = f.iconstValue(i) & t.mask();
        }
        defer for (self.tree.order) |blk| {
            const b = f.blocks[blk];
            if (blk == 0 or b.params == 0 or self.guarding(blk)) continue;
            for (b.first..b.first + b.params) |p| {
                if (self.rep[p] == p and !self.constant.isSet(p)) self.same(@intCast(p), blk);
            }
        };
        for (self.tree.order) |blk| {
            const b = f.blocks[blk];
            if (blk != 0 and b.params != 0 and !self.guarding(blk)) {
                for (b.first..b.first + b.params) |p| self.same(@intCast(p), blk);
            }
            for (b.first + b.params..b.terminator()) |i| self.determine(@intCast(i), blk);
            const term = b.terminator();
            switch (f.op(term)) {
                .cond_br => {
                    const c = self.resolve(f.a(term), blk);
                    if (c.bits != null) continue;
                    var sit = f.successors(term);
                    var k: u32 = 0;
                    while (sit.next()) |e| : (k += 1) {
                        if (self.incoming[e.block] == 1) try self.note(c.v, @intFromBool(k == 0), e.block);
                    }
                },
                .@"switch" => {
                    const x = self.resolve(f.a(term), blk);
                    if (x.bits != null) continue;
                    const mask = f.ty(x.v).mask();
                    var cit = f.switchCases(term);
                    while (cit.next()) |sc| {
                        if (self.incoming[sc.edge.block] == 1) try self.note(x.v, sc.value & mask, sc.edge.block);
                    }
                },
                else => {},
            }
        }
    }

    fn markBypassUse(self: *Pass, blk: BlockId, u: Value, remaining: *u32) void {
        const hb = self.home[u];
        if (hb != blk and self.bypassable[hb] and u >= self.f.blocks[hb].first + self.f.blocks[hb].params) {
            self.bypassable[hb] = false;
            remaining.* -= 1;
        }
    }

    fn passages(self: *Pass) Allocator.Error!void {
        const f = self.f;
        if (f.blockCount() <= 1) return;
        var bypass_candidates: u32 = 0;
        for (self.tree.order) |blk| {
            const b = f.blocks[blk];
            if (blk == 0 or b.cold) continue;
            if (self.header[blk] and !self.headers) continue;
            const term_op = f.op(b.terminator());
            if (b.count == b.params + 1) {
                self.passable[blk] = switch (term_op) {
                    .br, .cond_br, .@"switch" => true,
                    else => false,
                };
                continue;
            }
            if ((term_op == .cond_br or term_op == .@"switch") and !self.header[blk]) {
                var pure_only = true;
                for (b.first + b.params..b.terminator()) |n| {
                    const i: Value = @intCast(n);
                    const o = f.op(i);
                    if (!o.isCore() or o == .proj or o.effect() != .pure or f.isGuarded(i)) {
                        pure_only = false;
                        break;
                    }
                }
                if (pure_only) {
                    self.bypassable[blk] = true;
                    bypass_candidates += 1;
                }
            }
        }
        if (bypass_candidates == 0) return;
        const ops = f.insts.items(.op);
        const as = f.insts.items(.a);
        const bs = f.insts.items(.b);
        const extra = f.extra;
        for (self.tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |n| {
                const o = ops[n];
                const a_val = as[n];
                const b_val = bs[n];
                if (!o.isCore()) {
                    for (extra[a_val..][0..b_val]) |u| {
                        self.markBypassUse(blk, u, &bypass_candidates);
                        if (bypass_candidates == 0) return;
                    }
                    continue;
                }
                switch (o.shape()) {
                    .leaf => {},
                    .unary, .proj => {
                        self.markBypassUse(blk, a_val, &bypass_candidates);
                        if (bypass_candidates == 0) return;
                    },
                    .binary => {
                        self.markBypassUse(blk, a_val, &bypass_candidates);
                        self.markBypassUse(blk, b_val, &bypass_candidates);
                        if (bypass_candidates == 0) return;
                    },
                    .list => {
                        for (extra[a_val..][0..b_val]) |u| {
                            self.markBypassUse(blk, u, &bypass_candidates);
                            if (bypass_candidates == 0) return;
                        }
                    },
                    .call => {
                        for (extra[a_val + 1 ..][0..b_val]) |u| {
                            self.markBypassUse(blk, u, &bypass_candidates);
                            if (bypass_candidates == 0) return;
                        }
                    },
                    .br => {
                        for (f.edgeAt(a_val).args) |u| {
                            self.markBypassUse(blk, u, &bypass_candidates);
                            if (bypass_candidates == 0) return;
                        }
                    },
                    .cond_br, .switch_ => {
                        self.markBypassUse(blk, a_val, &bypass_candidates);
                        if (bypass_candidates == 0) return;
                        var sit = f.successors(@intCast(n));
                        while (sit.next()) |e| {
                            for (e.args) |u| {
                                self.markBypassUse(blk, u, &bypass_candidates);
                                if (bypass_candidates == 0) return;
                            }
                        }
                    },
                }
            }
        }
    }

    fn along(self: *const Pass, operand: Value, from: BlockId, term: Value, k: u32, edge_at: u32) Arg {
        const v = self.rootOf(operand);
        if (self.f.op(v) == .param) {
            const blk = self.home[v];
            var n = self.frames.items.len;
            while (n != 0) {
                n -= 1;
                const frame = self.frames.items[n];
                if (frame.block == blk) return frame.args[v - self.f.blocks[blk].first];
            }
        }
        const r = self.resolve(v, self.frames.items[self.frames.items.len - 1].block);
        if (r.bits != null) return r;
        return self.onEdgeAt(from, term, k, edge_at, v);
    }

    fn evalAlong(self: *const Pass, operand: Value, blk: BlockId, from: BlockId, term: Value, k: u32, edge_at: u32, depth: u8) Arg {
        const f = self.f;
        const v = self.rootOf(operand);
        if (self.home[v] != blk or f.op(v) == .param or self.constant.isSet(v) or depth >= 8) {
            return self.along(v, from, term, k, edge_at);
        }
        const o = f.op(v);
        if (!o.isCore() or o.effect() != .pure or f.isGuarded(v)) return .{ .v = v };
        const t = f.ty(v);
        switch (o.family()) {
            .icmp, .overflow => {
                const xt = f.ty(f.a(v));
                if (!xt.isInt()) return .{ .v = v };
                const x = self.evalAlong(f.a(v), blk, from, term, k, edge_at, depth + 1);
                const y = self.evalAlong(f.b(v), blk, from, term, k, edge_at, depth + 1);
                const p = x.bits orelse return .{ .v = v };
                const q = y.bits orelse return .{ .v = v };
                const holds = if (o.family() == .icmp) eval.intCompare(f.intCond(v), xt, p, q) else eval.overflows(o, xt, p, q);
                return .{ .v = v, .bits = @intFromBool(holds) };
            },
            .int_binary => {
                if (!t.isInt()) return .{ .v = v };
                const x = self.evalAlong(f.a(v), blk, from, term, k, edge_at, depth + 1);
                const y = self.evalAlong(f.b(v), blk, from, term, k, edge_at, depth + 1);
                if (x.bits != null and y.bits != null) {
                    if (eval.intArith(o, t, x.bits.?, y.bits.?)) |r| return .{ .v = v, .bits = r };
                    return .{ .v = v };
                }
                const c = y.bits orelse x.bits orelse return .{ .v = v };
                const mask = t.mask();
                switch (o) {
                    .@"and" => if (c == 0) return .{ .v = v, .bits = 0 },
                    .@"or" => if (c == mask) return .{ .v = v, .bits = mask },
                    .mul => if (c == 0) return .{ .v = v, .bits = 0 },
                    else => {},
                }
                return .{ .v = v };
            },
            .int_unary => {
                if (!t.isInt()) return .{ .v = v };
                const x = self.evalAlong(f.a(v), blk, from, term, k, edge_at, depth + 1);
                if (x.bits) |p| return .{ .v = v, .bits = eval.intUnary(o, t, p) };
                return .{ .v = v };
            },
            .convert => {
                const xt = f.ty(f.a(v));
                if (!t.isInt() or !xt.isInt()) return .{ .v = v };
                switch (o) {
                    .zext, .sext, .trunc => {
                        const x = self.evalAlong(f.a(v), blk, from, term, k, edge_at, depth + 1);
                        if (x.bits) |p| return .{ .v = v, .bits = eval.intConvert(o, t, xt, p) };
                    },
                    else => {},
                }
                return .{ .v = v };
            },
            .select => {
                const vs = f.operandList(v);
                const c = self.evalAlong(vs[0], blk, from, term, k, edge_at, depth + 1);
                if (c.bits) |cb| return self.evalAlong(if (cb != 0) vs[1] else vs[2], blk, from, term, k, edge_at, depth + 1);
                return .{ .v = v };
            },
            else => return .{ .v = v },
        }
    }

    const Chosen = struct {
        k: u32,
        edge_at: u32,
        edge: function_mod.Edge,
    };

    fn chosenEdge(self: *const Pass, term: Value, value: u64) Chosen {
        const f = self.f;
        if (f.op(term) == .cond_br) {
            const base = f.b(term);
            const e0 = f.edgeAt(base);
            if (value != 0) return .{ .k = 0, .edge_at = base, .edge = e0 };
            const at1 = base + 2 + @as(u32, @intCast(e0.args.len));
            return .{ .k = 1, .edge_at = at1, .edge = f.edgeAt(at1) };
        }
        const mask = f.ty(f.a(term)).mask();
        var cit = f.switchCases(term);
        var k: u32 = 1;
        while (true) : (k += 1) {
            const case_at = cit.at;
            const sc = cit.next() orelse break;
            if ((sc.value & mask) == value) return .{ .k = k, .edge_at = case_at + 2, .edge = sc.edge };
        }
        const def_at = f.b(term) + 1;
        return .{ .k = 0, .edge_at = def_at, .edge = f.edgeAt(def_at) };
    }

    fn followEdge(self: *Pass, from: BlockId, term: Value, k: u32, edge_at: u32, first: function_mod.Edge, several: bool) Allocator.Error!Way {
        const f = self.f;
        var block = first.block;
        var args = try self.a.alloc(Arg, first.args.len);
        for (first.args, args) |v, *out| out.* = self.onEdgeAt(from, term, k, edge_at, v);
        const direct: Way = .{ .from = from, .block = block, .args = args };
        var kept = direct;
        var counted: usize = 0;
        self.frames.clearRetainingCapacity();
        while (self.passable[block] or self.bypassable[block]) {
            if (self.frames.items.len == f.blockCount()) return direct;
            const t = f.terminator(block);
            const bypass = self.bypassable[block];
            try self.frames.append(self.a, .{ .block = block, .args = args });
            const forward = f.op(t) == .br;
            const next = if (forward)
                f.edgeAt(f.a(t))
            else if (self.evalAlong(f.a(t), block, from, term, k, edge_at, 0).bits) |c|
                self.chosenEdge(t, c).edge
            else
                break;
            if (self.guarding(next.block)) break;
            const onward = try self.a.alloc(Arg, next.args.len);
            if (bypass) {
                var uses_body = false;
                for (next.args, onward) |v, *out| {
                    const ev = self.evalAlong(v, block, from, term, k, edge_at, 0);
                    if (ev.bits != null) {
                        out.* = ev;
                    } else {
                        const rv = self.rootOf(v);
                        if (self.home[rv] == block and f.op(rv) != .param and !self.constant.isSet(rv)) {
                            uses_body = true;
                            break;
                        }
                        out.* = self.along(v, from, term, k, edge_at);
                    }
                }
                if (uses_body) break;
            } else {
                for (next.args, onward) |v, *out| out.* = self.along(v, from, term, k, edge_at);
            }
            block = next.block;
            args = onward;
            if (several and forward) continue;
            kept = .{ .from = from, .block = block, .args = args };
            counted = self.frames.items.len;
        }
        if (counted == 0) return direct;
        kept.frames = try self.a.dupe(Frame, self.frames.items[0..counted]);
        for (kept.frames) |frame| self.passed[frame.block] = true;
        self.report.passed += @intCast(counted);
        return kept;
    }

    fn emptyTarget(self: *const Pass, way: Way) ?BlockId {
        if (way.frames.len != 0 or way.args.len != 0) return null;
        if (!self.passable[way.block]) return way.block;
        const t = self.f.terminator(way.block);
        if (self.f.op(t) != .br) return way.block;
        const edge = self.f.edgeAt(self.f.a(t));
        return if (edge.args.len == 0) edge.block else way.block;
    }

    fn commonTarget(self: *const Pass, ways: []const Way) ?BlockId {
        for (ways[1..]) |w| {
            if (!ways[0].eql(w)) break;
        } else return ways[0].block;
        const join = self.emptyTarget(ways[0]) orelse return null;
        for (ways[1..]) |w| if (self.emptyTarget(w) != join) return null;
        return join;
    }

    fn plan(self: *Pass) Allocator.Error!void {
        const f = self.f;
        for (self.tree.order) |blk| {
            const term = f.terminator(blk);
            const n = f.succCount(term);
            if (n == 0) continue;
            const p = &self.plans[blk];
            if (n != 1) {
                if (self.resolve(f.a(term), blk).bits) |c| {
                    const ch = self.chosenEdge(term, c);
                    p.ways = try self.a.alloc(Way, 1);
                    p.ways[0] = try self.followEdge(blk, term, ch.k, ch.edge_at, ch.edge, false);
                    p.straight = true;
                    self.report.decided += 1;
                    continue;
                }
            }
            p.ways = try self.a.alloc(Way, n);
            var sit = f.successors(term);
            var k: u32 = 0;
            while (true) : (k += 1) {
                const edge_at = sit.at;
                const e = sit.next() orelse break;
                p.ways[k] = try self.followEdge(blk, term, k, edge_at, e, n != 1);
            }
            if (n == 1) {
                p.straight = true;
            } else if (n >= 2) {
                const sel = self.rootOf(f.a(term));
                if (self.way_seen.len == 0) {
                    const blocks = f.blockCount();
                    self.way_seen = try self.a.alloc(u32, blocks);
                    self.way_multi = try self.a.alloc(u32, blocks);
                    @memset(self.way_seen, 0);
                    @memset(self.way_multi, 0);
                }
                const stamp = blk + 1;
                var any_multi = false;
                for (p.ways) |w| {
                    if (self.way_seen[w.block] == stamp) {
                        self.way_multi[w.block] = stamp;
                        any_multi = true;
                    } else {
                        self.way_seen[w.block] = stamp;
                    }
                }
                if (any_multi) {
                    for (p.ways) |*w| {
                        if (self.way_multi[w.block] != stamp) continue;
                        for (w.args) |*arg| {
                            if (arg.bits != null and arg.v == sel) arg.bits = null;
                        }
                        for (w.frames) |frame| {
                            for (frame.args) |*arg| {
                                if (arg.bits != null and arg.v == sel) arg.bits = null;
                            }
                        }
                    }
                }
                if (self.commonTarget(p.ways)) |join| {
                    p.ways[0].block = join;
                    p.ways = p.ways[0..1];
                    p.straight = true;
                    self.report.decided += 1;
                }
            }
        }
    }

    fn reach(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const blocks = f.blockCount();
        const seen = try self.a.alloc(bool, blocks);
        @memset(seen, false);
        const into_start = try self.a.alloc(u32, blocks + 1);
        @memset(into_start, 0);
        var stack: std.ArrayList(struct { block: BlockId, next: u32 }) = .empty;
        try stack.ensureTotalCapacity(self.a, blocks);
        try self.order.ensureTotalCapacity(self.a, blocks);
        var visited_ways: std.ArrayList(*const Way) = .empty;
        try visited_ways.ensureTotalCapacity(self.a, self.preds.len);
        stack.appendAssumeCapacity(.{ .block = 0, .next = 0 });
        seen[0] = true;
        while (stack.items.len != 0) {
            const top = &stack.items[stack.items.len - 1];
            const ways = self.plans[top.block].ways;
            if (top.next < ways.len) {
                const w = &ways[ways.len - 1 - top.next];
                top.next += 1;
                w.slot = into_start[w.block + 1];
                into_start[w.block + 1] += 1;
                try visited_ways.append(self.a, w);
                if (!seen[w.block]) {
                    seen[w.block] = true;
                    stack.appendAssumeCapacity(.{ .block = w.block, .next = 0 });
                }
                continue;
            }
            self.order.appendAssumeCapacity(top.block);
            _ = stack.pop();
        }
        std.mem.reverse(BlockId, self.order.items);
        for (1..blocks + 1) |k| into_start[k] += into_start[k - 1];
        const into_ways = try self.a.alloc(*const Way, visited_ways.items.len);
        for (visited_ways.items) |w| into_ways[into_start[w.block] + w.slot] = w;
        self.into_start = into_start;
        self.into_ways = into_ways;
        self.report.blocks = blocks - @as(u32, @intCast(self.order.items.len));
    }

    fn variable(self: *const Pass, v: Value) bool {
        return v < self.f.instCount() and self.f.op(v) == .param and self.passed[self.home[v]];
    }

    fn final(self: *Pass, r: Arg, at: BlockId) Allocator.Error!Arg {
        if (self.report.passed == 0 or r.bits != null or !self.variable(r.v) or self.home[r.v] == at) return r;
        return self.read(r.v, at);
    }

    fn read(self: *Pass, p: Value, at: BlockId) Allocator.Error!Arg {
        const key = @as(u64, p) << 32 | at;
        if (self.reads.get(key)) |r| return r;
        const ways = self.intoOf(at);
        std.debug.assert(ways.len != 0);
        if (ways.len == 1) {
            const r = try self.via(p, ways[0]);
            try self.reads.put(self.a, key, r);
            return r;
        }
        const index = self.phis.items.len;
        const r: Arg = .{ .v = self.f.instCount() + @as(u32, @intCast(index)) };
        try self.phis.append(self.a, .{ .block = at, .of = p, .args = try self.a.alloc(Arg, ways.len) });
        try self.reads.put(self.a, key, r);
        for (ways, 0..) |w, k| {
            const arriving = try self.via(p, w);
            self.phis.items[index].args[k] = arriving;
        }
        return r;
    }

    fn via(self: *Pass, p: Value, w: *const Way) Allocator.Error!Arg {
        const blk = self.home[p];
        var n = w.frames.len;
        while (n != 0) {
            n -= 1;
            if (w.frames[n].block == blk) return self.final(w.frames[n].args[p - self.f.blocks[blk].first], w.from);
        }
        if (w.from == blk) return .{ .v = p };
        return self.read(p, w.from);
    }

    fn reading(self: *Pass, operand: Value, at: BlockId) Allocator.Error!Arg {
        return self.final(self.resolve(operand, at), at);
    }

    fn mark(self: *Pass, r: Arg) Allocator.Error!void {
        if (r.bits == null and r.v >= self.f.instCount()) {
            const phi = &self.phis.items[r.v - self.f.instCount()];
            if (phi.live) return;
            phi.live = true;
            try self.work.append(self.a, r.v);
            return;
        }
        if (r.bits != null and self.f.op(r.v) != .iconst) return;
        if (self.live.isSet(r.v)) return;
        self.live.set(r.v);
        try self.work.append(self.a, r.v);
    }

    fn used(self: *Pass, r: Arg) Allocator.Error!void {
        if (r.bits == null and r.v < self.f.instCount()) self.uses[r.v] += 1;
        try self.mark(r);
    }

    fn stored(self: *Pass, i: Value, at: BlockId) Allocator.Error!Arg {
        const f = self.f;
        const r = try self.reading(f.a(i), at);
        if (f.ty(i) != .none or f.memFlags(i).ordering != .plain) return r;
        if (r.bits != null or r.v >= f.instCount()) return r;
        if (f.op(r.v) != .bitcast or f.isGuarded(r.v)) return r;
        return self.reading(f.a(r.v), at);
    }

    fn truncated(self: *Pass, i: Value, r: Arg) ?Value {
        const f = self.f;
        if (f.ty(i) != .none or r.bits != null or r.v >= f.instCount()) return null;
        const flags = f.memFlags(i);
        if (flags.ordering != .plain or flags.@"volatile" or f.fact(i) != null) return null;
        const t = r.v;
        if (f.op(t) != .trunc or f.isGuarded(t) or self.uses[t] != 1 or !f.ty(t).isVector()) return null;
        const src = f.ty(f.a(t));
        if (!src.element().isWideInt() or !f.ty(t).element().isWideInt()) return null;
        return f.a(t);
    }

    fn joined(self: *Pass, i: Value, r: Arg) ?[2]Value {
        const f = self.f;
        if (f.ty(i) != .none or f.isGuarded(i) or r.bits != null or r.v >= f.instCount()) return null;
        const flags = f.memFlags(i);
        if (flags.ordering != .plain or flags.@"volatile" or f.fact(i) != null) return null;
        const s = r.v;
        if (f.op(s) != .shuffle or f.isGuarded(s) or self.uses[s] != 1) return null;
        const vs = f.operandList(s);
        const part = f.ty(vs[0]);
        if (part.element() == .i1 or f.ty(s).lanes() != 2 * part.lanes()) return null;
        for (0..f.ty(s).lanes()) |k| if (f.shuffleLane(s, @intCast(k)) != k) return null;
        return .{ vs[0], vs[1] };
    }

    fn forwarded(self: *Pass, i: Value, at: BlockId) Allocator.Error!?Arg {
        const f = self.f;
        if (f.op(i) != .shuffle or f.isGuarded(i)) return null;
        const t = f.ty(i);
        const vs = f.operandList(i);
        var src: ?Arg = null;
        for (0..t.lanes()) |k| {
            const n = f.ty(vs[0]).lanes();
            const idx = f.shuffleLane(i, @intCast(k));
            var r = try self.reading(if (idx < n) vs[0] else vs[1], at);
            var lane = if (idx < n) idx else idx - n;
            if (r.bits == null and r.v < f.instCount() and f.op(r.v) == .shuffle and !f.isGuarded(r.v)) {
                const inner = f.operandList(r.v);
                const m = f.ty(inner[0]).lanes();
                const j = f.shuffleLane(r.v, lane);
                r = try self.reading(if (j < m) inner[0] else inner[1], at);
                lane = if (j < m) j else j - m;
            }
            if (lane != k or r.bits != null or r.v >= f.instCount()) return null;
            if (src) |prior| {
                if (prior.v != r.v) return null;
            } else src = r;
        }
        const found = src orelse return null;
        if (found.v == i or f.ty(found.v) != t) return null;
        return found;
    }

    fn vectorMinMax(self: *Pass, i: Value, at: BlockId) Allocator.Error!?struct { op: Op, a: Arg, b: Arg } {
        const f = self.f;
        if (!f.ty(i).isVector() or !f.ty(i).element().isWideInt() or f.isGuarded(i) or f.fact(i) != null) return null;
        const vs = f.operandList(i);
        const cr = try self.reading(vs[0], at);
        if (cr.bits != null or cr.v >= f.instCount() or f.op(cr.v) != .icmp) return null;
        if (f.ty(cr.v) != f.ty(i).withElement(.i1) or f.ty(f.a(cr.v)) != f.ty(i)) return null;
        const ca = try self.reading(f.a(cr.v), at);
        const cb = try self.reading(f.b(cr.v), at);
        const tv = try self.reading(vs[1], at);
        const ev = try self.reading(vs[2], at);
        const direct = ca.eql(tv) and cb.eql(ev);
        const flipped = ca.eql(ev) and cb.eql(tv);
        if (!direct and !flipped) return null;
        const mm: Op = switch (f.intCond(cr.v)) {
            .slt, .sle => if (direct) .smin else .smax,
            .sgt, .sge => if (direct) .smax else .smin,
            .ult, .ule => if (direct) .umin else .umax,
            .ugt, .uge => if (direct) .umax else .umin,
            else => return null,
        };
        return .{ .op = mm, .a = tv, .b = ev };
    }

    fn recasts(self: *Pass) Allocator.Error!void {
        const f = self.f;
        for (self.order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |n| {
                const i: Value = @intCast(n);
                if (!self.live.isSet(i) or f.isGuarded(i)) continue;
                const op = f.op(i);
                if (op == .shuffle) {
                    if (try self.forwarded(i, blk) != null) self.report.recast += 1;
                    continue;
                }
                if (op == .select) {
                    if (try self.vectorMinMax(i, blk) != null) self.report.recast += 1;
                    continue;
                }
                if (op == .store) {
                    const r = try self.stored(i, blk);
                    if (self.truncated(i, r) != null or self.joined(i, r) != null) self.report.recast += 1;
                    continue;
                }
                if (op != .bitcast and op != .zext and op != .sext and op != .trunc) continue;
                const r = try self.reading(f.a(i), blk);
                if (r.bits != null or r.v >= f.instCount()) continue;
                const l = r.v;
                if (f.op(l) != .load or f.isGuarded(l)) continue;
                const flags = f.memFlags(l);
                if (flags.ordering != .plain) continue;
                if (self.uses[l] != 1 or f.fact(l) != null) continue;
                switch (op) {
                    .bitcast => {
                        if (f.b(l) != 0) continue;
                    },
                    .zext, .sext => {
                        if (flags.@"volatile" or f.fact(i) != null) continue;
                        const dst_ty = f.ty(i);
                        const src_ty = f.ty(l);
                        const mem_ty = f.memoryType(l);
                        if (dst_ty.isVector()) {
                            if (f.b(l) != 0 or !src_ty.isVector() or src_ty.lanes() != dst_ty.lanes()) continue;
                            const de = dst_ty.element();
                            const se = src_ty.element();
                            if (!de.isWideInt() or !se.isWideInt() or se.bits() >= de.bits()) continue;
                        } else if (!dst_ty.isWideInt() or !src_ty.isInt() or src_ty == .i1 or !mem_ty.isInt() or mem_ty == .i1 or mem_ty.bits() >= dst_ty.bits()) continue;
                        if (f.b(l) != 0 and flags.sign != (op == .sext)) continue;
                    },
                    .trunc => {
                        if (flags.@"volatile" or f.fact(i) != null) continue;
                        if (f.b(l) != 0 or f.ty(l) != .i64 or f.ty(i) != .i32) continue;
                    },
                    else => unreachable,
                }
                if (self.recast.len == 0) {
                    self.recast = try self.a.alloc(Value, f.instCount());
                    @memset(self.recast, none);
                }
                self.recast[l] = i;
                self.report.recast += 1;
            }
        }
        try self.slicedLoads();
    }

    fn sliceOf(self: *Pass, s: Value, at: BlockId) Allocator.Error!?struct { Value, u32 } {
        const f = self.f;
        if (f.op(s) != .shuffle or f.isGuarded(s)) return null;
        const vs = f.operandList(s);
        const r = try self.reading(vs[0], at);
        if (r.bits != null or r.v >= f.instCount()) return null;
        const l = r.v;
        if (f.op(l) != .load or f.isGuarded(l) or f.b(l) != 0 or f.fact(l) != null) return null;
        const flags = f.memFlags(l);
        if (flags.ordering != .plain or flags.@"volatile" or !f.ty(l).isVector()) return null;
        const first = f.shuffleLane(s, 0);
        for (0..f.ty(s).lanes()) |k| if (f.shuffleLane(s, @intCast(k)) != first + k) return null;
        if (first + f.ty(s).lanes() > f.ty(l).lanes()) return null;
        var refs: u32 = 0;
        for (vs) |v| {
            const o = try self.reading(v, at);
            if (o.bits != null or o.v != l) {
                if (v != vs[0]) continue;
                return null;
            }
            refs += 1;
        }
        return .{ l, refs };
    }

    fn slicedLoads(self: *Pass) Allocator.Error!void {
        const f = self.f;
        var refs: []u32 = &.{};
        for (self.order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |n| {
                const s: Value = @intCast(n);
                if (!self.live.isSet(s) or f.op(s) != .shuffle) continue;
                const found = try self.sliceOf(s, blk) orelse continue;
                if (refs.len == 0) {
                    refs = try self.a.alloc(u32, f.instCount());
                    @memset(refs, 0);
                }
                refs[found[0]] += found[1];
            }
        }
        if (refs.len == 0) return;
        for (self.order.items) |blk| {
            const b = f.blocks[blk];
            var n = b.terminator();
            while (n > b.first + b.params) {
                n -= 1;
                const s: Value = @intCast(n);
                if (!self.live.isSet(s) or f.op(s) != .shuffle) continue;
                const found = try self.sliceOf(s, blk) orelse continue;
                const l = found[0];
                if (refs[l] != self.uses[l] or (self.recast.len != 0 and self.recast[l] != none)) continue;
                if (self.slice_head.len == 0) {
                    self.slice_head = try self.a.alloc(Value, f.instCount());
                    self.slice_next = try self.a.alloc(Value, f.instCount());
                    @memset(self.slice_head, none);
                    @memset(self.slice_next, none);
                }
                self.slice_next[s] = self.slice_head[l];
                self.slice_head[l] = s;
                self.report.recast += 1;
            }
        }
    }

    fn resolveBaseDirect(self: *const Pass, ptr_v: Value, depth: u8) Base {
        if (depth >= 32) return .{};
        const root = self.rootOf(ptr_v);
        const f = self.f;
        switch (f.op(root)) {
            .slot_addr => return .{ .kind = .slot, .id = f.a(root), .const_off = 0 },
            .symbol_addr => if (self.m.symbols.items[f.a(root)].kind == .data) {
                return .{ .kind = .data, .id = f.a(root), .const_off = 0 };
            },
            .ptr_add => {
                const b0 = self.resolveBaseDirect(f.a(root), depth + 1);
                if (b0.kind != .unknown) {
                    var next_off: ?u64 = null;
                    if (b0.const_off) |off0| {
                        if (self.resolve(f.b(root), self.home[root]).bits) |off1| {
                            if (off0 <= std.math.maxInt(u64) - off1) next_off = off0 + off1;
                        }
                    }
                    return .{ .kind = b0.kind, .id = b0.id, .const_off = next_off };
                }
            },
            else => {},
        }
        return .{};
    }

    fn functionSlot(self: *const Pass, i: Value) ?module_mod.SymbolId {
        const f = self.f;
        const m = self.m;
        if (f.op(i) != .load or f.ty(i) != .ptr or f.b(i) != 0 or f.isGuarded(i) or f.fact(i) != null) return null;
        if (m.address_bytes != op_mod.Type.ptr.bytes()) return null;
        const flags = f.memFlags(i);
        if (flags.ordering != .plain or flags.@"volatile") return null;
        const base = self.resolveBaseDirect(f.a(i), 0);
        if (base.kind != .data or !isLoadSafeToSpeculate(m, f, i, base)) return null;
        const table = m.symbol(base.id);
        const d = m.data.items[table.def];
        if (table.linkage != .local or d.writable or d.relocs.len > 32) return null;
        const offset = base.const_off.?;
        var result: ?module_mod.SymbolId = null;
        for (d.relocs) |r| {
            if (r.offset >= offset + m.address_bytes or @as(u64, r.offset) + m.address_bytes <= offset) continue;
            if (r.offset != offset or r.addend != 0 or result != null) return null;
            result = r.symbol;
        }
        return result;
    }

    fn knownCall(self: *const Pass, i: Value) ?module_mod.SymbolId {
        const f = self.f;
        const m = self.m;
        if (f.op(i) != .call_indirect and f.op(i) != .tail_call_indirect) return null;
        const addr = self.rootOf(f.operandList(i)[0]);
        const sym = if (f.op(addr) == .symbol_addr) f.a(addr) else self.functionSlot(addr) orelse return null;
        const callee = m.symbol(sym);
        if (callee.kind != .function or callee.linkage != .local or callee.def == none) return null;
        const sig = f.callSig(m, i);
        if (callee.sig != sig and !module_mod.sigEql(m, callee.sig, m, sig)) return null;
        return sym;
    }

    fn ptrRootAndOffset(self: *const Pass, v: Value, at: BlockId) struct { root: Value, off: u64 } {
        var cur = self.rootOf(v);
        var off: u64 = 0;
        var depth: u8 = 0;
        while (depth < 8 and self.f.op(cur) == .ptr_add) : (depth += 1) {
            const r = self.resolve(self.f.b(cur), at);
            const delta = r.bits orelse break;
            if (off > std.math.maxInt(u64) - delta) break;
            off += delta;
            cur = self.rootOf(self.f.a(cur));
        }
        return .{ .root = cur, .off = off };
    }

    fn drainWork(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const ops = f.insts.items(.op);
        const as = f.insts.items(.a);
        const bs = f.insts.items(.b);
        const extra = f.extra;
        while (self.work.pop()) |v| {
            if (v >= f.instCount()) {
                var k: usize = 0;
                while (k < self.phis.items[v - f.instCount()].args.len) : (k += 1) try self.used(self.phis.items[v - f.instCount()].args[k]);
                continue;
            }
            const blk = self.home[v];
            const o = ops[v];
            if (o == .param) {
                if (blk == 0) continue;
                const j = v - f.blocks[blk].first;
                for (self.intoOf(blk)) |w| try self.used(try self.final(w.args[j], w.from));
                continue;
            }
            if (o == .store) {
                const kept = try self.stored(v, blk);
                if (!kept.eql(try self.reading(as[v], blk))) self.report.recast += 1;
                try self.used(kept);
                try self.used(try self.reading(bs[v], blk));
                continue;
            }
            if (!o.isCore()) {
                for (extra[as[v]..][0..bs[v]]) |u| try self.used(try self.reading(u, blk));
                continue;
            }
            switch (o.shape()) {
                .leaf, .br => {},
                .unary, .proj, .cond_br, .switch_ => try self.used(try self.reading(as[v], blk)),
                .binary => {
                    try self.used(try self.reading(as[v], blk));
                    try self.used(try self.reading(bs[v], blk));
                },
                .list => for (extra[as[v]..][0..bs[v]]) |u| try self.used(try self.reading(u, blk)),
                .call => {
                    const direct = self.knownCall(v) != null;
                    if (direct) self.report.recast += 1;
                    for (f.operandList(v)[@intFromBool(direct)..]) |u| try self.used(try self.reading(u, blk));
                },
            }
        }
    }

    fn coveredBySameBlockLiveAccess(self: *const Pass, blk: BlockId, i: Value) bool {
        const f = self.f;
        const dead_flags = f.memFlags(i);
        const dead_align_log2 = dead_flags.align_log2;
        const dead_align: u64 = @as(u64, 1) << dead_align_log2;
        const dead_bytes: u64 = f.memoryType(i).bytes();
        const dp = self.ptrRootAndOffset(f.a(i), blk);
        const b = f.blocks[blk];

        var scan = i;
        var steps: u32 = 0;
        while (scan > b.first + b.params and steps < 32) : (steps += 1) {
            scan -= 1;
            const o = f.op(scan);
            if (!o.isCore()) {
                if (self.m.intrinsics.items[@backingInt(o) - Op.core_count].effect != .pure) break;
                continue;
            }
            if (o == .call or o == .call_indirect or o == .tail_call or o == .tail_call_indirect or o == .fence) break;
            if ((o == .load or o == .store) and self.live.isSet(scan)) {
                const lf = f.memFlags(scan);
                const lp_val = if (o == .load) f.a(scan) else f.b(scan);
                const lp = self.ptrRootAndOffset(lp_val, blk);
                if (lp.root == dp.root and lf.align_log2 >= dead_align_log2 and dp.off >= lp.off) {
                    const delta = dp.off - lp.off;
                    const live_bytes: u64 = f.memoryType(scan).bytes();
                    if (delta <= live_bytes and dead_bytes <= live_bytes - delta and (delta & (dead_align - 1)) == 0) return true;
                }
            }
        }
        return false;
    }

    fn liveness(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const ops = f.insts.items(.op);
        const has_facts = f.facts.len != 0;
        var deferred_loads: std.ArrayList(Value) = .empty;
        for (self.order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |n| {
                const i: Value = @intCast(n);
                const o = ops[n];
                if (o == .load and !f.isGuarded(i) and (!has_facts or f.fact(i) == null)) {
                    const flags = f.memFlags(i);
                    if (flags.ordering == .plain and !flags.@"volatile") {
                        try deferred_loads.append(self.a, i);
                        continue;
                    }
                }
                if (!o.isCore() or o == .proj or o.effect() != .pure or f.isGuarded(i)) try self.mark(.{ .v = i });
            }
            const term = b.terminator();
            if (f.succCount(term) != 0 and self.plans[blk].straight) continue;
            if (f.op(term) == .tail_call_indirect) {
                try self.mark(.{ .v = term });
                continue;
            }
            var oit = f.operands(term);
            while (oit.next()) |u| try self.used(try self.reading(u, blk));
        }
        try self.drainWork();
        for (deferred_loads.items) |i| {
            if (self.live.isSet(i)) continue;
            const ab = self.resolveBaseDirect(f.a(i), 0);
            if (isLoadSafeToSpeculate(self.m, f, i, ab)) continue;
            if (self.coveredBySameBlockLiveAccess(self.home[i], i)) continue;
            try self.mark(.{ .v = i });
        }
        if (self.work.items.len != 0) try self.drainWork();
        try self.recasts();
        for (self.order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first..b.terminator()) |n| {
                if (self.live.isSet(n) or (blk == 0 and n < b.first + b.params)) continue;
                if (n < b.first + b.params) self.report.params += 1 else self.report.insts += 1;
            }
        }
    }

    fn use(self: *Pass, r: Arg, at: BlockId) Error!Value {
        if (r.bits) |c| {
            if (self.f.op(r.v) == .iconst and self.map[r.v] != none and !self.passed[self.home[r.v]] and self.tree.dominates(self.home[r.v], at)) return self.map[r.v];
            return self.b.iconstBits(self.f.ty(r.v), c);
        }
        if (r.v >= self.f.instCount()) return self.phis.items[r.v - self.f.instCount()].as;
        return self.map[r.v];
    }

    fn copy(self: *Pass, i: Value, at: BlockId) Error!Value {
        const f = self.f;
        var inst = f.inst(i);
        const start = self.scratch.items.len;
        defer self.scratch.shrinkRetainingCapacity(start);
        if (!inst.op.isCore()) {
            for (f.operandList(i)) |u| try self.scratch.append(self.a, try self.use(try self.reading(u, at), at));
            inst.a = try self.b.words(self.scratch.items[start..]);
            return self.b.emit(inst);
        }
        switch (inst.op) {
            .store => {
                const r = try self.stored(i, at);
                if (self.joined(i, r)) |parts| {
                    const base = try self.use(try self.reading(inst.b, at), at);
                    const flags = f.memFlags(i);
                    const bytes = f.ty(parts[0]).bytes();
                    var lf = flags;
                    lf.align_log2 = @min(flags.align_log2, @as(u6, @intCast(@ctz(bytes))));
                    var first = inst;
                    first.a = try self.use(try self.reading(parts[0], at), at);
                    first.b = base;
                    _ = try self.b.emit(first);
                    var second = inst;
                    second.a = try self.use(try self.reading(parts[1], at), at);
                    second.b = try self.b.ptrAdd(base, try self.b.iconstBits(.i64, bytes));
                    second.aux = @bitCast(lf);
                    self.report.recast += 1;
                    return self.b.emit(second);
                }
                if (self.truncated(i, r)) |src| {
                    inst.ty = f.ty(r.v);
                    inst.a = try self.use(try self.reading(src, at), at);
                    self.report.recast += 1;
                } else inst.a = try self.use(r, at);
                inst.b = try self.use(try self.reading(inst.b, at), at);
                return self.b.emit(inst);
            },
            .load => if (self.slice_head.len != 0 and self.slice_head[i] != none) {
                const base = try self.use(try self.reading(inst.a, at), at);
                const flags = f.memFlags(i);
                const e = f.ty(i).element();
                var s = self.slice_head[i];
                var first: Value = none;
                while (s != none) : (s = self.slice_next[s]) {
                    const bytes = @as(u64, f.shuffleLane(s, 0)) * e.bytes();
                    var lf = flags;
                    if (bytes != 0) lf.align_log2 = @min(flags.align_log2, @as(u6, @intCast(@ctz(bytes))));
                    const addr = if (bytes == 0) base else try self.b.ptrAdd(base, try self.b.iconstBits(.i64, bytes));
                    self.map[s] = try self.b.load(f.ty(s), addr, lf);
                    if (first == none) first = self.map[s];
                }
                return first;
            } else if (self.recast.len != 0 and self.recast[i] != none) {
                const rc = self.recast[i];
                const rc_op = f.op(rc);
                switch (rc_op) {
                    .bitcast => inst.ty = f.ty(rc),
                    .zext, .sext => {
                        const mem_ty = f.memoryType(i);
                        var flags = f.memFlags(i);
                        flags.sign = rc_op == .sext;
                        inst.ty = f.ty(rc);
                        inst.b = @backingInt(mem_ty);
                        inst.aux = @bitCast(flags);
                    },
                    .trunc => {
                        var flags = f.memFlags(i);
                        flags.align_log2 = @min(flags.align_log2, 2);
                        inst.ty = f.ty(rc);
                        inst.b = 0;
                        inst.aux = @bitCast(flags);
                    },
                    else => unreachable,
                }
            },
            .shuffle => {
                if (self.slice_next.len != 0 and self.map[i] != none) {
                    const vs = f.operandList(i);
                    const r = try self.reading(vs[0], at);
                    if (r.bits == null and r.v < f.instCount() and self.slice_head[r.v] != none) return self.map[i];
                }
                if (try self.forwarded(i, at)) |src| {
                    self.report.recast += 1;
                    return self.use(src, at);
                }
            },
            .bitcast, .zext, .sext, .trunc => if (self.recast.len != 0) {
                const r = try self.reading(inst.a, at);
                if (r.bits == null and r.v < f.instCount() and self.recast[r.v] == i) return self.map[r.v];
            },
            .select => if (try self.vectorMinMax(i, at)) |mm| {
                self.report.recast += 1;
                return self.b.binary(mm.op, try self.use(mm.a, at), try self.use(mm.b, at));
            },
            else => {},
        }
        switch (inst.op.shape()) {
            .leaf => {},
            .unary, .proj => inst.a = try self.use(try self.reading(inst.a, at), at),
            .binary => {
                inst.a = try self.use(try self.reading(inst.a, at), at);
                inst.b = try self.use(try self.reading(inst.b, at), at);
            },
            .list => {
                for (f.operandList(i)) |u| try self.scratch.append(self.a, try self.use(try self.reading(u, at), at));
                for (f.extraTail(i)) |w| try self.scratch.append(self.a, w);
                inst.a = try self.b.words(self.scratch.items[start..]);
            },
            .call => {
                const direct = self.knownCall(i);
                if (direct != null) {
                    inst.op = if (inst.op == .tail_call_indirect) .tail_call else .call;
                    inst.b -= 1;
                }
                try self.scratch.append(self.a, direct orelse f.extra[inst.a]);
                for (f.operandList(i)[@intFromBool(direct != null)..]) |u| try self.scratch.append(self.a, try self.use(try self.reading(u, at), at));
                inst.a = try self.b.words(self.scratch.items[start..]);
            },
            .br, .cond_br, .switch_ => unreachable,
        }
        return self.b.emit(inst);
    }

    fn target(self: *Pass, w: Way) Error!builder_mod.Target {
        const f = self.f;
        const first = f.blocks[w.block].first;
        const start = self.scratch.items.len;
        for (w.args, 0..) |r, j| {
            if (w.block != 0 and !self.live.isSet(first + @as(u32, @intCast(j)))) continue;
            const v = try self.use(try self.final(r, w.from), w.from);
            self.scratch.appendAssumeCapacity(v);
        }
        if (self.phis_of.len != 0) {
            for (self.phis_of[w.block].items) |k| {
                const v = try self.use(self.phis.items[k].args[w.slot], w.from);
                self.scratch.appendAssumeCapacity(v);
            }
        }
        return .{ .block = self.fresh[w.block], .args = self.scratch.items[start..] };
    }

    fn leave(self: *Pass, blk: BlockId) Error!void {
        const f = self.f;
        const term = f.terminator(blk);
        if (f.succCount(term) == 0) {
            _ = try self.copy(term, blk);
            return;
        }
        const p = self.plans[blk];
        const start = self.scratch.items.len;
        defer self.scratch.shrinkRetainingCapacity(start);
        var total: usize = 0;
        for (p.ways) |w| total += w.args.len + if (self.phis_of.len != 0) self.phis_of[w.block].items.len else 0;
        if (p.straight) {
            try self.scratch.ensureUnusedCapacity(self.a, total);
            return self.b.br(try self.target(p.ways[0]));
        }
        const c = try self.use(try self.reading(f.a(term), blk), blk);
        try self.scratch.ensureUnusedCapacity(self.a, total);
        if (f.op(term) == .cond_br) {
            const then = try self.target(p.ways[0]);
            const otherwise = try self.target(p.ways[1]);
            return self.b.condBr(c, then, otherwise);
        }
        const cases = try self.a.alloc(builder_mod.Case, p.ways.len - 1);
        const default = try self.target(p.ways[0]);
        var cit = f.switchCases(term);
        for (cases, 1..) |*case, k| case.* = .{ .value = cit.next().?.value, .target = try self.target(p.ways[k]) };
        return self.b.switch_(c, default, cases);
    }

    fn rebuild(self: *Pass, m: *const Module) Error!Function {
        const f = self.f;
        const b = self.b;
        const blocks = f.blockCount();
        const insts = f.instCount();
        self.fresh = try self.a.alloc(BlockId, blocks);
        @memset(self.fresh, none);
        self.map = try self.a.alloc(Value, insts);
        @memset(self.map, none);
        if (self.phis.items.len != 0) {
            self.phis_of = try self.a.alloc(std.ArrayList(u32), blocks);
            @memset(self.phis_of, .empty);
            for (self.phis.items, 0..) |phi, k| {
                if (phi.live) try self.phis_of[phi.block].append(self.a, @intCast(k));
            }
        }
        b.begin(m, f.sig);
        for (self.order.items) |blk| self.fresh[blk] = try b.block();
        for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
        for (self.order.items) |blk| {
            const old = f.blocks[blk];
            try b.start(self.fresh[blk]);
            if (old.cold) b.markCold(self.fresh[blk]);
            for (old.first..old.first + old.params) |n| {
                if (blk == 0 or self.live.isSet(n)) self.map[n] = try b.param(f.ty(@intCast(n)));
            }
            if (self.phis_of.len != 0) {
                for (self.phis_of[blk].items) |k| {
                    const phi = &self.phis.items[k];
                    phi.as = try b.param(f.ty(phi.of));
                    if (f.fact(phi.of)) |stated| try b.fact(phi.as, stated);
                }
            }
            for (old.first + old.params..old.terminator()) |n| {
                if (!self.live.isSet(n)) continue;
                b.at(f.loc(@intCast(n)));
                self.map[n] = try self.copy(@intCast(n), blk);
            }
            b.at(f.loc(old.terminator()));
            try self.leave(blk);
            b.at(0);
        }
        for (f.facts) |stated| {
            if (self.map[stated.value] != none) try b.fact(self.map[stated.value], stated.fact);
        }
        return b.finish();
    }
};

fn round(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, headers: bool, report: *Report) Error!?Function {
    const insts = f.instCount();
    const blocks = f.blockCount();
    const pred_start = try a.alloc(u32, blocks + 1);
    @memset(pred_start, 0);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| pred_start[e.block + 1] += 1;
    }
    for (1..blocks + 1) |k| pred_start[k] += pred_start[k - 1];
    const preds = try a.alloc(Entering, pred_start[blocks]);
    const fill = try a.dupe(u32, pred_start[0..blocks]);
    var pass: Pass = .{
        .a = a,
        .m = m,
        .f = f,
        .b = b,
        .tree = tree,
        .rep = try a.alloc(Value, insts),
        .bits = try a.alloc(u64, insts),
        .constant = try .initEmpty(a, insts),
        .noted = try .initEmpty(a, insts),
        .home = try a.alloc(BlockId, insts),
        .preds = preds,
        .pred_start = pred_start,
        .incoming = try a.alloc(u32, blocks),
        .header = try a.alloc(bool, blocks),
        .headers = headers,
        .passable = try a.alloc(bool, blocks),
        .bypassable = try a.alloc(bool, blocks),
        .passed = try a.alloc(bool, blocks),
        .plans = try a.alloc(Plan, blocks),
        .live = try .initEmpty(a, insts),
        .uses = try a.alloc(u32, insts),
    };
    @memset(pass.uses, 0);
    for (pass.rep, 0..) |*r, i| r.* = @intCast(i);
    @memset(pass.incoming, 0);
    @memset(pass.header, false);
    @memset(pass.passable, false);
    @memset(pass.bypassable, false);
    @memset(pass.passed, false);
    @memset(pass.plans, .{});
    for (f.blocks, 0..) |blk, id| @memset(pass.home[blk.first..blk.end()], @intCast(id));
    pass.incoming[0] = 1;
    for (tree.order) |blk| {
        const term = f.terminator(blk);
        var sit = f.successors(term);
        var k: u32 = 0;
        while (true) : (k += 1) {
            const edge_at = sit.at;
            const e = sit.next() orelse break;
            const to = e.block;
            preds[fill[to]] = .{ .from = blk, .k = k, .edge_at = edge_at };
            fill[to] += 1;
            pass.incoming[to] += 1;
            if (tree.retreats(blk, to)) pass.header[to] = true;
        }
    }
    try pass.values();
    try pass.passages();
    try pass.plan();
    try pass.reach();
    try pass.liveness();
    report.* = pass.report;
    if (!pass.report.any()) return null;
    return try pass.rebuild(m);
}

pub const limit = 16;

pub fn room(f: *const Function) usize {
    return (32 << 10) + 512 * @as(usize, f.instCount());
}

pub const Scope = struct {
    ctx: *anyopaque,
    enter: *const fn (*anyopaque) Allocator,
    leave: *const fn (*anyopaque) void,

    const Guard = struct {
        scope: ?Scope,
        allocator: Allocator,

        fn deinit(self: Guard) void {
            if (self.scope) |s| s.leave(s.ctx);
        }
    };

    fn begin(scope: ?Scope, fallback: Allocator) Guard {
        if (scope) |s| return .{ .scope = s, .allocator = s.enter(s.ctx) };
        return .{ .scope = null, .allocator = fallback };
    }
};

pub fn copyMapped(a: Allocator, b: *Builder, f: *const Function, i: Value, map: []const Value, scratch: *std.ArrayList(u32)) Error!Value {
    var inst = f.inst(i);
    const start = scratch.items.len;
    defer scratch.shrinkRetainingCapacity(start);
    b.at(f.loc(i));
    if (!inst.op.isCore()) {
        for (f.operandList(i)) |u| try scratch.append(a, map[u]);
        inst.a = try b.words(scratch.items[start..]);
        return b.emit(inst);
    }
    switch (inst.op.shape()) {
        .leaf => {},
        .unary, .proj => inst.a = map[inst.a],
        .binary => {
            inst.a = map[inst.a];
            inst.b = map[inst.b];
        },
        .list => {
            for (f.operandList(i)) |u| try scratch.append(a, map[u]);
            for (f.extraTail(i)) |w| try scratch.append(a, w);
            inst.a = try b.words(scratch.items[start..]);
        },
        .call => {
            try scratch.append(a, f.extra[inst.a]);
            for (f.operandList(i)) |u| try scratch.append(a, map[u]);
            inst.a = try b.words(scratch.items[start..]);
        },
        .br, .cond_br, .switch_ => unreachable,
    }
    return b.emit(inst);
}

fn mappedTarget(a: Allocator, f: *const Function, e: function_mod.Edge, dest: BlockId, map: []const Value) Allocator.Error!builder_mod.Target {
    _ = f;
    const args = try a.alloc(Value, e.args.len);
    for (e.args, args) |v, *out| out.* = map[v];
    return .{ .block = dest, .args = args };
}

pub fn emitTerminator(a: Allocator, b: *Builder, f: *const Function, term: Value, map: []const Value, target_blocks: []const BlockId, scratch: *std.ArrayList(u32)) Error!void {
    b.at(f.loc(term));
    switch (f.op(term)) {
        .br => {
            const e = f.succ(term, 0);
            try b.br(try mappedTarget(a, f, e, target_blocks[0], map));
        },
        .cond_br => {
            const e0 = f.succ(term, 0);
            const e1 = f.succ(term, 1);
            try b.condBr(map[f.a(term)], try mappedTarget(a, f, e0, target_blocks[0], map), try mappedTarget(a, f, e1, target_blocks[1], map));
        },
        .@"switch" => {
            const n = f.succCount(term);
            const cases = try a.alloc(builder_mod.Case, n - 1);
            const default = try mappedTarget(a, f, f.edgeAt(f.b(term) + 1), target_blocks[0], map);
            var cit = f.switchCases(term);
            for (cases, 1..) |*case, k| {
                const sc = cit.next().?;
                case.* = .{ .value = sc.value, .target = try mappedTarget(a, f, sc.edge, target_blocks[k], map) };
            }
            try b.switch_(map[f.a(term)], default, cases);
        },
        else => _ = try copyMapped(a, b, f, term, map, scratch),
    }
    b.at(0);
}

pub fn fuseTail(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, report: *Report) Error!?Function {
    const blocks = f.blockCount();
    const incoming = try a.alloc(u32, blocks);
    @memset(incoming, 0);
    incoming[0] = 1;
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| incoming[e.block] += 1;
    }
    const merged_into = try a.alloc(BlockId, blocks);
    const merged_from = try a.alloc(BlockId, blocks);
    @memset(merged_into, none);
    @memset(merged_from, none);
    var count: u32 = 0;
    for (tree.order) |blk| {
        if (merged_from[blk] != none) continue;
        var cur = blk;
        chain: while (true) {
            const term = f.terminator(cur);
            if (f.op(term) != .br) break;
            const to = f.succ(term, 0).block;
            if (to == 0 or to == cur or to == blk or incoming[to] != 1 or merged_from[to] != none) break;
            if (f.blocks[to].cold and !f.blocks[blk].cold) break;
            const dest = f.blocks[to];
            for (dest.first..dest.first + dest.params) |p| {
                if (f.fact(@intCast(p)) != null) break :chain;
            }
            merged_into[cur] = to;
            merged_from[to] = cur;
            count += 1;
            cur = to;
        }
    }
    if (count == 0) return null;
    b.begin(m, f.sig);
    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    for (tree.order) |blk| {
        if (merged_from[blk] == none) fresh[blk] = try b.block();
    }
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    const map = try a.alloc(Value, f.instCount());
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;
    for (tree.order) |blk| {
        if (merged_from[blk] != none) continue;
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
        for (old.first + old.params..old.terminator()) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
        var cur = blk;
        while (merged_into[cur] != none) {
            const next = merged_into[cur];
            const e = f.succ(f.terminator(cur), 0);
            const nb = f.blocks[next];
            for (e.args, 0..) |arg, j| map[nb.first + @as(u32, @intCast(j))] = map[arg];
            for (nb.first + nb.params..nb.terminator()) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
            cur = next;
        }
        const term = f.terminator(cur);
        dests.clearRetainingCapacity();
        var sit = f.successors(term);
        while (sit.next()) |e| try dests.append(a, fresh[e.block]);
        try emitTerminator(a, b, f, term, map, dests.items, &scratch);
    }
    for (f.facts) |stated| {
        if (map[stated.value] != none) try b.fact(map[stated.value], stated.fact);
    }
    report.merged = count;
    report.blocks = count;
    return try b.finish();
}

fn plainOfOverflow(o: Op) Op {
    return switch (o) {
        .saddo, .uaddo => .add,
        .ssubo, .usubo => .sub,
        .smulo, .umulo => .mul,
        else => unreachable,
    };
}

fn sameOperands(f: *const Function, plain: Op, t: Value, o: Value) bool {
    const a1 = f.a(t);
    const b1 = f.b(t);
    const a2 = f.a(o);
    const b2 = f.b(o);
    if (a1 == a2 and b1 == b2) return true;
    return (plain == .add or plain == .mul) and a1 == b2 and b1 == a2;
}

fn splitOverflow(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, report: *Report) Error!?Function {
    var has_cand = false;
    for (tree.order) |blk| {
        if (f.blocks[blk].cold) continue;
        const term = f.terminator(blk);
        if (f.op(term) != .cond_br) continue;
        const ovf = f.a(term);
        if (f.op(ovf) == .@"or" and f.ty(ovf) == .i1) {
            has_cand = true;
            break;
        }
    }
    if (!has_cand) return null;
    const blocks = f.blockCount();
    const insts = f.instCount();
    const incoming = try a.alloc(u32, blocks);
    @memset(incoming, 0);
    incoming[0] = 1;
    const uses = try a.alloc(u32, insts);
    @memset(uses, 0);
    const home = try a.alloc(BlockId, insts);
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        var sit = f.successors(bb.terminator());
        while (sit.next()) |e| incoming[e.block] += 1;
        for (bb.first + bb.params..bb.end()) |n| {
            var uit = f.uses(@intCast(n));
            while (uit.next()) |u| uses[u] += 1;
        }
    }
    const SplitPlan = struct {
        split_at: Value = none,
        ovf: Value = none,
        o1: Value = none,
        o2: Value = none,
    };
    const plans = try a.alloc(SplitPlan, blocks);
    @memset(plans, .{});
    var count: u32 = 0;
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        if (bb.cold) continue;
        const term = bb.terminator();
        if (f.op(term) != .cond_br) continue;
        const t_edge = f.succ(term, 0);
        const f_edge = f.succ(term, 1);
        if (t_edge.block == f_edge.block or incoming[f_edge.block] != 1 or f_edge.block == blk) continue;
        const ovf = f.a(term);
        if (home[ovf] != blk or f.op(ovf) != .@"or" or f.ty(ovf) != .i1 or uses[ovf] != 1 or f.fact(ovf) != null) continue;
        var o1 = f.a(ovf);
        var o2 = f.b(ovf);
        if (o1 > o2) std.mem.swap(Value, &o1, &o2);
        if (home[o1] != blk or home[o2] != blk or o1 >= o2) continue;
        if (f.op(o1).family() != .overflow or uses[o1] != 1 or f.fact(o1) != null) continue;
        const o2_ok = f.op(o2).family() == .overflow or (f.op(o2) == .@"or" and f.ty(o2) == .i1);
        if (!o2_ok or uses[o2] != 1 or f.fact(o2) != null) continue;
        const plain_op = plainOfOverflow(f.op(o1));
        var t1: Value = none;
        for (bb.first + bb.params..ovf) |n| {
            const i: Value = @intCast(n);
            if (f.op(i) == plain_op and sameOperands(f, plain_op, i, o1)) {
                t1 = i;
                break;
            }
        }
        if (t1 == none) continue;
        const split_at = @max(o1, t1);
        if (split_at >= o2) continue;
        const dep = try a.alloc(bool, bb.count);
        @memset(dep, false);
        dep[t1 - bb.first] = true;
        for (split_at + 1..o2 + 1) |n| {
            const i: Value = @intCast(n);
            const o = f.op(i);
            const strict = o == .add or o == .sub or o == .mul or o.family() == .overflow;
            if (!strict) continue;
            if ((home[f.a(i)] == blk and dep[f.a(i) - bb.first]) or (home[f.b(i)] == blk and dep[f.b(i) - bb.first])) {
                dep[i - bb.first] = true;
            }
        }
        if (f.op(o2).family() == .overflow) {
            if (!dep[o2 - bb.first]) continue;
        } else {
            var all_dep = true;
            var stack: std.ArrayList(Value) = .empty;
            try stack.append(a, o2);
            while (stack.pop()) |v| {
                if (home[v] != blk) {
                    all_dep = false;
                    break;
                }
                if (f.op(v) == .@"or") {
                    try stack.append(a, f.a(v));
                    try stack.append(a, f.b(v));
                } else if (f.op(v).family() != .overflow or !dep[v - bb.first]) {
                    all_dep = false;
                    break;
                }
            }
            if (!all_dep) continue;
        }
        var safe = true;
        for (split_at + 1..term) |n| {
            const x: Value = @intCast(n);
            if (x == ovf) continue;
            const xo = f.op(x);
            if (!xo.isCore() or xo == .proj or xo.effect() != .pure or f.isGuarded(x) or f.fact(x) != null) {
                safe = false;
                break;
            }
            if (xo != .iconst) {
                for (t_edge.args) |arg| {
                    if (arg == x) {
                        safe = false;
                        break;
                    }
                }
            }
            if (!safe) break;
        }
        if (!safe) continue;
        for (tree.order) |other| {
            if (other == blk or tree.dominates(f_edge.block, other)) continue;
            const ob = f.blocks[other];
            for (ob.first + ob.params..ob.end()) |n| {
                var uit = f.uses(@intCast(n));
                while (uit.next()) |u| {
                    if (u > split_at and u < term and u != ovf and f.op(u) != .iconst) {
                        safe = false;
                        break;
                    }
                }
                if (!safe) break;
            }
            if (!safe) break;
        }
        if (!safe) continue;
        plans[blk] = .{ .split_at = split_at, .ovf = ovf, .o1 = o1, .o2 = o2 };
        count += 1;
    }
    if (count == 0) return null;
    b.begin(m, f.sig);
    const fresh = try a.alloc(BlockId, blocks);
    const mid_of = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    @memset(mid_of, none);
    for (tree.order) |blk| {
        fresh[blk] = try b.block();
        if (plans[blk].split_at != none) mid_of[blk] = try b.block();
    }
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    const map = try a.alloc(Value, insts);
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;
    for (tree.order) |blk| {
        const old = f.blocks[blk];
        const sp = plans[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
        if (sp.split_at == none) {
            for (old.first + old.params..old.terminator()) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
            const term = old.terminator();
            dests.clearRetainingCapacity();
            var sit = f.successors(term);
            while (sit.next()) |e| try dests.append(a, fresh[e.block]);
            try emitTerminator(a, b, f, term, map, dests.items, &scratch);
            continue;
        }
        for (old.first + old.params..sp.split_at + 1) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
        const term = old.terminator();
        for (sp.split_at + 1..term) |n| {
            const i: Value = @intCast(n);
            if (f.op(i) == .iconst) map[i] = try copyMapped(a, b, f, i, map, &scratch);
        }
        const t_edge = f.succ(term, 0);
        const f_edge = f.succ(term, 1);
        b.at(f.loc(term));
        try b.condBr(map[sp.o1], try mappedTarget(a, f, t_edge, fresh[t_edge.block], map), .{ .block = mid_of[blk] });
        b.at(0);

        try b.start(mid_of[blk]);
        for (sp.split_at + 1..term) |n| {
            const i: Value = @intCast(n);
            if (i == sp.ovf or map[i] != none) continue;
            map[i] = try copyMapped(a, b, f, i, map, &scratch);
        }
        b.at(f.loc(term));
        try b.condBr(map[sp.o2], try mappedTarget(a, f, t_edge, fresh[t_edge.block], map), try mappedTarget(a, f, f_edge, fresh[f_edge.block], map));
        b.at(0);
    }
    for (f.facts) |stated| {
        if (map[stated.value] != none) try b.fact(map[stated.value], stated.fact);
    }
    report.split = count;
    return try b.finish();
}

const BaseKind = enum(u8) { unknown, slot, data, param };

pub const Base = struct {
    kind: BaseKind = .unknown,
    id: u32 = 0,
    const_off: ?u64 = null,
};

pub const LoopMem = struct {
    has_call_or_atomic: bool = false,
    writes_unknown: bool = false,
    writes_data: bool = false,
    writes_param: bool = false,
    written_slots: std.AutoHashMapUnmanaged(u32, void) = .empty,
    write_addrs: std.ArrayList(Value) = .empty,
};

fn isPureLeaf(o: Op) bool {
    return o == .iconst or o == .fconst or o == .slot_addr or o == .symbol_addr;
}

fn fitsSignedI32(bits: u64, ty: op_mod.Type) bool {
    const s = function_mod.signExtend(bits, ty);
    return s >= std.math.minInt(i32) and s <= std.math.maxInt(i32);
}

fn isExpensiveHoistOp(f: *const Function, i: Value) bool {
    if (f.ty(i).isVector()) return true;
    const o = f.op(i);
    return switch (o) {
        .load, .tls_addr, .udiv, .sdiv, .urem, .srem, .umulh, .smulh, .clz, .ctz, .popcnt, .bswap, .select, .fadd, .fsub, .fmul, .fdiv, .fsqrt, .fma, .fmin, .fmax, .fcopysign, .sitofp, .uitofp, .fptosi, .fptoui, .fptosi_sat, .fptoui_sat, .fpromote, .fdemote, .ffloor, .fceil, .ftrunc, .fnearest => true,
        .mul => {
            for ([_]Value{ f.a(i), f.b(i) }) |u| {
                if (f.op(u) == .iconst) {
                    const c = f.iconstValue(u);
                    if (c == 0 or std.math.isPowerOfTwo(c)) return false;
                }
            }
            return true;
        },
        else => false,
    };
}

fn isAddrOrScaleOp(o: Op) bool {
    return o == .ptr_add or o == .shl or o == .lshr or o == .ashr or o == .zext or o == .sext;
}

fn isMemAddrImm32(f: *const Function, i: Value, mem_addr_only: []const bool) bool {
    if (f.op(i) != .ptr_add or !mem_addr_only[i]) return false;
    const rhs = f.b(i);
    return f.op(rhs) == .iconst and fitsSignedI32(f.iconstValue(rhs), f.ty(rhs));
}

const vector_budget: i32 = 8;

fn isHoistable(f: *const Function, blk: BlockId, i: Value) bool {
    if (f.blocks[blk].cold) return false;
    const o = f.op(i);
    if (!o.isCore() or o == .param or o == .proj or o.isTerminator()) return false;
    if (f.isGuarded(i) or f.fact(i) != null) return false;
    if (!f.ty(i).isScalar() and !f.ty(i).isVector()) return false;
    if (o == .load) {
        const flags = f.memFlags(i);
        return flags.ordering == .plain and !flags.@"volatile";
    }
    if (isPureLeaf(o) or o == .frame_addr) return false;
    if (o.effect() != .pure) return false;
    if (o == .icmp or o == .fcmp) {
        const term = f.blocks[blk].terminator();
        if (f.op(term) == .cond_br and f.a(term) == i) return false;
    }
    for (0..f.operandCount(i)) |k| {
        const t = f.ty(f.operand(i, @intCast(k)));
        if (!t.isScalar() and !t.isVector()) return false;
    }
    return true;
}

pub fn isLoadNonAliased(m: *const Module, fn_sym: module_mod.SymbolId, addr: Value, ab: Base, slot_escaped: []const bool, lm: *const LoopMem, dq: discipline.Query) bool {
    if (ab.kind == .data) {
        const sym = m.symbols.items[ab.id];
        if (sym.def != none and !m.data.items[sym.def].writable) return true;
        if (!lm.has_call_or_atomic and !lm.writes_unknown and !lm.writes_data and !lm.writes_param) return true;
    } else if (ab.kind == .slot) {
        if (!slot_escaped[ab.id] and !lm.written_slots.contains(ab.id)) return true;
        if (!lm.has_call_or_atomic and !lm.writes_unknown and !lm.written_slots.contains(ab.id)) return true;
    } else if (ab.kind == .param) {
        if (!lm.has_call_or_atomic and !lm.writes_unknown and !lm.writes_data and !lm.writes_param) return true;
    } else {
        if (!lm.has_call_or_atomic and !lm.writes_unknown and !lm.writes_data and !lm.writes_param and lm.written_slots.count() == 0) return true;
    }
    if (fn_sym != none and dq.m != null) {
        if (!lm.has_call_or_atomic and lm.write_addrs.items.len != 0) {
            var all_disjoint = true;
            for (lm.write_addrs.items) |wa| {
                if (!dq.disjoint(fn_sym, addr, wa)) {
                    all_disjoint = false;
                    break;
                }
            }
            if (all_disjoint) return true;
        }
    }
    return false;
}

fn isLoadSafeToSpeculate(m: *const Module, f: *const Function, i: Value, ab: Base) bool {
    const off = ab.const_off orelse return false;
    const load_bytes: u64 = f.memoryType(i).bytes();
    const load_align_log2 = f.memFlags(i).align_log2;
    const load_align: u64 = @as(u64, 1) << load_align_log2;
    if (ab.kind == .data) {
        const sym = m.symbols.items[ab.id];
        if (sym.def == none) return false;
        const d = m.data.items[sym.def];
        return off <= d.size and load_bytes <= d.size - off and d.align_log2 >= load_align_log2 and (off & (load_align - 1)) == 0;
    }
    if (ab.kind == .slot) {
        const s = f.slots[ab.id];
        return off <= s.size and load_bytes <= s.size - off and s.align_log2 >= load_align_log2 and (off & (load_align - 1)) == 0;
    }
    return false;
}

fn operandInvariantInLoop(f: *const Function, u: Value, cur: u32, home: []const BlockId, inv_out: []const u32, forest: *const loops.Forest, headers: []const BlockId) bool {
    if (isPureLeaf(f.op(u))) return true;
    const lu = inv_out[u];
    if (lu == none) return !forest.contains(cur, home[u]);
    return lu == cur or !forest.contains(cur, headers[lu]);
}

fn resolveHoistedOperand(a: Allocator, b: *Builder, f: *const Function, u: Value, map: []const Value, pre_leaves: *std.AutoHashMapUnmanaged(Value, Value)) Error!Value {
    if (map[u] != none) return map[u];
    if (pre_leaves.get(u)) |cloned| return cloned;
    b.at(f.loc(u));
    const fresh = try b.emit(f.inst(u));
    try pre_leaves.put(a, u, fresh);
    return fresh;
}

fn copyHoisted(a: Allocator, b: *Builder, f: *const Function, i: Value, map: []const Value, pre_leaves: *std.AutoHashMapUnmanaged(Value, Value), scratch: *std.ArrayList(u32)) Error!Value {
    var inst = f.inst(i);
    const start = scratch.items.len;
    defer scratch.shrinkRetainingCapacity(start);
    switch (inst.op.shape()) {
        .leaf => {},
        .unary, .proj => inst.a = try resolveHoistedOperand(a, b, f, inst.a, map, pre_leaves),
        .binary => {
            inst.a = try resolveHoistedOperand(a, b, f, inst.a, map, pre_leaves);
            inst.b = try resolveHoistedOperand(a, b, f, inst.b, map, pre_leaves);
        },
        .list => {
            for (f.operandList(i)) |u| try scratch.append(a, try resolveHoistedOperand(a, b, f, u, map, pre_leaves));
            for (f.extraTail(i)) |w| try scratch.append(a, w);
            inst.a = try b.words(scratch.items[start..]);
        },
        else => unreachable,
    }
    b.at(f.loc(i));
    return b.emit(inst);
}

pub fn computeBases(m: *const Module, f: *const Function, tree: *const dom.Tree, bases: []Base, pure_prefix: ?[]bool) void {
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        if (blk == 0) {
            for (bb.first..bb.first + bb.params) |n| {
                const i: Value = @intCast(n);
                if (f.ty(i) == .ptr) bases[i] = .{ .kind = .param, .id = f.a(i), .const_off = 0 };
            }
        }
        var prefix_ok = true;
        for (bb.first + bb.params..bb.terminator()) |n| {
            const i: Value = @intCast(n);
            const o = f.op(i);
            if (pure_prefix) |pp| {
                pp[i] = prefix_ok;
                if ((!o.isCore() and !discipline.primitives.isDisciplineOp(m, o)) or (o.isCore() and (o.effect() != .pure or f.isGuarded(i)))) prefix_ok = false;
            }
            switch (o) {
                .slot_addr => bases[i] = .{ .kind = .slot, .id = f.a(i), .const_off = 0 },
                .symbol_addr => if (m.symbols.items[f.a(i)].kind == .data) {
                    bases[i] = .{ .kind = .data, .id = f.a(i), .const_off = 0 };
                },
                .ptr_add => {
                    const b0 = bases[f.a(i)];
                    if (b0.kind != .unknown) {
                        var next_off: ?u64 = null;
                        if (b0.const_off) |off0| {
                            if (f.op(f.b(i)) == .iconst) {
                                const off1 = f.iconstValue(f.b(i));
                                if (off0 <= std.math.maxInt(u64) - off1) next_off = off0 + off1;
                            }
                        }
                        bases[i] = .{ .kind = b0.kind, .id = b0.id, .const_off = next_off };
                    }
                },
                else => {},
            }
        }
    }
}

pub inline fn noteMemEffect(a: Allocator, m: *const Module, f: *const Function, i: Value, bases: []const Base, lm: *LoopMem) Allocator.Error!void {
    const o = f.op(i);
    if (!o.isCore()) {
        if (discipline.primitives.isDisciplineOp(m, o)) return;
        const intr = m.intrinsics.items[@backingInt(o) - Op.core_count];
        if (intr.effect != .pure) {
            lm.has_call_or_atomic = true;
            lm.writes_unknown = true;
        }
        return;
    }
    switch (o) {
        .store => {
            const flags = f.memFlags(i);
            if (flags.ordering != .plain or flags.@"volatile") lm.has_call_or_atomic = true;
            try lm.write_addrs.append(a, f.b(i));
            const tb = bases[f.b(i)];
            switch (tb.kind) {
                .slot => try lm.written_slots.put(a, tb.id, {}),
                .data => lm.writes_data = true,
                .param => lm.writes_param = true,
                .unknown => lm.writes_unknown = true,
            }
        },
        .mem_copy, .mem_set => {
            const dst = f.operandList(i)[0];
            try lm.write_addrs.append(a, dst);
            const tb = bases[dst];
            switch (tb.kind) {
                .slot => try lm.written_slots.put(a, tb.id, {}),
                .data => lm.writes_data = true,
                .param => lm.writes_param = true,
                .unknown => lm.writes_unknown = true,
            }
        },
        .atomic_rmw => {
            lm.has_call_or_atomic = true;
            const tb = bases[f.a(i)];
            switch (tb.kind) {
                .slot => try lm.written_slots.put(a, tb.id, {}),
                .data => lm.writes_data = true,
                .param => lm.writes_param = true,
                .unknown => lm.writes_unknown = true,
            }
        },
        .cmpxchg => {
            lm.has_call_or_atomic = true;
            const tb = bases[f.operandList(i)[0]];
            switch (tb.kind) {
                .slot => try lm.written_slots.put(a, tb.id, {}),
                .data => lm.writes_data = true,
                .param => lm.writes_param = true,
                .unknown => lm.writes_unknown = true,
            }
        },
        .call, .call_indirect, .tail_call, .tail_call_indirect, .fence => {
            lm.has_call_or_atomic = true;
            lm.writes_unknown = true;
        },
        .load => {
            const flags = f.memFlags(i);
            if (flags.ordering != .plain or flags.@"volatile") lm.has_call_or_atomic = true;
        },
        else => {},
    }
}

fn hoist(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, fn_sym: module_mod.SymbolId, dq: discipline.Query, report: *Report) Error!?Function {
    const blocks = f.blockCount();
    const forest = try loops.find(a, f, tree) orelse return null;
    const pred_start = forest.pred_start;
    const preds = forest.preds;
    const headers = forest.headers;
    const header_loop = forest.header_loop;
    const valid = forest.natural;
    const innermost = forest.innermost;
    const parent = forest.parent;
    const loop_depth = forest.depth;
    const loop_count = headers.len;

    const insts = f.instCount();
    const home = try a.alloc(BlockId, insts);
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));
    const uses = try f.useCounts(a);

    const bases = try a.alloc(Base, insts);
    @memset(bases, .{});
    const mem_addr_only = try a.alloc(bool, insts);
    @memset(mem_addr_only, true);
    const pure_prefix = try a.alloc(bool, insts);
    @memset(pure_prefix, false);
    const slot_escaped = try a.alloc(bool, f.slots.len);
    @memset(slot_escaped, false);

    computeBases(m, f, tree, bases, pure_prefix);

    const loop_mem = try a.alloc(LoopMem, loop_count);
    @memset(loop_mem, .{});

    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.end()) |n| {
            const i: Value = @intCast(n);
            const o = f.op(i);
            for (0..f.operandCount(i)) |k| {
                const u = f.operand(i, @intCast(k));
                const is_mem_addr = (o == .load and k == 0) or (o == .store and k == 1);
                const is_displaced_ptr = o == .ptr_add and k == 0 and f.op(u) == .ptr_add and f.op(f.b(u)) == .iconst and fitsSignedI32(f.iconstValue(f.b(u)), f.ty(f.b(u)));
                if (!is_mem_addr and !is_displaced_ptr) mem_addr_only[u] = false;
                if (bases[u].kind == .slot) {
                    const escapes = switch (o) {
                        .load, .ptr_add, .icmp => false,
                        .store => k == 0,
                        .mem_copy => k == 2,
                        .mem_set => k != 0,
                        .atomic_rmw => k != 0,
                        .cmpxchg => k != 0,
                        else => true,
                    };
                    if (escapes) slot_escaped[bases[u].id] = true;
                }
            }
            if (o.isCore() and o.isTerminator()) {
                var sit = f.successors(i);
                while (sit.next()) |e| {
                    for (e.args) |arg| {
                        mem_addr_only[arg] = false;
                        if (bases[arg].kind == .slot) slot_escaped[bases[arg].id] = true;
                    }
                }
            }
            const start_l = innermost[blk];
            if (start_l == none) continue;
            var cur = start_l;
            while (cur != none) : (cur = parent[cur]) try noteMemEffect(a, m, f, i, bases, &loop_mem[cur]);
        }
    }

    const inv_out = try a.alloc(u32, insts);
    @memset(inv_out, none);
    var any_inv = false;

    for (tree.order) |blk| {
        const start_loop = innermost[blk];
        if (start_loop == none) continue;
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.terminator()) |n| {
            const i: Value = @intCast(n);
            if (uses[i] == 0 or !isHoistable(f, blk, i)) continue;
            const is_load = f.op(i) == .load;
            const load_base = if (is_load) bases[f.a(i)] else Base{};
            const spec_safe = if (is_load) isLoadSafeToSpeculate(m, f, i, load_base) else false;
            var out_of: u32 = none;
            var cur = start_loop;
            while (cur != none) : (cur = parent[cur]) {
                var invariant = true;
                for (0..f.operandCount(i)) |k| {
                    const u = f.operand(i, @intCast(k));
                    if (!operandInvariantInLoop(f, u, cur, home, inv_out, &forest, headers)) {
                        invariant = false;
                        break;
                    }
                }
                if (!invariant) break;
                if (is_load) {
                    if (!isLoadNonAliased(m, fn_sym, f.a(i), load_base, slot_escaped, &loop_mem[cur], dq)) break;
                    if (!spec_safe and !(blk == headers[cur] and pure_prefix[i])) break;
                }
                out_of = cur;
            }
            if (out_of != none) {
                inv_out[i] = out_of;
                any_inv = true;
            }
        }
    }
    if (!any_inv) return null;

    const live_in = try a.alloc(i32, loop_count);
    @memset(live_in, 0);
    const seen_ext = try a.alloc(u32, insts);
    @memset(seen_ext, none);
    for (0..loop_count) |li| {
        const l: u32 = @intCast(li);
        if (!valid[l]) continue;
        var count: i32 = 0;
        for (forest.loopBlocks(l)) |blk_idx| {
            const bb = f.blocks[blk_idx];
            for (bb.first + bb.params..bb.end()) |n| {
                const i: Value = @intCast(n);
                var uit = f.uses(i);
                while (uit.next()) |u| {
                    if (!forest.contains(l, home[u]) and !isPureLeaf(f.op(u)) and seen_ext[u] != l) {
                        seen_ext[u] = l;
                        count += 1;
                    }
                }
            }
        }
        live_in[l] = count + @as(i32, @intCast(f.blocks[headers[l]].params));
    }

    const non_inv_uses = try a.alloc(u32, insts);
    @memset(non_inv_uses, 0);
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.end()) |n| {
            const i: Value = @intCast(n);
            const i_inv = inv_out[i];
            var uit = f.uses(i);
            while (uit.next()) |u| {
                const u_inv = inv_out[u];
                if (u_inv == none) continue;
                const same_or_inner = i_inv != none and (i_inv == u_inv or forest.contains(u_inv, headers[i_inv]));
                if (!same_or_inner) non_inv_uses[u] += 1;
            }
        }
    }

    const hoisted_out = try a.alloc(u32, insts);
    @memset(hoisted_out, none);
    const extra_regs = try a.alloc(i32, loop_count);
    @memset(extra_regs, 0);
    const extra_vregs = try a.alloc(i32, loop_count);
    @memset(extra_vregs, 0);

    var chain: std.ArrayList(Value) = .empty;
    var work: std.ArrayList(Value) = .empty;
    var in_chain = try std.DynamicBitSetUnmanaged.initEmpty(a, insts);
    var ext_counts: std.AutoHashMapUnmanaged(Value, u32) = .empty;
    var moved: u32 = 0;

    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.terminator()) |n| {
            const r: Value = @intCast(n);
            const l = inv_out[r];
            if (l == none or hoisted_out[r] != none or non_inv_uses[r] == 0) continue;
            if (isMemAddrImm32(f, r, mem_addr_only)) continue;

            chain.clearRetainingCapacity();
            work.clearRetainingCapacity();
            in_chain.unsetAll();
            ext_counts.clearRetainingCapacity();

            try work.append(a, r);
            in_chain.set(r);
            var has_expensive = false;
            var has_addr = false;
            var new_regs: i32 = 0;
            var new_vregs: i32 = 0;

            while (work.pop()) |v| {
                try chain.append(a, v);
                if (isExpensiveHoistOp(f, v)) has_expensive = true;
                if (isAddrOrScaleOp(f.op(v))) has_addr = true;
                if (non_inv_uses[v] != 0) {
                    if (f.ty(v).isVector()) new_vregs += 1 else new_regs += 1;
                }
                for (0..f.operandCount(v)) |k| {
                    const u = f.operand(v, @intCast(k));
                    if (isPureLeaf(f.op(u))) continue;
                    if (inv_out[u] != none and hoisted_out[u] == none) {
                        if (!in_chain.isSet(u)) {
                            in_chain.set(u);
                            try work.append(a, u);
                        }
                    } else if (!forest.contains(l, home[u]) or hoisted_out[u] != none) {
                        const slot = try ext_counts.getOrPut(a, u);
                        slot.value_ptr.* = if (slot.found_existing) slot.value_ptr.* + 1 else 1;
                    }
                }
            }

            var freed_regs: i32 = 0;
            var eit = ext_counts.iterator();
            while (eit.next()) |entry| {
                if (entry.value_ptr.* == uses[entry.key_ptr.*] and !f.ty(entry.key_ptr.*).isVector()) freed_regs += 1;
            }
            const net_regs = new_regs - freed_regs;
            const is_disp_ptr = chain.items.len == 1 and f.op(r) == .ptr_add and f.op(f.b(r)) == .iconst and fitsSignedI32(f.iconstValue(f.b(r)), f.ty(f.b(r)));
            if (is_disp_ptr and net_regs > 0) continue;
            const has_call = loop_mem[l].has_call_or_atomic;
            const pays = if (has_call)
                has_expensive or has_addr or net_regs <= 0
            else
                has_expensive or has_addr or chain.items.len >= 2 or uses[r] >= 2 or loop_depth[l] >= 2 or net_regs <= 0;
            const budget: i32 = if (has_call)
                (if (has_expensive) @as(i32, 8) else @as(i32, 7))
            else if (has_expensive)
                @as(i32, 11)
            else
                @as(i32, 9);
            const fits_pressure = (net_regs <= 0 or (live_in[l] + extra_regs[l] + net_regs <= budget)) and extra_vregs[l] + new_vregs <= vector_budget;
            if (pays and fits_pressure) {
                for (chain.items) |v| {
                    hoisted_out[v] = inv_out[v];
                    moved += 1;
                }
                extra_regs[l] += net_regs;
                extra_vregs[l] += new_vregs;
            }
        }
    }
    if (moved == 0) return null;

    const hoisted_list = try a.alloc(std.ArrayList(Value), loop_count);
    @memset(hoisted_list, .empty);
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.terminator()) |n| {
            const i: Value = @intCast(n);
            if (hoisted_out[i] != none) try hoisted_list[hoisted_out[i]].append(a, i);
        }
    }

    const preheader_of = try a.alloc(u32, blocks);
    @memset(preheader_of, none);
    const needs_pre = try a.alloc(bool, loop_count);
    @memset(needs_pre, false);
    for (0..loop_count) |l| {
        if (hoisted_list[l].items.len == 0) continue;
        const h = headers[l];
        var outside_count: u32 = 0;
        var sole: BlockId = none;
        for (preds[pred_start[h]..pred_start[h + 1]]) |p| {
            if (!forest.contains(@intCast(l), p)) {
                outside_count += 1;
                sole = p;
            }
        }
        if (outside_count == 1 and f.op(f.terminator(sole)) == .br and preheader_of[sole] == none) {
            preheader_of[sole] = @intCast(l);
        } else {
            needs_pre[l] = true;
        }
    }

    b.begin(m, f.sig);
    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    const new_pre = try a.alloc(BlockId, loop_count);
    @memset(new_pre, none);
    for (tree.order) |blk| {
        if (header_loop[blk] != none and needs_pre[header_loop[blk]]) {
            new_pre[header_loop[blk]] = try b.block();
        }
        fresh[blk] = try b.block();
    }
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    const map = try a.alloc(Value, insts);
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;
    var pre_leaves: std.AutoHashMapUnmanaged(Value, Value) = .empty;

    for (tree.order) |blk| {
        const old = f.blocks[blk];
        if (header_loop[blk] != none and new_pre[header_loop[blk]] != none) {
            const l = header_loop[blk];
            try b.start(new_pre[l]);
            if (old.cold) b.markCold(new_pre[l]);
            const pre_args = try a.alloc(Value, old.params);
            for (0..old.params) |j| {
                const p: Value = old.first + @as(u32, @intCast(j));
                pre_args[j] = try b.param(f.ty(p));
                if (f.fact(p)) |stated| try b.fact(pre_args[j], stated);
            }
            pre_leaves.clearRetainingCapacity();
            for (hoisted_list[l].items) |hi| map[hi] = try copyHoisted(a, b, f, hi, map, &pre_leaves, &scratch);
            b.at(0);
            try b.br(.{ .block = fresh[blk], .args = pre_args });
        }
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
        for (old.first + old.params..old.terminator()) |n| {
            const i: Value = @intCast(n);
            if (hoisted_out[i] != none) continue;
            map[i] = try copyMapped(a, b, f, i, map, &scratch);
        }
        if (preheader_of[blk] != none) {
            const l = preheader_of[blk];
            pre_leaves.clearRetainingCapacity();
            for (hoisted_list[l].items) |hi| map[hi] = try copyHoisted(a, b, f, hi, map, &pre_leaves, &scratch);
        }
        const term = old.terminator();
        dests.clearRetainingCapacity();
        var sit = f.successors(term);
        while (sit.next()) |e| {
            const to = e.block;
            const target_blk = if (header_loop[to] != none and new_pre[header_loop[to]] != none and !forest.contains(header_loop[to], blk))
                new_pre[header_loop[to]]
            else
                fresh[to];
            try dests.append(a, target_blk);
        }
        try emitTerminator(a, b, f, term, map, dests.items, &scratch);
    }
    for (f.facts) |stated| {
        if (map[stated.value] != none) try b.fact(map[stated.value], stated.fact);
    }
    report.hoisted = moved;
    return try b.finish();
}

fn isCheapIfOp(f: *const Function, i: Value) bool {
    const o = f.op(i);
    if (!o.isCore() or o == .proj or o.effect() != .pure or f.isGuarded(i) or f.fact(i) != null) return false;
    return switch (o) {
        .iconst, .fconst, .slot_addr, .symbol_addr, .add, .sub, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .rotl, .rotr, .smin, .smax, .umin, .umax, .zext, .sext, .trunc, .bitcast, .ptr_add, .ptr_to_int, .int_to_ptr, .icmp, .fcmp, .select, .fneg, .fabs, .fadd, .fsub, .fmin, .fmax, .fcopysign => true,
        else => false,
    };
}

fn ifArmCost(f: *const Function, blk: BlockId, incoming: []const u32) ?struct { join: BlockId, cost: u32 } {
    if (blk == 0 or f.blocks[blk].cold or incoming[blk] != 1) return null;
    const bb = f.blocks[blk];
    const term = bb.terminator();
    if (f.op(term) != .br) return null;
    for (bb.first..bb.first + bb.params) |p| {
        if (f.fact(@intCast(p)) != null) return null;
    }
    var cost: u32 = 0;
    for (bb.first + bb.params..term) |n| {
        const i: Value = @intCast(n);
        if (!isCheapIfOp(f, i)) return null;
        if (!isPureLeaf(f.op(i))) {
            cost += 1;
            if (cost > 2) return null;
        }
    }
    const join = f.succ(term, 0).block;
    if (join == 0 or join == blk) return null;
    return .{ .join = join, .cost = cost };
}

fn awaitsInlining(m: *const Module, f: *const Function, cond: Value) bool {
    var v = cond;
    var depth: u32 = 0;
    while (depth < 4) : (depth += 1) {
        switch (f.op(v)) {
            .proj => {
                const call = f.a(v);
                if (f.op(call) != .call) return false;
                const callee = m.symbols.items[f.callee(call)];
                return callee.def != none and callee.inlinable;
            },
            .icmp, .@"and", .@"or", .xor => {
                if (f.op(f.b(v)) == .iconst) {
                    v = f.a(v);
                } else if (f.op(f.a(v)) == .iconst) {
                    v = f.b(v);
                } else return false;
            },
            .trunc, .zext, .sext => v = f.a(v),
            else => return false,
        }
    }
    return false;
}

fn ifConvert(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, report: *Report) Error!?Function {
    const blocks = f.blockCount();
    if (blocks < 3) return null;
    const incoming = try a.alloc(u32, blocks);
    @memset(incoming, 0);
    incoming[0] = 1;
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| incoming[e.block] += 1;
    }

    const IfPlan = struct {
        active: bool = false,
        join: BlockId = none,
        t_arm: BlockId = none,
        e_arm: BlockId = none,
        inline_join: bool = false,
    };
    const plans = try a.alloc(IfPlan, blocks);
    @memset(plans, .{});
    const claimed = try a.alloc(bool, blocks);
    @memset(claimed, false);
    const is_join = try a.alloc(bool, blocks);
    @memset(is_join, false);
    var count: u32 = 0;

    for (tree.order) |blk| {
        if (f.blocks[blk].cold or claimed[blk] or is_join[blk]) continue;
        const term = f.terminator(blk);
        if (f.op(term) != .cond_br) continue;
        if (awaitsInlining(m, f, f.a(term))) continue;
        const e_t = f.succ(term, 0);
        const e_e = f.succ(term, 1);
        if (e_t.block == e_e.block or e_t.block == blk or e_e.block == blk) continue;

        const t_info = if (!claimed[e_t.block] and !is_join[e_t.block] and !plans[e_t.block].active) ifArmCost(f, e_t.block, incoming) else null;
        const e_info = if (!claimed[e_e.block] and !is_join[e_e.block] and !plans[e_e.block].active) ifArmCost(f, e_e.block, incoming) else null;

        var plan: IfPlan = .{};
        if (t_info != null and e_info != null and t_info.?.join == e_info.?.join and t_info.?.join != blk and t_info.?.cost + e_info.?.cost <= 3) {
            plan = .{ .active = true, .join = t_info.?.join, .t_arm = e_t.block, .e_arm = e_e.block };
        } else if (t_info != null and t_info.?.join == e_e.block and t_info.?.cost <= 2) {
            plan = .{ .active = true, .join = e_e.block, .t_arm = e_t.block, .e_arm = none };
        } else if (e_info != null and e_info.?.join == e_t.block and e_info.?.cost <= 2) {
            plan = .{ .active = true, .join = e_t.block, .t_arm = none, .e_arm = e_e.block };
        } else continue;

        if (claimed[plan.join]) continue;
        const jblk = f.blocks[plan.join];
        if (jblk.params == 0) continue;
        var ok = true;
        for (jblk.first..jblk.first + jblk.params) |p| {
            if (f.fact(@intCast(p)) != null) {
                ok = false;
                break;
            }
        }
        if (!ok) continue;

        const t_args = if (plan.t_arm != none) f.succ(f.terminator(plan.t_arm), 0).args else e_t.args;
        const e_args = if (plan.e_arm != none) f.succ(f.terminator(plan.e_arm), 0).args else e_e.args;
        var diffs: u32 = 0;
        for (0..jblk.params) |k| {
            if (t_args[k] == e_args[k]) continue;
            const pt = f.ty(jblk.first + @as(u32, @intCast(k)));
            if (!pt.isScalar()) {
                ok = false;
                break;
            }
            diffs += 1;
        }
        if (!ok or diffs == 0 or diffs > 2) continue;

        plan.inline_join = incoming[plan.join] == 2 and !jblk.cold and !plans[plan.join].active and !is_join[plan.join];
        plans[blk] = plan;
        is_join[plan.join] = true;
        if (plan.t_arm != none) claimed[plan.t_arm] = true;
        if (plan.e_arm != none) claimed[plan.e_arm] = true;
        if (plan.inline_join) claimed[plan.join] = true;
        count += 1;
    }
    if (count == 0) return null;

    b.begin(m, f.sig);
    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    for (tree.order) |blk| {
        if (!claimed[blk]) fresh[blk] = try b.block();
    }
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    const map = try a.alloc(Value, f.instCount());
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;

    for (tree.order) |blk| {
        if (claimed[blk]) continue;
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
        for (old.first + old.params..old.terminator()) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
        const term = old.terminator();
        const plan = plans[blk];
        if (!plan.active) {
            dests.clearRetainingCapacity();
            var sit = f.successors(term);
            while (sit.next()) |e| try dests.append(a, fresh[e.block]);
            try emitTerminator(a, b, f, term, map, dests.items, &scratch);
            continue;
        }
        const e_t = f.succ(term, 0);
        const e_e = f.succ(term, 1);
        if (plan.t_arm != none) {
            const tb = f.blocks[plan.t_arm];
            for (e_t.args, 0..) |arg, j| map[tb.first + @as(u32, @intCast(j))] = map[arg];
            for (tb.first + tb.params..tb.terminator()) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
        }
        if (plan.e_arm != none) {
            const eb = f.blocks[plan.e_arm];
            for (e_e.args, 0..) |arg, j| map[eb.first + @as(u32, @intCast(j))] = map[arg];
            for (eb.first + eb.params..eb.terminator()) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
        }
        const t_args = if (plan.t_arm != none) f.succ(f.terminator(plan.t_arm), 0).args else e_t.args;
        const e_args = if (plan.e_arm != none) f.succ(f.terminator(plan.e_arm), 0).args else e_e.args;
        const jblk = f.blocks[plan.join];
        const merged = try a.alloc(Value, jblk.params);
        const cond = map[f.a(term)];
        b.at(f.loc(term));
        for (0..jblk.params) |k| {
            const tv = map[t_args[k]];
            const ev = map[e_args[k]];
            merged[k] = if (tv == ev) tv else try b.select(cond, tv, ev);
        }
        if (plan.inline_join) {
            for (merged, 0..) |mv, k| map[jblk.first + @as(u32, @intCast(k))] = mv;
            for (jblk.first + jblk.params..jblk.terminator()) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
            const jterm = jblk.terminator();
            dests.clearRetainingCapacity();
            var sit = f.successors(jterm);
            while (sit.next()) |e| try dests.append(a, fresh[e.block]);
            try emitTerminator(a, b, f, jterm, map, dests.items, &scratch);
        } else {
            try b.br(.{ .block = fresh[plan.join], .args = merged });
            b.at(0);
        }
    }
    for (f.facts) |stated| {
        if (map[stated.value] != none) try b.fact(map[stated.value], stated.fact);
    }
    report.if_converted = count;
    return try b.finish();
}

fn elideDeadLoops(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, report: *Report) Error!?Function {
    if (!tree.has_retreating or !tree.reducible(f)) return null;
    const forest = (try loops.find(a, f, tree)) orelse return null;
    const insts = f.instCount();
    const home = try a.alloc(BlockId, insts);
    @memset(home, none);
    for (f.blocks, 0..) |bb, id| @memset(home[bb.first..bb.end()], @intCast(id));
    const bases = try a.alloc(Base, insts);
    @memset(bases, .{});
    computeBases(m, f, tree, bases, null);

    const Ctx = struct {
        m: *const Module,
        f: *const Function,
        tree: *const dom.Tree,
        bases: []const Base,

        fn allow(self: @This(), _: BlockId, i: Value) bool {
            const o = self.f.op(i);
            if (!o.isCore()) {
                return self.m.intrinsics.items[@backingInt(o) - Op.core_count].effect == .pure and !self.f.isGuarded(i);
            }
            if (self.f.isGuarded(i)) return false;
            if (o.effect() == .pure) return true;
            if (o == .load) {
                const flags = self.f.memFlags(i);
                return flags.ordering == .plain and !flags.@"volatile" and isLoadSafeToSpeculate(self.m, self.f, i, self.bases[self.f.a(i)]);
            }
            return false;
        }

        fn hasOutsideUse(self: @This(), fst: *const loops.Forest, hm: []const BlockId, l: u32) bool {
            return loops.defaultHasOutsideUse(self.f, self.tree, fst, hm, l);
        }
    };

    const dead_loops = try loops.findDeadLoops(a, f, tree, &forest, home, Ctx{
        .m = m,
        .f = f,
        .tree = tree,
        .bases = bases,
    }, Ctx.allow, Ctx.hasOutsideUse);
    if (dead_loops.len == 0) return null;

    const blocks = f.blockCount();
    const dead_block = try a.alloc(bool, blocks);
    @memset(dead_block, false);
    const redirect = try a.alloc(?loops.DeadLoop, blocks);
    @memset(redirect, null);
    for (dead_loops) |dl| {
        redirect[dl.header] = dl;
        for (forest.loopBlocks(dl.loop)) |blk| dead_block[blk] = true;
    }

    b.begin(m, f.sig);
    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    for (tree.order) |blk| {
        if (!dead_block[blk]) fresh[blk] = try b.block();
    }
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    const map = try a.alloc(Value, insts);
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;

    for (tree.order) |blk| {
        if (dead_block[blk]) continue;
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
        for (old.first + old.params..old.terminator()) |n| map[n] = try copyMapped(a, b, f, @intCast(n), map, &scratch);
        const term = old.terminator();
        b.at(f.loc(term));
        switch (f.op(term)) {
            .br => {
                const e = f.succ(term, 0);
                try b.br(try redirectTarget(a, f, e, redirect, fresh, map));
            },
            .cond_br => {
                const e0 = f.succ(term, 0);
                const e1 = f.succ(term, 1);
                try b.condBr(map[f.a(term)], try redirectTarget(a, f, e0, redirect, fresh, map), try redirectTarget(a, f, e1, redirect, fresh, map));
            },
            .@"switch" => {
                const cases = try a.alloc(builder_mod.Case, f.succCount(term) - 1);
                const default = try redirectTarget(a, f, f.succ(term, 0), redirect, fresh, map);
                var cit = f.switchCases(term);
                for (cases) |*case| {
                    const sc = cit.next().?;
                    case.* = .{ .value = sc.value, .target = try redirectTarget(a, f, sc.edge, redirect, fresh, map) };
                }
                try b.switch_(map[f.a(term)], default, cases);
            },
            else => _ = try copyMapped(a, b, f, term, map, &scratch),
        }
        b.at(0);
    }
    for (f.facts) |stated| {
        if (map[stated.value] != none) try b.fact(map[stated.value], stated.fact);
    }
    report.dead_loops = @intCast(dead_loops.len);
    return try b.finish();
}

fn redirectTarget(a: Allocator, f: *const Function, e: function_mod.Edge, redirect: []const ?loops.DeadLoop, fresh: []const BlockId, map: []const Value) Allocator.Error!builder_mod.Target {
    _ = f;
    if (redirect[e.block]) |dl| {
        const args = try a.alloc(Value, dl.exit_args.len);
        for (dl.exit_args, args) |v, *out| out.* = map[v];
        return .{ .block = fresh[dl.exit], .args = args };
    }
    const args = try a.alloc(Value, e.args.len);
    for (e.args, args) |v, *out| out.* = map[v];
    return .{ .block = fresh[e.block], .args = args };
}

pub fn function(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, report: ?*Report) Error!bool {
    return functionScoped(gpa, a, null, m, none, f, .empty, report);
}

pub fn functionWith(gpa: Allocator, a: Allocator, m: *const Module, fn_sym: module_mod.SymbolId, f: *Function, dq: discipline.Query, report: ?*Report) Error!bool {
    return functionScoped(gpa, a, null, m, fn_sym, f, dq, report);
}

pub fn functionScoped(gpa: Allocator, a: Allocator, scope: ?Scope, m: *const Module, fn_sym: module_mod.SymbolId, f: *Function, dq: discipline.Query, report: ?*Report) Error!bool {
    return functionScopedWith(gpa, a, scope, m, fn_sym, f, dq, .{}, report);
}

pub fn functionScopedWith(gpa: Allocator, a: Allocator, scope: ?Scope, m: *const Module, fn_sym: module_mod.SymbolId, f: *Function, dq: discipline.Query, options: aegraph.Options, report: ?*Report) Error!bool {
    var b = Builder.init(a);
    var current: ?Function = null;
    var total: Report = .{};
    var tree = try dom.Tree.init(a, f);
    var headers = tree.reducible(f);
    if (dq.m != null and fn_sym != none and tree.has_retreating) {
        var first_hoist: Report = .{};
        const maybe_hoisted = blk: {
            const pass = Scope.begin(scope, a);
            defer pass.deinit();
            break :blk try hoist(pass.allocator, m, &b, f, &tree, fn_sym, dq, &first_hoist);
        };
        if (maybe_hoisted) |next| {
            const after = try dom.Tree.init(a, &next);
            current = next;
            tree = after;
            headers = after.reducible(&next);
            total.add(first_hoist);
            total.rounds += 1;
        }
    }
    var ae_dirty = true;
    while (total.rounds < limit) {
        const input = if (current) |*c| c else f;
        var one: Report = .{};
        const maybe_round = blk: {
            const pass = Scope.begin(scope, a);
            defer pass.deinit();
            break :blk try round(pass.allocator, m, &b, input, &tree, headers, &one);
        };
        if (maybe_round) |next| {
            const after = try dom.Tree.init(a, &next);
            const reducible = after.reducible(&next);
            if (headers and !reducible) {
                headers = false;
                continue;
            }
            current = next;
            tree = after;
            headers = reducible;
            if (one.determined != 0 or one.decided != 0 or one.passed != 0 or one.recast != 0) ae_dirty = true;
            total.add(one);
            total.rounds += 1;
            continue;
        }
        if (ae_dirty) {
            ae_dirty = false;
            var ae_report: aegraph.Report = .{};
            const maybe_ae = blk: {
                const pass = Scope.begin(scope, a);
                defer pass.deinit();
                break :blk try aegraph.runOn(pass.allocator, m, &b, input, &tree, options, &ae_report);
            };
            if (maybe_ae) |next| {
                const same_cfg = tree.order.len == input.blockCount() and next.blockCount() == input.blockCount() and blk_id: {
                    for (tree.order, 0..) |b_id, k| {
                        if (b_id != k) break :blk_id false;
                    }
                    break :blk_id true;
                };
                if (!same_cfg) {
                    const after = try dom.Tree.init(a, &next);
                    tree = after;
                    headers = after.reducible(&next);
                }
                current = next;
                total.aegraph += ae_report.folded + ae_report.rewritten + ae_report.gvn + ae_report.known_bits + ae_report.dce;
                total.rounds += 1;
                continue;
            }
        }
        const multi_block = input.blockCount() > 1;
        const next = blk: {
            if (multi_block) {
                const pass = Scope.begin(scope, a);
                defer pass.deinit();
                if (try fuseTail(pass.allocator, m, &b, input, &tree, &one)) |res| break :blk res;
            }
            if (multi_block) {
                const pass = Scope.begin(scope, a);
                defer pass.deinit();
                if (try splitOverflow(pass.allocator, m, &b, input, &tree, &one)) |res| break :blk res;
            }
            if (multi_block) {
                const pass = Scope.begin(scope, a);
                defer pass.deinit();
                if (try ifConvert(pass.allocator, m, &b, input, &tree, &one)) |res| break :blk res;
            }
            if (tree.has_retreating and multi_block) {
                const pass = Scope.begin(scope, a);
                defer pass.deinit();
                if (try elideDeadLoops(pass.allocator, m, &b, input, &tree, &one)) |res| break :blk res;
            }
            if (tree.has_retreating and multi_block) {
                const pass = Scope.begin(scope, a);
                defer pass.deinit();
                if (try hoist(pass.allocator, m, &b, input, &tree, fn_sym, .empty, &one)) |res| break :blk res;
            }
            break;
        };
        if (one.merged != 0 or one.if_converted != 0 or one.dead_loops != 0 or one.hoisted != 0) ae_dirty = true;
        const after = try dom.Tree.init(a, &next);
        current = next;
        tree = after;
        headers = after.reducible(&next);
        total.add(one);
        total.rounds += 1;
    }
    if (report) |r| r.* = total;
    if (current) |*settled| try f.assign(gpa, settled);
    return current != null;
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

    fn of(bump: *alloc_arena.Bump) Scope {
        return .{ .ctx = bump, .enter = enter, .leave = leave };
    }
};

pub fn module(gpa: Allocator, m: *Module, report: ?*Report) Error!void {
    return moduleWith(gpa, m, .empty, report);
}

pub fn moduleWith(gpa: Allocator, m: *Module, dq: discipline.Query, report: ?*Report) Error!void {
    var total: Report = .{};
    var held = alloc_arena.Bump.init(gpa);
    defer held.deinit();
    var pass = alloc_arena.Bump.init(gpa);
    defer pass.deinit();
    const scope = BumpScope.of(&pass);
    for (m.symbols.items, 0..) |s, sym_idx| {
        if (s.kind != .function or s.def == none) continue;
        _ = held.clearRetainingCapacityLimit(BumpScope.retain_limit);
        _ = pass.clearRetainingCapacityLimit(BumpScope.retain_limit);
        var one: Report = .{};
        _ = try functionScoped(gpa, held.allocator(), scope, m, @intCast(sym_idx), &m.bodies.items[s.def], dq, &one);
        total.add(one);
    }
    if (report) |r| r.* = total;
}
