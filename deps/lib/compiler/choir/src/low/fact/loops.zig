const std = @import("std");
const op_mod = @import("../op.zig");
const function_mod = @import("../function.zig");
const domain = @import("domain.zig");
const checker = @import("checker.zig");
const analysis = @import("analysis.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const IntCond = op_mod.IntCond;
const BlockId = function_mod.BlockId;
const Value = function_mod.Value;
const none = function_mod.none;
const IntFact = domain.IntFact;
const PtrFact = domain.PtrFact;
const signedMaxSigned = domain.signedMaxSigned;
const signedMin = domain.signedMin;
const dataObject = checker.dataObject;
const Context = analysis.Context;
const Pred = analysis.Pred;

const BoundSet = struct {
    items: [4]Value = undefined,
    len: u8 = 0,

    fn add(self: *BoundSet, v: Value) void {
        for (self.items[0..self.len]) |x| {
            if (x == v) return;
        }
        if (self.len < self.items.len) {
            self.items[self.len] = v;
            self.len += 1;
        }
    }

    fn intersect(self: *BoundSet, other: BoundSet) void {
        var out: u8 = 0;
        for (self.items[0..self.len]) |x| {
            var found = false;
            for (other.items[0..other.len]) |y| {
                if (x == y) {
                    found = true;
                    break;
                }
            }
            if (found) {
                self.items[out] = x;
                out += 1;
            }
        }
        self.len = out;
    }

    fn slice(self: *const BoundSet) []const Value {
        return self.items[0..self.len];
    }
};

fn latchHasGuard(
    self: *const Context,
    header: BlockId,
    back_edge: Pred,
    iv: Value,
    step_val: Value,
    step_is_add: bool,
    step_const: u64,
    unsigned_ok: *bool,
    signed_ok: *bool,
    bound_u: *BoundSet,
    bound_s: *BoundSet,
    ne_bound_u: *BoundSet,
    ne_bound_s: *BoundSet,
    ne_ge_u: *BoundSet,
    ne_ge_s: *BoundSet,
) void {
    const f = self.f;
    const back_term = f.terminator(back_edge.from);
    if (f.op(back_term) == .cond_br and f.succ(back_term, 0).block != f.succ(back_term, 1).block) {
        checkGuardCond(self, header, f.a(back_term), back_edge.k == 0, iv, step_val, step_is_add, step_const, unsigned_ok, signed_ok, bound_u, bound_s, ne_bound_u, ne_bound_s, ne_ge_u, ne_ge_s, 3);
    }
    var cur = back_edge.from;
    while (cur != header) {
        if (self.incoming[cur] == 1) {
            const e = self.preds[self.pred_start[cur]];
            const term = f.terminator(e.from);
            if (f.op(term) == .cond_br and f.succ(term, 0).block != f.succ(term, 1).block) {
                const taken = e.k == 0;
                const cond_v = f.a(term);
                checkGuardCond(self, header, cond_v, taken, iv, step_val, step_is_add, step_const, unsigned_ok, signed_ok, bound_u, bound_s, ne_bound_u, ne_bound_s, ne_ge_u, ne_ge_s, 3);
            }
        }
        const r = self.tree.rank[cur];
        if (r == 0 or r == none) break;
        const p_rank = self.tree.idom[r];
        if (p_rank == none) break;
        cur = self.tree.order[p_rank];
    }
}

fn checkGuardCond(
    self: *const Context,
    header: BlockId,
    c: Value,
    taken: bool,
    iv: Value,
    step_val: Value,
    step_is_add: bool,
    step_const: u64,
    unsigned_ok: *bool,
    signed_ok: *bool,
    bound_u: *BoundSet,
    bound_s: *BoundSet,
    ne_bound_u: *BoundSet,
    ne_bound_s: *BoundSet,
    ne_ge_u: *BoundSet,
    ne_ge_s: *BoundSet,
    depth: u8,
) void {
    if (depth == 0) return;
    const f = self.f;
    switch (f.op(c)) {
        .@"and" => if (taken) {
            checkGuardCond(self, header, f.a(c), true, iv, step_val, step_is_add, step_const, unsigned_ok, signed_ok, bound_u, bound_s, ne_bound_u, ne_bound_s, ne_ge_u, ne_ge_s, depth - 1);
            checkGuardCond(self, header, f.b(c), true, iv, step_val, step_is_add, step_const, unsigned_ok, signed_ok, bound_u, bound_s, ne_bound_u, ne_bound_s, ne_ge_u, ne_ge_s, depth - 1);
        },
        .@"or" => if (!taken) {
            checkGuardCond(self, header, f.a(c), false, iv, step_val, step_is_add, step_const, unsigned_ok, signed_ok, bound_u, bound_s, ne_bound_u, ne_bound_s, ne_ge_u, ne_ge_s, depth - 1);
            checkGuardCond(self, header, f.b(c), false, iv, step_val, step_is_add, step_const, unsigned_ok, signed_ok, bound_u, bound_s, ne_bound_u, ne_bound_s, ne_ge_u, ne_ge_s, depth - 1);
        },
        .xor => {
            if (self.isConstVal(f.b(c), .i1)) |k| {
                checkGuardCond(self, header, f.a(c), if (k != 0) !taken else taken, iv, step_val, step_is_add, step_const, unsigned_ok, signed_ok, bound_u, bound_s, ne_bound_u, ne_bound_s, ne_ge_u, ne_ge_s, depth - 1);
            } else if (self.isConstVal(f.a(c), .i1)) |k| {
                checkGuardCond(self, header, f.b(c), if (k != 0) !taken else taken, iv, step_val, step_is_add, step_const, unsigned_ok, signed_ok, bound_u, bound_s, ne_bound_u, ne_bound_s, ne_ge_u, ne_ge_s, depth - 1);
            }
        },
        .icmp => {
            var cond = f.intCond(c);
            if (!taken) cond = cond.inverted();
            const ca = self.resolveHeaderAlias(f.a(c));
            const cb = self.resolveHeaderAlias(f.b(c));
            const other = if (ca == iv) cb else if (cb == iv) blk: {
                cond = cond.swapped();
                break :blk ca;
            } else return;
            if (f.ty(other) != f.ty(iv)) return;
            if (step_is_add and step_const == 1) {
                if (cond == .ult) {
                    unsigned_ok.* = true;
                    if (self.dominatesStrictly(self.home[other], header)) {
                        bound_u.add(other);
                        ne_bound_u.add(other);
                    }
                } else if (cond == .slt) {
                    signed_ok.* = true;
                    if (self.dominatesStrictly(self.home[other], header)) {
                        bound_s.add(other);
                        ne_bound_s.add(other);
                    }
                } else if (cond == .ne) {
                    if (self.dominatesStrictly(self.home[other], header)) {
                        ne_bound_u.add(other);
                        ne_bound_s.add(other);
                    }
                }
            } else if (!step_is_add and step_const == 1) {
                if (cond == .ugt or (cond == .ne and self.isConstVal(other, f.ty(iv)) == 0)) {
                    unsigned_ok.* = true;
                    if (cond == .ugt and self.dominatesStrictly(self.home[other], header)) ne_ge_u.add(other);
                } else if (cond == .sgt) {
                    signed_ok.* = true;
                    if (self.dominatesStrictly(self.home[other], header)) ne_ge_s.add(other);
                } else if (cond == .ne) {
                    if (self.dominatesStrictly(self.home[other], header)) {
                        ne_ge_u.add(other);
                        ne_ge_s.add(other);
                    }
                }
            }
        },
        .uaddo => if (!taken and step_is_add) {
            const ca = self.resolveHeaderAlias(f.a(c));
            const cb = self.resolveHeaderAlias(f.b(c));
            if ((ca == iv and cb == step_val) or (cb == iv and ca == step_val)) unsigned_ok.* = true;
        },
        .saddo => if (!taken and step_is_add) {
            const ca = self.resolveHeaderAlias(f.a(c));
            const cb = self.resolveHeaderAlias(f.b(c));
            if ((ca == iv and cb == step_val) or (cb == iv and ca == step_val)) signed_ok.* = true;
        },
        .usubo => if (!taken and !step_is_add) {
            if (self.resolveHeaderAlias(f.a(c)) == iv and self.resolveHeaderAlias(f.b(c)) == step_val) unsigned_ok.* = true;
        },
        .ssubo => if (!taken and !step_is_add) {
            if (self.resolveHeaderAlias(f.a(c)) == iv and self.resolveHeaderAlias(f.b(c)) == step_val) signed_ok.* = true;
        },
        else => {},
    }
}

fn checkArgGuardCond(
    self: *const Context,
    header: BlockId,
    c: Value,
    taken: bool,
    target_arg: Value,
    ty: Type,
    out_ult: *BoundSet,
    out_ule: *BoundSet,
    out_slt: *BoundSet,
    out_sle: *BoundSet,
    out_ne: *BoundSet,
    depth: u8,
) void {
    if (depth == 0) return;
    const f = self.f;
    switch (f.op(c)) {
        .@"and" => if (taken) {
            checkArgGuardCond(self, header, f.a(c), true, target_arg, ty, out_ult, out_ule, out_slt, out_sle, out_ne, depth - 1);
            checkArgGuardCond(self, header, f.b(c), true, target_arg, ty, out_ult, out_ule, out_slt, out_sle, out_ne, depth - 1);
        },
        .@"or" => if (!taken) {
            checkArgGuardCond(self, header, f.a(c), false, target_arg, ty, out_ult, out_ule, out_slt, out_sle, out_ne, depth - 1);
            checkArgGuardCond(self, header, f.b(c), false, target_arg, ty, out_ult, out_ule, out_slt, out_sle, out_ne, depth - 1);
        },
        .xor => {
            if (self.isConstVal(f.b(c), .i1)) |k| {
                checkArgGuardCond(self, header, f.a(c), if (k != 0) !taken else taken, target_arg, ty, out_ult, out_ule, out_slt, out_sle, out_ne, depth - 1);
            } else if (self.isConstVal(f.a(c), .i1)) |k| {
                checkArgGuardCond(self, header, f.b(c), if (k != 0) !taken else taken, target_arg, ty, out_ult, out_ule, out_slt, out_sle, out_ne, depth - 1);
            }
        },
        .icmp => {
            var cond = f.intCond(c);
            if (!taken) cond = cond.inverted();
            const ca = self.resolveHeaderAlias(f.a(c));
            const cb = self.resolveHeaderAlias(f.b(c));
            const other = if (ca == target_arg) cb else if (cb == target_arg) blk: {
                cond = cond.swapped();
                break :blk ca;
            } else return;
            if (f.ty(other) != ty or !self.dominatesStrictly(self.home[other], header)) return;
            switch (cond) {
                .ult => {
                    out_ult.add(other);
                    out_ule.add(other);
                    out_ne.add(other);
                },
                .ule => out_ule.add(other),
                .slt => {
                    out_slt.add(other);
                    out_sle.add(other);
                    out_ne.add(other);
                },
                .sle => out_sle.add(other),
                .ne => out_ne.add(other),
                .eq => {
                    out_ule.add(other);
                    out_sle.add(other);
                },
                else => {},
            }
        },
        else => {},
    }
}

fn backEdgeArgGuards(
    self: *const Context,
    header: BlockId,
    back_edge: Pred,
    target_arg: Value,
    ty: Type,
    out_ult: *BoundSet,
    out_ule: *BoundSet,
    out_slt: *BoundSet,
    out_sle: *BoundSet,
    out_ne: *BoundSet,
) void {
    const f = self.f;
    const back_term = f.terminator(back_edge.from);
    if (f.op(back_term) == .cond_br and f.succ(back_term, 0).block != f.succ(back_term, 1).block) {
        checkArgGuardCond(self, header, f.a(back_term), back_edge.k == 0, target_arg, ty, out_ult, out_ule, out_slt, out_sle, out_ne, 3);
    }
    var cur = back_edge.from;
    while (cur != header) {
        if (self.incoming[cur] == 1) {
            const e = self.preds[self.pred_start[cur]];
            const term = f.terminator(e.from);
            if (f.op(term) == .cond_br and f.succ(term, 0).block != f.succ(term, 1).block) {
                checkArgGuardCond(self, header, f.a(term), e.k == 0, target_arg, ty, out_ult, out_ule, out_slt, out_sle, out_ne, 3);
            }
        }
        const r = self.tree.rank[cur];
        if (r == 0 or r == none) break;
        const p_rank = self.tree.idom[r];
        if (p_rank == none) break;
        cur = self.tree.order[p_rank];
    }
}

fn allOutsideProves(
    self: *const Context,
    blk: BlockId,
    p_start: u32,
    ps: []const Pred,
    j: usize,
    cond: IntCond,
    b: Value,
    t: Type,
) bool {
    const f = self.f;
    const bf = self.ints[b];
    var live: u32 = 0;
    for (ps, 0..) |e, idx| {
        if (self.tree.dominates(blk, e.from)) continue;
        const eid = p_start + @as(u32, @intCast(idx));
        if (self.edge_recorded[eid] and self.edge_dead[eid]) continue;
        live += 1;
        const arg = f.succ(f.terminator(e.from), e.k).args[j];
        const arg_f = if (self.edge_recorded[eid])
            self.edge_ints[self.edge_arg_start[eid] + j]
        else if (self.tree.dominates(self.home[arg], blk))
            self.ints[arg]
        else
            argIntFact(self, arg);
        if (!self.edgeProvesBound(eid, e, arg, arg_f, cond, b, bf, t)) return false;
    }
    return live > 0;
}

fn argIntFact(self: *const Context, v: Value) IntFact {
    const f = self.f;
    const t = f.ty(v);
    if (!t.isInt()) return IntFact.top(t);
    const cur = self.def_ints[v];
    if (cur.u_lo != 0 or cur.u_hi != t.mask() or cur.bits.zero != 0 or cur.bits.one != 0 or cur.empty) return cur;
    return switch (f.op(v)) {
        .iconst => IntFact.constant(t, f.iconstValue(v)),
        .zext => blk: {
            const from = f.ty(f.a(v));
            if (!from.isInt()) break :blk cur;
            break :blk IntFact.deriveConvert(.zext, from, t, argIntFact(self, f.a(v)));
        },
        .sext => blk: {
            const from = f.ty(f.a(v));
            if (!from.isInt()) break :blk cur;
            break :blk IntFact.deriveConvert(.sext, from, t, argIntFact(self, f.a(v)));
        },
        .trunc => blk: {
            const from = f.ty(f.a(v));
            if (!from.isInt()) break :blk cur;
            break :blk IntFact.deriveConvert(.trunc, from, t, argIntFact(self, f.a(v)));
        },
        .load => blk: {
            const mem_ty = f.memoryType(v);
            if (mem_ty == t or !mem_ty.isInt()) break :blk cur;
            if (f.memFlags(v).sign) break :blk IntFact.fromSigned(t, signedMin(mem_ty), signedMaxSigned(mem_ty));
            break :blk IntFact.fromUnsigned(t, 0, mem_ty.mask());
        },
        else => cur,
    };
}

fn argPtrFact(self: *const Context, v: Value) PtrFact {
    const f = self.f;
    if (f.ty(v) != .ptr) return PtrFact.top();
    const cur = self.def_ptrs[v];
    if (cur.non_null or cur.align_log2 != 0 or cur.mem != null) return cur;
    return switch (f.op(v)) {
        .slot_addr => .{
            .mem = .mem(.slot, f.a(v), 0, 0),
            .non_null = true,
            .align_log2 = f.slots[f.a(v)].align_log2,
        },
        .symbol_addr => blk: {
            const sym = self.m.symbols.items[f.a(v)];
            const defined = sym.def != none;
            const al: u8 = if (sym.kind == .data and defined) self.m.data.items[sym.def].align_log2 else 0;
            break :blk .{
                .mem = if (dataObject(self.m, f.a(v))) .mem(.data, f.a(v), 0, 0) else null,
                .non_null = defined,
                .align_log2 = al,
            };
        },
        .int_to_ptr => blk: {
            const iv = argIntFact(self, f.a(v));
            break :blk .{
                .mem = null,
                .non_null = iv.isNonZero(),
                .align_log2 = iv.bits.trailingZeros(.i64),
            };
        },
        else => cur,
    };
}

pub fn instTrailingZeros(self: *const Context, v: Value, depth: u8) u8 {
    const f = self.f;
    const t = f.ty(v);
    if (!t.isInt()) return 0;
    const w = t.bits();
    var best = @max(self.ints[v].bits.trailingZeros(t), self.def_ints[v].bits.trailingZeros(t));
    if (depth == 0 or best >= w) return @min(best, w);
    const derived: u8 = switch (f.op(v)) {
        .iconst => blk: {
            const k = f.iconstValue(v) & t.mask();
            break :blk if (k == 0) w else @intCast(@min(@ctz(k), w));
        },
        .shl => blk: {
            const b = f.b(v);
            if (f.op(b) != .iconst) break :blk 0;
            const s: u16 = @intCast(f.iconstValue(b) & (w - 1));
            const a_tz: u16 = instTrailingZeros(self, f.a(v), depth - 1);
            break :blk @intCast(@min(@as(u16, w), a_tz + s));
        },
        .mul => blk: {
            const a_tz: u16 = instTrailingZeros(self, f.a(v), depth - 1);
            const b_tz: u16 = instTrailingZeros(self, f.b(v), depth - 1);
            break :blk @intCast(@min(@as(u16, w), a_tz + b_tz));
        },
        .@"and" => @max(instTrailingZeros(self, f.a(v), depth - 1), instTrailingZeros(self, f.b(v), depth - 1)),
        .add, .sub => @min(instTrailingZeros(self, f.a(v), depth - 1), instTrailingZeros(self, f.b(v), depth - 1)),
        .zext, .sext => blk: {
            const from = f.ty(f.a(v));
            if (!from.isInt()) break :blk 0;
            const a_tz = instTrailingZeros(self, f.a(v), depth - 1);
            break :blk @min(from.bits(), a_tz);
        },
        .trunc => @min(w, instTrailingZeros(self, f.a(v), depth - 1)),
        else => 0,
    };
    best = @max(best, derived);
    return @min(best, w);
}

fn ptrBackAlign(self: *const Context, arg: Value, header_param: Value, init_align: u8, depth: u8) ?u8 {
    if (arg == header_param) return init_align;
    if (depth == 0) return null;
    const f = self.f;
    switch (f.op(arg)) {
        .ptr_add => {
            const base_al = ptrBackAlign(self, f.a(arg), header_param, init_align, depth - 1) orelse return null;
            const off_tz = instTrailingZeros(self, f.b(arg), 6);
            return @min(base_al, off_tz);
        },
        .select => {
            const vs = f.operandList(arg);
            const a1 = ptrBackAlign(self, vs[1], header_param, init_align, depth - 1) orelse return null;
            const a2 = ptrBackAlign(self, vs[2], header_param, init_align, depth - 1) orelse return null;
            return @min(a1, a2);
        },
        else => {
            const ap = argPtrFact(self, arg);
            if (ap.align_log2 > 0) return @min(init_align, ap.align_log2);
            return null;
        },
    }
}

pub fn analyzeHeaderParam(self: *Context, blk: BlockId, p: Value, j: usize) Allocator.Error!void {
    const f = self.f;
    const t = f.ty(p);
    if (!t.isInt() and t != .ptr) return;
    const p_start = self.pred_start[blk];
    const ps = self.preds[p_start..self.pred_start[blk + 1]];
    if (ps.len == 0) return;
    var outside_count: u32 = 0;
    var back_count: u32 = 0;
    for (ps) |e| {
        if (self.tree.dominates(blk, e.from)) {
            back_count += 1;
        } else {
            outside_count += 1;
        }
    }
    if (back_count == 0) {
        if (t == .ptr) {
            var acc: ?PtrFact = null;
            var live: u32 = 0;
            for (ps, 0..) |e, idx| {
                const eid = p_start + @as(u32, @intCast(idx));
                const arg = f.succ(f.terminator(e.from), e.k).args[j];
                const pf = if (self.edge_recorded[eid]) blk_p: {
                    if (self.edge_dead[eid]) continue;
                    break :blk_p self.edge_ptrs[self.edge_arg_start[eid] + j];
                } else argPtrFact(self, arg);
                live += 1;
                acc = if (acc) |prev| PtrFact.join(prev, pf) else pf;
            }
            if (live == 0) {
                self.dead += 1;
                return;
            }
            if (acc) |res_p| {
                self.ptrs[p] = res_p;
                self.def_ptrs[p] = res_p;
            }
            return;
        }
        var acc = IntFact.bottom(t);
        var live: u32 = 0;
        for (ps, 0..) |e, idx| {
            const eid = p_start + @as(u32, @intCast(idx));
            const arg = f.succ(f.terminator(e.from), e.k).args[j];
            const inf = if (self.edge_recorded[eid]) blk_i: {
                if (self.edge_dead[eid]) continue;
                break :blk_i self.edge_ints[self.edge_arg_start[eid] + j];
            } else argIntFact(self, arg);
            live += 1;
            acc = IntFact.join(t, acc, inf);
        }
        if (live == 0) {
            self.dead += 1;
            return;
        }
        if (!acc.empty) {
            self.ints[p] = acc;
            self.def_ints[p] = acc;
        }
        return;
    }
    if (t == .ptr) {
        if (outside_count == 0) return;
        var init_opt: ?PtrFact = null;
        var live_out: u32 = 0;
        for (ps, 0..) |e, idx| {
            if (self.tree.dominates(blk, e.from)) continue;
            const eid = p_start + @as(u32, @intCast(idx));
            const arg = f.succ(f.terminator(e.from), e.k).args[j];
            const pf = if (self.edge_recorded[eid]) blk_p: {
                if (self.edge_dead[eid]) continue;
                break :blk_p self.edge_ptrs[self.edge_arg_start[eid] + j];
            } else argPtrFact(self, arg);
            live_out += 1;
            init_opt = if (init_opt) |prev| PtrFact.join(prev, pf) else pf;
        }
        if (live_out == 0) {
            self.dead += 1;
            return;
        }
        const init_p = init_opt orelse return;
        var all_same = true;
        var min_align: u8 = init_p.align_log2;
        for (ps) |e| {
            if (!self.tree.dominates(blk, e.from)) continue;
            const arg = f.succ(f.terminator(e.from), e.k).args[j];
            if (arg != p) {
                all_same = false;
                if (min_align > 0) {
                    min_align = ptrBackAlign(self, arg, p, min_align, 4) orelse 0;
                }
            }
        }
        if (all_same) {
            self.ptrs[p] = init_p;
            self.def_ptrs[p] = init_p;
        } else if (min_align > 0) {
            const res_p: PtrFact = .{ .mem = null, .non_null = false, .align_log2 = min_align };
            self.ptrs[p] = res_p;
            self.def_ptrs[p] = res_p;
        }
        return;
    }
    if (outside_count == 0) return;
    var init_f = IntFact.bottom(t);
    var live_out: u32 = 0;
    var single_outside_arg: Value = none;
    for (ps, 0..) |e, idx| {
        if (self.tree.dominates(blk, e.from)) continue;
        const eid = p_start + @as(u32, @intCast(idx));
        if (self.edge_recorded[eid] and self.edge_dead[eid]) continue;
        const arg = f.succ(f.terminator(e.from), e.k).args[j];
        const af = if (self.edge_recorded[eid])
            self.edge_ints[self.edge_arg_start[eid] + j]
        else if (self.tree.dominates(self.home[arg], blk))
            self.ints[arg]
        else
            argIntFact(self, arg);
        live_out += 1;
        single_outside_arg = arg;
        init_f = IntFact.join(t, init_f, af);
    }
    if (live_out == 0) {
        self.dead += 1;
        return;
    }
    if (init_f.empty) return;

    var changed_back: u32 = 0;
    var all_step_form = true;
    var all_add = true;
    var all_sub = true;
    var all_step1 = true;
    var all_unsigned_ok = true;
    var all_signed_ok = true;
    var common_bound_u: BoundSet = .{};
    var common_bound_s: BoundSet = .{};
    var common_ne_u: BoundSet = .{};
    var common_ne_s: BoundSet = .{};
    var common_ne_ge_u: BoundSet = .{};
    var common_ne_ge_s: BoundSet = .{};
    var back_ult: BoundSet = .{};
    var back_ule: BoundSet = .{};
    var back_slt: BoundSet = .{};
    var back_sle: BoundSet = .{};
    var back_ne: BoundSet = .{};
    var first_changed = true;
    for (ps) |e| {
        if (!self.tree.dominates(blk, e.from)) continue;
        const raw_arg = f.succ(f.terminator(e.from), e.k).args[j];
        const arg = self.resolveHeaderAlias(raw_arg);
        if (arg == p) continue;
        changed_back += 1;

        var e_ult: BoundSet = .{};
        var e_ule: BoundSet = .{};
        var e_slt: BoundSet = .{};
        var e_sle: BoundSet = .{};
        var e_ne: BoundSet = .{};
        backEdgeArgGuards(self, blk, e, arg, t, &e_ult, &e_ule, &e_slt, &e_sle, &e_ne);
        if (first_changed) {
            back_ult = e_ult;
            back_ule = e_ule;
            back_slt = e_slt;
            back_sle = e_sle;
            back_ne = e_ne;
        } else {
            back_ult.intersect(e_ult);
            back_ule.intersect(e_ule);
            back_slt.intersect(e_slt);
            back_sle.intersect(e_sle);
            back_ne.intersect(e_ne);
        }

        if (all_step_form) {
            const o = f.op(arg);
            var step_val: Value = none;
            var is_add = false;
            if (o == .add) {
                is_add = true;
                const aa = self.resolveHeaderAlias(f.a(arg));
                const ab = self.resolveHeaderAlias(f.b(arg));
                if (aa == p and f.op(f.b(arg)) == .iconst) {
                    step_val = f.b(arg);
                } else if (ab == p and f.op(f.a(arg)) == .iconst) {
                    step_val = f.a(arg);
                } else {
                    all_step_form = false;
                }
            } else if (o == .sub and self.resolveHeaderAlias(f.a(arg)) == p and f.op(f.b(arg)) == .iconst) {
                step_val = f.b(arg);
            } else {
                all_step_form = false;
            }
            if (all_step_form) {
                const step_bits = f.iconstValue(step_val) & t.mask();
                const step_signed = function_mod.signExtend(step_bits, t);
                if (step_bits == 0 or step_signed <= 0) {
                    all_step_form = false;
                } else {
                    if (step_bits != 1) all_step1 = false;
                    if (is_add) all_sub = false else all_add = false;
                    var u_ok = false;
                    var s_ok = false;
                    var bu: BoundSet = .{};
                    var bs: BoundSet = .{};
                    var nu: BoundSet = .{};
                    var ns: BoundSet = .{};
                    var ngu: BoundSet = .{};
                    var ngs: BoundSet = .{};
                    latchHasGuard(self, blk, e, p, step_val, is_add, step_bits, &u_ok, &s_ok, &bu, &bs, &nu, &ns, &ngu, &ngs);
                    if (!u_ok) all_unsigned_ok = false;
                    if (!s_ok) all_signed_ok = false;
                    if (first_changed) {
                        common_bound_u = bu;
                        common_bound_s = bs;
                        common_ne_u = nu;
                        common_ne_s = ns;
                        common_ne_ge_u = ngu;
                        common_ne_ge_s = ngs;
                    } else {
                        common_bound_u.intersect(bu);
                        common_bound_s.intersect(bs);
                        common_ne_u.intersect(nu);
                        common_ne_s.intersect(ns);
                        common_ne_ge_u.intersect(ngu);
                        common_ne_ge_s.intersect(ngs);
                    }
                }
            }
        }
        first_changed = false;
    }
    if (changed_back == 0) {
        self.ints[p] = init_f;
        self.def_ints[p] = init_f;
        if (live_out == 1 and self.dominatesStrictly(self.home[single_outside_arg], blk)) {
            try self.addRel(p, single_outside_arg, .eq);
            if (self.dead == 0) self.def_ints[p] = self.ints[p];
        }
        return;
    }

    const PendingRel = struct { lhs: Value, rhs: Value, cond: IntCond };
    var pending: [16]PendingRel = undefined;
    var pending_len: usize = 0;

    var res = IntFact.top(t);
    const step1_add = all_step_form and all_add and all_step1;

    var proved_strict_u = false;
    var proved_strict_s = false;
    for (back_ult.slice()) |b| {
        if (allOutsideProves(self, blk, p_start, ps, j, .ult, b, t)) {
            const bf = self.ints[b];
            if (bf.u_hi == 0) {
                self.dead += 1;
                return;
            }
            res.u_hi = @min(res.u_hi, bf.u_hi - 1);
            proved_strict_u = true;
            if (pending_len < pending.len) {
                pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .ult };
                pending_len += 1;
            }
        }
    }
    if (step1_add) {
        for (back_ne.slice()) |b| {
            if (allOutsideProves(self, blk, p_start, ps, j, .ult, b, t)) {
                const bf = self.ints[b];
                if (bf.u_hi == 0) {
                    self.dead += 1;
                    return;
                }
                res.u_hi = @min(res.u_hi, bf.u_hi - 1);
                proved_strict_u = true;
                if (pending_len < pending.len) {
                    pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .ult };
                    pending_len += 1;
                }
            }
        }
    }
    for (back_slt.slice()) |b| {
        if (allOutsideProves(self, blk, p_start, ps, j, .slt, b, t)) {
            const bf = self.ints[b];
            if (bf.s_hi == signedMin(t)) {
                self.dead += 1;
                return;
            }
            res.s_hi = @min(res.s_hi, bf.s_hi - 1);
            proved_strict_s = true;
            if (pending_len < pending.len) {
                pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .slt };
                pending_len += 1;
            }
        }
    }
    if (step1_add) {
        for (back_ne.slice()) |b| {
            if (allOutsideProves(self, blk, p_start, ps, j, .slt, b, t)) {
                const bf = self.ints[b];
                if (bf.s_hi == signedMin(t)) {
                    self.dead += 1;
                    return;
                }
                res.s_hi = @min(res.s_hi, bf.s_hi - 1);
                proved_strict_s = true;
                if (pending_len < pending.len) {
                    pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .slt };
                    pending_len += 1;
                }
            }
        }
    }
    for (back_ule.slice()) |b| {
        if (allOutsideProves(self, blk, p_start, ps, j, .ule, b, t)) {
            const bf = self.ints[b];
            res.u_hi = @min(res.u_hi, bf.u_hi);
            if (pending_len < pending.len) {
                pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .ule };
                pending_len += 1;
            }
        }
    }
    for (back_sle.slice()) |b| {
        if (allOutsideProves(self, blk, p_start, ps, j, .sle, b, t)) {
            const bf = self.ints[b];
            res.s_hi = @min(res.s_hi, bf.s_hi);
            if (pending_len < pending.len) {
                pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .sle };
                pending_len += 1;
            }
        }
    }

    if (all_step_form) {
        if (all_add) {
            var ne_u_ok = proved_strict_u and step1_add;
            if (all_unsigned_ok) {
                for (common_bound_u.slice()) |b| {
                    if (allOutsideProves(self, blk, p_start, ps, j, .ule, b, t)) {
                        const bf = self.ints[b];
                        res.u_hi = @min(res.u_hi, bf.u_hi);
                        if (pending_len < pending.len) {
                            pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .ule };
                            pending_len += 1;
                        }
                    }
                }
            }
            if (all_step1) {
                for (common_ne_u.slice()) |b| {
                    if (allOutsideProves(self, blk, p_start, ps, j, .ule, b, t)) {
                        ne_u_ok = true;
                        const bf = self.ints[b];
                        res.u_hi = @min(res.u_hi, bf.u_hi);
                        if (pending_len < pending.len) {
                            pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .ule };
                            pending_len += 1;
                        }
                    }
                }
            }
            if (all_unsigned_ok or ne_u_ok) {
                res.u_lo = @max(res.u_lo, init_f.u_lo);
            }

            var ne_s_ok = proved_strict_s and step1_add;
            if (all_signed_ok) {
                for (common_bound_s.slice()) |b| {
                    if (allOutsideProves(self, blk, p_start, ps, j, .sle, b, t)) {
                        const bf = self.ints[b];
                        res.s_hi = @min(res.s_hi, bf.s_hi);
                        if (pending_len < pending.len) {
                            pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .sle };
                            pending_len += 1;
                        }
                    }
                }
            }
            if (all_step1) {
                for (common_ne_s.slice()) |b| {
                    if (allOutsideProves(self, blk, p_start, ps, j, .sle, b, t)) {
                        ne_s_ok = true;
                        const bf = self.ints[b];
                        res.s_hi = @min(res.s_hi, bf.s_hi);
                        if (pending_len < pending.len) {
                            pending[pending_len] = .{ .lhs = p, .rhs = b, .cond = .sle };
                            pending_len += 1;
                        }
                    }
                }
            }
            if (all_signed_ok or ne_s_ok) {
                res.s_lo = @max(res.s_lo, init_f.s_lo);
            }
        } else if (all_sub) {
            var ne_u_ok = false;
            var ne_s_ok = false;
            if (all_step1) {
                for (common_ne_ge_u.slice()) |b| {
                    if (allOutsideProves(self, blk, p_start, ps, j, .uge, b, t)) {
                        ne_u_ok = true;
                        const bf = self.ints[b];
                        res.u_lo = @max(res.u_lo, bf.u_lo);
                        if (pending_len < pending.len) {
                            pending[pending_len] = .{ .lhs = b, .rhs = p, .cond = .ule };
                            pending_len += 1;
                        }
                    }
                }
                for (common_ne_ge_s.slice()) |b| {
                    if (allOutsideProves(self, blk, p_start, ps, j, .sge, b, t)) {
                        ne_s_ok = true;
                        const bf = self.ints[b];
                        res.s_lo = @max(res.s_lo, bf.s_lo);
                        if (pending_len < pending.len) {
                            pending[pending_len] = .{ .lhs = b, .rhs = p, .cond = .sle };
                            pending_len += 1;
                        }
                    }
                }
            }
            if (all_unsigned_ok or ne_u_ok) res.u_hi = @min(res.u_hi, init_f.u_hi);
            if (all_signed_ok or ne_s_ok) res.s_hi = @min(res.s_hi, init_f.s_hi);
        }
    }
    res.tighten(t);
    if (res.empty) {
        self.dead += 1;
        return;
    }
    self.ints[p] = res;
    self.def_ints[p] = res;
    for (pending[0..pending_len]) |pr| {
        try self.addRel(pr.lhs, pr.rhs, pr.cond);
        if (self.dead != 0) return;
    }
    self.def_ints[p] = self.ints[p];
}
