const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("../op.zig");
const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const dom = @import("../dom.zig");
const domain = @import("domain.zig");
const checker = @import("checker.zig");
const loops = @import("loops.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const IntCond = op_mod.IntCond;
const Module = module_mod.Module;
const Function = function_mod.Function;
const BlockId = function_mod.BlockId;
const Value = function_mod.Value;
const none = function_mod.none;
const Bits = domain.Bits;
const Fact = domain.Fact;
const IntFact = domain.IntFact;
const PtrFact = domain.PtrFact;
const Relation = domain.Relation;
const evalRelations = domain.evalRelations;
const impliesCond = domain.impliesCond;
const signedMaxSigned = domain.signedMaxSigned;
const signedMin = domain.signedMin;
const signedToBits = domain.signedToBits;
const dataObject = checker.dataObject;
const extent = checker.extent;

pub const ElideReport = struct {
    folded_icmp: u32 = 0,
    folded_overflow: u32 = 0,
    folded_branch: u32 = 0,
    guarded_div: u32 = 0,

    pub fn any(self: ElideReport) bool {
        return self.folded_icmp != 0 or self.folded_overflow != 0 or self.folded_branch != 0 or self.guarded_div != 0;
    }

    pub fn add(self: *ElideReport, other: ElideReport) void {
        self.folded_icmp += other.folded_icmp;
        self.folded_overflow += other.folded_overflow;
        self.folded_branch += other.folded_branch;
        self.guarded_div += other.guarded_div;
    }
};

pub const Rewrite = union(enum) {
    keep,
    const_i1: bool,
    guard_div,
};

pub const BranchRewrite = union(enum) {
    keep,
    take: bool,
    switch_to_case: u32,
    switch_drop_default: u32,
};

pub const Pred = struct {
    from: BlockId,
    k: u32,
};

const IntUndo = struct {
    v: Value,
    prev: IntFact,
};

const PtrUndo = struct {
    v: Value,
    prev: PtrFact,
};

const LoadEntry = struct {
    base: Value,
    base_is_slot: bool,
    slot: ?u8,
    offset: u64,
    ty: Type,
    mem_ty: Type,
    sign: bool,
    epoch: u32,
    value: Value,
};

const SlotEpochUndo = struct {
    slot: u8,
    prev: u32,
};

const NeqEntry = struct {
    v: Value,
    k: u64,
};

pub const Analysis = struct {
    gpa: Allocator,
    ints: std.ArrayList(IntFact) = .empty,
    ptrs: std.ArrayList(PtrFact) = .empty,

    pub fn init(gpa: Allocator) Analysis {
        return .{ .gpa = gpa };
    }

    pub fn deinit(self: *Analysis) void {
        self.ints.deinit(self.gpa);
        self.ptrs.deinit(self.gpa);
        self.* = undefined;
    }

    pub fn intFact(self: *const Analysis, v: Value) IntFact {
        return self.ints.items[v];
    }

    pub fn ptrFact(self: *const Analysis, v: Value) PtrFact {
        return self.ptrs.items[v];
    }

    pub fn analyze(self: *Analysis, m: *const Module, f: *const Function) Allocator.Error!void {
        var scratch = alloc_arena.Bump.init(self.gpa);
        defer scratch.deinit();
        var ctx = try Context.init(scratch.allocator(), m, f, false);
        try ctx.run();
        self.ints.clearRetainingCapacity();
        try self.ints.appendSlice(self.gpa, ctx.def_ints);
        self.ptrs.clearRetainingCapacity();
        try self.ptrs.appendSlice(self.gpa, ctx.def_ptrs);
    }
};

pub const Context = struct {
    a: Allocator,
    m: *const Module,
    f: *const Function,
    tree: dom.Tree,
    home: []BlockId,
    pred_start: []u32,
    preds: []Pred,
    incoming: []u32,
    out_edge_start: []u32,
    out_edge_ids: []u32,
    edge_recorded: []bool,
    edge_dead: []bool,
    edge_arg_start: []u32,
    edge_ints: []IntFact,
    edge_ptrs: []PtrFact,
    edge_rel_start: []u32,
    edge_rel_len: []u32,
    edge_rels: std.ArrayList(Relation) = .empty,
    child_head: []u32,
    child_next: []u32,
    child_writes_non_slot: []bool,
    child_writes_slots: []u64,
    ptr_slot: []u32,
    slot_escaped: []bool,
    ints: []IntFact,
    ptrs: []PtrFact,
    def_ints: []IntFact,
    def_ptrs: []PtrFact,
    rewrites: []Rewrite,
    branches: []BranchRewrite,
    int_undo: std.ArrayList(IntUndo) = .empty,
    ptr_undo: std.ArrayList(PtrUndo) = .empty,
    slot_epoch_undo: std.ArrayList(SlotEpochUndo) = .empty,
    rels: std.ArrayList(Relation) = .empty,
    neqs: std.ArrayList(NeqEntry) = .empty,
    loads: std.ArrayList(LoadEntry) = .empty,
    epoch: u32 = 0,
    slot_epochs: [64]u32 = @splat(0),
    dead: u32 = 0,
    record_rewrites: bool,
    report: ElideReport = .{},

    pub fn init(a: Allocator, m: *const Module, f: *const Function, record_rewrites: bool) Allocator.Error!Context {
        const tree = try dom.Tree.init(a, f);
        const blocks = f.blockCount();
        const insts = f.instCount();
        const home = try a.alloc(BlockId, insts);
        @memset(home, none);
        for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));

        const pred_start = try a.alloc(u32, blocks + 1);
        @memset(pred_start, 0);
        const incoming = try a.alloc(u32, blocks);
        @memset(incoming, 0);
        incoming[0] = 1;
        const out_edge_start = try a.alloc(u32, blocks + 1);
        @memset(out_edge_start, 0);
        for (tree.order) |blk| {
            const term = f.terminator(blk);
            const sc = f.succCount(term);
            out_edge_start[blk + 1] = sc;
            for (0..sc) |k| {
                const to = f.succ(term, @intCast(k)).block;
                pred_start[to + 1] += 1;
                incoming[to] += 1;
            }
        }
        for (1..blocks + 1) |k| {
            pred_start[k] += pred_start[k - 1];
            out_edge_start[k] += out_edge_start[k - 1];
        }
        const preds = try a.alloc(Pred, pred_start[blocks]);
        const out_edge_ids = try a.alloc(u32, out_edge_start[blocks]);
        @memset(out_edge_ids, none);
        const fill = try a.dupe(u32, pred_start[0..blocks]);
        for (tree.order) |blk| {
            const term = f.terminator(blk);
            for (0..f.succCount(term)) |k| {
                const to = f.succ(term, @intCast(k)).block;
                const eid = fill[to];
                preds[eid] = .{ .from = blk, .k = @intCast(k) };
                out_edge_ids[out_edge_start[blk] + k] = eid;
                fill[to] += 1;
            }
        }
        const edge_recorded = try a.alloc(bool, preds.len);
        @memset(edge_recorded, false);
        const edge_dead = try a.alloc(bool, preds.len);
        @memset(edge_dead, false);
        const edge_arg_start = try a.alloc(u32, preds.len + 1);
        @memset(edge_arg_start, 0);
        for (0..blocks) |to_usize| {
            const to: BlockId = @intCast(to_usize);
            if (incoming[to] <= 1) continue;
            const nparams = f.blocks[to].params;
            if (nparams == 0) continue;
            for (pred_start[to]..pred_start[to + 1]) |eid| {
                if (!tree.dominates(to, preds[eid].from)) {
                    edge_arg_start[eid + 1] = nparams;
                }
            }
        }
        for (1..preds.len + 1) |k| edge_arg_start[k] += edge_arg_start[k - 1];
        const edge_ints = try a.alloc(IntFact, edge_arg_start[preds.len]);
        const edge_ptrs = try a.alloc(PtrFact, edge_arg_start[preds.len]);
        const edge_rel_start = try a.alloc(u32, preds.len);
        @memset(edge_rel_start, 0);
        const edge_rel_len = try a.alloc(u32, preds.len);
        @memset(edge_rel_len, 0);

        const ptr_slot = try a.alloc(u32, insts);
        @memset(ptr_slot, none);
        const slot_escaped = try a.alloc(bool, f.slots.len);
        @memset(slot_escaped, false);
        for (tree.order) |blk| {
            const b = f.blocks[blk];
            if (blk != 0 and incoming[blk] == 1) {
                const e = preds[pred_start[blk]];
                const edge = f.succ(f.terminator(e.from), e.k);
                for (b.first..b.first + b.params, 0..) |k, j| {
                    ptr_slot[k] = ptr_slot[edge.args[j]];
                }
            }
            for (b.first + b.params..b.terminator()) |k| {
                const i: Value = @intCast(k);
                switch (f.op(i)) {
                    .slot_addr => ptr_slot[k] = f.a(i),
                    .ptr_add => ptr_slot[k] = ptr_slot[f.a(i)],
                    else => {},
                }
            }
        }
        for (f.facts) |stated| {
            if (stated.fact.kind == .mem and stated.fact.object == .slot and stated.fact.id < f.slots.len) {
                if (ptr_slot[stated.value] != stated.fact.id) slot_escaped[stated.fact.id] = true;
            }
        }
        for (tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |k| {
                const i: Value = @intCast(k);
                const o = f.op(i);
                if (!o.isCore()) {
                    for (0..f.operandCount(i)) |n| {
                        const s = ptr_slot[f.operand(i, @intCast(n))];
                        if (s != none) slot_escaped[s] = true;
                    }
                    continue;
                }
                switch (o) {
                    .slot_addr, .ptr_add, .icmp => {},
                    .load => {
                        const fl = f.memFlags(i);
                        if (fl.ordering != .plain or fl.@"volatile") {
                            const s = ptr_slot[f.a(i)];
                            if (s != none) slot_escaped[s] = true;
                        }
                    },
                    .store => {
                        const vs = ptr_slot[f.a(i)];
                        if (vs != none) slot_escaped[vs] = true;
                        const fl = f.memFlags(i);
                        if (fl.ordering != .plain or fl.@"volatile") {
                            const ds = ptr_slot[f.b(i)];
                            if (ds != none) slot_escaped[ds] = true;
                        }
                    },
                    .mem_copy => {
                        const fl = f.memFlags(i);
                        if (fl.ordering != .plain or fl.@"volatile") {
                            const ops = f.operandList(i);
                            for (ops[0..2]) |u| {
                                const s = ptr_slot[u];
                                if (s != none) slot_escaped[s] = true;
                            }
                        }
                    },
                    .mem_set => {
                        const fl = f.memFlags(i);
                        if (fl.ordering != .plain or fl.@"volatile") {
                            const s = ptr_slot[f.operandList(i)[0]];
                            if (s != none) slot_escaped[s] = true;
                        }
                    },
                    else => {
                        for (0..f.operandCount(i)) |n| {
                            const s = ptr_slot[f.operand(i, @intCast(n))];
                            if (s != none) slot_escaped[s] = true;
                        }
                    },
                }
            }
            const term = b.terminator();
            switch (f.op(term)) {
                .br, .cond_br, .@"switch" => {
                    for (0..f.succCount(term)) |si| {
                        const edge = f.succ(term, @intCast(si));
                        if (incoming[edge.block] != 1) {
                            for (edge.args) |arg| {
                                const s = ptr_slot[arg];
                                if (s != none) slot_escaped[s] = true;
                            }
                        }
                    }
                },
                else => {
                    for (0..f.operandCount(term)) |n| {
                        const s = ptr_slot[f.operand(term, @intCast(n))];
                        if (s != none) slot_escaped[s] = true;
                    }
                },
            }
        }

        const reachable = tree.order.len;
        const child_head = try a.alloc(u32, reachable);
        const child_next = try a.alloc(u32, reachable);
        const subtree_writes_non_slot = try a.alloc(bool, reachable);
        const child_writes_non_slot = try a.alloc(bool, reachable);
        const subtree_writes_slots = try a.alloc(u64, reachable);
        const child_writes_slots = try a.alloc(u64, reachable);
        @memset(child_head, none);
        @memset(child_next, none);
        @memset(subtree_writes_non_slot, false);
        @memset(child_writes_non_slot, false);
        @memset(subtree_writes_slots, 0);
        @memset(child_writes_slots, 0);
        for (tree.order, 0..) |blk, rk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |k| {
                const i: Value = @intCast(k);
                const o = f.op(i);
                if (!o.isCore()) {
                    const writes = if (m.intrinsicInfo(o)) |d| d.effect == .writes else true;
                    if (writes) subtree_writes_non_slot[rk] = true;
                    continue;
                }
                if (o.effect() != .writes) continue;
                if (o == .store) {
                    const fl = f.memFlags(i);
                    const s = ptr_slot[f.b(i)];
                    if (fl.ordering == .plain and !fl.@"volatile" and s != none and s < 64 and !slot_escaped[s]) {
                        subtree_writes_slots[rk] |= @as(u64, 1) << @intCast(s);
                    } else {
                        subtree_writes_non_slot[rk] = true;
                    }
                } else if (o == .mem_copy or o == .mem_set) {
                    const fl = f.memFlags(i);
                    const s = ptr_slot[f.operandList(i)[0]];
                    if (fl.ordering == .plain and !fl.@"volatile" and s != none and s < 64 and !slot_escaped[s]) {
                        subtree_writes_slots[rk] |= @as(u64, 1) << @intCast(s);
                    } else {
                        subtree_writes_non_slot[rk] = true;
                    }
                } else {
                    subtree_writes_non_slot[rk] = true;
                }
            }
        }
        var r: usize = reachable;
        while (r > 1) {
            r -= 1;
            const parent = tree.idom[r];
            child_next[r] = child_head[parent];
            child_head[parent] = @intCast(r);
            if (subtree_writes_non_slot[r]) {
                child_writes_non_slot[parent] = true;
                subtree_writes_non_slot[parent] = true;
            }
            if (subtree_writes_slots[r] != 0) {
                child_writes_slots[parent] |= subtree_writes_slots[r];
                subtree_writes_slots[parent] |= subtree_writes_slots[r];
            }
        }

        const ints = try a.alloc(IntFact, insts);
        const def_ints = try a.alloc(IntFact, insts);
        const ptrs = try a.alloc(PtrFact, insts);
        const def_ptrs = try a.alloc(PtrFact, insts);
        for (0..insts) |i| {
            const t = f.ty(@intCast(i));
            const top_i = if (t.isInt()) IntFact.top(t) else IntFact.top(.i64);
            ints[i] = top_i;
            def_ints[i] = top_i;
            ptrs[i] = PtrFact.top();
            def_ptrs[i] = PtrFact.top();
        }
        const rewrites: []Rewrite = if (record_rewrites) try a.alloc(Rewrite, insts) else &.{};
        if (record_rewrites) @memset(rewrites, .keep);
        const branches: []BranchRewrite = if (record_rewrites) try a.alloc(BranchRewrite, blocks) else &.{};
        if (record_rewrites) @memset(branches, .keep);

        return .{
            .a = a,
            .m = m,
            .f = f,
            .tree = tree,
            .home = home,
            .pred_start = pred_start,
            .preds = preds,
            .incoming = incoming,
            .out_edge_start = out_edge_start,
            .out_edge_ids = out_edge_ids,
            .edge_recorded = edge_recorded,
            .edge_dead = edge_dead,
            .edge_arg_start = edge_arg_start,
            .edge_ints = edge_ints,
            .edge_ptrs = edge_ptrs,
            .edge_rel_start = edge_rel_start,
            .edge_rel_len = edge_rel_len,
            .child_head = child_head,
            .child_next = child_next,
            .child_writes_non_slot = child_writes_non_slot,
            .child_writes_slots = child_writes_slots,
            .ptr_slot = ptr_slot,
            .slot_escaped = slot_escaped,
            .ints = ints,
            .ptrs = ptrs,
            .def_ints = def_ints,
            .def_ptrs = def_ptrs,
            .rewrites = rewrites,
            .branches = branches,
            .record_rewrites = record_rewrites,
        };
    }

    fn localSlot(self: *const Context, addr: Value) ?u8 {
        const s = self.ptr_slot[addr];
        if (s != none and s < 64 and !self.slot_escaped[s]) return @intCast(s);
        return null;
    }

    fn bumpSlotEpoch(self: *Context, s: u8) Allocator.Error!void {
        try self.slot_epoch_undo.append(self.a, .{ .slot = s, .prev = self.slot_epochs[s] });
        self.slot_epochs[s] += 1;
    }

    fn edgeRels(self: *const Context, eid: u32) []const Relation {
        const start = self.edge_rel_start[eid];
        const len = self.edge_rel_len[eid];
        return self.edge_rels.items[start .. start + len];
    }

    fn setInt(self: *Context, v: Value, next: IntFact) Allocator.Error!void {
        if (next.empty) {
            self.dead += 1;
            return;
        }
        const cur = self.ints[v];
        if (cur.u_lo == next.u_lo and cur.u_hi == next.u_hi and cur.s_lo == next.s_lo and cur.s_hi == next.s_hi and cur.bits.zero == next.bits.zero and cur.bits.one == next.bits.one and cur.empty == next.empty) return;
        try self.int_undo.append(self.a, .{ .v = v, .prev = cur });
        self.ints[v] = next;
    }

    fn setPtr(self: *Context, v: Value, next: PtrFact) Allocator.Error!void {
        const cur = self.ptrs[v];
        if (cur.non_null == next.non_null and cur.align_log2 == next.align_log2 and ((cur.mem == null and next.mem == null) or (cur.mem != null and next.mem != null and cur.mem.?.eql(next.mem.?)))) return;
        try self.ptr_undo.append(self.a, .{ .v = v, .prev = cur });
        self.ptrs[v] = next;
    }

    fn refineRelInts(self: *Context, lhs: Value, rhs: Value, cond: IntCond) Allocator.Error!void {
        if (self.dead != 0) return;
        const t = self.f.ty(lhs);
        if (!t.isInt() or self.f.ty(rhs) != t) return;
        const fa = self.ints[lhs];
        const fb = self.ints[rhs];
        const ra = IntFact.refineIcmp(t, cond, fa, fb);
        const rb = IntFact.refineIcmp(t, cond.swapped(), fb, fa);
        try self.setInt(lhs, ra);
        if (self.dead != 0) return;
        try self.setInt(rhs, rb);
    }

    pub fn addRel(self: *Context, lhs: Value, rhs: Value, cond: IntCond) Allocator.Error!void {
        if (self.dead != 0) return;
        if (evalRelations(self.rels.items, cond, lhs, rhs)) |known| {
            if (!known) self.dead += 1;
            return;
        }
        var eff = cond;
        switch (cond) {
            .ne => {
                if (evalRelations(self.rels.items, .ule, lhs, rhs) == true) {
                    eff = .ult;
                } else if (evalRelations(self.rels.items, .uge, lhs, rhs) == true) {
                    eff = .ugt;
                } else if (evalRelations(self.rels.items, .sle, lhs, rhs) == true) {
                    eff = .slt;
                } else if (evalRelations(self.rels.items, .sge, lhs, rhs) == true) {
                    eff = .sgt;
                }
            },
            .ule => {
                if (evalRelations(self.rels.items, .uge, lhs, rhs) == true) {
                    eff = .eq;
                } else if (evalRelations(self.rels.items, .ne, lhs, rhs) == true) {
                    eff = .ult;
                }
            },
            .uge => {
                if (evalRelations(self.rels.items, .ule, lhs, rhs) == true) {
                    eff = .eq;
                } else if (evalRelations(self.rels.items, .ne, lhs, rhs) == true) {
                    eff = .ugt;
                }
            },
            .sle => {
                if (evalRelations(self.rels.items, .sge, lhs, rhs) == true) {
                    eff = .eq;
                } else if (evalRelations(self.rels.items, .ne, lhs, rhs) == true) {
                    eff = .slt;
                }
            },
            .sge => {
                if (evalRelations(self.rels.items, .sle, lhs, rhs) == true) {
                    eff = .eq;
                } else if (evalRelations(self.rels.items, .ne, lhs, rhs) == true) {
                    eff = .sgt;
                }
            },
            else => {},
        }
        if (eff != cond) {
            if (evalRelations(self.rels.items, eff, lhs, rhs)) |known| {
                if (!known) {
                    self.dead += 1;
                    return;
                }
            }
        }
        try self.rels.append(self.a, Relation.init(lhs, rhs, eff));
        if (eff == .ne) return;
        try self.refineRelInts(lhs, rhs, eff);
        if (self.dead != 0) return;
        if (cond == .ne and (eff == .ult or eff == .ugt)) {
            if (evalRelations(self.rels.items, .sle, lhs, rhs) == true) {
                try self.rels.append(self.a, Relation.init(lhs, rhs, .slt));
                try self.refineRelInts(lhs, rhs, .slt);
            } else if (evalRelations(self.rels.items, .sge, lhs, rhs) == true) {
                try self.rels.append(self.a, Relation.init(lhs, rhs, .sgt));
                try self.refineRelInts(lhs, rhs, .sgt);
            }
        }
    }

    fn isNeq(self: *const Context, v: Value, k: u64) bool {
        for (self.neqs.items) |e| {
            if (e.v == v and e.k == k) return true;
        }
        return false;
    }

    fn addNeq(self: *Context, v: Value, k: u64) Allocator.Error!void {
        if (self.dead != 0) return;
        if (self.ints[v].isConstant()) |c| {
            if (c == k) self.dead += 1;
            return;
        }
        if (self.isNeq(v, k)) return;
        try self.neqs.append(self.a, .{ .v = v, .k = k });
    }

    fn canonicalAddr(self: *const Context, addr: Value) struct { base: Value, is_slot: bool, offset: u64 } {
        const f = self.f;
        var cur = addr;
        var off: u64 = 0;
        var steps: u8 = 0;
        while (steps < 8 and f.op(cur) == .ptr_add) : (steps += 1) {
            const k = self.ints[f.b(cur)].isConstant() orelse break;
            off +%= k;
            cur = f.a(cur);
        }
        if (f.op(cur) == .slot_addr) return .{ .base = f.a(cur), .is_slot = true, .offset = off };
        return .{ .base = cur, .is_slot = false, .offset = off };
    }

    pub fn isConstVal(self: *const Context, v: Value, t: Type) ?u64 {
        if (self.f.ty(v) != t) return null;
        if (self.ints[v].isConstant()) |c| return c;
        if (self.f.op(v) == .iconst) return self.f.iconstValue(v) & t.mask();
        return null;
    }

    pub fn resolveHeaderAlias(self: *const Context, v: Value) Value {
        var cur = v;
        var depth: u8 = 0;
        while (depth < 8 and self.f.op(cur) == .param) : (depth += 1) {
            const blk = self.home[cur];
            if (blk == 0 or self.incoming[blk] != 1) break;
            const e = self.preds[self.pred_start[blk]];
            const idx = cur - self.f.blocks[blk].first;
            cur = self.f.succ(self.f.terminator(e.from), e.k).args[idx];
        }
        return cur;
    }

    fn relsProveConstBound(self: *const Context, rels: []const Relation, k: u64, t: Type, cond: IntCond, b: Value) bool {
        for (rels) |r| {
            if (r.rhs == b and self.isConstVal(r.lhs, t) == k) {
                if (impliesCond(r.cond, cond) == true) return true;
            } else if (r.lhs == b and self.isConstVal(r.rhs, t) == k) {
                if (impliesCond(r.cond.swapped(), cond) == true) return true;
            }
            if (cond == .ult and k == 0) {
                if (r.rhs == b and self.f.ty(r.lhs) == t) {
                    if (impliesCond(r.cond, .ult) == true) return true;
                    if (self.isConstVal(r.lhs, t) == 0 and impliesCond(r.cond, .ne) == true) return true;
                } else if (r.lhs == b and self.f.ty(r.rhs) == t) {
                    if (impliesCond(r.cond.swapped(), .ult) == true) return true;
                    if (self.isConstVal(r.rhs, t) == 0 and impliesCond(r.cond.swapped(), .ne) == true) return true;
                }
            }
        }
        return false;
    }

    fn condProvesBound(self: *const Context, c: Value, taken: bool, arg: Value, arg_f: IntFact, cond: IntCond, b: Value, t: Type, depth: u8) bool {
        if (depth == 0) return false;
        const f = self.f;
        switch (f.op(c)) {
            .@"and" => if (taken) {
                return self.condProvesBound(f.a(c), true, arg, arg_f, cond, b, t, depth - 1) or
                    self.condProvesBound(f.b(c), true, arg, arg_f, cond, b, t, depth - 1);
            } else return false,
            .@"or" => if (!taken) {
                return self.condProvesBound(f.a(c), false, arg, arg_f, cond, b, t, depth - 1) or
                    self.condProvesBound(f.b(c), false, arg, arg_f, cond, b, t, depth - 1);
            } else return false,
            .xor => {
                if (self.isConstVal(f.b(c), .i1)) |k| {
                    return self.condProvesBound(f.a(c), if (k != 0) !taken else taken, arg, arg_f, cond, b, t, depth - 1);
                } else if (self.isConstVal(f.a(c), .i1)) |k| {
                    return self.condProvesBound(f.b(c), if (k != 0) !taken else taken, arg, arg_f, cond, b, t, depth - 1);
                }
                return false;
            },
            .icmp => {
                var ic = f.intCond(c);
                if (!taken) ic = ic.inverted();
                const ca = self.resolveHeaderAlias(f.a(c));
                const cb = self.resolveHeaderAlias(f.b(c));
                if (f.ty(ca) != t) return false;
                if (ca == arg and cb == b) {
                    if (impliesCond(ic, cond) == true) return true;
                } else if (cb == arg and ca == b) {
                    if (impliesCond(ic.swapped(), cond) == true) return true;
                }
                if (arg_f.isConstant()) |k| {
                    if (cb == b and self.isConstVal(ca, t) == k and impliesCond(ic, cond) == true) return true;
                    if (ca == b and self.isConstVal(cb, t) == k and impliesCond(ic.swapped(), cond) == true) return true;
                    if (cond == .ult and k == 0) {
                        if (cb == b and impliesCond(ic, .ult) == true) return true;
                        if (ca == b and impliesCond(ic.swapped(), .ult) == true) return true;
                        if (cb == b and self.isConstVal(ca, t) == 0 and impliesCond(ic, .ne) == true) return true;
                        if (ca == b and self.isConstVal(cb, t) == 0 and impliesCond(ic.swapped(), .ne) == true) return true;
                    }
                }
                return false;
            },
            else => return false,
        }
    }

    pub fn edgeProvesBound(self: *const Context, eid: u32, e: Pred, raw_arg: Value, arg_f: IntFact, cond: IntCond, b: Value, bf: IntFact, t: Type) bool {
        if (IntFact.evalIcmp(t, cond, arg_f, bf) == true) return true;
        const arg = self.resolveHeaderAlias(raw_arg);
        if (evalRelations(self.rels.items, cond, raw_arg, b) == true) return true;
        if (arg != raw_arg and evalRelations(self.rels.items, cond, arg, b) == true) return true;
        if (arg_f.isConstant()) |k| {
            if (self.relsProveConstBound(self.rels.items, k, t, cond, b)) return true;
        }
        if (self.edge_recorded[eid]) {
            const erels = self.edgeRels(eid);
            if (evalRelations(erels, cond, raw_arg, b) == true) return true;
            if (arg != raw_arg and evalRelations(erels, cond, arg, b) == true) return true;
            if (arg_f.isConstant()) |k| {
                if (self.relsProveConstBound(erels, k, t, cond, b)) return true;
            }
            if (cond == .ult and arg_f.u_hi == 0) {
                if (evalRelations(erels, .ne, raw_arg, b) == true) return true;
                if (arg != raw_arg and evalRelations(erels, .ne, arg, b) == true) return true;
            }
        }
        const term = self.f.terminator(e.from);
        if (self.f.op(term) == .cond_br and self.f.succ(term, 0).block != self.f.succ(term, 1).block) {
            if (self.condProvesBound(self.f.a(term), e.k == 0, arg, arg_f, cond, b, t, 3)) return true;
        }
        if (cond == .ult and arg_f.u_hi == 0) {
            if (evalRelations(self.rels.items, .ne, raw_arg, b) == true) return true;
            if (arg != raw_arg and evalRelations(self.rels.items, .ne, arg, b) == true) return true;
            if (self.isNeq(b, 0)) return true;
        }
        return false;
    }

    fn hasStrictBound(self: *const Context, x: Value, t: Type, want: IntCond) bool {
        for (self.rels.items) |r| {
            if (r.lhs == x and r.rhs != x and self.f.ty(r.rhs) == t) {
                if (impliesCond(r.cond, want) == true) return true;
            } else if (r.rhs == x and r.lhs != x and self.f.ty(r.lhs) == t) {
                if (impliesCond(r.cond.swapped(), want) == true) return true;
            }
        }
        for (self.rels.items) |r| {
            const other = if (r.lhs == x) r.rhs else if (r.rhs == x) r.lhs else continue;
            if (other == x or self.f.ty(other) != t) continue;
            for (self.rels.items) |r2| {
                const end = if (r2.lhs == other) r2.rhs else if (r2.rhs == other) r2.lhs else continue;
                if (end == x or self.f.ty(end) != t) continue;
                if (evalRelations(self.rels.items, want, x, end) == true) return true;
            }
        }
        return false;
    }

    fn assertCond(self: *Context, c: Value, taken: bool, depth: u8) Allocator.Error!void {
        if (self.dead != 0 or depth == 0) return;
        const f = self.f;
        if (f.ty(c) != .i1) return;
        const want = IntFact.constant(.i1, @intFromBool(taken));
        try self.setInt(c, IntFact.meet(.i1, self.ints[c], want));
        if (self.dead != 0) return;
        const o = f.op(c);
        switch (o) {
            .icmp => {
                var cond = f.intCond(c);
                if (!taken) cond = cond.inverted();
                const a = f.a(c);
                const b = f.b(c);
                const t = f.ty(a);
                if (t == .ptr) {
                    try self.addRel(a, b, cond);
                    return;
                }
                if (!t.isInt()) return;
                const fa = self.ints[a];
                const fb = self.ints[b];
                const ra = IntFact.refineIcmp(t, cond, fa, fb);
                const rb = IntFact.refineIcmp(t, cond.swapped(), fb, fa);
                try self.setInt(a, ra);
                if (self.dead != 0) return;
                try self.setInt(b, rb);
                if (self.dead != 0) return;
                try self.addRel(a, b, cond);
                if (self.dead != 0) return;
                if (cond == .ne) {
                    if (fb.isConstant()) |k| try self.addNeq(a, k);
                    if (fa.isConstant()) |k| try self.addNeq(b, k);
                    if (self.dead != 0) return;
                }
                try self.propagateIntRefinement(a, self.ints[a], depth - 1);
                if (self.dead != 0) return;
                try self.propagateIntRefinement(b, self.ints[b], depth - 1);
            },
            .@"and" => if (taken) {
                try self.assertCond(f.a(c), true, depth - 1);
                try self.assertCond(f.b(c), true, depth - 1);
            },
            .@"or" => if (!taken) {
                try self.assertCond(f.a(c), false, depth - 1);
                try self.assertCond(f.b(c), false, depth - 1);
            },
            .xor => {
                if (self.ints[f.b(c)].isConstant()) |k| {
                    try self.assertCond(f.a(c), if (k != 0) !taken else taken, depth - 1);
                } else if (self.ints[f.a(c)].isConstant()) |k| {
                    try self.assertCond(f.b(c), if (k != 0) !taken else taken, depth - 1);
                }
            },
            .usubo => if (!taken) {
                const a = f.a(c);
                const b = f.b(c);
                const t = f.ty(a);
                if (t.isInt()) {
                    const fa = self.ints[a];
                    const fb = self.ints[b];
                    try self.setInt(a, IntFact.refineIcmp(t, .uge, fa, fb));
                    if (self.dead != 0) return;
                    try self.setInt(b, IntFact.refineIcmp(t, .ule, fb, fa));
                    if (self.dead != 0) return;
                    try self.addRel(b, a, .ule);
                    if (self.dead != 0) return;
                    try self.propagateIntRefinement(a, self.ints[a], depth - 1);
                    if (self.dead != 0) return;
                    try self.propagateIntRefinement(b, self.ints[b], depth - 1);
                    if (self.dead != 0) return;
                    const hb = f.blocks[self.home[c]];
                    for (hb.first + hb.params..hb.terminator()) |idx| {
                        const v: Value = @intCast(idx);
                        if (f.op(v) == .sub and f.a(v) == a and f.b(v) == b) {
                            const derived = IntFact.deriveBinary(.sub, t, self.ints[a], self.ints[b]);
                            try self.setInt(v, IntFact.meet(t, self.ints[v], derived));
                            if (self.dead != 0) return;
                            try self.addRel(v, a, if (self.ints[b].u_lo >= 1) .ult else .ule);
                            if (self.dead != 0) return;
                        }
                    }
                } else {
                    try self.addRel(b, a, .ule);
                }
            },
            .uaddo => if (!taken) {
                const a = f.a(c);
                const b = f.b(c);
                const t = f.ty(a);
                const m = t.mask();
                const fa = self.ints[a];
                const fb = self.ints[b];
                try self.setInt(a, IntFact.meet(t, fa, IntFact.fromUnsigned(t, 0, m - fb.u_lo)));
                if (self.dead != 0) return;
                try self.setInt(b, IntFact.meet(t, fb, IntFact.fromUnsigned(t, 0, m - fa.u_lo)));
                if (self.dead != 0) return;
                try self.propagateIntRefinement(a, self.ints[a], depth - 1);
                if (self.dead != 0) return;
                try self.propagateIntRefinement(b, self.ints[b], depth - 1);
                if (self.dead != 0) return;
                const hb = f.blocks[self.home[c]];
                for (hb.first + hb.params..hb.terminator()) |idx| {
                    const v: Value = @intCast(idx);
                    if (f.op(v) == .add and ((f.a(v) == a and f.b(v) == b) or (f.a(v) == b and f.b(v) == a))) {
                        const derived = IntFact.deriveBinary(.add, t, self.ints[a], self.ints[b]);
                        try self.setInt(v, IntFact.meet(t, self.ints[v], derived));
                        if (self.dead != 0) return;
                        try self.addRel(a, v, if (self.ints[b].u_lo >= 1) .ult else .ule);
                        if (self.dead != 0) return;
                        try self.addRel(b, v, if (self.ints[a].u_lo >= 1) .ult else .ule);
                        if (self.dead != 0) return;
                    }
                }
            },
            .saddo => if (!taken) {
                const a = f.a(c);
                const b = f.b(c);
                const t = f.ty(a);
                const smin = signedMin(t);
                const smax = signedMaxSigned(t);
                const fa = self.ints[a];
                const fb = self.ints[b];
                if (fb.s_lo > 0) {
                    try self.setInt(a, IntFact.meet(t, fa, IntFact.fromSigned(t, smin, smax - fb.s_lo)));
                } else if (fb.s_hi < 0) {
                    try self.setInt(a, IntFact.meet(t, fa, IntFact.fromSigned(t, smin - fb.s_hi, smax)));
                }
            },
            .ssubo => if (!taken) {
                const a = f.a(c);
                const b = f.b(c);
                const t = f.ty(a);
                const smin = signedMin(t);
                const smax = signedMaxSigned(t);
                const fa = self.ints[a];
                const fb = self.ints[b];
                if (fb.s_lo > 0) {
                    try self.setInt(a, IntFact.meet(t, fa, IntFact.fromSigned(t, smin + fb.s_lo, smax)));
                } else if (fb.s_hi < 0) {
                    try self.setInt(a, IntFact.meet(t, fa, IntFact.fromSigned(t, smin, smax + fb.s_hi)));
                }
            },
            else => {},
        }
    }

    fn propagatePtrAlignment(self: *Context, p: Value, al: u8, depth: u8) Allocator.Error!void {
        if (self.dead != 0 or depth == 0 or al == 0) return;
        const f = self.f;
        if (f.op(p) == .ptr_add) {
            const base = f.a(p);
            const off = f.b(p);
            const off_tz = loops.instTrailingZeros(self, off, 4);
            const back_al = @min(al, off_tz);
            if (back_al > self.ptrs[base].align_log2) {
                var bf = self.ptrs[base];
                bf.align_log2 = back_al;
                try self.setPtr(base, bf);
                try self.propagatePtrAlignment(base, back_al, depth - 1);
            }
        }
    }

    fn learnPtrAccess(self: *Context, addr: Value, align_log2: u8) Allocator.Error!void {
        if (self.dead != 0) return;
        if (self.f.ty(addr) != .ptr) return;
        var pf = self.ptrs[addr];
        pf.non_null = true;
        pf.align_log2 = @max(pf.align_log2, align_log2);
        try self.setPtr(addr, pf);
        try self.propagatePtrAlignment(addr, pf.align_log2, 4);
    }

    fn propagateIntRefinement(self: *Context, v: Value, refined: IntFact, depth: u8) Allocator.Error!void {
        if (self.dead != 0 or depth == 0) return;
        const f = self.f;
        switch (f.op(v)) {
            .ptr_to_int => {
                const p = f.a(v);
                var pf = self.ptrs[p];
                if (refined.isNonZero()) pf.non_null = true;
                pf.align_log2 = @max(pf.align_log2, refined.bits.trailingZeros(.i64));
                try self.setPtr(p, pf);
                try self.propagatePtrAlignment(p, pf.align_log2, depth - 1);
            },
            .zext => {
                const x = f.a(v);
                const xt = f.ty(x);
                const xm = xt.mask();
                if (refined.u_lo <= xm) {
                    const sub = IntFact.fromUnsigned(xt, refined.u_lo, @min(refined.u_hi, xm));
                    const bits_sub = IntFact.fromBits(xt, Bits.truncBits(xt, refined.bits));
                    try self.setInt(x, IntFact.meet(xt, self.ints[x], IntFact.meet(xt, sub, bits_sub)));
                    if (self.dead == 0) try self.propagateIntRefinement(x, self.ints[x], depth - 1);
                } else {
                    self.dead += 1;
                }
            },
            .sext => {
                const x = f.a(v);
                const xt = f.ty(x);
                const lo = @max(refined.s_lo, signedMin(xt));
                const hi = @min(refined.s_hi, signedMaxSigned(xt));
                if (lo <= hi) {
                    try self.setInt(x, IntFact.meet(xt, self.ints[x], IntFact.fromSigned(xt, lo, hi)));
                } else {
                    self.dead += 1;
                }
            },
            .@"and" => {
                if (refined.isConstant()) |c| {
                    if (c == 0) {
                        const t = f.ty(v);
                        if (self.ints[f.b(v)].isConstant()) |mask| {
                            const x = f.a(v);
                            const next = IntFact.meet(t, self.ints[x], IntFact.fromBits(t, .{ .zero = mask & t.mask(), .one = 0 }));
                            try self.setInt(x, next);
                            if (self.dead == 0) try self.propagateIntRefinement(x, self.ints[x], depth - 1);
                        } else if (self.ints[f.a(v)].isConstant()) |mask| {
                            const x = f.b(v);
                            const next = IntFact.meet(t, self.ints[x], IntFact.fromBits(t, .{ .zero = mask & t.mask(), .one = 0 }));
                            try self.setInt(x, next);
                            if (self.dead == 0) try self.propagateIntRefinement(x, self.ints[x], depth - 1);
                        }
                    }
                }
            },
            else => {},
        }
    }

    pub fn dominatesStrictly(self: *const Context, a: BlockId, b: BlockId) bool {
        return a != b and self.tree.dominates(a, b);
    }

    fn evalDisjointPtrDist(self: *const Context, dist: Value, limit: Value) ?bool {
        const f = self.f;
        const m = self.m;
        if (f.op(dist) != .select) return null;
        const vs = f.operandList(dist);
        const cond_v = vs[0];
        const t_val = vs[1];
        const f_val = vs[2];
        if (f.op(cond_v) != .icmp or f.op(t_val) != .sub or f.op(f_val) != .sub) return null;
        const d_int = f.a(t_val);
        const s_int = f.b(t_val);
        if (f.a(f_val) != s_int or f.b(f_val) != d_int) return null;
        const c = f.intCond(cond_v);
        const matches_cond = ((c == .uge or c == .ugt) and f.a(cond_v) == d_int and f.b(cond_v) == s_int) or
            ((c == .ule or c == .ult) and f.a(cond_v) == s_int and f.b(cond_v) == d_int);
        if (!matches_cond) return null;
        if (f.op(d_int) != .ptr_to_int or f.op(s_int) != .ptr_to_int) return null;
        const pm = self.ptrs[f.a(d_int)].mem orelse return null;
        const qm = self.ptrs[f.a(s_int)].mem orelse return null;
        const len_hi: u128 = self.ints[limit].u_hi;
        if (pm.object == qm.object and pm.id == qm.id) {
            const ext = extent(m, f, pm);
            if (@as(u128, pm.hi) <= ext and @as(u128, qm.hi) <= ext) {
                if (@as(u128, pm.hi) + len_hi <= qm.lo or @as(u128, qm.hi) + len_hi <= pm.lo) return false;
            }
            return null;
        }
        const disjoint_objects = switch (pm.object) {
            .slot => true,
            .data => switch (qm.object) {
                .slot => true,
                .data => blk: {
                    const ps = m.symbols.items[pm.id];
                    const qs = m.symbols.items[qm.id];
                    break :blk ps.def != none and qs.def != none and (m.data.items[ps.def].writable or m.data.items[qs.def].writable);
                },
                .param => false,
            },
            .param => qm.object == .slot,
        };
        if (!disjoint_objects) return null;
        if (@as(u128, pm.hi) + len_hi <= extent(m, f, pm) and @as(u128, qm.hi) + len_hi <= extent(m, f, qm)) return false;
        return null;
    }

    fn currentIntFact(self: *const Context, v: Value) IntFact {
        var r = self.ints[v];
        if (self.f.op(v) == .ptr_to_int) {
            const pf = self.ptrs[self.f.a(v)];
            if (pf.non_null or pf.align_log2 > 0) {
                var p_int = IntFact.top(.i64);
                if (pf.non_null) p_int.u_lo = 1;
                if (pf.align_log2 > 0) {
                    const shift = @min(pf.align_log2, 63);
                    p_int.bits.zero = (@as(u64, 1) << @intCast(shift)) - 1;
                }
                p_int.tighten(.i64);
                r = IntFact.meet(.i64, r, p_int);
            }
        }
        return r;
    }

    fn visitInst(self: *Context, i: Value) Allocator.Error!void {
        const f = self.f;
        const m = self.m;
        const o = f.op(i);
        const t = f.ty(i);
        if (!o.isCore()) {
            if (m.intrinsicInfo(o)) |d| {
                if (d.effect == .writes) self.epoch += 1;
            }
            return;
        }
        if (o.effect() == .writes) {
            if (o == .store) {
                const fl = f.memFlags(i);
                try self.learnPtrAccess(f.b(i), fl.align_log2);
                if (fl.ordering == .plain and !fl.@"volatile") {
                    if (self.localSlot(f.b(i))) |s| {
                        try self.bumpSlotEpoch(s);
                        return;
                    }
                }
            } else if (o == .mem_copy or o == .mem_set) {
                const fl = f.memFlags(i);
                if (fl.ordering == .plain and !fl.@"volatile") {
                    if (self.localSlot(f.operandList(i)[0])) |s| {
                        try self.bumpSlotEpoch(s);
                        return;
                    }
                }
            }
            self.epoch += 1;
            return;
        }
        if (t.isVector()) return;
        switch (o) {
            .iconst => if (t.isInt()) {
                self.ints[i] = IntFact.constant(t, f.iconstValue(i));
            },
            .add, .sub, .mul, .shl, .lshr, .ashr, .@"and", .@"or", .xor, .udiv, .urem, .sdiv, .srem => {
                const x = self.currentIntFact(f.a(i));
                const y = self.currentIntFact(f.b(i));
                if (self.record_rewrites and self.dead == 0 and op_mod.guardable(o) and !f.isGuarded(i)) {
                    const y_nz = y.isNonZero() or self.isNeq(f.b(i), 0);
                    const safe = if (IntFact.canGuardDiv(o, t, x, y)) true else y_nz and switch (o) {
                        .udiv, .urem => true,
                        .sdiv, .srem => x.s_lo > signedMin(t) or self.isNeq(f.a(i), signedToBits(signedMin(t), t)) or self.isNeq(f.b(i), t.mask()) or y.s_lo > -1 or y.s_hi < -1 or (y.bits.zero & t.mask()) != 0,
                        else => false,
                    };
                    if (safe) {
                        self.rewrites[i] = .guard_div;
                        self.report.guarded_div += 1;
                    }
                }
                self.ints[i] = IntFact.deriveBinary(o, t, x, y);
                if (o == .add) {
                    if (IntFact.evalOverflow(.uaddo, t, x, y) == false) {
                        try self.addRel(f.a(i), i, if (y.u_lo >= 1) .ult else .ule);
                        try self.addRel(f.b(i), i, if (x.u_lo >= 1) .ult else .ule);
                    }
                    const orig_opt: ?Value = if (y.isConstant() == 1) f.a(i) else if (x.isConstant() == 1) f.b(i) else null;
                    if (orig_opt) |orig| {
                        const rel_len = self.rels.items.len;
                        var derived_cnt: u8 = 0;
                        var ridx: usize = 0;
                        while (ridx < rel_len and derived_cnt < 4 and self.dead == 0) : (ridx += 1) {
                            const r = self.rels.items[ridx];
                            if (r.cond == .ult and r.lhs == orig and f.ty(r.rhs) == t) {
                                try self.addRel(i, r.rhs, .ule);
                                derived_cnt += 1;
                            } else if (r.cond == .ugt and r.rhs == orig and f.ty(r.lhs) == t) {
                                try self.addRel(i, r.lhs, .ule);
                                derived_cnt += 1;
                            } else if (r.cond == .slt and r.lhs == orig and f.ty(r.rhs) == t) {
                                try self.addRel(i, r.rhs, .sle);
                                derived_cnt += 1;
                            } else if (r.cond == .sgt and r.rhs == orig and f.ty(r.lhs) == t) {
                                try self.addRel(i, r.lhs, .sle);
                                derived_cnt += 1;
                            }
                        }
                    }
                } else if (o == .sub) {
                    if (IntFact.evalOverflow(.usubo, t, x, y) == false or evalRelations(self.rels.items, .uge, f.a(i), f.b(i)) == true) {
                        try self.addRel(i, f.a(i), if (y.u_lo >= 1) .ult else .ule);
                    }
                    if (y.isConstant() == 1) {
                        const orig = f.a(i);
                        const rel_len = self.rels.items.len;
                        var derived_cnt: u8 = 0;
                        var ridx: usize = 0;
                        while (ridx < rel_len and derived_cnt < 4 and self.dead == 0) : (ridx += 1) {
                            const r = self.rels.items[ridx];
                            if (r.cond == .ult and r.rhs == orig and f.ty(r.lhs) == t) {
                                try self.addRel(r.lhs, i, .ule);
                                derived_cnt += 1;
                            } else if (r.cond == .ugt and r.lhs == orig and f.ty(r.rhs) == t) {
                                try self.addRel(r.rhs, i, .ule);
                                derived_cnt += 1;
                            } else if (r.cond == .slt and r.rhs == orig and f.ty(r.lhs) == t) {
                                try self.addRel(r.lhs, i, .sle);
                                derived_cnt += 1;
                            } else if (r.cond == .sgt and r.lhs == orig and f.ty(r.rhs) == t) {
                                try self.addRel(r.rhs, i, .sle);
                                derived_cnt += 1;
                            }
                        }
                    }
                }
            },
            .clz, .ctz, .popcnt => {
                self.ints[i] = IntFact.deriveUnary(o, t, self.ints[f.a(i)]);
            },
            .zext, .sext, .trunc => {
                const from = f.ty(f.a(i));
                if (from.isInt() and t.isInt()) {
                    self.ints[i] = IntFact.deriveConvert(o, from, t, self.ints[f.a(i)]);
                }
            },
            .ptr_to_int => {
                const pf = self.ptrs[f.a(i)];
                var r = IntFact.top(.i64);
                if (pf.non_null) r.u_lo = 1;
                if (pf.align_log2 > 0) {
                    const shift = @min(pf.align_log2, 63);
                    r.bits.zero = (@as(u64, 1) << @intCast(shift)) - 1;
                }
                r.tighten(.i64);
                self.ints[i] = r;
            },
            .int_to_ptr => {
                const iv = self.currentIntFact(f.a(i));
                self.ptrs[i] = .{
                    .mem = null,
                    .non_null = iv.isNonZero(),
                    .align_log2 = iv.bits.trailingZeros(.i64),
                };
            },
            .slot_addr => {
                const s = f.slots[f.a(i)];
                self.ptrs[i] = .{
                    .mem = .mem(.slot, f.a(i), 0, 0),
                    .non_null = true,
                    .align_log2 = s.align_log2,
                };
            },
            .symbol_addr => {
                const sym = m.symbols.items[f.a(i)];
                const defined = sym.def != none;
                const align_log2: u8 = if (sym.kind == .data and defined) m.data.items[sym.def].align_log2 else 0;
                self.ptrs[i] = .{
                    .mem = if (dataObject(m, f.a(i))) .mem(.data, f.a(i), 0, 0) else null,
                    .non_null = defined,
                    .align_log2 = align_log2,
                };
            },
            .ptr_add => {
                const p = self.ptrs[f.a(i)];
                const off = self.ints[f.b(i)];
                var out_mem: ?Fact = null;
                if (p.mem) |pm| {
                    const lo = @as(u128, pm.lo) + off.u_lo;
                    const hi = @as(u128, pm.hi) + off.u_hi;
                    if (hi <= std.math.maxInt(u64)) out_mem = .mem(pm.object, pm.id, @intCast(lo), @intCast(hi));
                }
                const off_tz = off.bits.trailingZeros(.i64);
                const non_null = p.non_null and (off.isConstant() == 0 or (out_mem != null and @as(u128, out_mem.?.hi) <= extent(m, f, out_mem.?)));
                self.ptrs[i] = .{
                    .mem = out_mem,
                    .non_null = non_null,
                    .align_log2 = @min(p.align_log2, off_tz),
                };
            },
            .load => {
                const flags = f.memFlags(i);
                try self.learnPtrAccess(f.a(i), flags.align_log2);
                const plain = flags.ordering == .plain and !flags.@"volatile";
                if (plain) {
                    const addr = self.canonicalAddr(f.a(i));
                    const load_slot = self.localSlot(f.a(i));
                    const cur_epoch = if (load_slot) |s| self.slot_epochs[s] else self.epoch;
                    const mem_ty = f.memoryType(i);
                    var found: ?Value = null;
                    var idx = self.loads.items.len;
                    while (idx > 0) {
                        idx -= 1;
                        const e = self.loads.items[idx];
                        if (e.slot != load_slot) continue;
                        if (e.epoch != cur_epoch) break;
                        if (e.base_is_slot == addr.is_slot and (e.base == addr.base or (!addr.is_slot and evalRelations(self.rels.items, .eq, e.base, addr.base) == true)) and e.offset == addr.offset and e.ty == t and e.mem_ty == mem_ty and e.sign == flags.sign) {
                            found = e.value;
                            break;
                        }
                    }
                    if (found) |prev| {
                        if (t.isInt()) {
                            self.ints[i] = self.ints[prev];
                            try self.addRel(i, prev, .eq);
                        } else if (t == .ptr) {
                            self.ptrs[i] = self.ptrs[prev];
                            try self.addRel(i, prev, .eq);
                        }
                    } else {
                        if (mem_ty != t and mem_ty.isInt() and t.isInt()) {
                            if (flags.sign) {
                                self.ints[i] = IntFact.fromSigned(t, signedMin(mem_ty), signedMaxSigned(mem_ty));
                            } else {
                                self.ints[i] = IntFact.fromUnsigned(t, 0, mem_ty.mask());
                            }
                        }
                        try self.loads.append(self.a, .{
                            .base = addr.base,
                            .base_is_slot = addr.is_slot,
                            .slot = load_slot,
                            .offset = addr.offset,
                            .ty = t,
                            .mem_ty = mem_ty,
                            .sign = flags.sign,
                            .epoch = cur_epoch,
                            .value = i,
                        });
                    }
                } else if (f.b(i) != 0 and t.isInt()) {
                    const mem_ty = f.memoryType(i);
                    if (mem_ty != t and mem_ty.isInt()) {
                        if (flags.sign) {
                            self.ints[i] = IntFact.fromSigned(t, signedMin(mem_ty), signedMaxSigned(mem_ty));
                        } else {
                            self.ints[i] = IntFact.fromUnsigned(t, 0, mem_ty.mask());
                        }
                    }
                }
            },
            .icmp => {
                const a = f.a(i);
                const b = f.b(i);
                const cond = f.intCond(i);
                const ot = f.ty(a);
                var result: ?bool = evalRelations(self.rels.items, cond, a, b);
                if (result == null and ot.isInt()) {
                    result = IntFact.evalIcmp(ot, cond, self.currentIntFact(a), self.currentIntFact(b));
                }
                if (result == null and ot.isInt() and (cond == .eq or cond == .ne)) {
                    if (self.ints[b].isConstant()) |k| {
                        if (self.isNeq(a, k)) result = cond == .ne;
                    } else if (self.ints[a].isConstant()) |k| {
                        if (self.isNeq(b, k)) result = cond == .ne;
                    }
                }
                if (result == null and ot.isInt()) {
                    result = self.evalStepIcmp(ot, cond, a, b);
                }
                if (result == null and ot.isInt()) {
                    result = self.evalZextIcmp(ot, cond, a, b);
                }
                if (result == null and ot.isInt()) {
                    if (cond == .ult) {
                        result = self.evalDisjointPtrDist(a, b);
                    } else if (cond == .ugt) {
                        result = self.evalDisjointPtrDist(b, a);
                    }
                }
                if (result) |v| {
                    self.ints[i] = IntFact.constant(.i1, @intFromBool(v));
                    if (self.record_rewrites and self.dead == 0) {
                        self.rewrites[i] = .{ .const_i1 = v };
                        self.report.folded_icmp += 1;
                    }
                }
            },
            .uaddo, .saddo, .usubo, .ssubo, .umulo, .smulo => {
                const a = f.a(i);
                const b = f.b(i);
                const ot = f.ty(a);
                var result = IntFact.evalOverflow(o, ot, self.ints[a], self.ints[b]);
                if (result == null) {
                    switch (o) {
                        .usubo => {
                            if (evalRelations(self.rels.items, .uge, a, b) == true) {
                                result = false;
                            } else if (evalRelations(self.rels.items, .ult, a, b) == true) {
                                result = true;
                            } else if (self.evalStepIcmp(ot, .uge, a, b)) |ok| {
                                result = !ok;
                            } else if (self.ints[b].isConstant() == 1 and self.hasStrictBound(a, ot, .ugt)) {
                                result = false;
                            }
                        },
                        .uaddo => {
                            if ((self.ints[b].isConstant() == 1 and self.hasStrictBound(a, ot, .ult)) or
                                (self.ints[a].isConstant() == 1 and self.hasStrictBound(b, ot, .ult)))
                            {
                                result = false;
                            }
                        },
                        .saddo => {
                            if ((self.ints[b].isConstant() == 1 and self.hasStrictBound(a, ot, .slt)) or
                                (self.ints[a].isConstant() == 1 and self.hasStrictBound(b, ot, .slt)))
                            {
                                result = false;
                            }
                        },
                        .ssubo => {
                            if (self.ints[b].isConstant() == 1 and self.hasStrictBound(a, ot, .sgt)) {
                                result = false;
                            }
                        },
                        else => {},
                    }
                }
                if (result) |v| {
                    self.ints[i] = IntFact.constant(.i1, @intFromBool(v));
                    if (self.record_rewrites and self.dead == 0) {
                        self.rewrites[i] = .{ .const_i1 = v };
                        self.report.folded_overflow += 1;
                    }
                }
            },
            .select => {
                const vs = f.operandList(i);
                const c = vs[0];
                const x = vs[1];
                const y = vs[2];
                if (t.isInt()) {
                    var rx = self.ints[x];
                    var ry = self.ints[y];
                    if (f.op(c) == .icmp and f.ty(f.a(c)).isInt()) {
                        const ct = f.ty(f.a(c));
                        const cond = f.intCond(c);
                        if (f.a(c) == x) rx = IntFact.refineIcmp(ct, cond, rx, self.ints[f.b(c)]) else if (f.b(c) == x) rx = IntFact.refineIcmp(ct, cond.swapped(), rx, self.ints[f.a(c)]);
                        const inv = cond.inverted();
                        if (f.a(c) == y) ry = IntFact.refineIcmp(ct, inv, ry, self.ints[f.b(c)]) else if (f.b(c) == y) ry = IntFact.refineIcmp(ct, inv.swapped(), ry, self.ints[f.a(c)]);
                    }
                    if (self.ints[c].isConstant()) |cv| {
                        self.ints[i] = if (cv != 0) rx else ry;
                    } else {
                        self.ints[i] = IntFact.join(t, rx, ry);
                    }
                } else if (t == .ptr) {
                    var rx = self.ptrs[x];
                    var ry = self.ptrs[y];
                    self.refinePtrFromCond(c, true, x, &rx);
                    self.refinePtrFromCond(c, false, y, &ry);
                    if (self.ints[c].isConstant()) |cv| {
                        self.ptrs[i] = if (cv != 0) rx else ry;
                    } else {
                        self.ptrs[i] = PtrFact.join(rx, ry);
                    }
                }
            },
            else => {},
        }
        if (t.isInt()) self.def_ints[i] = self.ints[i] else if (t == .ptr) self.def_ptrs[i] = self.ptrs[i];
    }

    fn refinePtrFromCond(self: *const Context, c: Value, taken: bool, p: Value, out: *PtrFact) void {
        const f = self.f;
        if (f.op(c) != .icmp) return;
        var cond = f.intCond(c);
        if (!taken) cond = cond.inverted();
        const a = f.a(c);
        const b = f.b(c);
        const ot = f.ty(a);
        if (!ot.isInt()) return;
        const lhs_and_k: ?struct { val: Value, k: u64, cond: IntCond } = if (self.ints[b].isConstant()) |k|
            .{ .val = a, .k = k, .cond = cond }
        else if (self.ints[a].isConstant()) |k|
            .{ .val = b, .k = k, .cond = cond.swapped() }
        else
            null;
        const lk = lhs_and_k orelse return;
        if (f.op(lk.val) == .ptr_to_int and f.a(lk.val) == p) {
            const r = IntFact.refineIcmp(ot, lk.cond, self.ints[lk.val], IntFact.constant(ot, lk.k));
            if (r.isNonZero()) out.non_null = true;
            out.align_log2 = @max(out.align_log2, r.bits.trailingZeros(.i64));
        } else if (f.op(lk.val) == .@"and" and lk.cond == .eq and lk.k == 0) {
            const x = f.a(lk.val);
            const y = f.b(lk.val);
            const mask_and_v: ?struct { val: Value, mask: u64 } = if (self.ints[y].isConstant()) |mask|
                .{ .val = x, .mask = mask }
            else if (self.ints[x].isConstant()) |mask|
                .{ .val = y, .mask = mask }
            else
                null;
            if (mask_and_v) |mv| {
                if (f.op(mv.val) == .ptr_to_int and f.a(mv.val) == p) {
                    const tz: u8 = @intCast(@min(@ctz(~(mv.mask & ot.mask())), 64));
                    out.align_log2 = @max(out.align_log2, tz);
                }
            }
        }
    }

    fn recordOutgoingEdges(self: *Context, blk: BlockId) Allocator.Error!void {
        const f = self.f;
        const term = f.terminator(blk);
        const sc = f.succCount(term);
        const out_start = self.out_edge_start[blk];
        for (0..sc) |k| {
            const edge = f.succ(term, @intCast(k));
            const to = edge.block;
            if (self.incoming[to] <= 1 or self.tree.dominates(to, blk)) continue;
            const eid = self.out_edge_ids[out_start + k];
            self.edge_recorded[eid] = true;
            if (self.dead != 0) {
                self.edge_dead[eid] = true;
                continue;
            }
            const int_mark = self.int_undo.items.len;
            const ptr_mark = self.ptr_undo.items.len;
            const rel_mark = self.rels.items.len;
            const neq_mark = self.neqs.items.len;
            const saved_dead = self.dead;
            defer {
                while (self.int_undo.items.len > int_mark) {
                    const u = self.int_undo.pop().?;
                    self.ints[u.v] = u.prev;
                }
                while (self.ptr_undo.items.len > ptr_mark) {
                    const u = self.ptr_undo.pop().?;
                    self.ptrs[u.v] = u.prev;
                }
                self.rels.shrinkRetainingCapacity(rel_mark);
                self.neqs.shrinkRetainingCapacity(neq_mark);
                self.dead = saved_dead;
            }
            switch (f.op(term)) {
                .cond_br => if (f.succ(term, 0).block != f.succ(term, 1).block) {
                    try self.assertCond(f.a(term), k == 0, 4);
                },
                .@"switch" => {
                    const sel = f.a(term);
                    const st = f.ty(sel);
                    if (k != 0) {
                        const cv = f.caseValue(term, @intCast(k - 1));
                        try self.setInt(sel, IntFact.meet(st, self.ints[sel], IntFact.constant(st, cv)));
                    } else {
                        for (1..sc) |case_k| {
                            const cv = f.caseValue(term, @intCast(case_k - 1));
                            try self.setInt(sel, IntFact.refineIcmp(st, .ne, self.ints[sel], IntFact.constant(st, cv)));
                            try self.addNeq(sel, cv);
                        }
                    }
                },
                else => {},
            }
            if (self.dead != 0) {
                self.edge_dead[eid] = true;
                continue;
            }
            const base_off = self.edge_arg_start[eid];
            for (edge.args, 0..) |arg, j| {
                if (f.ty(arg).isInt()) {
                    self.edge_ints[base_off + j] = self.ints[arg];
                } else if (f.ty(arg) == .ptr) {
                    self.edge_ptrs[base_off + j] = self.ptrs[arg];
                }
            }
            if (edge.args.len > 0 and self.rels.items.len > 0) {
                const cap = @min(self.rels.items.len, 64);
                const rstart: u32 = @intCast(self.edge_rels.items.len);
                try self.edge_rels.appendSlice(self.a, self.rels.items[self.rels.items.len - cap ..]);
                self.edge_rel_start[eid] = rstart;
                self.edge_rel_len[eid] = @intCast(cap);
            }
        }
    }

    fn evalStepIcmp(self: *const Context, ot: Type, cond: IntCond, a: Value, b: Value) ?bool {
        const f = self.f;
        const m = ot.mask();
        if (f.op(b) == .sub and self.ints[f.b(b)].isConstant() == 1) {
            const y = f.a(b);
            if (self.ints[y].u_lo >= 1) {
                if (cond == .ule) return evalRelations(self.rels.items, .ult, a, y);
                if (cond == .ugt) return evalRelations(self.rels.items, .uge, a, y);
            }
        }
        if (f.op(a) == .sub and self.ints[f.b(a)].isConstant() == 1) {
            const y = f.a(a);
            if (self.ints[y].u_lo >= 1) {
                if (cond == .uge) return evalRelations(self.rels.items, .ult, b, y);
                if (cond == .ult) return evalRelations(self.rels.items, .uge, b, y);
            }
        }
        if (f.op(a) == .add) {
            const x_opt: ?Value = if (self.ints[f.b(a)].isConstant() == 1) f.a(a) else if (self.ints[f.a(a)].isConstant() == 1) f.b(a) else null;
            if (x_opt) |x| {
                if (self.ints[x].u_hi < m) {
                    if (cond == .ule) return evalRelations(self.rels.items, .ult, x, b);
                    if (cond == .ugt) return evalRelations(self.rels.items, .uge, x, b);
                }
            }
        }
        if (f.op(b) == .add) {
            const x_opt: ?Value = if (self.ints[f.b(b)].isConstant() == 1) f.a(b) else if (self.ints[f.a(b)].isConstant() == 1) f.b(b) else null;
            if (x_opt) |x| {
                if (self.ints[x].u_hi < m) {
                    if (cond == .uge) return evalRelations(self.rels.items, .ult, x, a);
                    if (cond == .ult) return evalRelations(self.rels.items, .uge, x, a);
                }
            }
        }
        return null;
    }

    fn evalZextIcmp(self: *const Context, ot: Type, cond: IntCond, a: Value, b: Value) ?bool {
        const f = self.f;
        if (f.op(a) == .zext and f.op(b) == .zext) {
            const xa = f.a(a);
            const xb = f.a(b);
            if (f.ty(xa) == f.ty(xb) and f.ty(xa).isInt() and f.ty(xa).bits() < ot.bits()) {
                const narrow_cond: IntCond = switch (cond) {
                    .slt => .ult,
                    .sle => .ule,
                    .sgt => .ugt,
                    .sge => .uge,
                    else => cond,
                };
                if (evalRelations(self.rels.items, narrow_cond, xa, xb)) |v| return v;
            }
        }
        if (f.op(a) == .zext) {
            const xa = f.a(a);
            for (self.rels.items) |r| {
                if (r.lhs != a and f.op(r.lhs) == .zext and f.a(r.lhs) == xa and f.ty(r.lhs) == ot) {
                    if (evalRelations(self.rels.items, cond, r.lhs, b)) |v| return v;
                }
                if (r.rhs != a and f.op(r.rhs) == .zext and f.a(r.rhs) == xa and f.ty(r.rhs) == ot) {
                    if (evalRelations(self.rels.items, cond, r.rhs, b)) |v| return v;
                }
            }
        }
        if (f.op(b) == .zext) {
            const xb = f.a(b);
            for (self.rels.items) |r| {
                if (r.lhs != b and f.op(r.lhs) == .zext and f.a(r.lhs) == xb and f.ty(r.lhs) == ot) {
                    if (evalRelations(self.rels.items, cond, a, r.lhs)) |v| return v;
                }
                if (r.rhs != b and f.op(r.rhs) == .zext and f.a(r.rhs) == xb and f.ty(r.rhs) == ot) {
                    if (evalRelations(self.rels.items, cond, a, r.rhs)) |v| return v;
                }
            }
        }
        return null;
    }

    fn analyzeSwitch(self: *const Context, term: Value) BranchRewrite {
        const f = self.f;
        const sel = f.a(term);
        const st = f.ty(sel);
        if (!st.isInt()) return .keep;
        const sf = self.ints[sel];
        if (sf.empty) return .keep;
        const n = f.succCount(term);
        if (sf.isConstant()) |cv| {
            const masked = cv & st.mask();
            for (1..n) |k| {
                if ((f.caseValue(term, @intCast(k - 1)) & st.mask()) == masked) {
                    return .{ .switch_to_case = @intCast(k) };
                }
            }
            return .{ .switch_to_case = 0 };
        }
        if (n < 2) return .keep;
        if (sf.u_hi < sf.u_lo or sf.u_hi - sf.u_lo > 255) return .keep;

        var feasible_cases: u32 = 0;
        var last_case: u32 = 0;
        var v = sf.u_lo;
        while (true) {
            if ((v & sf.bits.zero) == 0 and (v & sf.bits.one) == sf.bits.one and !self.isNeq(sel, v)) {
                var matched: ?u32 = null;
                for (1..n) |k| {
                    if ((f.caseValue(term, @intCast(k - 1)) & st.mask()) == v) {
                        matched = @intCast(k);
                        break;
                    }
                }
                const k = matched orelse return .keep;
                if (k != last_case) {
                    feasible_cases += 1;
                    last_case = k;
                }
            }
            if (v == sf.u_hi) break;
            v += 1;
        }
        if (feasible_cases == 0) return .keep;
        if (feasible_cases == 1) return .{ .switch_to_case = last_case };
        return .{ .switch_drop_default = last_case };
    }

    fn visitBlock(self: *Context, rank: u32) Allocator.Error!void {
        const f = self.f;
        const m = self.m;
        const blk = self.tree.order[rank];
        const b = f.blocks[blk];

        const int_mark = self.int_undo.items.len;
        const ptr_mark = self.ptr_undo.items.len;
        const slot_epoch_mark = self.slot_epoch_undo.items.len;
        const rel_mark = self.rels.items.len;
        const neq_mark = self.neqs.items.len;
        const load_mark = self.loads.items.len;
        const saved_epoch = self.epoch;
        const saved_dead = self.dead;
        defer {
            while (self.int_undo.items.len > int_mark) {
                const u = self.int_undo.pop().?;
                self.ints[u.v] = u.prev;
            }
            while (self.ptr_undo.items.len > ptr_mark) {
                const u = self.ptr_undo.pop().?;
                self.ptrs[u.v] = u.prev;
            }
            while (self.slot_epoch_undo.items.len > slot_epoch_mark) {
                const u = self.slot_epoch_undo.pop().?;
                self.slot_epochs[u.slot] = u.prev;
            }
            self.rels.shrinkRetainingCapacity(rel_mark);
            self.neqs.shrinkRetainingCapacity(neq_mark);
            self.loads.shrinkRetainingCapacity(load_mark);
            self.epoch = saved_epoch;
            self.dead = saved_dead;
        }

        if (blk == 0) {
            for (b.first..b.first + b.params) |k| {
                const i: Value = @intCast(k);
                const p_idx = f.a(i);
                const t = f.ty(i);
                if (t == .ptr and m.sig(f.sig).params[p_idx].extent != 0) {
                    self.ptrs[i] = .{ .mem = .mem(.param, p_idx, 0, 0), .non_null = false, .align_log2 = 0 };
                    self.def_ptrs[i] = self.ptrs[i];
                }
            }
        } else if (self.incoming[blk] == 1) {
            const e = self.preds[self.pred_start[blk]];
            const term = f.terminator(e.from);
            switch (f.op(term)) {
                .cond_br => if (f.succ(term, 0).block != f.succ(term, 1).block) {
                    try self.assertCond(f.a(term), e.k == 0, 4);
                },
                .@"switch" => {
                    const sel = f.a(term);
                    const st = f.ty(sel);
                    if (e.k != 0) {
                        const cv = f.caseValue(term, e.k - 1);
                        try self.setInt(sel, IntFact.meet(st, self.ints[sel], IntFact.constant(st, cv)));
                    } else {
                        for (1..f.succCount(term)) |case_k| {
                            const cv = f.caseValue(term, @intCast(case_k - 1));
                            try self.setInt(sel, IntFact.refineIcmp(st, .ne, self.ints[sel], IntFact.constant(st, cv)));
                            try self.addNeq(sel, cv);
                        }
                    }
                },
                else => {},
            }
            const edge = f.succ(term, e.k);
            for (b.first..b.first + b.params, 0..) |k, j| {
                const i: Value = @intCast(k);
                const arg = edge.args[j];
                if (f.ty(i).isInt()) {
                    self.ints[i] = self.ints[arg];
                    self.def_ints[i] = self.ints[i];
                    try self.addRel(i, arg, .eq);
                } else if (f.ty(i) == .ptr) {
                    self.ptrs[i] = self.ptrs[arg];
                    self.def_ptrs[i] = self.ptrs[i];
                    try self.addRel(i, arg, .eq);
                }
            }
        } else {
            const parent_rk = self.tree.idom[rank];
            if (self.child_writes_non_slot[parent_rk]) self.epoch += 1;
            var wmask = self.child_writes_slots[parent_rk];
            while (wmask != 0) {
                const s: u8 = @intCast(@ctz(wmask));
                wmask &= wmask - 1;
                try self.bumpSlotEpoch(s);
            }
            for (b.first..b.first + b.params, 0..) |k, j| {
                try loops.analyzeHeaderParam(self, blk, @intCast(k), j);
            }
        }

        for (b.first + b.params..b.terminator()) |k| {
            try self.visitInst(@intCast(k));
        }

        const term = b.terminator();
        if (self.record_rewrites and self.dead == 0) {
            if (f.op(term) == .cond_br) {
                const cond = f.a(term);
                if (self.ints[cond].isConstant()) |cv| {
                    self.branches[blk] = .{ .take = cv != 0 };
                    self.report.folded_branch += 1;
                }
            } else if (f.op(term) == .@"switch") {
                const sw = self.analyzeSwitch(term);
                if (sw != .keep) {
                    self.branches[blk] = sw;
                    self.report.folded_branch += 1;
                }
            }
        }

        try self.recordOutgoingEdges(blk);

        var child = self.child_head[rank];
        while (child != none) : (child = self.child_next[child]) {
            try self.visitBlock(child);
        }
    }

    pub fn run(self: *Context) Allocator.Error!void {
        if (self.tree.order.len == 0) return;
        try self.visitBlock(0);
    }
};
