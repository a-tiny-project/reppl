const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const loops = @import("loops.zig");
const eval = @import("eval.zig");
const simplify = @import("simplify.zig");
const discipline = @import("discipline/root.zig");

const Allocator = std.mem.Allocator;
const Op = op_mod.Op;
const Type = op_mod.Type;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const Error = builder_mod.Error;

pub const Report = struct {
    constant_loops: u32 = 0,
    strength_reduced: u32 = 0,
    runtime_loops: u32 = 0,
    rebased: u32 = 0,

    pub fn add(self: *Report, other: Report) void {
        self.constant_loops += other.constant_loops;
        self.strength_reduced += other.strength_reduced;
        self.runtime_loops += other.runtime_loops;
        self.rebased += other.rebased;
    }
};

pub const ConstantOptions = struct {
    max_trip: u32 = 16,
    max_unrolled_insts: u32 = 512,
    max_func_insts: u32 = 2048,
};

pub const RuntimeOptions = struct {
    factor: u32 = 4,
    max_body_insts: u32 = 24,
    max_func_insts: u32 = 2048,
};

const FactIndex = struct {
    start: []const u32,
    items: []const u32,

    fn build(a: Allocator, f: *const Function) Allocator.Error!FactIndex {
        if (f.facts.len == 0) return .{ .start = &.{}, .items = &.{} };
        const n = f.instCount();
        const start = try a.alloc(u32, n + 1);
        @memset(start, 0);
        for (f.facts) |st| start[st.value + 1] += 1;
        for (1..n + 1) |k| start[k] += start[k - 1];
        const items = try a.alloc(u32, f.facts.len);
        const fill = try a.dupe(u32, start[0..n]);
        for (f.facts, 0..) |st, idx| {
            items[fill[st.value]] = @intCast(idx);
            fill[st.value] += 1;
        }
        return .{ .start = start, .items = items };
    }

    fn emit(self: FactIndex, b: *Builder, f: *const Function, old: Value, dst: Value) Error!void {
        if (self.start.len == 0 or dst == none) return;
        for (self.items[self.start[old]..self.start[old + 1]]) |idx| {
            try b.fact(dst, f.facts[idx].fact);
        }
    }
};

fn findSingleEntryLatch(f: *const Function, forest: *const loops.Forest, l: u32) ?struct {
    header: BlockId,
    entry: BlockId,
    entry_succ: u32,
    latch: BlockId,
    into: function_mod.Edge,
    out: function_mod.Edge,
    continue_on_true: bool,
} {
    if (!forest.natural[l]) return null;
    const h = forest.headers[l];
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
    if (entry == none or latch == none or latch == h) return null;
    if (f.op(f.terminator(latch)) != .br) return null;
    const entry_term = f.terminator(entry);
    var entry_succ: u32 = none;
    for (0..f.succCount(entry_term)) |k| {
        if (f.succ(entry_term, @intCast(k)).block != h) continue;
        if (entry_succ != none) return null;
        entry_succ = @intCast(k);
    }
    if (entry_succ == none) return null;
    const head_term = f.terminator(h);
    if (f.op(head_term) != .cond_br) return null;
    const e0 = f.succ(head_term, 0);
    const e1 = f.succ(head_term, 1);
    const continue_on_true = forest.contains(l, e0.block);
    const into = if (continue_on_true) e0 else e1;
    const out = if (continue_on_true) e1 else e0;
    if (!forest.contains(l, into.block) or into.block == h or forest.contains(l, out.block)) return null;
    return .{
        .header = h,
        .entry = entry,
        .entry_succ = entry_succ,
        .latch = latch,
        .into = into,
        .out = out,
        .continue_on_true = continue_on_true,
    };
}

fn matchStep(f: *const Function, forest: *const loops.Forest, home: []const BlockId, l: u32, iv: Value, back_arg: Value) ?u64 {
    if (!forest.contains(l, home[back_arg]) or f.isGuarded(back_arg)) return null;
    const ty = f.ty(iv);
    const mask = ty.mask();
    switch (f.op(back_arg)) {
        .add => {
            if (f.a(back_arg) == iv and f.op(f.b(back_arg)) == .iconst) return f.iconstValue(f.b(back_arg)) & mask;
            if (f.b(back_arg) == iv and f.op(f.a(back_arg)) == .iconst) return f.iconstValue(f.a(back_arg)) & mask;
            return null;
        },
        .sub => {
            if (f.a(back_arg) == iv and f.op(f.b(back_arg)) == .iconst) return (0 -% f.iconstValue(f.b(back_arg))) & mask;
            return null;
        },
        else => return null,
    }
}

fn hasSideEffectCall(o: Op) bool {
    if (!o.isCore()) return true;
    return switch (o) {
        .call, .call_indirect, .tail_call, .tail_call_indirect, .frame_addr, .atomic_rmw, .cmpxchg, .fence => true,
        else => false,
    };
}

const ConstPlan = struct {
    loop: u32,
    header: BlockId,
    entry: BlockId,
    entry_succ: u32,
    latch: BlockId,
    body: []const BlockId,
    into: function_mod.Edge,
    out: function_mod.Edge,
    trips: u32,
};

fn planConstant(
    a: Allocator,
    f: *const Function,
    tree: *const dom.Tree,
    forest: *const loops.Forest,
    home: []const BlockId,
    l: u32,
    opts: ConstantOptions,
    growth: *u32,
) Allocator.Error!?ConstPlan {
    const shape = findSingleEntryLatch(f, forest, l) orelse return null;
    const h = shape.header;
    const hb = f.blocks[h];
    const head_term = hb.terminator();
    const cond = f.a(head_term);
    if (f.op(cond) != .icmp or f.isGuarded(cond) or home[cond] != h) return null;

    var body_list: std.ArrayList(BlockId) = .empty;
    var body_insts: u32 = hb.count - hb.params;
    var has_call = false;
    for (tree.order) |blk| {
        if (blk == h or !forest.contains(l, blk)) continue;
        try body_list.append(a, blk);
        const bb = f.blocks[blk];
        body_insts += bb.count - bb.params;
        for (bb.first + bb.params..bb.end()) |n| {
            const v: Value = @intCast(n);
            if (hasSideEffectCall(f.op(v))) has_call = true;
        }
        const term = bb.terminator();
        const sc = f.succCount(term);
        if (sc == 0) return null;
        for (0..sc) |k| {
            const dst = f.succ(term, @intCast(k)).block;
            if (!forest.contains(l, dst)) return null;
            if (dst == h and blk != shape.latch) return null;
        }
    }
    if (body_list.items.len == 0) return null;
    for (hb.first + hb.params..head_term) |n| {
        if (hasSideEffectCall(f.op(@intCast(n)))) has_call = true;
    }

    const entry_edge = f.succ(f.terminator(shape.entry), shape.entry_succ);
    const back_edge = f.succ(f.terminator(shape.latch), 0);

    var cc = f.intCond(cond);
    if (!shape.continue_on_true) cc = cc.inverted();
    const raw_a = f.a(cond);
    const raw_b = f.b(cond);

    var found_trips: ?u32 = null;
    for (0..hb.params) |k| {
        const iv: Value = hb.first + @as(u32, @intCast(k));
        const ty = f.ty(iv);
        if (!ty.isInt() or ty.isVector() or ty == .i1) continue;
        var cur_cc = cc;
        var bound_v: Value = none;
        if (raw_a == iv) {
            bound_v = raw_b;
        } else if (raw_b == iv) {
            bound_v = raw_a;
            cur_cc = cur_cc.swapped();
        } else continue;
        if (f.op(bound_v) != .iconst) continue;
        const init_v = entry_edge.args[k];
        if (f.op(init_v) != .iconst) continue;
        const step = matchStep(f, forest, home, l, iv, back_edge.args[k]) orelse continue;
        if (step == 0) continue;

        const mask = ty.mask();
        var cur = f.iconstValue(init_v) & mask;
        const bound = f.iconstValue(bound_v) & mask;
        var trips: u32 = 0;
        var ok = true;
        while (true) {
            if (!eval.intCompare(cur_cc, ty, cur, bound)) break;
            if (trips >= opts.max_trip) {
                ok = false;
                break;
            }
            cur = eval.intArith(.add, ty, cur, step) orelse {
                ok = false;
                break;
            };
            trips += 1;
        }
        if (ok) {
            found_trips = trips;
            break;
        }
    }
    const trips = found_trips orelse return null;
    if (trips >= 2) {
        if (has_call) return null;
        const expanded = trips *| body_insts;
        if (expanded > opts.max_unrolled_insts) return null;
        const delta = (trips - 1) *| body_insts;
        if (growth.* +| delta > opts.max_unrolled_insts *| 2) return null;
        if (f.instCount() +| growth.* +| delta > opts.max_func_insts) return null;
        growth.* += delta;
    } else {
        if (body_insts > opts.max_unrolled_insts) return null;
    }

    return .{
        .loop = l,
        .header = h,
        .entry = shape.entry,
        .entry_succ = shape.entry_succ,
        .latch = shape.latch,
        .body = body_list.items,
        .into = shape.into,
        .out = shape.out,
        .trips = trips,
    };
}

fn rewriteConstant(
    a: Allocator,
    m: *const Module,
    b: *Builder,
    f: *const Function,
    tree: *const dom.Tree,
    plans: []const ConstPlan,
    report: *Report,
) Error!Function {
    const blocks = f.blockCount();
    const insts = f.instCount();
    const facts = try FactIndex.build(a, f);

    const header_plan = try a.alloc(u32, blocks);
    @memset(header_plan, none);
    const skip_body = try a.alloc(bool, blocks);
    @memset(skip_body, false);
    for (plans, 0..) |p, pi| {
        header_plan[p.header] = @intCast(pi);
        for (p.body) |bb| skip_body[bb] = true;
    }

    b.begin(m, f.sig);
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);

    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    for (tree.order) |blk| {
        if (skip_body[blk]) continue;
        fresh[blk] = try b.block();
    }

    const PlanBlocks = struct {
        heads: []BlockId,
        bodies: [][]BlockId,
    };
    const pblocks = try a.alloc(PlanBlocks, plans.len);
    for (plans, pblocks) |p, *pb| {
        if (p.body.len == 1) {
            pb.heads = try a.alloc(BlockId, 1);
            pb.heads[0] = fresh[p.header];
            pb.bodies = &.{};
        } else {
            pb.heads = try a.alloc(BlockId, p.trips + 1);
            pb.heads[0] = fresh[p.header];
            for (1..p.trips + 1) |k| pb.heads[k] = try b.block();
            pb.bodies = try a.alloc([]BlockId, p.trips);
            for (0..p.trips) |k| {
                pb.bodies[k] = try a.alloc(BlockId, p.body.len);
                for (pb.bodies[k]) |*dst| dst.* = try b.block();
            }
        }
    }

    const body_idx = try a.alloc(u32, blocks);
    @memset(body_idx, none);
    for (plans) |p| {
        for (p.body, 0..) |bb, bi| body_idx[bb] = @intCast(bi);
    }

    const map = try a.alloc(Value, insts);
    @memset(map, none);
    const iter_map = try a.alloc(Value, insts);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;

    for (tree.order) |blk| {
        if (skip_body[blk]) continue;
        if (header_plan[blk] != none) {
            const p = plans[header_plan[blk]];
            const pb = pblocks[header_plan[blk]];
            const hb = f.blocks[p.header];
            const entry_args = f.succ(f.terminator(p.entry), p.entry_succ).args;
            const back_args = f.succ(f.terminator(p.latch), 0).args;
            const cur = try a.alloc(Value, hb.params);
            for (entry_args, cur) |u, *out_v| out_v.* = map[u];
            if (p.body.len == 1) {
                const bb = p.body[0];
                const body_blk = f.blocks[bb];
                try b.start(pb.heads[0]);
                if (hb.cold) b.markCold(pb.heads[0]);
                for (0..p.trips + 1) |k| {
                    @memcpy(iter_map, map);
                    for (0..hb.params) |j| iter_map[hb.first + j] = cur[j];
                    for (hb.first + hb.params..hb.terminator()) |n| {
                        const v: Value = @intCast(n);
                        iter_map[v] = try simplify.copyMapped(a, b, f, v, iter_map, &scratch);
                        try facts.emit(b, f, v, iter_map[v]);
                    }
                    if (k < p.trips) {
                        for (p.into.args, 0..) |u, j| iter_map[body_blk.first + j] = iter_map[u];
                        for (body_blk.first + body_blk.params..body_blk.terminator()) |n| {
                            const v: Value = @intCast(n);
                            iter_map[v] = try simplify.copyMapped(a, b, f, v, iter_map, &scratch);
                            try facts.emit(b, f, v, iter_map[v]);
                        }
                        for (back_args, cur) |u, *out_v| out_v.* = iter_map[u];
                    } else {
                        b.at(f.loc(hb.terminator()));
                        const out_args: []const Value = if (header_plan[p.out.block] != none) &.{} else blk_args: {
                            const oa = try a.alloc(Value, p.out.args.len);
                            for (p.out.args, oa) |u, *out_arg| out_arg.* = iter_map[u];
                            break :blk_args oa;
                        };
                        try b.br(.{ .block = fresh[p.out.block], .args = out_args });
                        for (hb.first..hb.terminator()) |n| map[n] = iter_map[n];
                        b.at(0);
                    }
                }
            } else {
                for (0..p.trips + 1) |k| {
                    @memcpy(iter_map, map);
                    try b.start(pb.heads[k]);
                    if (hb.cold) b.markCold(pb.heads[k]);
                    for (0..hb.params) |j| iter_map[hb.first + j] = cur[j];
                    for (hb.first + hb.params..hb.terminator()) |n| {
                        const v: Value = @intCast(n);
                        iter_map[v] = try simplify.copyMapped(a, b, f, v, iter_map, &scratch);
                        try facts.emit(b, f, v, iter_map[v]);
                    }
                    b.at(f.loc(hb.terminator()));
                    if (k < p.trips) {
                        const into_args = try a.alloc(Value, p.into.args.len);
                        for (p.into.args, into_args) |u, *out_arg| out_arg.* = iter_map[u];
                        try b.br(.{ .block = pb.bodies[k][body_idx[p.into.block]], .args = into_args });
                        for (p.body, 0..) |bb, bi| {
                            const old = f.blocks[bb];
                            try b.start(pb.bodies[k][bi]);
                            if (old.cold) b.markCold(pb.bodies[k][bi]);
                            for (old.first..old.first + old.params) |n| {
                                const v: Value = @intCast(n);
                                iter_map[v] = try b.param(f.ty(v));
                                try facts.emit(b, f, v, iter_map[v]);
                            }
                            for (old.first + old.params..old.terminator()) |n| {
                                const v: Value = @intCast(n);
                                iter_map[v] = try simplify.copyMapped(a, b, f, v, iter_map, &scratch);
                                try facts.emit(b, f, v, iter_map[v]);
                            }
                            const term = old.terminator();
                            if (bb == p.latch) {
                                for (back_args, cur) |u, *out_v| out_v.* = iter_map[u];
                                b.at(f.loc(term));
                                try b.br(.{ .block = pb.heads[k + 1] });
                            } else {
                                dests.clearRetainingCapacity();
                                for (0..f.succCount(term)) |s| {
                                    const dst = f.succ(term, @intCast(s)).block;
                                    try dests.append(a, pb.bodies[k][body_idx[dst]]);
                                }
                                try simplify.emitTerminator(a, b, f, term, iter_map, dests.items, &scratch);
                            }
                        }
                    } else {
                        const out_args: []const Value = if (header_plan[p.out.block] != none) &.{} else blk_args: {
                            const oa = try a.alloc(Value, p.out.args.len);
                            for (p.out.args, oa) |u, *out_arg| out_arg.* = iter_map[u];
                            break :blk_args oa;
                        };
                        try b.br(.{ .block = fresh[p.out.block], .args = out_args });
                        for (hb.first..hb.terminator()) |n| map[n] = iter_map[n];
                    }
                    b.at(0);
                }
            }
            report.constant_loops += 1;
            continue;
        }

        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| {
            const v: Value = @intCast(n);
            map[v] = try b.param(f.ty(v));
            try facts.emit(b, f, v, map[v]);
        }
        for (old.first + old.params..old.terminator()) |n| {
            const v: Value = @intCast(n);
            map[v] = try simplify.copyMapped(a, b, f, v, map, &scratch);
            try facts.emit(b, f, v, map[v]);
        }
        const term = old.terminator();
        var strips_any = false;
        for (0..f.succCount(term)) |k| {
            if (header_plan[f.succ(term, @intCast(k)).block] != none) strips_any = true;
        }
        if (!strips_any) {
            dests.clearRetainingCapacity();
            for (0..f.succCount(term)) |k| try dests.append(a, fresh[f.succ(term, @intCast(k)).block]);
            try simplify.emitTerminator(a, b, f, term, map, dests.items, &scratch);
        } else {
            b.at(f.loc(term));
            const makeTarget = struct {
                fn build(alloc: Allocator, func: *const Function, mp: []const Value, fr: []const BlockId, hp: []const u32, t_inst: Value, idx: u32) Allocator.Error!builder_mod.Target {
                    const e = func.succ(t_inst, idx);
                    if (hp[e.block] != none) return .{ .block = fr[e.block] };
                    const ea = try alloc.alloc(Value, e.args.len);
                    for (e.args, ea) |u, *out_v| out_v.* = mp[u];
                    return .{ .block = fr[e.block], .args = ea };
                }
            }.build;
            switch (f.op(term)) {
                .br => try b.br(try makeTarget(a, f, map, fresh, header_plan, term, 0)),
                .cond_br => try b.condBr(map[f.a(term)], try makeTarget(a, f, map, fresh, header_plan, term, 0), try makeTarget(a, f, map, fresh, header_plan, term, 1)),
                .@"switch" => {
                    const cases = try a.alloc(builder_mod.Case, f.succCount(term) - 1);
                    const def_t = try makeTarget(a, f, map, fresh, header_plan, term, 0);
                    for (cases, 1..) |*c, k| c.* = .{
                        .value = f.caseValue(term, @intCast(k - 1)),
                        .target = try makeTarget(a, f, map, fresh, header_plan, term, @intCast(k)),
                    };
                    try b.switch_(map[f.a(term)], def_t, cases);
                },
                else => unreachable,
            }
            b.at(0);
        }
    }
    return try b.finish();
}

pub fn constantFunction(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, opts: ConstantOptions, report: ?*Report) Error!bool {
    const tree = try dom.Tree.init(a, f);
    const forest = try loops.find(a, f, &tree) orelse return false;
    const home = try a.alloc(BlockId, f.instCount());
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));

    var plans: std.ArrayList(ConstPlan) = .empty;
    var growth: u32 = 0;
    for (0..forest.headers.len) |l| {
        if (try planConstant(a, f, &tree, &forest, home, @intCast(l), opts, &growth)) |p| {
            try plans.append(a, p);
        }
    }
    if (plans.items.len == 0) return false;
    var b = Builder.init(a);
    var one: Report = .{};
    var settled = try rewriteConstant(a, m, &b, f, &tree, plans.items, &one);
    try f.assign(gpa, &settled);
    if (report) |r| r.add(one);
    return true;
}

pub fn constantModule(gpa: Allocator, m: *Module, opts: ConstantOptions, report: ?*Report) Error!void {
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    for (m.symbols.items) |s| {
        if (s.kind != .function or s.def == none) continue;
        _ = scratch.clearRetainingCapacityLimit(4 << 20);
        _ = try constantFunction(gpa, scratch.allocator(), m, &m.bodies.items[s.def], opts, report);
    }
}

const SrKind = union(enum) {
    mul_int: struct {
        target: Value,
        inv: Value,
        ty: Type,
    },
    strided_ptr: struct {
        target: Value,
        base: Value,
        inv_mul: Value,
        inv_add: Value,
        scale_op: Op,
        scale_const: Value,
        int_ty: Type,
    },
    linear_ptr: struct {
        target: Value,
        base: Value,
        inv_add: Value,
        scale_op: Op,
        scale_const: Value,
        int_ty: Type,
    },
};

const SrPlan = struct {
    loop: u32,
    header: BlockId,
    entry: BlockId,
    entry_succ: u32,
    latch: BlockId,
    iv: Value,
    iv_idx: u32,
    iv_init: Value,
    step: u64,
    items: []const SrKind,
};

fn matchScale(f: *const Function, v: Value, inner: Value) ?struct { op: Op, c: Value } {
    if (f.isGuarded(v)) return null;
    return switch (f.op(v)) {
        .shl => if (f.a(v) == inner and f.op(f.b(v)) == .iconst) .{ .op = .shl, .c = f.b(v) } else null,
        .mul => if (f.a(v) == inner and f.op(f.b(v)) == .iconst)
            .{ .op = .mul, .c = f.b(v) }
        else if (f.b(v) == inner and f.op(f.a(v)) == .iconst)
            .{ .op = .mul, .c = f.a(v) }
        else
            null,
        else => null,
    };
}

fn findSingleUser(f: *const Function, forest: *const loops.Forest, l: u32, target: Value, uses: []const u32) ?Value {
    if (uses[target] != 1) return null;
    for (forest.loopBlocks(l)) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.terminator()) |n| {
            const v: Value = @intCast(n);
            var it = f.uses(v);
            while (it.next()) |u| {
                if (u == target) return v;
            }
        }
    }
    return null;
}

fn planStrengthReduce(
    a: Allocator,
    f: *const Function,
    tree: *const dom.Tree,
    forest: *const loops.Forest,
    home: []const BlockId,
    uses: []const u32,
    l: u32,
) Allocator.Error!?SrPlan {
    const shape = findSingleEntryLatch(f, forest, l) orelse return null;
    const h = shape.header;
    const hb = f.blocks[h];
    const entry_edge = f.succ(f.terminator(shape.entry), shape.entry_succ);
    const back_edge = f.succ(f.terminator(shape.latch), 0);

    var iv: Value = none;
    var iv_idx: u32 = 0;
    var iv_init: Value = none;
    var iv_step: u64 = 0;
    for (0..hb.params) |k| {
        const p: Value = hb.first + @as(u32, @intCast(k));
        const ty = f.ty(p);
        if (ty != .i64 and ty != .i32) continue;
        const step = matchStep(f, forest, home, l, p, back_edge.args[k]) orelse continue;
        if (step == 0) continue;
        iv = p;
        iv_idx = @intCast(k);
        iv_init = entry_edge.args[k];
        iv_step = step;
        break;
    }
    if (iv == none) return null;

    var items: std.ArrayList(SrKind) = .empty;
    var claimed = try a.alloc(bool, f.instCount());
    @memset(claimed, false);

    for (tree.order) |blk| {
        if (!forest.contains(l, blk)) continue;
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.terminator()) |n| {
            const v: Value = @intCast(n);
            if (claimed[v] or f.isGuarded(v)) continue;
            const o = f.op(v);
            if (o == .mul and f.ty(v) == f.ty(iv)) {
                const av = f.a(v);
                const bv = f.b(v);
                const inv = if (av == iv and !forest.contains(l, home[bv]) and f.op(bv) != .iconst)
                    bv
                else if (bv == iv and !forest.contains(l, home[av]) and f.op(av) != .iconst)
                    av
                else
                    none;
                if (inv == none) continue;

                if (f.ty(iv) == .i64) {
                    if (findSingleUser(f, forest, l, v, uses)) |add_v| {
                        if (f.op(add_v) == .add and !f.isGuarded(add_v)) {
                            const inv_add = if (f.a(add_v) == v and !forest.contains(l, home[f.b(add_v)]))
                                f.b(add_v)
                            else if (f.b(add_v) == v and !forest.contains(l, home[f.a(add_v)]))
                                f.a(add_v)
                            else
                                none;
                            if (inv_add != none) {
                                if (findSingleUser(f, forest, l, add_v, uses)) |scale_v| {
                                    if (matchScale(f, scale_v, add_v)) |sc| {
                                        if (findSingleUser(f, forest, l, scale_v, uses)) |ptr_v| {
                                            if (f.op(ptr_v) == .ptr_add and f.b(ptr_v) == scale_v and !forest.contains(l, home[f.a(ptr_v)]) and f.fact(ptr_v) == null) {
                                                claimed[v] = true;
                                                claimed[add_v] = true;
                                                claimed[scale_v] = true;
                                                claimed[ptr_v] = true;
                                                try items.append(a, .{ .strided_ptr = .{
                                                    .target = ptr_v,
                                                    .base = f.a(ptr_v),
                                                    .inv_mul = inv,
                                                    .inv_add = inv_add,
                                                    .scale_op = sc.op,
                                                    .scale_const = sc.c,
                                                    .int_ty = f.ty(iv),
                                                } });
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                claimed[v] = true;
                try items.append(a, .{ .mul_int = .{ .target = v, .inv = inv, .ty = f.ty(iv) } });
            } else if (o == .add and f.ty(v) == .i64 and f.ty(iv) == .i64) {
                const av = f.a(v);
                const bv = f.b(v);
                const inv_add = if (av == iv and !forest.contains(l, home[bv]) and f.op(bv) != .iconst)
                    bv
                else if (bv == iv and !forest.contains(l, home[av]) and f.op(av) != .iconst)
                    av
                else
                    none;
                if (inv_add == none) continue;
                if (findSingleUser(f, forest, l, v, uses)) |scale_v| {
                    if (matchScale(f, scale_v, v)) |sc| {
                        if (findSingleUser(f, forest, l, scale_v, uses)) |ptr_v| {
                            if (f.op(ptr_v) == .ptr_add and f.b(ptr_v) == scale_v and !forest.contains(l, home[f.a(ptr_v)]) and f.fact(ptr_v) == null) {
                                claimed[v] = true;
                                claimed[scale_v] = true;
                                claimed[ptr_v] = true;
                                try items.append(a, .{ .linear_ptr = .{
                                    .target = ptr_v,
                                    .base = f.a(ptr_v),
                                    .inv_add = inv_add,
                                    .scale_op = sc.op,
                                    .scale_const = sc.c,
                                    .int_ty = f.ty(iv),
                                } });
                            }
                        }
                    }
                }
            }
        }
    }

    if (items.items.len == 0) return null;
    return .{
        .loop = l,
        .header = h,
        .entry = shape.entry,
        .entry_succ = shape.entry_succ,
        .latch = shape.latch,
        .iv = iv,
        .iv_idx = iv_idx,
        .iv_init = iv_init,
        .step = iv_step,
        .items = items.items,
    };
}

fn emitScale(b: *Builder, op_tag: Op, val: Value, c_bits: u64, ty: Type) Error!Value {
    const c = try b.iconstBits(ty, c_bits);
    return b.binary(op_tag, val, c);
}

fn rewriteStrengthReduce(
    a: Allocator,
    m: *const Module,
    b: *Builder,
    f: *const Function,
    tree: *const dom.Tree,
    plans: []const SrPlan,
    report: *Report,
) Error!Function {
    const blocks = f.blockCount();
    const insts = f.instCount();
    const facts = try FactIndex.build(a, f);

    const header_plan = try a.alloc(u32, blocks);
    @memset(header_plan, none);
    const latch_plan = try a.alloc(u32, blocks);
    @memset(latch_plan, none);
    for (plans, 0..) |p, pi| {
        header_plan[p.header] = @intCast(pi);
        latch_plan[p.latch] = @intCast(pi);
    }

    b.begin(m, f.sig);
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);

    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    for (tree.order) |blk| fresh[blk] = try b.block();

    const pre_blocks = try a.alloc(BlockId, plans.len);
    for (pre_blocks) |*pb| pb.* = try b.block();

    const sr_params = try a.alloc([]Value, plans.len);
    const sr_steps = try a.alloc([]Value, plans.len);
    for (plans, 0..) |p, pi| {
        sr_params[pi] = try a.alloc(Value, p.items.len);
        @memset(sr_params[pi], none);
        sr_steps[pi] = try a.alloc(Value, p.items.len);
        @memset(sr_steps[pi], none);
    }

    const replace_with = try a.alloc(Value, insts);
    @memset(replace_with, none);

    const map = try a.alloc(Value, insts);
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;

    for (tree.order) |blk| {
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| {
            const v: Value = @intCast(n);
            map[v] = try b.param(f.ty(v));
            try facts.emit(b, f, v, map[v]);
        }
        if (header_plan[blk] != none) {
            const pi = header_plan[blk];
            const p = plans[pi];
            for (p.items, 0..) |item, k| {
                const ty: Type = switch (item) {
                    .mul_int => |mi| mi.ty,
                    .strided_ptr, .linear_ptr => .ptr,
                };
                sr_params[pi][k] = try b.param(ty);
                const tgt = switch (item) {
                    .mul_int => |mi| mi.target,
                    .strided_ptr => |sp| sp.target,
                    .linear_ptr => |lp| lp.target,
                };
                replace_with[tgt] = sr_params[pi][k];
            }
        }
        for (old.first + old.params..old.terminator()) |n| {
            const v: Value = @intCast(n);
            if (replace_with[v] != none) {
                map[v] = replace_with[v];
                continue;
            }
            map[v] = try simplify.copyMapped(a, b, f, v, map, &scratch);
            try facts.emit(b, f, v, map[v]);
        }

        const term = old.terminator();
        if (latch_plan[blk] != none) {
            const pi = latch_plan[blk];
            const p = plans[pi];
            const back = f.succ(term, 0);
            b.at(f.loc(term));
            const args = try a.alloc(Value, back.args.len + p.items.len);
            for (back.args, args[0..back.args.len]) |u, *out_arg| out_arg.* = map[u];
            for (p.items, 0..) |item, k| {
                args[back.args.len + k] = switch (item) {
                    .mul_int => try b.binary(.add, sr_params[pi][k], sr_steps[pi][k]),
                    .strided_ptr, .linear_ptr => try b.ptrAdd(sr_params[pi][k], sr_steps[pi][k]),
                };
            }
            try b.br(.{ .block = fresh[p.header], .args = args });
            b.at(0);
            continue;
        }

        dests.clearRetainingCapacity();
        for (0..f.succCount(term)) |k| {
            var dst = fresh[f.succ(term, @intCast(k)).block];
            for (plans, 0..) |p, pi| {
                if (p.entry == blk and p.entry_succ == k) dst = pre_blocks[pi];
            }
            try dests.append(a, dst);
        }
        try simplify.emitTerminator(a, b, f, term, map, dests.items, &scratch);

        for (plans, 0..) |p, pi| {
            if (p.entry != blk) continue;
            const hb = f.blocks[p.header];
            try b.start(pre_blocks[pi]);
            b.at(f.loc(f.terminator(p.header)));
            const incoming = try a.alloc(Value, hb.params + p.items.len);
            for (0..hb.params) |k| incoming[k] = try b.param(f.ty(hb.first + @as(u32, @intCast(k))));
            const init_iv = incoming[p.iv_idx];
            const init_zero = f.op(p.iv_init) == .iconst and (f.iconstValue(p.iv_init) & f.ty(p.iv).mask()) == 0;
            for (p.items, 0..) |item, k| {
                switch (item) {
                    .mul_int => |mi| {
                        const inv = map[mi.inv];
                        incoming[hb.params + k] = if (init_zero) try b.iconst(mi.ty, 0) else try b.binary(.mul, init_iv, inv);
                        sr_steps[pi][k] = if (p.step == 1) inv else try b.binary(.mul, inv, try b.iconstBits(mi.ty, p.step));
                    },
                    .strided_ptr => |sp| {
                        const base = map[sp.base];
                        const inv_mul = map[sp.inv_mul];
                        const inv_add = map[sp.inv_add];
                        const idx0 = if (init_zero) inv_add else try b.binary(.add, try b.binary(.mul, init_iv, inv_mul), inv_add);
                        const c_bits = f.iconstValue(sp.scale_const);
                        const off0 = try emitScale(b, sp.scale_op, idx0, c_bits, sp.int_ty);
                        incoming[hb.params + k] = try b.ptrAdd(base, off0);
                        const step_mul = if (p.step == 1) inv_mul else try b.binary(.mul, inv_mul, try b.iconstBits(sp.int_ty, p.step));
                        sr_steps[pi][k] = try emitScale(b, sp.scale_op, step_mul, c_bits, sp.int_ty);
                    },
                    .linear_ptr => |lp| {
                        const base = map[lp.base];
                        const inv_add = map[lp.inv_add];
                        const idx0 = if (init_zero) inv_add else try b.binary(.add, init_iv, inv_add);
                        const c_bits = f.iconstValue(lp.scale_const);
                        const off0 = try emitScale(b, lp.scale_op, idx0, c_bits, lp.int_ty);
                        incoming[hb.params + k] = try b.ptrAdd(base, off0);
                        const step_c = try b.iconstBits(lp.int_ty, p.step);
                        sr_steps[pi][k] = try emitScale(b, lp.scale_op, step_c, c_bits, lp.int_ty);
                    },
                }
                report.strength_reduced += 1;
            }
            try b.br(.{ .block = fresh[p.header], .args = incoming });
            b.at(0);
        }
    }
    return try b.finish();
}

pub fn strengthReduceFunction(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, report: ?*Report) Error!bool {
    if (f.instCount() > 4096) return false;
    const tree = try dom.Tree.init(a, f);
    const forest = try loops.find(a, f, &tree) orelse return false;
    const home = try a.alloc(BlockId, f.instCount());
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));
    const uses = try f.useCounts(a);

    var plans: std.ArrayList(SrPlan) = .empty;
    for (0..forest.headers.len) |l| {
        if (try planStrengthReduce(a, f, &tree, &forest, home, uses, @intCast(l))) |p| {
            try plans.append(a, p);
        }
    }
    if (plans.items.len == 0) return false;
    var b = Builder.init(a);
    var one: Report = .{};
    var settled = try rewriteStrengthReduce(a, m, &b, f, &tree, plans.items, &one);
    try f.assign(gpa, &settled);
    if (report) |r| r.add(one);
    return true;
}

const RebasePlan = struct {
    iv: Value,
    step: Value,
    by: u64,
    pointer: bool,
    after: u32 = 0,
    valid: bool = true,
    reach: ?std.DynamicBitSetUnmanaged = null,
};

const Rebase = enum(u8) { keep, add, compare, rebuild, scaled, displaced };

fn rebaseScale(f: *const Function, u: Value, p: Value) ?u64 {
    if (f.ty(p) != .i64 or f.ty(u) != .i64 or f.isGuarded(u) or f.fact(u) != null) return null;
    return switch (f.op(u)) {
        .shl => if (f.a(u) == p and f.op(f.b(u)) == .iconst) @as(u64, 1) << @intCast(f.iconstValue(f.b(u)) & 63) else null,
        .mul => if (f.a(u) == p and f.b(u) != p and f.op(f.b(u)) == .iconst)
            f.iconstValue(f.b(u))
        else if (f.b(u) == p and f.a(u) != p and f.op(f.a(u)) == .iconst)
            f.iconstValue(f.a(u))
        else
            null,
        else => null,
    };
}

fn rebaseStep(f: *const Function, iv: Value, n: Value) ?struct { by: u64, pointer: bool } {
    if (f.isGuarded(n) or f.fact(n) != null) return null;
    const ty = f.ty(iv);
    if (ty == .ptr) {
        if (f.op(n) != .ptr_add or f.a(n) != iv or f.op(f.b(n)) != .iconst) return null;
        return .{ .by = f.iconstValue(f.b(n)), .pointer = true };
    }
    if (!ty.isScalar() or ty == .i1) return null;
    const mask = ty.mask();
    switch (f.op(n)) {
        .add => {
            if (f.a(n) == iv and f.b(n) != iv and f.op(f.b(n)) == .iconst) return .{ .by = f.iconstValue(f.b(n)) & mask, .pointer = false };
            if (f.b(n) == iv and f.a(n) != iv and f.op(f.a(n)) == .iconst) return .{ .by = f.iconstValue(f.a(n)) & mask, .pointer = false };
        },
        .sub => if (f.a(n) == iv and f.op(f.b(n)) == .iconst) return .{ .by = (0 -% f.iconstValue(f.b(n))) & mask, .pointer = false },
        else => {},
    }
    return null;
}

fn classifyRebase(f: *const Function, u: Value, plan: RebasePlan) ?Rebase {
    const p = plan.iv;
    const o = f.op(u);
    if (o.isTerminator() or !o.isCore()) return null;
    switch (o) {
        .add => if (!plan.pointer) {
            const other = if (f.a(u) == p) f.b(u) else f.a(u);
            if (other != p and f.op(other) == .iconst) return .add;
        },
        .ptr_add => {
            if (plan.pointer and f.a(u) == p and f.b(u) != p) return if (f.op(f.b(u)) == .iconst) .add else .rebuild;
            if (!plan.pointer and f.b(u) == p and f.a(u) != p) return .rebuild;
        },
        .icmp => if (!plan.pointer) {
            const cond = f.intCond(u);
            if (cond != .eq and cond != .ne) return null;
            const other = if (f.a(u) == p) f.b(u) else f.a(u);
            if (other != p and f.op(other) == .iconst) return .compare;
        },
        .load => if (plan.pointer and f.a(u) == p) return .rebuild,
        .store => if (plan.pointer and f.b(u) == p and f.a(u) != p) return .rebuild,
        .shl, .mul => if (!plan.pointer) {
            if (rebaseScale(f, u, p)) |scale| {
                const neg_disp: i64 = @bitCast(0 -% (plan.by *% scale));
                if (std.math.cast(i32, neg_disp) != null) return .scaled;
            }
        },
        else => {},
    }
    return null;
}

pub fn rebaseFunction(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, report: ?*Report) Error!bool {
    const tree = try dom.Tree.init(a, f);
    const forest = try loops.find(a, f, &tree) orelse return false;
    const insts = f.instCount();
    const home = try a.alloc(BlockId, insts);
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));

    const plan_of = try a.alloc(u32, insts);
    @memset(plan_of, none);
    const loop_of = try a.alloc(u32, insts);
    var plans: std.ArrayList(RebasePlan) = .empty;
    for (0..forest.headers.len) |li| {
        const l: u32 = @intCast(li);
        if (!forest.natural[l]) continue;
        const h = forest.headers[l];
        const hb = f.blocks[h];
        for (0..hb.params) |k| {
            const p: Value = hb.first + @as(Value, @intCast(k));
            var step: Value = none;
            var agreed = true;
            for (forest.predecessors(h)) |pred| {
                if (!forest.contains(l, pred)) continue;
                const term = f.terminator(pred);
                for (0..f.succCount(term)) |e| {
                    const edge = f.succ(term, @intCast(e));
                    if (edge.block != h) continue;
                    const arg = edge.args[k];
                    if (step == none) step = arg else if (step != arg) agreed = false;
                }
            }
            if (!agreed or step == none or !forest.contains(l, home[step])) continue;
            const found = rebaseStep(f, p, step) orelse continue;
            var reach: ?std.DynamicBitSetUnmanaged = null;
            if (home[step] != h) {
                var seen = try std.DynamicBitSetUnmanaged.initEmpty(a, f.blockCount());
                var stack: std.ArrayList(BlockId) = .empty;
                try stack.append(a, home[step]);
                while (stack.pop()) |at| {
                    const t = f.terminator(at);
                    for (0..f.succCount(t)) |e| {
                        const next = f.succ(t, @intCast(e)).block;
                        if (next == h or seen.isSet(next)) continue;
                        seen.set(next);
                        try stack.append(a, next);
                    }
                }
                reach = seen;
            }
            plan_of[p] = @intCast(plans.items.len);
            loop_of[p] = l;
            try plans.append(a, .{ .iv = p, .step = step, .by = found.by, .pointer = found.pointer, .reach = reach });
        }
    }
    if (plans.items.len == 0) return false;

    const how = try a.alloc(Rebase, insts);
    @memset(how, .keep);
    const how_plan = try a.alloc(u32, insts);
    @memset(how_plan, none);
    const scale_of = try a.alloc(u64, insts);
    @memset(scale_of, 0);
    var has_scaled = false;
    for (0..insts) |n| {
        const u: Value = @intCast(n);
        if (home[u] == none) continue;
        var it = f.uses(u);
        while (it.next()) |x| {
            const pi = plan_of[x];
            if (pi == none) continue;
            const plan = &plans.items[pi];
            if (!plan.valid or u == plan.step) continue;
            const l = loop_of[x];
            const at = home[plan.step];
            if (home[u] == at) {
                if (u < plan.step) continue;
            } else if (plan.reach) |reach| {
                if (!reach.isSet(home[u])) continue;
                if (!tree.dominates(at, home[u])) {
                    plan.valid = false;
                    continue;
                }
            }
            if (how_plan[u] != none and how_plan[u] != pi) {
                plan.valid = false;
                plans.items[how_plan[u]].valid = false;
                continue;
            }
            how_plan[u] = pi;
            if (!forest.contains(l, home[u])) {
                how[u] = .rebuild;
                plan.after += 1;
                continue;
            }
            const kind = classifyRebase(f, u, plan.*) orelse {
                plan.valid = false;
                continue;
            };
            how[u] = kind;
            if (kind == .scaled) {
                scale_of[u] = rebaseScale(f, u, x).?;
                has_scaled = true;
            }
            plan.after += 1;
        }
    }
    if (has_scaled) {
        for (0..insts) |n| {
            const v: Value = @intCast(n);
            if (home[v] == none) continue;
            var it = f.uses(v);
            while (it.next()) |x| {
                if (how[x] != .scaled) continue;
                const pi = how_plan[x];
                const plan = &plans.items[pi];
                if (!plan.valid) continue;
                const l = loop_of[plan.iv];
                const ok = !f.op(v).isTerminator() and
                    f.op(v) == .ptr_add and
                    f.b(v) == x and
                    forest.contains(l, home[v]) and
                    !f.isGuarded(v) and
                    f.fact(v) == null;
                if (!ok) {
                    plan.valid = false;
                    continue;
                }
                if (how_plan[v] != none) {
                    plan.valid = false;
                    plans.items[how_plan[v]].valid = false;
                    continue;
                }
                how[v] = .displaced;
                how_plan[v] = pi;
                scale_of[v] = scale_of[x];
            }
        }
    }
    var any = false;
    for (plans.items) |plan| {
        if (plan.valid and plan.after != 0) any = true;
    }
    if (!any) return false;
    for (0..insts) |n| {
        if (how_plan[n] == none) continue;
        const plan = plans.items[how_plan[n]];
        if (!plan.valid or plan.after == 0) how[n] = .keep;
    }

    const facts = try FactIndex.build(a, f);
    var b = Builder.init(a);
    b.begin(m, f.sig);
    for (f.slots) |sl| _ = try b.slot(sl.size, sl.align_log2);
    const fresh = try a.alloc(BlockId, f.blockCount());
    @memset(fresh, none);
    for (tree.order) |blk| fresh[blk] = try b.block();
    const map = try a.alloc(Value, insts);
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;
    var one: Report = .{};
    for (plans.items) |plan| {
        if (plan.valid and plan.after != 0) one.rebased += 1;
    }

    for (tree.order) |blk| {
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| {
            const v: Value = @intCast(n);
            map[v] = try b.param(f.ty(v));
            try facts.emit(&b, f, v, map[v]);
        }
        for (old.first + old.params..old.end()) |n| {
            const v: Value = @intCast(n);
            const is_term = n == old.terminator();
            if (how[v] == .keep) {
                if (is_term) break;
                map[v] = try simplify.copyMapped(a, &b, f, v, map, &scratch);
                try facts.emit(&b, f, v, map[v]);
                continue;
            }
            const plan = plans.items[how_plan[v]];
            const p = plan.iv;
            const step = map[plan.step];
            b.at(f.loc(v));
            switch (how[v]) {
                .keep => unreachable,
                .add => {
                    const other = if (f.a(v) == p) f.b(v) else f.a(v);
                    const k = f.iconstValue(other);
                    map[v] = if (plan.pointer)
                        try b.ptrAdd(step, try b.iconstBits(f.ty(other), k -% plan.by))
                    else
                        try b.binary(.add, step, try b.iconstBits(f.ty(v), (k -% plan.by) & f.ty(v).mask()));
                },
                .compare => {
                    const p_first = f.a(v) == p;
                    const other = if (p_first) f.b(v) else f.a(v);
                    const ty = f.ty(other);
                    const k = try b.iconstBits(ty, (f.iconstValue(other) +% plan.by) & ty.mask());
                    map[v] = if (p_first) try b.icmp(f.intCond(v), step, k) else try b.icmp(f.intCond(v), k, step);
                },
                .rebuild => if (!plan.pointer and f.op(v) == .ptr_add and !is_term) {
                    var base = f.a(v);
                    var disp: u64 = 0 -% plan.by;
                    if (f.op(base) == .ptr_add and f.op(f.b(base)) == .iconst) {
                        disp +%= f.iconstValue(f.b(base));
                        base = f.a(base);
                    }
                    b.at(0);
                    const inner = try b.ptrAdd(map[base], step);
                    map[v] = if (disp == 0) inner else try b.ptrAdd(inner, try b.iconstBits(.i64, disp));
                } else {
                    const ty = f.ty(p);
                    const back = if (plan.pointer)
                        try b.ptrAdd(step, try b.iconstBits(.i64, 0 -% plan.by))
                    else
                        try b.binary(.add, step, try b.iconstBits(ty, (0 -% plan.by) & ty.mask()));
                    const saved = map[p];
                    map[p] = back;
                    defer map[p] = saved;
                    b.at(0);
                    if (is_term) {
                        try emitRebasedTerminator(a, &b, f, v, map, fresh, &dests, &scratch);
                        break;
                    }
                    map[v] = try simplify.copyMapped(a, &b, f, v, map, &scratch);
                },
                .scaled => {
                    const other = if (f.a(v) == p) f.b(v) else f.a(v);
                    map[v] = try b.binary(f.op(v), step, map[other]);
                },
                .displaced => {
                    var base = f.a(v);
                    var disp: u64 = 0 -% (plan.by *% scale_of[v]);
                    if (how[base] == .keep and f.op(base) == .ptr_add and f.op(f.b(base)) == .iconst) {
                        const combined = f.iconstValue(f.b(base)) +% disp;
                        if (std.math.cast(i32, @as(i64, @bitCast(combined))) != null) {
                            disp = combined;
                            base = f.a(base);
                        }
                    }
                    const shifted_base = if (disp == 0) map[base] else try b.ptrAdd(map[base], try b.iconstBits(.i64, disp));
                    map[v] = try b.ptrAdd(shifted_base, map[f.b(v)]);
                },
            }
            b.at(0);
            try facts.emit(&b, f, v, map[v]);
        }
        const term = old.terminator();
        if (how[term] != .keep) continue;
        try emitRebasedTerminator(a, &b, f, term, map, fresh, &dests, &scratch);
    }
    var settled = try b.finish();
    try f.assign(gpa, &settled);
    if (report) |r| r.add(one);
    return true;
}

fn emitRebasedTerminator(a: Allocator, b: *Builder, f: *const Function, term: Value, map: []const Value, fresh: []const BlockId, dests: *std.ArrayList(BlockId), scratch: *std.ArrayList(u32)) Error!void {
    dests.clearRetainingCapacity();
    for (0..f.succCount(term)) |k| try dests.append(a, fresh[f.succ(term, @intCast(k)).block]);
    try simplify.emitTerminator(a, b, f, term, map, dests.items, scratch);
}

pub fn rebaseModule(gpa: Allocator, m: *Module, report: ?*Report) Error!void {
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    for (m.symbols.items) |s| {
        if (s.kind != .function or s.def == module_mod.none) continue;
        _ = scratch.clearRetainingCapacityLimit(4 << 20);
        _ = try rebaseFunction(gpa, scratch.allocator(), m, &m.bodies.items[s.def], report);
    }
}

const RuntimePlan = struct {
    loop: u32,
    header: BlockId,
    entry: BlockId,
    entry_succ: u32,
    latch: BlockId,
    body: []const BlockId,
    iv_idx: u32,
    bound: Value,
    signed: bool,
    factor: u32,
};

fn planRuntime(
    a: Allocator,
    f: *const Function,
    forest: *const loops.Forest,
    home: []const BlockId,
    uses: []const u32,
    l: u32,
    opts: RuntimeOptions,
    growth: *u32,
    fn_sym: SymbolId,
    dq: discipline.Query,
) Allocator.Error!?RuntimePlan {
    if (opts.factor < 2) return null;
    const shape = findSingleEntryLatch(f, forest, l) orelse return null;
    if (shape.into.args.len != 0) return null;
    const h = shape.header;
    var factor = opts.factor;
    if (fn_sym != none) {
        if (dq.loopTripBound(fn_sym, h)) |max_trips| {
            if (max_trips < 2) return null;
            if (max_trips < factor) factor = @intCast(max_trips);
        }
    }
    const hb = f.blocks[h];
    const head_term = hb.terminator();
    const cond = f.a(head_term);
    if (f.op(cond) != .icmp or f.isGuarded(cond) or home[cond] != h or uses[cond] != 1) return null;
    if (hb.count != hb.params + 2) return null;

    var body: std.ArrayList(BlockId) = .empty;
    var blk = shape.into.block;
    while (true) {
        if (blk == h or f.blocks[blk].params != 0 or forest.predecessors(blk).len != 1) return null;
        try body.append(a, blk);
        const term = f.terminator(blk);
        if (f.op(term) != .br) return null;
        const next = f.succ(term, 0);
        if (next.block == h) break;
        if (next.args.len != 0) return null;
        blk = next.block;
        if (body.items.len > 16) return null;
    }
    if (body.items[body.items.len - 1] != shape.latch) return null;
    if (forest.loopSize(l) != body.items.len + 1) return null;

    var cc = f.intCond(cond);
    if (!shape.continue_on_true) cc = cc.inverted();
    var lhs = f.a(cond);
    var rhs = f.b(cond);
    if (cc == .ugt or cc == .sgt) {
        const tmp = lhs;
        lhs = rhs;
        rhs = tmp;
        cc = cc.swapped();
    }
    if (cc != .ult and cc != .slt) return null;
    if (forest.contains(l, home[rhs]) or f.op(rhs) == .iconst) return null;

    const back = f.succ(f.terminator(shape.latch), 0);
    var iv_idx: u32 = none;
    for (0..hb.params) |k| {
        const p: Value = hb.first + @as(u32, @intCast(k));
        if (p != lhs) continue;
        const ty = f.ty(p);
        if (ty != .i32 and ty != .i64) return null;
        const step = matchStep(f, forest, home, l, p, back.args[k]) orelse return null;
        if (step != 1) return null;
        iv_idx = @intCast(k);
        break;
    }
    if (iv_idx == none) return null;

    var body_insts: u32 = 0;
    var has_work = false;
    for (body.items) |bb| {
        const block = f.blocks[bb];
        for (block.first..block.terminator()) |n| {
            const v: Value = @intCast(n);
            const o = f.op(v);
            if (hasSideEffectCall(o)) return null;
            if (f.ty(v).isVector()) return null;
            if (o == .store and f.ty(f.a(v)).isVector()) return null;
            if (o == .load or o == .store or o == .mul or o == .fmul or o == .fadd or o == .fsub or o == .fdiv or o == .fma) has_work = true;
            body_insts += 1;
        }
    }
    if (!has_work or body_insts < 3 or body_insts > opts.max_body_insts) return null;
    const delta = factor *| body_insts +| 16;
    if (f.instCount() +| growth.* +| delta > opts.max_func_insts) return null;
    growth.* += delta;

    return .{
        .loop = l,
        .header = h,
        .entry = shape.entry,
        .entry_succ = shape.entry_succ,
        .latch = shape.latch,
        .body = body.items,
        .iv_idx = iv_idx,
        .bound = rhs,
        .signed = cc == .slt,
        .factor = factor,
    };
}

fn rewriteRuntime(
    a: Allocator,
    m: *const Module,
    b: *Builder,
    f: *const Function,
    tree: *const dom.Tree,
    plans: []const RuntimePlan,
    report: *Report,
) Error!Function {
    const blocks = f.blockCount();
    const insts = f.instCount();
    const facts = try FactIndex.build(a, f);

    b.begin(m, f.sig);
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);

    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    for (tree.order) |blk| fresh[blk] = try b.block();

    const Extra = struct { pre: BlockId, head: BlockId, body: BlockId };
    const extra = try a.alloc(Extra, plans.len);
    for (extra) |*x| {
        x.pre = try b.block();
        x.head = try b.block();
        x.body = try b.block();
    }

    const map = try a.alloc(Value, insts);
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;

    for (tree.order) |blk| {
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| {
            const v: Value = @intCast(n);
            map[v] = try b.param(f.ty(v));
            try facts.emit(b, f, v, map[v]);
        }
        for (old.first + old.params..old.terminator()) |n| {
            const v: Value = @intCast(n);
            map[v] = try simplify.copyMapped(a, b, f, v, map, &scratch);
            try facts.emit(b, f, v, map[v]);
        }
        const term = old.terminator();
        dests.clearRetainingCapacity();
        for (0..f.succCount(term)) |k| {
            var dst = fresh[f.succ(term, @intCast(k)).block];
            for (plans, extra) |p, x| {
                if (p.entry == blk and p.entry_succ == k) dst = x.pre;
            }
            try dests.append(a, dst);
        }
        try simplify.emitTerminator(a, b, f, term, map, dests.items, &scratch);
    }

    const iter_map = try a.alloc(Value, insts);
    for (plans, extra) |p, x| {
        const hb = f.blocks[p.header];
        const at_loc = f.loc(hb.terminator());
        const iv_ty = f.ty(hb.first + p.iv_idx);
        const reach: i128 = p.factor - 1;
        const least: i128 = if (p.signed) -(@as(i128, 1) << @intCast(iv_ty.bits() - 1)) + reach else reach;

        try b.start(x.pre);
        b.at(at_loc);
        const incoming = try a.alloc(Value, hb.params);
        for (incoming, 0..) |*v, k| v.* = try b.param(f.ty(hb.first + @as(u32, @intCast(k))));
        const bound = map[p.bound];
        const room = try b.icmp(if (p.signed) .sge else .uge, bound, try b.iconst(iv_ty, least));
        const limit = try b.binary(.sub, bound, try b.iconst(iv_ty, reach));
        try b.condBr(room, .{ .block = x.head, .args = incoming }, .{ .block = fresh[p.header], .args = incoming });

        try b.start(x.head);
        b.at(at_loc);
        const uparams = try a.alloc(Value, hb.params);
        for (uparams, 0..) |*v, k| v.* = try b.param(f.ty(hb.first + @as(u32, @intCast(k))));
        const fits = try b.icmp(if (p.signed) .slt else .ult, uparams[p.iv_idx], limit);
        try b.condBr(fits, .{ .block = x.body }, .{ .block = fresh[p.header], .args = uparams });

        try b.start(x.body);
        const cur = try a.dupe(Value, uparams);
        const back = f.succ(f.terminator(p.latch), 0);
        for (0..p.factor) |_| {
            @memcpy(iter_map, map);
            for (0..hb.params) |k| iter_map[hb.first + k] = cur[k];
            for (p.body) |bb| {
                const block = f.blocks[bb];
                for (block.first..block.terminator()) |n| {
                    const v: Value = @intCast(n);
                    iter_map[v] = try simplify.copyMapped(a, b, f, v, iter_map, &scratch);
                    try facts.emit(b, f, v, iter_map[v]);
                }
            }
            for (0..hb.params) |k| cur[k] = iter_map[back.args[k]];
        }
        b.at(at_loc);
        try b.br(.{ .block = x.head, .args = cur });
        b.at(0);
        report.runtime_loops += 1;
    }
    return try b.finish();
}

pub fn runtimeFunction(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, opts: RuntimeOptions, report: ?*Report) Error!bool {
    return runtimeFunctionWith(gpa, a, m, none, f, opts, .empty, report);
}

pub fn runtimeFunctionWith(gpa: Allocator, a: Allocator, m: *const Module, fn_sym: SymbolId, f: *Function, opts: RuntimeOptions, dq: discipline.Query, report: ?*Report) Error!bool {
    const tree = try dom.Tree.init(a, f);
    const forest = try loops.find(a, f, &tree) orelse return false;
    const home = try a.alloc(BlockId, f.instCount());
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));
    const uses = try f.useCounts(a);

    var plans: std.ArrayList(RuntimePlan) = .empty;
    var growth: u32 = 0;
    for (0..forest.headers.len) |l| {
        if (try planRuntime(a, f, &forest, home, uses, @intCast(l), opts, &growth, fn_sym, dq)) |p| {
            try plans.append(a, p);
        }
    }
    if (plans.items.len == 0) return false;
    var b = Builder.init(a);
    var one: Report = .{};
    var settled = try rewriteRuntime(a, m, &b, f, &tree, plans.items, &one);
    try f.assign(gpa, &settled);
    if (report) |r| r.add(one);
    return true;
}

pub fn runtimeModule(gpa: Allocator, m: *Module, opts: RuntimeOptions, report: ?*Report) Error!void {
    return runtimeModuleWith(gpa, m, opts, .empty, report);
}

pub fn runtimeModuleWith(gpa: Allocator, m: *Module, opts: RuntimeOptions, dq: discipline.Query, report: ?*Report) Error!void {
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    for (m.symbols.items, 0..) |s, sym_idx| {
        if (s.kind != .function or s.def == none) continue;
        _ = scratch.clearRetainingCapacityLimit(4 << 20);
        _ = try strengthReduceFunction(gpa, a, m, &m.bodies.items[s.def], report);
        _ = scratch.clearRetainingCapacityLimit(4 << 20);
        const sym: SymbolId = if (dq.m != null) @intCast(sym_idx) else none;
        _ = try runtimeFunctionWith(gpa, a, m, sym, &m.bodies.items[s.def], opts, dq, report);
    }
}

pub fn mergeLinearFunction(gpa: Allocator, a: Allocator, m: *const Module, f: *Function) Error!bool {
    if (f.blockCount() <= 1) return false;
    const tree = try dom.Tree.init(a, f);
    var b = Builder.init(a);
    var report: simplify.Report = .{};
    var settled = try simplify.fuseTail(a, m, &b, f, &tree, &report) orelse return false;
    try f.assign(gpa, &settled);
    return true;
}
