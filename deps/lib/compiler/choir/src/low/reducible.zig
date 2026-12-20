const std = @import("std");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const fact_mod = @import("fact/root.zig");

const Allocator = std.mem.Allocator;
const Module = module_mod.Module;
const Function = function_mod.Function;
const Inst = function_mod.Inst;
const Block = function_mod.Block;
const Slot = function_mod.Slot;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const Error = builder_mod.Error || error{IrreducibleLimit};

pub const Options = struct {
    max_splits: u32 = 1024,
    max_blocks: u32 = 65536,
};

pub const Report = struct {
    splits: u32 = 0,
    cloned_blocks: u32 = 0,
    inserted_params: u32 = 0,
    changed: bool = false,

    pub fn add(self: *Report, other: Report) void {
        self.splits += other.splits;
        self.cloned_blocks += other.cloned_blocks;
        self.inserted_params += other.inserted_params;
        self.changed = self.changed or other.changed;
    }
};

pub fn isReducible(gpa: Allocator, f: *const Function) Allocator.Error!bool {
    var tree = try dom.Tree.init(gpa, f);
    defer tree.deinit(gpa);
    return tree.reducible(f);
}

fn cloneFunction(gpa: Allocator, f: *const Function) Allocator.Error!Function {
    var insts: std.MultiArrayList(Inst) = .{};
    errdefer insts.deinit(gpa);
    try insts.ensureTotalCapacity(gpa, f.insts.len);
    for (0..f.insts.len) |k| insts.appendAssumeCapacity(f.insts.get(k));
    const extra = try gpa.dupe(u32, f.extra);
    errdefer gpa.free(extra);
    const blocks = try gpa.dupe(Block, f.blocks);
    errdefer gpa.free(blocks);
    const slots = try gpa.dupe(Slot, f.slots);
    errdefer gpa.free(slots);
    const facts = try gpa.dupe(fact_mod.Stated, f.facts);
    errdefer gpa.free(facts);
    const locs = try gpa.dupe(function_mod.Loc, f.locs);
    errdefer gpa.free(locs);
    return .{
        .sig = f.sig,
        .insts = insts.toOwnedSlice(),
        .extra = extra,
        .blocks = blocks,
        .slots = slots,
        .facts = facts,
        .locs = locs,
    };
}

const IrreducibleScc = struct {
    in_s: []bool,
    entries: []BlockId,

    fn deinit(self: *IrreducibleScc, gpa: Allocator) void {
        gpa.free(self.in_s);
        gpa.free(self.entries);
    }
};

const FullPreds = struct {
    starts: []u32,
    items: []BlockId,

    fn init(gpa: Allocator, f: *const Function, tree: *const dom.Tree) Allocator.Error!FullPreds {
        const n = f.blockCount();
        const starts = try gpa.alloc(u32, n + 1);
        errdefer gpa.free(starts);
        @memset(starts, 0);
        for (tree.order) |blk| {
            var it = f.successors(f.terminator(blk));
            while (it.next()) |e| starts[e.block + 1] += 1;
        }
        for (1..n + 1) |k| starts[k] += starts[k - 1];
        const items = try gpa.alloc(BlockId, starts[n]);
        errdefer gpa.free(items);
        const fill = try gpa.dupe(u32, starts[0..n]);
        defer gpa.free(fill);
        for (tree.order) |blk| {
            var it = f.successors(f.terminator(blk));
            while (it.next()) |e| {
                items[fill[e.block]] = blk;
                fill[e.block] += 1;
            }
        }
        return .{ .starts = starts, .items = items };
    }

    fn deinit(self: *FullPreds, gpa: Allocator) void {
        gpa.free(self.starts);
        gpa.free(self.items);
    }

    fn of(self: *const FullPreds, blk: BlockId) []const BlockId {
        return self.items[self.starts[blk]..self.starts[blk + 1]];
    }
};

fn findIrreducibleScc(gpa: Allocator, f: *const Function, tree: *const dom.Tree) Allocator.Error!?IrreducibleScc {
    const n = f.blockCount();
    var preds = try FullPreds.init(gpa, f, tree);
    defer preds.deinit(gpa);

    var queue: std.ArrayList([]BlockId) = .empty;
    defer {
        for (queue.items) |sub| gpa.free(sub);
        queue.deinit(gpa);
    }
    try queue.append(gpa, try gpa.dupe(BlockId, tree.order));

    const in_sub = try gpa.alloc(bool, n);
    defer gpa.free(in_sub);
    const index = try gpa.alloc(u32, n);
    defer gpa.free(index);
    const lowlink = try gpa.alloc(u32, n);
    defer gpa.free(lowlink);
    const on_stack = try gpa.alloc(bool, n);
    defer gpa.free(on_stack);
    const in_comp = try gpa.alloc(bool, n);
    defer gpa.free(in_comp);

    var tarjan_stack: std.ArrayList(BlockId) = .empty;
    defer tarjan_stack.deinit(gpa);
    var dfs_stack: std.ArrayList(struct { blk: BlockId, next: u32 }) = .empty;
    defer dfs_stack.deinit(gpa);
    var comp: std.ArrayList(BlockId) = .empty;
    defer comp.deinit(gpa);
    var entries: std.ArrayList(BlockId) = .empty;
    defer entries.deinit(gpa);

    var head: usize = 0;
    while (head < queue.items.len) : (head += 1) {
        const sub = queue.items[head];
        @memset(in_sub, false);
        for (sub) |b| in_sub[b] = true;
        @memset(index, none);
        @memset(lowlink, none);
        @memset(on_stack, false);
        tarjan_stack.clearRetainingCapacity();
        var next_index: u32 = 0;

        for (sub) |start| {
            if (index[start] != none) continue;
            dfs_stack.clearRetainingCapacity();
            index[start] = next_index;
            lowlink[start] = next_index;
            next_index += 1;
            try tarjan_stack.append(gpa, start);
            on_stack[start] = true;
            try dfs_stack.append(gpa, .{ .blk = start, .next = 0 });

            while (dfs_stack.items.len != 0) {
                const top = &dfs_stack.items[dfs_stack.items.len - 1];
                const v = top.blk;
                const term = f.terminator(v);
                const count = f.succCount(term);
                if (top.next < count) {
                    const w = f.succ(term, top.next).block;
                    top.next += 1;
                    if (!in_sub[w]) continue;
                    if (index[w] == none) {
                        index[w] = next_index;
                        lowlink[w] = next_index;
                        next_index += 1;
                        try tarjan_stack.append(gpa, w);
                        on_stack[w] = true;
                        try dfs_stack.append(gpa, .{ .blk = w, .next = 0 });
                    } else if (on_stack[w]) {
                        lowlink[v] = @min(lowlink[v], index[w]);
                    }
                    continue;
                }
                _ = dfs_stack.pop();
                if (dfs_stack.items.len != 0) {
                    const parent = dfs_stack.items[dfs_stack.items.len - 1].blk;
                    lowlink[parent] = @min(lowlink[parent], lowlink[v]);
                }
                if (lowlink[v] == index[v]) {
                    comp.clearRetainingCapacity();
                    while (true) {
                        const w = tarjan_stack.pop().?;
                        on_stack[w] = false;
                        try comp.append(gpa, w);
                        if (w == v) break;
                    }
                    if (comp.items.len < 2) continue;
                    @memset(in_comp, false);
                    for (comp.items) |b| in_comp[b] = true;
                    entries.clearRetainingCapacity();
                    for (comp.items) |b| {
                        var is_entry = b == 0;
                        if (!is_entry) {
                            for (preds.of(b)) |p| {
                                if (!in_comp[p]) {
                                    is_entry = true;
                                    break;
                                }
                            }
                        }
                        if (is_entry) try entries.append(gpa, b);
                    }
                    if (entries.items.len >= 2) {
                        return .{
                            .in_s = try gpa.dupe(bool, in_comp),
                            .entries = try gpa.dupe(BlockId, entries.items),
                        };
                    }
                    if (entries.items.len == 1) {
                        const header = entries.items[0];
                        const peeled = try gpa.alloc(BlockId, comp.items.len - 1);
                        errdefer gpa.free(peeled);
                        var k: usize = 0;
                        for (comp.items) |b| {
                            if (b == header) continue;
                            peeled[k] = b;
                            k += 1;
                        }
                        try queue.append(gpa, peeled);
                    }
                }
            }
        }
    }
    return null;
}

fn reachableWithout(
    gpa: Allocator,
    f: *const Function,
    in_s: []const bool,
    entries: []const BlockId,
    header: BlockId,
    in_r: []bool,
) Allocator.Error!struct { insts: u64, blocks: u32 } {
    @memset(in_r, false);
    var stack: std.ArrayList(BlockId) = .empty;
    defer stack.deinit(gpa);
    for (entries) |e| {
        if (e == header or in_r[e]) continue;
        in_r[e] = true;
        try stack.append(gpa, e);
    }
    var insts: u64 = 0;
    var blocks: u32 = 0;
    while (stack.items.len != 0) {
        const u = stack.pop().?;
        insts += f.blocks[u].count;
        blocks += 1;
        var it = f.successors(f.terminator(u));
        while (it.next()) |e| {
            const v = e.block;
            if (v == header or !in_s[v] or in_r[v]) continue;
            in_r[v] = true;
            try stack.append(gpa, v);
        }
    }
    return .{ .insts = insts, .blocks = blocks };
}

const GraphDom = struct {
    order: []u32,
    rank: []u32,
    idom: []u32,
    pred_starts: []u32,
    preds: []u32,

    fn init(gpa: Allocator, n: u32, succ_starts: []const u32, succ_targets: []const u32) Allocator.Error!GraphDom {
        const rank = try gpa.alloc(u32, n);
        errdefer gpa.free(rank);
        @memset(rank, none);
        var order: std.ArrayList(u32) = .empty;
        errdefer order.deinit(gpa);
        {
            var stack: std.ArrayList(struct { blk: u32, next: u32 }) = .empty;
            defer stack.deinit(gpa);
            try stack.append(gpa, .{ .blk = 0, .next = 0 });
            rank[0] = 0;
            while (stack.items.len != 0) {
                const top = &stack.items[stack.items.len - 1];
                const base = succ_starts[top.blk];
                const count = succ_starts[top.blk + 1] - base;
                if (top.next < count) {
                    const s = succ_targets[base + count - 1 - top.next];
                    top.next += 1;
                    if (rank[s] == none) {
                        rank[s] = 0;
                        try stack.append(gpa, .{ .blk = s, .next = 0 });
                    }
                    continue;
                }
                try order.append(gpa, top.blk);
                _ = stack.pop();
            }
        }
        std.mem.reverse(u32, order.items);
        const reachable: u32 = @intCast(order.items.len);
        @memset(rank, none);
        for (order.items, 0..) |blk, k| rank[blk] = @intCast(k);

        const pred_starts = try gpa.alloc(u32, reachable + 1);
        errdefer gpa.free(pred_starts);
        @memset(pred_starts, 0);
        for (order.items) |blk| {
            for (succ_targets[succ_starts[blk]..succ_starts[blk + 1]]) |s| {
                pred_starts[rank[s] + 1] += 1;
            }
        }
        for (1..reachable + 1) |k| pred_starts[k] += pred_starts[k - 1];
        const preds = try gpa.alloc(u32, pred_starts[reachable]);
        errdefer gpa.free(preds);
        const fill = try gpa.dupe(u32, pred_starts[0..reachable]);
        defer gpa.free(fill);
        for (order.items, 0..) |blk, k| {
            for (succ_targets[succ_starts[blk]..succ_starts[blk + 1]]) |s| {
                const r = rank[s];
                preds[fill[r]] = @intCast(k);
                fill[r] += 1;
            }
        }

        const idom = try gpa.alloc(u32, reachable);
        errdefer gpa.free(idom);
        @memset(idom, none);
        idom[0] = 0;
        var changed = true;
        while (changed) {
            changed = false;
            for (1..reachable) |k| {
                var best: u32 = none;
                for (preds[pred_starts[k]..pred_starts[k + 1]]) |p| {
                    if (idom[p] == none) continue;
                    if (best == none) {
                        best = p;
                        continue;
                    }
                    var x = p;
                    var y = best;
                    while (x != y) {
                        while (x > y) x = idom[x];
                        while (y > x) y = idom[y];
                    }
                    best = x;
                }
                if (best != idom[k]) {
                    idom[k] = best;
                    changed = true;
                }
            }
        }

        return .{
            .order = try order.toOwnedSlice(gpa),
            .rank = rank,
            .idom = idom,
            .pred_starts = pred_starts,
            .preds = preds,
        };
    }

    fn deinit(self: *GraphDom, gpa: Allocator) void {
        gpa.free(self.order);
        gpa.free(self.rank);
        gpa.free(self.idom);
        gpa.free(self.pred_starts);
        gpa.free(self.preds);
    }

    fn idomBlock(self: *const GraphDom, blk: u32) u32 {
        return self.order[self.idom[self.rank[blk]]];
    }
};

fn splitOnce(
    gpa: Allocator,
    m: *const Module,
    f: *const Function,
    old_tree: *const dom.Tree,
    in_s: []const bool,
    in_r: []const bool,
    report: *Report,
) Error!Function {
    const n = f.blockCount();
    const clone_of = try gpa.alloc(u32, n);
    defer gpa.free(clone_of);
    @memset(clone_of, none);
    var clone_list: std.ArrayList(BlockId) = .empty;
    defer clone_list.deinit(gpa);
    for (old_tree.order) |b| {
        if (!in_r[b]) continue;
        clone_of[b] = n + @as(u32, @intCast(clone_list.items.len));
        try clone_list.append(gpa, b);
    }
    const n_new: u32 = n + @as(u32, @intCast(clone_list.items.len));

    var checker = fact_mod.Checker.init(gpa);
    defer checker.deinit();
    const fact_report = try checker.function(m, f);
    const keep_derived_facts = fact_report.refusal == null;

    const block_of = try gpa.alloc(BlockId, f.instCount());
    defer gpa.free(block_of);
    for (f.blocks, 0..) |blk, bid| {
        @memset(block_of[blk.first..blk.end()], @intCast(bid));
    }

    const esc_index = try gpa.alloc(u32, f.instCount());
    defer gpa.free(esc_index);
    @memset(esc_index, none);
    var esc_vals: std.ArrayList(Value) = .empty;
    defer esc_vals.deinit(gpa);
    for (old_tree.order) |w| {
        if (in_r[w]) continue;
        const blk = f.blocks[w];
        for (blk.first..blk.end()) |k| {
            var it = f.uses(@intCast(k));
            while (it.next()) |v| {
                const def_b = block_of[v];
                if (!in_r[def_b] or esc_index[v] != none) continue;
                esc_index[v] = @intCast(esc_vals.items.len);
                try esc_vals.append(gpa, v);
            }
        }
    }

    const succ_starts = try gpa.alloc(u32, n_new + 1);
    defer gpa.free(succ_starts);
    @memset(succ_starts, 0);
    for (0..n_new) |nb_usize| {
        const nb: u32 = @intCast(nb_usize);
        const orig_b: BlockId = if (nb < n) nb else clone_list.items[nb - n];
        if (nb < n and !old_tree.reaches(orig_b)) {
            succ_starts[nb + 1] = succ_starts[nb];
            continue;
        }
        succ_starts[nb + 1] = succ_starts[nb] + f.succCount(f.terminator(orig_b));
    }
    const succ_targets = try gpa.alloc(u32, succ_starts[n_new]);
    defer gpa.free(succ_targets);
    for (0..n_new) |nb_usize| {
        const nb: u32 = @intCast(nb_usize);
        const orig_b: BlockId = if (nb < n) nb else clone_list.items[nb - n];
        if (nb < n and !old_tree.reaches(orig_b)) continue;
        const term = f.terminator(orig_b);
        const count = f.succCount(term);
        const base = succ_starts[nb];
        for (0..count) |k| {
            const old_t = f.succ(term, @intCast(k)).block;
            succ_targets[base + k] = redirectTarget(n, in_s, in_r, clone_of, nb, old_t);
        }
    }

    var new_dom = try GraphDom.init(gpa, n_new, succ_starts, succ_targets);
    defer new_dom.deinit(gpa);
    const r_count = new_dom.order.len;

    const extra_params = try gpa.alloc(std.ArrayList(u32), n_new);
    defer {
        for (extra_params) |*list| list.deinit(gpa);
        gpa.free(extra_params);
    }
    @memset(extra_params, .empty);

    if (esc_vals.items.len != 0) {
        const df = try gpa.alloc(std.ArrayList(u32), r_count);
        defer {
            for (df) |*list| list.deinit(gpa);
            gpa.free(df);
        }
        @memset(df, .empty);

        for (0..r_count) |rk| {
            const ps = new_dom.preds[new_dom.pred_starts[rk]..new_dom.pred_starts[rk + 1]];
            if (ps.len < 2) continue;
            const idom_k = new_dom.idom[rk];
            for (ps) |p| {
                var runner = p;
                while (runner != idom_k) : (runner = new_dom.idom[runner]) {
                    const list = &df[runner];
                    if (std.mem.indexOfScalar(u32, list.items, @intCast(rk)) == null) {
                        try list.append(gpa, @intCast(rk));
                    }
                }
            }
        }

        const in_work = try gpa.alloc(bool, r_count);
        defer gpa.free(in_work);
        const has_phi = try gpa.alloc(bool, r_count);
        defer gpa.free(has_phi);
        var work: std.ArrayList(u32) = .empty;
        defer work.deinit(gpa);

        for (esc_vals.items, 0..) |v, e_idx| {
            const u = block_of[v];
            const u_clone = clone_of[u];
            @memset(in_work, false);
            @memset(has_phi, false);
            work.clearRetainingCapacity();
            for ([_]u32{ u, u_clone }) |seed| {
                const sr = new_dom.rank[seed];
                if (sr == none or in_work[sr]) continue;
                in_work[sr] = true;
                try work.append(gpa, sr);
            }
            while (work.items.len != 0) {
                const xr = work.pop().?;
                for (df[xr].items) |yr| {
                    if (has_phi[yr]) continue;
                    const y = new_dom.order[yr];
                    if (y >= n or in_r[y] or y == u or !old_tree.dominates(u, y)) continue;
                    has_phi[yr] = true;
                    try extra_params[y].append(gpa, @intCast(e_idx));
                    if (!in_work[yr]) {
                        in_work[yr] = true;
                        try work.append(gpa, yr);
                    }
                }
            }
        }
    }

    var b = Builder.init(gpa);
    defer b.deinit();
    b.begin(m, f.sig);
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);

    const new_block_id = try gpa.alloc(BlockId, n_new);
    defer gpa.free(new_block_id);
    @memset(new_block_id, none);
    for (new_dom.order) |nb| {
        new_block_id[nb] = try b.block();
    }

    const orig_map = try gpa.alloc(Value, f.instCount());
    defer gpa.free(orig_map);
    @memset(orig_map, none);
    const clone_map = try gpa.alloc(Value, f.instCount());
    defer gpa.free(clone_map);
    @memset(clone_map, none);

    var phi_map: std.AutoHashMapUnmanaged(u64, Value) = .empty;
    defer phi_map.deinit(gpa);

    var mapped_ops: std.ArrayList(Value) = .empty;
    defer mapped_ops.deinit(gpa);
    var edge_args: std.ArrayList(Value) = .empty;
    defer edge_args.deinit(gpa);
    var cases: std.ArrayList(builder_mod.Case) = .empty;
    defer cases.deinit(gpa);
    var inserted_params: u32 = 0;

    const Resolver = struct {
        n: u32,
        in_r: []const bool,
        clone_of: []const u32,
        block_of: []const BlockId,
        esc_index: []const u32,
        orig_map: []const Value,
        clone_map: []const Value,
        new_dom: *const GraphDom,
        phi_map: *const std.AutoHashMapUnmanaged(u64, Value),

        fn key(nb: u32, e_idx: u32) u64 {
            return (@as(u64, nb) << 32) | e_idx;
        }

        fn resolve(self: *const @This(), nb: u32, old_v: Value) Value {
            const def_b = self.block_of[old_v];
            if (!self.in_r[def_b]) return self.orig_map[old_v];
            if (nb < self.n and self.in_r[nb]) return self.orig_map[old_v];
            if (nb >= self.n) return self.clone_map[old_v];
            const e_idx = self.esc_index[old_v];
            const u_clone = self.clone_of[def_b];
            var cur_b = nb;
            while (true) {
                if (self.phi_map.get(key(cur_b, e_idx))) |pv| return pv;
                if (cur_b == def_b) return self.orig_map[old_v];
                if (cur_b == u_clone) return self.clone_map[old_v];
                const parent = self.new_dom.idomBlock(cur_b);
                if (parent == cur_b) unreachable;
                cur_b = parent;
            }
        }
    };

    const resolver: Resolver = .{
        .n = n,
        .in_r = in_r,
        .clone_of = clone_of,
        .block_of = block_of,
        .esc_index = esc_index,
        .orig_map = orig_map,
        .clone_map = clone_map,
        .new_dom = &new_dom,
        .phi_map = &phi_map,
    };

    for (new_dom.order) |nb| {
        const is_clone = nb >= n;
        const orig_b: BlockId = if (is_clone) clone_list.items[nb - n] else nb;
        const dst_map = if (is_clone) clone_map else orig_map;
        try b.start(new_block_id[nb]);
        if (f.blocks[orig_b].cold) b.markCold(new_block_id[nb]);
        const blk = f.blocks[orig_b];

        for (blk.first..blk.first + blk.params) |k| {
            const i: Value = @intCast(k);
            b.at(f.loc(i));
            const pv = try b.param(f.ty(i));
            dst_map[i] = pv;
            if (f.fact(i)) |st| try b.fact(pv, st);
        }
        b.at(0);
        for (extra_params[nb].items) |e_idx| {
            const orig_v = esc_vals.items[e_idx];
            const pv = try b.param(f.ty(orig_v));
            try phi_map.put(gpa, Resolver.key(nb, e_idx), pv);
            if (keep_derived_facts) {
                if (checker.known.items[orig_v]) |known_fact| {
                    try b.fact(pv, known_fact);
                }
            }
            inserted_params += 1;
        }

        for (blk.first + blk.params..blk.end()) |k| {
            const i: Value = @intCast(k);
            b.at(f.loc(i));
            const inst = f.inst(i);
            const o = inst.op;
            if (!o.isCore()) {
                mapped_ops.clearRetainingCapacity();
                for (f.operandList(i)) |u| try mapped_ops.append(gpa, resolver.resolve(nb, u));
                const off = try b.words(mapped_ops.items);
                const nv = try b.emit(.{ .op = o, .ty = inst.ty, .aux = inst.aux, .a = off, .b = inst.b });
                dst_map[i] = nv;
                if (f.fact(i)) |st| try b.fact(nv, st);
                continue;
            }
            switch (o.shape()) {
                .leaf => {
                    const nv = try b.emit(inst);
                    dst_map[i] = nv;
                    if (f.fact(i)) |st| try b.fact(nv, st);
                },
                .unary, .proj => {
                    var copy = inst;
                    copy.a = resolver.resolve(nb, inst.a);
                    const nv = try b.emit(copy);
                    dst_map[i] = nv;
                    if (f.fact(i)) |st| try b.fact(nv, st);
                },
                .binary => {
                    var copy = inst;
                    copy.a = resolver.resolve(nb, inst.a);
                    copy.b = resolver.resolve(nb, inst.b);
                    const nv = try b.emit(copy);
                    dst_map[i] = nv;
                    if (f.fact(i)) |st| try b.fact(nv, st);
                },
                .list => {
                    mapped_ops.clearRetainingCapacity();
                    for (f.operandList(i)) |u| try mapped_ops.append(gpa, resolver.resolve(nb, u));
                    for (f.extraTail(i)) |w| try mapped_ops.append(gpa, w);
                    const off = try b.words(mapped_ops.items);
                    const nv = try b.emit(.{ .op = o, .ty = inst.ty, .aux = inst.aux, .a = off, .b = inst.b });
                    dst_map[i] = nv;
                    if (f.fact(i)) |st| try b.fact(nv, st);
                },
                .call => {
                    mapped_ops.clearRetainingCapacity();
                    try mapped_ops.append(gpa, f.extra[inst.a]);
                    for (f.operandList(i)) |u| try mapped_ops.append(gpa, resolver.resolve(nb, u));
                    const off = try b.words(mapped_ops.items);
                    const nv = try b.emit(.{ .op = o, .ty = inst.ty, .aux = inst.aux, .a = off, .b = inst.b });
                    dst_map[i] = nv;
                    if (f.fact(i)) |st| try b.fact(nv, st);
                },
                .br => {
                    const e = f.succ(i, 0);
                    const target_nb = redirectTarget(n, in_s, in_r, clone_of, nb, e.block);
                    edge_args.clearRetainingCapacity();
                    try fillEdgeArgs(gpa, &edge_args, nb, e.args, extra_params[target_nb].items, esc_vals.items, &resolver);
                    try b.br(.{ .block = new_block_id[target_nb], .args = edge_args.items });
                },
                .cond_br => {
                    const cond = resolver.resolve(nb, inst.a);
                    const e0 = f.succ(i, 0);
                    const e1 = f.succ(i, 1);
                    const t0 = redirectTarget(n, in_s, in_r, clone_of, nb, e0.block);
                    const t1 = redirectTarget(n, in_s, in_r, clone_of, nb, e1.block);
                    edge_args.clearRetainingCapacity();
                    try fillEdgeArgs(gpa, &edge_args, nb, e0.args, extra_params[t0].items, esc_vals.items, &resolver);
                    const split_at = edge_args.items.len;
                    try fillEdgeArgs(gpa, &edge_args, nb, e1.args, extra_params[t1].items, esc_vals.items, &resolver);
                    try b.condBr(
                        cond,
                        .{ .block = new_block_id[t0], .args = edge_args.items[0..split_at] },
                        .{ .block = new_block_id[t1], .args = edge_args.items[split_at..] },
                    );
                },
                .switch_ => {
                    const sel = resolver.resolve(nb, inst.a);
                    const count = f.succCount(i);
                    edge_args.clearRetainingCapacity();
                    cases.clearRetainingCapacity();
                    const spans = try gpa.alloc([2]usize, count);
                    defer gpa.free(spans);
                    const targets = try gpa.alloc(BlockId, count);
                    defer gpa.free(targets);
                    for (0..count) |s_idx| {
                        const e = f.succ(i, @intCast(s_idx));
                        const t_nb = redirectTarget(n, in_s, in_r, clone_of, nb, e.block);
                        targets[s_idx] = new_block_id[t_nb];
                        const start = edge_args.items.len;
                        try fillEdgeArgs(gpa, &edge_args, nb, e.args, extra_params[t_nb].items, esc_vals.items, &resolver);
                        spans[s_idx] = .{ start, edge_args.items.len };
                    }
                    for (1..count) |s_idx| {
                        try cases.append(gpa, .{
                            .value = f.caseValue(i, @intCast(s_idx - 1)),
                            .target = .{ .block = targets[s_idx], .args = edge_args.items[spans[s_idx][0]..spans[s_idx][1]] },
                        });
                    }
                    try b.switch_(
                        sel,
                        .{ .block = targets[0], .args = edge_args.items[spans[0][0]..spans[0][1]] },
                        cases.items,
                    );
                },
            }
        }
        b.at(0);
    }

    report.splits += 1;
    report.cloned_blocks += @intCast(clone_list.items.len);
    report.inserted_params += inserted_params;
    report.changed = true;
    return b.finish();
}

fn fillEdgeArgs(
    gpa: Allocator,
    out: *std.ArrayList(Value),
    nb: u32,
    args: []const Value,
    extra: []const u32,
    esc_vals: []const Value,
    resolver: anytype,
) Allocator.Error!void {
    for (args) |u| try out.append(gpa, resolver.resolve(nb, u));
    for (extra) |e_idx| try out.append(gpa, resolver.resolve(nb, esc_vals[e_idx]));
}

fn redirectTarget(
    n: u32,
    in_s: []const bool,
    in_r: []const bool,
    clone_of: []const u32,
    from_nb: u32,
    old_target: BlockId,
) u32 {
    if (from_nb < n) {
        if (!in_s[from_nb] and in_r[old_target]) return clone_of[old_target];
        return old_target;
    }
    if (in_r[old_target]) return clone_of[old_target];
    return old_target;
}

pub fn function(gpa: Allocator, m: *const Module, f: *const Function, options: Options, report: *Report) Error!Function {
    report.* = .{};
    var cur = try cloneFunction(gpa, f);
    errdefer cur.deinit(gpa);

    while (true) {
        var tree = try dom.Tree.init(gpa, &cur);
        defer tree.deinit(gpa);
        if (tree.reducible(&cur)) return cur;
        if (report.splits >= options.max_splits or cur.blockCount() >= options.max_blocks) {
            return error.IrreducibleLimit;
        }
        var scc = (try findIrreducibleScc(gpa, &cur, &tree)) orelse return cur;
        defer scc.deinit(gpa);

        const in_r = try gpa.alloc(bool, cur.blockCount());
        defer gpa.free(in_r);
        var best_header: BlockId = scc.entries[0];
        var best_insts: u64 = std.math.maxInt(u64);
        var best_blocks: u32 = std.math.maxInt(u32);
        for (scc.entries) |candidate| {
            const cost = try reachableWithout(gpa, &cur, scc.in_s, scc.entries, candidate, in_r);
            const better = cost.insts < best_insts or
                (cost.insts == best_insts and cost.blocks < best_blocks) or
                (cost.insts == best_insts and cost.blocks == best_blocks and tree.rank[candidate] < tree.rank[best_header]);
            if (better) {
                best_header = candidate;
                best_insts = cost.insts;
                best_blocks = cost.blocks;
            }
        }
        _ = try reachableWithout(gpa, &cur, scc.in_s, scc.entries, best_header, in_r);
        if (cur.blockCount() + best_blocks > options.max_blocks) return error.IrreducibleLimit;

        const next = try splitOnce(gpa, m, &cur, &tree, scc.in_s, in_r, report);
        cur.deinit(gpa);
        cur = next;
    }
}

pub fn module(gpa: Allocator, m: *Module, options: Options, report: *Report) Error!void {
    report.* = .{};
    for (m.symbols.items, 0..) |s, k| {
        if (s.kind != .function or s.def == none) continue;
        const body = &m.bodies.items[s.def];
        if (try isReducible(gpa, body)) continue;
        var one: Report = .{};
        const out = try function(gpa, m, body, options, &one);
        m.replace(@intCast(k), out);
        report.add(one);
    }
}
