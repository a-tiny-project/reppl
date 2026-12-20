const std = @import("std");
const alloc_arena = @import("alloc_arena");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const simplify = @import("simplify.zig");

const Allocator = std.mem.Allocator;
const Module = module_mod.Module;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Builder = builder_mod.Builder;
const Base = simplify.Base;
const LoopMem = simplify.LoopMem;
const none = function_mod.none;

pub const Error = builder_mod.Error;

pub const Report = struct {
    sunk: u32 = 0,
};

fn domLca(tree: *const dom.Tree, x: BlockId, y: BlockId) BlockId {
    var rx = tree.rank[x];
    var ry = tree.rank[y];
    while (rx != ry) {
        if (rx > ry) rx = tree.idom[rx] else ry = tree.idom[ry];
    }
    return tree.order[rx];
}

const conflict: BlockId = none - 1;

fn followsUsers(f: *const Function, i: Value) bool {
    const o = f.op(i);
    return o.isCore() and o != .proj and o.effect() == .pure and !f.isGuarded(i);
}

fn addressMoves(f: *const Function, home: []const BlockId, use_count: []const u32, blk: BlockId, v: Value, depth: u32) bool {
    if (home[v] != blk) return true;
    const o = f.op(v);
    if (o == .param or o == .iconst or o == .fconst or o == .slot_addr or o == .symbol_addr) return true;
    if (depth != 0 and o == .ptr_add and f.op(f.b(v)) == .iconst) return addressMoves(f, home, use_count, blk, f.a(v), depth - 1);
    if (!followsUsers(f, v)) return true;
    if (use_count[v] != 1) return !isScale(f, v);
    if (depth == 0) return false;
    var uit = f.uses(v);
    while (uit.next()) |u| {
        if (!addressMoves(f, home, use_count, blk, u, depth - 1)) return false;
    }
    return true;
}

fn isScale(f: *const Function, v: Value) bool {
    const o = f.op(v);
    if (o != .shl and o != .mul) return false;
    const k = f.b(v);
    if (f.op(k) != .iconst) return false;
    const c = f.iconstValue(k);
    return if (o == .shl) c <= 3 else c == 2 or c == 4 or c == 8;
}

fn noteSunkOperands(f: *const Function, i: Value, to: BlockId, sunk_uses: []u32, follow: []BlockId) void {
    var uit = f.uses(i);
    while (uit.next()) |v| {
        sunk_uses[v] += 1;
        if (follow[v] == none) follow[v] = to else if (follow[v] != to) follow[v] = conflict;
    }
}

fn mergeMem(a: Allocator, into: *LoopMem, from: *const LoopMem) Allocator.Error!void {
    into.has_call_or_atomic = into.has_call_or_atomic or from.has_call_or_atomic;
    into.writes_unknown = into.writes_unknown or from.writes_unknown;
    into.writes_data = into.writes_data or from.writes_data;
    into.writes_param = into.writes_param or from.writes_param;
    var it = from.written_slots.keyIterator();
    while (it.next()) |k| try into.written_slots.put(a, k.*, {});
    try into.write_addrs.appendSlice(a, from.write_addrs.items);
}

const SinkMarks = struct {
    ahead: []u32,
    between: []u32,
    stamp: u32 = 0,
    work: std.ArrayList(BlockId) = .empty,

    fn init(a: Allocator, blocks: usize) Allocator.Error!SinkMarks {
        const all = try a.alloc(u32, blocks * 2);
        @memset(all, 0);
        return .{ .ahead = all[0..blocks], .between = all[blocks..] };
    }

    fn reach(self: *SinkMarks, a: Allocator, f: *const Function, start: BlockId, stop: BlockId, avoid: BlockId, warm_only: bool, exits: bool) Allocator.Error!bool {
        self.stamp += 1;
        const stamp = self.stamp;
        const seen = self.ahead;
        self.work.clearRetainingCapacity();
        var cur: ?BlockId = start;
        while (cur) |blk| : (cur = self.work.pop()) {
            const term = f.terminator(blk);
            if (exits and blk != start and f.succCount(term) == 0) return true;
            var sit = f.successors(term);
            while (sit.next()) |e| {
                if (e.block == stop) return true;
                if (e.block == avoid or seen[e.block] == stamp) continue;
                if (warm_only and f.blocks[e.block].cold) continue;
                seen[e.block] = stamp;
                try self.work.append(a, e.block);
            }
        }
        return false;
    }

    fn region(self: *SinkMarks, a: Allocator, f: *const Function, pred_start: []const u32, preds: []const BlockId, from: BlockId, to: BlockId) Allocator.Error!void {
        self.stamp += 1;
        const stamp = self.stamp;
        self.work.clearRetainingCapacity();
        var cur: ?BlockId = from;
        while (cur) |blk| : (cur = self.work.pop()) {
            var sit = f.successors(f.terminator(blk));
            while (sit.next()) |e| {
                if (e.block == from or e.block == to or self.ahead[e.block] == stamp) continue;
                self.ahead[e.block] = stamp;
                try self.work.append(a, e.block);
            }
        }
        for (preds[pred_start[to]..pred_start[to + 1]]) |p| {
            if (self.ahead[p] != stamp or self.between[p] == stamp) continue;
            self.between[p] = stamp;
            try self.work.append(a, p);
        }
        while (self.work.pop()) |blk| {
            for (preds[pred_start[blk]..pred_start[blk + 1]]) |p| {
                if (self.ahead[p] != stamp or self.between[p] == stamp) continue;
                self.between[p] = stamp;
                try self.work.append(a, p);
            }
        }
    }
};

const SinkPath = struct {
    ok: bool,
    to: BlockId = none,
    mem: LoopMem = .{},
};

const scratch_retain_limit: usize = 1 << 20;

pub fn functionInPlace(gpa: Allocator, scratch: *alloc_arena.Bump, m: *const Module, b: *Builder, f: *Function, report: ?*Report) Error!bool {
    if (f.blockCount() < 2) return false;
    _ = scratch.clearRetainingCapacityLimit(scratch_retain_limit);
    const a = scratch.allocator();
    const tree = try dom.Tree.init(a, f);
    var one: Report = .{};
    defer if (report) |r| {
        r.* = one;
    };
    if (!try sinkBuild(a, m, b, f, &tree, &one)) return false;
    try b.finishInto(gpa, f);
    return true;
}

pub fn function(gpa: Allocator, m: *const Module, b: *Builder, f: *const Function, report: ?*Report) Error!?Function {
    if (f.blockCount() < 2) return null;
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const tree = try dom.Tree.init(a, f);
    var one: Report = .{};
    defer if (report) |r| {
        r.* = one;
    };
    if (!try sinkBuild(a, m, b, f, &tree, &one)) return null;
    return try b.finishWith(gpa);
}

fn sinkBuild(a: Allocator, m: *const Module, b: *Builder, f: *const Function, tree: *const dom.Tree, report: *Report) Error!bool {
    const blocks = f.blockCount();
    const insts = f.instCount();
    const home = try a.alloc(BlockId, insts);
    @memset(home, none);
    for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));

    const target = try a.alloc(BlockId, insts);
    @memset(target, none);
    const use_count = try a.alloc(u32, insts);
    @memset(use_count, 0);
    var any = false;
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.end()) |n| {
            var uit = f.uses(@intCast(n));
            while (uit.next()) |v| {
                use_count[v] += 1;
                if (f.op(v) != .load) continue;
                const t = target[v];
                if (t == home[v]) continue;
                if (blk == home[v]) {
                    target[v] = blk;
                    continue;
                }
                target[v] = if (t == none) blk else domLca(tree, t, blk);
                any = true;
            }
        }
    }
    if (!any) return false;

    const pred_start = try a.alloc(u32, blocks + 1);
    @memset(pred_start, 0);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| pred_start[e.block + 1] += 1;
    }
    for (0..blocks) |k| pred_start[k + 1] += pred_start[k];
    const preds = try a.alloc(BlockId, pred_start[blocks]);
    const fill = try a.dupe(u32, pred_start[0..blocks]);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            preds[fill[e.block]] = blk;
            fill[e.block] += 1;
        }
    }

    const sunk_uses = try a.alloc(u32, insts);
    @memset(sunk_uses, 0);
    const follow = try a.alloc(BlockId, insts);
    @memset(follow, none);
    var marks = try SinkMarks.init(a, blocks);
    var bases: []Base = &.{};
    const slot_escaped = try a.alloc(bool, f.slots.len);
    @memset(slot_escaped, true);
    var paths: std.AutoHashMapUnmanaged(u64, SinkPath) = .empty;
    var moved: u32 = 0;

    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        var tail: LoopMem = .{};
        var tail_from: Value = bb.terminator();
        var n = bb.terminator();
        while (n > bb.first + bb.params) {
            n -= 1;
            const i: Value = @intCast(n);
            if (f.op(i) != .load) {
                if (sunk_uses[i] != 0 and sunk_uses[i] == use_count[i] and follow[i] != conflict and followsUsers(f, i)) {
                    target[i] = follow[i];
                    noteSunkOperands(f, i, follow[i], sunk_uses, follow);
                }
                continue;
            }
            const lca = target[i];
            target[i] = none;
            if (lca == none or lca == blk or f.isGuarded(i) or !tree.dominates(blk, lca)) continue;
            if (!addressMoves(f, home, use_count, blk, f.a(i), 4)) continue;
            const flags = f.memFlags(i);
            if (flags.ordering != .plain or flags.@"volatile") continue;
            const key = (@as(u64, blk) << 32) | lca;
            const path = try paths.getOrPut(a, key);
            if (!path.found_existing) {
                path.value_ptr.* = .{ .ok = false };
                var to = lca;
                while (to != blk and try marks.reach(a, f, to, to, blk, false, false)) to = tree.order[tree.idom[tree.rank[to]]];
                if (to == blk) continue;
                const skips = try marks.reach(a, f, blk, blk, to, true, true);
                if (!skips) continue;
                path.value_ptr.to = to;
                if (bases.len == 0) {
                    bases = try a.alloc(Base, insts);
                    @memset(bases, .{});
                    simplify.computeBases(m, f, tree, bases, null);
                }
                try marks.region(a, f, pred_start, preds, blk, to);
                for (f.blocks, 0..) |rb, rblk| {
                    if (marks.between[rblk] != marks.stamp) continue;
                    for (rb.first + rb.params..rb.end()) |rn| try simplify.noteMemEffect(a, m, f, @intCast(rn), bases, &path.value_ptr.mem);
                }
                path.value_ptr.ok = true;
            }
            if (!path.value_ptr.ok) continue;
            const to = path.value_ptr.to;
            while (tail_from > i + 1) {
                tail_from -= 1;
                try simplify.noteMemEffect(a, m, f, tail_from, bases, &tail);
            }
            const ab = bases[f.a(i)];
            var mem: LoopMem = .{};
            try mergeMem(a, &mem, &path.value_ptr.mem);
            try mergeMem(a, &mem, &tail);
            if (!simplify.isLoadNonAliased(m, none, f.a(i), ab, slot_escaped, &mem, .empty)) continue;
            target[i] = to;
            noteSunkOperands(f, i, to, sunk_uses, follow);
            moved += 1;
        }
    }
    if (moved == 0) return false;

    const sunk_into = try a.alloc(std.ArrayList(Value), blocks);
    @memset(sunk_into, .empty);
    for (tree.order) |blk| {
        const bb = f.blocks[blk];
        for (bb.first + bb.params..bb.terminator()) |n| {
            const i: Value = @intCast(n);
            if (target[i] != none) try sunk_into[target[i]].append(a, i);
        }
    }

    b.begin(m, f.sig);
    const fresh = try a.alloc(BlockId, blocks);
    @memset(fresh, none);
    for (tree.order) |blk| fresh[blk] = try b.block();
    for (f.slots) |sl| _ = try b.slot(sl.size, sl.align_log2);
    const map = try a.alloc(Value, insts);
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;
    var dests: std.ArrayList(BlockId) = .empty;
    for (tree.order) |blk| {
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| map[n] = try b.param(f.ty(@intCast(n)));
        for (sunk_into[blk].items) |i| map[i] = try simplify.copyMapped(a, b, f, i, map, &scratch);
        for (old.first + old.params..old.terminator()) |n| {
            const i: Value = @intCast(n);
            if (target[i] != none) continue;
            map[i] = try simplify.copyMapped(a, b, f, i, map, &scratch);
        }
        const term = old.terminator();
        dests.clearRetainingCapacity();
        var sit = f.successors(term);
        while (sit.next()) |e| try dests.append(a, fresh[e.block]);
        try simplify.emitTerminator(a, b, f, term, map, dests.items, &scratch);
    }
    for (f.facts) |stated| {
        if (map[stated.value] != none) try b.fact(map[stated.value], stated.fact);
    }
    report.sunk = moved;
    return true;
}
