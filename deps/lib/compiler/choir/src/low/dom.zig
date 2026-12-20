const std = @import("std");
const function_mod = @import("function.zig");

const Allocator = std.mem.Allocator;
const Function = function_mod.Function;
const BlockId = function_mod.BlockId;
const none = function_mod.none;

pub const Tree = struct {
    order: []BlockId,
    rank: []u32,
    idom: []u32,
    enter: []u32,
    leave: []u32,
    has_retreating: bool = true,

    pub fn init(gpa: Allocator, f: *const Function) Allocator.Error!Tree {
        const n = f.blockCount();
        if (n == 1) {
            const order = try gpa.alloc(BlockId, 1);
            errdefer gpa.free(order);
            const rank = try gpa.alloc(u32, 1);
            errdefer gpa.free(rank);
            const idom = try gpa.alloc(u32, 1);
            errdefer gpa.free(idom);
            const enter = try gpa.alloc(u32, 1);
            errdefer gpa.free(enter);
            const leave = try gpa.alloc(u32, 1);
            errdefer gpa.free(leave);
            order[0] = 0;
            rank[0] = 0;
            idom[0] = 0;
            enter[0] = 0;
            leave[0] = 0;
            return .{
                .order = order,
                .rank = rank,
                .idom = idom,
                .enter = enter,
                .leave = leave,
                .has_retreating = f.succCount(f.terminator(0)) != 0,
            };
        }
        const small_blocks = 128;
        const small_edges = 256;
        const rank = try gpa.alloc(u32, n);
        errdefer gpa.free(rank);
        @memset(rank, none);

        const Frame = struct { block: BlockId, next: u32, succ_start: u32, count: u32, s0: BlockId, s1: BlockId };
        var stack_buf: [small_blocks]Frame = undefined;
        const stack_owned = n > small_blocks;
        const stack_mem = if (stack_owned) try gpa.alloc(Frame, n) else stack_buf[0..n];
        defer if (stack_owned) gpa.free(stack_mem);
        var stack_len: usize = 0;

        var order_buf: [small_blocks]BlockId = undefined;
        const order_owned = n > small_blocks;
        const order_tmp = if (order_owned) try gpa.alloc(BlockId, n) else order_buf[0..n];
        defer if (order_owned) gpa.free(order_tmp);
        var order_len: usize = 0;

        {
            var succ_buf: std.ArrayList(BlockId) = .empty;
            defer succ_buf.deinit(gpa);
            const pushBlock = struct {
                fn go(alloc: Allocator, func: *const Function, st: []Frame, slen: *usize, sb: *std.ArrayList(BlockId), blk: BlockId) Allocator.Error!void {
                    const term = func.terminator(blk);
                    var count: u32 = 0;
                    var start: u32 = none;
                    var s0: BlockId = 0;
                    var s1: BlockId = 0;
                    switch (func.op(term)) {
                        .br => {
                            count = 1;
                            s0 = func.edgeAt(func.a(term)).block;
                        },
                        .cond_br => {
                            count = 2;
                            const base = func.b(term);
                            const e0 = func.edgeAt(base);
                            s0 = e0.block;
                            s1 = func.edgeAt(base + 2 + @as(u32, @intCast(e0.args.len))).block;
                        },
                        .@"switch" => {
                            count = func.extra[func.b(term)] + 1;
                            start = @intCast(sb.items.len);
                            try sb.ensureUnusedCapacity(alloc, count);
                            var sit = func.successors(term);
                            while (sit.next()) |e| sb.appendAssumeCapacity(e.block);
                        },
                        else => {},
                    }
                    st[slen.*] = .{ .block = blk, .next = 0, .succ_start = start, .count = count, .s0 = s0, .s1 = s1 };
                    slen.* += 1;
                }
            }.go;
            try pushBlock(gpa, f, stack_mem, &stack_len, &succ_buf, 0);
            rank[0] = 0;
            while (stack_len != 0) {
                const top = &stack_mem[stack_len - 1];
                if (top.next < top.count) {
                    const idx = top.count - 1 - top.next;
                    const s = if (top.succ_start != none)
                        succ_buf.items[top.succ_start + idx]
                    else if (idx == 0)
                        top.s0
                    else
                        top.s1;
                    top.next += 1;
                    if (rank[s] == none) {
                        rank[s] = 0;
                        try pushBlock(gpa, f, stack_mem, &stack_len, &succ_buf, s);
                    }
                    continue;
                }
                if (top.succ_start != none) succ_buf.shrinkRetainingCapacity(top.succ_start);
                order_tmp[order_len] = top.block;
                order_len += 1;
                stack_len -= 1;
            }
        }
        const reachable: u32 = @intCast(order_len);
        const order = try gpa.alloc(BlockId, reachable);
        errdefer gpa.free(order);
        for (0..reachable) |k| order[k] = order_tmp[reachable - 1 - k];
        @memset(rank, none);
        for (order, 0..) |blk, k| rank[blk] = @intCast(k);

        var starts_buf: [small_blocks + 1]u32 = undefined;
        const starts_owned = reachable > small_blocks;
        const starts = if (starts_owned) try gpa.alloc(u32, reachable + 1) else starts_buf[0 .. reachable + 1];
        defer if (starts_owned) gpa.free(starts);
        @memset(starts, 0);
        for (order) |blk| {
            var it = f.successors(f.terminator(blk));
            while (it.next()) |e| starts[rank[e.block] + 1] += 1;
        }
        for (1..reachable + 1) |k| starts[k] += starts[k - 1];
        const total_edges = starts[reachable];
        var preds_buf: [small_edges]u32 = undefined;
        const preds_owned = total_edges > small_edges;
        const preds = if (preds_owned) try gpa.alloc(u32, total_edges) else preds_buf[0..total_edges];
        defer if (preds_owned) gpa.free(preds);
        var fill_buf: [small_blocks]u32 = undefined;
        const fill_owned = reachable > small_blocks;
        const fill = if (fill_owned) try gpa.alloc(u32, reachable) else fill_buf[0..reachable];
        defer if (fill_owned) gpa.free(fill);
        @memcpy(fill, starts[0..reachable]);
        var has_retreating = false;
        for (order, 0..) |blk, k| {
            var it = f.successors(f.terminator(blk));
            while (it.next()) |e| {
                const s = rank[e.block];
                if (k >= s) has_retreating = true;
                preds[fill[s]] = @intCast(k);
                fill[s] += 1;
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
                for (preds[starts[k]..starts[k + 1]]) |p| {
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
            if (!has_retreating) break;
        }

        const enter = try gpa.alloc(u32, reachable);
        errdefer gpa.free(enter);
        const leave = try gpa.alloc(u32, reachable);
        errdefer gpa.free(leave);
        @memset(leave, 0);
        var k: u32 = reachable;
        while (k > 1) {
            k -= 1;
            leave[idom[k]] += leave[k] + 1;
        }
        @memset(fill, 0);
        enter[0] = 0;
        for (1..reachable) |c| {
            const parent = idom[c];
            enter[c] = enter[parent] + 1 + fill[parent];
            fill[parent] += leave[c] + 1;
        }
        for (0..reachable) |c| leave[c] += enter[c];

        return .{ .order = order, .rank = rank, .idom = idom, .enter = enter, .leave = leave, .has_retreating = has_retreating };
    }

    pub fn deinit(self: *Tree, gpa: Allocator) void {
        gpa.free(self.order);
        gpa.free(self.rank);
        gpa.free(self.idom);
        gpa.free(self.enter);
        gpa.free(self.leave);
        self.* = undefined;
    }

    pub fn reaches(self: *const Tree, blk: BlockId) bool {
        return self.rank[blk] != none;
    }

    pub fn dominates(self: *const Tree, x: BlockId, y: BlockId) bool {
        const p = self.rank[x];
        const q = self.rank[y];
        return self.enter[p] <= self.enter[q] and self.enter[q] <= self.leave[p];
    }

    pub fn retreats(self: *const Tree, from: BlockId, to: BlockId) bool {
        return self.rank[from] >= self.rank[to];
    }

    pub fn reducible(self: *const Tree, f: *const Function) bool {
        if (!self.has_retreating) return true;
        for (self.order) |blk| {
            var it = f.successors(f.terminator(blk));
            while (it.next()) |e| {
                if (self.retreats(blk, e.block) and !self.dominates(e.block, blk)) return false;
            }
        }
        return true;
    }
};
