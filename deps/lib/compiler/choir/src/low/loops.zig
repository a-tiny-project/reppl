const std = @import("std");
const op_mod = @import("op.zig");
const function_mod = @import("function.zig");
const dom = @import("dom.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const IntCond = op_mod.IntCond;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const none = function_mod.none;

pub const Forest = struct {
    pred_start: []u32,
    preds: []BlockId,
    headers: []BlockId,
    header_loop: []u32,
    member_start: []u32,
    member_blocks: []BlockId,
    natural: []bool,
    innermost: []u32,
    parent: []u32,
    depth: []u32,

    pub fn predecessors(self: *const Forest, blk: BlockId) []const BlockId {
        return self.preds[self.pred_start[blk]..self.pred_start[blk + 1]];
    }

    pub fn blockDepth(self: *const Forest, blk: BlockId) u32 {
        const l = self.innermost[blk];
        return if (l == none) 0 else self.depth[l];
    }

    pub fn loopBlocks(self: *const Forest, l: u32) []const BlockId {
        return self.member_blocks[self.member_start[l]..self.member_start[l + 1]];
    }

    pub fn loopSize(self: *const Forest, l: u32) u32 {
        return self.member_start[l + 1] - self.member_start[l];
    }

    pub fn contains(self: *const Forest, l: u32, blk: BlockId) bool {
        if (!self.natural[l]) return false;
        var cur = self.innermost[blk];
        while (cur != none) : (cur = self.parent[cur]) {
            if (cur == l) return true;
        }
        return false;
    }
};

pub fn find(arena: Allocator, f: *const Function, tree: *const dom.Tree) Allocator.Error!?Forest {
    const blocks = f.blockCount();
    if (blocks < 2 or !tree.has_retreating) return null;
    var has_backedge = false;
    outer: for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            if (tree.dominates(e.block, blk)) {
                has_backedge = true;
                break :outer;
            }
        }
    }
    if (!has_backedge) return null;
    const pred_start = try arena.alloc(u32, blocks + 1);
    @memset(pred_start, 0);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| pred_start[e.block + 1] += 1;
    }
    for (1..blocks + 1) |k| pred_start[k] += pred_start[k - 1];
    const preds = try arena.alloc(BlockId, pred_start[blocks]);
    const fill = try arena.dupe(u32, pred_start[0..blocks]);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            preds[fill[e.block]] = blk;
            fill[e.block] += 1;
        }
    }
    const header_loop = try arena.alloc(u32, blocks);
    @memset(header_loop, none);
    var headers: std.ArrayList(BlockId) = .empty;
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            if (tree.dominates(e.block, blk) and header_loop[e.block] == none) {
                header_loop[e.block] = @intCast(headers.items.len);
                try headers.append(arena, e.block);
            }
        }
    }
    const loop_count = headers.items.len;

    const member_start = try arena.alloc(u32, loop_count + 1);
    var member_blocks: std.ArrayList(BlockId) = .empty;
    const natural = try arena.alloc(bool, loop_count);
    const sizes = try arena.alloc(u32, loop_count);
    const seen = try arena.alloc(u32, blocks);
    @memset(seen, none);
    var stack: std.ArrayList(BlockId) = .empty;
    for (headers.items, 0..) |h, li| {
        const l: u32 = @intCast(li);
        const start_idx: u32 = @intCast(member_blocks.items.len);
        member_start[l] = start_idx;
        if (h == 0) {
            natural[l] = false;
            sizes[l] = 0;
            continue;
        }
        natural[l] = true;
        seen[h] = l;
        try member_blocks.append(arena, h);
        stack.clearRetainingCapacity();
        for (preds[pred_start[h]..pred_start[h + 1]]) |p| {
            if (tree.dominates(h, p) and seen[p] != l) {
                seen[p] = l;
                try member_blocks.append(arena, p);
                try stack.append(arena, p);
            }
        }
        while (stack.pop()) |u| {
            for (preds[pred_start[u]..pred_start[u + 1]]) |p| {
                if (!tree.dominates(h, p)) {
                    natural[l] = false;
                    stack.clearRetainingCapacity();
                    break;
                }
                if (seen[p] != l) {
                    seen[p] = l;
                    try member_blocks.append(arena, p);
                    try stack.append(arena, p);
                }
            }
        }
        if (!natural[l]) {
            member_blocks.shrinkRetainingCapacity(start_idx);
            sizes[l] = 0;
        } else {
            sizes[l] = @as(u32, @intCast(member_blocks.items.len)) - start_idx;
        }
    }
    member_start[loop_count] = @intCast(member_blocks.items.len);

    const innermost = try arena.alloc(u32, blocks);
    @memset(innermost, none);
    for (0..loop_count) |li| {
        const l: u32 = @intCast(li);
        if (!natural[l]) continue;
        for (member_blocks.items[member_start[l]..member_start[l + 1]]) |blk| {
            const best = innermost[blk];
            if (best == none or sizes[l] < sizes[best]) innermost[blk] = l;
        }
    }
    const parent = try arena.alloc(u32, loop_count);
    @memset(parent, none);
    for (0..loop_count) |pi| {
        const p: u32 = @intCast(pi);
        if (!natural[p]) continue;
        for (member_blocks.items[member_start[p]..member_start[p + 1]]) |blk| {
            const child = header_loop[blk];
            if (child == none or child == p or !natural[child]) continue;
            const best = parent[child];
            if (best == none or sizes[p] < sizes[best]) parent[child] = p;
        }
    }
    const depth = try arena.alloc(u32, loop_count);
    @memset(depth, 0);
    for (0..loop_count) |l| {
        if (!natural[l]) continue;
        var d: u32 = 1;
        var p = parent[l];
        while (p != none) : (p = parent[p]) d += 1;
        depth[l] = d;
    }
    return .{
        .pred_start = pred_start,
        .preds = preds,
        .headers = headers.items,
        .header_loop = header_loop,
        .member_start = member_start,
        .member_blocks = member_blocks.items,
        .natural = natural,
        .innermost = innermost,
        .parent = parent,
        .depth = depth,
    };
}

pub const DeadLoop = struct {
    loop: u32,
    header: BlockId,
    exit: BlockId,
    exit_args: []const Value,
};

fn isLoopInvariant(f: *const Function, forest: *const Forest, home: []const BlockId, l: u32, v: Value) bool {
    return f.op(v) == .iconst or !forest.contains(l, home[v]);
}

fn stepOf(f: *const Function, v: Value, p: Value) ?i128 {
    const ty = f.ty(p);
    if (ty == .ptr) {
        if (f.op(v) != .ptr_add or f.a(v) != p or f.op(f.b(v)) != .iconst) return null;
        const s: i128 = function_mod.signExtend(f.iconstValue(f.b(v)), f.ty(f.b(v)));
        return if (s == 0 or s == std.math.minInt(i64)) null else s;
    }
    if (!ty.isInt() or ty == .i1) return null;
    const s_min: i128 = -(@as(i128, 1) << @intCast(ty.bits() - 1));
    return switch (f.op(v)) {
        .add => blk: {
            const c = if (f.a(v) == p and f.op(f.b(v)) == .iconst)
                f.b(v)
            else if (f.b(v) == p and f.op(f.a(v)) == .iconst)
                f.a(v)
            else
                break :blk null;
            const s: i128 = function_mod.signExtend(f.iconstValue(c), ty);
            break :blk if (s == 0 or s == s_min) null else s;
        },
        .sub => blk: {
            if (f.a(v) != p or f.op(f.b(v)) != .iconst) break :blk null;
            const c: i128 = function_mod.signExtend(f.iconstValue(f.b(v)), ty);
            break :blk if (c == 0 or c == s_min) null else -c;
        },
        else => null,
    };
}

fn directBoundOk(f: *const Function, ty: Type, s_step: i128, cc: IntCond, bound: Value) bool {
    if (ty == .ptr) {
        return (s_step == 1 and cc == .ult) or (s_step == -1 and cc == .ugt);
    }
    if (!ty.isInt() or ty == .i1) return false;
    const u_max: i128 = @intCast(ty.mask());
    const s_min: i128 = -(@as(i128, 1) << @intCast(ty.bits() - 1));
    const s_max: i128 = (@as(i128, 1) << @intCast(ty.bits() - 1)) - 1;
    if (s_step == 1 and (cc == .ult or cc == .slt)) return true;
    if (s_step == -1 and (cc == .ugt or cc == .sgt)) return true;
    if (f.op(bound) != .iconst) return false;
    const u_b: i128 = @intCast(f.iconstValue(bound) & ty.mask());
    const s_b: i128 = function_mod.signExtend(f.iconstValue(bound), ty);
    if (s_step > 0) {
        return switch (cc) {
            .ult => u_b == 0 or (u_b - 1) + s_step <= u_max,
            .ule => u_b + s_step <= u_max,
            .slt => s_b == s_min or (s_b - 1) + s_step <= s_max,
            .sle => s_b + s_step <= s_max,
            else => false,
        };
    }
    return switch (cc) {
        .ugt => u_b == u_max or (u_b + 1) + s_step >= 0,
        .uge => u_b + s_step >= 0,
        .sgt => s_b == s_max or (s_b + 1) + s_step >= s_min,
        .sge => s_b + s_step >= s_min,
        else => false,
    };
}

fn conditionBoundsIv(
    f: *const Function,
    forest: *const Forest,
    home: []const BlockId,
    l: u32,
    raw_cond: Value,
    raw_cont: bool,
    iv: Value,
    s_step: i128,
    ty: Type,
) bool {
    var cond = raw_cond;
    var cont = raw_cont;
    var hops: u8 = 0;
    while (hops < 2 and f.op(cond) == .xor and f.ty(cond) == .i1) : (hops += 1) {
        const xa = f.a(cond);
        const xb = f.b(cond);
        if (f.op(xb) == .iconst and (f.iconstValue(xb) & 1) == 1) {
            cond = xa;
            cont = !cont;
        } else if (f.op(xa) == .iconst and (f.iconstValue(xa) & 1) == 1) {
            cond = xb;
            cont = !cont;
        } else break;
    }
    if (f.op(cond) != .icmp or f.ty(f.a(cond)) != ty) return false;
    var cc = f.intCond(cond);
    if (!cont) cc = cc.inverted();
    const lhs = f.a(cond);
    const rhs = f.b(cond);
    if (lhs == iv and isLoopInvariant(f, forest, home, l, rhs)) {
        if (directBoundOk(f, ty, s_step, cc, rhs)) return true;
    } else if (rhs == iv and isLoopInvariant(f, forest, home, l, lhs)) {
        if (directBoundOk(f, ty, s_step, cc.swapped(), lhs)) return true;
    }
    if (!ty.isInt() or ty == .i1) return false;
    var sub_v: Value = none;
    var c_v: Value = none;
    var sub_cc = cc;
    if (f.op(lhs) == .sub and f.op(rhs) == .iconst) {
        sub_v = lhs;
        c_v = rhs;
    } else if (f.op(rhs) == .sub and f.op(lhs) == .iconst) {
        sub_v = rhs;
        c_v = lhs;
        sub_cc = cc.swapped();
    } else return false;
    const u_c: i128 = @intCast(f.iconstValue(c_v) & ty.mask());
    if (s_step > 0 and f.b(sub_v) == iv and isLoopInvariant(f, forest, home, l, f.a(sub_v))) {
        return (sub_cc == .uge and u_c >= s_step) or (sub_cc == .ugt and u_c + 1 >= s_step);
    }
    if (s_step < 0 and f.a(sub_v) == iv and isLoopInvariant(f, forest, home, l, f.b(sub_v))) {
        return (sub_cc == .uge and u_c >= -s_step) or (sub_cc == .ugt and u_c + 1 >= -s_step);
    }
    return false;
}

pub fn isCounted(f: *const Function, forest: *const Forest, home: []const BlockId, l: u32) bool {
    if (!forest.natural[l]) return false;
    const h = forest.headers[l];
    const hb = f.blocks[h];
    if (hb.params == 0) return false;

    var has_hdr_test = false;
    var hdr_cond: Value = none;
    var hdr_cont = false;
    const hterm = hb.terminator();
    if (f.op(hterm) == .cond_br) {
        const in0 = forest.contains(l, f.succ(hterm, 0).block);
        const in1 = forest.contains(l, f.succ(hterm, 1).block);
        if (in0 != in1) {
            has_hdr_test = true;
            hdr_cond = f.a(hterm);
            hdr_cont = in0;
        }
    }

    var back_edges: u32 = 0;
    var sole_latch: BlockId = none;
    var sole_edge: function_mod.Edge = .{ .block = none, .args = &.{} };
    for (forest.loopBlocks(l)) |blk| {
        var sit = f.successors(f.terminator(blk));
        while (sit.next()) |e| {
            if (e.block == h) {
                back_edges += 1;
                sole_latch = blk;
                sole_edge = e;
            }
        }
    }
    if (back_edges == 0) return false;

    var has_latch_test = false;
    var latch_cond: Value = none;
    var latch_cont = false;
    if (back_edges == 1) {
        const lterm = f.terminator(sole_latch);
        if (f.op(lterm) == .cond_br) {
            const b0 = f.succ(lterm, 0).block;
            const b1 = f.succ(lterm, 1).block;
            if (b0 == h and !forest.contains(l, b1)) {
                has_latch_test = true;
                latch_cond = f.a(lterm);
                latch_cont = true;
            } else if (b1 == h and !forest.contains(l, b0)) {
                has_latch_test = true;
                latch_cond = f.a(lterm);
                latch_cont = false;
            }
        }
    }
    if (!has_hdr_test and !has_latch_test) return false;

    for (0..hb.params) |pidx| {
        const p: Value = hb.first + @as(u32, @intCast(pidx));
        const ty = f.ty(p);
        if (ty != .ptr and (!ty.isInt() or ty == .i1)) continue;
        var common_step: ?i128 = null;
        var ok = true;
        outer: for (forest.loopBlocks(l)) |blk| {
            var sit = f.successors(f.terminator(blk));
            while (sit.next()) |e| {
                if (e.block != h) continue;
                const st = stepOf(f, e.args[pidx], p) orelse {
                    ok = false;
                    break :outer;
                };
                if (common_step) |cs| {
                    if (cs != st) {
                        ok = false;
                        break :outer;
                    }
                } else {
                    common_step = st;
                }
            }
        }
        if (!ok or common_step == null) continue;
        const step = common_step.?;
        if (has_hdr_test and conditionBoundsIv(f, forest, home, l, hdr_cond, hdr_cont, p, step, ty)) return true;
        if (has_latch_test) {
            const back_arg = sole_edge.args[pidx];
            if (conditionBoundsIv(f, forest, home, l, latch_cond, latch_cont, back_arg, step, ty)) return true;
            if (conditionBoundsIv(f, forest, home, l, latch_cond, latch_cont, p, step, ty)) return true;
        }
    }
    return false;
}

pub fn isCountedTree(f: *const Function, forest: *const Forest, home: []const BlockId, l: u32) bool {
    if (!isCounted(f, forest, home, l)) return false;
    const h = forest.headers[l];
    for (forest.loopBlocks(l)) |blk| {
        if (blk == h) continue;
        const inner = forest.header_loop[blk];
        if (inner != none and (!forest.natural[inner] or !isCounted(f, forest, home, inner))) return false;
    }
    return true;
}

pub fn allLoopsCounted(a: Allocator, f: *const Function) Allocator.Error!bool {
    if (f.blockCount() == 0) return true;
    if (f.blockCount() == 1) return f.succCount(f.terminator(0)) == 0;
    const tree = try dom.Tree.init(a, f);
    if (!tree.has_retreating) return true;
    if (!tree.reducible(f)) return false;
    const forest = (try find(a, f, &tree)) orelse return false;
    const home = try a.alloc(BlockId, f.instCount());
    @memset(home, none);
    for (f.blocks, 0..) |bb, id| @memset(home[bb.first..bb.end()], @intCast(id));
    for (0..forest.headers.len) |li| {
        const l: u32 = @intCast(li);
        if (!forest.natural[l] or !isCounted(f, &forest, home, l)) return false;
    }
    return true;
}

pub fn defaultHasOutsideUse(f: *const Function, tree: *const dom.Tree, forest: *const Forest, home: []const BlockId, l: u32) bool {
    for (tree.order) |other| {
        if (forest.contains(l, other)) continue;
        const ob = f.blocks[other];
        for (ob.first + ob.params..ob.end()) |n| {
            var uit = f.uses(@intCast(n));
            while (uit.next()) |u| {
                if (forest.contains(l, home[u])) return true;
            }
        }
    }
    return false;
}

pub fn findDeadLoops(
    a: Allocator,
    f: *const Function,
    tree: *const dom.Tree,
    forest: *const Forest,
    home: []const BlockId,
    ctx: anytype,
    comptime allowInst: fn (@TypeOf(ctx), BlockId, Value) bool,
    comptime hasOutsideUse: fn (@TypeOf(ctx), *const Forest, []const BlockId, u32) bool,
) Allocator.Error![]DeadLoop {
    if (!tree.reducible(f) or forest.headers.len == 0) return &.{};
    const loop_count = forest.headers.len;
    const order = try a.alloc(u32, loop_count);
    for (0..loop_count) |li| order[li] = @intCast(li);
    std.mem.sort(u32, order, forest.depth, struct {
        fn less(depths: []const u32, x: u32, y: u32) bool {
            return depths[x] < depths[y];
        }
    }.less);

    const blocks = f.blockCount();
    const claimed = try a.alloc(bool, blocks);
    @memset(claimed, false);
    const is_exit = try a.alloc(bool, blocks);
    @memset(is_exit, false);
    var out: std.ArrayList(DeadLoop) = .empty;

    for (order) |l| {
        if (!forest.natural[l]) continue;
        const h = forest.headers[l];
        if (h == 0 or claimed[h] or is_exit[h]) continue;
        if (!isCountedTree(f, forest, home, l)) continue;

        var exit: BlockId = none;
        var exit_args: []const Value = &.{};
        var ok = true;
        for (forest.loopBlocks(l)) |blk| {
            if (claimed[blk] or is_exit[blk]) {
                ok = false;
                break;
            }
            const bb = f.blocks[blk];
            for (bb.first + bb.params..bb.terminator()) |n| {
                if (!allowInst(ctx, blk, @intCast(n))) {
                    ok = false;
                    break;
                }
            }
            if (!ok) break;
            const term = bb.terminator();
            if (f.isGuarded(term)) {
                ok = false;
                break;
            }
            switch (f.op(term)) {
                .br, .cond_br, .@"switch" => {},
                else => {
                    ok = false;
                    break;
                },
            }
            var sit = f.successors(term);
            while (sit.next()) |e| {
                if (forest.contains(l, e.block)) continue;
                if (exit == none) {
                    if (claimed[e.block]) {
                        ok = false;
                        break;
                    }
                    for (e.args) |arg| {
                        if (forest.contains(l, home[arg])) {
                            ok = false;
                            break;
                        }
                    }
                    if (!ok) break;
                    exit = e.block;
                    exit_args = e.args;
                } else {
                    if (e.block != exit or e.args.len != exit_args.len) {
                        ok = false;
                        break;
                    }
                    for (e.args, exit_args) |ea, xa| {
                        if (ea != xa) {
                            ok = false;
                            break;
                        }
                    }
                    if (!ok) break;
                }
            }
            if (!ok) break;
        }
        if (!ok or exit == none) continue;
        if (hasOutsideUse(ctx, forest, home, l)) continue;
        for (forest.loopBlocks(l)) |blk| claimed[blk] = true;
        is_exit[exit] = true;
        try out.append(a, .{
            .loop = l,
            .header = h,
            .exit = exit,
            .exit_args = exit_args,
        });
    }
    return out.items;
}
