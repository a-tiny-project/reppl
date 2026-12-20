const std = @import("std");
const low = @import("low");

const Allocator = std.mem.Allocator;
const Function = low.Function;
const BlockId = low.BlockId;
const none = low.none;

pub const Error = Allocator.Error || error{Irreducible};

pub const FrameKind = enum(u8) {
    block,
    loop,
    if_,
    switch_arm,
    epilogue,
};

pub const Frame = struct {
    kind: FrameKind,
    target: BlockId = none,
    fallthrough_barrier: bool = false,
    used: bool = false,
    has_outer_br: bool = false,
};

pub const Context = struct {
    frames: std.ArrayList(Frame) = .empty,
    last_popped: Frame = .{ .kind = .block },

    pub fn deinit(self: *Context, gpa: Allocator) void {
        self.frames.deinit(gpa);
    }

    pub fn push(self: *Context, gpa: Allocator, frame: Frame) Allocator.Error!void {
        try self.frames.append(gpa, frame);
    }

    pub fn pop(self: *Context) void {
        self.last_popped = self.frames.pop().?;
    }

    pub fn markBranch(self: *Context, depth: u32) void {
        const idx = self.frames.items.len - 1 - depth;
        self.frames.items[idx].used = true;
        var k: usize = idx + 1;
        while (k < self.frames.items.len) : (k += 1) {
            self.frames.items[k].has_outer_br = true;
        }
    }

    pub fn fallthroughTarget(self: *const Context) ?BlockId {
        var i = self.frames.items.len;
        while (i > 0) {
            i -= 1;
            const f = self.frames.items[i];
            switch (f.kind) {
                .block => return f.target,
                .if_ => if (f.fallthrough_barrier) return null,
                .loop, .switch_arm, .epilogue => return null,
            }
        }
        return null;
    }

    pub fn depthOf(self: *const Context, target: BlockId) ?u32 {
        var i = self.frames.items.len;
        while (i > 0) {
            i -= 1;
            const f = self.frames.items[i];
            if ((f.kind == .block or f.kind == .loop) and f.target == target) {
                return @intCast(self.frames.items.len - 1 - i);
            }
        }
        return null;
    }

    pub fn depthOfArm(self: *const Context, arm_id: u32) ?u32 {
        var i = self.frames.items.len;
        while (i > 0) {
            i -= 1;
            const f = self.frames.items[i];
            if (f.kind == .switch_arm and f.target == arm_id) {
                return @intCast(self.frames.items.len - 1 - i);
            }
        }
        return null;
    }
};

pub const Branch = union(enum) {
    jump: u32,
    inline_tree: BlockId,
};

pub const Stats = struct {
    blocks_opened: u32 = 0,
    loops_opened: u32 = 0,
    inlined_blocks: u32 = 0,
    br_count: u32 = 0,
    br_if_count: u32 = 0,
    br_table_count: u32 = 0,
    dispatcher_loops: u32 = 0,
};

pub const Plan = struct {
    dom: low.dom.Tree,
    is_loop_header: []bool,
    is_merge: []bool,
    merge_starts: []u32,
    merge_children: []BlockId,

    pub fn init(gpa: Allocator, f: *const Function) Error!Plan {
        var tree = try low.dom.Tree.init(gpa, f);
        errdefer tree.deinit(gpa);
        if (!tree.reducible(f)) return error.Irreducible;

        const n = f.blockCount();
        const is_loop_header = try gpa.alloc(bool, n);
        errdefer gpa.free(is_loop_header);
        @memset(is_loop_header, false);

        const forward_preds = try gpa.alloc(u32, n);
        defer gpa.free(forward_preds);
        @memset(forward_preds, 0);

        for (tree.order) |u| {
            var it = f.successors(f.terminator(u));
            while (it.next()) |e| {
                const v = e.block;
                if (tree.dominates(v, u)) {
                    is_loop_header[v] = true;
                } else {
                    forward_preds[v] += 1;
                }
            }
        }

        const is_merge = try gpa.alloc(bool, n);
        errdefer gpa.free(is_merge);
        for (0..n) |k| is_merge[k] = forward_preds[k] >= 2;

        const merge_starts = try gpa.alloc(u32, n + 1);
        errdefer gpa.free(merge_starts);
        @memset(merge_starts, 0);
        for (1..tree.order.len) |k| {
            const y = tree.order[k];
            if (!is_merge[y]) continue;
            const parent = tree.order[tree.idom[k]];
            merge_starts[parent + 1] += 1;
        }
        for (1..n + 1) |k| merge_starts[k] += merge_starts[k - 1];

        const merge_children = try gpa.alloc(BlockId, merge_starts[n]);
        errdefer gpa.free(merge_children);
        const fill = try gpa.dupe(u32, merge_starts[0..n]);
        defer gpa.free(fill);
        for (1..tree.order.len) |k| {
            const y = tree.order[k];
            if (!is_merge[y]) continue;
            const parent = tree.order[tree.idom[k]];
            merge_children[fill[parent]] = y;
            fill[parent] += 1;
        }

        return .{
            .dom = tree,
            .is_loop_header = is_loop_header,
            .is_merge = is_merge,
            .merge_starts = merge_starts,
            .merge_children = merge_children,
        };
    }

    pub fn deinit(self: *Plan, gpa: Allocator) void {
        self.dom.deinit(gpa);
        gpa.free(self.is_loop_header);
        gpa.free(self.is_merge);
        gpa.free(self.merge_starts);
        gpa.free(self.merge_children);
        self.* = undefined;
    }

    pub fn mergeChildren(self: *const Plan, blk: BlockId) []const BlockId {
        return self.merge_children[self.merge_starts[blk]..self.merge_starts[blk + 1]];
    }

    pub fn isBackEdge(self: *const Plan, from: BlockId, to: BlockId) bool {
        return self.dom.dominates(to, from);
    }

    pub fn classifyBranch(self: *const Plan, ctx: *const Context, from: BlockId, to: BlockId) Branch {
        if (self.isBackEdge(from, to) or self.is_merge[to]) {
            return .{ .jump = ctx.depthOf(to).? };
        }
        return .{ .inline_tree = to };
    }
};

fn VisitorError(comptime V: type) type {
    const T = switch (@typeInfo(V)) {
        .pointer => |p| p.child,
        else => V,
    };
    const ret = @typeInfo(@TypeOf(T.openLoop)).@"fn".return_type.?;
    return switch (@typeInfo(ret)) {
        .error_union => |eu| Allocator.Error || eu.error_set,
        else => Allocator.Error,
    };
}

pub fn doTree(
    plan: *const Plan,
    gpa: Allocator,
    ctx: *Context,
    x: BlockId,
    visitor: anytype,
) VisitorError(@TypeOf(visitor))!void {
    const ys = plan.mergeChildren(x);
    if (plan.is_loop_header[x]) {
        try visitor.openLoop(x);
        try ctx.push(gpa, .{ .kind = .loop, .target = x });
        try nodeWithin(plan, gpa, ctx, x, ys, visitor);
        ctx.pop();
        try visitor.closeLoop(x);
    } else {
        try nodeWithin(plan, gpa, ctx, x, ys, visitor);
    }
}

fn nodeWithin(
    plan: *const Plan,
    gpa: Allocator,
    ctx: *Context,
    x: BlockId,
    ys: []const BlockId,
    visitor: anytype,
) VisitorError(@TypeOf(visitor))!void {
    if (ys.len == 0) {
        try visitor.emitBlock(x, ctx);
        return;
    }
    const y_last = ys[ys.len - 1];
    try visitor.openBlock(y_last);
    try ctx.push(gpa, .{ .kind = .block, .target = y_last });
    try nodeWithin(plan, gpa, ctx, x, ys[0 .. ys.len - 1], visitor);
    ctx.pop();
    try visitor.closeBlock(y_last);
    try doTree(plan, gpa, ctx, y_last, visitor);
}
