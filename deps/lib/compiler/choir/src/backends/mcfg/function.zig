const std = @import("std");

pub const Allocator = std.mem.Allocator;
const Working = @import("scratch.zig").Working;

pub const Reg = struct {
    class: u8,
    index: u8,

    pub fn eql(a: Reg, b: Reg) bool {
        return a.class == b.class and a.index == b.index;
    }
};

pub const Location = union(enum) {
    reg: Reg,
    slot: u32,

    pub fn eql(a: Location, b: Location) bool {
        return switch (a) {
            .reg => |r| switch (b) {
                .reg => |s| r.eql(s),
                .slot => false,
            },
            .slot => |k| switch (b) {
                .reg => false,
                .slot => |m| k == m,
            },
        };
    }
};

pub const ClassDesc = struct {
    name: []const u8,
    register_count: u8,
    allocatable: []const u8,
    slot_bytes: u8 = 8,
};

pub const Target = struct {
    classes: []const ClassDesc,
    copy_opcode: u16,
    jump_opcode: u16,

    pub fn allocatableMask(self: *const Target, class: u8) u64 {
        var mask: u64 = 0;
        for (self.classes[class].allocatable) |index| mask |= @as(u64, 1) << @intCast(index);
        return mask;
    }

    pub fn registerTotal(self: *const Target) u32 {
        var total: u32 = 0;
        for (self.classes) |class| total += class.register_count;
        return total;
    }

    pub fn registerBase(self: *const Target, class: u8) u32 {
        var total: u32 = 0;
        for (self.classes[0..class]) |c| total += c.register_count;
        return total;
    }
};

pub const VReg = u32;
pub const BlockId = u32;
pub const InstId = u32;
pub const none: u32 = std.math.maxInt(u32);

pub const Span = struct {
    start: u32 = 0,
    len: u32 = 0,

    pub fn end(self: Span) u32 {
        return self.start + self.len;
    }
};

pub const Kind = enum(u1) { use, def };
pub const Pos = enum(u1) { early, late };

pub const Constraint = union(enum) {
    reg,
    any,
    fixed: u8,
    tied: u8,
};

pub const Operand = struct {
    vreg: VReg,
    kind: Kind,
    pos: Pos,
    constraint: Constraint,

    pub fn use(vreg: VReg) Operand {
        return .{ .vreg = vreg, .kind = .use, .pos = .early, .constraint = .reg };
    }

    pub fn useAny(vreg: VReg) Operand {
        return .{ .vreg = vreg, .kind = .use, .pos = .early, .constraint = .any };
    }

    pub fn useLate(vreg: VReg) Operand {
        return .{ .vreg = vreg, .kind = .use, .pos = .late, .constraint = .reg };
    }

    pub fn useFixed(vreg: VReg, index: u8) Operand {
        return .{ .vreg = vreg, .kind = .use, .pos = .early, .constraint = .{ .fixed = index } };
    }

    pub fn def(vreg: VReg) Operand {
        return .{ .vreg = vreg, .kind = .def, .pos = .late, .constraint = .reg };
    }

    pub fn defEarly(vreg: VReg) Operand {
        return .{ .vreg = vreg, .kind = .def, .pos = .early, .constraint = .reg };
    }

    pub fn defFixed(vreg: VReg, index: u8) Operand {
        return .{ .vreg = vreg, .kind = .def, .pos = .late, .constraint = .{ .fixed = index } };
    }

    pub fn defTied(vreg: VReg, operand: u8) Operand {
        return .{ .vreg = vreg, .kind = .def, .pos = .late, .constraint = .{ .tied = operand } };
    }
};

pub const Flags = enum(u2) { none, def, use, clobber };

pub const InstData = struct {
    opcode: u16,
    imm: i64 = 0,
    copy: bool = false,
    predicated: bool = false,
    remat: bool = false,
    commutative: bool = false,
    flags: Flags = .none,
    operands: Span = .{},
    clobbers: Span = .{},
};

pub const Edge = struct {
    target: BlockId,
    args: Span,
};

pub const BlockData = struct {
    params: Span,
    insts: Span,
    succs: Span,
    preds: Span,
    cold: bool = false,

    pub fn terminator(self: BlockData) InstId {
        return self.insts.start + self.insts.len - 1;
    }
};

pub const Function = struct {
    vreg_classes: []u8,
    blocks: []BlockData,
    insts: []InstData,
    operands: []Operand,
    clobbers: []Reg,
    params: []VReg,
    edges: []Edge,
    edge_args: []VReg,
    preds: []BlockId,
    inst_block: []BlockId,
    loop_depth: []u8,
    loop_end: []BlockId,
    precolored: []u8,
    locs: []u32 = &.{},
    bare_entry: bool = false,
    wide_entry: bool = false,
    preserved_gpr_mask: u16 = 0,
    preserved_xmm_mask: u16 = 0,
    win64_unwind: bool = false,
    seh_unwind: bool = false,

    pub fn deinit(self: *Function, gpa: Allocator) void {
        gpa.free(self.vreg_classes);
        gpa.free(self.blocks);
        gpa.free(self.insts);
        gpa.free(self.operands);
        gpa.free(self.clobbers);
        gpa.free(self.params);
        gpa.free(self.edges);
        gpa.free(self.edge_args);
        gpa.free(self.preds);
        gpa.free(self.inst_block);
        gpa.free(self.loop_depth);
        gpa.free(self.loop_end);
        gpa.free(self.precolored);
        gpa.free(self.locs);
        self.* = undefined;
    }

    pub fn loc(self: *const Function, inst: u32) u32 {
        return if (self.locs.len == 0) 0 else self.locs[inst];
    }

    pub fn vregCount(self: *const Function) u32 {
        return @intCast(self.vreg_classes.len);
    }

    pub fn blockParams(self: *const Function, block: BlockId) []const VReg {
        const span = self.blocks[block].params;
        return self.params[span.start..span.end()];
    }

    pub fn blockSuccs(self: *const Function, block: BlockId) []const Edge {
        const span = self.blocks[block].succs;
        return self.edges[span.start..span.end()];
    }

    pub fn blockPreds(self: *const Function, block: BlockId) []const BlockId {
        const span = self.blocks[block].preds;
        return self.preds[span.start..span.end()];
    }

    pub fn edgeArgs(self: *const Function, edge: Edge) []const VReg {
        return self.edge_args[edge.args.start..edge.args.end()];
    }

    pub fn instOperands(self: *const Function, inst: InstId) []const Operand {
        const span = self.insts[inst].operands;
        return self.operands[span.start..span.end()];
    }

    pub fn instClobbers(self: *const Function, inst: InstId) []const Reg {
        const span = self.insts[inst].clobbers;
        return self.clobbers[span.start..span.end()];
    }

    pub fn edgeIndex(self: *const Function, block: BlockId, succ: u32) u32 {
        return self.blocks[block].succs.start + succ;
    }

    pub fn precoloredReg(self: *const Function, vreg: VReg) ?Reg {
        const index = self.precolored[vreg];
        if (index == no_precolor) return null;
        return .{ .class = self.vreg_classes[vreg], .index = index };
    }
};

pub const no_precolor: u8 = std.math.maxInt(u8);

pub const Error = error{
    OutOfMemory,
    UnterminatedBlock,
    BlockNeverPlaced,
    EmptyFunction,
    EntryHasPredecessors,
    EntryHasParameters,
    ArgumentCountMismatch,
    ClassMismatch,
    RegisterOutOfRange,
    VRegDefinedTwice,
    VRegNeverDefined,
    TiedOperandInvalid,
    FixedDefClobbered,
    TerminatorDefinesValue,
    SingleSuccessorTerminatorReads,
    IrreducibleControlFlow,
    InvalidRemat,
};

pub const Succ = struct {
    target: BlockId,
    args: []const VReg = &.{},
};

pub const InstSpec = struct {
    opcode: u16,
    operands: []const Operand = &.{},
    clobbers: []const Reg = &.{},
    imm: i64 = 0,
    copy: bool = false,
    predicated: bool = false,
    remat: bool = false,
    commutative: bool = false,
    flags: Flags = .none,
};

const Emitted = struct {
    block: BlockId,
    inst: InstData,
    loc: u32 = 0,
};

const BuildBlock = struct {
    params: std.ArrayList(VReg) = .empty,
    insts: Span = .{},
    succs: std.ArrayList(BuildSucc) = .empty,
    terminated: bool = false,
    placed: bool = false,
    cold: bool = false,
};

const BuildSucc = struct {
    target: BlockId,
    args: std.ArrayList(VReg) = .empty,
};

pub const Builder = struct {
    arena_state: Working,
    vreg_classes: std.ArrayList(u8) = .empty,
    blocks: std.ArrayList(BuildBlock) = .empty,
    layout: std.ArrayList(BlockId) = .empty,
    operands: std.ArrayList(Operand) = .empty,
    clobbers: std.ArrayList(Reg) = .empty,
    stream: std.ArrayList(Emitted) = .empty,
    order: std.ArrayList(u32) = .empty,
    insts: std.ArrayList(InstData) = .empty,
    inst_locs: std.ArrayList(u32) = .empty,
    here: u32 = 0,
    located: bool = false,
    bare_entry: bool = false,
    wide_entry: bool = false,
    preserved_gpr_mask: u16 = 0,
    preserved_xmm_mask: u16 = 0,
    win64_unwind: bool = false,
    seh_unwind: bool = false,

    pub fn at(self: *Builder, loc: u32) void {
        self.here = loc;
    }

    pub fn init(gpa: Allocator) Builder {
        return .{ .arena_state = .init(gpa) };
    }

    pub fn deinit(self: *Builder) void {
        self.arena_state.deinit();
        self.* = undefined;
    }

    fn arena(self: *Builder) Allocator {
        return self.arena_state.allocator();
    }

    pub fn vreg(self: *Builder, class: u8) Error!VReg {
        const id: VReg = @intCast(self.vreg_classes.items.len);
        try self.vreg_classes.append(self.arena(), class);
        return id;
    }

    pub fn block(self: *Builder) Error!BlockId {
        const id: BlockId = @intCast(self.blocks.items.len);
        try self.blocks.append(self.arena(), .{});
        return id;
    }

    pub fn markCold(self: *Builder, id: BlockId) void {
        self.blocks.items[id].cold = true;
    }

    fn touch(self: *Builder, id: BlockId) Error!*BuildBlock {
        const b = &self.blocks.items[id];
        if (!b.placed) {
            b.placed = true;
            try self.layout.append(self.arena(), id);
        }
        return b;
    }

    pub fn param(self: *Builder, id: BlockId, v: VReg) Error!void {
        const b = try self.touch(id);
        try b.params.append(self.arena(), v);
    }

    pub fn emitted(self: *const Builder, id: BlockId) usize {
        return if (id < self.blocks.items.len) self.blocks.items[id].insts.len else 0;
    }

    pub fn first(self: *Builder, id: BlockId) ?*InstData {
        for (self.stream.items) |*item| {
            if (item.block == id) return &item.inst;
        }
        return null;
    }

    pub fn operandsOf(self: *const Builder, data: InstData) []const Operand {
        return self.operands.items[data.operands.start..data.operands.end()];
    }

    pub fn retain(self: *Builder, context: anytype, comptime keep: fn (@TypeOf(context), InstData, []const Operand) bool) bool {
        var kept: usize = 0;
        for (self.stream.items) |item| {
            if (!keep(context, item.inst, self.operandsOf(item.inst))) {
                self.blocks.items[item.block].insts.len -= 1;
                continue;
            }
            self.stream.items[kept] = item;
            kept += 1;
        }
        const dropped = kept != self.stream.items.len;
        self.stream.shrinkRetainingCapacity(kept);
        return dropped;
    }

    pub fn inst(self: *Builder, id: BlockId, spec: InstSpec) Error!void {
        const b = try self.touch(id);
        std.debug.assert(!b.terminated);
        if (self.here != 0) self.located = true;
        try self.stream.append(self.arena(), .{ .block = id, .inst = try self.buildInst(spec), .loc = self.here });
        b.insts.len += 1;
    }

    pub fn terminate(self: *Builder, id: BlockId, spec: InstSpec, succs: []const Succ) Error!void {
        const b = try self.touch(id);
        std.debug.assert(!b.terminated);
        if (self.here != 0) self.located = true;
        try self.stream.append(self.arena(), .{ .block = id, .inst = try self.buildInst(spec), .loc = self.here });
        b.insts.len += 1;
        for (succs) |s| {
            var succ: BuildSucc = .{ .target = s.target };
            try succ.args.appendSlice(self.arena(), s.args);
            try b.succs.append(self.arena(), succ);
        }
        b.terminated = true;
    }

    fn buildInst(self: *Builder, spec: InstSpec) Error!InstData {
        const built: InstData = .{
            .opcode = spec.opcode,
            .imm = spec.imm,
            .copy = spec.copy,
            .predicated = spec.predicated,
            .remat = spec.remat,
            .commutative = spec.commutative,
            .flags = spec.flags,
            .operands = .{ .start = @intCast(self.operands.items.len), .len = @intCast(spec.operands.len) },
            .clobbers = .{ .start = @intCast(self.clobbers.items.len), .len = @intCast(spec.clobbers.len) },
        };
        try self.operands.appendSlice(self.arena(), spec.operands);
        try self.clobbers.appendSlice(self.arena(), spec.clobbers);
        return built;
    }

    pub fn finish(self: *Builder, gpa: Allocator, target: *const Target) Error!Function {
        if (self.blocks.items.len == 0) return error.EmptyFunction;
        for (self.blocks.items) |b| {
            if (!b.placed) return error.BlockNeverPlaced;
            if (!b.terminated) return error.UnterminatedBlock;
        }
        try self.gather();
        try self.dropUnreachable();
        try self.renumber();
        try self.orderLoops();
        try self.renumber();
        try self.splitCriticalEdges(target);
        try self.spreadCold();
        try self.optimizeCommutativeInputs();
        try self.legalize(target);
        return self.flatten(gpa, target);
    }

    fn gather(self: *Builder) Error!void {
        var cursor: u32 = 0;
        for (self.blocks.items) |*b| {
            b.insts = .{ .start = cursor, .len = b.insts.len };
            cursor += b.insts.len;
            b.insts.len = 0;
        }
        try self.order.resize(self.arena(), cursor);
        for (self.stream.items, 0..) |emitted_inst, index| {
            const b = &self.blocks.items[emitted_inst.block];
            self.order.items[b.insts.end()] = @intCast(index);
            b.insts.len += 1;
        }
    }

    fn dropUnreachable(self: *Builder) Error!void {
        const a = self.arena();
        const reached = try a.alloc(bool, self.blocks.items.len);
        @memset(reached, false);
        var work: std.ArrayList(BlockId) = .empty;
        const entry = self.layout.items[0];
        reached[entry] = true;
        try work.append(a, entry);
        while (work.pop()) |id| {
            for (self.blocks.items[id].succs.items) |s| {
                if (reached[s.target]) continue;
                reached[s.target] = true;
                try work.append(a, s.target);
            }
        }
        var kept: std.ArrayList(BlockId) = .empty;
        for (self.layout.items) |id| {
            if (reached[id]) try kept.append(a, id);
        }
        self.layout = kept;
    }

    fn predecessors(self: *Builder) Error![][]BlockId {
        const a = self.arena();
        const n = self.blocks.items.len;
        const counts = try a.alloc(u32, n);
        @memset(counts, 0);
        for (self.blocks.items) |b| {
            for (b.succs.items) |s| counts[s.target] += 1;
        }
        const preds = try a.alloc([]BlockId, n);
        for (preds, counts) |*list, count| {
            list.* = try a.alloc(BlockId, count);
            list.len = 0;
        }
        for (self.blocks.items, 0..) |b, id| {
            for (b.succs.items) |s| {
                const list = &preds[s.target];
                list.len += 1;
                list.*[list.len - 1] = @intCast(id);
            }
        }
        return preds;
    }

    fn contiguous(self: *Builder, preds: []const []const BlockId) Error!bool {
        const a = self.arena();
        const n = self.blocks.items.len;
        const rank = try a.alloc(u32, n);
        for (self.layout.items, 0..) |id, position| rank[id] = @intCast(position);
        const end = try a.alloc(u32, n);
        @memset(end, none);
        for (self.blocks.items, 0..) |b, id| {
            for (b.succs.items) |s| {
                if (rank[s.target] <= rank[id] and (end[rank[s.target]] == none or end[rank[s.target]] < rank[id])) end[rank[s.target]] = rank[id];
            }
        }
        var h_rev = n;
        while (h_rev > 0) {
            h_rev -= 1;
            var last = end[h_rev];
            if (last == none) continue;
            var member = h_rev + 1;
            while (member <= last) : (member += 1) {
                if (end[member] != none and end[member] > last) last = end[member];
            }
            end[h_rev] = last;
        }
        for (0..n) |header| {
            const last = end[header];
            if (last == none) continue;
            for (header + 1..last + 1) |member| {
                if (end[member] != none and end[member] > last) return false;
                for (preds[self.layout.items[member]]) |pred| {
                    if (rank[pred] < header or rank[pred] > last) return false;
                }
            }
        }
        const looped = try a.alloc(u32, n);
        @memset(looped, none);
        var work: std.ArrayList(BlockId) = .empty;
        for (0..n) |header| {
            const last = end[header];
            if (last == none) continue;
            const head = self.layout.items[header];
            looped[head] = @intCast(header);
            var count: u32 = 1;
            for (preds[head]) |pred| {
                if (rank[pred] < header or looped[pred] == header) continue;
                looped[pred] = @intCast(header);
                count += 1;
                try work.append(a, pred);
            }
            while (work.pop()) |inside| {
                for (preds[inside]) |pred| {
                    if (looped[pred] == header) continue;
                    looped[pred] = @intCast(header);
                    count += 1;
                    try work.append(a, pred);
                }
            }
            if (count != last - header + 1) return false;
        }
        return true;
    }

    fn orderLoops(self: *Builder) Error!void {
        const a = self.arena();
        const n = self.blocks.items.len;
        const preds = try self.predecessors();
        if (try self.contiguous(preds)) return;

        const rpo_index = try a.alloc(u32, n);
        @memset(rpo_index, none);
        var postorder: std.ArrayList(BlockId) = .empty;
        const Frame = struct { block: BlockId, next: u32 };
        var stack: std.ArrayList(Frame) = .empty;
        const visited = try a.alloc(bool, n);
        @memset(visited, false);
        const entry = self.layout.items[0];
        visited[entry] = true;
        try stack.append(a, .{ .block = entry, .next = 0 });
        while (stack.items.len != 0) {
            const top = &stack.items[stack.items.len - 1];
            const succs = self.blocks.items[top.block].succs.items;
            if (top.next < succs.len) {
                const t = succs[top.next].target;
                top.next += 1;
                if (!visited[t]) {
                    visited[t] = true;
                    try stack.append(a, .{ .block = t, .next = 0 });
                }
            } else {
                try postorder.append(a, top.block);
                _ = stack.pop();
            }
        }
        const reachable = postorder.items.len;
        const order = try a.alloc(BlockId, reachable);
        for (postorder.items, 0..) |id, k| {
            order[reachable - 1 - k] = id;
            rpo_index[id] = @intCast(reachable - 1 - k);
        }

        const idom = try a.alloc(u32, reachable);
        @memset(idom, none);
        idom[0] = 0;
        var changed = true;
        while (changed) {
            changed = false;
            for (1..reachable) |k| {
                var best: u32 = none;
                for (preds[order[k]]) |pred| {
                    const p = rpo_index[pred];
                    if (p == none or idom[p] == none) continue;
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
        const dominates = struct {
            fn check(dom: []const u32, h: u32, b: u32) bool {
                var x = b;
                while (true) {
                    if (x == h) return true;
                    if (x == 0) return false;
                    x = dom[x];
                }
            }
        }.check;

        const member = try a.alloc(bool, reachable);
        var work: std.ArrayList(u32) = .empty;
        const position = try a.alloc(u32, reachable);
        const current = try a.alloc(u32, reachable);
        for (current, 0..) |*id, k| id.* = @intCast(k);
        const scratch = try a.alloc(u32, reachable);
        for (0..reachable) |h| {
            const retreating = for (preds[order[h]]) |pred| {
                if (rpo_index[pred] != none and rpo_index[pred] >= h) break true;
            } else false;
            if (!retreating) continue;
            @memset(member, false);
            member[h] = true;
            work.clearRetainingCapacity();
            for (preds[order[h]]) |pred| {
                const p = rpo_index[pred];
                if (p == none or p < h) continue;
                if (!dominates(idom, @intCast(h), p)) return error.IrreducibleControlFlow;
                if (!member[p]) {
                    member[p] = true;
                    try work.append(a, p);
                }
            }
            if (work.items.len == 0) continue;
            while (work.pop()) |m| {
                for (preds[order[m]]) |pred| {
                    const p = rpo_index[pred];
                    if (p == none or member[p]) continue;
                    member[p] = true;
                    try work.append(a, p);
                }
            }
            for (current, 0..) |k, index| position[k] = @intCast(index);
            const from = position[h] + 1;
            var w: usize = 0;
            for (current[from..]) |k| {
                if (member[k]) {
                    scratch[w] = k;
                    w += 1;
                }
            }
            for (current[from..]) |k| {
                if (!member[k]) {
                    scratch[w] = k;
                    w += 1;
                }
            }
            @memcpy(current[from..], scratch[0..w]);
        }
        var layout: std.ArrayList(BlockId) = .empty;
        for (current) |k| try layout.append(a, order[k]);
        self.layout = layout;
    }

    fn renumber(self: *Builder) Error!void {
        const a = self.arena();
        const count = self.layout.items.len;
        const rank = try a.alloc(BlockId, self.blocks.items.len);
        for (self.layout.items, 0..) |id, position| rank[id] = @intCast(position);
        const ordered = try a.alloc(BuildBlock, count);
        for (self.layout.items, 0..) |id, position| ordered[position] = self.blocks.items[id];
        for (ordered) |*b| {
            for (b.succs.items) |*s| s.target = rank[s.target];
        }
        self.blocks.items.len = count;
        @memcpy(self.blocks.items, ordered);
        for (self.layout.items, 0..) |*id, position| id.* = @intCast(position);
    }

    fn splitCriticalEdges(self: *Builder, target: *const Target) Error!void {
        const a = self.arena();
        const count = self.blocks.items.len;
        const pred_count = try a.alloc(u32, count);
        @memset(pred_count, 0);
        for (self.blocks.items) |b| {
            for (b.succs.items) |s| pred_count[s.target] += 1;
        }
        var out: std.ArrayList(BuildBlock) = .empty;
        const new_index = try a.alloc(BlockId, count);
        var redirects: std.ArrayList(struct { block: BlockId, succ: u32, split: BlockId }) = .empty;
        for (self.blocks.items, 0..) |b, id| {
            new_index[id] = @intCast(out.items.len);
            try out.append(a, b);
            if (b.succs.items.len < 2) continue;
            const first_redirect = redirects.items.len;
            for (b.succs.items, 0..) |s, succ| {
                if (pred_count[s.target] < 2) continue;
                const shared = for (redirects.items[first_redirect..]) |r| {
                    const earlier = b.succs.items[r.succ];
                    if (earlier.target == s.target and std.mem.eql(VReg, earlier.args.items, s.args.items)) break r.split;
                } else null;
                if (shared) |split| {
                    try redirects.append(a, .{ .block = @intCast(id), .succ = @intCast(succ), .split = split });
                    continue;
                }
                const split: BlockId = @intCast(out.items.len);
                var edge_block: BuildBlock = .{
                    .insts = .{ .start = @intCast(self.order.items.len), .len = 1 },
                    .terminated = true,
                    .placed = true,
                    .cold = b.cold or self.blocks.items[s.target].cold,
                };
                try self.order.append(a, @intCast(self.stream.items.len));
                try self.stream.append(a, .{ .block = split, .inst = .{ .opcode = target.jump_opcode } });
                var forward: BuildSucc = .{ .target = s.target };
                try forward.args.appendSlice(a, s.args.items);
                try edge_block.succs.append(a, forward);
                try out.append(a, edge_block);
                try redirects.append(a, .{ .block = @intCast(id), .succ = @intCast(succ), .split = split });
            }
        }
        for (out.items) |*b| {
            for (b.succs.items) |*s| s.target = new_index[s.target];
        }
        for (redirects.items) |entry| {
            const s = &out.items[new_index[entry.block]].succs.items[entry.succ];
            s.target = entry.split;
            s.args = .empty;
        }
        self.blocks = out;
    }

    fn spreadCold(self: *Builder) Error!void {
        const blocks = self.blocks.items;
        blocks[0].cold = false;
        const preds = try self.predecessors();
        for (blocks[1..], preds[1..]) |*b, list| {
            if (b.cold or list.len == 0) continue;
            b.cold = for (list) |pred| {
                if (!blocks[pred].cold) break false;
            } else true;
        }
    }

    fn reusedDef(self: *const Builder, ops: []const Operand) ?VReg {
        if (ops.len < 3) return null;
        const n = ops.len - 2;
        const lhs = ops[n];
        const rhs = ops[n + 1];
        const classes = self.vreg_classes.items;
        if (lhs.kind != .use or rhs.kind != .use or lhs.pos != .early or rhs.pos != .early or
            lhs.vreg == rhs.vreg or
            (rhs.constraint != .reg and rhs.constraint != .any) or
            classes[lhs.vreg] != classes[rhs.vreg]) return null;
        for (ops[0..n]) |out| if (out.kind != .def) return null;
        for (ops[0..n]) |out| {
            if (out.pos != .late or classes[out.vreg] != classes[lhs.vreg]) continue;
            switch (out.constraint) {
                .tied => |idx| if (idx == n and lhs.constraint == .reg) return out.vreg,
                .fixed => |reg| if (lhs.constraint == .fixed and lhs.constraint.fixed == reg) return out.vreg,
                else => {},
            }
        }
        return null;
    }

    fn optimizeCommutativeInputs(self: *Builder) Error!void {
        var any_commutative = false;
        for (self.blocks.items) |b| {
            for (self.order.items[b.insts.start..b.insts.end()]) |index| {
                if (self.stream.items[index].inst.commutative) {
                    any_commutative = true;
                    break;
                }
            }
            if (any_commutative) break;
        }
        if (!any_commutative) return;
        const a = self.arena();
        const vreg_count = self.vreg_classes.items.len;
        const def_block = try a.alloc(BlockId, vreg_count);
        @memset(def_block, none);
        const cross_block = try a.alloc(bool, vreg_count);
        @memset(cross_block, false);
        const is_remat = try a.alloc(bool, vreg_count);
        @memset(is_remat, false);
        const back_param = try a.alloc(VReg, vreg_count);
        @memset(back_param, none);
        const seen = try a.alloc(BlockId, vreg_count);
        @memset(seen, none);

        for (self.blocks.items, 0..) |b, bid| {
            const block_id: BlockId = @intCast(bid);
            for (b.params.items) |p| def_block[p] = block_id;
            for (self.order.items[b.insts.start..b.insts.end()]) |index| {
                const inst_data = self.stream.items[index].inst;
                const ops = self.operands.items[inst_data.operands.start..inst_data.operands.end()];
                for (ops) |op| {
                    if (op.kind == .def) def_block[op.vreg] = block_id;
                }
                if (inst_data.remat and ops.len == 1 and ops[0].kind == .def) is_remat[ops[0].vreg] = true;
            }
        }
        for (self.blocks.items, 0..) |b, bid| {
            const block_id: BlockId = @intCast(bid);
            for (self.order.items[b.insts.start..b.insts.end()]) |index| {
                const inst_data = self.stream.items[index].inst;
                for (self.operands.items[inst_data.operands.start..inst_data.operands.end()]) |op| {
                    if (op.kind == .use and def_block[op.vreg] != block_id) cross_block[op.vreg] = true;
                }
            }
            for (b.succs.items) |s| {
                for (s.args.items, 0..) |arg, k| {
                    cross_block[arg] = true;
                    if (s.target <= block_id) {
                        const target_params = self.blocks.items[s.target].params.items;
                        if (k < target_params.len) back_param[arg] = target_params[k];
                    }
                }
            }
        }
        for (self.blocks.items, 0..) |b, bid| {
            const block_id: BlockId = @intCast(bid);
            var pos = b.insts.end();
            while (pos > b.insts.start) {
                pos -= 1;
                const inst_data = self.stream.items[self.order.items[pos]].inst;
                const ops = self.operands.items[inst_data.operands.start..inst_data.operands.end()];
                if (inst_data.commutative) {
                    if (self.reusedDef(ops)) |dst| {
                        const left = &ops[ops.len - 2];
                        const right = &ops[ops.len - 1];
                        const lhs = left.vreg;
                        const rhs = right.vreg;
                        const lhs_live = cross_block[lhs] or seen[lhs] == block_id;
                        const rhs_live = cross_block[rhs] or seen[rhs] == block_id;
                        const want_swap = if (back_param[dst] == rhs and seen[rhs] != block_id)
                            true
                        else if (left.constraint == .fixed or (back_param[dst] == lhs and seen[lhs] != block_id))
                            false
                        else if (lhs_live != rhs_live)
                            lhs_live
                        else
                            is_remat[lhs] and !is_remat[rhs];
                        if (want_swap) std.mem.swap(VReg, &left.vreg, &right.vreg);
                    }
                }
                for (ops) |op| {
                    if (op.kind == .use) seen[op.vreg] = block_id;
                }
            }
        }
    }

    fn legalize(self: *Builder, target: *const Target) Error!void {
        const a = self.arena();
        var total: usize = 0;
        for (self.blocks.items) |b| {
            total += b.insts.len;
            for (self.order.items[b.insts.start..b.insts.end()]) |index| {
                const spans = self.stream.items[index].inst.operands;
                for (self.operands.items[spans.start..spans.end()]) |operand| switch (operand.constraint) {
                    .fixed, .tied => total += 1,
                    .reg, .any => {},
                };
            }
        }
        const out = &self.insts;
        try out.ensureTotalCapacityPrecise(a, total);
        if (self.located) try self.inst_locs.ensureTotalCapacityPrecise(a, total);
        var after: std.ArrayList(InstData) = .empty;
        for (self.blocks.items) |*b| {
            const start: u32 = @intCast(out.items.len);
            for (b.insts.start..b.insts.end()) |position| {
                const entry = self.stream.items[self.order.items[position]];
                const current = entry.inst;
                after.clearRetainingCapacity();
                for (0..current.operands.len) |index| {
                    const at_op = current.operands.start + index;
                    const operand = self.operands.items[at_op];
                    switch (operand.constraint) {
                        .fixed => |reg| {
                            const class = self.vreg_classes.items[operand.vreg];
                            const temp = try self.vreg(class);
                            switch (operand.kind) {
                                .use => {
                                    out.appendAssumeCapacity(try self.copyInst(target, temp, operand.vreg, .{ .fixed = reg }, .any));
                                    if (self.located) self.inst_locs.appendAssumeCapacity(0);
                                },
                                .def => try after.append(a, try self.copyInst(target, operand.vreg, temp, .reg, .{ .fixed = reg })),
                            }
                            self.operands.items[at_op].vreg = temp;
                        },
                        .tied => |use_index| {
                            if (use_index >= current.operands.len or use_index == index) return error.TiedOperandInvalid;
                            const tied_at = current.operands.start + use_index;
                            const tied = self.operands.items[tied_at];
                            if (tied.kind != .use or tied.constraint != .reg or tied.pos != .early) return error.TiedOperandInvalid;
                            if (operand.kind != .def or operand.pos != .late) return error.TiedOperandInvalid;
                            const class = self.vreg_classes.items[tied.vreg];
                            if (class != self.vreg_classes.items[operand.vreg]) return error.ClassMismatch;
                            const temp = try self.vreg(class);
                            out.appendAssumeCapacity(try self.copyInst(target, temp, tied.vreg, .reg, .reg));
                            if (self.located) self.inst_locs.appendAssumeCapacity(0);
                            self.operands.items[tied_at].vreg = temp;
                        },
                        .reg, .any => {},
                    }
                }
                out.appendAssumeCapacity(current);
                if (self.located) self.inst_locs.appendAssumeCapacity(entry.loc);
                out.appendSliceAssumeCapacity(after.items);
                if (self.located) self.inst_locs.appendNTimesAssumeCapacity(0, after.items.len);
            }
            b.insts = .{ .start = start, .len = @intCast(out.items.len - start) };
        }
    }

    fn copyInst(self: *Builder, target: *const Target, dst: VReg, src: VReg, dst_constraint: Constraint, src_constraint: Constraint) Error!InstData {
        const start: u32 = @intCast(self.operands.items.len);
        try self.operands.appendSlice(self.arena(), &.{
            .{ .vreg = dst, .kind = .def, .pos = .late, .constraint = dst_constraint },
            .{ .vreg = src, .kind = .use, .pos = .early, .constraint = src_constraint },
        });
        return .{ .opcode = target.copy_opcode, .copy = true, .operands = .{ .start = start, .len = 2 } };
    }

    fn flatten(self: *Builder, gpa: Allocator, target: *const Target) Error!Function {
        const blocks = self.blocks.items;
        const block_count = blocks.len;
        var inst_count: usize = 0;
        var operand_count: usize = 0;
        var clobber_count: usize = 0;
        var param_count: usize = 0;
        var edge_count: usize = 0;
        var arg_count: usize = 0;
        for (blocks) |b| {
            inst_count += b.insts.len;
            param_count += b.params.items.len;
            edge_count += b.succs.items.len;
            for (self.insts.items[b.insts.start..b.insts.end()]) |i| {
                operand_count += i.operands.len;
                clobber_count += i.clobbers.len;
            }
            for (b.succs.items) |s| arg_count += s.args.items.len;
        }
        const vreg_count = self.vreg_classes.items.len;

        var f: Function = undefined;
        f.bare_entry = self.bare_entry;
        f.wide_entry = self.wide_entry;
        f.preserved_gpr_mask = self.preserved_gpr_mask;
        f.preserved_xmm_mask = self.preserved_xmm_mask;
        f.win64_unwind = self.win64_unwind;
        f.seh_unwind = self.seh_unwind;
        f.vreg_classes = try gpa.dupe(u8, self.vreg_classes.items);
        errdefer gpa.free(f.vreg_classes);
        f.blocks = try gpa.alloc(BlockData, block_count);
        errdefer gpa.free(f.blocks);
        f.insts = try gpa.alloc(InstData, inst_count);
        errdefer gpa.free(f.insts);
        f.operands = try gpa.alloc(Operand, operand_count);
        errdefer gpa.free(f.operands);
        f.clobbers = try gpa.alloc(Reg, clobber_count);
        errdefer gpa.free(f.clobbers);
        f.params = try gpa.alloc(VReg, param_count);
        errdefer gpa.free(f.params);
        f.edges = try gpa.alloc(Edge, edge_count);
        errdefer gpa.free(f.edges);
        f.edge_args = try gpa.alloc(VReg, arg_count);
        errdefer gpa.free(f.edge_args);
        f.preds = try gpa.alloc(BlockId, edge_count);
        errdefer gpa.free(f.preds);
        f.inst_block = try gpa.alloc(BlockId, inst_count);
        errdefer gpa.free(f.inst_block);
        f.loop_depth = try gpa.alloc(u8, block_count);
        errdefer gpa.free(f.loop_depth);
        f.loop_end = try gpa.alloc(BlockId, block_count);
        errdefer gpa.free(f.loop_end);
        f.precolored = try gpa.alloc(u8, vreg_count);
        errdefer gpa.free(f.precolored);
        f.locs = if (self.located) try gpa.alloc(u32, inst_count) else &.{};
        errdefer gpa.free(f.locs);

        var i_at: u32 = 0;
        var o_at: u32 = 0;
        var c_at: u32 = 0;
        var p_at: u32 = 0;
        var e_at: u32 = 0;
        var a_at: u32 = 0;
        for (blocks, 0..) |b, id| {
            const params: Span = .{ .start = p_at, .len = @intCast(b.params.items.len) };
            @memcpy(f.params[p_at..][0..b.params.items.len], b.params.items);
            p_at += params.len;
            const insts: Span = .{ .start = i_at, .len = b.insts.len };
            for (b.insts.start..b.insts.end()) |pos| {
                const i = self.insts.items[pos];
                var data = i;
                data.operands = .{ .start = o_at, .len = i.operands.len };
                data.clobbers = .{ .start = c_at, .len = i.clobbers.len };
                @memcpy(f.operands[o_at..][0..i.operands.len], self.operands.items[i.operands.start..][0..i.operands.len]);
                @memcpy(f.clobbers[c_at..][0..i.clobbers.len], self.clobbers.items[i.clobbers.start..][0..i.clobbers.len]);
                o_at += data.operands.len;
                c_at += data.clobbers.len;
                f.insts[i_at] = data;
                f.inst_block[i_at] = @intCast(id);
                if (f.locs.len != 0) f.locs[i_at] = self.inst_locs.items[pos];
                i_at += 1;
            }
            const succs: Span = .{ .start = e_at, .len = @intCast(b.succs.items.len) };
            for (b.succs.items) |s| {
                const args: Span = .{ .start = a_at, .len = @intCast(s.args.items.len) };
                @memcpy(f.edge_args[a_at..][0..s.args.items.len], s.args.items);
                a_at += args.len;
                f.edges[e_at] = .{ .target = s.target, .args = args };
                e_at += 1;
            }
            f.blocks[id] = .{ .params = params, .insts = insts, .succs = succs, .preds = .{}, .cold = b.cold };
        }

        var counts = try self.arena().alloc(u32, block_count);
        @memset(counts, 0);
        for (f.edges) |edge| counts[edge.target] += 1;
        var start: u32 = 0;
        for (f.blocks, 0..) |*b, id| {
            b.preds = .{ .start = start, .len = 0 };
            start += counts[id];
        }
        for (f.blocks, 0..) |b, id| {
            for (f.edges[b.succs.start..b.succs.end()]) |edge| {
                const target_block = &f.blocks[edge.target];
                f.preds[target_block.preds.start + target_block.preds.len] = @intCast(id);
                target_block.preds.len += 1;
            }
        }

        try validate(gpa, &f, target);
        try analyzeLoops(&f);
        return f;
    }
};

fn validate(gpa: Allocator, f: *Function, target: *const Target) Error!void {
    if (f.blocks[0].preds.len != 0) return error.EntryHasPredecessors;
    if (f.blocks[0].params.len != 0) return error.EntryHasParameters;
    @memset(f.precolored, no_precolor);
    var defined = try std.DynamicBitSetUnmanaged.initEmpty(gpa, f.vreg_classes.len);
    defer defined.deinit(gpa);
    for (f.blocks) |b| {
        for (f.params[b.params.start..b.params.end()]) |p| {
            if (defined.isSet(p)) return error.VRegDefinedTwice;
            defined.set(p);
        }
        for (f.edges[b.succs.start..b.succs.end()]) |edge| {
            const target_params = f.blocks[edge.target].params;
            if (target_params.len != edge.args.len) return error.ArgumentCountMismatch;
            for (0..edge.args.len) |k| {
                const arg = f.edge_args[edge.args.start + k];
                const p = f.params[target_params.start + k];
                if (f.vreg_classes[arg] != f.vreg_classes[p]) return error.ClassMismatch;
            }
        }
        if (b.succs.len == 1 and (f.insts[b.terminator()].operands.len != 0 or f.insts[b.terminator()].flags == .use)) return error.SingleSuccessorTerminatorReads;
        for (b.insts.start..b.insts.end()) |inst| {
            const data = f.insts[inst];
            const is_terminator = inst == b.terminator();
            const operands = f.operands[data.operands.start..data.operands.end()];
            for (operands) |operand| {
                const class = f.vreg_classes[operand.vreg];
                if (class >= target.classes.len) return error.ClassMismatch;
                switch (operand.constraint) {
                    .fixed => |index| {
                        if (index >= target.classes[class].register_count) return error.RegisterOutOfRange;
                        if (f.precolored[operand.vreg] != no_precolor and f.precolored[operand.vreg] != index) return error.TiedOperandInvalid;
                        f.precolored[operand.vreg] = index;
                    },
                    else => {},
                }
                if (operand.kind == .def) {
                    if (is_terminator) return error.TerminatorDefinesValue;
                    if (defined.isSet(operand.vreg)) return error.VRegDefinedTwice;
                    defined.set(operand.vreg);
                    if (operand.constraint == .fixed) {
                        for (f.clobbers[data.clobbers.start..data.clobbers.end()]) |clobber| {
                            if (clobber.class == class and clobber.index == operand.constraint.fixed) return error.FixedDefClobbered;
                        }
                    }
                }
            }
            for (f.clobbers[data.clobbers.start..data.clobbers.end()]) |clobber| {
                if (clobber.class >= target.classes.len or clobber.index >= target.classes[clobber.class].register_count) return error.RegisterOutOfRange;
            }
            if (data.remat) {
                if (is_terminator or data.copy or data.predicated or data.clobbers.len != 0 or data.flags != .none or operands.len != 1) return error.InvalidRemat;
                const def_op = operands[0];
                if (def_op.kind != .def or def_op.pos != .late or def_op.constraint != .reg) return error.InvalidRemat;
            }
        }
    }
    for (f.operands) |operand| {
        if (!defined.isSet(operand.vreg)) return error.VRegNeverDefined;
    }
    for (f.edge_args) |arg| {
        if (!defined.isSet(arg)) return error.VRegNeverDefined;
    }
}

fn analyzeLoops(f: *Function) Error!void {
    @memset(f.loop_depth, 0);
    @memset(f.loop_end, none);
    for (f.blocks, 0..) |b, id| {
        for (f.edges[b.succs.start..b.succs.end()]) |edge| {
            if (edge.target <= id) {
                const header = edge.target;
                if (f.loop_end[header] == none or f.loop_end[header] < id) f.loop_end[header] = @intCast(id);
            }
        }
    }
    var h_rev = f.blocks.len;
    while (h_rev > 0) {
        h_rev -= 1;
        var end = f.loop_end[h_rev];
        if (end == none) continue;
        var member = h_rev + 1;
        while (member <= end) : (member += 1) {
            const inner_end = f.loop_end[member];
            if (inner_end != none and inner_end > end) end = inner_end;
        }
        f.loop_end[h_rev] = end;
    }
    for (f.blocks, 0..) |_, header| {
        const end = f.loop_end[header];
        if (end == none) continue;
        for (header..end + 1) |member| {
            for (f.blocks[member].preds.start..f.blocks[member].preds.end()) |k| {
                const pred = f.preds[k];
                if (member == header) continue;
                if (pred < header or pred > end) return error.IrreducibleControlFlow;
            }
            if (f.loop_depth[member] == std.math.maxInt(u8)) return error.IrreducibleControlFlow;
            f.loop_depth[member] += 1;
        }
        for (header + 1..end + 1) |member| {
            const inner_end = f.loop_end[member];
            if (inner_end != none and inner_end > end) return error.IrreducibleControlFlow;
        }
    }
}
