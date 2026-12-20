const std = @import("std");
const op_mod = @import("../op.zig");
const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const dom = @import("../dom.zig");
const fact_mod = @import("../fact/root.zig");
const primitives = @import("primitives.zig");
const custody = @import("custody.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const IntCond = op_mod.IntCond;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Loc = function_mod.Loc;
const none = function_mod.none;
const IncompleteReason = primitives.IncompleteReason;

pub const CallSite = struct {
    caller: SymbolId,
    block: BlockId,
    inst: Value,
    target: ?SymbolId,
    indirect: bool,
    tail: bool,
    loc: Loc,
};

pub const Cycle = struct {
    members: []SymbolId,
    self_loop: bool,

    pub fn deinit(self: *Cycle, gpa: Allocator) void {
        gpa.free(self.members);
        self.* = undefined;
    }
};

pub const CallGraph = struct {
    sym_count: u32 = 0,
    edge_offsets: []u32 = &.{},
    edge_targets: []SymbolId = &.{},
    call_sites: []CallSite = &.{},
    open_indirect_calls: []CallSite = &.{},
    postorder: []SymbolId = &.{},
    scc_of: []u32 = &.{},
    is_recursive: []bool = &.{},
    cycles: []Cycle = &.{},

    pub fn deinit(self: *CallGraph, gpa: Allocator) void {
        gpa.free(self.edge_offsets);
        gpa.free(self.edge_targets);
        gpa.free(self.call_sites);
        gpa.free(self.open_indirect_calls);
        gpa.free(self.postorder);
        gpa.free(self.scc_of);
        gpa.free(self.is_recursive);
        for (self.cycles) |*c| c.deinit(gpa);
        gpa.free(self.cycles);
        self.* = undefined;
    }

    pub fn callees(self: *const CallGraph, sym: SymbolId) []const SymbolId {
        if (sym >= self.sym_count) return &.{};
        return self.edge_targets[self.edge_offsets[sym]..self.edge_offsets[sym + 1]];
    }
};

fn resolveTargetValue(f: *const Function, v: Value) ?SymbolId {
    var cur = v;
    var depth: u8 = 0;
    while (depth < 8 and cur < f.instCount()) : (depth += 1) {
        switch (f.op(cur)) {
            .symbol_addr => return f.a(cur),
            .bitcast => cur = f.a(cur),
            else => return null,
        }
    }
    return null;
}

fn findDeclaredTargets(
    declared: []const primitives.IndirectTargets,
    caller: SymbolId,
    inst: Value,
) ?[]const SymbolId {
    for (declared) |entry| {
        if (entry.caller == caller and entry.inst == inst) return entry.targets;
    }
    return null;
}

pub fn buildCallGraph(
    gpa: Allocator,
    m: *const Module,
    trees: []const ?dom.Tree,
    declared_indirect: []const primitives.IndirectTargets,
) Allocator.Error!CallGraph {
    const sym_count: u32 = @intCast(m.symbols.items.len);
    var sites: std.ArrayList(CallSite) = .empty;
    errdefer sites.deinit(gpa);
    var open_indirect: std.ArrayList(CallSite) = .empty;
    errdefer open_indirect.deinit(gpa);

    const adj = try gpa.alloc(std.ArrayList(SymbolId), sym_count);
    @memset(adj, .empty);
    defer {
        for (adj) |*list| list.deinit(gpa);
        gpa.free(adj);
    }

    for (0..sym_count) |sym_idx| {
        const sym_id: SymbolId = @intCast(sym_idx);
        const f = m.body(sym_id) orelse continue;
        const tree = &(trees[sym_id] orelse continue);
        for (tree.order) |blk| {
            if (f.coldAbort(blk)) continue;
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |k| {
                const i: Value = @intCast(k);
                const o = f.op(i);
                switch (o) {
                    .call, .tail_call => {
                        const target = f.callee(i);
                        try sites.append(gpa, .{
                            .caller = sym_id,
                            .block = blk,
                            .inst = i,
                            .target = target,
                            .indirect = false,
                            .tail = o == .tail_call,
                            .loc = f.loc(i),
                        });
                        if (target < sym_count and std.mem.indexOfScalar(SymbolId, adj[sym_id].items, target) == null) {
                            try adj[sym_id].append(gpa, target);
                        }
                    },
                    .call_indirect, .tail_call_indirect => {
                        const target_v = f.operand(i, 0);
                        if (resolveTargetValue(f, target_v)) |resolved| {
                            try sites.append(gpa, .{
                                .caller = sym_id,
                                .block = blk,
                                .inst = i,
                                .target = resolved,
                                .indirect = true,
                                .tail = o == .tail_call_indirect,
                                .loc = f.loc(i),
                            });
                            if (resolved < sym_count and std.mem.indexOfScalar(SymbolId, adj[sym_id].items, resolved) == null) {
                                try adj[sym_id].append(gpa, resolved);
                            }
                        } else if (findDeclaredTargets(declared_indirect, sym_id, i)) |targets| {
                            for (targets) |t| {
                                try sites.append(gpa, .{
                                    .caller = sym_id,
                                    .block = blk,
                                    .inst = i,
                                    .target = t,
                                    .indirect = true,
                                    .tail = o == .tail_call_indirect,
                                    .loc = f.loc(i),
                                });
                                if (t < sym_count and std.mem.indexOfScalar(SymbolId, adj[sym_id].items, t) == null) {
                                    try adj[sym_id].append(gpa, t);
                                }
                            }
                        } else {
                            const site: CallSite = .{
                                .caller = sym_id,
                                .block = blk,
                                .inst = i,
                                .target = null,
                                .indirect = true,
                                .tail = o == .tail_call_indirect,
                                .loc = f.loc(i),
                            };
                            try sites.append(gpa, site);
                            try open_indirect.append(gpa, site);
                        }
                    },
                    else => {},
                }
            }
        }
    }

    const edge_offsets = try gpa.alloc(u32, sym_count + 1);
    errdefer gpa.free(edge_offsets);
    var total_edges: u32 = 0;
    for (0..sym_count) |k| {
        edge_offsets[k] = total_edges;
        total_edges += @intCast(adj[k].items.len);
    }
    edge_offsets[sym_count] = total_edges;
    const edge_targets = try gpa.alloc(SymbolId, total_edges);
    errdefer gpa.free(edge_targets);
    for (0..sym_count) |k| {
        @memcpy(edge_targets[edge_offsets[k]..edge_offsets[k + 1]], adj[k].items);
    }

    const disc = try gpa.alloc(u32, sym_count);
    defer gpa.free(disc);
    const lowlink = try gpa.alloc(u32, sym_count);
    defer gpa.free(lowlink);
    const on_stack = try gpa.alloc(bool, sym_count);
    defer gpa.free(on_stack);
    @memset(disc, none);
    @memset(lowlink, none);
    @memset(on_stack, false);

    const scc_of = try gpa.alloc(u32, sym_count);
    errdefer gpa.free(scc_of);
    @memset(scc_of, none);
    const is_recursive = try gpa.alloc(bool, sym_count);
    errdefer gpa.free(is_recursive);
    @memset(is_recursive, false);

    var tarjan_stack: std.ArrayList(SymbolId) = .empty;
    defer tarjan_stack.deinit(gpa);
    const Frame = struct { node: SymbolId, edge: u32 };
    var dfs_stack: std.ArrayList(Frame) = .empty;
    defer dfs_stack.deinit(gpa);

    var postorder: std.ArrayList(SymbolId) = .empty;
    errdefer postorder.deinit(gpa);
    var cycles: std.ArrayList(Cycle) = .empty;
    errdefer {
        for (cycles.items) |*c| c.deinit(gpa);
        cycles.deinit(gpa);
    }

    var next_disc: u32 = 0;
    var next_scc: u32 = 0;

    for (0..sym_count) |start_idx| {
        const start: SymbolId = @intCast(start_idx);
        if (disc[start] != none) continue;
        disc[start] = next_disc;
        lowlink[start] = next_disc;
        next_disc += 1;
        on_stack[start] = true;
        try tarjan_stack.append(gpa, start);
        try dfs_stack.append(gpa, .{ .node = start, .edge = edge_offsets[start] });

        while (dfs_stack.items.len != 0) {
            const top = &dfs_stack.items[dfs_stack.items.len - 1];
            const u = top.node;
            if (top.edge < edge_offsets[u + 1]) {
                const v = edge_targets[top.edge];
                top.edge += 1;
                if (disc[v] == none) {
                    disc[v] = next_disc;
                    lowlink[v] = next_disc;
                    next_disc += 1;
                    on_stack[v] = true;
                    try tarjan_stack.append(gpa, v);
                    try dfs_stack.append(gpa, .{ .node = v, .edge = edge_offsets[v] });
                } else if (on_stack[v]) {
                    lowlink[u] = @min(lowlink[u], disc[v]);
                }
                continue;
            }
            _ = dfs_stack.pop();
            if (dfs_stack.items.len != 0) {
                const parent = dfs_stack.items[dfs_stack.items.len - 1].node;
                lowlink[parent] = @min(lowlink[parent], lowlink[u]);
            }
            if (lowlink[u] == disc[u]) {
                const scc_id = next_scc;
                next_scc += 1;
                var members: std.ArrayList(SymbolId) = .empty;
                errdefer members.deinit(gpa);
                while (true) {
                    const w = tarjan_stack.pop().?;
                    on_stack[w] = false;
                    scc_of[w] = scc_id;
                    try members.append(gpa, w);
                    try postorder.append(gpa, w);
                    if (w == u) break;
                }
                const self_loop = members.items.len == 1 and
                    std.mem.indexOfScalar(SymbolId, edge_targets[edge_offsets[u]..edge_offsets[u + 1]], u) != null;
                if (members.items.len > 1 or self_loop) {
                    for (members.items) |member| is_recursive[member] = true;
                    try cycles.append(gpa, .{
                        .members = try members.toOwnedSlice(gpa),
                        .self_loop = self_loop,
                    });
                } else {
                    members.deinit(gpa);
                }
            }
        }
    }

    return .{
        .sym_count = sym_count,
        .edge_offsets = edge_offsets,
        .edge_targets = edge_targets,
        .call_sites = try sites.toOwnedSlice(gpa),
        .open_indirect_calls = try open_indirect.toOwnedSlice(gpa),
        .postorder = try postorder.toOwnedSlice(gpa),
        .scc_of = scc_of,
        .is_recursive = is_recursive,
        .cycles = try cycles.toOwnedSlice(gpa),
    };
}

pub const LoopBound = union(enum) {
    exact: u64,
    incomplete: IncompleteReason,
};

pub const LoopInfo = struct {
    header: BlockId,
    latches: []BlockId,
    body: []BlockId,
    iv: ?Value = null,
    bound: LoopBound,
    loc: Loc = 0,

    pub fn deinit(self: *LoopInfo, gpa: Allocator) void {
        gpa.free(self.latches);
        gpa.free(self.body);
        self.* = undefined;
    }

    pub fn containsBlock(self: *const LoopInfo, blk: BlockId) bool {
        return std.mem.indexOfScalar(BlockId, self.body, blk) != null;
    }
};

pub const FunctionLoops = struct {
    loops: []LoopInfo = &.{},

    pub fn deinit(self: *FunctionLoops, gpa: Allocator) void {
        for (self.loops) |*l| l.deinit(gpa);
        gpa.free(self.loops);
        self.* = undefined;
    }

    pub fn boundForHeader(self: *const FunctionLoops, header: BlockId) ?u64 {
        for (self.loops) |l| {
            if (l.header == header) {
                return switch (l.bound) {
                    .exact => |n| n,
                    .incomplete => null,
                };
            }
        }
        return null;
    }
};

pub const SmtOracle = struct {
    context: *anyopaque,
    prove_loop_bound: *const fn (
        context: *anyopaque,
        m: *const Module,
        f: *const Function,
        header: BlockId,
    ) ?u64,
};

const IntRange = struct {
    lo: u64,
    hi: u64,
};

fn valueRange(f: *const Function, known: []const ?fact_mod.Fact, v: Value) ?IntRange {
    if (v >= f.instCount()) return null;
    if (f.op(v) == .iconst) {
        const c = f.iconstValue(v);
        return .{ .lo = c, .hi = c };
    }
    if (v < known.len) {
        if (known[v]) |k| {
            if (k.kind == .range) return .{ .lo = k.lo, .hi = k.hi };
        }
    }
    return null;
}

fn valueRangeOrFull(f: *const Function, known: []const ?fact_mod.Fact, v: Value) ?IntRange {
    if (valueRange(f, known, v)) |r| return r;
    const t = f.ty(v);
    if (!t.isInt()) return null;
    return .{ .lo = 0, .hi = t.mask() };
}

fn joinRange(a: ?IntRange, b: ?IntRange) ?IntRange {
    const x = a orelse return null;
    const y = b orelse return null;
    return .{ .lo = @min(x.lo, y.lo), .hi = @max(x.hi, y.hi) };
}

const StepUpdate = union(enum) {
    add_pos: struct { lo: u64, hi: u64 },
    sub_pos: struct { lo: u64, hi: u64 },
    lshr_pos: u64,
    shl_pos: u64,
    bit_clear: void,
};

fn joinStepUpdate(a: StepUpdate, b: StepUpdate) ?StepUpdate {
    return switch (a) {
        .add_pos => |x| switch (b) {
            .add_pos => |y| .{ .add_pos = .{ .lo = @min(x.lo, y.lo), .hi = @max(x.hi, y.hi) } },
            else => null,
        },
        .sub_pos => |x| switch (b) {
            .sub_pos => |y| .{ .sub_pos = .{ .lo = @min(x.lo, y.lo), .hi = @max(x.hi, y.hi) } },
            else => null,
        },
        .lshr_pos => |x| switch (b) {
            .lshr_pos => |y| .{ .lshr_pos = @min(x, y) },
            else => null,
        },
        .shl_pos => |x| switch (b) {
            .shl_pos => |y| .{ .shl_pos = @min(x, y) },
            else => null,
        },
        .bit_clear => switch (b) {
            .bit_clear => .bit_clear,
            else => null,
        },
    };
}

fn isMinusOne(f: *const Function, v: Value, iv: Value, t: Type) bool {
    if (v >= f.instCount()) return false;
    const mask = t.mask();
    return switch (f.op(v)) {
        .sub => f.a(v) == iv and f.op(f.b(v)) == .iconst and (f.iconstValue(f.b(v)) & mask) == 1,
        .add => (f.a(v) == iv and f.op(f.b(v)) == .iconst and (f.iconstValue(f.b(v)) & mask) == mask) or
            (f.b(v) == iv and f.op(f.a(v)) == .iconst and (f.iconstValue(f.a(v)) & mask) == mask),
        else => false,
    };
}

fn isNegSelf(f: *const Function, v: Value, iv: Value, t: Type) bool {
    if (v >= f.instCount()) return false;
    return f.op(v) == .sub and f.b(v) == iv and f.op(f.a(v)) == .iconst and (f.iconstValue(f.a(v)) & t.mask()) == 0;
}

fn isIsolateLsb(f: *const Function, v: Value, iv: Value, t: Type) bool {
    if (v >= f.instCount()) return false;
    if (f.op(v) != .@"and") return false;
    return (f.a(v) == iv and isNegSelf(f, f.b(v), iv, t)) or
        (f.b(v) == iv and isNegSelf(f, f.a(v), iv, t));
}

fn classifyUpdate(f: *const Function, known: []const ?fact_mod.Fact, iv: Value, next_v: Value) ?StepUpdate {
    if (next_v >= f.instCount()) return null;
    const o = f.op(next_v);
    const t = f.ty(iv);
    if (!t.isInt() or t.isVector()) return null;
    switch (o) {
        .add => {
            const other = if (f.a(next_v) == iv) f.b(next_v) else if (f.b(next_v) == iv) f.a(next_v) else return null;
            if (f.op(other) == .iconst) {
                const raw = f.iconstValue(other);
                const signed = function_mod.signExtend(raw, t);
                if (signed > 0) {
                    const mag: u64 = @intCast(signed);
                    return .{ .add_pos = .{ .lo = mag, .hi = mag } };
                } else if (signed < 0) {
                    const mag: u64 = @intCast(-@as(i128, signed));
                    return .{ .sub_pos = .{ .lo = mag, .hi = mag } };
                }
                return null;
            }
            const r = valueRange(f, known, other) orelse return null;
            if (r.lo >= 1 and r.hi <= (t.mask() >> 1)) {
                return .{ .add_pos = .{ .lo = r.lo, .hi = r.hi } };
            }
            return null;
        },
        .sub => {
            if (f.a(next_v) != iv) return null;
            if (isIsolateLsb(f, f.b(next_v), iv, t)) return .bit_clear;
            const rhs = f.b(next_v);
            if (f.op(rhs) == .iconst) {
                const raw = f.iconstValue(rhs);
                const signed = function_mod.signExtend(raw, t);
                if (signed > 0) {
                    const mag: u64 = @intCast(signed);
                    return .{ .sub_pos = .{ .lo = mag, .hi = mag } };
                } else if (signed < 0) {
                    const mag: u64 = @intCast(-@as(i128, signed));
                    return .{ .add_pos = .{ .lo = mag, .hi = mag } };
                }
                return null;
            }
            const r = valueRange(f, known, rhs) orelse return null;
            if (r.lo >= 1 and r.hi <= (t.mask() >> 1)) return .{ .sub_pos = .{ .lo = r.lo, .hi = r.hi } };
            return null;
        },
        .@"and" => {
            if ((f.a(next_v) == iv and isMinusOne(f, f.b(next_v), iv, t)) or
                (f.b(next_v) == iv and isMinusOne(f, f.a(next_v), iv, t)))
            {
                return .bit_clear;
            }
            return null;
        },
        .xor => {
            if ((f.a(next_v) == iv and isIsolateLsb(f, f.b(next_v), iv, t)) or
                (f.b(next_v) == iv and isIsolateLsb(f, f.a(next_v), iv, t)))
            {
                return .bit_clear;
            }
            return null;
        },
        .lshr => {
            if (f.a(next_v) != iv) return null;
            const r = valueRange(f, known, f.b(next_v)) orelse return null;
            if (r.lo >= 1 and r.hi < t.bits()) return .{ .lshr_pos = r.lo };
            return null;
        },
        .shl => {
            if (f.a(next_v) != iv) return null;
            const r = valueRange(f, known, f.b(next_v)) orelse return null;
            if (r.lo >= 1 and r.hi < t.bits()) return .{ .shl_pos = r.lo };
            return null;
        },
        else => return null,
    }
}

fn signedMaxI128(t: Type) i128 {
    return @as(i128, @intCast(t.mask() >> 1));
}

fn signedMinI128(t: Type) i128 {
    return -signedMaxI128(t) - 1;
}

fn toSignedI128(v: u64, t: Type) i128 {
    return @as(i128, function_mod.signExtend(v, t));
}

fn signedRange(r: IntRange, t: Type) ?struct { lo: i128, hi: i128 } {
    if (r.lo == r.hi) {
        const s = toSignedI128(r.lo, t);
        return .{ .lo = s, .hi = s };
    }
    const smax = t.mask() >> 1;
    if (r.hi <= smax) {
        return .{ .lo = @intCast(r.lo), .hi = @intCast(r.hi) };
    }
    if (r.lo > smax) {
        return .{ .lo = toSignedI128(r.lo, t), .hi = toSignedI128(r.hi, t) };
    }
    return null;
}

fn ceilDivU128(num: u128, den: u128) u128 {
    return (num + den - 1) / den;
}

fn bitLengthU128(v: u128) u64 {
    if (v == 0) return 0;
    return @intCast(128 - @clz(v));
}

fn computeBoundForGuard(
    t: Type,
    cond: IntCond,
    init: IntRange,
    limit: IntRange,
    step: StepUpdate,
    post_tested: bool,
) ?u64 {
    const mask: u128 = t.mask();
    const bits: u64 = t.bits();
    switch (step) {
        .bit_clear => {
            if (bits == 0) return null;
            if (cond == .ne and limit.lo == 0 and limit.hi == 0) {
                if (init.hi == 0) return if (post_tested) 1 else 0;
                return bits;
            }
            if (cond == .ugt) {
                if (init.hi <= limit.lo) return if (post_tested) 1 else 0;
                return bits;
            }
            if (cond == .uge and limit.lo >= 1) {
                if (init.hi < limit.lo) return if (post_tested) 1 else 0;
                return bits;
            }
            if (cond == .sgt) {
                const sl = signedRange(limit, t) orelse return null;
                if (sl.lo < 0) return null;
                return bits;
            }
            if (cond == .sge) {
                const sl = signedRange(limit, t) orelse return null;
                if (sl.lo < 1) return null;
                return bits;
            }
            return null;
        },
        .lshr_pos => |k| {
            if (cond == .ne and limit.lo == 0 and limit.hi == 0) {
                return (bits + k - 1) / k + @intFromBool(post_tested);
            }
            if (cond == .ugt or (cond == .uge and limit.lo >= 1)) {
                return (bits + k - 1) / k + @intFromBool(post_tested);
            }
            return null;
        },
        .shl_pos => |k| {
            if (cond == .ne and limit.lo == 0 and limit.hi == 0) {
                return (bits + k - 1) / k + @intFromBool(post_tested);
            }
            return null;
        },
        .add_pos => |st| {
            const s_lo: u128 = st.lo;
            const s_hi: u128 = st.hi;
            switch (cond) {
                .ult => {
                    if (init.lo >= limit.hi) {
                        if (!post_tested) return 0;
                        if (@as(u128, init.hi) + s_hi > mask) return null;
                        return 1;
                    }
                    if (s_hi > 1 and @as(u128, limit.hi) + s_hi - 1 > mask) return null;
                    if (post_tested and @as(u128, init.hi) + s_hi > mask) return null;
                    const trips = ceilDivU128(@as(u128, limit.hi) - @as(u128, init.lo), s_lo);
                    return std.math.cast(u64, trips);
                },
                .ule => {
                    if (init.lo > limit.hi) {
                        if (!post_tested) return 0;
                        if (@as(u128, init.hi) + s_hi > mask) return null;
                        return 1;
                    }
                    if (@as(u128, limit.hi) + s_hi > mask) return null;
                    if (post_tested and @as(u128, init.hi) + s_hi > mask) return null;
                    const trips = (@as(u128, limit.hi) - @as(u128, init.lo)) / s_lo + 1;
                    return std.math.cast(u64, trips);
                },
                .ne => {
                    if (init.lo != init.hi or limit.lo != limit.hi or s_lo != s_hi) return null;
                    if (init.lo > limit.lo) return null;
                    if (post_tested and init.lo == limit.lo) return null;
                    const diff: u128 = @as(u128, limit.lo) - @as(u128, init.lo);
                    if (diff % s_lo != 0) return null;
                    return std.math.cast(u64, diff / s_lo);
                },
                .slt => {
                    const si = signedRange(init, t) orelse return null;
                    const sl = signedRange(limit, t) orelse return null;
                    if (si.lo >= sl.hi) {
                        if (!post_tested) return 0;
                        if (si.hi + @as(i128, @intCast(s_hi)) > signedMaxI128(t)) return null;
                        return 1;
                    }
                    if (s_hi > 1 and sl.hi + @as(i128, @intCast(s_hi)) - 1 > signedMaxI128(t)) return null;
                    if (post_tested and si.hi + @as(i128, @intCast(s_hi)) > signedMaxI128(t)) return null;
                    const diff: u128 = @intCast(sl.hi - si.lo);
                    return std.math.cast(u64, ceilDivU128(diff, s_lo));
                },
                .sle => {
                    const si = signedRange(init, t) orelse return null;
                    const sl = signedRange(limit, t) orelse return null;
                    if (si.lo > sl.hi) {
                        if (!post_tested) return 0;
                        if (si.hi + @as(i128, @intCast(s_hi)) > signedMaxI128(t)) return null;
                        return 1;
                    }
                    if (sl.hi + @as(i128, @intCast(s_hi)) > signedMaxI128(t)) return null;
                    if (post_tested and si.hi + @as(i128, @intCast(s_hi)) > signedMaxI128(t)) return null;
                    const diff: u128 = @intCast(sl.hi - si.lo);
                    return std.math.cast(u64, diff / s_lo + 1);
                },
                else => return null,
            }
        },
        .sub_pos => |st| {
            const s_lo: u128 = st.lo;
            const s_hi: u128 = st.hi;
            switch (cond) {
                .ugt => {
                    if (init.hi <= limit.lo) {
                        if (!post_tested) return 0;
                        if (@as(u128, init.lo) < s_hi) return null;
                        return 1;
                    }
                    if (s_hi > 1 and @as(u128, limit.lo) + 1 < s_hi) return null;
                    if (post_tested and @as(u128, init.lo) < s_hi) return null;
                    const trips = ceilDivU128(@as(u128, init.hi) - @as(u128, limit.lo), s_lo);
                    return std.math.cast(u64, trips);
                },
                .uge => {
                    if (init.hi < limit.lo) {
                        if (!post_tested) return 0;
                        if (@as(u128, init.lo) < s_hi) return null;
                        return 1;
                    }
                    if (@as(u128, limit.lo) < s_hi) return null;
                    if (post_tested and @as(u128, init.lo) < s_hi) return null;
                    const trips = (@as(u128, init.hi) - @as(u128, limit.lo)) / s_lo + 1;
                    return std.math.cast(u64, trips);
                },
                .ne => {
                    if (init.lo != init.hi or limit.lo != limit.hi or s_lo != s_hi) return null;
                    if (init.lo < limit.lo) return null;
                    if (post_tested and init.lo == limit.lo) return null;
                    const diff: u128 = @as(u128, init.lo) - @as(u128, limit.lo);
                    if (diff % s_lo != 0) return null;
                    return std.math.cast(u64, diff / s_lo);
                },
                .sgt => {
                    const si = signedRange(init, t) orelse return null;
                    const sl = signedRange(limit, t) orelse return null;
                    if (si.hi <= sl.lo) {
                        if (!post_tested) return 0;
                        if (si.lo - @as(i128, @intCast(s_hi)) < signedMinI128(t)) return null;
                        return 1;
                    }
                    if (s_hi > 1 and sl.lo + 1 - @as(i128, @intCast(s_hi)) < signedMinI128(t)) return null;
                    if (post_tested and si.lo - @as(i128, @intCast(s_hi)) < signedMinI128(t)) return null;
                    const diff: u128 = @intCast(si.hi - sl.lo);
                    return std.math.cast(u64, ceilDivU128(diff, s_lo));
                },
                .sge => {
                    const si = signedRange(init, t) orelse return null;
                    const sl = signedRange(limit, t) orelse return null;
                    if (si.hi < sl.lo) {
                        if (!post_tested) return 0;
                        if (si.lo - @as(i128, @intCast(s_hi)) < signedMinI128(t)) return null;
                        return 1;
                    }
                    if (sl.lo - @as(i128, @intCast(s_hi)) < signedMinI128(t)) return null;
                    if (post_tested and si.lo - @as(i128, @intCast(s_hi)) < signedMinI128(t)) return null;
                    const diff: u128 = @intCast(si.hi - sl.lo);
                    return std.math.cast(u64, diff / s_lo + 1);
                },
                else => return null,
            }
        },
    }
}

fn dominatesAllLatches(tree: *const dom.Tree, blk: BlockId, latches: []const BlockId) bool {
    for (latches) |latch| {
        if (!tree.dominates(blk, latch)) return false;
    }
    return true;
}

fn memFactOfDepth(
    m: *const Module,
    f: *const Function,
    known: []const ?fact_mod.Fact,
    v: Value,
    depth: u8,
) ?fact_mod.Fact {
    if (depth >= 16 or v >= f.instCount()) return null;
    if (v < known.len) {
        if (known[v]) |k| {
            if (k.kind == .mem) return k;
        }
    }
    if (primitives.decode(m, f, v)) |ev| {
        if (ev == .acquire) return memFactOfDepth(m, f, known, ev.acquire.resource_in, depth + 1);
    }
    return switch (f.op(v)) {
        .bitcast => memFactOfDepth(m, f, known, f.a(v), depth + 1),
        .slot_addr => fact_mod.Fact.mem(.slot, f.a(v), 0, 0),
        .symbol_addr => if (fact_mod.dataObject(m, f.a(v))) fact_mod.Fact.mem(.data, f.a(v), 0, 0) else null,
        .param => if (v < f.blocks[0].end() and m.sig(f.sig).params[f.a(v)].extent != 0)
            fact_mod.Fact.mem(.param, f.a(v), 0, 0)
        else
            null,
        .ptr_add => blk: {
            const base = memFactOfDepth(m, f, known, f.a(v), depth + 1) orelse break :blk null;
            const off = valueRange(f, known, f.b(v)) orelse break :blk null;
            const lo = @as(u128, base.lo) + off.lo;
            const hi = @as(u128, base.hi) + off.hi;
            if (hi > std.math.maxInt(u64)) break :blk null;
            break :blk fact_mod.Fact.mem(base.object, base.id, @intCast(lo), @intCast(hi));
        },
        else => null,
    };
}

fn memFactOf(
    m: *const Module,
    f: *const Function,
    known: []const ?fact_mod.Fact,
    v: Value,
) ?fact_mod.Fact {
    return memFactOfDepth(m, f, known, v, 0);
}

fn unwrapPtrIdentity(m: *const Module, f: *const Function, v: Value) Value {
    var cur = v;
    var depth: u8 = 0;
    while (depth < 16 and cur < f.instCount()) : (depth += 1) {
        if (primitives.decode(m, f, cur)) |ev| {
            if (ev == .acquire) {
                cur = ev.acquire.resource_in;
                continue;
            }
        }
        if (f.op(cur) == .bitcast) {
            cur = f.a(cur);
            continue;
        }
        return cur;
    }
    return cur;
}

fn isMultipleOf(
    f: *const Function,
    known: []const ?fact_mod.Fact,
    v: Value,
    stride: u64,
    depth: u8,
) bool {
    if (stride == 1) return true;
    if (stride == 0 or depth >= 8 or v >= f.instCount()) return false;
    const t = f.ty(v);
    if (!t.isInt() or t.isVector() or t.bits() == 0) return false;
    const bits = t.bits();
    const mask = t.mask();
    const pow2_mod_ok = std.math.isPowerOfTwo(stride) and
        (bits >= 64 or stride <= (@as(u64, 1) << @intCast(bits)));
    return switch (f.op(v)) {
        .iconst => ((f.iconstValue(v) & mask) % stride) == 0,
        .zext => isMultipleOf(f, known, f.a(v), stride, depth + 1),
        .mul => blk: {
            if (pow2_mod_ok) {
                break :blk (f.op(f.b(v)) == .iconst and ((f.iconstValue(f.b(v)) & mask) % stride) == 0) or
                    (f.op(f.a(v)) == .iconst and ((f.iconstValue(f.a(v)) & mask) % stride) == 0) or
                    isMultipleOf(f, known, f.a(v), stride, depth + 1) or
                    isMultipleOf(f, known, f.b(v), stride, depth + 1);
            }
            const ra = valueRange(f, known, f.a(v)) orelse break :blk false;
            const rb = valueRange(f, known, f.b(v)) orelse break :blk false;
            if (@as(u128, ra.hi) * @as(u128, rb.hi) > mask) break :blk false;
            break :blk isMultipleOf(f, known, f.a(v), stride, depth + 1) or
                isMultipleOf(f, known, f.b(v), stride, depth + 1);
        },
        .shl => blk: {
            if (pow2_mod_ok) {
                if (f.op(f.b(v)) == .iconst) {
                    const k = f.iconstValue(f.b(v)) & mask;
                    if (k < bits and ((@as(u64, 1) << @intCast(k)) % stride) == 0) break :blk true;
                }
                break :blk isMultipleOf(f, known, f.a(v), stride, depth + 1);
            }
            if (f.op(f.b(v)) != .iconst) break :blk false;
            const k = f.iconstValue(f.b(v)) & mask;
            if (k >= bits) break :blk false;
            const ra = valueRange(f, known, f.a(v)) orelse break :blk false;
            if (ra.hi > (mask >> @intCast(k))) break :blk false;
            break :blk isMultipleOf(f, known, f.a(v), stride, depth + 1);
        },
        .@"and" => blk: {
            if (!pow2_mod_ok) break :blk false;
            const rem_mask = stride - 1;
            if (f.op(f.b(v)) == .iconst and ((f.iconstValue(f.b(v)) & mask) & rem_mask) == 0) break :blk true;
            if (f.op(f.a(v)) == .iconst and ((f.iconstValue(f.a(v)) & mask) & rem_mask) == 0) break :blk true;
            break :blk false;
        },
        .add => blk: {
            if (!isMultipleOf(f, known, f.a(v), stride, depth + 1) or !isMultipleOf(f, known, f.b(v), stride, depth + 1)) {
                break :blk false;
            }
            if (pow2_mod_ok) break :blk true;
            const ra = valueRange(f, known, f.a(v)) orelse break :blk false;
            const rb = valueRange(f, known, f.b(v)) orelse break :blk false;
            break :blk @as(u128, ra.hi) + @as(u128, rb.hi) <= mask;
        },
        .sub => blk: {
            if (!isMultipleOf(f, known, f.a(v), stride, depth + 1) or !isMultipleOf(f, known, f.b(v), stride, depth + 1)) {
                break :blk false;
            }
            if (pow2_mod_ok) break :blk true;
            const ra = valueRange(f, known, f.a(v)) orelse break :blk false;
            const rb = valueRange(f, known, f.b(v)) orelse break :blk false;
            break :blk ra.lo >= rb.hi;
        },
        else => false,
    };
}

fn endOffsetAligned(
    m: *const Module,
    f: *const Function,
    known: []const ?fact_mod.Fact,
    end_v: Value,
    obj_fact: fact_mod.Fact,
    init_off: u64,
    stride: u64,
) bool {
    if (stride == 0) return false;
    if (memFactOf(m, f, known, end_v)) |em| {
        if (em.object == obj_fact.object and em.id == obj_fact.id and em.lo == em.hi) {
            return em.lo >= init_off and (em.lo - init_off) % stride == 0;
        }
    }
    const unwrapped = unwrapPtrIdentity(m, f, end_v);
    if (unwrapped >= f.instCount() or f.op(unwrapped) != .ptr_add) return false;
    const base_f = memFactOf(m, f, known, f.a(unwrapped)) orelse return false;
    if (base_f.object != obj_fact.object or base_f.id != obj_fact.id) return false;
    if (base_f.lo != base_f.hi or base_f.lo < init_off) return false;
    if ((base_f.lo - init_off) % stride != 0) return false;
    return isMultipleOf(f, known, f.b(unwrapped), stride, 0);
}

fn derivePtrCursorBound(
    m: *const Module,
    f: *const Function,
    tree: *const dom.Tree,
    known: []const ?fact_mod.Fact,
    header: BlockId,
    latches: []const BlockId,
    body: []const BlockId,
    param_idx: usize,
    iv: Value,
) ?u64 {
    var obj_fact: ?fact_mod.Fact = null;
    var obj_extent: u64 = 0;
    var init_range: ?IntRange = null;
    var has_init = false;
    var init_ok = true;
    var step_range: ?IntRange = null;
    var back_ok = true;
    var latch_val: Value = none;

    for (tree.order) |pred| {
        const term = f.terminator(pred);
        var it = f.successors(term);
        while (it.next()) |e| {
            if (e.block != header) continue;
            const arg = e.args[param_idx];
            const in_loop = std.mem.indexOfScalar(BlockId, body, pred) != null;
            if (!in_loop) {
                const mf = memFactOf(m, f, known, arg) orelse {
                    init_ok = false;
                    continue;
                };
                const ext = fact_mod.extent(m, f, mf);
                if (ext == 0 or mf.hi > ext) {
                    init_ok = false;
                    continue;
                }
                if (obj_fact) |prev| {
                    if (prev.object != mf.object or prev.id != mf.id) {
                        init_ok = false;
                        continue;
                    }
                } else {
                    obj_fact = mf;
                    obj_extent = ext;
                }
                const r: IntRange = .{ .lo = mf.lo, .hi = mf.hi };
                if (!has_init) {
                    init_range = r;
                    has_init = true;
                } else {
                    init_range = joinRange(init_range, r);
                }
            } else {
                if (arg >= f.instCount() or f.op(arg) != .ptr_add or f.a(arg) != iv) {
                    back_ok = false;
                    continue;
                }
                const sr = valueRange(f, known, f.b(arg)) orelse {
                    back_ok = false;
                    continue;
                };
                if (sr.lo < 1 or sr.hi > (std.math.maxInt(u64) >> 1)) {
                    back_ok = false;
                    continue;
                }
                if (latch_val == none) latch_val = arg;
                step_range = if (step_range) |prev| joinRange(prev, sr) else sr;
            }
        }
    }
    if (!init_ok or !has_init or obj_fact == null or init_range == null or !back_ok or step_range == null) return null;

    const init = init_range.?;
    const st = step_range.?;
    const s_lo: u128 = st.lo;
    const s_hi: u128 = st.hi;
    const ext_u128: u128 = obj_extent;
    var best: ?u64 = null;

    for (body) |exit_blk| {
        if (!dominatesAllLatches(tree, exit_blk, latches)) continue;
        const term = f.terminator(exit_blk);
        if (f.op(term) != .cond_br) continue;
        const cond_v = f.a(term);
        if (f.op(cond_v) != .icmp) continue;
        const then_in = std.mem.indexOfScalar(BlockId, body, f.succ(term, 0).block) != null;
        const else_in = std.mem.indexOfScalar(BlockId, body, f.succ(term, 1).block) != null;
        if (then_in == else_in) continue;

        var stay_cond = f.intCond(cond_v);
        if (!then_in) stay_cond = stay_cond.inverted();

        const lhs = f.a(cond_v);
        const rhs = f.b(cond_v);
        var post_tested = false;
        var limit_v: Value = none;
        if (lhs == iv) {
            limit_v = rhs;
        } else if (rhs == iv) {
            limit_v = lhs;
            stay_cond = stay_cond.swapped();
        } else if (latches.len == 1 and latch_val != none and lhs == latch_val) {
            limit_v = rhs;
            post_tested = true;
        } else if (latches.len == 1 and latch_val != none and rhs == latch_val) {
            limit_v = lhs;
            stay_cond = stay_cond.swapped();
            post_tested = true;
        } else continue;

        if (!isLoopInvariant(f, tree, header, body, limit_v)) continue;
        const end_mem = memFactOf(m, f, known, limit_v) orelse continue;
        if (end_mem.object != obj_fact.?.object or end_mem.id != obj_fact.?.id) continue;
        if (end_mem.hi > obj_extent) continue;

        const bound: ?u64 = switch (stay_cond) {
            .ult => blk: {
                if (init.lo >= end_mem.hi) {
                    if (!post_tested) break :blk 0;
                    if (@as(u128, init.hi) + s_hi <= ext_u128) break :blk 1;
                    break :blk null;
                }
                const trips = ceilDivU128(@as(u128, end_mem.hi) - @as(u128, init.lo), s_lo);
                const general_ok = @as(u128, end_mem.hi) + s_hi - 1 <= ext_u128 and
                    (!post_tested or @as(u128, init.hi) + s_hi <= ext_u128);
                const exact_ok = init.lo == init.hi and end_mem.lo == end_mem.hi and st.lo == st.hi and
                    @as(u128, init.lo) + trips * s_lo <= ext_u128;
                const aligned_ok = init.lo == init.hi and st.lo == st.hi and
                    endOffsetAligned(m, f, known, limit_v, obj_fact.?, init.lo, st.lo) and
                    (!post_tested or init.lo < end_mem.lo or @as(u128, init.hi) + s_hi <= ext_u128);
                if (!general_ok and !exact_ok and !aligned_ok) break :blk null;
                break :blk std.math.cast(u64, trips);
            },
            .ule => blk: {
                if (init.lo > end_mem.hi) {
                    if (!post_tested) break :blk 0;
                    if (@as(u128, init.hi) + s_hi <= ext_u128) break :blk 1;
                    break :blk null;
                }
                const trips = (@as(u128, end_mem.hi) - @as(u128, init.lo)) / s_lo + 1;
                const general_ok = @as(u128, end_mem.hi) + s_hi <= ext_u128 and
                    (!post_tested or @as(u128, init.hi) + s_hi <= ext_u128);
                const exact_ok = init.lo == init.hi and end_mem.lo == end_mem.hi and st.lo == st.hi and
                    @as(u128, init.lo) + trips * s_lo <= ext_u128;
                if (!general_ok and !exact_ok) break :blk null;
                break :blk std.math.cast(u64, trips);
            },
            .ne => blk: {
                if (st.lo != st.hi or init.lo != init.hi) break :blk null;
                if (init.lo > end_mem.lo) break :blk null;
                if (post_tested and init.lo == end_mem.lo) break :blk null;
                if (!endOffsetAligned(m, f, known, limit_v, obj_fact.?, init.lo, st.lo)) break :blk null;
                const trips = (@as(u128, end_mem.hi) - @as(u128, init.lo)) / s_lo;
                break :blk std.math.cast(u64, trips);
            },
            else => null,
        };
        if (bound) |n| {
            if (best == null or n < best.?) best = n;
        }
    }
    return best;
}

const CoupledAdditive = struct {
    min_shrink: u64,
    max_lo_step: u64,
    max_hi_step: u64,

    fn join(a: CoupledAdditive, b: CoupledAdditive) CoupledAdditive {
        return .{
            .min_shrink = @min(a.min_shrink, b.min_shrink),
            .max_lo_step = @max(a.max_lo_step, b.max_lo_step),
            .max_hi_step = @max(a.max_hi_step, b.max_hi_step),
        };
    }
};

fn classifyAdditiveCoupled(
    f: *const Function,
    known: []const ?fact_mod.Fact,
    lo_iv: Value,
    hi_iv: Value,
    next_lo: Value,
    next_hi: Value,
    depth: u8,
) ?CoupledAdditive {
    if (depth >= 4 or next_lo >= f.instCount() or next_hi >= f.instCount()) return null;
    if (f.op(next_lo) == .select and f.op(next_hi) == .select) {
        const lvs = f.operandList(next_lo);
        const hvs = f.operandList(next_hi);
        if (lvs[0] == hvs[0]) {
            const t_arm = classifyAdditiveCoupled(f, known, lo_iv, hi_iv, lvs[1], hvs[1], depth + 1) orelse return null;
            const f_arm = classifyAdditiveCoupled(f, known, lo_iv, hi_iv, lvs[2], hvs[2], depth + 1) orelse return null;
            return CoupledAdditive.join(t_arm, f_arm);
        }
    }
    if (f.op(next_lo) == .select) {
        const lvs = f.operandList(next_lo);
        const t_arm = classifyAdditiveCoupled(f, known, lo_iv, hi_iv, lvs[1], next_hi, depth + 1) orelse return null;
        const f_arm = classifyAdditiveCoupled(f, known, lo_iv, hi_iv, lvs[2], next_hi, depth + 1) orelse return null;
        return CoupledAdditive.join(t_arm, f_arm);
    }
    if (f.op(next_hi) == .select) {
        const hvs = f.operandList(next_hi);
        const t_arm = classifyAdditiveCoupled(f, known, lo_iv, hi_iv, next_lo, hvs[1], depth + 1) orelse return null;
        const f_arm = classifyAdditiveCoupled(f, known, lo_iv, hi_iv, next_lo, hvs[2], depth + 1) orelse return null;
        return CoupledAdditive.join(t_arm, f_arm);
    }

    var lo_min: u64 = 0;
    var lo_max: u64 = 0;
    if (next_lo != lo_iv) {
        const st = classifyUpdate(f, known, lo_iv, next_lo) orelse return null;
        switch (st) {
            .add_pos => |r| {
                lo_min = r.lo;
                lo_max = r.hi;
            },
            else => return null,
        }
    }
    var hi_min: u64 = 0;
    var hi_max: u64 = 0;
    if (next_hi != hi_iv) {
        const st = classifyUpdate(f, known, hi_iv, next_hi) orelse return null;
        switch (st) {
            .sub_pos => |r| {
                hi_min = r.lo;
                hi_max = r.hi;
            },
            else => return null,
        }
    }
    const shrink = std.math.add(u64, lo_min, hi_min) catch return null;
    if (shrink < 1) return null;
    return .{
        .min_shrink = shrink,
        .max_lo_step = lo_max,
        .max_hi_step = hi_max,
    };
}

fn isMidpoint(
    f: *const Function,
    v: Value,
    lo_iv: Value,
    hi_iv: Value,
    t: Type,
    signed: bool,
    hi_exact: ?IntRange,
) bool {
    if (v >= f.instCount()) return false;
    const mask = t.mask();
    if (f.op(v) == .add) {
        const half = if (f.a(v) == lo_iv) f.b(v) else if (f.b(v) == lo_iv) f.a(v) else return false;
        if (half >= f.instCount()) return false;
        if (f.op(half) == .lshr and f.op(f.b(half)) == .iconst and (f.iconstValue(f.b(half)) & mask) == 1) {
            const diff = f.a(half);
            if (diff < f.instCount() and f.op(diff) == .sub and f.a(diff) == hi_iv and f.b(diff) == lo_iv) {
                return true;
            }
        }
        return false;
    }
    if (!signed and f.op(v) == .lshr and f.op(f.b(v)) == .iconst and (f.iconstValue(f.b(v)) & mask) == 1) {
        const hi_r = hi_exact orelse return false;
        if (hi_r.hi > (mask >> 1)) return false;
        const sum = f.a(v);
        if (sum < f.instCount() and f.op(sum) == .add) {
            if ((f.a(sum) == lo_iv and f.b(sum) == hi_iv) or (f.a(sum) == hi_iv and f.b(sum) == lo_iv)) {
                return true;
            }
        }
    }
    return false;
}

fn isMidPlusOne(
    f: *const Function,
    v: Value,
    lo_iv: Value,
    hi_iv: Value,
    t: Type,
    signed: bool,
    hi_exact: ?IntRange,
) bool {
    if (v >= f.instCount() or f.op(v) != .add) return false;
    const mask = t.mask();
    if (f.op(f.b(v)) == .iconst and (f.iconstValue(f.b(v)) & mask) == 1) {
        return isMidpoint(f, f.a(v), lo_iv, hi_iv, t, signed, hi_exact);
    }
    if (f.op(f.a(v)) == .iconst and (f.iconstValue(f.a(v)) & mask) == 1) {
        return isMidpoint(f, f.b(v), lo_iv, hi_iv, t, signed, hi_exact);
    }
    return false;
}

fn isMidMinusOne(
    f: *const Function,
    v: Value,
    lo_iv: Value,
    hi_iv: Value,
    t: Type,
    signed: bool,
    hi_exact: ?IntRange,
) bool {
    if (v >= f.instCount()) return false;
    const mask = t.mask();
    if (f.op(v) == .sub and f.op(f.b(v)) == .iconst and (f.iconstValue(f.b(v)) & mask) == 1) {
        return isMidpoint(f, f.a(v), lo_iv, hi_iv, t, signed, hi_exact);
    }
    if (f.op(v) == .add) {
        if (f.op(f.b(v)) == .iconst and (f.iconstValue(f.b(v)) & mask) == mask) {
            return isMidpoint(f, f.a(v), lo_iv, hi_iv, t, signed, hi_exact);
        }
        if (f.op(f.a(v)) == .iconst and (f.iconstValue(f.a(v)) & mask) == mask) {
            return isMidpoint(f, f.b(v), lo_iv, hi_iv, t, signed, hi_exact);
        }
    }
    return false;
}

fn isHalvingCoupled(
    f: *const Function,
    lo_iv: Value,
    hi_iv: Value,
    next_lo: Value,
    next_hi: Value,
    t: Type,
    stay_cond: IntCond,
    lo_exact: ?IntRange,
    hi_exact: ?IntRange,
    depth: u8,
) bool {
    if (depth >= 4 or next_lo >= f.instCount() or next_hi >= f.instCount()) return false;
    if (f.op(next_lo) == .select and f.op(next_hi) == .select) {
        const lvs = f.operandList(next_lo);
        const hvs = f.operandList(next_hi);
        if (lvs[0] == hvs[0]) {
            return isHalvingCoupled(f, lo_iv, hi_iv, lvs[1], hvs[1], t, stay_cond, lo_exact, hi_exact, depth + 1) and
                isHalvingCoupled(f, lo_iv, hi_iv, lvs[2], hvs[2], t, stay_cond, lo_exact, hi_exact, depth + 1);
        }
    }
    if (f.op(next_lo) == .select) {
        const lvs = f.operandList(next_lo);
        return isHalvingCoupled(f, lo_iv, hi_iv, lvs[1], next_hi, t, stay_cond, lo_exact, hi_exact, depth + 1) and
            isHalvingCoupled(f, lo_iv, hi_iv, lvs[2], next_hi, t, stay_cond, lo_exact, hi_exact, depth + 1);
    }
    if (f.op(next_hi) == .select) {
        const hvs = f.operandList(next_hi);
        return isHalvingCoupled(f, lo_iv, hi_iv, next_lo, hvs[1], t, stay_cond, lo_exact, hi_exact, depth + 1) and
            isHalvingCoupled(f, lo_iv, hi_iv, next_lo, hvs[2], t, stay_cond, lo_exact, hi_exact, depth + 1);
    }

    const signed = stay_cond == .slt or stay_cond == .sle;
    const strict = stay_cond == .ult or stay_cond == .slt;

    if (next_hi == hi_iv and isMidPlusOne(f, next_lo, lo_iv, hi_iv, t, signed, hi_exact)) {
        if (strict) return true;
        const hr = hi_exact orelse return false;
        if (signed) {
            const sh = signedRange(hr, t) orelse return false;
            return sh.hi < signedMaxI128(t);
        }
        return hr.hi < t.mask();
    }
    if (next_lo == lo_iv and strict and isMidpoint(f, next_hi, lo_iv, hi_iv, t, signed, hi_exact)) {
        return true;
    }
    if (next_lo == lo_iv and isMidMinusOne(f, next_hi, lo_iv, hi_iv, t, signed, hi_exact)) {
        const lr = lo_exact orelse return false;
        if (signed) {
            const sl = signedRange(lr, t) orelse return false;
            return sl.lo > signedMinI128(t);
        }
        return lr.lo >= 1;
    }
    return false;
}

fn deriveCoupledGapBound(
    f: *const Function,
    tree: *const dom.Tree,
    known: []const ?fact_mod.Fact,
    header: BlockId,
    latches: []const BlockId,
    body: []const BlockId,
) struct { iv: ?Value, bound: ?u64 } {
    const h = f.blocks[header];
    if (h.params < 2) return .{ .iv = null, .bound = null };

    var best: ?u64 = null;
    var best_iv: ?Value = null;

    for (body) |exit_blk| {
        if (!dominatesAllLatches(tree, exit_blk, latches)) continue;
        const term = f.terminator(exit_blk);
        if (f.op(term) != .cond_br) continue;
        const cond_v = f.a(term);
        if (f.op(cond_v) != .icmp) continue;
        const then_in = std.mem.indexOfScalar(BlockId, body, f.succ(term, 0).block) != null;
        const else_in = std.mem.indexOfScalar(BlockId, body, f.succ(term, 1).block) != null;
        if (then_in == else_in) continue;

        var stay_cond = f.intCond(cond_v);
        if (!then_in) stay_cond = stay_cond.inverted();

        var lhs = f.a(cond_v);
        var rhs = f.b(cond_v);
        if (stay_cond == .ugt or stay_cond == .uge or stay_cond == .sgt or stay_cond == .sge) {
            const tmp = lhs;
            lhs = rhs;
            rhs = tmp;
            stay_cond = stay_cond.swapped();
        }
        if (stay_cond != .ult and stay_cond != .ule and stay_cond != .slt and stay_cond != .sle) continue;

        var lo_idx: ?usize = null;
        var hi_idx: ?usize = null;
        var post_tested = false;
        if (lhs >= h.first and lhs < h.first + h.params and rhs >= h.first and rhs < h.first + h.params) {
            lo_idx = lhs - h.first;
            hi_idx = rhs - h.first;
        } else if (latches.len == 1) {
            const latch_term = f.terminator(latches[0]);
            var lit = f.successors(latch_term);
            while (lit.next()) |e| {
                if (e.block != header) continue;
                for (0..h.params) |k| {
                    if (e.args[k] == lhs and lo_idx == null) lo_idx = k;
                    if (e.args[k] == rhs and hi_idx == null) hi_idx = k;
                }
            }
            if (lo_idx != null and hi_idx != null) post_tested = true;
        }
        if (lo_idx == null or hi_idx == null or lo_idx.? == hi_idx.?) continue;

        const lo_iv: Value = h.first + @as(Value, @intCast(lo_idx.?));
        const hi_iv: Value = h.first + @as(Value, @intCast(hi_idx.?));
        const t = f.ty(lo_iv);
        if (!t.isInt() or t.isVector() or t != f.ty(hi_iv)) continue;

        var lo_exact: ?IntRange = null;
        var hi_exact: ?IntRange = null;
        var lo_exact_ok = true;
        var hi_exact_ok = true;
        var has_init = false;
        var has_back = false;
        var additive_acc: ?CoupledAdditive = null;
        var additive_ok = true;
        var halving_ok = !post_tested;

        for (tree.order) |pred| {
            const pterm = f.terminator(pred);
            var pit = f.successors(pterm);
            while (pit.next()) |e| {
                if (e.block != header) continue;
                const in_loop = std.mem.indexOfScalar(BlockId, body, pred) != null;
                const l_arg = e.args[lo_idx.?];
                const h_arg = e.args[hi_idx.?];
                if (!in_loop) {
                    const lr = valueRange(f, known, l_arg);
                    const hr = valueRange(f, known, h_arg);
                    if (lr == null) {
                        lo_exact_ok = false;
                    } else if (!has_init) {
                        lo_exact = lr;
                    } else {
                        lo_exact = joinRange(lo_exact, lr);
                    }
                    if (hr == null) {
                        hi_exact_ok = false;
                    } else if (!has_init) {
                        hi_exact = hr;
                    } else {
                        hi_exact = joinRange(hi_exact, hr);
                    }
                    has_init = true;
                }
            }
        }
        if (!has_init) continue;
        const lo_init_opt = if (lo_exact_ok) lo_exact else null;
        const hi_init_opt = if (hi_exact_ok) hi_exact else null;

        for (tree.order) |pred| {
            const pterm = f.terminator(pred);
            var pit = f.successors(pterm);
            while (pit.next()) |e| {
                if (e.block != header) continue;
                const in_loop = std.mem.indexOfScalar(BlockId, body, pred) != null;
                if (!in_loop) continue;
                has_back = true;
                const l_arg = e.args[lo_idx.?];
                const h_arg = e.args[hi_idx.?];
                if (additive_ok) {
                    if (classifyAdditiveCoupled(f, known, lo_iv, hi_iv, l_arg, h_arg, 0)) |step| {
                        additive_acc = if (additive_acc) |prev| CoupledAdditive.join(prev, step) else step;
                    } else {
                        additive_ok = false;
                    }
                }
                if (halving_ok) {
                    if (!isHalvingCoupled(f, lo_iv, hi_iv, l_arg, h_arg, t, stay_cond, lo_init_opt, hi_init_opt, 0)) {
                        halving_ok = false;
                    }
                }
            }
        }
        if (!has_back) continue;

        if (halving_ok) {
            const signed = stay_cond == .slt or stay_cond == .sle;
            const strict = stay_cond == .ult or stay_cond == .slt;
            var max_gap: u128 = t.mask();
            var immediate: ?u64 = null;
            if (lo_init_opt != null and hi_init_opt != null) {
                if (signed) {
                    if (signedRange(lo_init_opt.?, t)) |sl| {
                        if (signedRange(hi_init_opt.?, t)) |sh| {
                            if (strict and sl.lo >= sh.hi) {
                                immediate = 0;
                            } else if (!strict and sl.lo > sh.hi) {
                                immediate = 0;
                            } else {
                                max_gap = @intCast(sh.hi - sl.lo);
                            }
                        }
                    }
                } else {
                    if (strict and lo_init_opt.?.lo >= hi_init_opt.?.hi) {
                        immediate = 0;
                    } else if (!strict and lo_init_opt.?.lo > hi_init_opt.?.hi) {
                        immediate = 0;
                    } else {
                        max_gap = @as(u128, hi_init_opt.?.hi) - @as(u128, lo_init_opt.?.lo);
                    }
                }
            }
            const bound: u64 = immediate orelse if (max_gap == 0)
                (if (strict) 0 else 1)
            else if (strict)
                bitLengthU128(max_gap)
            else
                bitLengthU128(max_gap) + 1;
            if (best == null or bound < best.?) {
                best = bound;
                best_iv = lo_iv;
            }
        }

        if (additive_ok and additive_acc != null and lo_init_opt != null and hi_init_opt != null) {
            const acc = additive_acc.?;
            const lo_r = lo_init_opt.?;
            const hi_r = hi_init_opt.?;
            const mask: u128 = t.mask();
            const min_s: u128 = acc.min_shrink;
            const max_lo: u128 = acc.max_lo_step;
            const max_hi: u128 = acc.max_hi_step;

            const bound: ?u64 = switch (stay_cond) {
                .ult => blk: {
                    const lo_no_wrap = max_lo == 0 or
                        (@as(u128, hi_r.hi) + max_lo - 1 <= mask and (!post_tested or @as(u128, lo_r.hi) + max_lo <= mask));
                    const hi_no_wrap = max_hi == 0 or
                        (@as(u128, lo_r.lo) + 1 >= max_hi and (!post_tested or @as(u128, hi_r.lo) >= max_hi));
                    if (!lo_no_wrap or !hi_no_wrap) break :blk null;
                    if (lo_r.lo >= hi_r.hi) break :blk if (post_tested) 1 else 0;
                    const gap: u128 = @as(u128, hi_r.hi) - @as(u128, lo_r.lo);
                    break :blk std.math.cast(u64, ceilDivU128(gap, min_s));
                },
                .ule => blk: {
                    const lo_no_wrap = max_lo == 0 or
                        (@as(u128, hi_r.hi) + max_lo <= mask and (!post_tested or @as(u128, lo_r.hi) + max_lo <= mask));
                    const hi_no_wrap = max_hi == 0 or
                        (@as(u128, lo_r.lo) >= max_hi and (!post_tested or @as(u128, hi_r.lo) >= max_hi));
                    if (!lo_no_wrap or !hi_no_wrap) break :blk null;
                    if (lo_r.lo > hi_r.hi) break :blk if (post_tested) 1 else 0;
                    const gap: u128 = @as(u128, hi_r.hi) - @as(u128, lo_r.lo);
                    break :blk std.math.cast(u64, gap / min_s + 1);
                },
                .slt => blk: {
                    const sl = signedRange(lo_r, t) orelse break :blk null;
                    const sh = signedRange(hi_r, t) orelse break :blk null;
                    const smax = signedMaxI128(t);
                    const smin = signedMinI128(t);
                    const lo_no_wrap = max_lo == 0 or
                        (sh.hi + @as(i128, @intCast(max_lo)) - 1 <= smax and (!post_tested or sl.hi + @as(i128, @intCast(max_lo)) <= smax));
                    const hi_no_wrap = max_hi == 0 or
                        (sl.lo + 1 - @as(i128, @intCast(max_hi)) >= smin and (!post_tested or sh.lo - @as(i128, @intCast(max_hi)) >= smin));
                    if (!lo_no_wrap or !hi_no_wrap) break :blk null;
                    if (sl.lo >= sh.hi) break :blk if (post_tested) 1 else 0;
                    const gap: u128 = @intCast(sh.hi - sl.lo);
                    break :blk std.math.cast(u64, ceilDivU128(gap, min_s));
                },
                .sle => blk: {
                    const sl = signedRange(lo_r, t) orelse break :blk null;
                    const sh = signedRange(hi_r, t) orelse break :blk null;
                    const smax = signedMaxI128(t);
                    const smin = signedMinI128(t);
                    const lo_no_wrap = max_lo == 0 or
                        (sh.hi + @as(i128, @intCast(max_lo)) <= smax and (!post_tested or sl.hi + @as(i128, @intCast(max_lo)) <= smax));
                    const hi_no_wrap = max_hi == 0 or
                        (sl.lo - @as(i128, @intCast(max_hi)) >= smin and (!post_tested or sh.lo - @as(i128, @intCast(max_hi)) >= smin));
                    if (!lo_no_wrap or !hi_no_wrap) break :blk null;
                    if (sl.lo > sh.hi) break :blk if (post_tested) 1 else 0;
                    const gap: u128 = @intCast(sh.hi - sl.lo);
                    break :blk std.math.cast(u64, gap / min_s + 1);
                },
                else => null,
            };
            if (bound) |n| {
                if (best == null or n < best.?) {
                    best = n;
                    best_iv = lo_iv;
                }
            }
        }
    }
    return .{ .iv = best_iv, .bound = best };
}

fn blockOfValue(f: *const Function, v: Value) BlockId {
    for (f.blocks, 0..) |b, idx| {
        if (v >= b.first and v < b.end()) return @intCast(idx);
    }
    return none;
}

fn isLoopInvariant(f: *const Function, tree: *const dom.Tree, header: BlockId, body: []const BlockId, v: Value) bool {
    if (v >= f.instCount()) return false;
    if (f.op(v) == .iconst) return true;
    const def_blk = blockOfValue(f, v);
    if (def_blk == none) return false;
    if (std.mem.indexOfScalar(BlockId, body, def_blk) != null) return false;
    return tree.dominates(def_blk, header);
}

fn deriveLoopBound(
    m: *const Module,
    f: *const Function,
    tree: *const dom.Tree,
    known: []const ?fact_mod.Fact,
    header: BlockId,
    latches: []const BlockId,
    body: []const BlockId,
    smt_oracle: ?SmtOracle,
) struct { iv: ?Value, bound: LoopBound } {
    const h = f.blocks[header];
    var best: ?u64 = null;
    var best_iv: ?Value = null;

    for (0..h.params) |param_idx| {
        const iv: Value = h.first + @as(Value, @intCast(param_idx));
        const t = f.ty(iv);
        if (t == .ptr) {
            if (derivePtrCursorBound(m, f, tree, known, header, latches, body, param_idx, iv)) |n| {
                if (best == null or n < best.?) {
                    best = n;
                    best_iv = iv;
                }
            }
            continue;
        }
        if (!t.isInt() or t.isVector()) continue;

        var init_range: ?IntRange = null;
        var full_init_range: ?IntRange = null;
        var has_init = false;
        var init_ok = true;
        var step_opt: ?StepUpdate = null;
        var back_ok = true;
        var latch_val: Value = none;

        for (tree.order) |pred| {
            const term = f.terminator(pred);
            var it = f.successors(term);
            while (it.next()) |e| {
                if (e.block != header) continue;
                const arg = e.args[param_idx];
                const in_loop = std.mem.indexOfScalar(BlockId, body, pred) != null;
                if (!in_loop) {
                    const fr = valueRangeOrFull(f, known, arg) orelse {
                        init_ok = false;
                        continue;
                    };
                    const r = valueRange(f, known, arg);
                    if (!has_init) {
                        full_init_range = fr;
                        if (r == null) {
                            init_ok = false;
                        } else {
                            init_range = r;
                        }
                        has_init = true;
                    } else {
                        full_init_range = joinRange(full_init_range, fr);
                        if (r == null) {
                            init_ok = false;
                        } else if (init_ok) {
                            init_range = joinRange(init_range, r);
                        }
                    }
                } else {
                    const st = classifyUpdate(f, known, iv, arg);
                    if (st == null) {
                        back_ok = false;
                    } else {
                        if (latch_val == none) latch_val = arg;
                        if (step_opt == null) {
                            step_opt = st;
                        } else if (joinStepUpdate(step_opt.?, st.?)) |joined| {
                            step_opt = joined;
                        } else {
                            back_ok = false;
                        }
                    }
                }
            }
        }
        if (!has_init or !back_ok or step_opt == null) continue;
        const allows_full_init = step_opt.? == .bit_clear or step_opt.? == .lshr_pos;
        const eff_init = if (init_ok and init_range != null)
            init_range.?
        else if (allows_full_init and full_init_range != null)
            full_init_range.?
        else
            continue;

        for (body) |exit_blk| {
            if (!dominatesAllLatches(tree, exit_blk, latches)) continue;
            const term = f.terminator(exit_blk);
            if (f.op(term) != .cond_br) continue;
            const cond_v = f.a(term);
            if (f.op(cond_v) != .icmp) continue;
            const then_in = std.mem.indexOfScalar(BlockId, body, f.succ(term, 0).block) != null;
            const else_in = std.mem.indexOfScalar(BlockId, body, f.succ(term, 1).block) != null;
            if (then_in == else_in) continue;

            var stay_cond = f.intCond(cond_v);
            if (!then_in) stay_cond = stay_cond.inverted();

            const lhs = f.a(cond_v);
            const rhs = f.b(cond_v);
            var post_tested = false;
            var limit_v: Value = none;
            if (lhs == iv) {
                limit_v = rhs;
            } else if (rhs == iv) {
                limit_v = lhs;
                stay_cond = stay_cond.swapped();
            } else if (latches.len == 1 and latch_val != none and lhs == latch_val) {
                limit_v = rhs;
                post_tested = true;
            } else if (latches.len == 1 and latch_val != none and rhs == latch_val) {
                limit_v = lhs;
                stay_cond = stay_cond.swapped();
                post_tested = true;
            } else continue;

            if (!isLoopInvariant(f, tree, header, body, limit_v)) continue;
            const limit_range = valueRangeOrFull(f, known, limit_v) orelse continue;
            const allows_full_limit = (step_opt.? == .bit_clear or step_opt.? == .lshr_pos) and stay_cond == .ugt;
            if (!allows_full_limit and limit_range.lo == 0 and limit_range.hi == t.mask() and f.op(limit_v) != .iconst) {
                if (valueRange(f, known, limit_v) == null) continue;
            }

            if (computeBoundForGuard(t, stay_cond, eff_init, limit_range, step_opt.?, post_tested)) |trips| {
                if (best == null or trips < best.?) {
                    best = trips;
                    best_iv = iv;
                }
            }
        }
    }

    const coupled = deriveCoupledGapBound(f, tree, known, header, latches, body);
    if (coupled.bound) |n| {
        if (best == null or n < best.?) {
            best = n;
            best_iv = coupled.iv;
        }
    }

    if (best) |n| return .{ .iv = best_iv, .bound = .{ .exact = n } };
    if (smt_oracle) |oracle| {
        if (oracle.prove_loop_bound(oracle.context, m, f, header)) |n| {
            return .{ .iv = null, .bound = .{ .exact = n } };
        }
    }
    return .{ .iv = null, .bound = .{ .incomplete = .unbounded_loop } };
}

pub fn analyzeFunctionLoops(
    gpa: Allocator,
    m: *const Module,
    f: *const Function,
    tree: *const dom.Tree,
    smt_oracle: ?SmtOracle,
) Allocator.Error!FunctionLoops {
    const block_count = f.blockCount();
    const pred_counts = try gpa.alloc(u32, block_count + 1);
    defer gpa.free(pred_counts);
    @memset(pred_counts, 0);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| pred_counts[e.block + 1] += 1;
    }
    for (1..block_count + 1) |k| pred_counts[k] += pred_counts[k - 1];
    const preds = try gpa.alloc(BlockId, pred_counts[block_count]);
    defer gpa.free(preds);
    const fill = try gpa.dupe(u32, pred_counts[0..block_count]);
    defer gpa.free(fill);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            preds[fill[e.block]] = blk;
            fill[e.block] += 1;
        }
    }

    var header_latches = try gpa.alloc(std.ArrayList(BlockId), block_count);
    @memset(header_latches, .empty);
    defer {
        for (header_latches) |*list| list.deinit(gpa);
        gpa.free(header_latches);
    }
    var headers: std.ArrayList(BlockId) = .empty;
    defer headers.deinit(gpa);

    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            if (tree.dominates(e.block, blk)) {
                if (header_latches[e.block].items.len == 0) try headers.append(gpa, e.block);
                if (std.mem.indexOfScalar(BlockId, header_latches[e.block].items, blk) == null) {
                    try header_latches[e.block].append(gpa, blk);
                }
            }
        }
    }

    if (headers.items.len == 0) return .{};

    var checker = fact_mod.Checker.init(gpa);
    defer checker.deinit();
    const fact_rep = try checker.function(m, f);
    const known: []const ?fact_mod.Fact = if (fact_rep.refusal == null) checker.known.items else &.{};

    var loops: std.ArrayList(LoopInfo) = .empty;
    errdefer {
        for (loops.items) |*l| l.deinit(gpa);
        loops.deinit(gpa);
    }

    const in_body = try gpa.alloc(bool, block_count);
    defer gpa.free(in_body);
    var work: std.ArrayList(BlockId) = .empty;
    defer work.deinit(gpa);

    for (headers.items) |header| {
        @memset(in_body, false);
        work.clearRetainingCapacity();
        in_body[header] = true;
        for (header_latches[header].items) |latch| {
            if (!in_body[latch]) {
                in_body[latch] = true;
                try work.append(gpa, latch);
            }
        }
        while (work.pop()) |cur| {
            for (preds[pred_counts[cur]..pred_counts[cur + 1]]) |p| {
                if (!in_body[p]) {
                    in_body[p] = true;
                    try work.append(gpa, p);
                }
            }
        }
        var body_list: std.ArrayList(BlockId) = .empty;
        errdefer body_list.deinit(gpa);
        for (tree.order) |blk| {
            if (in_body[blk]) try body_list.append(gpa, blk);
        }
        const latches = try gpa.dupe(BlockId, header_latches[header].items);
        errdefer gpa.free(latches);
        const body = try body_list.toOwnedSlice(gpa);
        errdefer gpa.free(body);

        const derived = deriveLoopBound(m, f, tree, known, header, latches, body, smt_oracle);
        try loops.append(gpa, .{
            .header = header,
            .latches = latches,
            .body = body,
            .iv = derived.iv,
            .bound = derived.bound,
            .loc = f.loc(f.terminator(header)),
        });
    }

    return .{ .loops = try loops.toOwnedSlice(gpa) };
}

pub const StackError = error{Overflow};

pub const DagNode = struct {
    frame: u64,
    is_external: bool,
    component: u32 = none,
};

pub fn foldStackDagView(
    comptime View: type,
    view: View,
    postorder: []const u32,
    depth_out: []u64,
    trusted_out: []u64,
    deepest_callee_out: ?[]u32,
) StackError!void {
    const n = postorder.len;
    std.debug.assert(depth_out.len == n);
    std.debug.assert(trusted_out.len == n);
    if (deepest_callee_out) |dc| {
        std.debug.assert(dc.len == n);
        @memset(dc, none);
    }
    @memset(depth_out, 0);
    @memset(trusted_out, 0);

    var at: usize = 0;
    while (at < n) {
        const u = postorder[at];
        const comp = view.componentOf(u);
        if (comp == none) {
            var deepest: u64 = 0;
            var carried: u64 = 0;
            var best_callee: u32 = none;
            for (view.edgesOf(u)) |edge| {
                const v = view.targetOf(edge);
                if (v == u) continue;
                const d = depth_out[v];
                const t = trusted_out[v];
                if (d > deepest or (d == deepest and t > carried)) {
                    deepest = d;
                    carried = t;
                    best_callee = v;
                }
            }
            const settled = std.math.add(u64, view.frameOf(u), deepest) catch return error.Overflow;
            depth_out[u] = settled;
            trusted_out[u] = if (view.isExternal(u)) settled else carried;
            if (deepest_callee_out) |dc| dc[u] = best_callee;
            at += 1;
            continue;
        }

        var end = at + 1;
        while (end < n and view.componentOf(postorder[end]) == comp) : (end += 1) {}
        const members = postorder[at..end];
        var widest: u64 = 0;
        var carried: u64 = 0;
        for (members) |member| {
            var deepest: u64 = 0;
            var c_trust: u64 = 0;
            var best_callee: u32 = none;
            for (view.edgesOf(member)) |edge| {
                const v = view.targetOf(edge);
                if (view.componentOf(v) == comp) continue;
                const d = depth_out[v];
                const t = trusted_out[v];
                if (d > deepest or (d == deepest and t > c_trust)) {
                    deepest = d;
                    c_trust = t;
                    best_callee = v;
                }
            }
            const settled = std.math.add(u64, view.frameOf(member), deepest) catch return error.Overflow;
            if (settled > widest or (settled == widest and c_trust > carried)) {
                widest = settled;
                carried = c_trust;
            }
            if (deepest_callee_out) |dc| dc[member] = best_callee;
        }
        for (members) |member| {
            depth_out[member] = widest;
            trusted_out[member] = carried;
        }
        at = end;
    }
}

pub fn foldStackDag(
    postorder: []const u32,
    edge_offsets: []const u32,
    edge_targets: []const u32,
    nodes: []const DagNode,
    depth_out: []u64,
    trusted_out: []u64,
    deepest_callee_out: ?[]u32,
) StackError!void {
    const SliceView = struct {
        offsets: []const u32,
        targets: []const u32,
        nodes: []const DagNode,

        pub fn frameOf(self: @This(), u: u32) u64 {
            return self.nodes[u].frame;
        }

        pub fn isExternal(self: @This(), u: u32) bool {
            return self.nodes[u].is_external;
        }

        pub fn componentOf(self: @This(), u: u32) u32 {
            return self.nodes[u].component;
        }

        pub fn edgesOf(self: @This(), u: u32) []const u32 {
            return self.targets[self.offsets[u]..self.offsets[u + 1]];
        }

        pub fn targetOf(_: @This(), edge: u32) u32 {
            return edge;
        }
    };
    return foldStackDagView(
        SliceView,
        .{ .offsets = edge_offsets, .targets = edge_targets, .nodes = nodes },
        postorder,
        depth_out,
        trusted_out,
        deepest_callee_out,
    );
}

pub const StackFootprint = struct {
    depth: []u64 = &.{},
    trusted: []u64 = &.{},
    deepest_callee: []SymbolId = &.{},
    measured: []bool = &.{},
    has_unmeasured: bool = false,
    overflow: bool = false,

    pub fn deinit(self: *StackFootprint, gpa: Allocator) void {
        gpa.free(self.depth);
        gpa.free(self.trusted);
        gpa.free(self.deepest_callee);
        gpa.free(self.measured);
        self.* = undefined;
    }

    pub fn verified(self: *const StackFootprint, sym: SymbolId) u64 {
        return self.depth[sym] - self.trusted[sym];
    }
};

pub fn computeStackFootprint(
    gpa: Allocator,
    m: *const Module,
    graph: *const CallGraph,
    spec: primitives.Spec,
) Allocator.Error!StackFootprint {
    const n = m.symbols.items.len;
    const nodes = try gpa.alloc(DagNode, n);
    defer gpa.free(nodes);
    const measured = try gpa.alloc(bool, n);
    errdefer gpa.free(measured);
    @memset(measured, false);

    var has_unmeasured = false;
    for (0..n) |k| {
        const sym = m.symbols.items[k];
        if (sym.kind != .function) {
            nodes[k] = .{ .frame = 0, .is_external = false };
            measured[k] = true;
            continue;
        }
        if (sym.def == none) {
            var bound: ?u64 = null;
            for (spec.extern_stack_bounds) |eb| {
                if (eb.symbol == k) {
                    bound = eb.bytes;
                    break;
                }
            }
            if (bound) |b| {
                nodes[k] = .{ .frame = b, .is_external = true };
                measured[k] = true;
            } else {
                nodes[k] = .{ .frame = 0, .is_external = true };
                has_unmeasured = true;
            }
        } else {
            if (k < spec.frame_bytes.len and spec.frame_bytes[k] != null) {
                nodes[k] = .{ .frame = spec.frame_bytes[k].?, .is_external = false };
                measured[k] = true;
            } else {
                var slot_sum: u64 = 0;
                const f = &m.bodies.items[sym.def];
                for (f.slots) |sl| slot_sum +|= sl.size;
                nodes[k] = .{ .frame = slot_sum, .is_external = false };
                if (spec.frame_bytes.len != 0) has_unmeasured = true else measured[k] = true;
            }
        }
    }

    for (spec.collapsed_components, 0..) |comp, cid| {
        for (comp.members) |member| {
            if (member < n) nodes[member].component = @intCast(cid);
        }
    }

    const depth = try gpa.alloc(u64, n);
    errdefer gpa.free(depth);
    const trusted = try gpa.alloc(u64, n);
    errdefer gpa.free(trusted);
    const deepest_callee = try gpa.alloc(SymbolId, n);
    errdefer gpa.free(deepest_callee);

    var overflow = false;
    foldStackDag(
        graph.postorder,
        graph.edge_offsets,
        graph.edge_targets,
        nodes,
        depth,
        trusted,
        deepest_callee,
    ) catch {
        overflow = true;
    };

    return .{
        .depth = depth,
        .trusted = trusted,
        .deepest_callee = deepest_callee,
        .measured = measured,
        .has_unmeasured = has_unmeasured,
        .overflow = overflow,
    };
}

pub const DemandSummary = struct {
    released: u64 = 0,
    ending: u64 = 0,
    high: u64 = 0,
    peak: u64 = 0,

    pub fn empty() DemandSummary {
        return .{};
    }

    pub fn acquire(bytes: u64) DemandSummary {
        return .{ .released = 0, .ending = bytes, .high = bytes, .peak = bytes };
    }

    pub fn release(bytes: u64) DemandSummary {
        return .{ .released = bytes, .ending = 0, .high = 0, .peak = 0 };
    }

    pub fn sequence(lhs: DemandSummary, rhs: DemandSummary) StackError!DemandSummary {
        const released = try std.math.add(u64, lhs.released, rhs.released -| lhs.ending);
        const ending = try std.math.add(u64, lhs.ending -| rhs.released, rhs.ending);
        const mid_high = try std.math.add(u64, lhs.ending, rhs.high);
        const high = @max(lhs.high, mid_high -| lhs.released);
        const peak = @max(lhs.peak, @max(rhs.peak, mid_high));
        return .{
            .released = released,
            .ending = ending,
            .high = high,
            .peak = peak,
        };
    }

    pub fn branch(lhs: DemandSummary, rhs: DemandSummary) StackError!DemandSummary {
        const ending = @max(lhs.ending, rhs.ending);
        const lhs_drop = try std.math.add(u64, ending - lhs.ending, lhs.released);
        const rhs_drop = try std.math.add(u64, ending - rhs.ending, rhs.released);
        return .{
            .released = @min(lhs_drop, rhs_drop),
            .ending = ending,
            .high = @max(lhs.high, rhs.high),
            .peak = @max(lhs.peak, rhs.peak),
        };
    }

    pub fn repeatExact(body: DemandSummary, bound: u64) StackError!DemandSummary {
        if (bound == 0) return empty();
        if (bound == 1) return body;
        const m = bound - 2;
        const gain_net = body.ending -| body.released;
        const drop_net = body.released -| body.ending;
        const drop_delta = try std.math.mul(u64, m + 1, drop_net);
        const gain_delta = try std.math.mul(u64, m + 1, gain_net);
        const peak_delta = try std.math.mul(u64, m, gain_net);
        const released = try std.math.add(u64, body.released, drop_delta);
        const ending = try std.math.add(u64, body.ending, gain_delta);
        const high = try std.math.add(u64, body.high, gain_delta);
        const peak_mid = try std.math.add(u64, body.ending, peak_delta);
        const peak_last = try std.math.add(u64, peak_mid, body.high);
        return .{
            .released = released,
            .ending = ending,
            .high = high,
            .peak = @max(body.peak, peak_last),
        };
    }

    pub fn repeat(body: DemandSummary, bound: u64) StackError!DemandSummary {
        const exact = try repeatExact(body, bound);
        return branch(empty(), exact);
    }
};

pub const DemandFootprint = struct {
    function_peak: []?u64 = &.{},
    function_ending: []?u64 = &.{},
    function_released: []?u64 = &.{},
    function_high: []?u64 = &.{},
    overflow: bool = false,

    pub fn deinit(self: *DemandFootprint, gpa: Allocator) void {
        gpa.free(self.function_peak);
        gpa.free(self.function_ending);
        gpa.free(self.function_released);
        gpa.free(self.function_high);
        self.* = undefined;
    }
};

fn isTerminalBlockOp(o: op_mod.Op) bool {
    return o == .ret or o == .tail_call or o == .tail_call_indirect or o == .trap or o == .@"unreachable";
}

fn joinOptDemand(dst: *?DemandSummary, seen: *bool, val: ?DemandSummary, overflow: *bool) void {
    if (!seen.*) {
        seen.* = true;
        dst.* = val;
        return;
    }
    if (dst.* == null or val == null) {
        dst.* = null;
        return;
    }
    dst.* = DemandSummary.branch(dst.*.?, val.?) catch blk: {
        overflow.* = true;
        break :blk null;
    };
}

fn sequenceOptDemand(lhs: ?DemandSummary, rhs: ?DemandSummary, overflow: *bool) ?DemandSummary {
    if (lhs == null or rhs == null) return null;
    return DemandSummary.sequence(lhs.?, rhs.?) catch blk: {
        overflow.* = true;
        break :blk null;
    };
}

const DagFoldResult = struct {
    acyclic: bool,
    visited: []bool,
    out_sum: []?DemandSummary,

    fn deinit(self: *DagFoldResult, gpa: Allocator) void {
        gpa.free(self.visited);
        gpa.free(self.out_sum);
    }
};

fn foldForwardDag(
    gpa: Allocator,
    block_count: usize,
    entry: BlockId,
    allowed: []const bool,
    ignore_target: ?BlockId,
    node_sum: []const ?DemandSummary,
    node_succs: []const std.ArrayList(BlockId),
    overflow: *bool,
) Allocator.Error!DagFoldResult {
    const reachable = try gpa.alloc(bool, block_count);
    defer gpa.free(reachable);
    @memset(reachable, false);

    var queue: std.ArrayList(BlockId) = .empty;
    defer queue.deinit(gpa);

    if (entry < block_count and allowed[entry]) {
        reachable[entry] = true;
        try queue.append(gpa, entry);
    }

    var q_head: usize = 0;
    while (q_head < queue.items.len) : (q_head += 1) {
        const u = queue.items[q_head];
        for (node_succs[u].items) |v| {
            if (ignore_target != null and v == ignore_target.?) continue;
            if (v >= block_count or !allowed[v]) continue;
            if (!reachable[v]) {
                reachable[v] = true;
                try queue.append(gpa, v);
            }
        }
    }

    const indeg = try gpa.alloc(u32, block_count);
    defer gpa.free(indeg);
    @memset(indeg, 0);
    for (queue.items) |u| {
        for (node_succs[u].items) |v| {
            if (ignore_target != null and v == ignore_target.?) continue;
            if (v < block_count and reachable[v]) indeg[v] += 1;
        }
    }

    var topo: std.ArrayList(BlockId) = .empty;
    defer topo.deinit(gpa);
    for (queue.items) |u| {
        if (indeg[u] == 0) try topo.append(gpa, u);
    }

    var t_head: usize = 0;
    while (t_head < topo.items.len) : (t_head += 1) {
        const u = topo.items[t_head];
        for (node_succs[u].items) |v| {
            if (ignore_target != null and v == ignore_target.?) continue;
            if (v < block_count and reachable[v]) {
                indeg[v] -= 1;
                if (indeg[v] == 0) try topo.append(gpa, v);
            }
        }
    }

    const visited = try gpa.alloc(bool, block_count);
    errdefer gpa.free(visited);
    @memset(visited, false);
    const out_sum = try gpa.alloc(?DemandSummary, block_count);
    errdefer gpa.free(out_sum);
    @memset(out_sum, null);

    if (topo.items.len != queue.items.len) {
        return .{ .acyclic = false, .visited = visited, .out_sum = out_sum };
    }

    const in_sum = try gpa.alloc(?DemandSummary, block_count);
    defer gpa.free(in_sum);
    @memset(in_sum, null);
    const in_seen = try gpa.alloc(bool, block_count);
    defer gpa.free(in_seen);
    @memset(in_seen, false);

    if (entry < block_count and reachable[entry]) {
        in_seen[entry] = true;
        in_sum[entry] = DemandSummary.empty();
    }

    for (topo.items) |u| {
        if (!in_seen[u]) continue;
        visited[u] = true;
        out_sum[u] = sequenceOptDemand(in_sum[u], node_sum[u], overflow);
        for (node_succs[u].items) |v| {
            if (ignore_target != null and v == ignore_target.?) continue;
            if (v < block_count and reachable[v]) {
                joinOptDemand(&in_sum[v], &in_seen[v], out_sum[u], overflow);
            }
        }
    }

    return .{ .acyclic = true, .visited = visited, .out_sum = out_sum };
}

fn computeFunctionDemandSummary(
    gpa: Allocator,
    m: *const Module,
    f: *const Function,
    tree: *const dom.Tree,
    sym_sites: []const CallSite,
    fn_loops: FunctionLoops,
    cust: *const custody.FunctionResult,
    fn_summaries: []const ?DemandSummary,
    overflow: *bool,
) Allocator.Error!?DemandSummary {
    const block_count = f.blockCount();
    if (block_count == 0) return DemandSummary.empty();

    var checker = fact_mod.Checker.init(gpa);
    defer checker.deinit();
    const fact_rep = try checker.function(m, f);
    const known: []const ?fact_mod.Fact = if (fact_rep.refusal == null) checker.known.items else &.{};

    const live = try gpa.alloc(bool, block_count);
    defer gpa.free(live);
    @memset(live, false);
    for (tree.order) |blk| {
        if (!f.coldAbort(blk)) live[blk] = true;
    }
    if (!live[0]) return DemandSummary.empty();

    const active = try gpa.dupe(bool, live);
    defer gpa.free(active);

    const node_sum = try gpa.alloc(?DemandSummary, block_count);
    defer gpa.free(node_sum);
    @memset(node_sum, DemandSummary.empty());

    const node_can_exit = try gpa.alloc(bool, block_count);
    defer gpa.free(node_can_exit);
    @memset(node_can_exit, false);

    const node_succs = try gpa.alloc(std.ArrayList(BlockId), block_count);
    @memset(node_succs, .empty);
    defer {
        for (node_succs) |*list| list.deinit(gpa);
        gpa.free(node_succs);
    }

    const cur_states = try gpa.alloc(custody.State, cust.certificates.len);
    defer gpa.free(cur_states);

    const blk_rank = try gpa.alloc(u32, block_count);
    defer gpa.free(blk_rank);
    @memset(blk_rank, std.math.maxInt(u32));
    for (tree.order, 0..) |blk, pos| blk_rank[blk] = @intCast(pos);

    const sym_count = fn_summaries.len;
    var site_cursor: usize = 0;

    for (tree.order, 0..) |blk, pos| {
        if (!live[blk]) continue;
        const cur_rank: u32 = @intCast(pos);
        node_can_exit[blk] = isTerminalBlockOp(f.op(f.terminator(blk)));
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            if (e.block < block_count and live[e.block]) {
                if (std.mem.indexOfScalar(BlockId, node_succs[blk].items, e.block) == null) {
                    try node_succs[blk].append(gpa, e.block);
                }
            }
        }

        for (cust.certificates, 0..) |cert, r_idx| {
            cur_states[r_idx] = if (blk < cert.block_in.len) cert.block_in[blk] else custody.State.bottom();
        }

        var blk_sum: ?DemandSummary = DemandSummary.empty();
        const b = f.blocks[blk];
        for (b.first + b.params..b.end()) |k| {
            const i: Value = @intCast(k);
            if (primitives.decode(m, f, i)) |ev| {
                switch (ev) {
                    .acquire => |acq| {
                        const d_bytes: ?u64 = acq.demand_const orelse blk_r: {
                            const r = valueRange(f, known, acq.demand_val) orelse break :blk_r null;
                            break :blk_r r.hi;
                        };
                        if (d_bytes == null) {
                            blk_sum = null;
                        } else {
                            blk_sum = sequenceOptDemand(blk_sum, DemandSummary.acquire(d_bytes.?), overflow);
                        }
                        if (i < cust.value_resource.len) {
                            const rid = cust.value_resource[i];
                            if (rid != none and rid < cur_states.len) {
                                cur_states[rid] = cur_states[rid].transfer(.{ .acquire = acq.owner });
                            }
                        }
                    },
                    .release => |rel| {
                        const rid = if (rel.resource < cust.value_resource.len) cust.value_resource[rel.resource] else none;
                        if (!cust.incomplete and rid != none and rid < cur_states.len and rid < cust.resources.len) {
                            const st = cur_states[rid];
                            if (st.reachable and st.definite(.live) and rel.owner != null and st.exactOwner() != null and st.exactOwner().? == rel.owner.?) {
                                const info = cust.resources[rid];
                                const rel_bytes: u64 = info.demand_const orelse blk_lo: {
                                    const r = valueRange(f, known, info.demand_val) orelse break :blk_lo 0;
                                    break :blk_lo r.lo;
                                };
                                if (rel_bytes != 0) {
                                    blk_sum = sequenceOptDemand(blk_sum, DemandSummary.release(rel_bytes), overflow);
                                }
                            }
                        }
                        if (rid != none and rid < cur_states.len) {
                            cur_states[rid] = cur_states[rid].transfer(.{ .release = rel.owner });
                        }
                    },
                    .transfer => |tr| {
                        if (tr.resource < cust.value_resource.len) {
                            const rid = cust.value_resource[tr.resource];
                            if (rid != none and rid < cur_states.len) {
                                cur_states[rid] = cur_states[rid].transfer(.{ .transfer = tr.destination });
                            }
                        }
                    },
                    .phase, .foreign => {},
                }
                continue;
            }
            const o = f.op(i);
            if (o == .call or o == .tail_call) {
                const callee = f.callee(i);
                if (callee < sym_count) {
                    blk_sum = sequenceOptDemand(blk_sum, fn_summaries[callee], overflow);
                }
            } else if (o == .call_indirect or o == .tail_call_indirect) {
                while (site_cursor < sym_sites.len) {
                    const s = sym_sites[site_cursor];
                    const s_rank = if (s.block < block_count) blk_rank[s.block] else std.math.maxInt(u32);
                    if (s_rank < cur_rank or (s_rank == cur_rank and s.inst < i)) {
                        site_cursor += 1;
                    } else break;
                }
                var ind_seen = false;
                var ind_sum: ?DemandSummary = null;
                while (site_cursor < sym_sites.len and sym_sites[site_cursor].block == blk and sym_sites[site_cursor].inst == i) : (site_cursor += 1) {
                    const target = sym_sites[site_cursor].target orelse {
                        ind_seen = true;
                        ind_sum = null;
                        continue;
                    };
                    if (target >= sym_count) {
                        ind_seen = true;
                        ind_sum = null;
                        continue;
                    }
                    joinOptDemand(&ind_sum, &ind_seen, fn_summaries[target], overflow);
                }
                if (!ind_seen) {
                    blk_sum = null;
                } else {
                    blk_sum = sequenceOptDemand(blk_sum, ind_sum, overflow);
                }
            }
        }
        node_sum[blk] = blk_sum;
    }

    const loop_order = try gpa.alloc(usize, fn_loops.loops.len);
    defer gpa.free(loop_order);
    for (0..fn_loops.loops.len) |idx| loop_order[idx] = idx;
    var i_sort: usize = 1;
    while (i_sort < loop_order.len) : (i_sort += 1) {
        const key = loop_order[i_sort];
        var j: usize = i_sort;
        while (j > 0 and fn_loops.loops[loop_order[j - 1]].body.len > fn_loops.loops[key].body.len) : (j -= 1) {
            loop_order[j] = loop_order[j - 1];
        }
        loop_order[j] = key;
    }

    const in_loop = try gpa.alloc(bool, block_count);
    defer gpa.free(in_loop);
    var exit_targets: std.ArrayList(BlockId) = .empty;
    defer exit_targets.deinit(gpa);

    for (loop_order) |l_idx| {
        const l = fn_loops.loops[l_idx];
        const hdr = l.header;
        if (hdr >= block_count or !active[hdr]) continue;

        @memset(in_loop, false);
        for (l.body) |blk| {
            if (blk < block_count and active[blk]) in_loop[blk] = true;
        }
        in_loop[hdr] = true;

        var fold = try foldForwardDag(gpa, block_count, hdr, in_loop, hdr, node_sum, node_succs, overflow);
        defer fold.deinit(gpa);

        exit_targets.clearRetainingCapacity();
        var has_early_exit = false;
        var iter_seen = false;
        var iter_sum: ?DemandSummary = null;
        var exit_prefix_seen = false;
        var exit_prefix: ?DemandSummary = null;

        for (l.body) |u| {
            if (u >= block_count or !in_loop[u]) continue;
            if (fold.acyclic and !fold.visited[u]) continue;
            var u_exits_loop = node_can_exit[u] or node_succs[u].items.len == 0;
            if (u_exits_loop) has_early_exit = true;
            for (node_succs[u].items) |v| {
                if (v == hdr) {
                    if (fold.acyclic) {
                        joinOptDemand(&iter_sum, &iter_seen, fold.out_sum[u], overflow);
                    }
                } else if (v < block_count and active[v] and !in_loop[v]) {
                    u_exits_loop = true;
                    if (std.mem.indexOfScalar(BlockId, exit_targets.items, v) == null) {
                        try exit_targets.append(gpa, v);
                    }
                }
            }
            if (u_exits_loop and fold.acyclic) {
                joinOptDemand(&exit_prefix, &exit_prefix_seen, fold.out_sum[u], overflow);
            }
        }

        var collapsed_sum: ?DemandSummary = null;
        if (fold.acyclic) {
            const repeated: ?DemandSummary = if (!iter_seen)
                DemandSummary.empty()
            else if (iter_sum == null)
                null
            else switch (l.bound) {
                .exact => |trips| DemandSummary.repeat(iter_sum.?, trips) catch blk_ov: {
                    overflow.* = true;
                    break :blk_ov null;
                },
                .incomplete => if (iter_sum.?.peak == 0 and iter_sum.?.ending == 0)
                    DemandSummary.empty()
                else
                    null,
            };

            if (repeated == null) {
                collapsed_sum = null;
            } else if (exit_prefix_seen) {
                collapsed_sum = sequenceOptDemand(repeated, exit_prefix, overflow);
            } else {
                collapsed_sum = repeated;
            }
        }

        node_sum[hdr] = collapsed_sum;
        node_can_exit[hdr] = has_early_exit or (exit_targets.items.len == 0);
        node_succs[hdr].clearRetainingCapacity();
        try node_succs[hdr].appendSlice(gpa, exit_targets.items);
        for (l.body) |u| {
            if (u < block_count and u != hdr) active[u] = false;
        }
    }

    for (tree.order) |u| {
        if (!active[u]) continue;
        for (node_succs[u].items) |v| {
            if (v < block_count and live[v] and !active[v]) return null;
        }
    }

    var top = try foldForwardDag(gpa, block_count, 0, active, null, node_sum, node_succs, overflow);
    defer top.deinit(gpa);
    if (!top.acyclic) return null;

    var fn_seen = false;
    var fn_sum: ?DemandSummary = null;
    for (tree.order) |u| {
        if (!active[u] or !top.visited[u]) continue;
        if (node_can_exit[u] or node_succs[u].items.len == 0) {
            joinOptDemand(&fn_sum, &fn_seen, top.out_sum[u], overflow);
        }
    }
    if (!fn_seen) return DemandSummary.empty();
    return fn_sum;
}

pub fn computeDemandFootprint(
    gpa: Allocator,
    m: *const Module,
    trees: []const ?dom.Tree,
    graph: *const CallGraph,
    loops: []const FunctionLoops,
    custodies: []const custody.FunctionResult,
) Allocator.Error!DemandFootprint {
    const n = m.symbols.items.len;
    const peak = try gpa.alloc(?u64, n);
    errdefer gpa.free(peak);
    const ending = try gpa.alloc(?u64, n);
    errdefer gpa.free(ending);
    const released = try gpa.alloc(?u64, n);
    errdefer gpa.free(released);
    const high = try gpa.alloc(?u64, n);
    errdefer gpa.free(high);
    @memset(peak, 0);
    @memset(ending, 0);
    @memset(released, 0);
    @memset(high, 0);

    const fn_summaries = try gpa.alloc(?DemandSummary, n);
    defer gpa.free(fn_summaries);
    @memset(fn_summaries, DemandSummary.empty());

    const site_start = try gpa.alloc(usize, n);
    defer gpa.free(site_start);
    const site_end = try gpa.alloc(usize, n);
    defer gpa.free(site_end);
    @memset(site_start, 0);
    @memset(site_end, 0);
    {
        var idx: usize = 0;
        while (idx < graph.call_sites.len) {
            const caller = graph.call_sites[idx].caller;
            const start = idx;
            while (idx < graph.call_sites.len and graph.call_sites[idx].caller == caller) : (idx += 1) {}
            if (caller < n) {
                site_start[caller] = start;
                site_end[caller] = idx;
            }
        }
    }

    var overflow = false;

    for (graph.postorder) |sym_id| {
        const f = m.body(sym_id) orelse continue;
        const tree = &(trees[sym_id] orelse continue);
        if (graph.is_recursive[sym_id]) {
            fn_summaries[sym_id] = null;
            peak[sym_id] = null;
            ending[sym_id] = null;
            released[sym_id] = null;
            high[sym_id] = null;
            continue;
        }

        const cust = &custodies[sym_id];
        const sum_opt = try computeFunctionDemandSummary(
            gpa,
            m,
            f,
            tree,
            graph.call_sites[site_start[sym_id]..site_end[sym_id]],
            loops[sym_id],
            cust,
            fn_summaries,
            &overflow,
        );
        fn_summaries[sym_id] = sum_opt;
        if (sum_opt) |s| {
            peak[sym_id] = s.peak;
            ending[sym_id] = s.ending;
            released[sym_id] = s.released;
            high[sym_id] = s.high;
        } else {
            peak[sym_id] = null;
            ending[sym_id] = null;
            released[sym_id] = null;
            high[sym_id] = null;
        }
    }

    return .{
        .function_peak = peak,
        .function_ending = ending,
        .function_released = released,
        .function_high = high,
        .overflow = overflow,
    };
}
