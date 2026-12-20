const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const loops = @import("loops.zig");
const fact_mod = @import("fact/root.zig");
const discipline = @import("discipline/root.zig");
const Producer = @import("producer.zig").Producer;

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Op = op_mod.Op;
const MemFlags = op_mod.MemFlags;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const SlotId = function_mod.SlotId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const Error = builder_mod.Error;

pub const Report = struct {
    forwarded: u32 = 0,
    cse_loads: u32 = 0,
    dead_stores: u32 = 0,
    dead_loads: u32 = 0,
    dead_copies: u32 = 0,
    dead_calls: u32 = 0,
    dead_loops: u32 = 0,
    copy_forwards: u32 = 0,
    sret_elisions: u32 = 0,

    pub fn any(self: Report) bool {
        return self.forwarded != 0 or self.cse_loads != 0 or self.dead_stores != 0 or self.dead_loads != 0 or self.dead_copies != 0 or self.dead_calls != 0 or self.dead_loops != 0 or self.copy_forwards != 0 or self.sret_elisions != 0;
    }

    pub fn add(self: *Report, other: Report) void {
        inline for (@typeInfo(Report).@"struct".field_names) |name| @field(self, name) += @field(other, name);
    }
};

pub const FnSummary = struct {
    writes_global: []bool,
    param_written: []u16,
    param_read: []u16,
    param_captured: []u16,
    may_trap_or_loop: []bool,
    reads_unknown_mem: []bool,

    pub fn deinit(self: *FnSummary, gpa: Allocator) void {
        gpa.free(self.writes_global);
        gpa.free(self.param_written);
        gpa.free(self.param_read);
        gpa.free(self.param_captured);
        gpa.free(self.may_trap_or_loop);
        gpa.free(self.reads_unknown_mem);
        self.* = undefined;
    }
};

const PtrOrigin = enum(u8) {
    other = 0,
    local = 1,
    _,

    fn param(idx: u4) PtrOrigin {
        return @fromBackingInt(@intCast(@as(u8, 2) + idx));
    }

    fn paramIdx(self: PtrOrigin) ?u4 {
        const raw = @backingInt(self);
        if (raw >= 2 and raw < 18) return @intCast(raw - 2);
        return null;
    }
};

const SummarySerialPool = struct {
    pub fn workers(_: SummarySerialPool, _: usize) usize {
        return 1;
    }

    pub fn allocator(_: SummarySerialPool) Allocator {
        unreachable;
    }

    pub fn run(_: SummarySerialPool, count: usize, ctx: anytype) void {
        for (0..count) |i| ctx.work(0, i);
    }
};

const SummaryCallEdge = struct {
    caller: u32,
    callee: u32,
    arg_origins: [16]PtrOrigin,
    argc: u8,
    extra_args: bool,
};

const SummaryScanResult = struct {
    writes_global: bool = false,
    param_written: u16 = 0,
    param_read: u16 = 0,
    param_captured: u16 = 0,
    may_trap_or_loop: bool = false,
    reads_unknown_mem: bool = false,
    worker: u32 = 0,
    edge_start: u32 = 0,
    edge_len: u32 = 0,
};

const scratch_retain_limit: usize = 1 << 20;

fn scanFunctionSummary(
    alloc: Allocator,
    loop_scratch: *alloc_arena.Bump,
    m: *const Module,
    s_idx: u32,
    f: *const Function,
    origins_buf: *std.ArrayList(PtrOrigin),
    edges_out: *std.ArrayList(SummaryCallEdge),
) Allocator.Error!SummaryScanResult {
    const insts = f.instCount();
    try origins_buf.resize(alloc, insts);
    @memset(origins_buf.items, .other);
    const orig = origins_buf.items;

    if (f.blockCount() > 0) {
        const b0 = f.blocks[0];
        for (b0.first..b0.first + b0.params) |k| {
            const i: Value = @intCast(k);
            if (f.ty(i) == .ptr) {
                const pidx = f.a(i);
                if (pidx < 16) orig[k] = PtrOrigin.param(@intCast(pidx));
            }
        }
    }
    var need_prop = false;
    for (0..insts) |k| {
        const i: Value = @intCast(k);
        const o = f.op(i);
        if (o == .slot_addr) {
            orig[k] = .local;
        } else if (o == .ptr_add) {
            const base = f.a(i);
            if (orig[base] != .other) {
                orig[k] = orig[base];
            } else if (base >= k) {
                need_prop = true;
            }
        } else if (!o.isCore() and discipline.primitives.classifyOp(m, o) == .acquire) {
            const args = f.operandList(i);
            if (args.len == 4) {
                const base = args[3];
                if (orig[base] != .other) {
                    orig[k] = orig[base];
                } else if (base >= k) {
                    need_prop = true;
                }
            }
        }
    }
    while (need_prop) {
        need_prop = false;
        for (0..insts) |k| {
            if (orig[k] != .other) continue;
            const i: Value = @intCast(k);
            const o = f.op(i);
            if (o == .ptr_add and orig[f.a(i)] != .other) {
                orig[k] = orig[f.a(i)];
                need_prop = true;
            } else if (!o.isCore() and discipline.primitives.classifyOp(m, o) == .acquire) {
                const args = f.operandList(i);
                if (args.len == 4 and orig[args[3]] != .other) {
                    orig[k] = orig[args[3]];
                    need_prop = true;
                }
            }
        }
    }

    var writes_g = false;
    var written: u16 = 0;
    var read_p: u16 = 0;
    var captured: u16 = 0;
    var may_trap = false;
    var reads_unk = false;
    const edge_start = edges_out.items.len;

    var has_back_target = false;
    for (0..f.blockCount()) |blk_u| {
        const blk: BlockId = @intCast(blk_u);
        var sit = f.successors(f.terminator(blk));
        while (sit.next()) |e| {
            if (e.block <= blk) {
                has_back_target = true;
                break;
            }
        }
        if (has_back_target) break;
    }
    if (has_back_target) {
        _ = loop_scratch.clearRetainingCapacityLimit(scratch_retain_limit);
        if (!try loops.allLoopsCounted(loop_scratch.allocator(), f)) may_trap = true;
    }

    var full_taint = false;
    for (0..f.blockCount()) |blk_u| {
        if (full_taint) break;
        const blk: BlockId = @intCast(blk_u);
        const b = f.blocks[blk];
        const cold_abort = f.coldAbort(blk);
        if (cold_abort) may_trap = true;
        for (b.first..b.end()) |k| {
            const i: Value = @intCast(k);
            const o = f.op(i);
            if (f.isGuarded(i)) may_trap = true;
            if (!o.isCore()) {
                if (discipline.primitives.isDisciplineOp(m, o)) {
                    may_trap = true;
                    continue;
                }
                const eff = m.intrinsics.items[@backingInt(o) - Op.core_count].effect;
                if (eff != .pure) {
                    writes_g = true;
                    written = 0xffff;
                    read_p = 0xffff;
                    captured = 0xffff;
                    may_trap = true;
                    reads_unk = true;
                    full_taint = true;
                    break;
                }
                if (!cold_abort) {
                    var it = f.uses(i);
                    while (it.next()) |u| {
                        if (orig[u].paramIdx()) |pi| captured |= @as(u16, 1) << pi;
                    }
                }
                continue;
            }
            if (o.effect() == .traps) may_trap = true;
            switch (o) {
                .store => {
                    const flags = f.memFlags(i);
                    if (flags.ordering != .plain or flags.@"volatile") {
                        writes_g = true;
                        written = 0xffff;
                        read_p = 0xffff;
                        captured = 0xffff;
                        may_trap = true;
                        reads_unk = true;
                        full_taint = true;
                        break;
                    }
                    if (!cold_abort) {
                        if (orig[f.a(i)].paramIdx()) |pi| captured |= @as(u16, 1) << pi;
                        switch (orig[f.b(i)]) {
                            .local => {},
                            .other => writes_g = true,
                            else => |po| written |= @as(u16, 1) << po.paramIdx().?,
                        }
                    }
                },
                .load => {
                    const flags = f.memFlags(i);
                    if (flags.ordering != .plain or flags.@"volatile") {
                        writes_g = true;
                        written = 0xffff;
                        read_p = 0xffff;
                        captured = 0xffff;
                        may_trap = true;
                        reads_unk = true;
                        full_taint = true;
                        break;
                    }
                    const lo = orig[f.a(i)];
                    if (lo.paramIdx()) |pi| {
                        read_p |= @as(u16, 1) << pi;
                        reads_unk = true;
                    } else if (lo != .local) {
                        reads_unk = true;
                    }
                },
                .mem_copy => {
                    const vs = f.operandList(i);
                    const flags = f.memFlags(i);
                    if (flags.@"volatile") {
                        writes_g = true;
                        written = 0xffff;
                        read_p = 0xffff;
                        captured = 0xffff;
                        may_trap = true;
                        reads_unk = true;
                        full_taint = true;
                        break;
                    }
                    if (!cold_abort) {
                        switch (orig[vs[0]]) {
                            .local => {},
                            .other => writes_g = true,
                            else => |po| written |= @as(u16, 1) << po.paramIdx().?,
                        }
                    }
                    const so = orig[vs[1]];
                    if (so.paramIdx()) |pi| {
                        read_p |= @as(u16, 1) << pi;
                        reads_unk = true;
                    } else if (so != .local) {
                        reads_unk = true;
                    }
                },
                .mem_set => {
                    const vs = f.operandList(i);
                    const flags = f.memFlags(i);
                    if (flags.@"volatile") {
                        writes_g = true;
                        written = 0xffff;
                        read_p = 0xffff;
                        captured = 0xffff;
                        may_trap = true;
                        reads_unk = true;
                        full_taint = true;
                        break;
                    }
                    if (!cold_abort) {
                        switch (orig[vs[0]]) {
                            .local => {},
                            .other => writes_g = true,
                            else => |po| written |= @as(u16, 1) << po.paramIdx().?,
                        }
                    }
                },
                .atomic_rmw, .cmpxchg, .fence, .call_indirect, .tail_call_indirect => {
                    writes_g = true;
                    written = 0xffff;
                    read_p = 0xffff;
                    captured = 0xffff;
                    may_trap = true;
                    reads_unk = true;
                    full_taint = true;
                    break;
                },
                .trap, .@"unreachable", .sdiv, .udiv, .srem, .urem => {
                    may_trap = true;
                },
                .call, .tail_call => {
                    const callee = f.callee(i);
                    if (callee == s_idx) may_trap = true;
                    const cargs = f.operandList(i);
                    if (cold_abort) {
                        reads_unk = true;
                        for (cargs, 0..) |a, idx| {
                            if (idx >= 16) {
                                read_p = 0xffff;
                                break;
                            }
                            if (orig[a].paramIdx()) |pi| read_p |= @as(u16, 1) << pi;
                        }
                        continue;
                    }
                    var edge: SummaryCallEdge = .{
                        .caller = s_idx,
                        .callee = callee,
                        .arg_origins = @splat(.other),
                        .argc = @intCast(@min(cargs.len, 16)),
                        .extra_args = cargs.len > 16,
                    };
                    for (cargs, 0..) |a, idx| {
                        if (idx < 16) {
                            edge.arg_origins[idx] = orig[a];
                        } else if (orig[a].paramIdx()) |pi| {
                            written |= @as(u16, 1) << pi;
                            read_p |= @as(u16, 1) << pi;
                            captured |= @as(u16, 1) << pi;
                        }
                    }
                    try edges_out.append(alloc, edge);
                },
                .ptr_add, .param, .slot_addr, .symbol_addr, .tls_addr => {},
                else => {
                    if (!cold_abort) {
                        var it = f.uses(i);
                        while (it.next()) |u| {
                            if (orig[u].paramIdx()) |pi| captured |= @as(u16, 1) << pi;
                        }
                    }
                },
            }
        }
    }
    if (writes_g and written == 0xffff and read_p == 0xffff and captured == 0xffff and may_trap and reads_unk) {
        edges_out.shrinkRetainingCapacity(edge_start);
    }
    return .{
        .writes_global = writes_g,
        .param_written = written,
        .param_read = read_p,
        .param_captured = captured,
        .may_trap_or_loop = may_trap,
        .reads_unknown_mem = reads_unk,
        .edge_start = @intCast(edge_start),
        .edge_len = @intCast(edges_out.items.len - edge_start),
    };
}

fn propagateSummaryEdge(
    edge: SummaryCallEdge,
    n: usize,
    wg: []bool,
    pw: []u16,
    pr: []u16,
    pc: []u16,
    mtl: []bool,
    rum: []bool,
) bool {
    const c = edge.caller;
    const t = edge.callee;
    const c_wg = if (t < n) wg[t] else true;
    const c_pw: u16 = if (t < n) pw[t] else 0xffff;
    const c_pr: u16 = if (t < n) pr[t] else 0xffff;
    const c_pc: u16 = if (t < n) pc[t] else 0xffff;
    const c_mtl = if (t < n) mtl[t] else true;
    const c_rum = if (t < n) rum[t] else true;
    var changed = false;
    if ((c_wg or edge.extra_args) and !wg[c]) {
        wg[c] = true;
        changed = true;
    }
    if (c_mtl and !mtl[c]) {
        mtl[c] = true;
        changed = true;
    }
    if (c_rum and !rum[c]) {
        rum[c] = true;
        changed = true;
    }
    var add_w: u16 = 0;
    var add_r: u16 = 0;
    var add_c: u16 = 0;
    for (0..edge.argc) |j| {
        const bit: u16 = @as(u16, 1) << @intCast(j);
        const arg_w = c_wg or (c_pw & bit) != 0;
        const arg_r = c_wg or (c_pr & bit) != 0;
        const arg_c = c_wg or (c_pc & bit) != 0;
        switch (edge.arg_origins[j]) {
            .local => {},
            .other => {
                if (arg_w and !wg[c]) {
                    wg[c] = true;
                    changed = true;
                }
            },
            else => |po| {
                const pbit: u16 = @as(u16, 1) << po.paramIdx().?;
                if (arg_w) add_w |= pbit;
                if (arg_r) add_r |= pbit;
                if (arg_c) add_c |= pbit;
            },
        }
    }
    if ((pw[c] | add_w) != pw[c]) {
        pw[c] |= add_w;
        changed = true;
    }
    if ((pr[c] | add_r) != pr[c]) {
        pr[c] |= add_r;
        changed = true;
    }
    if ((pc[c] | add_c) != pc[c]) {
        pc[c] |= add_c;
        changed = true;
    }
    return changed;
}

pub fn summarizeModule(gpa: Allocator, m: *const Module) Allocator.Error!FnSummary {
    return summarizeModuleOn(gpa, m, null, SummarySerialPool{});
}

pub fn summarizeModuleOn(gpa: Allocator, m: *const Module, external: anytype, pool: anytype) Allocator.Error!FnSummary {
    const n = m.symbols.items.len;
    const wg = try gpa.alloc(bool, n);
    errdefer gpa.free(wg);
    const pw = try gpa.alloc(u16, n);
    errdefer gpa.free(pw);
    const pr = try gpa.alloc(u16, n);
    errdefer gpa.free(pr);
    const pc = try gpa.alloc(u16, n);
    errdefer gpa.free(pc);
    const mtl = try gpa.alloc(bool, n);
    errdefer gpa.free(mtl);
    const rum = try gpa.alloc(bool, n);
    errdefer gpa.free(rum);
    @memset(wg, true);
    @memset(pw, 0xffff);
    @memset(pr, 0xffff);
    @memset(pc, 0xffff);
    @memset(mtl, true);
    @memset(rum, true);

    if (@TypeOf(external) != @TypeOf(null)) {
        if (external) |ext| {
            for (m.symbols.items, 0..) |sym, s_idx| {
                if (sym.kind != .function or sym.def != none) continue;
                if (ext.get(sym.name)) |cs| {
                    wg[s_idx] = cs.writes_global;
                    pw[s_idx] = cs.param_written;
                    pr[s_idx] = cs.param_read;
                    pc[s_idx] = cs.param_captured;
                    mtl[s_idx] = cs.may_trap_or_loop;
                    rum[s_idx] = cs.reads_unknown_mem;
                }
            }
        }
    }

    var call_edges: std.ArrayList(SummaryCallEdge) = .empty;
    defer call_edges.deinit(gpa);
    const edge_start_of = try gpa.alloc(u32, n);
    defer gpa.free(edge_start_of);
    const edge_end_of = try gpa.alloc(u32, n);
    defer gpa.free(edge_end_of);
    @memset(edge_start_of, 0);
    @memset(edge_end_of, 0);

    var defined_syms: std.ArrayList(u32) = .empty;
    defer defined_syms.deinit(gpa);
    for (m.symbols.items, 0..) |sym, s_idx| {
        if (sym.kind == .function and sym.def != none) try defined_syms.append(gpa, @intCast(s_idx));
    }

    const workers = pool.workers(defined_syms.items.len);
    if (workers <= 1) {
        var origins_buf: std.ArrayList(PtrOrigin) = .empty;
        defer origins_buf.deinit(gpa);
        var loop_scratch = alloc_arena.Bump.init(gpa);
        defer loop_scratch.deinit();
        for (defined_syms.items) |s_idx| {
            const sym = m.symbols.items[s_idx];
            const res = try scanFunctionSummary(gpa, &loop_scratch, m, s_idx, &m.bodies.items[sym.def], &origins_buf, &call_edges);
            edge_start_of[s_idx] = res.edge_start;
            edge_end_of[s_idx] = res.edge_start + res.edge_len;
            wg[s_idx] = res.writes_global;
            pw[s_idx] = res.param_written;
            pr[s_idx] = res.param_read;
            pc[s_idx] = res.param_captured;
            mtl[s_idx] = res.may_trap_or_loop;
            rum[s_idx] = res.reads_unknown_mem;
        }
    } else {
        const wa = pool.allocator();
        const Worker = struct {
            origins: std.ArrayList(PtrOrigin) = .empty,
            edges: std.ArrayList(SummaryCallEdge) = .empty,
            loop_scratch: alloc_arena.Bump,
            oom: bool = false,
        };
        const wlist = try gpa.alloc(Worker, workers);
        defer {
            for (wlist) |*w| {
                w.origins.deinit(wa);
                w.edges.deinit(wa);
                w.loop_scratch.deinit();
            }
            gpa.free(wlist);
        }
        for (wlist) |*w| w.* = .{ .loop_scratch = alloc_arena.Bump.init(wa) };
        const results = try gpa.alloc(SummaryScanResult, defined_syms.items.len);
        defer gpa.free(results);

        const ScanCtx = struct {
            wa: Allocator,
            m: *const Module,
            syms: []const u32,
            results: []SummaryScanResult,
            workers: []Worker,

            pub fn work(self: @This(), wid: usize, pos: usize) void {
                const w = &self.workers[wid];
                if (w.oom) return;
                const s_idx = self.syms[pos];
                const f = &self.m.bodies.items[self.m.symbols.items[s_idx].def];
                var res = scanFunctionSummary(self.wa, &w.loop_scratch, self.m, s_idx, f, &w.origins, &w.edges) catch {
                    w.oom = true;
                    return;
                };
                res.worker = @intCast(wid);
                self.results[pos] = res;
            }
        };
        pool.run(defined_syms.items.len, ScanCtx{
            .wa = wa,
            .m = m,
            .syms = defined_syms.items,
            .results = results,
            .workers = wlist,
        });
        for (wlist) |w| if (w.oom) return error.OutOfMemory;
        var total_edges: usize = 0;
        for (wlist) |w| total_edges += w.edges.items.len;
        try call_edges.ensureTotalCapacity(gpa, total_edges);
        for (defined_syms.items, results) |s_idx, res| {
            const start: u32 = @intCast(call_edges.items.len);
            if (res.edge_len != 0) {
                const slice = wlist[res.worker].edges.items[res.edge_start..][0..res.edge_len];
                call_edges.appendSliceAssumeCapacity(slice);
            }
            edge_start_of[s_idx] = start;
            edge_end_of[s_idx] = start + res.edge_len;
            wg[s_idx] = res.writes_global;
            pw[s_idx] = res.param_written;
            pr[s_idx] = res.param_read;
            pc[s_idx] = res.param_captured;
            mtl[s_idx] = res.may_trap_or_loop;
            rum[s_idx] = res.reads_unknown_mem;
        }
    }

    {
        const color = try gpa.alloc(u8, n);
        defer gpa.free(color);
        @memset(color, 0);
        const Frame = struct { node: u32, next_edge: u32 };
        var stack: std.ArrayList(Frame) = .empty;
        defer stack.deinit(gpa);
        for (0..n) |root| {
            if (color[root] != 0 or edge_start_of[root] == edge_end_of[root]) continue;
            color[root] = 1;
            try stack.append(gpa, .{ .node = @intCast(root), .next_edge = edge_start_of[root] });
            while (stack.items.len != 0) {
                const top = &stack.items[stack.items.len - 1];
                const u = top.node;
                if (top.next_edge < edge_end_of[u]) {
                    const v = call_edges.items[top.next_edge].callee;
                    top.next_edge += 1;
                    if (v >= n) continue;
                    if (color[v] == 1) {
                        mtl[u] = true;
                        mtl[v] = true;
                    } else if (color[v] == 0) {
                        color[v] = 1;
                        try stack.append(gpa, .{ .node = v, .next_edge = edge_start_of[v] });
                    }
                } else {
                    color[u] = 2;
                    _ = stack.pop();
                }
            }
        }
    }

    if (call_edges.items.len != 0) {
        const rev_start = try gpa.alloc(u32, n + 1);
        defer gpa.free(rev_start);
        @memset(rev_start, 0);
        for (call_edges.items) |edge| {
            if (edge.callee < n) rev_start[edge.callee + 1] += 1;
        }
        for (1..n + 1) |k| rev_start[k] += rev_start[k - 1];
        const rev_edges = try gpa.alloc(u32, rev_start[n]);
        defer gpa.free(rev_edges);
        const fill = try gpa.dupe(u32, rev_start[0..n]);
        defer gpa.free(fill);
        for (call_edges.items, 0..) |edge, ei| {
            if (edge.callee < n) {
                rev_edges[fill[edge.callee]] = @intCast(ei);
                fill[edge.callee] += 1;
            }
        }
        const in_queue = try gpa.alloc(bool, n);
        defer gpa.free(in_queue);
        @memset(in_queue, false);
        var worklist: std.ArrayList(u32) = .empty;
        defer worklist.deinit(gpa);
        try worklist.ensureTotalCapacity(gpa, n);
        for (call_edges.items) |edge| {
            if (propagateSummaryEdge(edge, n, wg, pw, pr, pc, mtl, rum)) {
                const caller = edge.caller;
                if (!in_queue[caller]) {
                    in_queue[caller] = true;
                    worklist.appendAssumeCapacity(caller);
                }
            }
        }
        while (worklist.pop()) |callee_sym| {
            in_queue[callee_sym] = false;
            for (rev_edges[rev_start[callee_sym]..rev_start[callee_sym + 1]]) |ei| {
                const edge = call_edges.items[ei];
                if (propagateSummaryEdge(edge, n, wg, pw, pr, pc, mtl, rum)) {
                    const caller = edge.caller;
                    if (!in_queue[caller]) {
                        in_queue[caller] = true;
                        worklist.appendAssumeCapacity(caller);
                    }
                }
            }
        }
    }
    return .{
        .writes_global = wg,
        .param_written = pw,
        .param_read = pr,
        .param_captured = pc,
        .may_trap_or_loop = mtl,
        .reads_unknown_mem = rum,
    };
}

pub const Options = struct {
    discipline: discipline.Query = .empty,
    producer: Producer = .{},
    summary: ?*const FnSummary = null,
};

const max_tracked = 128;
const max_copy_bytes = 65536;
const max_fill_bytes = 256;

const ObjKind = enum(u8) { unknown, slot, data, param, other };

const PtrInfo = struct {
    kind: ObjKind = .unknown,
    root: Value = none,
    id: u32 = none,
    off: i64 = 0,
    off_known: bool = false,
    off_from_obj: bool = false,
    fact_obj: fact_mod.Object = .slot,
    fact_id: u32 = none,
    fact_lo: u64 = 0,
    fact_hi: u64 = 0,
    has_fact: bool = false,
};

const KnownMem = struct {
    ptr: PtrInfo,
    ptr_val: Value,
    bytes: u8,
    mem_ty: Type,
    val: Value,
    val_ty: Type,
    align_log2: u8,
    inst: Value,
    inst_block: BlockId,
    from_store: bool,
    sign: bool,
    observed: bool,
};

const KnownCopy = struct {
    dst_slot: SlotId,
    dst_off: u64,
    src_ptr: PtrInfo,
    src_val: Value,
    src_delta: u64,
    len: u64,
    align_log2: u8,
    inst: Value,
    inst_block: BlockId,
};

const KnownFill = struct {
    dst_slot: SlotId,
    dst_off: u64,
    byte: u8,
    len: u64,
    inst: Value,
    inst_block: BlockId,
};

const BlockState = struct {
    mems: std.ArrayList(KnownMem) = .empty,
    copies: std.ArrayList(KnownCopy) = .empty,
    fills: std.ArrayList(KnownFill) = .empty,

    fn clone(self: *const BlockState, a: Allocator) Allocator.Error!BlockState {
        var out: BlockState = .{};
        try out.mems.appendSlice(a, self.mems.items);
        try out.copies.appendSlice(a, self.copies.items);
        try out.fills.appendSlice(a, self.fills.items);
        return out;
    }
};

const Plan = union(enum) {
    keep,
    dead,
    replace: Value,
    cast: struct {
        val: Value,
        val_ty: Type,
        from_mem: Type,
        to_mem: Type,
        res_ty: Type,
        sign: bool,
    },
    extract: struct {
        val: Value,
        val_ty: Type,
        wide_mem: Type,
        delta: u8,
        narrow_mem: Type,
        res_ty: Type,
        sign: bool,
    },
    vec_extract: struct {
        val: Value,
        vec_ty: Type,
        lane: u8,
        narrow_mem: Type,
        res_ty: Type,
        sign: bool,
    },
    const_int: struct {
        ty: Type,
        bits: u64,
    },
    forward_copy_load: struct {
        src_val: Value,
        delta: u64,
        mem_ty: Type,
        res_ty: Type,
        sign: bool,
    },
    rewrite_copy_src: struct {
        src_val: Value,
        delta: u64,
    },
    rewrite_call_args: []const Value,
};

fn intOfBytes(bytes: u8) Type {
    return switch (bytes) {
        1 => .i8,
        2 => .i16,
        4 => .i32,
        8 => .i64,
        else => unreachable,
    };
}

fn sameWidthPunnable(a: Type, b: Type) bool {
    if (a.isVector() or b.isVector()) return false;
    if (a == .i1 or b == .i1) return false;
    return a.bytes() == b.bytes() and (a.bytes() == 4 or a.bytes() == 8);
}

fn isScalarSubreadable(wide: Type, narrow: Type) bool {
    if (wide.isVector() or narrow.isVector()) return false;
    if (wide == .i1 or narrow == .i1) return false;
    const wb = wide.bytes();
    const nb = narrow.bytes();
    return (wb == 2 or wb == 4 or wb == 8) and (nb == 1 or nb == 2 or nb == 4) and nb < wb;
}

fn isVectorSubreadable(vec: Type, narrow: Type, delta: u64) bool {
    if (!vec.isVector() or narrow.isVector()) return false;
    if (narrow == .i1) return false;
    const elem = vec.element();
    if (elem == .i1) return false;
    const eb = elem.bytes();
    if (eb < 4 or narrow.bytes() != eb) return false;
    if (delta % eb != 0) return false;
    if (delta / eb >= vec.lanes()) return false;
    return elem == narrow or sameWidthPunnable(elem, narrow);
}

fn castSameWidth(b: *Builder, v: Value, from: Type, to: Type) Error!Value {
    if (from == to) return v;
    if (from == .ptr) {
        const as_int = try b.convert(.ptr_to_int, .i64, v);
        return if (to == .i64) as_int else try b.convert(.bitcast, to, as_int);
    }
    if (to == .ptr) {
        const as_int = if (from == .i64) v else try b.convert(.bitcast, .i64, v);
        return try b.convert(.int_to_ptr, .ptr, as_int);
    }
    return try b.convert(.bitcast, to, v);
}

fn repeatByte(byte: u8, bytes: u8) u64 {
    var acc: u64 = 0;
    for (0..bytes) |k| acc |= @as(u64, byte) << @intCast(k * 8);
    return acc;
}

fn byteMask(lo: u64, hi: u64) u128 {
    const len: u8 = @intCast(hi - lo);
    const width: u128 = if (len == 128) std.math.maxInt(u128) else (@as(u128, 1) << @intCast(len)) - 1;
    return width << @intCast(lo);
}

const ReadRange = struct {
    slot: SlotId,
    lo: u64,
    hi: u64,
};

const max_hi_ranges = 256;

const Pass = struct {
    a: Allocator,
    m: *const Module,
    f: *const Function,
    b: *Builder,
    tree: *const dom.Tree,
    fn_sym: SymbolId,
    options: Options,
    report: *Report,
    const_known: []bool,
    const_val: []u64,
    ptr_info: []PtrInfo,
    slot_escaped: []bool,
    slot_writes: []u32,
    slot_write_block: []BlockId,
    param_sret: []bool,
    param_escaped: []bool,
    sret_replaced_slot: []bool,
    has_escaped_slot_write: bool = false,
    block_has_nonlocal_write: []bool = &.{},
    wrote_on_entry: []bool = &.{},
    pred_count: []u32,
    dom_child_start: []u32,
    dom_children: []BlockId,
    plan: []Plan,
    fill_pieces: []u32,
    fill_observed: []bool,
    map: []Value,
    fresh: []BlockId,
    dead_block: []bool,
    redirect_header: []?loops.DeadLoop,
    scratch: std.ArrayList(u32) = .empty,

    fn evalConst(self: *Pass, i: Value) void {
        const f = self.f;
        const t = f.ty(i);
        if (!t.isInt()) return;
        const mask = t.mask();
        switch (f.op(i)) {
            .iconst => {
                self.const_known[i] = true;
                self.const_val[i] = f.iconstValue(i) & mask;
            },
            .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr => {
                const av = f.a(i);
                const bv = f.b(i);
                if (!self.const_known[av] or !self.const_known[bv]) return;
                const x = self.const_val[av] & mask;
                const y = self.const_val[bv] & mask;
                const s: u6 = @intCast(y & (t.bits() - 1));
                self.const_val[i] = (switch (f.op(i)) {
                    .add => x +% y,
                    .sub => x -% y,
                    .mul => x *% y,
                    .@"and" => x & y,
                    .@"or" => x | y,
                    .xor => x ^ y,
                    .shl => x << s,
                    .lshr => x >> s,
                    .ashr => @as(u64, @bitCast(function_mod.signExtend(x, t) >> s)),
                    else => unreachable,
                }) & mask;
                self.const_known[i] = true;
            },
            .zext, .sext, .trunc => {
                const av = f.a(i);
                const xt = f.ty(av);
                if (!xt.isInt() or !self.const_known[av]) return;
                const x = self.const_val[av] & xt.mask();
                self.const_val[i] = (switch (f.op(i)) {
                    .zext, .trunc => x,
                    .sext => @as(u64, @bitCast(function_mod.signExtend(x, xt))),
                    else => unreachable,
                }) & mask;
                self.const_known[i] = true;
            },
            else => {},
        }
    }

    fn analyze(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const m = self.m;
        const blocks = f.blockCount();
        for (m.sig(f.sig).params, 0..) |p, idx| self.param_sret[idx] = p.sret;
        for (self.tree.order) |blk| {
            var it = f.successors(f.terminator(blk));
            while (it.next()) |e| self.pred_count[e.block] += 1;
            const b = f.blocks[blk];
            for (b.first..b.first + b.params) |n| {
                const i: Value = @intCast(n);
                if (f.ty(i) == .ptr) {
                    self.ptr_info[i] = if (blk == 0)
                        .{ .kind = .param, .root = i, .id = f.a(i), .off = 0, .off_known = true, .off_from_obj = true }
                    else
                        .{ .kind = .other, .root = i, .off = 0, .off_known = true };
                }
            }
            for (b.first + b.params..b.end()) |n| {
                const i: Value = @intCast(n);
                self.evalConst(i);
                switch (f.op(i)) {
                    .slot_addr => self.ptr_info[i] = .{ .kind = .slot, .root = i, .id = f.a(i), .off = 0, .off_known = true, .off_from_obj = true },
                    .symbol_addr => {
                        const sym = f.a(i);
                        self.ptr_info[i] = if (m.symbols.items[sym].kind == .data)
                            .{ .kind = .data, .root = i, .id = sym, .off = 0, .off_known = true, .off_from_obj = true }
                        else
                            .{ .kind = .other, .root = i, .off = 0, .off_known = true };
                    },
                    .ptr_add => {
                        const base = self.ptr_info[f.a(i)];
                        if (base.off_known and self.const_known[f.b(i)]) {
                            const delta: i64 = @bitCast(self.const_val[f.b(i)]);
                            if (std.math.add(i64, base.off, delta)) |moved| {
                                self.ptr_info[i] = .{ .kind = base.kind, .root = base.root, .id = base.id, .off = moved, .off_known = true, .off_from_obj = base.off_from_obj };
                            } else |_| {
                                self.ptr_info[i] = .{ .kind = base.kind, .root = i, .id = base.id, .off = 0, .off_known = true };
                            }
                        } else {
                            self.ptr_info[i] = .{ .kind = base.kind, .root = i, .id = base.id, .off = 0, .off_known = true };
                        }
                    },
                    else => if (f.ty(i) == .ptr) {
                        self.ptr_info[i] = .{ .kind = .other, .root = i, .off = 0, .off_known = true };
                    },
                }
            }
        }
        for (f.facts) |stated| {
            if (stated.fact.kind != .mem) continue;
            const v = stated.value;
            const p = &self.ptr_info[v];
            p.has_fact = true;
            p.fact_obj = stated.fact.object;
            p.fact_id = stated.fact.id;
            p.fact_lo = stated.fact.lo;
            p.fact_hi = stated.fact.hi;
            if (stated.fact.object == .slot and stated.fact.id < f.slots.len) {
                if (p.kind != .slot or p.id != stated.fact.id) self.slot_escaped[stated.fact.id] = true;
            }
            if (stated.fact.object == .param and stated.fact.id < self.param_escaped.len) {
                if (p.kind != .param or p.id != stated.fact.id) self.param_escaped[stated.fact.id] = true;
            }
            if (p.kind == .unknown or p.kind == .other) {
                p.kind = switch (stated.fact.object) {
                    .slot => .slot,
                    .data => .data,
                    .param => .param,
                };
                p.id = stated.fact.id;
            }
        }
        for (self.tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |n| {
                const i: Value = @intCast(n);
                const o = f.op(i);
                switch (o) {
                    .load => {
                        const ap = self.ptr_info[f.a(i)];
                        const flags = f.memFlags(i);
                        if (flags.ordering != .plain or flags.@"volatile") {
                            if (ap.kind == .slot) self.slot_escaped[ap.id] = true;
                            if (ap.kind == .param and ap.id < self.param_escaped.len) self.param_escaped[ap.id] = true;
                        }
                        continue;
                    },
                    .store => {
                        const vp = self.ptr_info[f.a(i)];
                        if (vp.kind == .slot) self.slot_escaped[vp.id] = true;
                        if (vp.kind == .param and vp.id < self.param_escaped.len) self.param_escaped[vp.id] = true;
                        const ap = self.ptr_info[f.b(i)];
                        const flags = f.memFlags(i);
                        if (ap.kind == .slot) {
                            if (flags.ordering != .plain or flags.@"volatile") self.slot_escaped[ap.id] = true;
                            self.slot_writes[ap.id] += 1;
                            self.slot_write_block[ap.id] = blk;
                        } else if (ap.kind == .param and ap.id < self.param_escaped.len) {
                            if (flags.ordering != .plain or flags.@"volatile") self.param_escaped[ap.id] = true;
                        }
                        continue;
                    },
                    .ptr_add, .icmp => continue,
                    .mem_copy => {
                        const vs = f.operandList(i);
                        const dp = self.ptr_info[vs[0]];
                        if (dp.kind == .slot) {
                            self.slot_writes[dp.id] += 1;
                            self.slot_write_block[dp.id] = blk;
                        }
                        if (f.memFlags(i).@"volatile") {
                            if (dp.kind == .param and dp.id < self.param_escaped.len) self.param_escaped[dp.id] = true;
                            const sp = self.ptr_info[vs[1]];
                            if (sp.kind == .param and sp.id < self.param_escaped.len) self.param_escaped[sp.id] = true;
                        }
                        continue;
                    },
                    .mem_set => {
                        const vs = f.operandList(i);
                        const dp = self.ptr_info[vs[0]];
                        if (dp.kind == .slot) {
                            self.slot_writes[dp.id] += 1;
                            self.slot_write_block[dp.id] = blk;
                        }
                        if (f.memFlags(i).@"volatile") {
                            if (dp.kind == .param and dp.id < self.param_escaped.len) self.param_escaped[dp.id] = true;
                        }
                        continue;
                    },
                    .call => {
                        if (self.options.summary) |s| {
                            const callee = f.callee(i);
                            if (callee < s.writes_global.len) {
                                const local_only = !s.writes_global[callee];
                                const bad = s.param_written[callee] | s.param_captured[callee];
                                const dead_sret_ok = local_only and self.isPureSretOnlyCall(i);
                                for (f.operandList(i), 0..) |u, idx| {
                                    const up = self.ptr_info[u];
                                    if (up.kind == .param and up.id < self.param_escaped.len) {
                                        if (idx >= 16 or (bad & (@as(u16, 1) << @intCast(idx))) != 0) self.param_escaped[up.id] = true;
                                        continue;
                                    }
                                    if (up.kind != .slot) continue;
                                    if (dead_sret_ok and idx == 0 and up.off_from_obj and up.off == 0) {
                                        self.slot_writes[up.id] += 1;
                                        self.slot_write_block[up.id] = blk;
                                        continue;
                                    }
                                    if (idx >= 16 or (bad & (@as(u16, 1) << @intCast(idx))) != 0) {
                                        self.slot_escaped[up.id] = true;
                                        if (idx >= 16 or (s.param_written[callee] & (@as(u16, 1) << @intCast(idx))) != 0) {
                                            self.slot_writes[up.id] += 1;
                                            self.slot_write_block[up.id] = blk;
                                        }
                                    }
                                }
                                continue;
                            }
                        }
                    },
                    else => {},
                }
                var it = f.uses(i);
                while (it.next()) |u| {
                    const up = self.ptr_info[u];
                    if (up.kind == .slot) self.slot_escaped[up.id] = true;
                    if (up.kind == .param and up.id < self.param_escaped.len) self.param_escaped[up.id] = true;
                }
            }
        }
        for (self.slot_escaped, self.slot_writes) |esc, w| {
            if (esc and w != 0) {
                self.has_escaped_slot_write = true;
                break;
            }
        }
        const blk_writes = try self.a.alloc(bool, blocks);
        @memset(blk_writes, false);
        for (self.tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |n| {
                const i: Value = @intCast(n);
                const o = f.op(i);
                if (!o.isCore()) {
                    if (!discipline.primitives.isDisciplineOp(m, o) and m.intrinsics.items[@backingInt(o) - Op.core_count].effect != .pure) {
                        blk_writes[blk] = true;
                        break;
                    }
                    continue;
                }
                const writes = switch (o) {
                    .load => blk_l: {
                        const fl = f.memFlags(i);
                        break :blk_l fl.ordering != .plain or fl.@"volatile";
                    },
                    .store => blk_s: {
                        const fl = f.memFlags(i);
                        if (fl.ordering != .plain or fl.@"volatile") break :blk_s true;
                        const dp = self.ptr_info[f.b(i)];
                        break :blk_s dp.kind != .slot or self.slot_escaped[dp.id];
                    },
                    .mem_copy, .mem_set => blk_m: {
                        if (f.memFlags(i).@"volatile") break :blk_m true;
                        const dp = self.ptr_info[f.operandList(i)[0]];
                        break :blk_m dp.kind != .slot or self.slot_escaped[dp.id];
                    },
                    .call => !self.callLocalOnly(i) or self.options.summary.?.param_written[f.callee(i)] != 0,
                    .call_indirect, .atomic_rmw, .cmpxchg, .fence => true,
                    else => false,
                };
                if (writes) {
                    blk_writes[blk] = true;
                    break;
                }
            }
        }
        const wrote_entry = try self.a.alloc(bool, blocks);
        @memset(wrote_entry, false);
        var w_changed = true;
        while (w_changed) {
            w_changed = false;
            for (self.tree.order) |blk| {
                if (!wrote_entry[blk] and !blk_writes[blk]) continue;
                var sit = f.successors(f.terminator(blk));
                while (sit.next()) |e| {
                    if (!wrote_entry[e.block]) {
                        wrote_entry[e.block] = true;
                        w_changed = true;
                    }
                }
            }
        }
        self.block_has_nonlocal_write = blk_writes;
        self.wrote_on_entry = wrote_entry;
        const counts = try self.a.alloc(u32, blocks + 1);
        @memset(counts, 0);
        for (1..self.tree.order.len) |r| {
            const parent = self.tree.order[self.tree.idom[r]];
            counts[parent + 1] += 1;
        }
        for (1..blocks + 1) |k| counts[k] += counts[k - 1];
        self.dom_child_start = counts;
        self.dom_children = try self.a.alloc(BlockId, counts[blocks]);
        const fill = try self.a.dupe(u32, counts[0..blocks]);
        for (1..self.tree.order.len) |r| {
            const child = self.tree.order[r];
            const parent = self.tree.order[self.tree.idom[r]];
            self.dom_children[fill[parent]] = child;
            fill[parent] += 1;
        }
    }

    fn isReadOnlyData(self: *const Pass, p: PtrInfo) bool {
        if (p.kind != .data) return false;
        const sym = self.m.symbols.items[p.id];
        if (sym.def == none) return false;
        return !self.m.data.items[sym.def].writable;
    }

    fn isImmutableAt(self: *const Pass, blk: BlockId, p: PtrInfo, ptr_val: Value) bool {
        _ = blk;
        _ = ptr_val;
        if (self.isReadOnlyData(p)) return true;
        if (p.kind != .slot and self.fn_sym != none) if (self.options.summary) |s| {
            if (self.fn_sym < s.writes_global.len and !s.writes_global[self.fn_sym] and s.param_written[self.fn_sym] == 0) {
                if (p.kind == .param or p.kind == .data or !self.has_escaped_slot_write) return true;
            }
        };
        return false;
    }

    fn isPureSretOnlyCall(self: *const Pass, i: Value) bool {
        const s = self.options.summary orelse return false;
        const f = self.f;
        const callee = f.callee(i);
        if (callee >= s.writes_global.len) return false;
        if (s.writes_global[callee] or s.may_trap_or_loop[callee]) return false;
        if (s.reads_unknown_mem[callee] and !self.options.producer.read_fault_is_undefined) return false;
        if (s.param_written[callee] != 1 or (s.param_read[callee] & 1) != 0 or s.param_captured[callee] != 0) return false;
        if (f.ty(i) != .none) return false;
        return f.operandList(i).len >= 1;
    }

    fn unusedPureCallResults(self: *const Pass, i: Value, end: Value, uses: []const u32) ?u32 {
        const s = self.options.summary orelse return null;
        const f = self.f;
        const callee = f.callee(i);
        if (callee >= s.writes_global.len) return null;
        if (s.writes_global[callee] or s.may_trap_or_loop[callee] or s.param_written[callee] != 0) return null;
        if (s.reads_unknown_mem[callee] and !self.options.producer.read_fault_is_undefined) return null;
        var results: u32 = 0;
        while (i + 1 + results < end and f.op(i + 1 + results) == .proj and f.a(i + 1 + results) == i) : (results += 1) {
            if (uses[i + 1 + results] != 0) return null;
        }
        if (uses[i] != results) return null;
        return results;
    }

    fn isSingleWriteSlotBefore(self: *const Pass, blk: BlockId, s: SlotId) bool {
        if (self.slot_escaped[s] or self.slot_writes[s] != 1) return false;
        const wb = self.slot_write_block[s];
        return wb != none and wb != blk and self.tree.dominates(wb, blk);
    }

    fn sameObject(a: PtrInfo, b: PtrInfo) bool {
        if (a.root != none and a.root == b.root) return true;
        if (a.off_from_obj and b.off_from_obj) {
            if (a.kind == .slot and b.kind == .slot and a.id == b.id) return true;
            if (a.kind == .data and b.kind == .data and a.id == b.id) return true;
        }
        return false;
    }

    fn isUnaliasedSretParam(self: *const Pass, p: PtrInfo) bool {
        return p.kind == .param and p.id < self.param_sret.len and self.param_sret[p.id] and !self.param_escaped[p.id];
    }

    fn mayAlias(self: *const Pass, a: PtrInfo, a_val: Value, a_bytes: ?u64, b: PtrInfo, b_val: Value, b_bytes: ?u64) bool {
        if (a.kind == .slot and b.kind == .slot and a.id != b.id) return false;
        if (a.kind == .data and b.kind == .data and a.id != b.id) return false;
        if ((a.kind == .slot and b.kind == .data) or (a.kind == .data and b.kind == .slot)) return false;
        if (a.kind == .slot and !self.slot_escaped[a.id] and (b.kind != .slot or b.id != a.id)) return false;
        if (b.kind == .slot and !self.slot_escaped[b.id] and (a.kind != .slot or a.id != b.id)) return false;
        if (self.isUnaliasedSretParam(a) and (b.kind != .param or b.id != a.id)) return false;
        if (self.isUnaliasedSretParam(b) and (a.kind != .param or a.id != b.id)) return false;
        if (sameObject(a, b) and a.off_known and b.off_known) {
            if (a_bytes != null and b_bytes != null) {
                const a0: i128 = a.off;
                const a1: i128 = a0 + a_bytes.?;
                const b0: i128 = b.off;
                const b1: i128 = b0 + b_bytes.?;
                if (a1 <= b0 or b1 <= a0) return false;
            }
        }
        if (self.fn_sym != none and a_val != none and b_val != none and self.options.discipline.disjoint(self.fn_sym, a_val, b_val)) return false;
        return true;
    }

    fn slotBoundsOk(self: *const Pass, s: SlotId, off: i64, bytes: u64, align_log2: u8) bool {
        if (off < 0) return false;
        const uoff: u64 = @intCast(off);
        const slot = self.f.slots[s];
        const a: u64 = @as(u64, 1) << @intCast(align_log2);
        return uoff <= slot.size and bytes <= slot.size - uoff and slot.align_log2 >= align_log2 and (uoff & (a - 1)) == 0;
    }

    fn dataBoundsOk(self: *const Pass, sym_id: SymbolId, off: i64, bytes: u64, align_log2: u8, need_writable: bool) bool {
        if (off < 0) return false;
        const sym = self.m.symbols.items[sym_id];
        if (sym.def == none) return false;
        const d = self.m.data.items[sym.def];
        if (need_writable and !d.writable) return false;
        const uoff: u64 = @intCast(off);
        const a: u64 = @as(u64, 1) << @intCast(align_log2);
        return uoff <= d.size and bytes <= d.size - uoff and d.align_log2 >= align_log2 and (uoff & (a - 1)) == 0;
    }

    fn factBoundsOk(self: *const Pass, p: PtrInfo, bytes: u64, align_log2: u8) bool {
        if (!p.has_fact) return false;
        const a: u64 = @as(u64, 1) << @intCast(align_log2);
        switch (p.fact_obj) {
            .slot => {
                if (p.fact_id >= self.f.slots.len) return false;
                const s = self.f.slots[p.fact_id];
                if (p.fact_hi > s.size or bytes > s.size - p.fact_hi) return false;
                return align_log2 == 0 or (s.align_log2 >= align_log2 and p.fact_lo == p.fact_hi and (p.fact_lo & (a - 1)) == 0);
            },
            .data => {
                if (p.fact_id >= self.m.symbols.items.len) return false;
                const sym = self.m.symbols.items[p.fact_id];
                if (sym.def == none) return false;
                const d = self.m.data.items[sym.def];
                if (p.fact_hi > d.size or bytes > d.size - p.fact_hi) return false;
                return align_log2 == 0 or (d.align_log2 >= align_log2 and p.fact_lo == p.fact_hi and (p.fact_lo & (a - 1)) == 0);
            },
            .param => {
                const sig = self.m.sig(self.f.sig);
                if (p.fact_id >= sig.params.len) return false;
                const ext = sig.params[p.fact_id].extent;
                if (ext == 0 or p.fact_hi > ext or bytes > ext - p.fact_hi) return false;
                return align_log2 == 0;
            },
        }
    }

    fn provenAlign(self: *const Pass, p: PtrInfo, need_align: u8, dom_align: u8, delta: u64) bool {
        if (need_align == 0) return true;
        const a: u64 = @as(u64, 1) << @intCast(need_align);
        if (dom_align >= need_align and (delta & (a - 1)) == 0) return true;
        if (p.kind == .slot and p.off_from_obj and p.off >= 0) {
            const s = self.f.slots[p.id];
            if (s.align_log2 >= need_align and (@as(u64, @intCast(p.off)) & (a - 1)) == 0) return true;
        }
        if (p.kind == .data and p.off_from_obj and p.off >= 0) {
            const sym = self.m.symbols.items[p.id];
            if (sym.def != none) {
                const d = self.m.data.items[sym.def];
                if (d.align_log2 >= need_align and (@as(u64, @intCast(p.off)) & (a - 1)) == 0) return true;
            }
        }
        return false;
    }

    fn storeCannotFault(self: *const Pass, p: PtrInfo, bytes: u64, align_log2: u8) bool {
        if (!p.off_from_obj) return false;
        return switch (p.kind) {
            .slot => self.slotBoundsOk(p.id, p.off, bytes, align_log2),
            .data => self.dataBoundsOk(p.id, p.off, bytes, align_log2, true),
            else => false,
        };
    }

    fn loadCannotFault(self: *const Pass, p: PtrInfo, bytes: u64, align_log2: u8) bool {
        if (p.off_from_obj) {
            if (p.kind == .slot and self.slotBoundsOk(p.id, p.off, bytes, align_log2)) return true;
            if (p.kind == .data and self.dataBoundsOk(p.id, p.off, bytes, align_log2, false)) return true;
        }
        return self.factBoundsOk(p, bytes, align_log2);
    }

    fn canDelayStore(self: *const Pass, first: Value, last: Value) bool {
        const f = self.f;
        var k = first + 1;
        while (k < last) : (k += 1) {
            if (self.plan[k] == .dead) continue;
            switch (self.plan[k]) {
                .replace, .cast, .extract, .vec_extract, .const_int => continue,
                else => {},
            }
            const o = f.op(k);
            if (!o.isCore()) {
                if (!discipline.primitives.isDisciplineOp(self.m, o) and self.m.intrinsics.items[@backingInt(o) - Op.core_count].effect != .pure) return false;
                continue;
            }
            if (f.isGuarded(k)) return false;
            if (o.effect() == .pure) continue;
            const producer = self.options.producer;
            if (!producer.write_fault_is_undefined) return false;
            switch (o) {
                .load => if (!producer.read_fault_is_undefined) return false,
                .store => {},
                else => return false,
            }
            const flags = f.memFlags(k);
            if (flags.ordering != .plain or flags.@"volatile" or f.fact(k) != null) return false;
        }
        return true;
    }

    fn observeFills(self: *Pass, state: *const BlockState, p: PtrInfo, addr: Value, bytes: ?u64) void {
        for (state.fills.items) |fl| {
            const dst_p: PtrInfo = .{ .kind = .slot, .id = fl.dst_slot, .off = @intCast(fl.dst_off), .off_known = true, .off_from_obj = true };
            if (self.mayAlias(dst_p, none, fl.len, p, addr, bytes)) self.fill_observed[fl.inst] = true;
        }
    }

    fn invalidateWrite(self: *Pass, state: *BlockState, blk: BlockId, wp: PtrInfo, w_val: Value, w_bytes: ?u64) void {
        var i: usize = 0;
        while (i < state.mems.items.len) {
            const e = state.mems.items[i];
            if (!self.isImmutableAt(blk, e.ptr, e.ptr_val) and self.mayAlias(e.ptr, e.ptr_val, e.bytes, wp, w_val, w_bytes)) {
                _ = state.mems.swapRemove(i);
            } else {
                i += 1;
            }
        }
        i = 0;
        while (i < state.copies.items.len) {
            const c = state.copies.items[i];
            const dst_p: PtrInfo = .{ .kind = .slot, .id = c.dst_slot, .off = @intCast(c.dst_off), .off_known = true, .off_from_obj = true };
            const clobbers_dst = self.mayAlias(dst_p, none, c.len, wp, w_val, w_bytes);
            const clobbers_src = !self.isImmutableAt(blk, c.src_ptr, c.src_val) and self.mayAlias(c.src_ptr, c.src_val, c.len, wp, w_val, w_bytes);
            if (clobbers_dst or clobbers_src) {
                _ = state.copies.swapRemove(i);
            } else {
                i += 1;
            }
        }
        i = 0;
        var fill_end = state.fills.items.len;
        while (i < fill_end) {
            const fl = state.fills.items[i];
            const dst_p: PtrInfo = .{ .kind = .slot, .id = fl.dst_slot, .off = @intCast(fl.dst_off), .off_known = true, .off_from_obj = true };
            if (self.mayAlias(dst_p, none, fl.len, wp, w_val, w_bytes)) {
                fill_end -= 1;
                state.fills.items[i] = state.fills.items[fill_end];
                state.fills.items[fill_end] = state.fills.items[state.fills.items.len - 1];
                _ = state.fills.pop();
                if (fl.inst_block == blk and self.fill_pieces[fl.inst] > 0) self.fill_pieces[fl.inst] -= 1;
                if (wp.kind == .slot and wp.id == fl.dst_slot and wp.off_from_obj and wp.off >= 0 and w_bytes != null) {
                    const w0: u64 = @intCast(wp.off);
                    if (std.math.add(u64, w0, w_bytes.?)) |w1| {
                        const f0 = fl.dst_off;
                        const f1 = fl.dst_off + fl.len;
                        if (w0 > f0) {
                            var left = fl;
                            left.len = @min(w0, f1) - f0;
                            if (left.len != 0) {
                                if (state.fills.append(self.a, left)) {
                                    if (fl.inst_block == blk) self.fill_pieces[fl.inst] += 1;
                                } else |_| {
                                    self.fill_observed[fl.inst] = true;
                                }
                            }
                        }
                        if (w1 < f1) {
                            var right = fl;
                            const r0 = @max(w1, f0);
                            right.dst_off = r0;
                            right.len = f1 - r0;
                            if (right.len != 0) {
                                if (state.fills.append(self.a, right)) {
                                    if (fl.inst_block == blk) self.fill_pieces[fl.inst] += 1;
                                } else |_| {
                                    self.fill_observed[fl.inst] = true;
                                }
                            }
                        }
                        if (fl.inst_block == blk and self.fill_pieces[fl.inst] == 0 and !self.fill_observed[fl.inst] and self.plan[fl.inst] != .dead) {
                            self.plan[fl.inst] = .dead;
                            self.report.dead_stores += 1;
                        }
                    } else |_| {
                        self.fill_observed[fl.inst] = true;
                    }
                } else {
                    self.fill_observed[fl.inst] = true;
                }
            } else {
                i += 1;
            }
        }
    }

    fn callLocalOnly(self: *const Pass, i: Value) bool {
        const s = self.options.summary orelse return false;
        const callee = self.f.callee(i);
        return callee < s.writes_global.len and !s.writes_global[callee];
    }

    fn callArgReadOnlyNoCapture(self: *const Pass, i: Value, arg_idx: usize) bool {
        const s = self.options.summary orelse return false;
        const callee = self.f.callee(i);
        if (callee >= s.writes_global.len or arg_idx >= 16) return false;
        const bit: u16 = @as(u16, 1) << @intCast(arg_idx);
        return ((s.param_written[callee] | s.param_captured[callee]) & bit) == 0;
    }

    fn observeReadOnlyCall(self: *const Pass, state: *BlockState, call_args: []const Value) void {
        for (state.mems.items) |*e| {
            const local_priv = (e.ptr.kind == .slot and !self.slot_escaped[e.ptr.id]) or self.isUnaliasedSretParam(e.ptr);
            if (!local_priv) {
                e.observed = true;
                continue;
            }
            for (call_args) |arg| {
                const ap = self.ptr_info[arg];
                if (ap.kind == e.ptr.kind and ap.id == e.ptr.id) {
                    e.observed = true;
                    break;
                }
            }
        }
        for (state.fills.items) |fl| {
            if (self.slot_escaped[fl.dst_slot]) {
                self.fill_observed[fl.inst] = true;
                continue;
            }
            for (call_args) |arg| {
                const ap = self.ptr_info[arg];
                if (ap.kind == .slot and ap.id == fl.dst_slot) {
                    self.fill_observed[fl.inst] = true;
                    break;
                }
            }
        }
    }

    fn invalidateCall(self: *const Pass, state: *BlockState, blk: BlockId) void {
        var i: usize = 0;
        while (i < state.mems.items.len) {
            const e = &state.mems.items[i];
            const local_priv = (e.ptr.kind == .slot and !self.slot_escaped[e.ptr.id]) or self.isUnaliasedSretParam(e.ptr);
            if (!local_priv) e.observed = true;
            if (local_priv or self.isImmutableAt(blk, e.ptr, e.ptr_val)) {
                i += 1;
            } else {
                _ = state.mems.swapRemove(i);
            }
        }
        i = 0;
        while (i < state.copies.items.len) {
            const c = state.copies.items[i];
            const src_priv = (c.src_ptr.kind == .slot and !self.slot_escaped[c.src_ptr.id]) or self.isUnaliasedSretParam(c.src_ptr);
            if (src_priv or self.isImmutableAt(blk, c.src_ptr, c.src_val)) {
                i += 1;
            } else {
                _ = state.copies.swapRemove(i);
            }
        }
    }

    fn pushMem(self: *Pass, state: *BlockState, entry: KnownMem) Allocator.Error!void {
        if (state.mems.items.len >= max_tracked) _ = state.mems.orderedRemove(0);
        try state.mems.append(self.a, entry);
    }

    fn mergeEntryState(self: *Pass, blk: BlockId, parent_exit: *const BlockState) Allocator.Error!BlockState {
        if (self.pred_count[blk] <= 1) return parent_exit.clone(self.a);
        var out: BlockState = .{};
        for (parent_exit.mems.items) |e| {
            const b0_clean = e.ptr.kind != .slot and !self.block_has_nonlocal_write[e.inst_block] and !self.wrote_on_entry[blk];
            const keep = (self.isImmutableAt(blk, e.ptr, e.ptr_val) and self.isImmutableAt(e.inst_block, e.ptr, e.ptr_val)) or
                (e.ptr.kind == .slot and self.isSingleWriteSlotBefore(blk, e.ptr.id)) or
                b0_clean;
            if (keep) {
                var kept = e;
                kept.observed = true;
                try out.mems.append(self.a, kept);
            }
        }
        for (parent_exit.copies.items) |c| {
            const dst_ok = self.isSingleWriteSlotBefore(blk, c.dst_slot);
            const b0_clean = c.src_ptr.kind != .slot and !self.block_has_nonlocal_write[c.inst_block] and !self.wrote_on_entry[blk];
            const src_ok = (self.isImmutableAt(blk, c.src_ptr, c.src_val) and self.isImmutableAt(c.inst_block, c.src_ptr, c.src_val)) or
                (c.src_ptr.kind == .slot and self.isSingleWriteSlotBefore(blk, c.src_ptr.id)) or
                b0_clean;
            if (dst_ok and src_ok) try out.copies.append(self.a, c);
        }
        for (parent_exit.fills.items) |fl| {
            if (self.isSingleWriteSlotBefore(blk, fl.dst_slot)) try out.fills.append(self.a, fl);
        }
        return out;
    }

    fn walk(self: *Pass) Allocator.Error!void {
        const Pending = struct { blk: BlockId, entry: BlockState };
        var pending: std.ArrayList(Pending) = .empty;
        try pending.append(self.a, .{ .blk = 0, .entry = .{} });
        while (pending.pop()) |next| {
            const state = try self.walkBlock(next.blk, next.entry);
            const children = self.dom_children[self.dom_child_start[next.blk]..self.dom_child_start[next.blk + 1]];
            var k = children.len;
            while (k != 0) {
                k -= 1;
                try pending.append(self.a, .{ .blk = children[k], .entry = try self.mergeEntryState(children[k], &state) });
            }
        }
    }

    fn walkBlock(self: *Pass, blk: BlockId, entry_state: BlockState) Allocator.Error!BlockState {
        var state = entry_state;
        const f = self.f;
        const b = f.blocks[blk];
        for (b.first + b.params..b.terminator()) |n| {
            const i: Value = @intCast(n);
            const o = f.op(i);
            if (!o.isCore()) {
                if (!discipline.primitives.isDisciplineOp(self.m, o) and self.m.intrinsics.items[@backingInt(o) - Op.core_count].effect != .pure) {
                    self.invalidateCall(&state, blk);
                }
                continue;
            }
            switch (o) {
                .load => {
                    const flags = f.memFlags(i);
                    const addr = f.a(i);
                    const p = self.ptr_info[addr];
                    const mem_ty = f.memoryType(i);
                    const res_ty = f.ty(i);
                    const l_bytes = mem_ty.bytes();
                    if (flags.ordering != .plain or flags.@"volatile") {
                        self.invalidateCall(&state, blk);
                        continue;
                    }
                    const guarded = f.isGuarded(i);
                    var matched = false;
                    if (p.off_known and (p.root != none or p.kind == .slot or p.kind == .data)) {
                        var idx = state.mems.items.len;
                        while (idx > 0) {
                            idx -= 1;
                            const e = state.mems.items[idx];
                            if (guarded and e.from_store and !self.loadCannotFault(p, l_bytes, flags.align_log2)) continue;
                            if (!sameObject(e.ptr, p) or !e.ptr.off_known) continue;
                            if (e.ptr.off == p.off and e.bytes == l_bytes) {
                                if (!self.provenAlign(p, flags.align_log2, e.align_log2, 0)) continue;
                                if (!e.from_store and e.mem_ty == mem_ty and e.val_ty == res_ty and e.sign == flags.sign) {
                                    self.plan[i] = .{ .replace = e.val };
                                    self.report.cse_loads += 1;
                                    matched = true;
                                    break;
                                }
                                if ((!res_ty.isVector() or res_ty == mem_ty) and (e.mem_ty == mem_ty or sameWidthPunnable(e.mem_ty, mem_ty))) {
                                    if (e.from_store or e.val_ty == e.mem_ty or (e.val_ty.isInt() and e.mem_ty.isInt())) {
                                        self.plan[i] = .{ .cast = .{
                                            .val = e.val,
                                            .val_ty = e.val_ty,
                                            .from_mem = e.mem_ty,
                                            .to_mem = mem_ty,
                                            .res_ty = res_ty,
                                            .sign = flags.sign,
                                        } };
                                        if (e.from_store) self.report.forwarded += 1 else self.report.cse_loads += 1;
                                        matched = true;
                                        break;
                                    }
                                }
                            } else if (p.off >= e.ptr.off and p.off + l_bytes <= e.ptr.off + e.bytes and l_bytes < e.bytes) {
                                const delta: u64 = @intCast(p.off - e.ptr.off);
                                if (isScalarSubreadable(e.mem_ty, mem_ty) and (e.from_store or e.val_ty == e.mem_ty) and self.provenAlign(p, flags.align_log2, e.align_log2, delta)) {
                                    self.plan[i] = .{ .extract = .{
                                        .val = e.val,
                                        .val_ty = e.val_ty,
                                        .wide_mem = e.mem_ty,
                                        .delta = @intCast(delta),
                                        .narrow_mem = mem_ty,
                                        .res_ty = res_ty,
                                        .sign = flags.sign,
                                    } };
                                    if (e.from_store) self.report.forwarded += 1 else self.report.cse_loads += 1;
                                    matched = true;
                                    break;
                                }
                            }
                        }
                    }
                    if (!matched and !guarded and p.kind == .slot and p.off_from_obj and p.off >= 0 and mem_ty.isWideInt()) {
                        const uoff: u64 = @intCast(p.off);
                        var idx = state.fills.items.len;
                        while (idx > 0) {
                            idx -= 1;
                            const fl = state.fills.items[idx];
                            if (fl.dst_slot == p.id and uoff >= fl.dst_off and uoff + l_bytes <= fl.dst_off + fl.len and self.slotBoundsOk(p.id, p.off, l_bytes, flags.align_log2)) {
                                const raw = repeatByte(fl.byte, l_bytes);
                                const bits: u64 = if (res_ty == mem_ty) raw & res_ty.mask() else if (flags.sign) @as(u64, @bitCast(function_mod.signExtend(raw, mem_ty))) & res_ty.mask() else raw & mem_ty.mask();
                                self.plan[i] = .{ .const_int = .{ .ty = res_ty, .bits = bits } };
                                self.report.forwarded += 1;
                                self.fill_observed[fl.inst] = true;
                                matched = true;
                                break;
                            }
                        }
                    }
                    if (!matched and !guarded and p.kind == .slot and !self.slot_escaped[p.id] and p.off_from_obj and p.off >= 0) {
                        const uoff: u64 = @intCast(p.off);
                        var idx = state.copies.items.len;
                        while (idx > 0) {
                            idx -= 1;
                            const kc = state.copies.items[idx];
                            if (kc.dst_slot == p.id and uoff >= kc.dst_off and uoff + l_bytes <= kc.dst_off + kc.len and self.slotBoundsOk(p.id, p.off, l_bytes, flags.align_log2)) {
                                const delta = kc.src_delta + (uoff - kc.dst_off);
                                var fwd_ptr = kc.src_ptr;
                                if (fwd_ptr.off_known) {
                                    if (std.math.add(i64, fwd_ptr.off, @intCast(uoff - kc.dst_off))) |moved| {
                                        fwd_ptr.off = moved;
                                    } else |_| {
                                        fwd_ptr.off_known = false;
                                    }
                                }
                                var direct_hit = false;
                                if (fwd_ptr.off_known and (fwd_ptr.root != none or fwd_ptr.kind == .slot or fwd_ptr.kind == .data)) {
                                    var midx = state.mems.items.len;
                                    while (midx > 0) {
                                        midx -= 1;
                                        const e = state.mems.items[midx];
                                        if (!sameObject(e.ptr, fwd_ptr) or !e.ptr.off_known) continue;
                                        if (e.ptr.off == fwd_ptr.off and e.bytes == l_bytes) {
                                            if (!e.from_store and e.mem_ty == mem_ty and e.val_ty == res_ty and e.sign == flags.sign) {
                                                self.plan[i] = .{ .replace = e.val };
                                                self.report.forwarded += 1;
                                                direct_hit = true;
                                                break;
                                            }
                                            if (e.mem_ty == mem_ty or sameWidthPunnable(e.mem_ty, mem_ty)) {
                                                if (e.from_store or e.val_ty == e.mem_ty or (e.val_ty.isInt() and e.mem_ty.isInt())) {
                                                    self.plan[i] = .{ .cast = .{
                                                        .val = e.val,
                                                        .val_ty = e.val_ty,
                                                        .from_mem = e.mem_ty,
                                                        .to_mem = mem_ty,
                                                        .res_ty = res_ty,
                                                        .sign = flags.sign,
                                                    } };
                                                    self.report.forwarded += 1;
                                                    direct_hit = true;
                                                    break;
                                                }
                                            }
                                        } else if (fwd_ptr.off >= e.ptr.off and fwd_ptr.off + l_bytes <= e.ptr.off + e.bytes and l_bytes < e.bytes) {
                                            const edelta: u64 = @intCast(fwd_ptr.off - e.ptr.off);
                                            if (isScalarSubreadable(e.mem_ty, mem_ty) and (e.from_store or e.val_ty == e.mem_ty)) {
                                                self.plan[i] = .{ .extract = .{
                                                    .val = e.val,
                                                    .val_ty = e.val_ty,
                                                    .wide_mem = e.mem_ty,
                                                    .delta = @intCast(edelta),
                                                    .narrow_mem = mem_ty,
                                                    .res_ty = res_ty,
                                                    .sign = flags.sign,
                                                } };
                                                self.report.forwarded += 1;
                                                direct_hit = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if (direct_hit) {
                                    matched = true;
                                    break;
                                }
                                self.plan[i] = .{ .forward_copy_load = .{
                                    .src_val = kc.src_val,
                                    .delta = delta,
                                    .mem_ty = mem_ty,
                                    .res_ty = res_ty,
                                    .sign = flags.sign,
                                } };
                                self.report.copy_forwards += 1;
                                for (state.mems.items) |*e| {
                                    if (self.mayAlias(e.ptr, e.ptr_val, e.bytes, fwd_ptr, kc.src_val, l_bytes)) e.observed = true;
                                }
                                self.observeFills(&state, fwd_ptr, kc.src_val, l_bytes);
                                try self.pushMem(&state, .{
                                    .ptr = fwd_ptr,
                                    .ptr_val = kc.src_val,
                                    .bytes = l_bytes,
                                    .mem_ty = mem_ty,
                                    .val = i,
                                    .val_ty = res_ty,
                                    .align_log2 = 0,
                                    .inst = i,
                                    .inst_block = blk,
                                    .from_store = false,
                                    .sign = flags.sign,
                                    .observed = true,
                                });
                                try self.pushMem(&state, .{
                                    .ptr = p,
                                    .ptr_val = addr,
                                    .bytes = l_bytes,
                                    .mem_ty = mem_ty,
                                    .val = i,
                                    .val_ty = res_ty,
                                    .align_log2 = flags.align_log2,
                                    .inst = i,
                                    .inst_block = blk,
                                    .from_store = false,
                                    .sign = flags.sign,
                                    .observed = true,
                                });
                                matched = true;
                                break;
                            }
                        }
                    }
                    if (!matched and p.off_known and (p.root != none or p.kind == .slot or p.kind == .data)) {
                        var idx = state.mems.items.len;
                        while (idx > 0) {
                            idx -= 1;
                            const e = state.mems.items[idx];
                            if (guarded and e.from_store and !self.loadCannotFault(p, l_bytes, flags.align_log2)) continue;
                            if (!sameObject(e.ptr, p) or !e.ptr.off_known) continue;
                            if (p.off >= e.ptr.off and p.off + l_bytes <= e.ptr.off + e.bytes and l_bytes < e.bytes) {
                                const delta: u64 = @intCast(p.off - e.ptr.off);
                                if (isVectorSubreadable(e.mem_ty, mem_ty, delta) and e.val_ty == e.mem_ty and self.provenAlign(p, flags.align_log2, e.align_log2, delta)) {
                                    self.plan[i] = .{ .vec_extract = .{
                                        .val = e.val,
                                        .vec_ty = e.mem_ty,
                                        .lane = @intCast(delta / e.mem_ty.element().bytes()),
                                        .narrow_mem = mem_ty,
                                        .res_ty = res_ty,
                                        .sign = flags.sign,
                                    } };
                                    if (e.from_store) self.report.forwarded += 1 else self.report.cse_loads += 1;
                                    matched = true;
                                    break;
                                }
                            }
                        }
                    }
                    if (!matched) {
                        for (state.mems.items) |*e| {
                            if (self.mayAlias(e.ptr, e.ptr_val, e.bytes, p, addr, l_bytes)) e.observed = true;
                        }
                        self.observeFills(&state, p, addr, l_bytes);
                        if (p.root != none and p.off_known) {
                            try self.pushMem(&state, .{
                                .ptr = p,
                                .ptr_val = addr,
                                .bytes = l_bytes,
                                .mem_ty = mem_ty,
                                .val = i,
                                .val_ty = res_ty,
                                .align_log2 = flags.align_log2,
                                .inst = i,
                                .inst_block = blk,
                                .from_store = false,
                                .sign = flags.sign,
                                .observed = true,
                            });
                        }
                    }
                },
                .store => {
                    const flags = f.memFlags(i);
                    const val = f.a(i);
                    const addr = f.b(i);
                    const p = self.ptr_info[addr];
                    const mem_ty = f.memoryType(i);
                    const s_bytes = mem_ty.bytes();
                    if (flags.ordering != .plain or flags.@"volatile") {
                        self.invalidateCall(&state, blk);
                        continue;
                    }
                    if (p.off_known and (p.root != none or p.kind == .slot or p.kind == .data)) {
                        for (state.mems.items) |e| {
                            if (!e.from_store or e.observed or e.inst_block != blk or self.plan[e.inst] == .dead) continue;
                            if (!sameObject(e.ptr, p) or !e.ptr.off_known) continue;
                            if (e.ptr.off >= p.off and e.ptr.off + e.bytes <= p.off + s_bytes) {
                                const safe_same = e.ptr.off == p.off and e.bytes == s_bytes and e.align_log2 <= flags.align_log2 and self.canDelayStore(e.inst, i);
                                if (self.storeCannotFault(e.ptr, e.bytes, e.align_log2) or safe_same) {
                                    self.plan[e.inst] = .dead;
                                    self.report.dead_stores += 1;
                                }
                            }
                        }
                    }
                    const CopySrc = struct { ptr: PtrInfo, val: Value, align_log2: u8 };
                    var load_copy_src: ?CopySrc = null;
                    if (s_bytes >= 8 and p.kind == .slot and !self.slot_escaped[p.id] and p.off_from_obj and p.off >= 0 and self.slotBoundsOk(p.id, p.off, s_bytes, 0)) {
                        var midx = state.mems.items.len;
                        while (midx > 0) {
                            midx -= 1;
                            const e = state.mems.items[midx];
                            if (!e.from_store and e.val == val and e.mem_ty == mem_ty and e.val_ty == mem_ty and e.bytes == s_bytes and !self.mayAlias(p, addr, s_bytes, e.ptr, e.ptr_val, s_bytes)) {
                                load_copy_src = .{ .ptr = e.ptr, .val = e.ptr_val, .align_log2 = e.align_log2 };
                                break;
                            }
                        }
                    }
                    self.invalidateWrite(&state, blk, p, addr, s_bytes);
                    if (load_copy_src) |lcs| {
                        if (state.copies.items.len >= max_tracked) _ = state.copies.orderedRemove(0);
                        try state.copies.append(self.a, .{
                            .dst_slot = p.id,
                            .dst_off = @intCast(p.off),
                            .src_ptr = lcs.ptr,
                            .src_val = lcs.val,
                            .src_delta = 0,
                            .len = s_bytes,
                            .align_log2 = lcs.align_log2,
                            .inst = i,
                            .inst_block = blk,
                        });
                    }
                    if (p.root != none and p.off_known) {
                        try self.pushMem(&state, .{
                            .ptr = p,
                            .ptr_val = addr,
                            .bytes = s_bytes,
                            .mem_ty = mem_ty,
                            .val = val,
                            .val_ty = f.ty(val),
                            .align_log2 = flags.align_log2,
                            .inst = i,
                            .inst_block = blk,
                            .from_store = true,
                            .sign = false,
                            .observed = false,
                        });
                    }
                },
                .mem_copy => {
                    const vs = f.operandList(i);
                    const dst_val = vs[0];
                    var src_val = vs[1];
                    const len_val = vs[2];
                    const dst = self.ptr_info[dst_val];
                    var src = self.ptr_info[src_val];
                    var src_delta: u64 = 0;
                    const c_len: ?u64 = if (self.const_known[len_val]) self.const_val[len_val] else null;
                    if (c_len != null and c_len.? == 0) {
                        self.plan[i] = .dead;
                        self.report.dead_copies += 1;
                        continue;
                    }
                    if (c_len != null and src.kind == .slot and !self.slot_escaped[src.id] and src.off_from_obj and src.off >= 0) {
                        const uoff: u64 = @intCast(src.off);
                        const len = c_len.?;
                        var idx = state.copies.items.len;
                        while (idx > 0) {
                            idx -= 1;
                            const kc = state.copies.items[idx];
                            if (kc.dst_slot == src.id and uoff >= kc.dst_off and uoff + len <= kc.dst_off + kc.len and self.slotBoundsOk(src.id, src.off, len, 0)) {
                                const delta = kc.src_delta + (uoff - kc.dst_off);
                                self.plan[i] = .{ .rewrite_copy_src = .{ .src_val = kc.src_val, .delta = delta } };
                                self.report.copy_forwards += 1;
                                src_val = kc.src_val;
                                src_delta = delta;
                                src = kc.src_ptr;
                                if (src.off_known) {
                                    if (std.math.add(i64, src.off, @intCast(uoff - kc.dst_off))) |moved| {
                                        src.off = moved;
                                    } else |_| {
                                        src.off_known = false;
                                        src.off_from_obj = false;
                                    }
                                }
                                break;
                            }
                        }
                    }
                    for (state.mems.items) |*e| {
                        if (self.mayAlias(e.ptr, e.ptr_val, e.bytes, src, src_val, c_len)) e.observed = true;
                    }
                    self.observeFills(&state, src, src_val, c_len);
                    self.invalidateWrite(&state, blk, dst, dst_val, c_len);
                    if (c_len) |len| {
                        if (len > 0 and len <= max_copy_bytes and dst.kind == .slot and !self.slot_escaped[dst.id] and dst.off_from_obj and self.slotBoundsOk(dst.id, dst.off, len, 0) and !self.mayAlias(dst, dst_val, len, src, src_val, len)) {
                            if (state.copies.items.len >= max_tracked) _ = state.copies.orderedRemove(0);
                            const c_align: u8 = if (self.plan[i] == .rewrite_copy_src) 0 else f.memFlags(i).align_log2;
                            try state.copies.append(self.a, .{
                                .dst_slot = dst.id,
                                .dst_off = @intCast(dst.off),
                                .src_ptr = src,
                                .src_val = src_val,
                                .src_delta = src_delta,
                                .len = len,
                                .align_log2 = c_align,
                                .inst = i,
                                .inst_block = blk,
                            });
                        }
                    }
                },
                .mem_set => {
                    const vs = f.operandList(i);
                    const dst_val = vs[0];
                    const byte_val = vs[1];
                    const len_val = vs[2];
                    const dst = self.ptr_info[dst_val];
                    const c_len: ?u64 = if (self.const_known[len_val]) self.const_val[len_val] else null;
                    if (c_len != null and c_len.? == 0) {
                        self.plan[i] = .dead;
                        self.report.dead_stores += 1;
                        continue;
                    }
                    self.invalidateWrite(&state, blk, dst, dst_val, c_len);
                    if (c_len) |len| {
                        if (len > 0 and len <= max_fill_bytes and self.const_known[byte_val] and dst.kind == .slot and !self.slot_escaped[dst.id] and dst.off_from_obj and self.slotBoundsOk(dst.id, dst.off, len, 0)) {
                            if (state.fills.items.len >= max_tracked) {
                                const evicted = state.fills.orderedRemove(0);
                                self.fill_observed[evicted.inst] = true;
                            }
                            self.fill_pieces[i] = 1;
                            try state.fills.append(self.a, .{
                                .dst_slot = dst.id,
                                .dst_off = @intCast(dst.off),
                                .byte = @truncate(self.const_val[byte_val]),
                                .len = len,
                                .inst = i,
                                .inst_block = blk,
                            });
                        }
                    }
                },
                .call => {
                    if (self.options.summary) |summary| {
                        const callee = f.callee(i);
                        if (callee < summary.writes_global.len) {
                            const local_only = !summary.writes_global[callee];
                            const orig_args = f.operandList(i);
                            var eff_args = orig_args;
                            if (state.copies.items.len != 0) {
                                var rewritten: ?[]Value = null;
                                for (orig_args, 0..) |arg, k| {
                                    if (!self.callArgReadOnlyNoCapture(i, k)) continue;
                                    const ap = self.ptr_info[arg];
                                    if (ap.kind != .slot or self.slot_escaped[ap.id] or !ap.off_from_obj or ap.off != 0) continue;
                                    const slot_info = f.slots[ap.id];
                                    var idx = state.copies.items.len;
                                    while (idx > 0) {
                                        idx -= 1;
                                        const kc = state.copies.items[idx];
                                        if (kc.dst_slot == ap.id and kc.dst_off == 0 and kc.len == slot_info.size and kc.src_delta == 0 and kc.align_log2 >= slot_info.align_log2) {
                                            if (!local_only) {
                                                const src_priv = kc.src_ptr.kind == .slot and !self.slot_escaped[kc.src_ptr.id];
                                                if (!src_priv and !self.isImmutableAt(blk, kc.src_ptr, kc.src_val)) continue;
                                            }
                                            const pw_check = summary.param_written[callee];
                                            var aliased_write = false;
                                            if (pw_check != 0) {
                                                for (orig_args, 0..) |warg, m| {
                                                    if (m >= 16 or (pw_check & (@as(u16, 1) << @intCast(m))) != 0) {
                                                        if (self.mayAlias(kc.src_ptr, kc.src_val, kc.len, self.ptr_info[warg], warg, null)) {
                                                            aliased_write = true;
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                            if (aliased_write) continue;
                                            if (rewritten == null) rewritten = try self.a.dupe(Value, orig_args);
                                            rewritten.?[k] = kc.src_val;
                                            self.report.copy_forwards += 1;
                                            break;
                                        }
                                    }
                                }
                                if (rewritten) |rw| {
                                    self.plan[i] = .{ .rewrite_call_args = rw };
                                    eff_args = rw;
                                }
                            }
                            self.observeReadOnlyCall(&state, eff_args);
                            if (local_only) {
                                const pw = summary.param_written[callee];
                                if (pw != 0) {
                                    for (eff_args, 0..) |arg, k| {
                                        if (k >= 16 or (pw & (@as(u16, 1) << @intCast(k))) != 0) {
                                            self.invalidateWrite(&state, blk, self.ptr_info[arg], arg, null);
                                        }
                                    }
                                }
                            } else {
                                self.invalidateCall(&state, blk);
                            }
                            continue;
                        }
                    }
                    self.invalidateCall(&state, blk);
                },
                .call_indirect, .atomic_rmw, .cmpxchg, .fence => self.invalidateCall(&state, blk),
                else => {},
            }
        }
        return state;
    }

    fn effectiveAccess(self: *const Pass, i: Value) ?struct { root: Value, off: i64, end: i64, align_log2: u8, is_write: bool } {
        const f = self.f;
        switch (self.plan[i]) {
            .dead, .replace, .cast, .extract, .vec_extract, .const_int => return null,
            .forward_copy_load => |fc| {
                const p = self.ptr_info[fc.src_val];
                if (p.root == none or !p.off_known) return null;
                const off = std.math.add(i64, p.off, std.math.cast(i64, fc.delta) orelse return null) catch return null;
                const end = std.math.add(i64, off, fc.mem_ty.bytes()) catch return null;
                return .{ .root = p.root, .off = off, .end = end, .align_log2 = 0, .is_write = false };
            },
            .rewrite_copy_src => |rc| {
                const len_v = f.operandList(i)[2];
                if (!self.const_known[len_v]) return null;
                const p = self.ptr_info[rc.src_val];
                if (p.root == none or !p.off_known) return null;
                const off = std.math.add(i64, p.off, std.math.cast(i64, rc.delta) orelse return null) catch return null;
                const end = std.math.add(i64, off, std.math.cast(i64, self.const_val[len_v]) orelse return null) catch return null;
                return .{ .root = p.root, .off = off, .end = end, .align_log2 = 0, .is_write = false };
            },
            .rewrite_call_args => return null,
            .keep => {
                switch (f.op(i)) {
                    .load => {
                        const p = self.ptr_info[f.a(i)];
                        if (p.root == none or !p.off_known) return null;
                        const end = std.math.add(i64, p.off, f.memoryType(i).bytes()) catch return null;
                        return .{ .root = p.root, .off = p.off, .end = end, .align_log2 = f.memFlags(i).align_log2, .is_write = false };
                    },
                    .store => {
                        const p = self.ptr_info[f.b(i)];
                        if (p.root == none or !p.off_known) return null;
                        const end = std.math.add(i64, p.off, f.memoryType(i).bytes()) catch return null;
                        return .{ .root = p.root, .off = p.off, .end = end, .align_log2 = f.memFlags(i).align_log2, .is_write = true };
                    },
                    .mem_copy => {
                        const vs = f.operandList(i);
                        if (!self.const_known[vs[2]]) return null;
                        const p = self.ptr_info[vs[1]];
                        if (p.root == none or !p.off_known) return null;
                        const end = std.math.add(i64, p.off, std.math.cast(i64, self.const_val[vs[2]]) orelse return null) catch return null;
                        return .{ .root = p.root, .off = p.off, .end = end, .align_log2 = 0, .is_write = false };
                    },
                    else => return null,
                }
            },
        }
    }

    fn copySrcCoveredInBlock(self: *const Pass, blk: BlockId, copy_inst: Value, src_root: Value, src_off: i64, src_len: u64) bool {
        const f = self.f;
        const b = f.blocks[blk];
        const src_end = std.math.add(i64, src_off, std.math.cast(i64, src_len) orelse return false) catch return false;
        var has_lo = false;
        var has_hi = false;
        var scan = copy_inst + 1;
        while (scan < b.terminator()) : (scan += 1) {
            switch (self.plan[scan]) {
                .dead, .replace, .cast, .extract, .vec_extract, .const_int => continue,
                .forward_copy_load => {
                    const acc = self.effectiveAccess(scan) orelse break;
                    if (acc.root != src_root) break;
                    if (acc.off <= src_off and acc.end >= src_off) has_lo = true;
                    if (acc.off <= src_end and acc.end >= src_end) has_hi = true;
                    if (has_lo and has_hi) return true;
                    continue;
                },
                .rewrite_copy_src => {
                    const acc = self.effectiveAccess(scan) orelse break;
                    if (acc.root == src_root and acc.off <= src_off and acc.end >= src_end) return true;
                    break;
                },
                .rewrite_call_args => break,
                .keep => {
                    const o = f.op(scan);
                    if (!o.isCore()) {
                        if (!discipline.primitives.isDisciplineOp(self.m, o) and self.m.intrinsics.items[@backingInt(o) - Op.core_count].effect != .pure) break;
                        continue;
                    }
                    if (o == .load and f.memFlags(scan).ordering == .plain and !f.memFlags(scan).@"volatile" and !f.isGuarded(scan)) {
                        const acc = self.effectiveAccess(scan) orelse break;
                        if (acc.root != src_root) break;
                        if (acc.off <= src_off and acc.end >= src_off) has_lo = true;
                        if (acc.off <= src_end and acc.end >= src_end) has_hi = true;
                        if (has_lo and has_hi) return true;
                        continue;
                    }
                    if (o == .mem_copy) {
                        const acc = self.effectiveAccess(scan) orelse break;
                        if (acc.root == src_root and acc.off <= src_off and acc.end >= src_end) return true;
                        break;
                    }
                    if (o.effect() != .pure or f.isGuarded(scan)) break;
                },
            }
        }
        return false;
    }

    fn sweepDeadSlotWrites(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const slot_all_read = try self.a.alloc(bool, f.slots.len);
        const slot_read_mask = try self.a.alloc(u128, f.slots.len);
        @memset(slot_all_read, false);
        @memset(slot_read_mask, 0);
        var hi_ranges: std.ArrayList(ReadRange) = .empty;
        const Tracker = struct {
            a: Allocator,
            all: []bool,
            mask: []u128,
            hi: *std.ArrayList(ReadRange),

            fn mark(t: *@This(), slot: SlotId, lo: u64, len: u64) Allocator.Error!void {
                if (len == 0 or t.all[slot]) return;
                const end = std.math.add(u64, lo, len) catch {
                    t.all[slot] = true;
                    return;
                };
                if (lo < 128) t.mask[slot] |= byteMask(lo, @min(end, 128));
                if (end > 128) {
                    if (t.hi.items.len >= max_hi_ranges) {
                        t.all[slot] = true;
                        return;
                    }
                    try t.hi.append(t.a, .{ .slot = slot, .lo = @max(lo, 128), .hi = end });
                }
            }

            fn overlaps(t: *const @This(), slot: SlotId, lo: u64, len: u64) bool {
                if (len == 0) return false;
                if (t.all[slot]) return true;
                const end = std.math.add(u64, lo, len) catch return true;
                if (lo < 128 and (t.mask[slot] & byteMask(lo, @min(end, 128))) != 0) return true;
                if (end > 128) {
                    const qlo = @max(lo, 128);
                    for (t.hi.items) |r| {
                        if (r.slot == slot and r.lo < end and qlo < r.hi) return true;
                    }
                }
                return false;
            }
        };
        var tracker: Tracker = .{ .a = self.a, .all = slot_all_read, .mask = slot_read_mask, .hi = &hi_ranges };
        for (self.tree.order) |blk| {
            if (self.dead_block[blk]) continue;
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |n| {
                const i: Value = @intCast(n);
                switch (self.plan[i]) {
                    .dead, .replace, .cast, .extract, .vec_extract, .const_int => continue,
                    .forward_copy_load => |fc| {
                        const sp = self.ptr_info[fc.src_val];
                        if (sp.kind == .slot) {
                            if (sp.off_from_obj and sp.off >= 0) {
                                if (std.math.add(u64, @intCast(sp.off), fc.delta)) |lo| {
                                    try tracker.mark(sp.id, lo, fc.mem_ty.bytes());
                                } else |_| {
                                    slot_all_read[sp.id] = true;
                                }
                            } else {
                                slot_all_read[sp.id] = true;
                            }
                        }
                    },
                    .rewrite_copy_src => |rc| {
                        const sp = self.ptr_info[rc.src_val];
                        if (sp.kind == .slot) {
                            const len_v = f.operandList(i)[2];
                            if (sp.off_from_obj and sp.off >= 0 and self.const_known[len_v]) {
                                if (std.math.add(u64, @intCast(sp.off), rc.delta)) |lo| {
                                    try tracker.mark(sp.id, lo, self.const_val[len_v]);
                                } else |_| {
                                    slot_all_read[sp.id] = true;
                                }
                            } else {
                                slot_all_read[sp.id] = true;
                            }
                        }
                    },
                    .rewrite_call_args => |rw_args| {
                        const s = self.options.summary.?;
                        const callee = f.callee(i);
                        const pr = s.param_read[callee];
                        const pc = s.param_captured[callee];
                        for (rw_args, 0..) |arg, idx| {
                            const ap = self.ptr_info[arg];
                            if (ap.kind != .slot) continue;
                            if (idx < 16 and ((pr | pc) & (@as(u16, 1) << @intCast(idx))) == 0) continue;
                            slot_all_read[ap.id] = true;
                        }
                    },
                    .keep => switch (f.op(i)) {
                        .load => {
                            const ap = self.ptr_info[f.a(i)];
                            if (ap.kind == .slot) {
                                if (ap.off_from_obj and ap.off >= 0) {
                                    try tracker.mark(ap.id, @intCast(ap.off), f.memoryType(i).bytes());
                                } else {
                                    slot_all_read[ap.id] = true;
                                }
                            }
                        },
                        .mem_copy => {
                            const vs = f.operandList(i);
                            const sp = self.ptr_info[vs[1]];
                            if (sp.kind == .slot) {
                                if (sp.off_from_obj and sp.off >= 0 and self.const_known[vs[2]]) {
                                    try tracker.mark(sp.id, @intCast(sp.off), self.const_val[vs[2]]);
                                } else {
                                    slot_all_read[sp.id] = true;
                                }
                            }
                        },
                        .call => {
                            if (self.options.summary) |s| {
                                const callee = f.callee(i);
                                if (callee < s.writes_global.len) {
                                    const pr = s.param_read[callee];
                                    const pc = s.param_captured[callee];
                                    for (f.operandList(i), 0..) |arg, idx| {
                                        const ap = self.ptr_info[arg];
                                        if (ap.kind != .slot) continue;
                                        if (idx < 16 and ((pr | pc) & (@as(u16, 1) << @intCast(idx))) == 0) continue;
                                        slot_all_read[ap.id] = true;
                                    }
                                }
                            }
                        },
                        else => {},
                    },
                }
            }
        }
        for (self.tree.order) |blk| {
            if (self.dead_block[blk]) continue;
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |n| {
                const i: Value = @intCast(n);
                if (self.plan[i] == .dead) continue;
                switch (f.op(i)) {
                    .store => {
                        const flags = f.memFlags(i);
                        if (flags.ordering != .plain or flags.@"volatile") continue;
                        const dp = self.ptr_info[f.b(i)];
                        if (dp.kind == .slot and !self.slot_escaped[dp.id] and dp.off_from_obj and dp.off >= 0) {
                            const bytes = f.memoryType(i).bytes();
                            if (!tracker.overlaps(dp.id, @intCast(dp.off), bytes) and self.slotBoundsOk(dp.id, dp.off, bytes, flags.align_log2)) {
                                self.plan[i] = .dead;
                                self.report.dead_stores += 1;
                            }
                        }
                    },
                    .mem_set => {
                        const vs = f.operandList(i);
                        const dp = self.ptr_info[vs[0]];
                        if (dp.kind == .slot and !self.slot_escaped[dp.id] and dp.off_from_obj and dp.off >= 0 and self.const_known[vs[2]]) {
                            const len = self.const_val[vs[2]];
                            if (!tracker.overlaps(dp.id, @intCast(dp.off), len) and self.slotBoundsOk(dp.id, dp.off, len, 0)) {
                                self.plan[i] = .dead;
                                self.report.dead_stores += 1;
                            }
                        }
                    },
                    .mem_copy => {
                        const vs = f.operandList(i);
                        const dp = self.ptr_info[vs[0]];
                        if (dp.kind != .slot or self.slot_escaped[dp.id] or !dp.off_from_obj or dp.off < 0 or !self.const_known[vs[2]]) continue;
                        const len = self.const_val[vs[2]];
                        if (tracker.overlaps(dp.id, @intCast(dp.off), len)) continue;
                        if (!self.slotBoundsOk(dp.id, dp.off, len, 0)) continue;
                        var src_p = self.ptr_info[vs[1]];
                        if (self.plan[i] == .rewrite_copy_src) {
                            const rc = self.plan[i].rewrite_copy_src;
                            src_p = self.ptr_info[rc.src_val];
                            if (src_p.off_known) {
                                if (std.math.add(i64, src_p.off, std.math.cast(i64, rc.delta) orelse continue)) |moved| {
                                    src_p.off = moved;
                                } else |_| {
                                    src_p.off_known = false;
                                    src_p.off_from_obj = false;
                                }
                            }
                        }
                        const src_safe = self.options.producer.read_fault_is_undefined or len == 0 or
                            (src_p.off_from_obj and src_p.kind == .slot and self.slotBoundsOk(src_p.id, src_p.off, len, 0)) or
                            (src_p.off_from_obj and src_p.kind == .data and self.dataBoundsOk(src_p.id, src_p.off, len, 0, false)) or
                            self.factBoundsOk(src_p, len, 0) or
                            (src_p.root != none and src_p.off_known and self.copySrcCoveredInBlock(blk, i, src_p.root, src_p.off, len));
                        if (src_safe) {
                            self.plan[i] = .dead;
                            self.report.dead_copies += 1;
                        }
                    },
                    .call => {
                        if (!self.isPureSretOnlyCall(i)) continue;
                        const dp = self.ptr_info[f.operandList(i)[0]];
                        if (dp.kind != .slot or self.slot_escaped[dp.id] or !dp.off_from_obj or dp.off != 0) continue;
                        if (!tracker.overlaps(dp.id, 0, f.slots[dp.id].size)) {
                            self.plan[i] = .dead;
                            self.report.dead_stores += 1;
                        }
                    },
                    else => {},
                }
            }
        }
    }

    fn addPlanUses(self: *const Pass, i: Value, uses: []u32) void {
        const f = self.f;
        switch (self.plan[i]) {
            .dead, .const_int => {},
            .replace => |v| uses[v] += 1,
            .cast => |c| uses[c.val] += 1,
            .extract => |ex| uses[ex.val] += 1,
            .vec_extract => |vx| uses[vx.val] += 1,
            .forward_copy_load => |fc| uses[fc.src_val] += 1,
            .rewrite_copy_src => |rc| {
                const vs = f.operandList(i);
                uses[vs[0]] += 1;
                uses[rc.src_val] += 1;
                uses[vs[2]] += 1;
            },
            .rewrite_call_args => |rw_args| {
                for (rw_args) |u| uses[u] += 1;
            },
            .keep => {
                var it = f.uses(i);
                while (it.next()) |u| uses[u] += 1;
            },
        }
    }

    fn subPlanUses(self: *const Pass, i: Value, uses: []u32) void {
        const f = self.f;
        switch (self.plan[i]) {
            .dead, .const_int => {},
            .replace => |v| uses[v] -= 1,
            .cast => |c| uses[c.val] -= 1,
            .extract => |ex| uses[ex.val] -= 1,
            .vec_extract => |vx| uses[vx.val] -= 1,
            .forward_copy_load => |fc| uses[fc.src_val] -= 1,
            .rewrite_copy_src => |rc| {
                const vs = f.operandList(i);
                uses[vs[0]] -= 1;
                uses[rc.src_val] -= 1;
                uses[vs[2]] -= 1;
            },
            .rewrite_call_args => |rw_args| {
                for (rw_args) |u| uses[u] -= 1;
            },
            .keep => {
                var it = f.uses(i);
                while (it.next()) |u| uses[u] -= 1;
            },
        }
    }

    fn deadLoadCoveredInBlock(self: *const Pass, blk: BlockId, i: Value, root: Value, d_off: i64, d_end: i64, d_align: u8) bool {
        const f = self.f;
        const b = f.blocks[blk];
        const a: u64 = @as(u64, 1) << @intCast(d_align);
        var has_pre = false;
        var pre_off: i64 = 0;
        var scan = i;
        while (scan > b.first + b.params) {
            scan -= 1;
            switch (self.plan[scan]) {
                .dead, .replace, .cast, .extract, .vec_extract, .const_int => continue,
                .forward_copy_load => {
                    const acc = self.effectiveAccess(scan) orelse continue;
                    if (acc.root == root and acc.align_log2 >= d_align and acc.off <= d_off) {
                        const delta: u64 = @intCast(d_off - acc.off);
                        if ((delta & (a - 1)) == 0) {
                            if (acc.end >= d_end) return true;
                            if (!has_pre) {
                                has_pre = true;
                                pre_off = acc.off;
                            }
                        }
                    }
                    continue;
                },
                .rewrite_copy_src, .rewrite_call_args => break,
                .keep => {
                    const o = f.op(scan);
                    if (!o.isCore()) {
                        if (!discipline.primitives.isDisciplineOp(self.m, o) and self.m.intrinsics.items[@backingInt(o) - Op.core_count].effect != .pure) break;
                        continue;
                    }
                    if (o == .call or o == .call_indirect or o == .fence or o == .atomic_rmw or o == .cmpxchg) break;
                    if (o == .load or o == .store) {
                        const acc = self.effectiveAccess(scan) orelse continue;
                        if (acc.root == root and acc.align_log2 >= d_align and acc.off <= d_off) {
                            const delta: u64 = @intCast(d_off - acc.off);
                            if ((delta & (a - 1)) == 0) {
                                if (acc.end >= d_end) return true;
                                if (!has_pre) {
                                    has_pre = true;
                                    pre_off = acc.off;
                                }
                            }
                        }
                    }
                },
            }
        }
        if (!has_pre) return false;
        var fwd = i + 1;
        while (fwd < b.terminator()) : (fwd += 1) {
            switch (self.plan[fwd]) {
                .dead, .replace, .cast, .extract, .vec_extract, .const_int => continue,
                .forward_copy_load => {
                    const acc = self.effectiveAccess(fwd) orelse break;
                    if (acc.root != root or acc.off < pre_off) break;
                    if (acc.end >= d_end) return true;
                    continue;
                },
                .rewrite_copy_src, .rewrite_call_args => break,
                .keep => {
                    const o = f.op(fwd);
                    if (!o.isCore()) {
                        if (!discipline.primitives.isDisciplineOp(self.m, o) and self.m.intrinsics.items[@backingInt(o) - Op.core_count].effect != .pure) break;
                        continue;
                    }
                    if (o == .load and f.memFlags(fwd).ordering == .plain and !f.memFlags(fwd).@"volatile" and !f.isGuarded(fwd)) {
                        const acc = self.effectiveAccess(fwd) orelse break;
                        if (acc.root != root or acc.off < pre_off) break;
                        if (acc.end >= d_end) return true;
                        continue;
                    }
                    if (o.effect() != .pure or f.isGuarded(fwd)) break;
                },
            }
        }
        return false;
    }

    fn sweepDeadLoads(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const uses = try self.a.alloc(u32, f.instCount());
        @memset(uses, 0);
        for (self.tree.order) |blk| {
            if (self.dead_block[blk]) continue;
            const b = f.blocks[blk];
            for (b.first + b.params..b.terminator()) |n| {
                self.addPlanUses(@intCast(n), uses);
            }
            const term = b.terminator();
            var oit = f.operands(term);
            while (oit.next()) |u| uses[u] += 1;
            var sit = f.successors(term);
            while (sit.next()) |e| {
                const args = if (self.redirect_header[e.block]) |dl| dl.exit_args else e.args;
                for (args) |u| uses[u] += 1;
            }
        }
        var changed = true;
        while (changed) {
            changed = false;
            var r_idx = self.tree.order.len;
            while (r_idx > 0) {
                r_idx -= 1;
                const blk = self.tree.order[r_idx];
                if (self.dead_block[blk]) continue;
                const b = f.blocks[blk];
                var n = b.terminator();
                while (n > b.first + b.params) {
                    n -= 1;
                    const i: Value = @intCast(n);
                    if (self.plan[i] == .keep and f.op(i) == .call) {
                        const results = self.unusedPureCallResults(i, b.terminator(), uses) orelse continue;
                        for (i + 1..i + 1 + results) |k| self.plan[k] = .dead;
                        self.subPlanUses(i, uses);
                        self.plan[i] = .dead;
                        uses[i] = 0;
                        self.report.dead_calls += 1;
                        changed = true;
                        continue;
                    }
                    if (uses[i] != 0) continue;
                    switch (self.plan[i]) {
                        .dead => continue,
                        .replace, .cast, .extract, .vec_extract, .const_int => {
                            self.subPlanUses(i, uses);
                            self.plan[i] = .dead;
                            changed = true;
                            continue;
                        },
                        .forward_copy_load => {
                            self.subPlanUses(i, uses);
                            self.plan[i] = .dead;
                            self.report.dead_loads += 1;
                            changed = true;
                            continue;
                        },
                        .rewrite_copy_src, .rewrite_call_args => continue,
                        .keep => {},
                    }
                    const o = f.op(i);
                    if (o != .load) {
                        if (o.isCore() and o != .proj and o.effect() == .pure and !f.isGuarded(i)) {
                            self.subPlanUses(i, uses);
                            self.plan[i] = .dead;
                            changed = true;
                        }
                        continue;
                    }
                    const flags = f.memFlags(i);
                    if (flags.ordering != .plain or flags.@"volatile" or f.isGuarded(i) or f.fact(i) != null) continue;
                    const p = self.ptr_info[f.a(i)];
                    const bytes = f.memoryType(i).bytes();
                    const safe = self.options.producer.read_fault_is_undefined or self.loadCannotFault(p, bytes, flags.align_log2) or blk_cov: {
                        if (p.root == none or !p.off_known) break :blk_cov false;
                        const d_end = std.math.add(i64, p.off, bytes) catch break :blk_cov false;
                        break :blk_cov self.deadLoadCoveredInBlock(blk, i, p.root, p.off, d_end, flags.align_log2);
                    };
                    if (safe) {
                        self.subPlanUses(i, uses);
                        self.plan[i] = .dead;
                        self.report.dead_loads += 1;
                        changed = true;
                    }
                }
            }
        }
    }

    fn sweepDeadLoops(self: *Pass) Allocator.Error!void {
        const f = self.f;
        if (!self.tree.has_retreating or !self.tree.reducible(f)) return;
        const forest = (try loops.find(self.a, f, self.tree)) orelse return;
        const home = try self.a.alloc(BlockId, f.instCount());
        @memset(home, none);
        for (f.blocks, 0..) |bb, id| @memset(home[bb.first..bb.end()], @intCast(id));

        const Ctx = struct {
            pass: *const Pass,

            fn allow(ctx: @This(), blk: BlockId, i: Value) bool {
                const p = ctx.pass;
                if (p.dead_block[blk]) return false;
                switch (p.plan[i]) {
                    .dead, .replace, .cast, .extract, .vec_extract, .const_int => return true,
                    .forward_copy_load => return p.options.producer.read_fault_is_undefined,
                    .rewrite_copy_src, .rewrite_call_args => return false,
                    .keep => {},
                }
                const fn_ = p.f;
                const o = fn_.op(i);
                if (!o.isCore()) {
                    return p.m.intrinsics.items[@backingInt(o) - Op.core_count].effect == .pure and !fn_.isGuarded(i);
                }
                if (fn_.isGuarded(i)) return false;
                if (o.effect() == .pure) return true;
                if (o == .load) {
                    const flags = fn_.memFlags(i);
                    if (flags.ordering != .plain or flags.@"volatile") return false;
                    if (p.options.producer.read_fault_is_undefined) return true;
                    return p.loadCannotFault(p.ptr_info[fn_.a(i)], fn_.memoryType(i).bytes(), flags.align_log2);
                }
                if (o == .call) {
                    const s = p.options.summary orelse return false;
                    const callee = fn_.callee(i);
                    if (callee >= s.writes_global.len) return false;
                    if (s.writes_global[callee] or s.may_trap_or_loop[callee] or s.param_written[callee] != 0) return false;
                    if (s.reads_unknown_mem[callee] and !p.options.producer.read_fault_is_undefined) return false;
                    return true;
                }
                return false;
            }

            fn hasOutsideUse(ctx: @This(), fst: *const loops.Forest, hm: []const BlockId, l: u32) bool {
                const p = ctx.pass;
                const fn_ = p.f;
                for (p.tree.order) |other| {
                    if (p.dead_block[other] or fst.contains(l, other)) continue;
                    const ob = fn_.blocks[other];
                    for (ob.first + ob.params..ob.terminator()) |n| {
                        const i: Value = @intCast(n);
                        switch (p.plan[i]) {
                            .dead, .const_int => {},
                            .replace => |v| if (fst.contains(l, hm[v])) return true,
                            .cast => |c| if (fst.contains(l, hm[c.val])) return true,
                            .extract => |ex| if (fst.contains(l, hm[ex.val])) return true,
                            .vec_extract => |vx| if (fst.contains(l, hm[vx.val])) return true,
                            .forward_copy_load => |fc| if (fst.contains(l, hm[fc.src_val])) return true,
                            .rewrite_copy_src => |rc| {
                                const vs = fn_.operandList(i);
                                if (fst.contains(l, hm[vs[0]]) or fst.contains(l, hm[rc.src_val]) or fst.contains(l, hm[vs[2]])) return true;
                            },
                            .rewrite_call_args => |rw_args| {
                                for (rw_args) |u| if (fst.contains(l, hm[u])) return true;
                            },
                            .keep => {
                                var uit = fn_.uses(i);
                                while (uit.next()) |u| if (fst.contains(l, hm[u])) return true;
                            },
                        }
                    }
                    const term = ob.terminator();
                    var oit = fn_.operands(term);
                    while (oit.next()) |u| if (fst.contains(l, hm[u])) return true;
                    var sit = fn_.successors(term);
                    while (sit.next()) |e| {
                        if (p.redirect_header[e.block]) |dl| {
                            for (dl.exit_args) |u| if (fst.contains(l, hm[u])) return true;
                        } else if (e.block != fst.headers[l]) {
                            for (e.args) |u| if (fst.contains(l, hm[u])) return true;
                        }
                    }
                }
                return false;
            }
        };

        const dead_loops = try loops.findDeadLoops(self.a, f, self.tree, &forest, home, Ctx{ .pass = self }, Ctx.allow, Ctx.hasOutsideUse);
        if (dead_loops.len == 0) return;

        const existing_exit = try self.a.alloc(bool, f.blockCount());
        @memset(existing_exit, false);
        for (self.redirect_header) |maybe_dl| {
            if (maybe_dl) |edl| existing_exit[edl.exit] = true;
        }
        for (dead_loops) |dl| {
            if (self.dead_block[dl.header] or self.dead_block[dl.exit] or existing_exit[dl.header]) continue;
            var overlap = false;
            for (forest.loopBlocks(dl.loop)) |blk| {
                if (self.dead_block[blk] or existing_exit[blk]) {
                    overlap = true;
                    break;
                }
            }
            if (overlap) continue;
            self.redirect_header[dl.header] = dl;
            existing_exit[dl.exit] = true;
            for (forest.loopBlocks(dl.loop)) |blk| {
                self.dead_block[blk] = true;
                const bb = f.blocks[blk];
                for (bb.first + bb.params..bb.terminator()) |n| self.plan[n] = .dead;
            }
            self.report.dead_loops += 1;
        }
    }

    fn elideSretSlots(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const m = self.m;
        const sig = m.sig(f.sig);
        if (f.blocks.len == 0 or f.slots.len == 0) return;
        var any_sret = false;
        for (sig.params) |p| {
            if (p.sret) {
                any_sret = true;
                break;
            }
        }
        if (!any_sret) return;

        const insts = f.instCount();
        const blocks = f.blockCount();
        const is_p = try self.a.alloc(bool, insts);
        const p_off_known = try self.a.alloc(bool, insts);
        const p_off = try self.a.alloc(i64, insts);
        const is_s = try self.a.alloc(bool, insts);
        const is_copy_inst = try self.a.alloc(bool, insts);
        const inst_writes_s = try self.a.alloc(bool, insts);
        const block_writes_s = try self.a.alloc(bool, blocks);
        const visited = try self.a.alloc(bool, blocks);
        var copy_insts: std.ArrayList(Value) = .empty;
        var copy_blocks: std.ArrayList(BlockId) = .empty;
        var slot_addr_insts: std.ArrayList(Value) = .empty;
        var bfs: std.ArrayList(BlockId) = .empty;

        const entry = f.blocks[0];
        for (sig.params, 0..) |param_spec, p_idx| {
            if (!param_spec.sret or p_idx >= entry.params) continue;
            const p_val: Value = entry.first + @as(Value, @intCast(p_idx));
            if (f.op(p_val) != .param or f.ty(p_val) != .ptr) continue;

            @memset(is_p, false);
            @memset(p_off_known, false);
            @memset(p_off, 0);
            is_p[p_val] = true;
            p_off_known[p_val] = true;

            for (self.tree.order) |blk| {
                if (self.dead_block[blk]) continue;
                const b = f.blocks[blk];
                for (b.first + b.params..b.terminator()) |n| {
                    const i: Value = @intCast(n);
                    switch (self.plan[i]) {
                        .dead, .const_int => {},
                        .replace => |v| {
                            if (is_p[v]) {
                                is_p[i] = true;
                                p_off_known[i] = p_off_known[v];
                                p_off[i] = p_off[v];
                            }
                        },
                        .keep => {
                            if (f.op(i) == .ptr_add and is_p[f.a(i)]) {
                                is_p[i] = true;
                                if (p_off_known[f.a(i)] and self.const_known[f.b(i)]) {
                                    const delta: i64 = @bitCast(self.const_val[f.b(i)]);
                                    if (std.math.add(i64, p_off[f.a(i)], delta)) |moved| {
                                        p_off_known[i] = true;
                                        p_off[i] = moved;
                                    } else |_| {}
                                }
                            }
                        },
                        else => {},
                    }
                }
            }

            copy_insts.clearRetainingCapacity();
            copy_blocks.clearRetainingCapacity();
            var cand_slot: SlotId = none;
            var min_copy_align: u8 = 255;
            var disjoint_lo: u64 = std.math.maxInt(u64);
            var ok = true;

            for (self.tree.order) |blk| {
                if (!ok) break;
                if (self.dead_block[blk]) continue;
                const b = f.blocks[blk];
                for (b.first + b.params..b.terminator()) |n| {
                    if (!ok) break;
                    const i: Value = @intCast(n);
                    switch (self.plan[i]) {
                        .dead, .const_int, .replace => {},
                        .cast => |c| if (is_p[c.val]) {
                            ok = false;
                        },
                        .extract => |ex| if (is_p[ex.val]) {
                            ok = false;
                        },
                        .vec_extract => |vx| if (is_p[vx.val]) {
                            ok = false;
                        },
                        .forward_copy_load => |fc| if (is_p[fc.src_val]) {
                            ok = false;
                        },
                        .rewrite_call_args => |rw_args| {
                            for (rw_args) |u| {
                                if (is_p[u]) {
                                    ok = false;
                                    break;
                                }
                            }
                        },
                        .rewrite_copy_src => |rc| {
                            const vs = f.operandList(i);
                            const flags = f.memFlags(i);
                            if (is_p[rc.src_val]) {
                                ok = false;
                                break;
                            }
                            if (is_p[vs[0]]) {
                                if (flags.@"volatile" or flags.ordering != .plain or !p_off_known[vs[0]] or p_off[vs[0]] < 0 or !self.const_known[vs[2]]) {
                                    ok = false;
                                    break;
                                }
                                const dst_off: u64 = @intCast(p_off[vs[0]]);
                                const len = self.const_val[vs[2]];
                                if (dst_off == 0) {
                                    var src_p = self.ptr_info[rc.src_val];
                                    const delta_i64 = std.math.cast(i64, rc.delta) orelse {
                                        ok = false;
                                        break;
                                    };
                                    if (src_p.off_known) {
                                        if (std.math.add(i64, src_p.off, delta_i64)) |moved| {
                                            src_p.off = moved;
                                        } else |_| {
                                            src_p.off_known = false;
                                            src_p.off_from_obj = false;
                                        }
                                    }
                                    if (src_p.kind != .slot or !src_p.off_from_obj or src_p.off != 0 or self.sret_replaced_slot[src_p.id]) {
                                        ok = false;
                                        break;
                                    }
                                    const s_size = f.slots[src_p.id].size;
                                    if (s_size == 0 or len != s_size or (cand_slot != none and cand_slot != src_p.id)) {
                                        ok = false;
                                        break;
                                    }
                                    cand_slot = src_p.id;
                                    min_copy_align = @min(min_copy_align, flags.align_log2);
                                    try copy_insts.append(self.a, i);
                                    try copy_blocks.append(self.a, blk);
                                } else {
                                    if (std.math.add(u64, dst_off, len)) |_| {
                                        disjoint_lo = @min(disjoint_lo, dst_off);
                                    } else |_| {
                                        ok = false;
                                    }
                                }
                            }
                        },
                        .keep => {
                            const o = f.op(i);
                            if (o == .ptr_add) {
                                if (is_p[f.b(i)]) ok = false;
                            } else if (o == .mem_copy) {
                                const vs = f.operandList(i);
                                const flags = f.memFlags(i);
                                if (is_p[vs[1]]) {
                                    ok = false;
                                    break;
                                }
                                if (is_p[vs[0]]) {
                                    if (flags.@"volatile" or flags.ordering != .plain or !p_off_known[vs[0]] or p_off[vs[0]] < 0 or !self.const_known[vs[2]]) {
                                        ok = false;
                                        break;
                                    }
                                    const dst_off: u64 = @intCast(p_off[vs[0]]);
                                    const len = self.const_val[vs[2]];
                                    if (dst_off == 0) {
                                        const src_p = self.ptr_info[vs[1]];
                                        if (src_p.kind != .slot or !src_p.off_from_obj or src_p.off != 0 or self.sret_replaced_slot[src_p.id]) {
                                            ok = false;
                                            break;
                                        }
                                        const s_size = f.slots[src_p.id].size;
                                        if (s_size == 0 or len != s_size or (cand_slot != none and cand_slot != src_p.id)) {
                                            ok = false;
                                            break;
                                        }
                                        cand_slot = src_p.id;
                                        min_copy_align = @min(min_copy_align, flags.align_log2);
                                        try copy_insts.append(self.a, i);
                                        try copy_blocks.append(self.a, blk);
                                    } else {
                                        if (std.math.add(u64, dst_off, len)) |_| {
                                            disjoint_lo = @min(disjoint_lo, dst_off);
                                        } else |_| {
                                            ok = false;
                                        }
                                    }
                                }
                            } else if (o == .store) {
                                const flags = f.memFlags(i);
                                if (is_p[f.a(i)]) {
                                    ok = false;
                                    break;
                                }
                                if (is_p[f.b(i)]) {
                                    if (flags.@"volatile" or flags.ordering != .plain or !p_off_known[f.b(i)] or p_off[f.b(i)] < 0) {
                                        ok = false;
                                        break;
                                    }
                                    const dst_off: u64 = @intCast(p_off[f.b(i)]);
                                    if (std.math.add(u64, dst_off, f.memoryType(i).bytes())) |_| {
                                        disjoint_lo = @min(disjoint_lo, dst_off);
                                    } else |_| {
                                        ok = false;
                                    }
                                }
                            } else if (o == .mem_set) {
                                const vs = f.operandList(i);
                                const flags = f.memFlags(i);
                                if (is_p[vs[0]]) {
                                    if (flags.@"volatile" or flags.ordering != .plain or !p_off_known[vs[0]] or p_off[vs[0]] < 0 or !self.const_known[vs[2]]) {
                                        ok = false;
                                        break;
                                    }
                                    const dst_off: u64 = @intCast(p_off[vs[0]]);
                                    if (std.math.add(u64, dst_off, self.const_val[vs[2]])) |_| {
                                        disjoint_lo = @min(disjoint_lo, dst_off);
                                    } else |_| {
                                        ok = false;
                                    }
                                }
                            } else {
                                var uit = f.uses(i);
                                while (uit.next()) |u| {
                                    if (is_p[u]) {
                                        ok = false;
                                        break;
                                    }
                                }
                            }
                        },
                    }
                }
                if (!ok) break;
                const term = b.terminator();
                var oit = f.operands(term);
                while (oit.next()) |u| {
                    if (is_p[u]) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    var sit = f.successors(term);
                    while (sit.next()) |e| {
                        const args = if (self.redirect_header[e.block]) |dl| dl.exit_args else e.args;
                        for (args) |u| {
                            if (is_p[u]) {
                                ok = false;
                                break;
                            }
                        }
                        if (!ok) break;
                    }
                }
            }

            if (!ok or cand_slot == none or copy_insts.items.len == 0) continue;
            const s = cand_slot;
            const s_slot = f.slots[s];
            if (disjoint_lo < s_slot.size or s_slot.align_log2 > min_copy_align) continue;

            @memset(is_s, false);
            @memset(is_copy_inst, false);
            @memset(inst_writes_s, false);
            @memset(block_writes_s, false);
            for (copy_insts.items) |ci| is_copy_inst[ci] = true;
            slot_addr_insts.clearRetainingCapacity();

            for (self.tree.order) |blk| {
                if (self.dead_block[blk]) continue;
                const b = f.blocks[blk];
                for (b.first + b.params..b.terminator()) |n| {
                    const i: Value = @intCast(n);
                    switch (self.plan[i]) {
                        .dead, .const_int => {},
                        .replace => |v| {
                            if (is_s[v]) is_s[i] = true;
                        },
                        .keep => {
                            if (f.op(i) == .slot_addr and f.a(i) == s) {
                                is_s[i] = true;
                                try slot_addr_insts.append(self.a, i);
                            } else if (f.op(i) == .ptr_add and is_s[f.a(i)]) {
                                is_s[i] = true;
                            }
                        },
                        else => {},
                    }
                }
            }

            for (self.tree.order) |blk| {
                if (!ok) break;
                if (self.dead_block[blk]) continue;
                const b = f.blocks[blk];
                for (b.first + b.params..b.terminator()) |n| {
                    if (!ok) break;
                    const i: Value = @intCast(n);
                    if (is_copy_inst[i]) continue;
                    switch (self.plan[i]) {
                        .dead, .const_int, .replace => {},
                        .cast => |c| if (is_s[c.val]) {
                            ok = false;
                        },
                        .extract => |ex| if (is_s[ex.val]) {
                            ok = false;
                        },
                        .vec_extract => |vx| if (is_s[vx.val]) {
                            ok = false;
                        },
                        .forward_copy_load => {},
                        .rewrite_copy_src => |rc| {
                            const vs = f.operandList(i);
                            if (is_s[vs[0]] or is_s[rc.src_val]) {
                                const flags = f.memFlags(i);
                                if (flags.@"volatile" or flags.ordering != .plain or flags.align_log2 > min_copy_align) {
                                    ok = false;
                                    break;
                                }
                                if (is_s[vs[0]]) {
                                    inst_writes_s[i] = true;
                                    block_writes_s[blk] = true;
                                }
                            }
                        },
                        .rewrite_call_args => |rw_args| {
                            if (!self.sretSlotCallOk(i, rw_args, is_s, min_copy_align, &inst_writes_s[i])) {
                                ok = false;
                                break;
                            }
                            if (inst_writes_s[i]) block_writes_s[blk] = true;
                        },
                        .keep => {
                            const o = f.op(i);
                            switch (o) {
                                .slot_addr => {},
                                .ptr_add => if (is_s[f.b(i)]) {
                                    ok = false;
                                },
                                .load => {
                                    if (is_s[f.a(i)]) {
                                        const flags = f.memFlags(i);
                                        if (flags.@"volatile" or flags.ordering != .plain or flags.align_log2 > min_copy_align) ok = false;
                                    }
                                },
                                .store => {
                                    if (is_s[f.a(i)]) {
                                        ok = false;
                                        break;
                                    }
                                    if (is_s[f.b(i)]) {
                                        const flags = f.memFlags(i);
                                        if (flags.@"volatile" or flags.ordering != .plain or flags.align_log2 > min_copy_align) {
                                            ok = false;
                                            break;
                                        }
                                        inst_writes_s[i] = true;
                                        block_writes_s[blk] = true;
                                    }
                                },
                                .mem_copy => {
                                    const vs = f.operandList(i);
                                    if (is_s[vs[0]] or is_s[vs[1]]) {
                                        const flags = f.memFlags(i);
                                        if (flags.@"volatile" or flags.ordering != .plain or flags.align_log2 > min_copy_align) {
                                            ok = false;
                                            break;
                                        }
                                        if (is_s[vs[0]]) {
                                            inst_writes_s[i] = true;
                                            block_writes_s[blk] = true;
                                        }
                                    }
                                },
                                .mem_set => {
                                    const vs = f.operandList(i);
                                    if (is_s[vs[0]]) {
                                        const flags = f.memFlags(i);
                                        if (flags.@"volatile" or flags.ordering != .plain or flags.align_log2 > min_copy_align) {
                                            ok = false;
                                            break;
                                        }
                                        inst_writes_s[i] = true;
                                        block_writes_s[blk] = true;
                                    }
                                },
                                .call => {
                                    if (!self.sretSlotCallOk(i, f.operandList(i), is_s, min_copy_align, &inst_writes_s[i])) {
                                        ok = false;
                                        break;
                                    }
                                    if (inst_writes_s[i]) block_writes_s[blk] = true;
                                },
                                else => {
                                    var uit = f.uses(i);
                                    while (uit.next()) |u| {
                                        if (is_s[u]) {
                                            ok = false;
                                            break;
                                        }
                                    }
                                },
                            }
                        },
                    }
                }
                if (!ok) break;
                const term = b.terminator();
                var oit = f.operands(term);
                while (oit.next()) |u| {
                    if (is_s[u]) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    var sit = f.successors(term);
                    while (sit.next()) |e| {
                        const args = if (self.redirect_header[e.block]) |dl| dl.exit_args else e.args;
                        for (args) |u| {
                            if (is_s[u]) {
                                ok = false;
                                break;
                            }
                        }
                        if (!ok) break;
                    }
                }
            }

            if (!ok) continue;

            for (copy_insts.items, copy_blocks.items) |ci, cblk| {
                const cb = f.blocks[cblk];
                for (ci + 1..cb.terminator()) |n| {
                    if (inst_writes_s[n]) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) break;
                @memset(visited, false);
                bfs.clearRetainingCapacity();
                var sit = f.successors(cb.terminator());
                while (sit.next()) |e| {
                    const dest_blk = if (self.redirect_header[e.block]) |dl| dl.exit else e.block;
                    if (!self.dead_block[dest_blk] and !visited[dest_blk]) {
                        visited[dest_blk] = true;
                        try bfs.append(self.a, dest_blk);
                    }
                }
                while (bfs.pop()) |rb| {
                    if (block_writes_s[rb]) {
                        ok = false;
                        break;
                    }
                    var rsit = f.successors(f.terminator(rb));
                    while (rsit.next()) |e| {
                        const dest_blk = if (self.redirect_header[e.block]) |dl| dl.exit else e.block;
                        if (!self.dead_block[dest_blk] and !visited[dest_blk]) {
                            visited[dest_blk] = true;
                            try bfs.append(self.a, dest_blk);
                        }
                    }
                }
                if (!ok) break;
            }

            if (!ok) continue;

            self.sret_replaced_slot[s] = true;
            for (slot_addr_insts.items) |sa| self.plan[sa] = .{ .replace = p_val };
            for (copy_insts.items) |ci| {
                self.plan[ci] = .dead;
                self.report.dead_copies += 1;
            }
            self.report.sret_elisions += 1;
        }
    }

    fn sretSlotCallOk(self: *const Pass, i: Value, args: []const Value, is_s: []const bool, min_copy_align: u8, writes_s: *bool) bool {
        var uses_s = false;
        for (args) |u| {
            if (is_s[u]) {
                uses_s = true;
                break;
            }
        }
        if (!uses_s) return true;
        const summary = self.options.summary orelse return false;
        const callee = self.f.callee(i);
        if (callee >= summary.param_captured.len) return false;
        const callee_sig = self.m.sig(self.m.symbols.items[callee].sig);
        const cap = summary.param_captured[callee];
        const pw = summary.param_written[callee];
        for (args, 0..) |u, idx| {
            if (!is_s[u]) continue;
            if (idx >= 16 or (cap & (@as(u16, 1) << @intCast(idx))) != 0) return false;
            if (idx < callee_sig.params.len) {
                const layout = callee_sig.params[idx].layout;
                if (layout != none and self.m.layouts.items[layout].align_log2 > min_copy_align) return false;
            }
            if ((pw & (@as(u16, 1) << @intCast(idx))) != 0) writes_s.* = true;
        }
        return true;
    }

    fn copy(self: *Pass, i: Value) Error!Value {
        const f = self.f;
        var inst = f.inst(i);
        const start = self.scratch.items.len;
        defer self.scratch.shrinkRetainingCapacity(start);
        if (!inst.op.isCore()) {
            for (f.operandList(i)) |u| try self.scratch.append(self.a, self.map[u]);
            inst.a = try self.b.words(self.scratch.items[start..]);
            return self.b.emit(inst);
        }
        switch (inst.op.shape()) {
            .leaf => {},
            .unary, .proj => inst.a = self.map[inst.a],
            .binary => {
                inst.a = self.map[inst.a];
                inst.b = self.map[inst.b];
            },
            .list => {
                for (f.operandList(i)) |u| try self.scratch.append(self.a, self.map[u]);
                for (f.extraTail(i)) |w| try self.scratch.append(self.a, w);
                inst.a = try self.b.words(self.scratch.items[start..]);
            },
            .call => {
                try self.scratch.append(self.a, f.extra[inst.a]);
                for (f.operandList(i)) |u| try self.scratch.append(self.a, self.map[u]);
                inst.a = try self.b.words(self.scratch.items[start..]);
            },
            .br, .cond_br, .switch_ => unreachable,
        }
        return self.b.emit(inst);
    }

    fn targetEdge(self: *Pass, e: function_mod.Edge) Error!builder_mod.Target {
        if (self.redirect_header[e.block]) |dl| {
            const args = try self.a.alloc(Value, dl.exit_args.len);
            for (dl.exit_args, args) |v, *out| out.* = self.map[v];
            return .{ .block = self.fresh[dl.exit], .args = args };
        }
        const args = try self.a.alloc(Value, e.args.len);
        for (e.args, args) |v, *out| out.* = self.map[v];
        return .{ .block = self.fresh[e.block], .args = args };
    }

    fn target(self: *Pass, term: Value, k: u32) Error!builder_mod.Target {
        return self.targetEdge(self.f.succ(term, k));
    }

    fn leave(self: *Pass, term: Value) Error!void {
        const f = self.f;
        switch (f.op(term)) {
            .br => try self.b.br(try self.target(term, 0)),
            .cond_br => try self.b.condBr(self.map[f.a(term)], try self.target(term, 0), try self.target(term, 1)),
            .@"switch" => {
                const cases = try self.a.alloc(builder_mod.Case, f.succCount(term) - 1);
                const default = try self.target(term, 0);
                var cit = f.switchCases(term);
                for (cases) |*case| {
                    const sc = cit.next().?;
                    case.* = .{ .value = sc.value, .target = try self.targetEdge(sc.edge) };
                }
                try self.b.switch_(self.map[f.a(term)], default, cases);
            },
            else => _ = try self.copy(term),
        }
    }

    fn rebuildInto(self: *Pass) Error!void {
        const f = self.f;
        const b = self.b;
        b.begin(self.m, f.sig);
        for (self.tree.order) |blk| {
            if (!self.dead_block[blk]) self.fresh[blk] = try b.block();
        }
        for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
        for (self.tree.order) |blk| {
            if (self.dead_block[blk]) continue;
            const old = f.blocks[blk];
            try b.start(self.fresh[blk]);
            if (old.cold) b.markCold(self.fresh[blk]);
            for (old.first..old.first + old.params) |n| self.map[n] = try b.param(f.ty(@intCast(n)));
            for (old.first + old.params..old.terminator()) |n| {
                const i: Value = @intCast(n);
                b.at(f.loc(i));
                switch (self.plan[i]) {
                    .dead => continue,
                    .keep => self.map[i] = try self.copy(i),
                    .replace => |v| self.map[i] = self.map[v],
                    .cast => |c| {
                        const raw = self.map[c.val];
                        const narrowed = if (c.val_ty == c.from_mem) raw else try b.convert(.trunc, c.from_mem, raw);
                        const casted = try castSameWidth(b, narrowed, c.from_mem, c.to_mem);
                        self.map[i] = if (c.res_ty == c.to_mem) casted else try b.convert(if (c.sign) .sext else .zext, c.res_ty, casted);
                    },
                    .extract => |ex| {
                        const raw = self.map[ex.val];
                        const narrowed_wide = if (ex.val_ty == ex.wide_mem) raw else try b.convert(.trunc, ex.wide_mem, raw);
                        const wide_int = intOfBytes(ex.wide_mem.bytes());
                        const wide = try castSameWidth(b, narrowed_wide, ex.wide_mem, wide_int);
                        const shift_bits: u64 = @as(u64, ex.delta) * 8;
                        const shifted = if (shift_bits == 0) wide else try b.binary(.lshr, wide, try b.iconst(wide_int, shift_bits));
                        const narrow_int = intOfBytes(ex.narrow_mem.bytes());
                        const narrow = try b.convert(.trunc, narrow_int, shifted);
                        const typed = try castSameWidth(b, narrow, narrow_int, ex.narrow_mem);
                        self.map[i] = if (ex.res_ty == ex.narrow_mem) typed else try b.convert(if (ex.sign) .sext else .zext, ex.res_ty, typed);
                    },
                    .vec_extract => |vx| {
                        const lane = try b.extract(self.map[vx.val], vx.lane);
                        const typed = try castSameWidth(b, lane, vx.vec_ty.element(), vx.narrow_mem);
                        self.map[i] = if (vx.res_ty == vx.narrow_mem) typed else try b.convert(if (vx.sign) .sext else .zext, vx.res_ty, typed);
                    },
                    .const_int => |ci| self.map[i] = try b.iconst(ci.ty, ci.bits),
                    .forward_copy_load => |fc| {
                        const base = self.map[fc.src_val];
                        const addr = if (fc.delta == 0) base else try b.ptrAdd(base, try b.iconst(.i64, fc.delta));
                        const flags: MemFlags = .{ .align_log2 = 0, .sign = fc.sign };
                        self.map[i] = if (fc.res_ty == fc.mem_ty) try b.load(fc.res_ty, addr, flags) else try b.loadNarrow(fc.res_ty, fc.mem_ty, addr, flags);
                    },
                    .rewrite_copy_src => |rc| {
                        const vs = f.operandList(i);
                        const base = self.map[rc.src_val];
                        const src = if (rc.delta == 0) base else try b.ptrAdd(base, try b.iconst(.i64, rc.delta));
                        const flags = f.memFlags(i);
                        if (flags.sign)
                            try b.memCopyDisjoint(self.map[vs[0]], src, self.map[vs[2]], flags.align_log2)
                        else
                            try b.memCopy(self.map[vs[0]], src, self.map[vs[2]], flags.align_log2);
                    },
                    .rewrite_call_args => |rw_args| {
                        var inst = f.inst(i);
                        const start = self.scratch.items.len;
                        defer self.scratch.shrinkRetainingCapacity(start);
                        try self.scratch.append(self.a, f.extra[inst.a]);
                        for (rw_args) |u| try self.scratch.append(self.a, self.map[u]);
                        inst.a = try b.words(self.scratch.items[start..]);
                        self.map[i] = try b.emit(inst);
                    },
                }
            }
            b.at(f.loc(old.terminator()));
            try self.leave(old.terminator());
            b.at(0);
        }
        if (f.facts.len != 0) {
            var mapped: std.ArrayList(fact_mod.Stated) = .empty;
            for (f.facts) |stated| {
                if (self.plan[stated.value] != .keep) continue;
                if (stated.fact.kind == .mem and stated.fact.object == .slot and self.sret_replaced_slot[stated.fact.id]) continue;
                const nv = self.map[stated.value];
                if (nv != none) try mapped.append(self.a, .{ .value = nv, .fact = stated.fact });
            }
            std.mem.sort(fact_mod.Stated, mapped.items, {}, struct {
                fn less(_: void, x: fact_mod.Stated, y: fact_mod.Stated) bool {
                    return x.value < y.value;
                }
            }.less);
            var last: Value = none;
            for (mapped.items) |stated| {
                if (stated.value == last) continue;
                last = stated.value;
                try b.fact(stated.value, stated.fact);
            }
        }
    }
};

fn dseBuild(
    scratch: *alloc_arena.Bump,
    m: *const Module,
    b: *Builder,
    f: *const Function,
    fn_sym: SymbolId,
    options: Options,
    one: *Report,
) Error!bool {
    const insts = f.instCount();
    if (insts == 0) return false;
    _ = scratch.clearRetainingCapacityLimit(scratch_retain_limit);
    const a = scratch.allocator();
    const tree = try dom.Tree.init(a, f);
    var pass: Pass = .{
        .a = a,
        .m = m,
        .f = f,
        .b = b,
        .tree = &tree,
        .fn_sym = fn_sym,
        .options = options,
        .report = one,
        .const_known = try a.alloc(bool, insts),
        .const_val = try a.alloc(u64, insts),
        .ptr_info = try a.alloc(PtrInfo, insts),
        .slot_escaped = try a.alloc(bool, f.slots.len),
        .slot_writes = try a.alloc(u32, f.slots.len),
        .slot_write_block = try a.alloc(BlockId, f.slots.len),
        .param_sret = try a.alloc(bool, m.sig(f.sig).params.len),
        .param_escaped = try a.alloc(bool, m.sig(f.sig).params.len),
        .sret_replaced_slot = try a.alloc(bool, f.slots.len),
        .pred_count = try a.alloc(u32, f.blockCount()),
        .dom_child_start = &.{},
        .dom_children = &.{},
        .plan = try a.alloc(Plan, insts),
        .fill_pieces = try a.alloc(u32, insts),
        .fill_observed = try a.alloc(bool, insts),
        .map = try a.alloc(Value, insts),
        .fresh = try a.alloc(BlockId, f.blockCount()),
        .dead_block = try a.alloc(bool, f.blockCount()),
        .redirect_header = try a.alloc(?loops.DeadLoop, f.blockCount()),
    };
    @memset(pass.const_known, false);
    @memset(pass.const_val, 0);
    @memset(pass.ptr_info, .{});
    @memset(pass.slot_escaped, false);
    @memset(pass.slot_writes, 0);
    @memset(pass.slot_write_block, none);
    @memset(pass.param_sret, false);
    @memset(pass.param_escaped, false);
    @memset(pass.sret_replaced_slot, false);
    @memset(pass.pred_count, 0);
    @memset(pass.plan, .keep);
    @memset(pass.fill_pieces, 0);
    @memset(pass.fill_observed, false);
    @memset(pass.map, none);
    @memset(pass.fresh, none);
    @memset(pass.dead_block, false);
    @memset(pass.redirect_header, null);

    try pass.analyze();
    try pass.walk();
    while (true) {
        const before_stores = one.dead_stores;
        const before_copies = one.dead_copies;
        const before_loads = one.dead_loads;
        const before_calls = one.dead_calls;
        const before_loops = one.dead_loops;
        try pass.sweepDeadSlotWrites();
        try pass.sweepDeadLoads();
        try pass.sweepDeadLoops();
        if (one.dead_stores == before_stores and one.dead_copies == before_copies and one.dead_loads == before_loads and one.dead_calls == before_calls and one.dead_loops == before_loops) break;
    }
    try pass.elideSretSlots();
    if (one.sret_elisions != 0) try pass.sweepDeadLoads();
    if (!one.any()) return false;
    try pass.rebuildInto();
    return true;
}

pub fn functionInPlace(
    gpa: Allocator,
    scratch: *alloc_arena.Bump,
    m: *const Module,
    b: *Builder,
    f: *Function,
    fn_sym: SymbolId,
    options: Options,
    report: ?*Report,
) Error!bool {
    var one: Report = .{};
    defer if (report) |r| {
        r.* = one;
    };
    if (!try dseBuild(scratch, m, b, f, fn_sym, options, &one)) return false;
    try b.finishInto(gpa, f);
    return true;
}

pub fn function(
    gpa: Allocator,
    m: *const Module,
    b: *Builder,
    f: *const Function,
    fn_sym: SymbolId,
    options: Options,
    report: ?*Report,
) Error!?Function {
    var one: Report = .{};
    defer if (report) |r| {
        r.* = one;
    };
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    if (!try dseBuild(&scratch, m, b, f, fn_sym, options, &one)) return null;
    return try b.finishWith(gpa);
}

pub fn module(gpa: Allocator, m: *Module, options: Options, report: ?*Report) Error!void {
    var owned_summary: ?FnSummary = null;
    defer if (owned_summary) |*s| s.deinit(gpa);
    var eff_opts = options;
    if (eff_opts.summary == null) {
        owned_summary = try summarizeModule(gpa, m);
        eff_opts.summary = &owned_summary.?;
    }
    var b = Builder.init(gpa);
    defer b.deinit();
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    var total: Report = .{};
    for (m.symbols.items, 0..) |s, sym_idx| {
        if (s.kind != .function or s.def == none) continue;
        const body = &m.bodies.items[s.def];
        var one: Report = .{};
        _ = try functionInPlace(gpa, &scratch, m, &b, body, @intCast(sym_idx), eff_opts, &one);
        total.add(one);
    }
    if (report) |r| r.* = total;
}
