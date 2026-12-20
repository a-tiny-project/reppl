const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");
const fact_mod = @import("fact/root.zig");

const Allocator = std.mem.Allocator;
const Op = op_mod.Op;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const SigId = module_mod.SigId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const Error = builder_mod.Error || module_mod.Error;

pub const Report = struct {
    merged_blocks: u32 = 0,
    outlined_sites: u32 = 0,
    thunks: u32 = 0,
    functions: u32 = 0,
};

const BlockInfo = struct {
    call_inst: ?Value = null,
    arg_cost: u32 = 0,
    outlineable: bool = false,
};

const GlobalPattern = struct {
    first_sym: SymbolId,
    first_blk: BlockId,
    call_inst: Value,
    arg_cost: u32,
    count: u32 = 0,
    thunk_sym: SymbolId = none,
};

const FnPlan = struct {
    sym: SymbolId,
    order: []BlockId,
    canon_of: []BlockId,
    pattern_of: []u32,
    has_local_change: bool,
};

fn appendU32(a: Allocator, out: *std.ArrayList(u8), v: u32) Allocator.Error!void {
    var buf: [4]u8 = undefined;
    std.mem.writeInt(u32, &buf, v, .little);
    try out.appendSlice(a, &buf);
}

fn appendU64(a: Allocator, out: *std.ArrayList(u8), v: u64) Allocator.Error!void {
    var buf: [8]u8 = undefined;
    std.mem.writeInt(u64, &buf, v, .little);
    try out.appendSlice(a, &buf);
}

fn supportedCallConv(conv: module_mod.ConvId) bool {
    return conv != module_mod.conv_syscall and conv != module_mod.conv_entry and conv != module_mod.conv_tail and conv != module_mod.conv_lean;
}

fn isPureLocalOp(m: *const Module, f: *const Function, blk_first: Value, i: Value) bool {
    return switch (f.op(i)) {
        .iconst, .fconst => true,
        .symbol_addr => f.a(i) < m.symbols.items.len,
        .ptr_add => f.a(i) >= blk_first and f.a(i) < i and f.b(i) >= blk_first and f.b(i) < i,
        .zext, .sext, .trunc, .bitcast, .int_to_ptr, .ptr_to_int => f.a(i) >= blk_first and f.a(i) < i and f.aux(i) == 0,
        else => false,
    };
}

fn encodeValue(a: Allocator, m: *const Module, f: *const Function, blk_first: Value, v: Value, out: *std.ArrayList(u8), cost: *u32, depth: u32) Allocator.Error!bool {
    if (depth > 16 or v < blk_first) return false;
    const o = f.op(v);
    switch (o) {
        .iconst => {
            try out.append(a, 1);
            try out.append(a, @backingInt(f.ty(v)));
            try appendU64(a, out, f.iconstValue(v));
            cost.* +|= 5;
            return true;
        },
        .fconst => {
            try out.append(a, 2);
            try out.append(a, @backingInt(f.ty(v)));
            try appendU64(a, out, f.fconstBits(v));
            cost.* +|= 5;
            return true;
        },
        .symbol_addr => {
            const sym = f.a(v);
            if (sym >= m.symbols.items.len) return false;
            try out.append(a, 3);
            try out.append(a, @backingInt(f.ty(v)));
            try appendU32(a, out, sym);
            cost.* +|= 7;
            return true;
        },
        .ptr_add => {
            if (f.a(v) < blk_first or f.a(v) >= v or f.b(v) < blk_first or f.b(v) >= v) return false;
            try out.append(a, 4);
            try out.append(a, @backingInt(f.ty(v)));
            cost.* +|= 4;
            if (!try encodeValue(a, m, f, blk_first, f.a(v), out, cost, depth + 1)) return false;
            return encodeValue(a, m, f, blk_first, f.b(v), out, cost, depth + 1);
        },
        .zext, .sext, .trunc, .bitcast, .int_to_ptr, .ptr_to_int => {
            if (f.a(v) < blk_first or f.a(v) >= v or f.aux(v) != 0) return false;
            try out.append(a, 5);
            try appendU32(a, out, @backingInt(o));
            try out.append(a, @backingInt(f.ty(v)));
            cost.* +|= 2;
            return encodeValue(a, m, f, blk_first, f.a(v), out, cost, depth + 1);
        },
        else => return false,
    }
}

fn analyzeBlock(a: Allocator, m: *const Module, f: *const Function, blk: BlockId, key_buf: *std.ArrayList(u8)) Allocator.Error!?BlockInfo {
    if (blk == 0) return null;
    const bb = f.blocks[blk];
    if (bb.params != 0 or bb.count == 0) return null;
    const term = bb.terminator();
    const term_op = f.op(term);
    if (term_op != .trap and term_op != .@"unreachable") return null;

    var call_inst: ?Value = null;
    for (bb.first..term) |n| {
        const i: Value = @intCast(n);
        const o = f.op(i);
        if (call_inst) |ci| {
            if (o == .proj and f.a(i) == ci) continue;
            if (isPureLocalOp(m, f, bb.first, i)) continue;
            return null;
        }
        if (o == .call) {
            if (f.callFlags(i).no_inline) return null;
            const callee = f.callee(i);
            if (callee >= m.symbols.items.len) return null;
            const sym = m.symbols.items[callee];
            if (sym.kind != .function) return null;
            const sig = m.sig(sym.sig);
            if (sig.variadic() or !supportedCallConv(sig.conv)) return null;
            for (sig.params) |p| if (p.layout != none) return null;
            for (sig.results) |r| if (r.layout != none) return null;
            for (f.operandList(i)) |arg| {
                if (arg < bb.first or arg >= i) return null;
            }
            call_inst = i;
            continue;
        }
        if (!isPureLocalOp(m, f, bb.first, i)) return null;
    }

    key_buf.clearRetainingCapacity();
    var arg_cost: u32 = 0;
    if (call_inst) |ci| {
        const callee = f.callee(ci);
        const args = f.operandList(ci);
        try key_buf.append(a, 1);
        try appendU32(a, key_buf, callee);
        try appendU32(a, key_buf, @intCast(args.len));
        for (args) |arg| {
            if (!try encodeValue(a, m, f, bb.first, arg, key_buf, &arg_cost, 0)) return null;
        }
    } else {
        try key_buf.append(a, 0);
    }
    if (term_op == .trap) {
        try key_buf.append(a, 1);
        try appendU32(a, key_buf, f.a(term));
    } else {
        try key_buf.append(a, 0);
    }
    return .{
        .call_inst = call_inst,
        .arg_cost = arg_cost,
        .outlineable = call_inst != null and arg_cost >= 5,
    };
}

fn emitLocalValue(b: *Builder, f: *const Function, blk_first: Value, v: Value, local_map: []Value) builder_mod.Error!Value {
    const idx = v - blk_first;
    if (local_map[idx] != none) return local_map[idx];
    const emitted: Value = switch (f.op(v)) {
        .iconst => try b.iconstBits(f.ty(v), f.iconstValue(v)),
        .fconst => try b.fconstBits(f.ty(v), f.fconstBits(v)),
        .symbol_addr => try b.symbolAddr(f.a(v)),
        .ptr_add => blk: {
            const p = try emitLocalValue(b, f, blk_first, f.a(v), local_map);
            const off = try emitLocalValue(b, f, blk_first, f.b(v), local_map);
            break :blk try b.ptrAdd(p, off);
        },
        .zext, .sext, .trunc, .bitcast, .int_to_ptr, .ptr_to_int => blk: {
            const src = try emitLocalValue(b, f, blk_first, f.a(v), local_map);
            break :blk try b.convert(f.op(v), f.ty(v), src);
        },
        else => unreachable,
    };
    local_map[idx] = emitted;
    return emitted;
}

fn buildThunk(
    gpa: Allocator,
    tmp: Allocator,
    m: *const Module,
    b: *Builder,
    thunk_sig: SigId,
    f: *const Function,
    blk: BlockId,
    call_inst: Value,
) builder_mod.Error!Function {
    const bb = f.blocks[blk];
    const span_len = call_inst - bb.first;
    const local_map = try tmp.alloc(Value, span_len);
    @memset(local_map, none);
    b.begin(m, thunk_sig);
    try b.start(try b.block());
    const orig_args = f.operandList(call_inst);
    const args = try tmp.alloc(Value, orig_args.len);
    for (orig_args, args) |arg, *out| {
        out.* = try emitLocalValue(b, f, bb.first, arg, local_map);
    }
    _ = try b.call(f.callee(call_inst), args);
    const term = bb.terminator();
    if (f.op(term) == .trap) {
        try b.trap(f.a(term));
    } else {
        try b.unreachable_();
    }
    return b.finishWith(gpa);
}

fn copyInst(a: Allocator, b: *Builder, f: *const Function, map: []const Value, scratch: *std.ArrayList(u32), i: Value) builder_mod.Error!Value {
    var inst = f.inst(i);
    const start = scratch.items.len;
    defer scratch.shrinkRetainingCapacity(start);
    if (!inst.op.isCore()) {
        for (f.operandList(i)) |u| try scratch.append(a, map[u]);
        inst.a = try b.words(scratch.items[start..]);
        return b.emit(inst);
    }
    switch (inst.op.shape()) {
        .leaf => {},
        .unary, .proj => inst.a = map[inst.a],
        .binary => {
            inst.a = map[inst.a];
            inst.b = map[inst.b];
        },
        .list => {
            for (f.operandList(i)) |u| try scratch.append(a, map[u]);
            for (f.extraTail(i)) |w| try scratch.append(a, w);
            inst.a = try b.words(scratch.items[start..]);
        },
        .call => {
            try scratch.append(a, f.extra[inst.a]);
            for (f.operandList(i)) |u| try scratch.append(a, map[u]);
            inst.a = try b.words(scratch.items[start..]);
        },
        .br, .cond_br, .switch_ => unreachable,
    }
    return b.emit(inst);
}

fn mapTarget(a: Allocator, f: *const Function, map: []const Value, fresh: []const BlockId, term: Value, k: u32) Allocator.Error!builder_mod.Target {
    const e = f.succ(term, k);
    const args = try a.alloc(Value, e.args.len);
    for (e.args, args) |v, *out| out.* = map[v];
    return .{ .block = fresh[e.block], .args = args };
}

fn copyTerminator(a: Allocator, b: *Builder, f: *const Function, map: []const Value, fresh: []const BlockId, scratch: *std.ArrayList(u32), term: Value) builder_mod.Error!void {
    switch (f.op(term)) {
        .br => try b.br(try mapTarget(a, f, map, fresh, term, 0)),
        .cond_br => {
            const t0 = try mapTarget(a, f, map, fresh, term, 0);
            const t1 = try mapTarget(a, f, map, fresh, term, 1);
            if (t0.block == t1.block and t0.args.len == 0 and t1.args.len == 0) {
                try b.br(t0);
            } else {
                try b.condBr(map[f.a(term)], t0, t1);
            }
        },
        .@"switch" => {
            const default = try mapTarget(a, f, map, fresh, term, 0);
            const total_cases = f.succCount(term) - 1;
            const cases = try a.alloc(builder_mod.Case, total_cases);
            var all_default = default.args.len == 0;
            for (cases, 1..) |*case, k| {
                const t = try mapTarget(a, f, map, fresh, term, @intCast(k));
                case.* = .{ .value = f.caseValue(term, @intCast(k - 1)), .target = t };
                if (t.block != default.block or t.args.len != 0) all_default = false;
            }
            if (all_default) {
                try b.br(default);
            } else {
                try b.switch_(map[f.a(term)], default, cases);
            }
        },
        else => _ = try copyInst(a, b, f, map, scratch, term),
    }
}

fn hasCandidateBlock(f: *const Function) bool {
    if (f.blockCount() < 2) return false;
    for (f.blocks[1..]) |bb| {
        if (bb.params != 0 or bb.count == 0) continue;
        const term_op = f.op(bb.terminator());
        if (term_op == .trap or term_op == .@"unreachable") return true;
    }
    return false;
}

fn rewriteFunction(
    gpa: Allocator,
    a: Allocator,
    m: *const Module,
    b: *Builder,
    f: *Function,
    plan: FnPlan,
    patterns: []const GlobalPattern,
    report: *Report,
) builder_mod.Error!void {
    const blocks = f.blockCount();
    const map = try a.alloc(Value, f.instCount());
    const fresh = try a.alloc(BlockId, blocks);
    @memset(map, none);
    @memset(fresh, none);

    b.begin(m, f.sig);
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    for (plan.order) |blk| {
        const canon = plan.canon_of[blk];
        if (canon == none or canon == blk) {
            fresh[blk] = try b.block();
        }
    }
    for (plan.order) |blk| {
        const canon = plan.canon_of[blk];
        if (canon != none and canon != blk) {
            fresh[blk] = fresh[canon];
            report.merged_blocks += 1;
        }
    }

    var scratch: std.ArrayList(u32) = .empty;
    for (plan.order) |blk| {
        const canon = plan.canon_of[blk];
        if (canon != none and canon != blk) continue;
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold or canon == blk) b.markCold(fresh[blk]);

        const pid = plan.pattern_of[blk];
        if (pid != none and patterns[pid].thunk_sym != none) {
            const term = old.terminator();
            b.at(f.loc(term));
            _ = try b.call(patterns[pid].thunk_sym, &.{});
            if (f.op(term) == .trap) {
                try b.trap(f.a(term));
            } else {
                try b.unreachable_();
            }
            b.at(0);
            report.outlined_sites += 1;
            continue;
        }

        for (old.first..old.first + old.params) |n| {
            map[n] = try b.param(f.ty(@intCast(n)));
        }
        for (old.first + old.params..old.terminator()) |n| {
            const i: Value = @intCast(n);
            b.at(f.loc(i));
            map[i] = try copyInst(a, b, f, map, &scratch, i);
        }
        const term = old.terminator();
        b.at(f.loc(term));
        try copyTerminator(a, b, f, map, fresh, &scratch, term);
        b.at(0);
    }

    if (f.facts.len != 0) {
        var stated_list: std.ArrayList(fact_mod.Stated) = .empty;
        for (f.facts) |stated| {
            if (map[stated.value] != none) try stated_list.append(a, .{ .value = map[stated.value], .fact = stated.fact });
        }
        std.mem.sort(fact_mod.Stated, stated_list.items, {}, struct {
            fn less(_: void, x: fact_mod.Stated, y: fact_mod.Stated) bool {
                return x.value < y.value;
            }
        }.less);
        var prev: Value = none;
        for (stated_list.items) |stated| {
            if (stated.value == prev) continue;
            prev = stated.value;
            try b.fact(stated.value, stated.fact);
        }
    }

    try b.finishInto(gpa, f);
    report.functions += 1;
}

pub fn module(gpa: Allocator, m: *Module, report: ?*Report) Error!void {
    var one: Report = .{};
    defer if (report) |r| {
        r.* = one;
    };

    const orig_sym_count = m.symbols.items.len;
    if (orig_sym_count == 0) return;

    var meta_bump = alloc_arena.Bump.init(gpa);
    defer meta_bump.deinit();
    const ma = meta_bump.allocator();

    var work_bump = alloc_arena.Bump.init(gpa);
    defer work_bump.deinit();

    var global_map: std.StringHashMapUnmanaged(u32) = .empty;
    var patterns: std.ArrayList(GlobalPattern) = .empty;
    var plans: std.ArrayList(FnPlan) = .empty;

    for (0..orig_sym_count) |sym_usize| {
        const s = m.symbols.items[sym_usize];
        if (s.kind != .function or s.def == none) continue;
        const f = &m.bodies.items[s.def];
        if (!hasCandidateBlock(f)) continue;

        _ = work_bump.clearRetainingCapacityLimit(256 << 10);
        const wa = work_bump.allocator();
        const tree = try dom.Tree.init(wa, f);
        const blocks = f.blockCount();

        var local_canon: std.StringHashMapUnmanaged(BlockId) = .empty;
        var key_buf: std.ArrayList(u8) = .empty;

        const canon_of = try wa.alloc(BlockId, blocks);
        const pattern_of = try wa.alloc(u32, blocks);
        @memset(canon_of, none);
        @memset(pattern_of, none);

        var has_local_change = false;
        var has_outlineable = false;

        for (tree.order) |blk| {
            const info = (try analyzeBlock(wa, m, f, blk, &key_buf)) orelse continue;
            if (local_canon.get(key_buf.items)) |existing| {
                canon_of[blk] = existing;
                has_local_change = true;
                continue;
            }
            const local_key = try wa.dupe(u8, key_buf.items);
            try local_canon.put(wa, local_key, blk);
            canon_of[blk] = blk;
            if (!f.blocks[blk].cold) has_local_change = true;

            if (info.outlineable) {
                has_outlineable = true;
                if (global_map.get(key_buf.items)) |pid| {
                    patterns.items[pid].count += 1;
                    pattern_of[blk] = pid;
                } else {
                    const pid: u32 = @intCast(patterns.items.len);
                    const gkey = try ma.dupe(u8, key_buf.items);
                    try global_map.put(ma, gkey, pid);
                    try patterns.append(ma, .{
                        .first_sym = @intCast(sym_usize),
                        .first_blk = blk,
                        .call_inst = info.call_inst.?,
                        .arg_cost = info.arg_cost,
                        .count = 1,
                    });
                    pattern_of[blk] = pid;
                }
            }
        }

        if (has_local_change or has_outlineable) {
            try plans.append(ma, .{
                .sym = @intCast(sym_usize),
                .order = try ma.dupe(BlockId, tree.order),
                .canon_of = try ma.dupe(BlockId, canon_of),
                .pattern_of = try ma.dupe(u32, pattern_of),
                .has_local_change = has_local_change,
            });
        }
    }

    if (plans.items.len == 0) return;

    var b = Builder.init(gpa);
    defer b.deinit();

    var thunk_sig: SigId = none;
    var next_thunk_id: u32 = 0;
    var name_buf: [64]u8 = undefined;
    for (patterns.items) |*p| {
        if (p.count < 2 or @as(u64, p.count - 1) * p.arg_cost < 12) continue;
        if (thunk_sig == none) {
            thunk_sig = try m.scalarSignature(&.{}, &.{}, module_mod.conv_choir);
        }
        var thunk_name: []const u8 = undefined;
        while (true) {
            thunk_name = std.fmt.bufPrint(&name_buf, "__choir.cold_trap.{d}", .{next_thunk_id}) catch unreachable;
            next_thunk_id += 1;
            if (m.find(thunk_name) == null) break;
        }
        _ = work_bump.clearRetainingCapacityLimit(256 << 10);
        var thunk_body = try buildThunk(gpa, work_bump.allocator(), m, &b, thunk_sig, &m.bodies.items[m.symbols.items[p.first_sym].def], p.first_blk, p.call_inst);
        errdefer thunk_body.deinit(gpa);
        const thunk_sym = try m.function(thunk_name, thunk_sig, .local);
        try m.define(thunk_sym, thunk_body);
        p.thunk_sym = thunk_sym;
        one.thunks += 1;
    }

    for (plans.items) |plan| {
        var needs_rewrite = plan.has_local_change;
        if (!needs_rewrite) {
            for (plan.order) |blk| {
                const pid = plan.pattern_of[blk];
                if (pid != none and patterns.items[pid].thunk_sym != none) {
                    needs_rewrite = true;
                    break;
                }
            }
        }
        if (!needs_rewrite) continue;
        _ = work_bump.clearRetainingCapacityLimit(256 << 10);
        const def = m.symbols.items[plan.sym].def;
        try rewriteFunction(gpa, work_bump.allocator(), m, &b, &m.bodies.items[def], plan, patterns.items, &one);
    }
}
