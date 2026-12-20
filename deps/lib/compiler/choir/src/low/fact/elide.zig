const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("../op.zig");
const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const builder_mod = @import("../builder.zig");
const analysis = @import("analysis.zig");

const Allocator = std.mem.Allocator;
const Module = module_mod.Module;
const Function = function_mod.Function;
const BlockId = function_mod.BlockId;
const Value = function_mod.Value;
const Builder = builder_mod.Builder;
const none = function_mod.none;
const Context = analysis.Context;
const ElideReport = analysis.ElideReport;

fn rebuildElided(a: Allocator, m: *const Module, f: *const Function, ctx: *const Context) builder_mod.Error!Function {
    var b = Builder.init(a);
    b.begin(m, f.sig);
    const fresh = try a.alloc(BlockId, f.blockCount());
    @memset(fresh, none);
    for (ctx.tree.order) |blk| fresh[blk] = try b.block();
    for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
    const map = try a.alloc(Value, f.instCount());
    @memset(map, none);
    var scratch: std.ArrayList(u32) = .empty;

    for (ctx.tree.order) |blk| {
        const old = f.blocks[blk];
        try b.start(fresh[blk]);
        if (old.cold) b.markCold(fresh[blk]);
        for (old.first..old.first + old.params) |n| {
            const i: Value = @intCast(n);
            map[i] = try b.param(f.ty(i));
            if (f.fact(i)) |stated| try b.fact(map[i], stated);
        }
        for (old.first + old.params..old.terminator()) |n| {
            const i: Value = @intCast(n);
            b.at(f.loc(i));
            switch (ctx.rewrites[i]) {
                .const_i1 => |v| {
                    map[i] = try b.iconst(.i1, @intFromBool(v));
                },
                .guard_div => {
                    var inst = f.inst(i);
                    inst.aux = op_mod.guarded;
                    inst.a = map[inst.a];
                    inst.b = map[inst.b];
                    map[i] = try b.emit(inst);
                    if (f.fact(i)) |stated| try b.fact(map[i], stated);
                },
                .keep => {
                    map[i] = try copyInst(a, &b, f, i, map, &scratch);
                    if (f.fact(i)) |stated| try b.fact(map[i], stated);
                },
            }
        }
        const term = old.terminator();
        b.at(f.loc(term));
        switch (ctx.branches[blk]) {
            .take => |taken| {
                const e = f.succ(term, if (taken) 0 else 1);
                const args = try a.alloc(Value, e.args.len);
                for (e.args, args) |u, *out| out.* = map[u];
                try b.br(.{ .block = fresh[e.block], .args = args });
            },
            .switch_to_case => |k| {
                const e = f.succ(term, k);
                const args = try a.alloc(Value, e.args.len);
                for (e.args, args) |u, *out| out.* = map[u];
                try b.br(.{ .block = fresh[e.block], .args = args });
            },
            .switch_drop_default => |promoted| {
                const n = f.succCount(term);
                const def_e = f.succ(term, promoted);
                const def_args = try a.alloc(Value, def_e.args.len);
                for (def_e.args, def_args) |u, *out| out.* = map[u];
                const cases = try a.alloc(builder_mod.Case, n - 2);
                var out_i: usize = 0;
                for (1..n) |k| {
                    if (k == promoted) continue;
                    const ce = f.succ(term, @intCast(k));
                    const cargs = try a.alloc(Value, ce.args.len);
                    for (ce.args, cargs) |u, *out| out.* = map[u];
                    cases[out_i] = .{ .value = f.caseValue(term, @intCast(k - 1)), .target = .{ .block = fresh[ce.block], .args = cargs } };
                    out_i += 1;
                }
                try b.switch_(map[f.a(term)], .{ .block = fresh[def_e.block], .args = def_args }, cases);
            },
            .keep => {
                try copyTerminator(a, &b, f, term, map, fresh, &scratch);
            },
        }
        b.at(0);
    }
    return b.finish();
}

fn copyInst(a: Allocator, b: *Builder, f: *const Function, i: Value, map: []const Value, scratch: *std.ArrayList(u32)) builder_mod.Error!Value {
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

fn copyTerminator(a: Allocator, b: *Builder, f: *const Function, term: Value, map: []const Value, fresh: []const BlockId, scratch: *std.ArrayList(u32)) builder_mod.Error!void {
    switch (f.op(term)) {
        .br => {
            const e = f.succ(term, 0);
            const args = try a.alloc(Value, e.args.len);
            for (e.args, args) |u, *out| out.* = map[u];
            try b.br(.{ .block = fresh[e.block], .args = args });
        },
        .cond_br => {
            const e0 = f.succ(term, 0);
            const e1 = f.succ(term, 1);
            const a0 = try a.alloc(Value, e0.args.len);
            const a1 = try a.alloc(Value, e1.args.len);
            for (e0.args, a0) |u, *out| out.* = map[u];
            for (e1.args, a1) |u, *out| out.* = map[u];
            try b.condBr(map[f.a(term)], .{ .block = fresh[e0.block], .args = a0 }, .{ .block = fresh[e1.block], .args = a1 });
        },
        .@"switch" => {
            const n = f.succCount(term);
            const cases = try a.alloc(builder_mod.Case, n - 1);
            const def_e = f.succ(term, 0);
            const def_args = try a.alloc(Value, def_e.args.len);
            for (def_e.args, def_args) |u, *out| out.* = map[u];
            for (cases, 1..) |*case, k| {
                const ce = f.succ(term, @intCast(k));
                const cargs = try a.alloc(Value, ce.args.len);
                for (ce.args, cargs) |u, *out| out.* = map[u];
                case.* = .{ .value = f.caseValue(term, @intCast(k - 1)), .target = .{ .block = fresh[ce.block], .args = cargs } };
            }
            try b.switch_(map[f.a(term)], .{ .block = fresh[def_e.block], .args = def_args }, cases);
        },
        else => _ = try copyInst(a, b, f, term, map, scratch),
    }
}

pub fn elideFunction(gpa: Allocator, a: Allocator, m: *const Module, f: *Function, report: ?*ElideReport) builder_mod.Error!bool {
    var ctx = try Context.init(a, m, f, true);
    try ctx.run();
    if (report) |r| r.* = ctx.report;
    if (!ctx.report.any()) return false;
    var next = try rebuildElided(a, m, f, &ctx);
    try f.assign(gpa, &next);
    return true;
}

pub fn elideModule(gpa: Allocator, m: *Module, report: ?*ElideReport) builder_mod.Error!void {
    var total: ElideReport = .{};
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    for (m.symbols.items) |s| {
        if (s.kind != .function or s.def == none) continue;
        _ = scratch.clearRetainingCapacityLimit(4 << 20);
        var one: ElideReport = .{};
        _ = try elideFunction(gpa, scratch.allocator(), m, &m.bodies.items[s.def], &one);
        total.add(one);
    }
    if (report) |r| r.* = total;
}
