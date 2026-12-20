const std = @import("std");
const op_mod = @import("../op.zig");
const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const domain = @import("domain.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Op = op_mod.Op;
const Module = module_mod.Module;
const Function = function_mod.Function;
const BlockId = function_mod.BlockId;
const Value = function_mod.Value;
const none = function_mod.none;
const Fact = domain.Fact;
const IntFact = domain.IntFact;
const joinFact = domain.joinFact;
const smear = domain.smear;

pub fn within(d: Fact, s: Fact) bool {
    if (d.kind != s.kind) return false;
    if (d.kind == .mem and (d.object != s.object or d.id != s.id)) return false;
    return s.lo <= d.lo and d.hi <= s.hi;
}

fn signedMax(t: Type) u64 {
    return t.mask() >> 1;
}

fn satisfies(ty: Type, have: ?Fact, want: Fact) bool {
    const eff = have orelse if (want.kind == .range and ty.isInt()) Fact.range(0, ty.mask()) else return false;
    return within(eff, want);
}

fn range(f: *const Function, known: []const ?Fact, v: Value) ?Fact {
    if (known[v]) |k| return if (k.kind == .range) k else null;
    const t = f.ty(v);
    return if (t.isInt()) .range(0, t.mask()) else null;
}

fn fits(t: Type, lo: u128, hi: u128) ?Fact {
    if (lo > hi or hi > t.mask()) return null;
    return .range(@intCast(lo), @intCast(hi));
}

fn arithmetic(o: Op, t: Type, x: Fact, y: Fact) ?Fact {
    const a: u128 = x.lo;
    const b: u128 = x.hi;
    const c: u128 = y.lo;
    const d: u128 = y.hi;
    const n: u128 = t.bits();
    return switch (o) {
        .add => fits(t, a + c, b + d),
        .sub => if (a >= d) fits(t, a - d, b - c) else null,
        .mul => fits(t, a * c, b * d),
        .shl => if (d < n) fits(t, a << @intCast(c), b << @intCast(d)) else null,
        .lshr => if (d < n) fits(t, a >> @intCast(d), b >> @intCast(c)) else null,
        .ashr => if (d < n and b <= signedMax(t)) fits(t, a >> @intCast(d), b >> @intCast(c)) else null,
        .@"and" => if (c == d and smear(y.hi) == y.hi and b <= d) x else if (a == b and smear(x.hi) == x.hi and d <= b) y else fits(t, 0, @min(b, d)),
        .@"or" => fits(t, @max(a, c), smear(@intCast(b | d))),
        .xor => blk: {
            const ix = IntFact.fromUnsigned(t, x.lo, x.hi);
            const iy = IntFact.fromUnsigned(t, y.lo, y.hi);
            const r = IntFact.deriveBinary(.xor, t, ix, iy);
            break :blk if (r.empty) null else Fact.range(r.u_lo, r.u_hi);
        },
        .udiv => if (c >= 1) fits(t, a / d, b / c) else null,
        .urem => if (c >= 1) fits(t, 0, @min(b, d - 1)) else null,
        .sdiv => if (c >= 1 and b <= signedMax(t) and d <= signedMax(t)) fits(t, a / d, b / c) else null,
        .srem => if (c >= 1 and b <= signedMax(t) and d <= signedMax(t)) fits(t, 0, @min(b, d - 1)) else null,
        else => null,
    };
}

pub fn refine(f: *const Function, known: []const ?Fact, c: Value, taken: bool, v: Value) ?Fact {
    const base = range(f, known, v) orelse return known[v];
    if (f.op(c) != .icmp) return base;
    var cond = f.intCond(c);
    if (!taken) cond = cond.inverted();
    const other = if (f.a(c) == v) f.b(c) else if (f.b(c) == v) blk: {
        cond = cond.swapped();
        break :blk f.a(c);
    } else return base;
    const o = range(f, known, other) orelse return base;
    const t = f.ty(v);
    cond = switch (cond) {
        .slt, .sle, .sgt, .sge => if (base.hi <= signedMax(t) and o.hi <= signedMax(t)) switch (cond) {
            .slt => .ult,
            .sle => .ule,
            .sgt => .ugt,
            else => .uge,
        } else return base,
        else => cond,
    };
    var r = base;
    switch (cond) {
        .ult => if (o.hi == 0) return base else {
            r.hi = @min(r.hi, o.hi - 1);
        },
        .ule => r.hi = @min(r.hi, o.hi),
        .ugt => if (o.lo == t.mask()) return base else {
            r.lo = @max(r.lo, o.lo + 1);
        },
        .uge => r.lo = @max(r.lo, o.lo),
        .eq => {
            r.lo = @max(r.lo, o.lo);
            r.hi = @min(r.hi, o.hi);
        },
        .ne => if (o.lo == o.hi) {
            if (r.lo == o.lo and r.lo < r.hi) r.lo += 1;
            if (r.hi == o.hi and r.lo < r.hi) r.hi -= 1;
        },
        else => {},
    }
    return if (r.lo > r.hi) base else r;
}

pub fn derive(m: *const Module, f: *const Function, i: Value, known: []const ?Fact) ?Fact {
    const o = f.op(i);
    if (!o.isCore()) return null;
    const t = f.ty(i);
    if (t.isVector()) return null;
    return switch (o) {
        .iconst => if (t.isInt()) .range(f.iconstValue(i), f.iconstValue(i)) else null,
        .param => if (i < f.blocks[0].end() and m.sig(f.sig).params[f.a(i)].extent != 0) .mem(.param, f.a(i), 0, 0) else null,
        .add, .sub, .mul, .shl, .lshr, .ashr, .@"and", .@"or", .xor, .udiv, .urem, .sdiv, .srem => arithmetic(o, t, range(f, known, f.a(i)).?, range(f, known, f.b(i)).?),
        .clz => blk: {
            const w = t.bits();
            const x = range(f, known, f.a(i)) orelse break :blk .range(0, w);
            const hi: u64 = if (x.lo == 0) w else @as(u64, @clz(x.lo)) - (64 - w);
            const lo: u64 = if (x.hi == 0) w else @as(u64, @clz(x.hi)) - (64 - w);
            break :blk .range(lo, hi);
        },
        .ctz, .popcnt => .range(0, t.bits()),
        .zext => range(f, known, f.a(i)),
        .sext => if (range(f, known, f.a(i))) |r| (if (r.hi <= signedMax(f.ty(f.a(i)))) r else null) else null,
        .trunc => if (range(f, known, f.a(i))) |r| (if (r.hi <= t.mask()) r else null) else null,
        .select => blk: {
            const vs = f.operandList(i);
            break :blk joinFact(refine(f, known, vs[0], true, vs[1]), refine(f, known, vs[0], false, vs[2]));
        },
        .load => if (t.isInt() and f.b(i) != 0 and !f.memFlags(i).sign) .range(0, f.memoryType(i).mask()) else null,
        .slot_addr => .mem(.slot, f.a(i), 0, 0),
        .symbol_addr => if (dataObject(m, f.a(i))) .mem(.data, f.a(i), 0, 0) else null,
        .ptr_add => blk: {
            const p = known[f.a(i)] orelse break :blk null;
            const off = range(f, known, f.b(i)) orelse break :blk null;
            if (p.kind != .mem) break :blk null;
            const lo = @as(u128, p.lo) + off.lo;
            const hi = @as(u128, p.hi) + off.hi;
            if (hi > std.math.maxInt(u64)) break :blk null;
            break :blk .mem(p.object, p.id, @intCast(lo), @intCast(hi));
        },
        else => null,
    };
}

pub fn dataObject(m: *const Module, s: u32) bool {
    const sym = m.symbols.items[s];
    return sym.kind == .data and (sym.def != none or sym.extent != 0);
}

fn dataExtent(m: *const Module, s: u32) u64 {
    const sym = m.symbols.items[s];
    return if (sym.def == none) sym.extent else m.data.items[sym.def].size;
}

pub fn extent(m: *const Module, f: *const Function, x: Fact) u64 {
    return switch (x.object) {
        .slot => f.slots[x.id].size,
        .data => dataExtent(m, x.id),
        .param => m.sig(f.sig).params[x.id].extent,
    };
}

pub const Reason = enum { fact_unproven, edge_unproven, access_outside, call_extent_unproven };

pub const Refusal = struct {
    reason: Reason,
    inst: u32,
};

pub const Report = struct {
    accesses: u32 = 0,
    provable: u32 = 0,
    checked: u32 = 0,
    leaning: u32 = 0,
    stated: u32 = 0,
    refusal: ?Refusal = null,
};

const Refused = error{Refused};

pub const Checker = struct {
    gpa: Allocator,
    known: std.ArrayList(?Fact) = .empty,
    leans: std.ArrayList(bool) = .empty,
    order: std.ArrayList(u32) = .empty,
    stack: std.ArrayList([2]u32) = .empty,
    seen: std.ArrayList(bool) = .empty,
    incoming: std.ArrayList(Edge) = .empty,
    refusal: Refusal = .{ .reason = .fact_unproven, .inst = none },

    pub fn init(gpa: Allocator) Checker {
        return .{ .gpa = gpa };
    }

    pub fn deinit(self: *Checker) void {
        self.known.deinit(self.gpa);
        self.leans.deinit(self.gpa);
        self.order.deinit(self.gpa);
        self.stack.deinit(self.gpa);
        self.seen.deinit(self.gpa);
        self.incoming.deinit(self.gpa);
        self.* = undefined;
    }

    fn reversePostorder(self: *Checker, f: *const Function) Allocator.Error!void {
        self.order.clearRetainingCapacity();
        self.seen.clearRetainingCapacity();
        try self.seen.appendNTimes(self.gpa, false, f.blocks.len);
        self.stack.clearRetainingCapacity();
        try self.stack.append(self.gpa, .{ 0, 0 });
        self.seen.items[0] = true;
        while (self.stack.items.len != 0) {
            const top = &self.stack.items[self.stack.items.len - 1];
            const term = f.terminator(top[0]);
            if (top[1] < f.succCount(term)) {
                const s = f.succ(term, top[1]).block;
                top[1] += 1;
                if (!self.seen.items[s]) {
                    self.seen.items[s] = true;
                    try self.stack.append(self.gpa, .{ s, 0 });
                }
                continue;
            }
            try self.order.append(self.gpa, top[0]);
            _ = self.stack.pop();
        }
        std.mem.reverse(u32, self.order.items);
    }

    const Edge = struct { count: u32 = 0, inst: Value = none, n: u32 = 0 };

    fn predecessors(self: *Checker, f: *const Function) Allocator.Error!void {
        self.incoming.clearRetainingCapacity();
        try self.incoming.appendNTimes(self.gpa, .{}, f.blocks.len);
        for (0..f.blocks.len) |blk| {
            const term = f.terminator(@intCast(blk));
            for (0..f.succCount(term)) |n| {
                const e = &self.incoming.items[f.succ(term, @intCast(n)).block];
                e.count += 1;
                e.inst = term;
                e.n = @intCast(n);
            }
        }
    }

    fn arriving(self: *Checker, f: *const Function, i: Value, n: u32, arg: Value) ?Fact {
        const known = self.known.items;
        return switch (f.op(i)) {
            .cond_br => refine(f, known, f.a(i), n == 0, arg),
            .@"switch" => if (n != 0 and arg == f.a(i)) Fact.range(f.caseValue(i, n - 1), f.caseValue(i, n - 1)) else known[arg],
            else => known[arg],
        };
    }

    fn arrivingLeans(self: *Checker, f: *const Function, i: Value, arg: Value) bool {
        const leans = self.leans.items;
        if (leans[arg]) return true;
        if (f.op(i) != .cond_br or f.op(f.a(i)) != .icmp) return false;
        const c = f.a(i);
        return leans[f.a(c)] or leans[f.b(c)];
    }

    fn refuse(self: *Checker, reason: Reason, i: Value) Refused {
        self.refusal = .{ .reason = reason, .inst = i };
        return error.Refused;
    }

    pub fn function(self: *Checker, m: *const Module, f: *const Function) Allocator.Error!Report {
        var report: Report = .{ .stated = @intCast(f.facts.len) };
        self.known.clearRetainingCapacity();
        try self.known.appendNTimes(self.gpa, null, f.insts.len);
        self.leans.clearRetainingCapacity();
        try self.leans.appendNTimes(self.gpa, false, f.insts.len);
        try self.reversePostorder(f);
        try self.predecessors(f);
        self.walk(m, f, &report) catch {
            report.refusal = self.refusal;
        };
        return report;
    }

    fn walk(self: *Checker, m: *const Module, f: *const Function, report: *Report) Refused!void {
        const known = self.known.items;
        for (self.order.items) |blk| {
            const b = f.blocks[blk];
            for (b.first..b.end()) |k| {
                const i: Value = @intCast(k);
                const stated = f.fact(i);
                if (f.op(i) == .param and blk != 0) {
                    const e = self.incoming.items[blk];
                    if (e.count != 1) {
                        known[i] = stated;
                        self.leans.items[i] = stated != null;
                        continue;
                    }
                    const arg = f.succ(e.inst, e.n).args[i - b.first];
                    const d = self.arriving(f, e.inst, e.n, arg);
                    if (stated) |st| {
                        if (!satisfies(f.ty(i), d, st)) return self.refuse(.fact_unproven, i);
                    }
                    known[i] = d;
                    self.leans.items[i] = self.arrivingLeans(f, e.inst, arg);
                    continue;
                }
                if (!f.op(i).isTerminator()) {
                    for (0..f.operandCount(i)) |n| {
                        if (self.leans.items[f.operand(i, @intCast(n))]) self.leans.items[i] = true;
                    }
                }
                const d = derive(m, f, i, known);
                if (stated) |s| {
                    if (!satisfies(f.ty(i), d, s)) return self.refuse(.fact_unproven, i);
                }
                known[i] = d;
                try self.obligations(m, f, i, report);
            }
        }
    }

    fn access(self: *Checker, m: *const Module, f: *const Function, i: Value, at: Value, width: u64, report: *Report) Refused!void {
        report.accesses += 1;
        const inside = if (self.known.items[at]) |k| k.kind == .mem and @as(u128, k.hi) + width <= extent(m, f, k) else false;
        if (inside) {
            report.provable += 1;
            if (self.leans.items[at]) report.leaning += 1;
        }
        if (f.fact(at) == null) return;
        report.checked += 1;
        if (!inside) return self.refuse(.access_outside, i);
    }

    fn obligations(self: *Checker, m: *const Module, f: *const Function, i: Value, report: *Report) Refused!void {
        const known = self.known.items;
        switch (f.op(i)) {
            .load => try self.access(m, f, i, f.a(i), f.memoryType(i).bytes(), report),
            .store => try self.access(m, f, i, f.b(i), f.memoryType(i).bytes(), report),
            .atomic_rmw => try self.access(m, f, i, f.a(i), f.ty(i).bytes(), report),
            .cmpxchg => try self.access(m, f, i, f.operand(i, 0), f.ty(i).bytes(), report),
            .mem_copy, .mem_set => {
                const len = (range(f, known, f.operand(i, 2)) orelse Fact.range(0, std.math.maxInt(u64))).hi;
                try self.access(m, f, i, f.operand(i, 0), len, report);
                if (f.op(i) == .mem_copy) try self.access(m, f, i, f.operand(i, 1), len, report);
            },
            .call, .call_indirect, .tail_call, .tail_call_indirect => {
                const params = m.sig(f.callSig(m, i)).params;
                const args = f.operandList(i);
                const first: usize = if (f.op(i) == .call_indirect or f.op(i) == .tail_call_indirect) 1 else 0;
                for (params, 0..) |p, n| {
                    if (p.extent == 0 or first + n >= args.len) continue;
                    const k = known[args[first + n]] orelse return self.refuse(.call_extent_unproven, i);
                    if (k.kind != .mem or @as(u128, k.hi) + p.extent > extent(m, f, k)) return self.refuse(.call_extent_unproven, i);
                }
                for (params, 0..) |p, n| {
                    if (p.span == module_mod.no_span or first + p.span >= args.len) continue;
                    const len = (range(f, known, args[first + p.span]) orelse Fact.range(0, std.math.maxInt(u64))).hi;
                    try self.access(m, f, i, args[first + n], len, report);
                }
            },
            .br, .cond_br, .@"switch" => {
                for (0..f.succCount(i)) |n| {
                    const e = f.succ(i, @intCast(n));
                    const first = f.blocks[e.block].first;
                    for (e.args, 0..) |arg, j| {
                        const param_v = first + @as(u32, @intCast(j));
                        const want = f.fact(param_v) orelse continue;
                        const have = self.arriving(f, i, @intCast(n), arg);
                        if (!satisfies(f.ty(param_v), have, want)) return self.refuse(.edge_unproven, i);
                    }
                }
            },
            else => {},
        }
    }
};

const Incoming = struct {
    home: []BlockId,
    start: []u32,
    edges: [][2]u32,

    fn init(a: Allocator, f: *const Function) Allocator.Error!Incoming {
        const blocks = f.blockCount();
        const home = try a.alloc(BlockId, f.instCount());
        errdefer a.free(home);
        for (f.blocks, 0..) |blk, id| @memset(home[blk.first..blk.end()], @intCast(id));
        const start = try a.alloc(u32, blocks + 1);
        errdefer a.free(start);
        @memset(start, 0);
        for (0..blocks) |blk| {
            const term = f.terminator(@intCast(blk));
            for (0..f.succCount(term)) |n| start[f.succ(term, @intCast(n)).block + 1] += 1;
        }
        for (1..blocks + 1) |k| start[k] += start[k - 1];
        const edges = try a.alloc([2]u32, start[blocks]);
        errdefer a.free(edges);
        const fill = try a.dupe(u32, start[0..blocks]);
        defer a.free(fill);
        for (0..blocks) |blk| {
            const term = f.terminator(@intCast(blk));
            for (0..f.succCount(term)) |n| {
                const to = f.succ(term, @intCast(n)).block;
                edges[fill[to]] = .{ term, @intCast(n) };
                fill[to] += 1;
            }
        }
        return .{ .home = home, .start = start, .edges = edges };
    }

    fn deinit(self: *Incoming, a: Allocator) void {
        a.free(self.home);
        a.free(self.start);
        a.free(self.edges);
    }
};

fn rest(a: Allocator, out: []bool, work: *std.ArrayList(Value), v: Value) Allocator.Error!void {
    if (out[v]) return;
    out[v] = true;
    try work.append(a, v);
}

pub fn support(a: Allocator, m: *const Module, f: *const Function) Allocator.Error![]bool {
    const out = try a.alloc(bool, f.instCount());
    errdefer a.free(out);
    @memset(out, false);
    var work: std.ArrayList(Value) = .empty;
    defer work.deinit(a);
    for (f.facts) |stated| try rest(a, out, &work, stated.value);
    for (0..f.instCount()) |k| {
        const i: Value = @intCast(k);
        switch (f.op(i)) {
            .mem_copy, .mem_set => {
                const checked = f.fact(f.operand(i, 0)) != null or (f.op(i) == .mem_copy and f.fact(f.operand(i, 1)) != null);
                if (checked) try rest(a, out, &work, f.operand(i, 2));
            },
            .call, .call_indirect, .tail_call, .tail_call_indirect => {
                const params = m.sig(f.callSig(m, i)).params;
                const args = f.operandList(i);
                const first: usize = if (f.op(i) == .call_indirect or f.op(i) == .tail_call_indirect) 1 else 0;
                for (params, 0..) |p, n| {
                    if (first + n >= args.len) continue;
                    if (p.extent != 0) try rest(a, out, &work, args[first + n]);
                    if (p.span == module_mod.no_span or first + p.span >= args.len) continue;
                    if (f.fact(args[first + n]) != null) try rest(a, out, &work, args[first + p.span]);
                }
            },
            else => {},
        }
    }
    var incoming: ?Incoming = null;
    defer if (incoming) |*in| in.deinit(a);
    while (work.pop()) |v| {
        if (f.op(v) != .param) {
            for (0..f.operandCount(v)) |n| try rest(a, out, &work, f.operand(v, @intCast(n)));
            continue;
        }
        if (v < f.blocks[0].end()) continue;
        if (incoming == null) incoming = try Incoming.init(a, f);
        const in = &incoming.?;
        const blk = in.home[v];
        const at = v - f.blocks[blk].first;
        for (in.edges[in.start[blk]..in.start[blk + 1]]) |e| {
            try rest(a, out, &work, f.succ(e[0], e[1]).args[at]);
            if (f.op(e[0]) == .cond_br or f.op(e[0]) == .@"switch") try rest(a, out, &work, f.a(e[0]));
        }
    }
    return out;
}

pub const ModuleReport = struct {
    functions: u32 = 0,
    accesses: u32 = 0,
    provable: u32 = 0,
    checked: u32 = 0,
    leaning: u32 = 0,
    stated: u32 = 0,
    assumed: u32 = 0,
    assumed_exported: u32 = 0,
    assumed_imports: u32 = 0,
    refused: u32 = 0,
    first: ?struct { symbol: u32, refusal: Refusal } = null,
};

pub fn module(gpa: Allocator, m: *const Module) Allocator.Error!ModuleReport {
    var c = Checker.init(gpa);
    defer c.deinit();
    var out: ModuleReport = .{};
    for (m.symbols.items) |s| {
        if (s.kind == .data and s.def == none and s.extent != 0) out.assumed_imports += 1;
    }
    for (m.symbols.items, 0..) |s, k| {
        if (s.kind != .function or s.def == none) continue;
        const f = &m.bodies.items[s.def];
        for (m.sig(f.sig).params) |p| {
            if (p.extent == 0) continue;
            if (s.linkage == .@"export") out.assumed_exported += 1 else out.assumed += 1;
        }
        const r = try c.function(m, f);
        out.functions += 1;
        out.accesses += r.accesses;
        out.provable += r.provable;
        out.checked += r.checked;
        out.leaning += r.leaning;
        out.stated += r.stated;
        if (r.refusal) |why| {
            out.refused += 1;
            if (out.first == null) out.first = .{ .symbol = @intCast(k), .refusal = why };
        }
    }
    return out;
}
