const std = @import("std");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const fact = @import("fact/root.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Op = op_mod.Op;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Builder = builder_mod.Builder;
const Value = function_mod.Value;
const none = function_mod.none;

pub const Options = struct {
    functions: u32 = 4,
    max_blocks: u32 = 8,
    max_insts: u32 = 12,
    vectors: bool = false,
    locals: u32 = 0,
    chained: bool = false,
    lane_counts: []const u8 = &.{ 2, 3, 4, 4, 5, 8, 16 },
};

const Local = struct {
    addr: Value,
    ty: Type,
    memory: Type,
    sign: bool,
};

const scalar_types = [_]Type{ .i1, .i8, .i16, .i32, .i64, .f32, .f64, .ptr };
const wide = [_]Type{ .i8, .i16, .i32, .i64 };
const floats = [_]Type{ .f32, .f64 };
const elements = [_]Type{ .i1, .i8, .i16, .i32, .i64, .f32, .f64 };

const Pool = struct {
    values: std.ArrayList(Value) = .empty,
    types: std.ArrayList(Type) = .empty,

    fn add(self: *Pool, gpa: Allocator, v: Value, t: Type) !void {
        try self.values.append(gpa, v);
        try self.types.append(gpa, t);
    }

    fn truncate(self: *Pool, len: usize) void {
        self.values.items.len = len;
        self.types.items.len = len;
    }

    fn deinit(self: *Pool, gpa: Allocator) void {
        self.values.deinit(gpa);
        self.types.deinit(gpa);
    }
};

const Gen = struct {
    gpa: Allocator,
    m: *Module,
    r: std.Random,
    facts: std.Random,
    b: *Builder,
    pool: Pool = .{},
    callees: std.ArrayList(SymbolId) = .empty,
    data: std.ArrayList(SymbolId) = .empty,
    tls: SymbolId = none,
    intrinsics: [2]Op = undefined,
    results: []const module_mod.Param = &.{},
    lanes: u8 = 4,
    vectors: bool = false,
    locals: std.ArrayList(Local) = .empty,

    fn declare(self: *Gen, count: u32) !void {
        const b = self.b;
        self.locals.clearRetainingCapacity();
        for (0..count) |_| {
            const ty = if (self.vectors and self.r.boolean()) self.vectorOf(self.pick(Type, elements[1..])) else self.valueType();
            const memory = if (ty.isWideInt() and ty != .i8 and self.r.uintLessThan(u8, 3) == 0) self.pick(Type, narrower(ty)) else ty;
            const align_log2: u8 = std.math.log2_int(u8, memory.bytes());
            const addr = try b.slotAddr(try b.slot(memory.bytes(), align_log2));
            const l: Local = .{ .addr = addr, .ty = ty, .memory = memory, .sign = self.r.boolean() };
            try self.locals.append(self.gpa, l);
            if (self.r.uintLessThan(u8, 6) == 0) try self.pool.add(self.gpa, addr, .ptr);
            if (self.r.uintLessThan(u8, 4) != 0) try self.assign(l);
        }
    }

    fn assign(self: *Gen, l: Local) !void {
        const flags: op_mod.MemFlags = .{ .align_log2 = @intCast(std.math.log2_int(u8, l.memory.bytes())) };
        const v = try self.operand(l.ty);
        if (l.memory == l.ty) try self.b.store(v, l.addr, flags) else try self.b.storeNarrow(v, l.addr, l.memory, flags);
    }

    fn local(self: *Gen) !void {
        const l = self.pick(Local, self.locals.items);
        if (self.r.boolean()) return self.assign(l);
        const flags: op_mod.MemFlags = .{ .align_log2 = @intCast(std.math.log2_int(u8, l.memory.bytes())), .sign = l.sign and l.memory != l.ty };
        const v = if (l.memory == l.ty) try self.b.load(l.ty, l.addr, flags) else try self.b.loadNarrow(l.ty, l.memory, l.addr, flags);
        try self.pool.add(self.gpa, v, l.ty);
    }

    fn pick(self: *Gen, comptime T: type, items: []const T) T {
        return items[self.r.uintLessThan(usize, items.len)];
    }

    fn scalar(self: *Gen) Type {
        return self.pick(Type, &scalar_types);
    }

    fn valueType(self: *Gen) Type {
        return self.pick(Type, scalar_types[1..]);
    }

    fn vectorOf(self: *Gen, e: Type) Type {
        return Type.vector(e, self.lanes);
    }

    fn blockType(self: *Gen) Type {
        if (self.r.uintLessThan(u8, 4) == 0) return self.vectorOf(self.pick(Type, &elements));
        return self.valueType();
    }

    fn constant(self: *Gen, t: Type) !Value {
        if (t.isVector()) {
            var v = try self.b.splat(t, try self.constant(t.element()));
            for (0..t.lanes()) |k| {
                if (self.r.boolean()) v = try self.b.insert(v, try self.constant(t.element()), @intCast(k));
            }
            return v;
        }
        return switch (t) {
            .f32, .f64 => self.b.fconst(t, @as(f64, @floatFromInt(self.r.intRangeAtMost(i32, -100, 100))) / 4.0),
            .ptr => blk: {
                const s = self.pick(SymbolId, self.data.items);
                break :blk self.b.symbolAddr(s);
            },
            else => self.b.iconstBits(t, self.r.int(u64) & t.mask()),
        };
    }

    fn operand(self: *Gen, t: Type) !Value {
        var found: [64]Value = undefined;
        var n: usize = 0;
        if (t.isScalar() and t != .ptr and (self.vectors or self.r.uintLessThan(u8, 3) == 0)) {
            for (self.pool.types.items, self.pool.values.items) |pt, v| {
                if (pt.isVector() and pt.element() == t and n < found.len) {
                    found[n] = v;
                    n += 1;
                }
            }
            if (n != 0) {
                const from = if (self.r.boolean()) found[n - 1] else found[self.r.uintLessThan(usize, n)];
                const v = try self.b.extract(from, self.r.uintLessThan(u8, self.b.typeOf(from).?.lanes()));
                try self.pool.add(self.gpa, v, t);
                return v;
            }
        }
        for (self.pool.types.items, self.pool.values.items) |pt, v| {
            if (pt == t and n < found.len) {
                found[n] = v;
                n += 1;
            }
        }
        if (n == 0 or self.r.uintLessThan(u8, 8) == 0) {
            const v = try self.constant(t);
            try self.pool.add(self.gpa, v, t);
            return v;
        }
        return found[self.r.uintLessThan(usize, n)];
    }

    fn define(self: *Gen, v: Value, t: Type) !void {
        if (t.isValue()) try self.pool.add(self.gpa, v, t);
        if (self.facts.uintLessThan(u8, 6) != 0) return;
        const lo = self.facts.uintAtMost(u64, 64);
        const hi = lo + self.facts.uintAtMost(u64, 64);
        if (t.isInt() and hi <= t.mask()) return self.b.fact(v, .range(lo, hi));
        if (t != .ptr) return;
        const params = self.m.sig(self.b.sig).params;
        var with_extent: u32 = none;
        for (params, 0..) |p, k| {
            if (p.extent != 0) with_extent = @intCast(k);
        }
        const x: fact.Fact = switch (self.facts.uintLessThan(u8, 3)) {
            0 => if (self.b.slots.items.len != 0) .mem(.slot, self.facts.uintLessThan(u32, @intCast(self.b.slots.items.len)), lo, hi) else return,
            1 => .mem(.data, self.data.items[0], lo, hi),
            else => if (with_extent != none) .mem(.param, with_extent, lo, hi) else return,
        };
        try self.b.fact(v, x);
    }

    fn signature(self: *Gen, max_params: u32, max_results: u32) !module_mod.SigId {
        var params: [6]module_mod.Param = undefined;
        var results: [3]module_mod.Param = undefined;
        const np = self.r.uintAtMost(u32, max_params);
        const nr = self.r.uintAtMost(u32, max_results);
        for (params[0..np]) |*p| p.* = .scalar(self.valueType());
        for (results[0..nr]) |*p| p.* = .scalar(self.valueType());
        if (np != 0 and self.r.uintLessThan(u8, 4) == 0) {
            const l = try self.m.layout(16, 3, &.{ .{ .offset = 0, .ty = .i64 }, .{ .offset = 8, .ty = .f64 } });
            params[0] = .memory(l);
        }
        if (np != 0 and params[np - 1].ty.isInt() and params[np - 1].layout == none and self.r.boolean()) params[np - 1].ext = .sign;
        for (params[0..np]) |*p| {
            if (p.ty == .ptr and p.layout == none and self.facts.boolean()) p.extent = self.facts.intRangeAtMost(u32, 1, 256);
        }
        const conv = self.r.uintLessThan(u32, @intCast(self.m.conventions.items.len));
        return self.m.signature(.{ .params = params[0..np], .results = results[0..nr], .conv = conv });
    }

    fn convert(self: *Gen, lanewise: bool) !void {
        const ops = [_]Op{ .zext, .sext, .trunc, .fpromote, .fdemote, .sitofp, .uitofp, .fptosi, .fptoui, .fptosi_sat, .fptoui_sat, .bitcast, .ptr_to_int, .int_to_ptr };
        const o = self.pick(Op, if (lanewise) ops[0 .. ops.len - 2] else &ops);
        var from: Type = undefined;
        var to: Type = undefined;
        switch (o) {
            .zext, .sext => {
                const k = self.r.uintLessThan(usize, 4);
                to = wide[k];
                from = if (k == 0) .i1 else ([_]Type{ .i1, .i8, .i16, .i32 })[self.r.uintAtMost(usize, k)];
            },
            .trunc => {
                const k = 1 + self.r.uintLessThan(usize, 3);
                from = wide[k];
                to = ([_]Type{ .i1, .i8, .i16, .i32 })[self.r.uintAtMost(usize, k)];
            },
            .fpromote => {
                from = .f32;
                to = .f64;
            },
            .fdemote => {
                from = .f64;
                to = .f32;
            },
            .sitofp, .uitofp => {
                from = self.pick(Type, &wide);
                to = self.pick(Type, &floats);
            },
            .fptosi, .fptoui, .fptosi_sat, .fptoui_sat => {
                from = self.pick(Type, &floats);
                to = self.pick(Type, &wide);
            },
            .bitcast => {
                if (self.r.boolean()) {
                    from = .i32;
                    to = .f32;
                } else {
                    from = .f64;
                    to = .i64;
                }
            },
            .ptr_to_int => {
                from = .ptr;
                to = .i64;
            },
            else => {
                from = .i64;
                to = .ptr;
            },
        }
        if (lanewise) {
            from = self.vectorOf(from);
            to = self.vectorOf(to);
        }
        const x = try self.operand(from);
        const v = if (op_mod.guardable(o) and self.r.uintLessThan(u8, 4) == 0) try self.b.guardedConvert(o, to, x) else try self.b.convert(o, to, x);
        try self.define(v, to);
    }

    fn memFlags(self: *Gen, t: Type, atomic: []const op_mod.Ordering) op_mod.MemFlags {
        if (self.r.uintLessThan(u8, 4) == 0) {
            return .{ .align_log2 = @intCast(std.math.log2_int(u8, t.bytes())), .ordering = self.pick(op_mod.Ordering, atomic) };
        }
        return .{ .align_log2 = @intCast(self.r.uintAtMost(u8, 4)), .@"volatile" = self.r.uintLessThan(u8, 8) == 0 };
    }

    fn call(self: *Gen) !void {
        const callee = self.pick(SymbolId, self.callees.items);
        const sig = self.m.sig(self.m.symbols.items[callee].sig);
        var args: [8]Value = undefined;
        var extra_args: usize = 0;
        if (sig.variadic()) extra_args = self.r.uintAtMost(usize, 2);
        for (sig.params, 0..) |p, k| args[k] = try self.operand(p.ty);
        for (0..extra_args) |k| args[sig.params.len + k] = try self.operand(self.valueType());
        const all = args[0 .. sig.params.len + extra_args];
        const c = if (self.r.uintLessThan(u8, 3) == 0 and !sig.variadic()) blk: {
            const target = try self.b.symbolAddr(callee);
            break :blk try self.b.callIndirect(self.m.symbols.items[callee].sig, target, all);
        } else try self.b.call(callee, all);
        switch (sig.results.len) {
            0 => {},
            1 => try self.define(c, sig.results[0].ty),
            else => for (sig.results, 0..) |res, k| try self.define(self.b.result(c, @intCast(k)), res.ty),
        }
    }

    fn instruction(self: *Gen) !void {
        const b = self.b;
        if (self.locals.items.len != 0 and self.r.uintLessThan(u8, 3) == 0) return self.local();
        switch (self.r.uintLessThan(u8, 26)) {
            0, 1, 2 => {
                const ops = [_]Op{ .add, .sub, .mul, .udiv, .sdiv, .urem, .srem, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .rotl, .rotr, .umulh, .smulh, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax };
                const o = self.pick(Op, &ops);
                const bitwise = o == .@"and" or o == .@"or" or o == .xor;
                const t = if (bitwise and self.r.uintLessThan(u8, 4) == 0) .i1 else self.pick(Type, &wide);
                const x = try self.operand(t);
                const y = try self.operand(t);
                const v = if (op_mod.guardable(o) and self.r.uintLessThan(u8, 4) == 0) try b.guardedBinary(o, x, y) else try b.binary(o, x, y);
                try self.define(v, t);
            },
            3 => {
                const o = self.pick(Op, &.{ .clz, .ctz, .popcnt, .bswap });
                const t = if (o == .bswap) self.pick(Type, wide[1..]) else self.pick(Type, &wide);
                try self.define(try b.unary(o, try self.operand(t)), t);
            },
            4 => {
                const o = self.pick(Op, &.{ .uaddo, .saddo, .usubo, .ssubo, .umulo, .smulo });
                const t = self.pick(Type, &wide);
                try self.define(try b.binary(o, try self.operand(t), try self.operand(t)), .i1);
            },
            5 => {
                const t = self.pick(Type, &.{ .i1, .i8, .i16, .i32, .i64, .ptr });
                const c: op_mod.IntCond = @fromBackingInt(@intCast(self.r.uintLessThan(u8, 10)));
                try self.define(try b.icmp(c, try self.operand(t), try self.operand(t)), .i1);
            },
            6 => {
                const t = self.pick(Type, &floats);
                const c: op_mod.FloatCond = @fromBackingInt(@intCast(self.r.uintLessThan(u8, 14)));
                try self.define(try b.fcmp(c, try self.operand(t), try self.operand(t)), .i1);
            },
            7 => {
                const t = self.valueType();
                try self.define(try b.select(try self.operand(.i1), try self.operand(t), try self.operand(t)), t);
            },
            8 => try self.convert(false),
            9 => {
                const t = self.pick(Type, &floats);
                const o = self.pick(Op, &.{ .fadd, .fsub, .fmul, .fdiv, .fmin, .fmax, .fcopysign, .fneg, .fabs, .fsqrt, .ffloor, .fceil, .ftrunc, .fnearest, .fma });
                const v = switch (o.shape()) {
                    .binary => try b.binary(o, try self.operand(t), try self.operand(t)),
                    .unary => try b.unary(o, try self.operand(t)),
                    else => try b.fma(try self.operand(t), try self.operand(t), try self.operand(t)),
                };
                try self.define(v, t);
            },
            10 => {
                const s = try b.slot(self.r.intRangeAtMost(u32, 1, 64), @intCast(self.r.uintAtMost(u8, 6)));
                try self.define(try b.slotAddr(s), .ptr);
            },
            11 => try self.define(try b.ptrAdd(try self.operand(.ptr), try self.operand(.i64)), .ptr),
            12 => {
                const t = self.valueType();
                if (t.isWideInt() and t != .i8 and self.r.uintLessThan(u8, 3) == 0) {
                    const memory = self.pick(Type, narrower(t));
                    var flags = self.memFlags(memory, &.{ .relaxed, .acquire, .seq_cst });
                    flags.sign = self.r.boolean();
                    try self.define(try b.loadNarrow(t, memory, try self.operand(.ptr), flags), t);
                } else try self.define(try b.load(t, try self.operand(.ptr), self.memFlags(t, &.{ .relaxed, .acquire, .seq_cst })), t);
            },
            13 => {
                const t = self.valueType();
                if (t.isWideInt() and t != .i8 and self.r.uintLessThan(u8, 3) == 0) {
                    const memory = self.pick(Type, narrower(t));
                    try b.storeNarrow(try self.operand(t), try self.operand(.ptr), memory, self.memFlags(memory, &.{ .relaxed, .release, .seq_cst }));
                } else try b.store(try self.operand(t), try self.operand(.ptr), self.memFlags(t, &.{ .relaxed, .release, .seq_cst }));
            },
            14 => {
                const t = self.pick(Type, &wide);
                const rmw: op_mod.Rmw = @fromBackingInt(@intCast(self.r.uintAtMost(u4, 10)));
                const ord = self.pick(op_mod.Ordering, &.{ .relaxed, .acquire, .release, .acq_rel, .seq_cst });
                try self.define(try b.atomicRmw(rmw, ord, try self.operand(.ptr), try self.operand(t)), t);
            },
            15 => {
                const t = self.pick(Type, &.{ .i8, .i16, .i32, .i64, .ptr });
                const s = self.pick(op_mod.Ordering, &.{ .relaxed, .acquire, .release, .acq_rel, .seq_cst });
                const f = self.pick(op_mod.Ordering, &.{ .relaxed, .acquire, .seq_cst });
                try self.define(try b.cmpxchg(try self.operand(.ptr), try self.operand(t), try self.operand(t), s, f), t);
            },
            16 => if (self.r.boolean())
                try b.fence(self.pick(op_mod.Ordering, &.{ .acquire, .release, .acq_rel, .seq_cst }))
            else
                try b.prefetch(try self.operand(.ptr), @bitCast(@as(u8, self.r.uintLessThan(u8, 16)))),
            17 => {
                if (self.r.boolean()) {
                    try b.memCopy(try self.operand(.ptr), try self.operand(.ptr), try self.operand(.i64), @intCast(self.r.uintAtMost(u8, 3)));
                } else try b.memSet(try self.operand(.ptr), try self.operand(.i8), try self.operand(.i64), @intCast(self.r.uintAtMost(u8, 3)));
            },
            18, 19 => try self.call(),
            20 => try self.define(try b.tlsAddr(self.tls), .ptr),
            22, 23, 24 => try self.vectorInstruction(),
            else => try self.define(try b.intrinsic(self.intrinsics[self.r.uintLessThan(u8, 2)], &.{ try self.operand(.i64), try self.operand(.i64) }), .i64),
        }
    }

    fn vectorInstruction(self: *Gen) !void {
        const b = self.b;
        switch (self.r.uintLessThan(u8, 14)) {
            0 => {
                const t = self.vectorOf(self.pick(Type, &elements));
                try self.define(try b.splat(t, try self.operand(t.element())), t);
            },
            1, 2 => {
                const t = self.vectorOf(self.pick(Type, &elements));
                try self.define(try b.extract(try self.operand(t), self.r.uintLessThan(u8, self.lanes)), t.element());
            },
            3 => {
                const t = self.vectorOf(self.pick(Type, &elements));
                try self.define(try b.insert(try self.operand(t), try self.operand(t.element()), self.r.uintLessThan(u8, self.lanes)), t);
            },
            4 => {
                const ops = [_]Op{ .add, .sub, .mul, .udiv, .sdiv, .urem, .srem, .@"and", .@"or", .xor, .shl, .lshr, .ashr, .rotl, .rotr, .umulh, .smulh, .uadd_sat, .sadd_sat, .usub_sat, .ssub_sat, .smin, .smax, .umin, .umax, .clz, .ctz, .popcnt, .bswap };
                const o = self.pick(Op, &ops);
                const t = self.vectorOf(if (o == .bswap) self.pick(Type, wide[1..]) else self.pick(Type, &wide));
                const v = if (o.shape() == .unary) try b.unary(o, try self.operand(t)) else if (op_mod.guardable(o) and self.r.uintLessThan(u8, 4) == 0) try b.guardedBinary(o, try self.operand(t), try self.operand(t)) else try b.binary(o, try self.operand(t), try self.operand(t));
                try self.define(v, t);
            },
            5 => {
                const t = self.vectorOf(self.pick(Type, &floats));
                const o = self.pick(Op, &.{ .fadd, .fsub, .fmul, .fdiv, .fmin, .fmax, .fcopysign, .fneg, .fabs, .fsqrt, .ffloor, .fceil, .ftrunc, .fnearest, .fma });
                const v = switch (o.shape()) {
                    .binary => try b.binary(o, try self.operand(t), try self.operand(t)),
                    .unary => try b.unary(o, try self.operand(t)),
                    else => try b.fma(try self.operand(t), try self.operand(t), try self.operand(t)),
                };
                try self.define(v, t);
            },
            6 => {
                const t = self.vectorOf(self.pick(Type, &.{ .i1, .i8, .i16, .i32, .i64 }));
                const c: op_mod.IntCond = @fromBackingInt(@intCast(self.r.uintLessThan(u8, 10)));
                try self.define(try b.icmp(c, try self.operand(t), try self.operand(t)), t.withElement(.i1));
            },
            7 => {
                const t = self.vectorOf(self.pick(Type, &floats));
                const c: op_mod.FloatCond = @fromBackingInt(@intCast(self.r.uintLessThan(u8, 14)));
                try self.define(try b.fcmp(c, try self.operand(t), try self.operand(t)), t.withElement(.i1));
            },
            8 => {
                const t = self.vectorOf(self.pick(Type, &elements));
                const c = if (self.r.boolean()) try self.operand(.i1) else try self.operand(t.withElement(.i1));
                try self.define(try b.select(c, try self.operand(t), try self.operand(t)), t);
            },
            9 => try self.convert(true),
            10 => {
                const t = self.vectorOf(self.pick(Type, elements[1..]));
                var flags: op_mod.MemFlags = .{ .align_log2 = @intCast(self.r.uintAtMost(u8, 4)), .@"volatile" = self.r.uintLessThan(u8, 8) == 0 };
                if (t.element().isWideInt() and t.element() != .i8 and self.r.uintLessThan(u8, 3) == 0) {
                    flags.sign = self.r.boolean();
                    const memory = t.withElement(self.pick(Type, narrower(t.element())));
                    try self.define(try b.loadNarrow(t, memory, try self.operand(.ptr), flags), t);
                } else try self.define(try b.load(t, try self.operand(.ptr), flags), t);
            },
            11 => {
                const t = self.vectorOf(self.pick(Type, elements[1..]));
                const flags: op_mod.MemFlags = .{ .align_log2 = @intCast(self.r.uintAtMost(u8, 4)), .@"volatile" = self.r.uintLessThan(u8, 8) == 0 };
                if (t.element().isWideInt() and t.element() != .i8 and self.r.uintLessThan(u8, 3) == 0) {
                    const memory = t.withElement(self.pick(Type, narrower(t.element())));
                    try b.storeNarrow(try self.operand(t), try self.operand(.ptr), memory, flags);
                } else try b.store(try self.operand(t), try self.operand(.ptr), flags);
            },
            12 => {
                const e = self.pick(Type, &elements);
                const src_t = self.vectorOf(e);
                const lhs = try self.operand(src_t);
                const single = self.r.boolean();
                const rhs = if (single) lhs else try self.operand(src_t);
                const alt_lanes = [_]u8{ 2, 4, 8 };
                const cand = self.pick(u8, &alt_lanes);
                const dst_t = if (self.r.uintLessThan(u8, 4) == 0 and Type.admitsVector(e, cand)) Type.vector(e, cand) else src_t;
                var mask: [op_mod.max_lanes]u8 = undefined;
                const limit: u8 = if (single) src_t.lanes() else src_t.lanes() * 2;
                for (0..dst_t.lanes()) |k| mask[k] = self.r.uintLessThan(u8, limit);
                try self.define(try b.shuffle(dst_t, lhs, rhs, mask[0..dst_t.lanes()]), dst_t);
            },
            else => {
                const e = self.pick(Type, &elements);
                const t = self.vectorOf(e);
                const kind: op_mod.ReduceKind = if (e == .i1)
                    self.pick(op_mod.ReduceKind, &.{ .@"and", .@"or", .xor })
                else if (e.isFloat())
                    self.pick(op_mod.ReduceKind, &.{ .add, .mul, .fmin, .fmax })
                else
                    self.pick(op_mod.ReduceKind, &.{ .add, .mul, .smin, .smax, .umin, .umax, .@"and", .@"or", .xor });
                try self.define(try b.reduce(kind, try self.operand(t)), e);
            },
        }
    }

    fn edgeArgs(self: *Gen, target: function_mod.BlockId, types: []const []const Type, out: []Value) ![]const Value {
        const ts = types[target];
        for (ts, 0..) |t, k| out[k] = try self.operand(t);
        return out[0..ts.len];
    }

    fn terminator(self: *Gen, n: u32, types: []const []const Type, self_symbol: SymbolId) !void {
        const b = self.b;
        var a1: [4]Value = undefined;
        var a2: [4]Value = undefined;
        const choice = if (self.vectors) 6 else if (n > 1) self.r.uintLessThan(u8, 10) else 6 + self.r.uintLessThan(u8, 4);
        switch (choice) {
            0, 1, 2 => {
                const t = 1 + self.r.uintLessThan(u32, n - 1);
                try b.br(.{ .block = t, .args = try self.edgeArgs(t, types, &a1) });
            },
            3, 4 => {
                const t = 1 + self.r.uintLessThan(u32, n - 1);
                const e = 1 + self.r.uintLessThan(u32, n - 1);
                const c = try self.operand(.i1);
                try b.condBr(c, .{ .block = t, .args = try self.edgeArgs(t, types, &a1) }, .{ .block = e, .args = try self.edgeArgs(e, types, &a2) });
            },
            5 => {
                const ty = self.pick(Type, &wide);
                const x = try self.operand(ty);
                var storage: [3][4]Value = undefined;
                var cases: [3]builder_mod.Case = undefined;
                const count = self.r.uintAtMost(usize, 3);
                for (cases[0..count], 0..) |*c, k| {
                    const t = 1 + self.r.uintLessThan(u32, n - 1);
                    c.* = .{ .value = (@as(u64, k) * 7 + 1) & ty.mask(), .target = .{ .block = t, .args = try self.edgeArgs(t, types, &storage[k]) } };
                }
                const d = 1 + self.r.uintLessThan(u32, n - 1);
                const used = if (ty == .i8) @min(count, 3) else count;
                try b.switch_(x, .{ .block = d, .args = try self.edgeArgs(d, types, &a1) }, cases[0..used]);
            },
            6, 7 => {
                var vs: [3]Value = undefined;
                for (self.results, 0..) |res, k| vs[k] = try self.operand(res.ty);
                try b.ret(vs[0..self.results.len]);
            },
            8 => {
                const sig = self.m.sig(self.m.symbols.items[self_symbol].sig);
                var vs: [8]Value = undefined;
                for (sig.params, 0..) |p, k| vs[k] = try self.operand(p.ty);
                if (self.r.boolean()) {
                    try b.tailCall(self_symbol, vs[0..sig.params.len]);
                } else {
                    const target = try b.symbolAddr(self_symbol);
                    try b.tailCallIndirect(self.m.symbols.items[self_symbol].sig, target, vs[0..sig.params.len]);
                }
            },
            else => if (self.r.boolean()) try b.trap(self.r.uintLessThan(u32, 16)) else try b.unreachable_(),
        }
    }

    fn function(self: *Gen, options: Options, index: u32) !void {
        var name_buffer: [32]u8 = undefined;
        const sig = try self.signature(4, 2);
        const name = std.fmt.bufPrint(&name_buffer, "f{d}", .{index}) catch unreachable;
        const linkage: module_mod.Linkage = if (self.r.boolean()) .@"export" else .local;
        const symbol = try self.m.function(name, sig, linkage);
        self.results = self.m.sig(sig).results;
        self.lanes = self.pick(u8, options.lane_counts);
        const n = if (options.vectors) 1 else 1 + self.r.uintLessThan(u32, options.max_blocks);
        var type_storage: [16][3]Type = undefined;
        var types: [16][]const Type = undefined;
        for (0..n) |k| {
            const count = if (k == 0) 0 else self.r.uintAtMost(usize, 3);
            for (type_storage[k][0..count]) |*t| t.* = self.blockType();
            types[k] = type_storage[k][0..count];
        }
        const b = self.b;
        b.begin(self.m, sig);
        for (0..n) |_| _ = try b.block();
        self.pool.truncate(0);
        var entry_len: usize = 0;
        for (0..n) |k| {
            const id: u32 = @intCast(k);
            try b.start(id);
            if (self.r.uintLessThan(u8, 6) == 0 and k != 0) b.markCold(id);
            self.pool.truncate(entry_len);
            if (k == 0) {
                for (self.m.sig(sig).params) |p| try self.define(try b.param(p.ty), p.ty);
                try self.declare(options.locals);
            } else {
                for (types[k]) |t| try self.define(try b.param(t), t);
            }
            const count = self.r.uintAtMost(u32, options.max_insts);
            for (0..count) |_| {
                if (!options.vectors) {
                    try self.instruction();
                } else if (self.locals.items.len != 0 and self.r.uintLessThan(u8, 3) == 0) {
                    try self.local();
                } else try self.vectorInstruction();
            }
            try self.terminator(n, types[0..n], symbol);
            if (k == 0) entry_len = self.pool.values.items.len;
        }
        try self.m.define(symbol, try b.finish());
        if (options.chained) try self.callees.append(self.gpa, symbol);
    }
};

fn narrower(t: Type) []const Type {
    const all = [_]Type{ .i8, .i16, .i32 };
    return switch (t) {
        .i16 => all[0..1],
        .i32 => all[0..2],
        else => all[0..3],
    };
}

pub fn module(gpa: Allocator, m: *Module, seed: u64, options: Options) !void {
    var prng = std.Random.DefaultPrng.init(seed);
    var b = Builder.init(gpa);
    defer b.deinit();
    var fact_prng = std.Random.DefaultPrng.init(seed ^ 0x66616374);
    var g: Gen = .{ .gpa = gpa, .m = m, .r = prng.random(), .facts = fact_prng.random(), .b = &b, .vectors = options.vectors };
    defer g.pool.deinit(gpa);
    defer g.callees.deinit(gpa);
    defer g.data.deinit(gpa);
    defer g.locals.deinit(gpa);
    var name_buffer: [32]u8 = undefined;
    _ = try m.convention(std.fmt.bufPrint(&name_buffer, "conv{d}", .{seed % 97}) catch unreachable);
    g.intrinsics = .{
        try m.intrinsic(.{ .name = "test.mix", .operands = &.{ .i64, .i64 }, .result = .i64, .effect = .pure }),
        try m.intrinsic(.{ .name = "test.sys", .operands = &.{ .i64, .i64 }, .result = .i64, .effect = .writes }),
    };
    for (0..3) |k| {
        const sig = try g.signature(3, 3);
        const name = std.fmt.bufPrint(&name_buffer, "ext{d}", .{k}) catch unreachable;
        try g.callees.append(gpa, if (k == 2) try m.absolute(name, sig) else try m.function(name, sig, .import));
    }
    const printf = try m.signature(.{ .params = &.{.scalar(.ptr)}, .results = &.{.scalar(.i32)}, .conv = module_mod.conv_c, .fixed = 1 });
    try g.callees.append(gpa, try m.function("printf", printf, .import));
    g.tls = try m.importData("errno", .tls);
    try g.data.append(gpa, try m.dataObject("table", .data, .local, .{ .size = 32, .align_log2 = 3, .writable = true, .bytes = "abc\x00\xff", .relocs = &.{.{ .offset = 8, .symbol = g.callees.items[0], .addend = -4 }} }));
    try g.data.append(gpa, try m.importData("environ", .data));
    for (0..options.functions) |k| try g.function(options, @intCast(k));
}
