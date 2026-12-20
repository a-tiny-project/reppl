const std = @import("std");
const alloc_arena = @import("alloc_arena");
const choir_load = @import("choir_load");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const discipline_primitives = @import("discipline/primitives.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Op = op_mod.Op;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const none = function_mod.none;

pub const Val = struct {
    bits: u64,
    object: u32 = none,
    undef: u64 = 0,

    pub fn int(t: Type, v: i128) Val {
        const raw: u64 = @truncate(@as(u128, @bitCast(v)));
        return .{ .bits = raw & t.mask() };
    }

    pub fn float(t: Type, v: f64) Val {
        return .{ .bits = if (t == .f32) @as(u32, @bitCast(@as(f32, @floatCast(v)))) else @bitCast(v) };
    }

    pub fn signed(self: Val, t: Type) i64 {
        return function_mod.signExtend(self.bits, t);
    }

    pub fn f64Value(self: Val) f64 {
        return @bitCast(self.bits);
    }

    pub fn f32Value(self: Val) f32 {
        return @bitCast(@as(u32, @truncate(self.bits)));
    }
};

pub const Stop = enum {
    trap,
    divide_by_zero,
    signed_overflow,
    float_to_int,
    unreachable_,
    out_of_object,
    uninitialized_use,
    guard_violated,
    fact_violated,
    misaligned,
    read_only,
    dangling,
    not_a_function,
    signature_mismatch,
    unknown_extern,
    step_limit,
    depth_limit,

    pub fn isTrap(self: Stop) bool {
        return @backingInt(self) <= @backingInt(Stop.unreachable_);
    }
};

pub const Fault = struct {
    stop: Stop,
    function: SymbolId = none,
    inst: u32 = none,
    code: u64 = 0,
};

pub const Outcome = union(enum) {
    returned: []const Val,
    stopped: Fault,

    pub fn stop(self: Outcome) ?Stop {
        return switch (self) {
            .returned => null,
            .stopped => |f| f.stop,
        };
    }
};

pub const ObjectKind = enum { slot, data, code, host, by_value };

pub const Object = struct {
    base: u64,
    size: u64,
    align_log2: u8,
    kind: ObjectKind,
    writable: bool,
    alive: bool = true,
    symbol: SymbolId = none,
    bytes: []u8,
    shadow: []u8,

    fn retire(self: *Object) void {
        self.alive = false;
        self.bytes = &.{};
        self.shadow = &.{};
    }
};

pub const Host = struct {
    context: *anyopaque,
    call: *const fn (context: *anyopaque, ev: *Evaluator, name: []const u8, args: []const Val, results: []Val) error{ OutOfMemory, Refused }!void,
};

pub const Options = struct {
    host: ?Host = null,
    step_limit: u64 = 10_000_000,
    depth_limit: u32 = 256,
    check_facts: bool = false,
};

const Halt = error{ Halt, OutOfMemory };

pub const Builtin = enum { memmove, memset, fma, fmaf };

pub const builtins = std.StaticStringMap(Builtin).initComptime(.{
    .{ "memcpy", .memmove },
    .{ "memmove", .memmove },
    .{ "memset", .memset },
    .{ "fma", .fma },
    .{ "fmaf", .fmaf },
});

const first_base: u64 = 0x10000;
const data_base: u64 = 0x10000000;
const guard: u64 = 64;
const stack_alignment: u64 = 16;

pub const Evaluator = struct {
    gpa: Allocator,
    storage: alloc_arena.Bump,
    m: *const Module,
    options: Options,
    objects: std.ArrayList(Object) = .empty,
    symbol_object: []u32 = &.{},
    next_base: u64 = first_base,
    fault: Fault = .{ .stop = .trap },
    steps: u64 = 0,
    depth: u32 = 0,
    frames: std.ArrayList(*Frame) = .empty,
    shadows: []Shadow = &.{},

    pub fn init(gpa: Allocator, m: *const Module, options: Options) Allocator.Error!Evaluator {
        var ev: Evaluator = .{ .gpa = gpa, .storage = .init(gpa), .m = m, .options = options };
        errdefer ev.deinit();
        const storage = ev.storage.allocator();
        ev.symbol_object = try storage.alloc(u32, m.symbols.items.len);
        ev.shadows = try storage.alloc(Shadow, m.symbols.items.len);
        @memset(ev.shadows, .{ .view = undefined, .lanes = unknown_lanes });
        @memset(ev.symbol_object, none);
        for (m.symbols.items, 0..) |s, k| {
            if (s.kind == .function or s.kind == .absolute) ev.symbol_object[k] = try ev.newObject(storage, 1, 0, .code, false, @intCast(k));
        }
        ev.next_base = @max(ev.next_base, data_base);
        for (m.symbols.items, 0..) |s, k| {
            switch (s.kind) {
                .function, .absolute => {},
                .data, .tls => {
                    if (s.def == none) {
                        ev.symbol_object[k] = try ev.newObject(storage, s.extent, 0, .data, s.extent != 0, @intCast(k));
                        continue;
                    }
                    const d = m.data.items[s.def];
                    const id = try ev.newObject(storage, d.size, d.align_log2, .data, d.writable, @intCast(k));
                    const o = &ev.objects.items[id];
                    @memset(o.bytes, 0);
                    @memcpy(o.bytes[0..d.bytes.len], d.bytes);
                    @memset(o.shadow, 0);
                    ev.symbol_object[k] = id;
                },
            }
        }
        for (m.symbols.items, 0..) |s, k| {
            if ((s.kind != .data and s.kind != .tls) or s.def == none) continue;
            const o = &ev.objects.items[ev.symbol_object[k]];
            for (m.data.items[s.def].relocs) |r| {
                const target = ev.objects.items[ev.symbol_object[r.symbol]].base;
                std.mem.writeInt(u64, o.bytes[r.offset..][0..8], target +% @as(u64, @bitCast(r.addend)), .little);
            }
        }
        return ev;
    }

    pub fn deinit(self: *Evaluator) void {
        self.objects.deinit(self.gpa);
        for (self.frames.items) |active| active.scratch.deinit();
        self.storage.deinit();
        self.* = undefined;
    }

    fn newObject(self: *Evaluator, storage: Allocator, size: u64, align_log2: u8, kind: ObjectKind, writable: bool, symbol: SymbolId) Allocator.Error!u32 {
        const alignment = @max(@as(u64, 1) << @intCast(align_log2), stack_alignment);
        const start = std.mem.alignForward(u64, self.next_base, if (kind == .slot) stack_alignment else alignment);
        const base = std.mem.alignForward(u64, start, alignment);
        const pad = if (kind == .slot and alignment > stack_alignment) alignment - 1 else 0;
        const bytes = try storage.alloc(u8, @intCast(size));
        errdefer storage.free(bytes);
        @memset(bytes, 0);
        const shadow = try storage.alloc(u8, @intCast(size));
        errdefer storage.free(shadow);
        @memset(shadow, 0xff);
        const id: u32 = @intCast(self.objects.items.len);
        try self.objects.append(self.gpa, .{ .base = base, .size = size, .align_log2 = align_log2, .kind = kind, .writable = writable, .symbol = symbol, .bytes = bytes, .shadow = shadow });
        self.next_base = start + size + pad + guard;
        return id;
    }

    pub fn allocate(self: *Evaluator, size: u64, align_log2: u8) Allocator.Error!Val {
        const id = try self.newObject(self.storage.allocator(), size, align_log2, .host, true, none);
        return .{ .bits = self.objects.items[id].base, .object = id };
    }

    pub fn object(self: *Evaluator, v: Val) ?*Object {
        if (v.object == none) return null;
        return &self.objects.items[v.object];
    }

    pub fn write(self: *Evaluator, at: Val, bytes: []const u8) void {
        const o = &self.objects.items[at.object];
        const off: usize = @intCast(at.bits - o.base);
        @memcpy(o.bytes[off..][0..bytes.len], bytes);
        @memset(o.shadow[off..][0..bytes.len], 0);
    }

    pub fn read(self: *Evaluator, at: Val, len: usize) []const u8 {
        const o = &self.objects.items[at.object];
        const off: usize = @intCast(at.bits - o.base);
        return o.bytes[off..][0..len];
    }

    pub fn objectAt(self: *const Evaluator, address: u64) u32 {
        var lo: usize = 0;
        var hi: usize = self.objects.items.len;
        while (lo < hi) {
            const mid = (lo + hi) / 2;
            if (self.objects.items[mid].base <= address) lo = mid + 1 else hi = mid;
        }
        if (lo == 0) return none;
        const o = self.objects.items[lo - 1];
        const extent = @max(o.size, 1);
        return if (address < o.base + extent) @intCast(lo - 1) else none;
    }

    pub fn call(self: *Evaluator, callee: SymbolId, args: []const Val) Allocator.Error!Outcome {
        if (self.depth == 0) self.steps = 0;
        const sig = self.m.sig(self.m.symbols.items[callee].sig);
        const needed = laneCount(sig.params[0..sig.fixedCount()]);
        if (args.len < needed or (args.len != needed and !sig.variadic())) {
            return .{ .stopped = .{ .stop = .signature_mismatch, .function = callee } };
        }
        const active = try self.frame();
        std.mem.swap(std.ArrayList(Val), &active.results, &active.tail);
        const results = &active.results;
        try results.resize(self.storage.allocator(), laneCount(sig.results));
        self.invoke(callee, args, results.items) catch |err| switch (err) {
            error.Halt => return .{ .stopped = self.fault },
            error.OutOfMemory => return error.OutOfMemory,
        };
        for (results.items) |r| {
            if (r.undef != 0) return .{ .stopped = .{ .stop = .uninitialized_use, .function = callee } };
        }
        return .{ .returned = results.items };
    }

    fn defined(self: *Evaluator, v: Val, function: SymbolId, inst: u32) Halt!Val {
        if (v.undef != 0) return self.halt(.uninitialized_use, function, inst, 0);
        return v;
    }

    fn halt(self: *Evaluator, stop: Stop, function: SymbolId, inst: u32, code: u64) Halt {
        self.fault = .{ .stop = stop, .function = function, .inst = inst, .code = code };
        return error.Halt;
    }

    fn byValue(self: *Evaluator, storage: Allocator, layout: u32, from: Val, function: SymbolId, inst: u32) Halt!Val {
        const l = self.m.layouts.items[layout];
        const id = try self.newObject(storage, l.size, l.align_log2, .by_value, true, none);
        const to: Val = .{ .bits = self.objects.items[id].base, .object = id };
        try self.copy(to, from, l.size, function, inst);
        return to;
    }

    fn canonical(self: *const Evaluator, t: Type, v: Val) Val {
        if (t == .ptr) return .{ .bits = v.bits, .object = if (v.object != none) v.object else self.objectAt(v.bits) };
        return .{ .bits = v.bits & t.mask() };
    }

    fn external(self: *Evaluator, symbol: SymbolId, args: []const Val, out: []Val) Halt!void {
        if (builtins.get(self.m.symbols.items[symbol].name)) |b| return self.builtin(b, symbol, args, out);
        for (args) |a| _ = try self.defined(a, symbol, none);
        const host = self.options.host orelse return self.halt(.unknown_extern, symbol, none, 0);
        const s = self.m.symbols.items[symbol];
        host.call(host.context, self, s.name, args, out) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Refused => return self.halt(.unknown_extern, symbol, none, 0),
        };
        var offset: usize = 0;
        for (self.m.sig(s.sig).results) |r| {
            const end = offset + r.ty.lanes();
            for (out[offset..end]) |*v| v.* = self.canonical(r.ty.element(), v.*);
            offset = end;
        }
    }

    fn builtin(self: *Evaluator, b: Builtin, symbol: SymbolId, args: []const Val, out: []Val) Halt!void {
        const s = self.m.sig(self.m.symbols.items[symbol].sig);
        const want: []const Type = switch (b) {
            .memmove => &.{ .ptr, .ptr, .i64, .ptr },
            .memset => &.{ .ptr, .i32, .i64, .ptr },
            .fma => &.{ .f64, .f64, .f64, .f64 },
            .fmaf => &.{ .f32, .f32, .f32, .f32 },
        };
        if (s.params.len != 3 or s.results.len != 1) return self.halt(.signature_mismatch, symbol, none, 0);
        for (s.params, want[0..3]) |p, t| {
            if (p.ty != t or p.layout != none) return self.halt(.signature_mismatch, symbol, none, 0);
        }
        if (s.results[0].ty != want[3]) return self.halt(.signature_mismatch, symbol, none, 0);
        switch (b) {
            .memmove => {
                _ = try self.defined(args[2], symbol, none);
                try self.copy(args[0], args[1], args[2].bits, symbol, none);
                out[0] = args[0];
            },
            .memset => {
                try self.fill(args[0], args[1], (try self.defined(args[2], symbol, none)).bits, symbol, none);
                out[0] = args[0];
            },
            .fma, .fmaf => {
                var u: u64 = 0;
                for (args) |a| u |= a.undef;
                const t = want[3];
                out[0] = if (t == .f32)
                    .{ .bits = @as(u32, @bitCast(choir_load.builtins.fmaF32(args[0].f32Value(), args[1].f32Value(), args[2].f32Value()))) }
                else
                    .{ .bits = @bitCast(choir_load.builtins.fmaF64(args[0].f64Value(), args[1].f64Value(), args[2].f64Value())) };
                out[0].bits = quiet(t, out[0].bits);
                if (u != 0) out[0].undef = t.mask();
            },
        }
    }

    fn laneCount(list: []const module_mod.Param) usize {
        var total: usize = 0;
        for (list) |p| total += p.ty.lanes();
        return total;
    }

    fn frame(self: *Evaluator) Allocator.Error!*Frame {
        if (self.depth == self.frames.items.len) {
            const storage = self.storage.allocator();
            const created = try storage.create(Frame);
            created.* = .{ .scratch = .init(self.gpa) };
            try self.frames.append(storage, created);
        }
        return self.frames.items[self.depth];
    }

    fn invoke(self: *Evaluator, callee: SymbolId, args: []const Val, out: []Val) Halt!void {
        const limit = self.options.depth_limit;
        if (self.depth > limit or (self.depth == limit and self.m.body(callee) != null)) return self.halt(.depth_limit, callee, none, 0);
        const active = try self.frame();
        self.depth += 1;
        defer self.depth -= 1;
        defer _ = active.scratch.clearRetainingCapacityLimit(64 << 10);
        var current = callee;
        var values = args;
        while (self.m.body(current)) |f| {
            const next = try self.execute(active, current, f, values, out) orelse return;
            _ = active.scratch.reset(.retain_capacity);
            current = next;
            values = active.tail.items;
        }
        return self.external(current, values, out);
    }

    const Frame = struct {
        scratch: alloc_arena.Bump,
        tail: std.ArrayList(Val) = .empty,
        results: std.ArrayList(Val) = .empty,
    };

    fn checkAccess(self: *Evaluator, at: Val, len: u64, align_log2: u8, write_access: bool, function: SymbolId, inst: u32) Halt!*Object {
        if (at.object == none) return self.halt(.out_of_object, function, inst, at.bits);
        const o = &self.objects.items[at.object];
        if (!o.alive) return self.halt(.dangling, function, inst, at.bits);
        if (o.kind == .code or at.bits < o.base or at.bits - o.base > o.size or o.size - (at.bits - o.base) < len) return self.halt(.out_of_object, function, inst, at.bits);
        if (at.bits & ((@as(u64, 1) << @intCast(align_log2)) - 1) != 0) return self.halt(.misaligned, function, inst, at.bits);
        if (write_access and !o.writable) return self.halt(.read_only, function, inst, at.bits);
        return o;
    }

    fn loadBytes(self: *Evaluator, at: Val, memory: Type, t: Type, sign: bool, align_log2: u8, function: SymbolId, inst: u32) Halt!Val {
        const n = memory.bytes();
        const o = try self.checkAccess(at, n, align_log2, false, function, inst);
        const off: usize = @intCast(at.bits - o.base);
        var buffer: [8]u8 = @splat(0);
        @memcpy(buffer[0..n], o.bytes[off..][0..n]);
        var bits = std.mem.readInt(u64, &buffer, .little);
        @memcpy(buffer[0..n], o.shadow[off..][0..n]);
        var undef = std.mem.readInt(u64, &buffer, .little);
        if (sign) {
            bits = @bitCast(function_mod.signExtend(bits, memory));
            undef = @bitCast(function_mod.signExtend(undef, memory));
        }
        if (t == .ptr) return .{ .bits = bits, .object = self.objectAt(bits), .undef = undef };
        return .{ .bits = bits & t.mask(), .undef = undef & t.mask() };
    }

    fn definedLoad(self: *Evaluator, at: Val, t: Type, align_log2: u8, function: SymbolId, inst: u32) Halt!Val {
        const v = try self.loadBytes(at, t, t, false, align_log2, function, inst);
        if (v.undef != 0) return self.halt(.uninitialized_use, function, inst, at.bits);
        return v;
    }

    fn storeBytes(self: *Evaluator, at: Val, memory: Type, v: Val, align_log2: u8, function: SymbolId, inst: u32) Halt!void {
        const n = memory.bytes();
        const o = try self.checkAccess(at, n, align_log2, true, function, inst);
        const off: usize = @intCast(at.bits - o.base);
        var buffer: [8]u8 = undefined;
        std.mem.writeInt(u64, &buffer, v.bits, .little);
        @memcpy(o.bytes[off..][0..n], buffer[0..n]);
        std.mem.writeInt(u64, &buffer, v.undef, .little);
        @memcpy(o.shadow[off..][0..n], buffer[0..n]);
    }

    fn fill(self: *Evaluator, to: Val, byte: Val, len: u64, function: SymbolId, inst: u32) Halt!void {
        if (len == 0) return;
        const o = try self.checkAccess(try self.defined(to, function, inst), len, 0, true, function, inst);
        const off: usize = @intCast(to.bits - o.base);
        @memset(o.bytes[off..][0..@intCast(len)], @truncate(byte.bits));
        @memset(o.shadow[off..][0..@intCast(len)], @truncate(byte.undef));
    }

    fn copy(self: *Evaluator, to: Val, from: Val, len: u64, function: SymbolId, inst: u32) Halt!void {
        if (len == 0) return;
        const src = try self.checkAccess(try self.defined(from, function, inst), len, 0, false, function, inst);
        const dst = try self.checkAccess(try self.defined(to, function, inst), len, 0, true, function, inst);
        const s_off: usize = @intCast(from.bits - src.base);
        const d_off: usize = @intCast(to.bits - dst.base);
        const n: usize = @intCast(len);
        move(dst.bytes[d_off..][0..n], src.bytes[s_off..][0..n]);
        move(dst.shadow[d_off..][0..n], src.shadow[s_off..][0..n]);
    }

    fn holds(self: *const Evaluator, f: *const Function, v: u32, x: Val, slot_base: u32, entry: []const Val) bool {
        const stated = f.fact(v) orelse return true;
        if (x.undef != 0) return true;
        const bits = x.bits & f.ty(v).mask();
        const base: u64 = switch (stated.kind) {
            .range => 0,
            .mem => switch (stated.object) {
                .slot => self.objects.items[slot_base + stated.id].base,
                .data => self.objects.items[self.symbol_object[stated.id]].base,
                .param => if (entry[stated.id].undef != 0) return true else entry[stated.id].bits,
            },
        };
        const offset = bits -% base;
        return offset >= stated.lo and offset <= stated.hi;
    }

    fn execute(self: *Evaluator, active: *Frame, symbol: SymbolId, f: *const Function, args: []const Val, out: []Val) Halt!?SymbolId {
        const scratch = active.scratch.allocator();
        const m = self.m;
        const sig = m.sig(f.sig);
        const vals = try scratch.alloc(Val, f.instCount());
        const slot_base: u32 = @intCast(self.objects.items.len);
        var frame_end: ?usize = null;
        defer for (self.objects.items[slot_base .. frame_end orelse self.objects.items.len]) |*o| o.retire();
        for (f.slots) |s| _ = try self.newObject(scratch, s.size, s.align_log2, .slot, true, none);
        const shadow = try self.shadowOf(symbol, f);
        var lanes: Lanes = .{};
        if (shadow) |sh| try lanes.init(scratch, sh.lanes, f.instCount());
        var incoming: std.ArrayList(Val) = .empty;
        var offset: usize = 0;
        for (sig.params) |p| {
            const n = p.ty.lanes();
            if (offset + n > args.len) return self.halt(.signature_mismatch, symbol, none, 0);
            const arg = args[offset];
            try incoming.append(scratch, if (p.layout != none) try self.byValue(scratch, p.layout, arg, symbol, none) else arg);
            for (lanes.incoming, 1..) |*plane, k| try plane.append(scratch, if (k < n) args[offset + k] else .{ .bits = 0 });
            offset += n;
        }
        frame_end = self.objects.items.len;
        const entry = if (self.options.check_facts and f.facts.len != 0) try scratch.dupe(Val, incoming.items) else &.{};
        var call_args: std.ArrayList(Val) = .empty;
        var returned: std.ArrayList(Val) = .empty;
        var blk: u32 = 0;
        while (true) {
            const b = f.blocks[blk];
            var i = b.first;
            while (i < b.end()) : (i += 1) {
                if (self.options.check_facts and i != b.first and f.facts.len != 0) {
                    if (!self.holds(f, i - 1, vals[i - 1], slot_base, entry)) return self.halt(.fact_violated, symbol, i - 1, vals[i - 1].bits);
                }
                self.steps += 1;
                if (self.steps > self.options.step_limit) return self.halt(.step_limit, symbol, i, 0);
                const o = f.op(i);
                if (!o.isCore()) {
                    if (discipline_primitives.classifyOp(m, o)) |kind| {
                        if (kind == .acquire) vals[i] = vals[f.operand(i, 3)];
                        continue;
                    }
                    const host = self.options.host orelse return self.halt(.unknown_extern, symbol, i, 0);
                    try lanes.collect(scratch, &call_args, f, vals, f.operandList(i));
                    for (call_args.items) |v| _ = try self.defined(v, symbol, i);
                    const t = f.ty(i);
                    try returned.resize(scratch, if (t == .none) 0 else t.lanes());
                    host.call(host.context, self, m.opName(o), call_args.items, returned.items) catch |err| switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        error.Refused => return self.halt(.unknown_extern, symbol, i, 0),
                    };
                    for (returned.items) |*v| v.* = self.canonical(t.element(), v.*);
                    if (t != .none) lanes.scatter(vals, i, returned.items);
                    continue;
                }
                switch (o) {
                    .param => {
                        vals[i] = incoming.items[f.a(i)];
                        if (shadow != null and f.ty(i).isVector()) {
                            for (lanes.planes, lanes.incoming) |plane, from| plane[i] = from.items[f.a(i)];
                        }
                    },
                    .br, .cond_br, .@"switch" => {
                        const edge = switch (o) {
                            .br => f.succ(i, 0),
                            .cond_br => f.succ(i, if ((try self.defined(vals[f.a(i)], symbol, i)).bits != 0) 0 else 1),
                            else => blk2: {
                                const x = (try self.defined(vals[f.a(i)], symbol, i)).bits;
                                var k: u32 = 0;
                                while (k + 1 < f.succCount(i)) : (k += 1) {
                                    if (f.caseValue(i, k) == x) break :blk2 f.succ(i, k + 1);
                                }
                                break :blk2 f.succ(i, 0);
                            },
                        };
                        incoming.clearRetainingCapacity();
                        for (edge.args) |v| try incoming.append(scratch, vals[v]);
                        if (shadow != null) {
                            for (lanes.planes, lanes.incoming) |plane, *to| {
                                to.clearRetainingCapacity();
                                for (edge.args) |v| try to.append(scratch, plane[v]);
                            }
                        }
                        blk = edge.block;
                        break;
                    },
                    .ret => {
                        var result = out;
                        for (f.operandList(i), sig.results) |v, r| {
                            const n = r.ty.lanes();
                            lanes.gather(vals, v, result[0..n]);
                            if (r.layout != none) result[0] = try self.byValue(self.storage.allocator(), r.layout, vals[v], symbol, i);
                            result = result[n..];
                        }
                        return null;
                    },
                    .trap => {
                        const stop: Stop = switch (@as(op_mod.TrapCode, @fromBackingInt(@intCast(f.a(i))))) {
                            .divide_by_zero => .divide_by_zero,
                            .signed_overflow => .signed_overflow,
                            .float_to_int => .float_to_int,
                            _ => .trap,
                        };
                        return self.halt(stop, symbol, i, f.a(i));
                    },
                    .@"unreachable" => return self.halt(.unreachable_, symbol, i, 0),
                    .call, .call_indirect, .tail_call, .tail_call_indirect => {
                        const callee = try self.resolveCallee(f, symbol, i, vals);
                        const is_tail = o.isTerminator();
                        const dest = if (is_tail) &active.tail else &call_args;
                        const backing = if (is_tail) self.storage.allocator() else scratch;
                        const first = @intFromBool(o == .call_indirect or o == .tail_call_indirect);
                        try lanes.collect(backing, dest, f, vals, f.operandList(i)[first..]);
                        if (is_tail) return callee;
                        const call_sig = m.sig(f.callSig(m, i));
                        try returned.resize(scratch, laneCount(call_sig.results));
                        try self.invoke(callee, dest.items, returned.items);
                        var result = returned.items;
                        for (call_sig.results, 0..) |r, k| {
                            const dst: Value = if (call_sig.results.len == 1) i else i + 1 + @as(u32, @intCast(k));
                            const n = r.ty.lanes();
                            lanes.scatter(vals, dst, result[0..n]);
                            result = result[n..];
                        }
                        i += if (call_sig.results.len > 1) @intCast(call_sig.results.len) else 0;
                    },
                    else => {
                        if (shadow) |sh| if (vectorial(f, i)) {
                            try self.vectorStep(&sh.view, f, symbol, i, vals, lanes.planes, slot_base);
                            continue;
                        };
                        for (0..f.operandCount(i)) |k| {
                            if (strictOperand(f, i, @intCast(k)) and vals[f.operand(i, @intCast(k))].undef != 0) return self.halt(.uninitialized_use, symbol, i, 0);
                        }
                        var v = try self.compute(f, symbol, i, vals, slot_base);
                        v.undef = propagate(f, i, vals, v);
                        if (makesNan(o)) v.bits = quiet(f.ty(i), v.bits);
                        vals[i] = v;
                    },
                }
            }
        }
    }

    fn shadowOf(self: *Evaluator, symbol: SymbolId, f: *const Function) Allocator.Error!?*const Shadow {
        const sh = &self.shadows[symbol];
        if (sh.lanes == unknown_lanes) {
            var widest: u8 = 0;
            for (f.insts.items(.ty)) |t| widest = @max(widest, if (t.isVector()) t.lanes() else 0);
            if (widest != 0) {
                const types = try self.storage.allocator().dupe(Type, f.insts.items(.ty));
                for (types) |*t| t.* = t.element();
                var view = f.*;
                view.insts.ptrs[@backingInt(std.MultiArrayList(function_mod.Inst).Field.ty)] = @ptrCast(types.ptr);
                sh.view = view;
            }
            sh.lanes = widest;
        }
        return if (sh.lanes == 0) null else sh;
    }

    fn vectorStep(self: *Evaluator, view: *const Function, f: *const Function, symbol: SymbolId, i: Value, vals: []Val, planes: []const []Val, slot_base: u32) Halt!void {
        const o = f.op(i);
        const lane = struct {
            fn at(v: []Val, p: []const []Val, k: usize) []Val {
                return if (k == 0) v else p[k - 1];
            }
        }.at;
        switch (o) {
            .splat => {
                for (0..f.ty(i).lanes()) |k| lane(vals, planes, k)[i] = vals[f.a(i)];
            },
            .extract => vals[i] = lane(vals, planes, f.aux(i))[f.a(i)],
            .insert => {
                for (0..f.ty(i).lanes()) |k| lane(vals, planes, k)[i] = if (k == f.aux(i)) vals[f.b(i)] else lane(vals, planes, k)[f.a(i)];
            },
            .shuffle => {
                const vs = f.operandList(i);
                const src_lanes = f.ty(vs[0]).lanes();
                for (0..f.ty(i).lanes()) |k| {
                    const idx = f.shuffleLane(i, @intCast(k));
                    lane(vals, planes, k)[i] = if (idx < src_lanes)
                        lane(vals, planes, idx)[vs[0]]
                    else
                        lane(vals, planes, idx - src_lanes)[vs[1]];
                }
            },
            .reduce => {
                const src = f.a(i);
                const vt = f.ty(src);
                const e = vt.element();
                const kind = f.reduceKind(i);
                var buf: [op_mod.max_lanes]Val = undefined;
                var n: usize = vt.lanes();
                for (0..n) |k| buf[k] = lane(vals, planes, k)[src];
                if (std.math.isPowerOfTwo(n)) {
                    while (n > 1) {
                        const half = n / 2;
                        for (0..half) |k| buf[k] = reducePair(kind, e, buf[k], buf[k + half]);
                        n = half;
                    }
                    vals[i] = buf[0];
                } else {
                    var acc = buf[0];
                    for (1..n) |k| acc = reducePair(kind, e, acc, buf[k]);
                    vals[i] = acc;
                }
            },
            .bitmask => {
                const src = f.a(i);
                const top: u6 = @intCast(f.ty(src).element().bits() - 1);
                var out: Val = .{ .bits = 0 };
                for (0..f.ty(src).lanes()) |k| {
                    const x = lane(vals, planes, k)[src];
                    out.bits |= ((x.bits >> top) & 1) << @intCast(k);
                    out.undef |= ((x.undef >> top) & 1) << @intCast(k);
                }
                vals[i] = out;
            },
            .bitcast => {
                const src = f.a(i);
                const st = f.ty(src);
                const dt = f.ty(i);
                const sb: usize = st.element().bytes();
                const db: usize = dt.element().bytes();
                var bits: [128]u8 = @splat(0);
                var undef: [128]u8 = @splat(0);
                for (0..st.lanes()) |k| {
                    const v = lane(vals, planes, k)[src];
                    for (0..sb) |j| {
                        bits[k * sb + j] = @truncate(v.bits >> @intCast(j * 8));
                        undef[k * sb + j] = @truncate(v.undef >> @intCast(j * 8));
                    }
                }
                for (0..dt.lanes()) |k| {
                    var out: Val = .{ .bits = 0, .undef = 0 };
                    for (0..db) |j| {
                        out.bits |= @as(u64, bits[k * db + j]) << @intCast(j * 8);
                        out.undef |= @as(u64, undef[k * db + j]) << @intCast(j * 8);
                    }
                    lane(vals, planes, k)[i] = out;
                }
            },
            .load, .store => {
                const t = if (o == .load) f.ty(i) else f.ty(f.a(i));
                const e = t.element();
                const mem_e = f.memoryType(i).element();
                const flags = f.memFlags(i);
                const at = vals[if (o == .load) f.a(i) else f.b(i)];
                if (at.undef != 0) return self.halt(.uninitialized_use, symbol, i, 0);
                for (0..t.lanes()) |k| {
                    const step: Val = .{ .bits = at.bits +% k * mem_e.bytes(), .object = at.object };
                    const a = flags.lane(mem_e, k).align_log2;
                    if (o == .load) {
                        lane(vals, planes, k)[i] = try self.loadBytes(step, mem_e, e, flags.sign, a, symbol, i);
                    } else try self.storeBytes(step, mem_e, lane(vals, planes, k)[f.a(i)], a, symbol, i);
                }
            },
            else => {
                const n = f.operandCount(i);
                for (0..f.ty(i).lanes()) |k| {
                    const plane = lane(vals, planes, k);
                    if (k != 0) for (0..n) |j| {
                        const u = f.operand(i, @intCast(j));
                        if (!f.ty(u).isVector()) plane[u] = vals[u];
                    };
                    for (0..n) |j| {
                        if (strictOperand(view, i, @intCast(j)) and plane[view.operand(i, @intCast(j))].undef != 0) return self.halt(.uninitialized_use, symbol, i, 0);
                    }
                    var v = try self.compute(view, symbol, i, plane, slot_base);
                    v.undef = propagate(view, i, plane, v);
                    if (makesNan(o)) v.bits = quiet(view.ty(i), v.bits);
                    plane[i] = v;
                }
            },
        }
    }

    fn resolveCallee(self: *Evaluator, f: *const Function, symbol: SymbolId, i: Value, vals: []const Val) Halt!SymbolId {
        const m = self.m;
        if (f.op(i) == .call or f.op(i) == .tail_call) return f.callee(i);
        const target = try self.defined(vals[f.operandList(i)[0]], symbol, i);
        if (target.object == none) return self.halt(.not_a_function, symbol, i, target.bits);
        const o = self.objects.items[target.object];
        if (o.kind != .code or target.bits != o.base) return self.halt(.not_a_function, symbol, i, target.bits);
        const s = m.symbols.items[o.symbol];
        if (s.sig == none or !module_mod.sigEql(m, s.sig, m, f.extra[f.a(i)])) return self.halt(.signature_mismatch, symbol, i, target.bits);
        return o.symbol;
    }

    fn compute(self: *Evaluator, f: *const Function, symbol: SymbolId, i: Value, vals: []const Val, slot_base: u32) Halt!Val {
        const o = f.op(i);
        const t = f.ty(i);
        switch (o.family()) {
            .iconst, .fconst => return .{ .bits = f.iconstValue(i) },
            .int_binary => {
                const x = vals[f.a(i)];
                const y = vals[f.b(i)];
                if (o == .srem and f.isGuarded(i) and x.signed(t) == @as(i64, std.math.minInt(i64)) >> @intCast(64 - t.bits()) and y.signed(t) == -1) return self.halt(.guard_violated, symbol, i, 0);
                return .{ .bits = self.intBinary(o, t, x.bits, y.bits, symbol, i) catch |err| {
                    if (err == error.Halt and f.isGuarded(i)) self.fault.stop = .guard_violated;
                    return err;
                } };
            },
            .int_unary => return .{ .bits = intUnary(o, t, vals[f.a(i)].bits) },
            .overflow => {
                const xt = f.ty(f.a(i));
                return .{ .bits = @intFromBool(overflows(o, xt, vals[f.a(i)].bits, vals[f.b(i)].bits)) };
            },
            .icmp => {
                const xt = f.ty(f.a(i));
                return .{ .bits = @intFromBool(intCompare(f.intCond(i), xt, vals[f.a(i)].bits, vals[f.b(i)].bits)) };
            },
            .fcmp => {
                const xt = f.ty(f.a(i));
                return .{ .bits = @intFromBool(floatCompare(f.floatCond(i), toF64(xt, vals[f.a(i)].bits), toF64(xt, vals[f.b(i)].bits))) };
            },
            .select => {
                const vs = f.operandList(i);
                return if (vals[vs[0]].bits != 0) vals[vs[1]] else vals[vs[2]];
            },
            .convert => return self.conversion(f, symbol, i, vals[f.a(i)]),
            .float_binary => return .{ .bits = floatBinary(o, t, vals[f.a(i)].bits, vals[f.b(i)].bits) },
            .float_unary => return .{ .bits = floatUnary(o, t, vals[f.a(i)].bits) },
            .fma => {
                const vs = f.operandList(i);
                if (t == .f32) return .{ .bits = @as(u32, @bitCast(choir_load.builtins.fmaF32(vals[vs[0]].f32Value(), vals[vs[1]].f32Value(), vals[vs[2]].f32Value()))) };
                return .{ .bits = @bitCast(choir_load.builtins.fmaF64(vals[vs[0]].f64Value(), vals[vs[1]].f64Value(), vals[vs[2]].f64Value())) };
            },
            .slot_addr => {
                const id = slot_base + f.a(i);
                return .{ .bits = self.objects.items[id].base, .object = id };
            },
            .frame_addr => return .{ .bits = 0, .undef = t.mask() },
            .symbol_addr, .tls_addr => {
                const id = self.symbol_object[f.a(i)];
                return .{ .bits = self.objects.items[id].base, .object = id };
            },
            .ptr_add => {
                const p = vals[f.a(i)];
                return .{ .bits = p.bits +% vals[f.b(i)].bits, .object = p.object };
            },
            .load => {
                const flags = f.memFlags(i);
                return self.loadBytes(vals[f.a(i)], f.memoryType(i), t, flags.sign, flags.align_log2, symbol, i);
            },
            .store => {
                const v = vals[f.a(i)];
                const flags = f.memFlags(i);
                try self.storeBytes(vals[f.b(i)], f.memoryType(i), v, flags.align_log2, symbol, i);
                return .{ .bits = 0 };
            },
            .atomic_rmw => {
                const p = vals[f.a(i)];
                const natural: u8 = @intCast(std.math.log2_int(u8, t.bytes()));
                const old = try self.definedLoad(p, t, natural, symbol, i);
                const flags: op_mod.RmwFlags = @bitCast(f.aux(i));
                const v = vals[f.b(i)];
                const new = rmw(flags.rmw, t, old.bits, v.bits);
                try self.storeBytes(p, t, .{ .bits = new, .undef = rmwShadow(flags.rmw, t, old.bits, v) }, natural, symbol, i);
                return old;
            },
            .cmpxchg => {
                const vs = f.operandList(i);
                const p = vals[vs[0]];
                const natural: u8 = @intCast(std.math.log2_int(u8, t.bytes()));
                const old = try self.definedLoad(p, t, natural, symbol, i);
                _ = try self.checkAccess(p, t.bytes(), natural, true, symbol, i);
                if (old.bits == vals[vs[1]].bits) try self.storeBytes(p, t, vals[vs[2]], natural, symbol, i);
                return old;
            },
            .fence, .prefetch => return .{ .bits = 0 },
            .mem_copy => {
                const vs = f.operandList(i);
                try self.copy(vals[vs[0]], vals[vs[1]], vals[vs[2]].bits, symbol, i);
                return .{ .bits = 0 };
            },
            .mem_set => {
                const vs = f.operandList(i);
                try self.fill(vals[vs[0]], vals[vs[1]], vals[vs[2]].bits, symbol, i);
                return .{ .bits = 0 };
            },
            .proj => return vals[i],
            else => unreachable,
        }
    }

    fn intBinary(self: *Evaluator, o: Op, t: Type, x: u64, y: u64, symbol: SymbolId, i: Value) Halt!u64 {
        return intArith(o, t, x, y) orelse self.halt(if (y == 0) .divide_by_zero else .signed_overflow, symbol, i, 0);
    }

    fn conversion(self: *Evaluator, f: *const Function, symbol: SymbolId, i: Value, x: Val) Halt!Val {
        const t = f.ty(i);
        const xt = f.ty(f.a(i));
        return switch (f.op(i)) {
            .zext, .sext, .trunc => .{ .bits = intConvert(f.op(i), t, xt, x.bits) },
            .fpromote => Val.float(.f64, x.f32Value()),
            .fdemote => .{ .bits = @as(u32, @bitCast(@as(f32, @floatCast(x.f64Value())))) },
            .sitofp => Val.float(t, if (t == .f32) @as(f64, @as(f32, @floatFromInt(function_mod.signExtend(x.bits, xt)))) else @floatFromInt(function_mod.signExtend(x.bits, xt))),
            .uitofp => Val.float(t, if (t == .f32) @as(f64, @as(f32, @floatFromInt(x.bits))) else @floatFromInt(x.bits)),
            .fptosi, .fptoui, .fptosi_sat, .fptoui_sat => blk: {
                const v = toF64(xt, x.bits);
                const signed_ = f.op(i) == .fptosi or f.op(i) == .fptosi_sat;
                const saturate = f.op(i) == .fptosi_sat or f.op(i) == .fptoui_sat;
                break :blk .{ .bits = floatToInt(v, t, signed_, saturate) orelse return self.halt(if (f.isGuarded(i)) .guard_violated else .float_to_int, symbol, i, x.bits) };
            },
            .bitcast => .{ .bits = x.bits },
            .ptr_to_int => .{ .bits = x.bits },
            .int_to_ptr => .{ .bits = x.bits, .object = self.objectAt(x.bits) },
            else => unreachable,
        };
    }
};

const unknown_lanes: u8 = 0xff;

const Shadow = struct {
    view: Function,
    lanes: u8,
};

const Lanes = struct {
    planes: [][]Val = &.{},
    incoming: []std.ArrayList(Val) = &.{},

    fn gather(self: Lanes, vals: []const Val, v: Value, dest: []Val) void {
        dest[0] = vals[v];
        for (dest[1..], 0..) |*x, k| x.* = self.planes[k][v];
    }

    fn scatter(self: Lanes, vals: []Val, v: Value, src: []const Val) void {
        vals[v] = src[0];
        for (src[1..], 0..) |x, k| self.planes[k][v] = x;
    }

    fn collect(self: Lanes, gpa: Allocator, dest: *std.ArrayList(Val), f: *const Function, vals: []const Val, operands: []const Value) Allocator.Error!void {
        dest.clearRetainingCapacity();
        for (operands) |v| self.gather(vals, v, try dest.addManyAsSlice(gpa, f.ty(v).lanes()));
    }

    fn init(self: *Lanes, gpa: Allocator, n: u8, count: u32) Allocator.Error!void {
        self.planes = try gpa.alloc([]Val, n - 1);
        self.incoming = try gpa.alloc(std.ArrayList(Val), n - 1);
        @memset(self.incoming, .empty);
        for (self.planes) |*plane| plane.* = try gpa.alloc(Val, count);
    }
};

fn vectorial(f: *const Function, i: Value) bool {
    return f.ty(i).isVector() or f.op(i) == .extract or f.op(i) == .reduce or f.op(i) == .bitmask or (f.op(i) == .store and f.ty(f.a(i)).isVector());
}

pub fn reducePair(kind: op_mod.ReduceKind, e: Type, x: Val, y: Val) Val {
    const mask = e.mask();
    const bits: u64 = switch (kind) {
        .add => if (e.isFloat()) quiet(e, floatBinary(.fadd, e, x.bits, y.bits)) else intArith(.add, e, x.bits, y.bits).?,
        .mul => if (e.isFloat()) quiet(e, floatBinary(.fmul, e, x.bits, y.bits)) else intArith(.mul, e, x.bits, y.bits).?,
        .@"and" => (x.bits & y.bits) & mask,
        .@"or" => (x.bits | y.bits) & mask,
        .xor => (x.bits ^ y.bits) & mask,
        .smin => if (intCompare(.slt, e, x.bits, y.bits)) x.bits else y.bits,
        .smax => if (intCompare(.sgt, e, x.bits, y.bits)) x.bits else y.bits,
        .umin => if (intCompare(.ult, e, x.bits, y.bits)) x.bits else y.bits,
        .umax => if (intCompare(.ugt, e, x.bits, y.bits)) x.bits else y.bits,
        .fmin => quiet(e, floatBinary(.fmin, e, x.bits, y.bits)),
        .fmax => quiet(e, floatBinary(.fmax, e, x.bits, y.bits)),
    };
    const ux = x.undef;
    const uy = y.undef;
    if (ux | uy == 0) return .{ .bits = bits };
    const undef: u64 = mask & switch (kind) {
        .@"and" => (ux | uy) & ~((~x.bits & ~ux) | (~y.bits & ~uy)),
        .@"or" => (ux | uy) & ~((x.bits & ~ux) | (y.bits & ~uy)),
        .xor => ux | uy,
        .add, .mul => if (e.isFloat()) mask else left(ux | uy),
        .smin, .smax, .umin, .umax, .fmin, .fmax => mask,
    };
    return .{ .bits = bits, .undef = undef };
}

fn move(to: []u8, from: []const u8) void {
    if (@intFromPtr(to.ptr) <= @intFromPtr(from.ptr)) std.mem.copyForwards(u8, to, from) else std.mem.copyBackwards(u8, to, from);
}

fn makesNan(o: Op) bool {
    return switch (o) {
        .fadd, .fsub, .fmul, .fdiv, .fmin, .fmax, .fsqrt, .ffloor, .fceil, .ftrunc, .fnearest, .fma, .fpromote, .fdemote => true,
        else => false,
    };
}

fn quiet(t: Type, bits: u64) u64 {
    if (t == .f32) return if (std.math.isNan(@as(f32, @bitCast(@as(u32, @truncate(bits)))))) 0x7fc00000 else bits;
    return if (std.math.isNan(@as(f64, @bitCast(bits)))) 0x7ff8000000000000 else bits;
}

fn rmwShadow(op: op_mod.Rmw, t: Type, old: u64, v: Val) u64 {
    const u = v.undef;
    if (u == 0) return 0;
    const r: u64 = switch (op) {
        .xchg, .xor => u,
        .add, .sub => left(u),
        .@"and", .nand => u & old,
        .@"or" => u & ~old,
        else => t.mask(),
    };
    return r & t.mask();
}

fn left(u: u64) u64 {
    return u | (0 -% u);
}

fn strictOperand(f: *const Function, i: Value, k: u32) bool {
    return switch (f.op(i)) {
        .load => k == 0,
        .store => k == 1,
        .sdiv, .srem => true,
        .fptosi, .fptoui => !f.isGuarded(i),
        .atomic_rmw => k == 0,
        .cmpxchg => k < 2,
        .mem_copy, .mem_set => k == 2,
        .udiv, .urem => k == 1,
        else => false,
    };
}

fn propagate(f: *const Function, i: Value, vals: []const Val, v: Val) u64 {
    const o = f.op(i);
    const t = f.ty(i);
    const mask = if (t.isValue()) t.mask() else 0;
    const full = mask;
    switch (o.family()) {
        .iconst, .fconst, .slot_addr, .symbol_addr, .tls_addr, .frame_addr, .load, .store, .fence, .prefetch, .mem_copy, .mem_set, .atomic_rmw, .cmpxchg, .proj => return v.undef,
        .select => {
            const vs = f.operandList(i);
            return if (vals[vs[0]].undef != 0) full else v.undef;
        },
        else => {},
    }
    if (o.shape() == .binary) {
        const x = vals[f.a(i)];
        const y = vals[f.b(i)];
        const ux = x.undef;
        const uy = y.undef;
        if (ux | uy == 0) return 0;
        const n: u7 = if (t.isValue()) @intCast(t.bits()) else 64;
        return mask & switch (o) {
            .@"and" => (ux | uy) & ~((~x.bits & ~ux) | (~y.bits & ~uy)),
            .@"or" => (ux | uy) & ~((x.bits & ~ux) | (y.bits & ~uy)),
            .xor => ux | uy,
            .add, .sub, .mul, .ptr_add => left(ux | uy),
            .shl, .lshr, .ashr, .rotl, .rotr => blk: {
                if (uy & (n - 1) != 0) break :blk full;
                const k: u6 = @intCast(y.bits & (n - 1));
                break :blk switch (o) {
                    .shl => ux << k,
                    .lshr => ux >> k,
                    .ashr => @as(u64, @bitCast(function_mod.signExtend(ux, t) >> k)),
                    .rotl => if (k == 0) ux else (ux << k) | (ux >> @intCast(n - k)),
                    .rotr => if (k == 0) ux else (ux >> k) | (ux << @intCast(n - k)),
                    else => unreachable,
                };
            },
            else => full,
        };
    }
    if (o.family() == .convert) {
        const x = vals[f.a(i)];
        if (x.undef == 0) return 0;
        const xt = f.ty(f.a(i));
        return mask & switch (o) {
            .zext, .trunc, .bitcast, .ptr_to_int, .int_to_ptr => x.undef,
            .sext => @as(u64, @bitCast(function_mod.signExtend(x.undef, xt))),
            else => full,
        };
    }
    for (0..f.operandCount(i)) |k| {
        if (vals[f.operand(i, @intCast(k))].undef != 0) return full;
    }
    return 0;
}

fn toF64(t: Type, bits: u64) f64 {
    return if (t == .f32) @as(f32, @bitCast(@as(u32, @truncate(bits)))) else @bitCast(bits);
}

fn floatToInt(v: f64, t: Type, signed_: bool, saturate: bool) ?u64 {
    const n: u7 = @intCast(t.bits());
    const lo: f64 = if (signed_) -std.math.pow(f64, 2, @floatFromInt(n - 1)) else 0;
    const hi: f64 = if (signed_) std.math.pow(f64, 2, @floatFromInt(n - 1)) else std.math.pow(f64, 2, @floatFromInt(n));
    if (std.math.isNan(v)) return if (saturate) 0 else null;
    const r = @trunc(v);
    if (r < lo or r >= hi) {
        if (!saturate) return null;
        if (r < lo) return if (signed_) @as(u64, @bitCast(@as(i64, @intFromFloat(lo)))) & t.mask() else 0;
        return if (signed_) t.mask() >> 1 else t.mask();
    }
    if (signed_) return @as(u64, @bitCast(@as(i64, @intFromFloat(r)))) & t.mask();
    return @intFromFloat(r);
}

pub fn intArith(o: Op, t: Type, x: u64, y: u64) ?u64 {
    const mask = t.mask();
    const n: u7 = @intCast(t.bits());
    const sx = function_mod.signExtend(x, t);
    const sy = function_mod.signExtend(y, t);
    const amount: u6 = @intCast(y & (n - 1));
    const r: u64 = switch (o) {
        .add => x +% y,
        .sub => x -% y,
        .mul => x *% y,
        .@"and" => x & y,
        .@"or" => x | y,
        .xor => x ^ y,
        .udiv, .urem => blk: {
            if (y == 0) return null;
            break :blk if (o == .udiv) x / y else x % y;
        },
        .sdiv, .srem => blk: {
            if (y == 0) return null;
            const min: i64 = if (n == 64) std.math.minInt(i64) else -(@as(i64, 1) << @intCast(n - 1));
            if (sy == -1 and sx == min) {
                if (o == .sdiv) return null;
                break :blk 0;
            }
            break :blk @bitCast(if (o == .sdiv) @divTrunc(sx, sy) else @rem(sx, sy));
        },
        .shl => x << amount,
        .lshr => x >> amount,
        .ashr => @bitCast(sx >> amount),
        .rotl, .rotr => blk: {
            const k: u7 = if (o == .rotl) amount else @intCast((n - amount) % n);
            if (k == 0) break :blk x;
            break :blk (x << @intCast(k)) | (x >> @intCast(n - k));
        },
        .umulh => @truncate((@as(u128, x) * @as(u128, y)) >> n),
        .smulh => @truncate(@as(u128, @bitCast((@as(i128, sx) * @as(i128, sy)) >> n))),
        .uadd_sat => if ((x +% y) & mask < x) mask else x +% y,
        .usub_sat => if (x < y) 0 else x -% y,
        .sadd_sat, .ssub_sat => blk: {
            const wide = if (o == .sadd_sat) @as(i128, sx) + sy else @as(i128, sx) - sy;
            const hi: i128 = (@as(i128, 1) << @intCast(n - 1)) - 1;
            break :blk @truncate(@as(u128, @bitCast(std.math.clamp(wide, -hi - 1, hi))));
        },
        .smin => if (sx < sy) x else y,
        .smax => if (sx > sy) x else y,
        .umin => if (x < y) x else y,
        .umax => if (x > y) x else y,
        else => unreachable,
    };
    return r & mask;
}

pub fn intConvert(o: Op, t: Type, xt: Type, x: u64) u64 {
    return switch (o) {
        .zext => x,
        .sext => @as(u64, @bitCast(function_mod.signExtend(x, xt))) & t.mask(),
        .trunc => x & t.mask(),
        else => unreachable,
    };
}

pub fn intUnary(o: Op, t: Type, x: u64) u64 {
    const n: u7 = @intCast(t.bits());
    return switch (o) {
        .clz => @as(u64, @clz(x)) - (64 - n),
        .ctz => if (x == 0) n else @ctz(x),
        .popcnt => @popCount(x),
        .bswap => @byteSwap(x) >> @intCast(64 - n),
        else => unreachable,
    };
}

pub fn overflows(o: Op, t: Type, x: u64, y: u64) bool {
    const n: u7 = @intCast(t.bits());
    const ux: i128 = x;
    const uy: i128 = y;
    const sx: i128 = function_mod.signExtend(x, t);
    const sy: i128 = function_mod.signExtend(y, t);
    const umax: i128 = (@as(i128, 1) << n) - 1;
    const smin: i128 = -(@as(i128, 1) << (n - 1));
    const smax: i128 = (@as(i128, 1) << (n - 1)) - 1;
    return switch (o) {
        .uaddo => ux + uy > umax,
        .usubo => ux < uy,
        .umulo => blk: {
            const p = @as(u128, x) * @as(u128, y);
            break :blk p > @as(u128, @intCast(umax));
        },
        .saddo => sx + sy < smin or sx + sy > smax,
        .ssubo => sx - sy < smin or sx - sy > smax,
        .smulo => sx * sy < smin or sx * sy > smax,
        else => unreachable,
    };
}

pub fn intCompare(c: op_mod.IntCond, t: Type, x: u64, y: u64) bool {
    const sx = function_mod.signExtend(x, t);
    const sy = function_mod.signExtend(y, t);
    return switch (c) {
        .eq => x == y,
        .ne => x != y,
        .ult => x < y,
        .ule => x <= y,
        .ugt => x > y,
        .uge => x >= y,
        .slt => sx < sy,
        .sle => sx <= sy,
        .sgt => sx > sy,
        .sge => sx >= sy,
    };
}

fn floatCompare(c: op_mod.FloatCond, x: f64, y: f64) bool {
    const unordered = std.math.isNan(x) or std.math.isNan(y);
    return switch (c) {
        .oeq => !unordered and x == y,
        .one => !unordered and x != y,
        .olt => !unordered and x < y,
        .ole => !unordered and x <= y,
        .ogt => !unordered and x > y,
        .oge => !unordered and x >= y,
        .ord => !unordered,
        .uno => unordered,
        .ueq => unordered or x == y,
        .une => unordered or x != y,
        .ult => unordered or x < y,
        .ule => unordered or x <= y,
        .ugt => unordered or x > y,
        .uge => unordered or x >= y,
    };
}

fn nearest(x: f64) f64 {
    const r = @round(x);
    if (@abs(x - @trunc(x)) == 0.5) return 2.0 * @round(x / 2.0);
    return r;
}

fn minMax(o: Op, x: f64, y: f64) f64 {
    if (std.math.isNan(x) or std.math.isNan(y)) return std.math.nan(f64);
    if (x == y) {
        const pick_x = std.math.signbit(x) == (o == .fmin);
        return if (pick_x) x else y;
    }
    return if (o == .fmin) @min(x, y) else @max(x, y);
}

fn floatBinary(o: Op, t: Type, xb: u64, yb: u64) u64 {
    if (t == .f32) {
        const x: f32 = @bitCast(@as(u32, @truncate(xb)));
        const y: f32 = @bitCast(@as(u32, @truncate(yb)));
        const r: f32 = switch (o) {
            .fadd => x + y,
            .fsub => x - y,
            .fmul => x * y,
            .fdiv => x / y,
            .fmin, .fmax => @floatCast(minMax(o, x, y)),
            .fcopysign => std.math.copysign(x, y),
            else => unreachable,
        };
        return @as(u32, @bitCast(r));
    }
    const x: f64 = @bitCast(xb);
    const y: f64 = @bitCast(yb);
    const r: f64 = switch (o) {
        .fadd => x + y,
        .fsub => x - y,
        .fmul => x * y,
        .fdiv => x / y,
        .fmin, .fmax => minMax(o, x, y),
        .fcopysign => std.math.copysign(x, y),
        else => unreachable,
    };
    return @bitCast(r);
}

fn floatUnary(o: Op, t: Type, xb: u64) u64 {
    if (t == .f32) {
        const x: f32 = @bitCast(@as(u32, @truncate(xb)));
        const r: f32 = switch (o) {
            .fneg => -x,
            .fabs => @abs(x),
            .fsqrt => @sqrt(x),
            .ffloor => @floor(x),
            .fceil => @ceil(x),
            .ftrunc => @trunc(x),
            .fnearest => @floatCast(nearest(x)),
            else => unreachable,
        };
        return @as(u32, @bitCast(r));
    }
    const x: f64 = @bitCast(xb);
    const r: f64 = switch (o) {
        .fneg => -x,
        .fabs => @abs(x),
        .fsqrt => @sqrt(x),
        .ffloor => @floor(x),
        .fceil => @ceil(x),
        .ftrunc => @trunc(x),
        .fnearest => nearest(x),
        else => unreachable,
    };
    return @bitCast(r);
}

fn rmw(op: op_mod.Rmw, t: Type, old: u64, v: u64) u64 {
    const so = function_mod.signExtend(old, t);
    const sv = function_mod.signExtend(v, t);
    const r: u64 = switch (op) {
        .xchg => v,
        .add => old +% v,
        .sub => old -% v,
        .@"and" => old & v,
        .@"or" => old | v,
        .xor => old ^ v,
        .nand => ~(old & v),
        .umin => @min(old, v),
        .umax => @max(old, v),
        .smin => if (so < sv) old else v,
        .smax => if (so > sv) old else v,
        _ => unreachable,
    };
    return r & t.mask();
}
