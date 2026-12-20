const std = @import("std");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const fact_mod = @import("fact/root.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Op = op_mod.Op;
const MemFlags = op_mod.MemFlags;
const Ordering = op_mod.Ordering;
const Module = module_mod.Module;
const SigId = module_mod.SigId;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Inst = function_mod.Inst;
const Block = function_mod.Block;
const Slot = function_mod.Slot;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const SlotId = function_mod.SlotId;
const Loc = function_mod.Loc;
const none = function_mod.none;

pub const Error = error{
    OutOfMemory,
    NoCurrentBlock,
    BlockStarted,
    BlockTerminated,
    PreviousBlockOpen,
    ParamAfterBody,
    BlockNeverStarted,
    UnresolvedType,
};

pub const Target = struct {
    block: BlockId,
    args: []const Value = &.{},
};

pub const Case = struct {
    value: u64,
    target: Target,
};

const pending: Type = @fromBackingInt(@intCast(14));

const State = struct {
    first: u32 = none,
    count: u32 = 0,
    params: u16 = 0,
    cold: bool = false,
    terminated: bool = false,
};

pub const Builder = struct {
    gpa: Allocator,
    module: *const Module = undefined,
    sig: SigId = none,
    insts: std.MultiArrayList(Inst) = .{},
    extra: std.ArrayList(u32) = .empty,
    blocks: std.ArrayList(State) = .empty,
    order: std.ArrayList(BlockId) = .empty,
    slots: std.ArrayList(Slot) = .empty,
    pending: std.ArrayList(Value) = .empty,
    facts: std.ArrayList(fact_mod.Stated) = .empty,
    locs: std.ArrayList(Loc) = .empty,
    here: Loc = 0,
    current: BlockId = none,

    pub fn init(gpa: Allocator) Builder {
        return .{ .gpa = gpa };
    }

    pub fn deinit(self: *Builder) void {
        self.insts.deinit(self.gpa);
        self.extra.deinit(self.gpa);
        self.blocks.deinit(self.gpa);
        self.order.deinit(self.gpa);
        self.slots.deinit(self.gpa);
        self.pending.deinit(self.gpa);
        self.facts.deinit(self.gpa);
        self.locs.deinit(self.gpa);
        self.* = undefined;
    }

    pub fn begin(self: *Builder, m: *const Module, sig: SigId) void {
        self.module = m;
        self.sig = sig;
        self.insts.clearRetainingCapacity();
        self.extra.clearRetainingCapacity();
        self.blocks.clearRetainingCapacity();
        self.order.clearRetainingCapacity();
        self.slots.clearRetainingCapacity();
        self.pending.clearRetainingCapacity();
        self.facts.clearRetainingCapacity();
        self.locs.clearRetainingCapacity();
        self.here = 0;
        self.current = none;
    }

    pub fn at(self: *Builder, loc: Loc) void {
        self.here = loc;
    }

    pub fn block(self: *Builder) Error!BlockId {
        const id: BlockId = @intCast(self.blocks.items.len);
        try self.blocks.append(self.gpa, .{});
        return id;
    }

    pub fn start(self: *Builder, id: BlockId) Error!void {
        if (self.current != none and !self.blocks.items[self.current].terminated) return error.PreviousBlockOpen;
        const s = &self.blocks.items[id];
        if (s.first != none) return error.BlockStarted;
        s.first = @intCast(self.insts.len);
        try self.order.append(self.gpa, id);
        self.current = id;
    }

    pub fn markCold(self: *Builder, id: BlockId) void {
        self.blocks.items[id].cold = true;
    }

    pub fn slot(self: *Builder, size: u32, align_log2: u8) Error!SlotId {
        const id: SlotId = @intCast(self.slots.items.len);
        try self.slots.append(self.gpa, .{ .size = size, .align_log2 = align_log2 });
        return id;
    }

    pub fn fact(self: *Builder, v: Value, f: fact_mod.Fact) Error!void {
        try self.facts.append(self.gpa, .{ .value = v, .fact = f });
    }

    pub fn count(self: *const Builder) u32 {
        return @intCast(self.insts.len);
    }

    pub fn typeOf(self: *const Builder, v: Value) ?Type {
        if (v >= self.insts.len) return null;
        const t = self.insts.items(.ty)[v];
        return if (t == pending) null else t;
    }

    pub fn emit(self: *Builder, inst: Inst) Error!Value {
        if (self.current == none) return error.NoCurrentBlock;
        const s = &self.blocks.items[self.current];
        if (s.terminated) return error.BlockTerminated;
        if (inst.op == .param) {
            if (s.count != s.params) return error.ParamAfterBody;
            s.params += 1;
        }
        const id: Value = @intCast(self.insts.len);
        if (self.locs.items.len != 0 and self.locs.items.len == id and id < self.locs.capacity) {
            self.locs.items.ptr[id] = self.here;
            self.locs.items.len = id + 1;
        } else if (self.here != 0 or self.locs.items.len != 0) {
            try self.emitLocSlow(id);
        }
        errdefer self.locs.items.len = @min(self.locs.items.len, id);
        try self.insts.append(self.gpa, inst);
        s.count += 1;
        if (inst.op.isTerminator()) s.terminated = true;
        if (inst.ty == pending) try self.pending.append(self.gpa, id);
        return id;
    }

    fn emitLocSlow(self: *Builder, id: Value) Error!void {
        @branchHint(.cold);
        try self.locs.ensureTotalCapacity(self.gpa, id + 1);
        if (self.locs.items.len < id) {
            self.locs.appendNTimesAssumeCapacity(0, id - self.locs.items.len);
        }
        self.locs.appendAssumeCapacity(self.here);
    }

    pub fn words(self: *Builder, values: []const u32) Error!u32 {
        const offset: u32 = @intCast(self.extra.items.len);
        try self.extra.appendSlice(self.gpa, values);
        return offset;
    }

    fn word(self: *Builder, value: u32) Error!void {
        try self.extra.append(self.gpa, value);
    }

    fn edge(self: *Builder, t: Target) Error!void {
        try self.word(t.block);
        try self.word(@intCast(t.args.len));
        try self.extra.appendSlice(self.gpa, t.args);
    }

    fn same(self: *const Builder, v: Value) Type {
        return self.typeOf(v) orelse pending;
    }

    pub fn param(self: *Builder, t: Type) Error!Value {
        const k = if (self.current == none) 0 else self.blocks.items[self.current].params;
        return self.emit(.{ .op = .param, .ty = t, .a = k });
    }

    pub fn iconst(self: *Builder, t: Type, value: i128) Error!Value {
        const bits: u64 = @truncate(@as(u128, @bitCast(value)));
        return self.iconstBits(t, bits & t.mask());
    }

    pub fn iconstBits(self: *Builder, t: Type, bits: u64) Error!Value {
        return self.emit(.{ .op = .iconst, .ty = t, .a = @truncate(bits), .b = @truncate(bits >> 32) });
    }

    pub fn fconst(self: *Builder, t: Type, value: f64) Error!Value {
        const bits: u64 = if (t == .f32) @as(u32, @bitCast(@as(f32, @floatCast(value)))) else @bitCast(value);
        return self.fconstBits(t, bits);
    }

    pub fn fconstBits(self: *Builder, t: Type, bits: u64) Error!Value {
        return self.emit(.{ .op = .fconst, .ty = t, .a = @truncate(bits), .b = @truncate(bits >> 32) });
    }

    pub fn binary(self: *Builder, o: Op, x: Value, y: Value) Error!Value {
        const t: Type = switch (o.family()) {
            .overflow => .i1,
            .ptr_add => .ptr,
            else => self.same(x),
        };
        return self.emit(.{ .op = o, .ty = t, .a = x, .b = y });
    }

    pub fn unary(self: *Builder, o: Op, x: Value) Error!Value {
        return self.emit(.{ .op = o, .ty = self.same(x), .a = x });
    }

    pub fn icmp(self: *Builder, cond: op_mod.IntCond, x: Value, y: Value) Error!Value {
        return self.emit(.{ .op = .icmp, .ty = self.bitsOf(x), .aux = @backingInt(cond), .a = x, .b = y });
    }

    pub fn fcmp(self: *Builder, cond: op_mod.FloatCond, x: Value, y: Value) Error!Value {
        return self.emit(.{ .op = .fcmp, .ty = self.bitsOf(x), .aux = @backingInt(cond), .a = x, .b = y });
    }

    fn bitsOf(self: *const Builder, x: Value) Type {
        const t = self.typeOf(x) orelse return pending;
        return t.withElement(.i1);
    }

    pub fn splat(self: *Builder, t: Type, x: Value) Error!Value {
        return self.emit(.{ .op = .splat, .ty = t, .a = x });
    }

    pub fn extract(self: *Builder, x: Value, lane: u8) Error!Value {
        const t = if (self.typeOf(x)) |v| v.element() else pending;
        return self.emit(.{ .op = .extract, .ty = t, .aux = lane, .a = x });
    }

    pub fn insert(self: *Builder, x: Value, y: Value, lane: u8) Error!Value {
        return self.emit(.{ .op = .insert, .ty = self.same(x), .aux = lane, .a = x, .b = y });
    }

    pub fn shuffle(self: *Builder, t: Type, lhs: Value, rhs: Value, mask: []const u8) Error!Value {
        std.debug.assert(t.isVector() and mask.len == t.lanes());
        const offset = try self.words(&.{ lhs, rhs });
        const n = function_mod.Function.shuffleMaskWords(t.lanes());
        for (0..n) |w| {
            var packed_word: u32 = 0;
            for (0..4) |b| {
                const idx = w * 4 + b;
                if (idx < mask.len) packed_word |= @as(u32, mask[idx]) << @intCast(b * 8);
            }
            try self.word(packed_word);
        }
        return self.emit(.{ .op = .shuffle, .ty = t, .a = offset, .b = 2 });
    }

    pub fn reduce(self: *Builder, kind: op_mod.ReduceKind, x: Value) Error!Value {
        const t = if (self.typeOf(x)) |v| v.element() else pending;
        return self.emit(.{ .op = .reduce, .ty = t, .aux = @backingInt(kind), .a = x });
    }

    pub fn bitmask(self: *Builder, t: Type, x: Value) Error!Value {
        return self.emit(.{ .op = .bitmask, .ty = t, .a = x });
    }

    pub fn select(self: *Builder, c: Value, x: Value, y: Value) Error!Value {
        return self.emit(.{ .op = .select, .ty = self.same(x), .a = try self.words(&.{ c, x, y }), .b = 3 });
    }

    pub fn fma(self: *Builder, x: Value, y: Value, z: Value) Error!Value {
        return self.emit(.{ .op = .fma, .ty = self.same(x), .a = try self.words(&.{ x, y, z }), .b = 3 });
    }

    pub fn convert(self: *Builder, o: Op, t: Type, x: Value) Error!Value {
        return self.emit(.{ .op = o, .ty = t, .a = x });
    }

    pub fn slotAddr(self: *Builder, s: SlotId) Error!Value {
        return self.emit(.{ .op = .slot_addr, .ty = .ptr, .a = s });
    }

    pub fn symbolAddr(self: *Builder, s: SymbolId) Error!Value {
        return self.emit(.{ .op = .symbol_addr, .ty = .ptr, .a = s });
    }

    pub fn tlsAddr(self: *Builder, s: SymbolId) Error!Value {
        return self.emit(.{ .op = .tls_addr, .ty = .ptr, .a = s });
    }

    pub fn frameAddr(self: *Builder) Error!Value {
        return self.emit(.{ .op = .frame_addr, .ty = .ptr });
    }

    pub fn ptrAdd(self: *Builder, p: Value, offset: Value) Error!Value {
        return self.emit(.{ .op = .ptr_add, .ty = .ptr, .a = p, .b = offset });
    }

    pub fn load(self: *Builder, t: Type, addr: Value, flags: MemFlags) Error!Value {
        if (t == .ptr and self.module.address_bytes == 4) {
            const cell = try self.emit(.{ .op = .load, .ty = .i32, .aux = @bitCast(flags), .a = addr });
            return self.convert(.int_to_ptr, .ptr, try self.convert(.zext, .i64, cell));
        }
        return self.emit(.{ .op = .load, .ty = t, .aux = @bitCast(flags), .a = addr });
    }

    pub fn loadNarrow(self: *Builder, t: Type, memory: Type, addr: Value, flags: MemFlags) Error!Value {
        return self.emit(.{ .op = .load, .ty = t, .aux = @bitCast(flags), .a = addr, .b = @backingInt(memory) });
    }

    pub fn store(self: *Builder, value: Value, addr: Value, flags: MemFlags) Error!void {
        if (self.module.address_bytes == 4 and self.typeOf(value) == .ptr) {
            const cell = try self.convert(.trunc, .i32, try self.convert(.ptr_to_int, .i64, value));
            _ = try self.emit(.{ .op = .store, .ty = .none, .aux = @bitCast(flags), .a = cell, .b = addr });
            return;
        }
        _ = try self.emit(.{ .op = .store, .ty = .none, .aux = @bitCast(flags), .a = value, .b = addr });
    }

    pub fn storeNarrow(self: *Builder, value: Value, addr: Value, memory: Type, flags: MemFlags) Error!void {
        _ = try self.emit(.{ .op = .store, .ty = memory, .aux = @bitCast(flags), .a = value, .b = addr });
    }

    pub fn guardedBinary(self: *Builder, o: Op, x: Value, y: Value) Error!Value {
        return self.emit(.{ .op = o, .ty = self.same(x), .aux = op_mod.guarded, .a = x, .b = y });
    }

    pub fn guardedConvert(self: *Builder, o: Op, t: Type, x: Value) Error!Value {
        return self.emit(.{ .op = o, .ty = t, .aux = op_mod.guarded, .a = x });
    }

    pub fn atomicRmw(self: *Builder, rmw: op_mod.Rmw, ordering: Ordering, addr: Value, value: Value) Error!Value {
        const flags: op_mod.RmwFlags = .{ .rmw = rmw, .ordering = ordering };
        return self.emit(.{ .op = .atomic_rmw, .ty = self.same(value), .aux = @bitCast(flags), .a = addr, .b = value });
    }

    pub fn cmpxchg(self: *Builder, addr: Value, expected: Value, replacement: Value, success: Ordering, failure: Ordering) Error!Value {
        const flags: op_mod.CasFlags = .{ .success = success, .failure = failure };
        return self.emit(.{ .op = .cmpxchg, .ty = self.same(expected), .aux = @bitCast(flags), .a = try self.words(&.{ addr, expected, replacement }), .b = 3 });
    }

    pub fn fence(self: *Builder, ordering: Ordering) Error!void {
        _ = try self.emit(.{ .op = .fence, .ty = .none, .aux = @backingInt(ordering) });
    }

    pub fn prefetch(self: *Builder, addr: Value, flags: op_mod.PrefetchFlags) Error!void {
        _ = try self.emit(.{ .op = .prefetch, .ty = .none, .aux = @bitCast(flags), .a = addr });
    }

    pub fn memCopy(self: *Builder, dst: Value, src: Value, len: Value, align_log2: u3) Error!void {
        const flags: MemFlags = .{ .align_log2 = align_log2 };
        _ = try self.emit(.{ .op = .mem_copy, .ty = .none, .aux = @bitCast(flags), .a = try self.words(&.{ dst, src, len }), .b = 3 });
    }

    pub fn memCopyDisjoint(self: *Builder, dst: Value, src: Value, len: Value, align_log2: u3) Error!void {
        const flags: MemFlags = .{ .align_log2 = align_log2, .sign = true };
        _ = try self.emit(.{ .op = .mem_copy, .ty = .none, .aux = @bitCast(flags), .a = try self.words(&.{ dst, src, len }), .b = 3 });
    }

    pub fn memSet(self: *Builder, dst: Value, byte: Value, len: Value, align_log2: u3) Error!void {
        const flags: MemFlags = .{ .align_log2 = align_log2 };
        _ = try self.emit(.{ .op = .mem_set, .ty = .none, .aux = @bitCast(flags), .a = try self.words(&.{ dst, byte, len }), .b = 3 });
    }

    fn callType(self: *const Builder, sig: SigId) Type {
        if (sig >= self.module.signatures.items.len) return .none;
        const results = self.module.sig(sig).results;
        return switch (results.len) {
            0 => .none,
            1 => results[0].ty,
            else => .multi,
        };
    }

    fn projections(self: *Builder, call_inst: Value, sig: SigId) Error!void {
        if (self.callType(sig) != .multi) return;
        for (self.module.sig(sig).results, 0..) |r, k| {
            _ = try self.emit(.{ .op = .proj, .ty = r.ty, .a = call_inst, .b = @intCast(k) });
        }
    }

    fn callWords(self: *Builder, header: u32, first: ?Value, args: []const Value) Error!u32 {
        const offset = try self.words(&.{header});
        if (first) |v| try self.word(v);
        try self.extra.appendSlice(self.gpa, args);
        return offset;
    }

    fn symbolSig(self: *const Builder, callee: SymbolId) SigId {
        if (callee >= self.module.symbols.items.len) return none;
        return self.module.symbols.items[callee].sig;
    }

    pub fn call(self: *Builder, callee: SymbolId, args: []const Value) Error!Value {
        const sig = self.symbolSig(callee);
        const offset = try self.callWords(callee, null, args);
        const id = try self.emit(.{ .op = .call, .ty = self.callType(sig), .a = offset, .b = @intCast(args.len) });
        try self.projections(id, sig);
        return id;
    }

    pub fn callIndirect(self: *Builder, sig: SigId, target: Value, args: []const Value) Error!Value {
        const offset = try self.callWords(sig, target, args);
        const id = try self.emit(.{ .op = .call_indirect, .ty = self.callType(sig), .a = offset, .b = @intCast(args.len + 1) });
        try self.projections(id, sig);
        return id;
    }

    pub fn result(self: *const Builder, call_inst: Value, k: u32) Value {
        return if (self.insts.items(.ty)[call_inst] == .multi) call_inst + 1 + k else call_inst;
    }

    pub fn setCallFlags(self: *Builder, id: Value, flags: op_mod.CallFlags) void {
        self.insts.items(.aux)[id] = @bitCast(flags);
    }

    pub fn tailCall(self: *Builder, callee: SymbolId, args: []const Value) Error!void {
        const offset = try self.callWords(callee, null, args);
        _ = try self.emit(.{ .op = .tail_call, .ty = .none, .a = offset, .b = @intCast(args.len) });
    }

    pub fn tailCallIndirect(self: *Builder, sig: SigId, target: Value, args: []const Value) Error!void {
        const offset = try self.callWords(sig, target, args);
        _ = try self.emit(.{ .op = .tail_call_indirect, .ty = .none, .a = offset, .b = @intCast(args.len + 1) });
    }

    pub fn intrinsic(self: *Builder, o: Op, args: []const Value) Error!Value {
        const t: Type = if (self.module.intrinsicInfo(o)) |d| d.result else .none;
        return self.emit(.{ .op = o, .ty = t, .a = try self.words(args), .b = @intCast(args.len) });
    }

    pub fn br(self: *Builder, t: Target) Error!void {
        const offset: u32 = @intCast(self.extra.items.len);
        try self.edge(t);
        _ = try self.emit(.{ .op = .br, .ty = .none, .a = offset });
    }

    pub fn condBr(self: *Builder, c: Value, then: Target, otherwise: Target) Error!void {
        const offset: u32 = @intCast(self.extra.items.len);
        try self.edge(then);
        try self.edge(otherwise);
        _ = try self.emit(.{ .op = .cond_br, .ty = .none, .a = c, .b = offset });
    }

    pub fn switch_(self: *Builder, x: Value, default: Target, cases: []const Case) Error!void {
        const offset: u32 = @intCast(self.extra.items.len);
        try self.word(@intCast(cases.len));
        try self.edge(default);
        for (cases) |c| {
            try self.word(@truncate(c.value));
            try self.word(@truncate(c.value >> 32));
            try self.edge(c.target);
        }
        _ = try self.emit(.{ .op = .@"switch", .ty = .none, .a = x, .b = offset });
    }

    pub fn ret(self: *Builder, values: []const Value) Error!void {
        _ = try self.emit(.{ .op = .ret, .ty = .none, .a = try self.words(values), .b = @intCast(values.len) });
    }

    pub fn trap(self: *Builder, code: u32) Error!void {
        _ = try self.emit(.{ .op = .trap, .ty = .none, .a = code });
    }

    pub fn unreachable_(self: *Builder) Error!void {
        _ = try self.emit(.{ .op = .@"unreachable", .ty = .none });
    }

    fn infer(self: *const Builder, i: Value) ?Type {
        const o = self.insts.items(.op)[i];
        const a = self.insts.items(.a)[i];
        const extra = self.extra.items;
        return switch (o.family()) {
            .int_binary, .int_unary, .float_binary, .float_unary, .insert => self.typeOf(a),
            .icmp, .fcmp => if (self.typeOf(a)) |t| t.withElement(.i1) else null,
            .extract, .reduce => if (self.typeOf(a)) |t| t.element() else null,
            .select, .fma, .cmpxchg => self.typeOf(extra[a + @intFromBool(o != .fma)]),
            .atomic_rmw => self.typeOf(self.insts.items(.b)[i]),
            else => null,
        };
    }

    pub fn finish(self: *Builder) Error!Function {
        return self.finishWith(self.gpa);
    }

    fn prepareFinish(self: *Builder) Error!void {
        if (self.current != none and !self.blocks.items[self.current].terminated) return error.BlockNeverStarted;
        for (self.blocks.items) |s| {
            if (s.first == none or !s.terminated) return error.BlockNeverStarted;
        }
        while (self.pending.items.len != 0) {
            var kept: usize = 0;
            for (self.pending.items) |i| {
                if (self.infer(i)) |t| {
                    self.insts.items(.ty)[i] = t;
                } else {
                    self.pending.items[kept] = i;
                    kept += 1;
                }
            }
            if (kept == self.pending.items.len) return error.UnresolvedType;
            self.pending.items.len = kept;
        }
        if (self.facts.items.len > 1) {
            std.mem.sort(fact_mod.Stated, self.facts.items, {}, struct {
                fn less(_: void, x: fact_mod.Stated, y: fact_mod.Stated) bool {
                    return x.value < y.value;
                }
            }.less);
        }
    }

    pub fn finishWith(self: *Builder, out_gpa: Allocator) Error!Function {
        try self.prepareFinish();
        const rank = try self.gpa.alloc(BlockId, self.blocks.items.len);
        defer self.gpa.free(rank);
        for (self.order.items, 0..) |id, position| rank[id] = @intCast(position);
        const blocks = try out_gpa.alloc(Block, self.order.items.len);
        errdefer out_gpa.free(blocks);
        for (self.order.items, blocks) |id, *out| {
            const s = self.blocks.items[id];
            out.* = .{ .first = s.first, .count = s.count, .params = s.params, .cold = s.cold };
        }
        const extra = try out_gpa.dupe(u32, self.extra.items);
        errdefer out_gpa.free(extra);
        const slots = try out_gpa.dupe(Slot, self.slots.items);
        errdefer out_gpa.free(slots);
        const facts = try out_gpa.dupe(fact_mod.Stated, self.facts.items);
        errdefer out_gpa.free(facts);
        const locs: []const Loc = if (self.locs.items.len == 0) &.{} else located: {
            const all = try out_gpa.alloc(Loc, self.insts.len);
            @memset(all, 0);
            @memcpy(all[0..self.locs.items.len], self.locs.items);
            break :located all;
        };
        errdefer out_gpa.free(locs);
        var insts: std.MultiArrayList(Inst) = .{};
        try insts.resize(out_gpa, self.insts.len);
        const src_slice = self.insts.slice();
        const dst_slice = insts.slice();
        inline for (std.enums.values(std.MultiArrayList(Inst).Field)) |field| {
            @memcpy(dst_slice.items(field), src_slice.items(field));
        }
        var f: Function = .{ .sig = self.sig, .insts = insts.toOwnedSlice(), .extra = extra, .blocks = blocks, .slots = slots, .facts = facts, .locs = locs };
        for (blocks) |blk| {
            var it = f.successors(blk.terminator());
            while (it.left != 0) {
                const offset = it.at;
                _ = it.next();
                extra[offset] = rank[extra[offset]];
            }
        }
        self.current = none;
        return f;
    }

    pub fn finishInto(self: *Builder, out_gpa: Allocator, dst: *Function) Error!void {
        try self.prepareFinish();
        const rank = try self.gpa.alloc(BlockId, self.blocks.items.len);
        defer self.gpa.free(rank);
        for (self.order.items, 0..) |id, position| rank[id] = @intCast(position);

        try function_mod.assignInstructions(out_gpa, &dst.insts, self.insts.slice());

        const blocks = if (self.order.items.len == 0) blk: {
            if (dst.blocks.len != 0) out_gpa.free(@constCast(dst.blocks));
            break :blk @as([]Block, &.{});
        } else try out_gpa.realloc(@constCast(dst.blocks), self.order.items.len);
        for (self.order.items, blocks) |id, *out| {
            const s = self.blocks.items[id];
            out.* = .{ .first = s.first, .count = s.count, .params = s.params, .cold = s.cold };
        }
        dst.blocks = blocks;

        const extra = if (self.extra.items.len == 0) blk: {
            if (dst.extra.len != 0) out_gpa.free(@constCast(dst.extra));
            break :blk @as([]u32, &.{});
        } else blk: {
            const held = try out_gpa.realloc(@constCast(dst.extra), self.extra.items.len);
            @memcpy(held, self.extra.items);
            break :blk held;
        };
        dst.extra = extra;

        if (self.slots.items.len == 0) {
            if (dst.slots.len != 0) {
                out_gpa.free(@constCast(dst.slots));
                dst.slots = &.{};
            }
        } else {
            const held = try out_gpa.realloc(@constCast(dst.slots), self.slots.items.len);
            @memcpy(held, self.slots.items);
            dst.slots = held;
        }

        if (self.facts.items.len == 0) {
            if (dst.facts.len != 0) {
                out_gpa.free(@constCast(dst.facts));
                dst.facts = &.{};
            }
        } else {
            const held = try out_gpa.realloc(@constCast(dst.facts), self.facts.items.len);
            @memcpy(held, self.facts.items);
            dst.facts = held;
        }

        if (self.locs.items.len == 0) {
            if (dst.locs.len != 0) {
                out_gpa.free(@constCast(dst.locs));
                dst.locs = &.{};
            }
        } else {
            const held = try out_gpa.realloc(@constCast(dst.locs), self.insts.len);
            @memset(held, 0);
            @memcpy(held[0..self.locs.items.len], self.locs.items);
            dst.locs = held;
        }

        dst.sig = self.sig;
        for (blocks) |blk| {
            var it = dst.successors(blk.terminator());
            while (it.left != 0) {
                const offset = it.at;
                _ = it.next();
                extra[offset] = rank[extra[offset]];
            }
        }
        self.current = none;
    }
};
