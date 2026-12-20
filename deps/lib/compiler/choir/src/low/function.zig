const std = @import("std");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const fact_mod = @import("fact/root.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Op = op_mod.Op;
const Module = module_mod.Module;
const SigId = module_mod.SigId;
const SymbolId = module_mod.SymbolId;
const Fact = fact_mod.Fact;
const Stated = fact_mod.Stated;

pub const none: u32 = std.math.maxInt(u32);

pub const Value = u32;
pub const BlockId = u32;
pub const SlotId = u32;
pub const Loc = u32;

pub const Inst = struct {
    op: Op,
    ty: Type,
    aux: u8 = 0,
    a: u32 = 0,
    b: u32 = 0,
};

const Instructions = std.MultiArrayList(Inst);

pub fn assignInstructions(gpa: Allocator, dst: *Instructions.Slice, src: Instructions.Slice) Allocator.Error!void {
    var insts = dst.toMultiArrayList();
    if (src.len > insts.capacity) {
        insts.len = 0;
        try insts.setCapacity(gpa, src.len);
    } else if (insts.capacity >= 64 and src.len * 2 < insts.capacity) {
        const bytes: []align(@alignOf(Inst)) u8 = @alignCast(insts.bytes[0..Instructions.capacityInBytes(insts.capacity)]);
        if (gpa.resize(bytes, Instructions.capacityInBytes(src.len))) insts.capacity = src.len;
    }
    insts.len = src.len;
    dst.* = insts.slice();
    inline for (std.enums.values(Instructions.Field)) |field| {
        @memcpy(dst.items(field), src.items(field));
    }
}

pub const Block = struct {
    first: u32,
    count: u32,
    params: u16,
    cold: bool = false,

    pub fn end(self: Block) u32 {
        return self.first + self.count;
    }

    pub fn terminator(self: Block) u32 {
        return self.first + self.count - 1;
    }
};

pub const Slot = struct {
    size: u32,
    align_log2: u8,
};

pub const Edge = struct {
    block: BlockId,
    args: []const Value,
};

pub const Function = struct {
    sig: SigId,
    insts: std.MultiArrayList(Inst).Slice,
    extra: []const u32,
    blocks: []const Block,
    slots: []const Slot,
    facts: []const Stated = &.{},
    locs: []const Loc = &.{},

    pub fn deinit(self: *Function, gpa: Allocator) void {
        self.insts.deinit(gpa);
        gpa.free(self.extra);
        gpa.free(self.blocks);
        gpa.free(self.slots);
        gpa.free(self.facts);
        gpa.free(self.locs);
        self.* = undefined;
    }

    pub fn release(self: *Function, gpa: Allocator) void {
        self.deinit(gpa);
        var insts: std.MultiArrayList(Inst) = .{};
        self.* = .{
            .sig = none,
            .insts = insts.slice(),
            .extra = &.{},
            .blocks = &.{},
            .slots = &.{},
        };
    }

    pub fn loc(self: *const Function, i: Value) Loc {
        return if (self.locs.len == 0) 0 else self.locs[i];
    }

    pub fn assign(self: *Function, gpa: Allocator, from: *const Function) Allocator.Error!void {
        try assignInstructions(gpa, &self.insts, from.insts);
        inline for (.{ "extra", "blocks", "slots", "facts", "locs" }) |name| {
            const src_slice = @field(from, name);
            const cur_slice = @field(self, name);
            if (src_slice.len == 0) {
                if (cur_slice.len != 0) {
                    gpa.free(@constCast(cur_slice));
                    @field(self, name) = &.{};
                }
            } else {
                const held = try gpa.realloc(@constCast(cur_slice), src_slice.len);
                @memcpy(held, src_slice);
                @field(self, name) = held;
            }
        }
        self.sig = from.sig;
    }

    pub fn instCount(self: *const Function) u32 {
        return @intCast(self.insts.len);
    }

    pub fn op(self: *const Function, i: Value) Op {
        return self.insts.items(.op)[i];
    }

    pub fn ty(self: *const Function, i: Value) Type {
        return self.insts.items(.ty)[i];
    }

    pub fn vectored(self: *const Function) bool {
        for (self.insts.items(.ty)) |t| if (t.isVector()) return true;
        return false;
    }

    pub fn aux(self: *const Function, i: Value) u8 {
        return self.insts.items(.aux)[i];
    }

    pub fn a(self: *const Function, i: Value) u32 {
        return self.insts.items(.a)[i];
    }

    pub fn b(self: *const Function, i: Value) u32 {
        return self.insts.items(.b)[i];
    }

    pub fn inst(self: *const Function, i: Value) Inst {
        return self.insts.get(i);
    }

    pub fn block(self: *const Function, id: BlockId) Block {
        return self.blocks[id];
    }

    pub fn blockCount(self: *const Function) u32 {
        return @intCast(self.blocks.len);
    }

    pub fn terminator(self: *const Function, id: BlockId) Value {
        return self.blocks[id].terminator();
    }

    pub fn coldAbort(self: *const Function, id: BlockId) bool {
        if (!self.blocks[id].cold) return false;
        return switch (self.op(self.terminator(id))) {
            .trap, .@"unreachable" => true,
            else => false,
        };
    }

    pub fn fact(self: *const Function, v: Value) ?Fact {
        var lo: usize = 0;
        var hi: usize = self.facts.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (self.facts[mid].value < v) lo = mid + 1 else hi = mid;
        }
        if (lo < self.facts.len and self.facts[lo].value == v) return self.facts[lo].fact;
        return null;
    }

    pub fn iconstValue(self: *const Function, i: Value) u64 {
        return @as(u64, self.a(i)) | (@as(u64, self.b(i)) << 32);
    }

    pub fn iconstSigned(self: *const Function, i: Value) i64 {
        return signExtend(self.iconstValue(i), self.ty(i));
    }

    pub fn fconstBits(self: *const Function, i: Value) u64 {
        return self.iconstValue(i);
    }

    pub fn callFlags(self: *const Function, i: Value) op_mod.CallFlags {
        return @bitCast(self.aux(i));
    }

    pub fn memFlags(self: *const Function, i: Value) op_mod.MemFlags {
        return @bitCast(self.aux(i));
    }

    pub fn memoryType(self: *const Function, i: Value) Type {
        return switch (self.op(i)) {
            .load => if (self.b(i) == 0) self.ty(i) else @fromBackingInt(@intCast(self.b(i))),
            .store => if (self.ty(i) == .none) self.ty(self.a(i)) else self.ty(i),
            else => self.ty(i),
        };
    }

    pub fn isGuarded(self: *const Function, i: Value) bool {
        return op_mod.guardable(self.op(i)) and self.aux(i) & op_mod.guarded != 0;
    }

    pub fn intCond(self: *const Function, i: Value) op_mod.IntCond {
        return @fromBackingInt(@intCast(self.aux(i)));
    }

    pub fn floatCond(self: *const Function, i: Value) op_mod.FloatCond {
        return @fromBackingInt(@intCast(self.aux(i)));
    }

    pub fn reduceKind(self: *const Function, i: Value) op_mod.ReduceKind {
        return @fromBackingInt(@intCast(self.aux(i)));
    }

    pub fn shuffleMaskWords(lanes: u8) u32 {
        return (@as(u32, lanes) + 3) / 4;
    }

    pub fn shuffleLane(self: *const Function, i: Value, k: u8) u8 {
        const w = self.extra[self.a(i) + 2 + k / 4];
        return @truncate(w >> @intCast((k % 4) * 8));
    }

    pub fn extraTail(self: *const Function, i: Value) []const u32 {
        if (self.op(i) == .shuffle) {
            const n = shuffleMaskWords(self.ty(i).lanes());
            return self.extra[self.a(i) + 2 ..][0..n];
        }
        return &.{};
    }

    pub fn callee(self: *const Function, i: Value) SymbolId {
        return self.extra[self.a(i)];
    }

    pub fn callSig(self: *const Function, m: *const Module, i: Value) SigId {
        return switch (self.op(i)) {
            .call, .tail_call => m.symbols.items[self.callee(i)].sig,
            else => self.extra[self.a(i)],
        };
    }

    pub fn operandCount(self: *const Function, i: Value) u32 {
        const o = self.op(i);
        if (!o.isCore()) return self.b(i);
        return switch (o.shape()) {
            .leaf, .br => 0,
            .unary, .proj, .cond_br, .switch_ => 1,
            .binary => 2,
            .list, .call => self.b(i),
        };
    }

    pub fn operand(self: *const Function, i: Value, k: u32) Value {
        const o = self.op(i);
        if (!o.isCore()) return self.extra[self.a(i) + k];
        return switch (o.shape()) {
            .unary, .proj, .cond_br, .switch_ => self.a(i),
            .binary => if (k == 0) self.a(i) else self.b(i),
            .list => self.extra[self.a(i) + k],
            .call => self.extra[self.a(i) + 1 + k],
            .leaf, .br => unreachable,
        };
    }

    pub fn operandList(self: *const Function, i: Value) []const Value {
        const o = self.op(i);
        if (!o.isCore()) return self.extra[self.a(i)..][0..self.b(i)];
        return switch (o.shape()) {
            .list => self.extra[self.a(i)..][0..self.b(i)],
            .call => self.extra[self.a(i) + 1 ..][0..self.b(i)],
            else => unreachable,
        };
    }

    fn edgeStart(self: *const Function, i: Value) u32 {
        return switch (self.op(i)) {
            .br => self.a(i),
            .cond_br => self.b(i),
            .@"switch" => self.b(i) + 1,
            else => unreachable,
        };
    }

    pub fn succCount(self: *const Function, i: Value) u32 {
        return switch (self.op(i)) {
            .br => 1,
            .cond_br => 2,
            .@"switch" => self.extra[self.b(i)] + 1,
            else => 0,
        };
    }

    pub fn edgeAt(self: *const Function, at: u32) Edge {
        return .{ .block = self.extra[at], .args = self.extra[at + 2 ..][0..self.extra[at + 1]] };
    }

    pub fn switchCaseValueAtEdge(self: *const Function, edge_at: u32) u64 {
        return @as(u64, self.extra[edge_at - 2]) | (@as(u64, self.extra[edge_at - 1]) << 32);
    }

    fn edgeWords(self: *const Function, at: u32) u32 {
        return 2 + self.extra[at + 1];
    }

    pub fn succ(self: *const Function, i: Value, k: u32) Edge {
        var at = self.edgeStart(i);
        if (self.op(i) == .@"switch") {
            if (k != 0) {
                at += self.edgeWords(at);
                var n: u32 = 1;
                while (true) : (n += 1) {
                    at += 2;
                    if (n == k) break;
                    at += self.edgeWords(at);
                }
            }
            return self.edgeAt(at);
        }
        var n: u32 = 0;
        while (n < k) : (n += 1) at += self.edgeWords(at);
        return self.edgeAt(at);
    }

    pub fn caseValue(self: *const Function, i: Value, k: u32) u64 {
        var at = self.edgeStart(i);
        at += self.edgeWords(at);
        var n: u32 = 0;
        while (n < k) : (n += 1) at += 2 + self.edgeWords(at + 2);
        return @as(u64, self.extra[at]) | (@as(u64, self.extra[at + 1]) << 32);
    }

    pub const SwitchCase = struct {
        value: u64,
        edge: Edge,
    };

    pub const SwitchCases = struct {
        f: *const Function,
        at: u32,
        left: u32,

        pub fn next(self: *SwitchCases) ?SwitchCase {
            if (self.left == 0) return null;
            self.left -= 1;
            const value = @as(u64, self.f.extra[self.at]) | (@as(u64, self.f.extra[self.at + 1]) << 32);
            const e = self.f.edgeAt(self.at + 2);
            self.at += 4 + @as(u32, @intCast(e.args.len));
            return .{ .value = value, .edge = e };
        }
    };

    pub fn switchCases(self: *const Function, i: Value) SwitchCases {
        const count = self.extra[self.b(i)];
        const def_at = self.b(i) + 1;
        return .{ .f = self, .at = def_at + self.edgeWords(def_at), .left = count };
    }

    pub const Successors = struct {
        f: *const Function,
        at: u32,
        left: u32,
        switch_: bool,

        pub fn next(self: *Successors) ?Edge {
            if (self.left == 0) return null;
            self.left -= 1;
            const e = self.f.edgeAt(self.at);
            self.at += 2 + @as(u32, @intCast(e.args.len));
            if (self.switch_ and self.left != 0) self.at += 2;
            return e;
        }
    };

    pub fn successors(self: *const Function, i: Value) Successors {
        const n = self.succCount(i);
        return .{ .f = self, .at = if (n == 0) 0 else self.edgeStart(i), .left = n, .switch_ = self.op(i) == .@"switch" };
    }

    pub const Operands = struct {
        inline_vals: [2]Value = .{ 0, 0 },
        inline_len: u8 = 0,
        inline_pos: u8 = 0,
        slice: []const Value = &.{},

        pub fn next(self: *Operands) ?Value {
            if (self.inline_pos < self.inline_len) {
                const v = self.inline_vals[self.inline_pos];
                self.inline_pos += 1;
                return v;
            }
            if (self.slice.len != 0) {
                const v = self.slice[0];
                self.slice = self.slice[1..];
                return v;
            }
            return null;
        }
    };

    pub fn operands(self: *const Function, i: Value) Operands {
        const o = self.op(i);
        if (!o.isCore()) return .{ .slice = self.extra[self.a(i)..][0..self.b(i)] };
        return switch (o.shape()) {
            .leaf, .br => .{},
            .unary, .proj, .cond_br, .switch_ => .{ .inline_vals = .{ self.a(i), 0 }, .inline_len = 1 },
            .binary => .{ .inline_vals = .{ self.a(i), self.b(i) }, .inline_len = 2 },
            .list => .{ .slice = self.extra[self.a(i)..][0..self.b(i)] },
            .call => .{ .slice = self.extra[self.a(i) + 1 ..][0..self.b(i)] },
        };
    }

    pub const Uses = struct {
        inline_vals: [2]Value = .{ 0, 0 },
        inline_len: u8 = 0,
        inline_pos: u8 = 0,
        slice: []const Value = &.{},
        succs: Successors = .{ .f = undefined, .at = 0, .left = 0, .switch_ = false },

        pub fn next(self: *Uses) ?Value {
            if (self.inline_pos < self.inline_len) {
                const v = self.inline_vals[self.inline_pos];
                self.inline_pos += 1;
                return v;
            }
            if (self.slice.len != 0) {
                const v = self.slice[0];
                self.slice = self.slice[1..];
                return v;
            }
            while (self.succs.left != 0) {
                const e = self.succs.next().?;
                if (e.args.len != 0) {
                    self.slice = e.args[1..];
                    return e.args[0];
                }
            }
            return null;
        }
    };

    pub fn uses(self: *const Function, i: Value) Uses {
        const o = self.op(i);
        if (!o.isCore()) return .{ .slice = self.extra[self.a(i)..][0..self.b(i)] };
        return switch (o.shape()) {
            .leaf => .{},
            .unary, .proj => .{ .inline_vals = .{ self.a(i), 0 }, .inline_len = 1 },
            .binary => .{ .inline_vals = .{ self.a(i), self.b(i) }, .inline_len = 2 },
            .list => .{ .slice = self.extra[self.a(i)..][0..self.b(i)] },
            .call => .{ .slice = self.extra[self.a(i) + 1 ..][0..self.b(i)] },
            .br => .{ .succs = .{ .f = self, .at = self.a(i), .left = 1, .switch_ = false } },
            .cond_br => .{ .inline_vals = .{ self.a(i), 0 }, .inline_len = 1, .succs = .{ .f = self, .at = self.b(i), .left = 2, .switch_ = false } },
            .switch_ => .{ .inline_vals = .{ self.a(i), 0 }, .inline_len = 1, .succs = .{ .f = self, .at = self.b(i) + 1, .left = self.extra[self.b(i)] + 1, .switch_ = true } },
        };
    }

    pub fn useCounts(self: *const Function, gpa: Allocator) Allocator.Error![]u32 {
        const counts = try gpa.alloc(u32, self.insts.len);
        @memset(counts, 0);
        const ops = self.insts.items(.op);
        const as = self.insts.items(.a);
        const bs = self.insts.items(.b);
        const extra = self.extra;
        for (ops, as, bs, 0..) |o, a_val, b_val, i| {
            if (!o.isCore()) {
                for (extra[a_val..][0..b_val]) |v| counts[v] += 1;
                continue;
            }
            switch (o.shape()) {
                .leaf => {},
                .unary, .proj => {
                    counts[a_val] += 1;
                },
                .binary => {
                    counts[a_val] += 1;
                    counts[b_val] += 1;
                },
                .list => {
                    for (extra[a_val..][0..b_val]) |v| counts[v] += 1;
                },
                .call => {
                    for (extra[a_val + 1 ..][0..b_val]) |v| counts[v] += 1;
                },
                .br => {
                    const e = self.edgeAt(a_val);
                    for (e.args) |v| counts[v] += 1;
                },
                .cond_br, .switch_ => {
                    counts[a_val] += 1;
                    var sit = self.successors(@intCast(i));
                    while (sit.next()) |e| {
                        for (e.args) |v| counts[v] += 1;
                    }
                },
            }
        }
        return counts;
    }

    pub fn bytes(self: *const Function) usize {
        const per_inst = @sizeOf(Op) + @sizeOf(Type) + 1 + 4 + 4;
        return self.insts.len * per_inst + self.extra.len * 4 + self.blocks.len * @sizeOf(Block) + self.slots.len * @sizeOf(Slot) + self.facts.len * @sizeOf(Stated) + self.locs.len * @sizeOf(Loc);
    }

    pub fn eql(x: *const Function, mx: *const Module, y: *const Function, my: *const Module) bool {
        if (!module_mod.sigEql(mx, x.sig, my, y.sig)) return false;
        if (x.insts.len != y.insts.len or x.extra.len != y.extra.len or x.blocks.len != y.blocks.len or x.slots.len != y.slots.len or x.facts.len != y.facts.len) return false;
        for (x.facts, y.facts) |p, q| {
            if (p.value != q.value or !p.fact.eql(q.fact)) return false;
        }
        for (x.blocks, y.blocks) |p, q| {
            if (p.first != q.first or p.count != q.count or p.params != q.params or p.cold != q.cold) return false;
        }
        for (x.slots, y.slots) |p, q| {
            if (p.size != q.size or p.align_log2 != q.align_log2) return false;
        }
        inline for (.{ .op, .ty, .aux, .a, .b }) |field| {
            if (!std.mem.eql(@FieldType(Inst, @tagName(field)), x.insts.items(field), y.insts.items(field))) return false;
        }
        for (x.extra, y.extra, 0..) |p, q, at| {
            if (p == q) continue;
            if (!x.sigWordAt(@intCast(at))) return false;
            if (!module_mod.sigEql(mx, p, my, q)) return false;
        }
        return true;
    }

    fn sigWordAt(self: *const Function, at: u32) bool {
        for (0..self.insts.len) |i| {
            const o = self.op(@intCast(i));
            if ((o == .call_indirect or o == .tail_call_indirect) and self.a(@intCast(i)) == at) return true;
        }
        return false;
    }
};

pub fn signExtend(value: u64, t: Type) i64 {
    const n = t.bits();
    if (n == 0 or n >= 64) return @bitCast(value);
    const shift: u6 = @intCast(64 - n);
    return @as(i64, @bitCast(value << shift)) >> shift;
}
