const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const module_mod = @import("module.zig");
const function_mod = @import("function.zig");
const builder_mod = @import("builder.zig");
const dom = @import("dom.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Module = module_mod.Module;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const SlotId = function_mod.SlotId;
const Builder = builder_mod.Builder;
const none = function_mod.none;

pub const Error = builder_mod.Error;

pub const Report = struct {
    slots: u32 = 0,
    promoted: u32 = 0,
    addressed: u32 = 0,
    unset: u32 = 0,
    broken: u32 = 0,
    loads: u32 = 0,
    stores: u32 = 0,
    inserts: u32 = 0,
    params: u32 = 0,
    copies: u32 = 0,
    sets: u32 = 0,

    pub fn add(self: *Report, other: Report) void {
        inline for (comptime std.meta.fieldNames(Report)) |name| @field(self, name) += @field(other, name);
    }
};

const unset: Value = none - 1;
const max_bulk_bytes: u32 = 128;
const max_bulk_pieces: u32 = 24;
const max_promote_rounds: u32 = 4;

const State = enum { unseen, held, addressed };

const Access = struct {
    inst: Value,
    block: BlockId,
    piece: u32,
    ref: Value = none,
};

const Cover = struct {
    start: u32,
    len: u32,
};

const RawKind = enum(u8) { load, store, copy, set };

const RawAccess = struct {
    inst: Value,
    block: BlockId,
    slot: SlotId,
    offset: u32,
    memory: Type = .none,
    len: u32 = 0,
    kind: RawKind,
};

const Piece = struct {
    slot: SlotId,
    offset: u32,
    memory: Type,
    has_store: bool,
    next: u32,
    absorbed: bool = false,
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

fn repeatByte(byte: u8, bytes: u8) u64 {
    var acc: u64 = 0;
    for (0..bytes) |k| acc |= @as(u64, byte) << @intCast(k * 8);
    return acc;
}

fn sameWidthPunnable(a: Type, b: Type) bool {
    if (a == .i1 or b == .i1) return false;
    if (a.isVector() and b.isVector()) {
        return a.element() != .i1 and b.element() != .i1 and a.bytes() == b.bytes();
    }
    if (a.isVector() or b.isVector()) return false;
    return a.bytes() == b.bytes() and (a.bytes() == 4 or a.bytes() == 8);
}

fn isTile(memory: Type) bool {
    if (memory.isVector() or memory == .i1) return false;
    return memory.bytes() == 1 or memory.bytes() == 2 or memory.bytes() == 4;
}

fn isCopyPiece(memory: Type) bool {
    if (memory.isVector() or memory == .i1) return false;
    const b = memory.bytes();
    return b == 1 or b == 2 or b == 4 or b == 8;
}

fn isScalarSubreadable(wide: Type, narrow: Type) bool {
    if (wide.isVector() or narrow.isVector()) return false;
    if (wide == .i1 or narrow == .i1) return false;
    const wb = wide.bytes();
    const nb = narrow.bytes();
    return (wb == 2 or wb == 4 or wb == 8) and (nb == 1 or nb == 2 or nb == 4) and nb < wb;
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

const Entering = struct {
    from: BlockId,
    k: u32,
};

const Phi = struct {
    block: BlockId,
    variable: u32,
    args: []Value,
    as: Value = none,
};

const Pass = struct {
    a: Allocator,
    f: *const Function,
    b: *Builder,
    tree: *const dom.Tree,
    slot_of: []SlotId,
    offset_of: []u32,
    piece_of: []u32,
    const_known: []bool,
    const_val: []u64,
    state: []State,
    head: []u32,
    pieces: std.ArrayList(Piece) = .empty,
    raw: std.ArrayList(RawAccess) = .empty,
    variable: []u32 = &.{},
    gone: []bool = &.{},
    accesses: std.ArrayList(Access) = .empty,
    cover_of: []u32,
    covers: std.ArrayList(Cover) = .empty,
    preds: []Entering = &.{},
    pred_start: []u32 = &.{},
    place_start: []u32 = &.{},
    place: []u32 = &.{},
    count: u32 = 0,
    last: []Value = &.{},
    last_gen: []u32 = &.{},
    in: []Value = &.{},
    in_gen: []u32 = &.{},
    poisoned: []bool = &.{},
    unwritten: []bool = &.{},
    memory_of: []Type = &.{},
    phis: std.ArrayList(Phi) = .empty,
    phis_of: []std.ArrayList(u32) = &.{},
    ref: []Value,
    map: []Value,
    fresh: []BlockId,
    scratch: std.ArrayList(u32) = .empty,
    copy_to_slot: bool = false,

    fn evalConst(self: *Pass, i: Value) void {
        const f = self.f;
        const t = f.ty(i);
        if (!t.isInt()) return;
        const m = t.mask();
        switch (f.op(i)) {
            .iconst => {
                self.const_known[i] = true;
                self.const_val[i] = f.iconstValue(i) & m;
            },
            .add, .sub, .mul, .@"and", .@"or", .xor, .shl, .lshr, .ashr => {
                const a_v = f.a(i);
                const b_v = f.b(i);
                if (!self.const_known[a_v] or !self.const_known[b_v]) return;
                const x = self.const_val[a_v] & m;
                const y = self.const_val[b_v] & m;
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
                }) & m;
                self.const_known[i] = true;
            },
            .zext, .sext, .trunc => {
                const a_v = f.a(i);
                const xt = f.ty(a_v);
                if (!xt.isInt() or !self.const_known[a_v]) return;
                const x = self.const_val[a_v] & xt.mask();
                self.const_val[i] = (switch (f.op(i)) {
                    .zext => x,
                    .trunc => x,
                    .sext => @as(u64, @bitCast(function_mod.signExtend(x, xt))),
                    else => unreachable,
                }) & m;
                self.const_known[i] = true;
            },
            else => {},
        }
    }

    fn recordAccess(self: *Pass, i: Value, blk: BlockId, address: Value, memory: Type, given: Type, is_store: bool) Allocator.Error!void {
        const f = self.f;
        const s = self.slot_of[address];
        if (self.state[s] == .addressed) return;
        const offset = self.offset_of[address];
        const end = @as(u64, offset) + memory.bytes();
        const flags = f.memFlags(i);
        const fits = given == memory or (given.isInt() and memory.isInt() and memory.bits() < given.bits());
        const plain = flags.ordering == .plain and !flags.@"volatile";
        const stated = !is_store and f.fact(i) != null;
        const aligned = f.slots[s].align_log2 >= flags.align_log2 and (offset & (flags.alignment() - 1)) == 0;
        if (!fits or !plain or stated or end > f.slots[s].size or !aligned) {
            self.state[s] = .addressed;
            return;
        }
        self.state[s] = .held;
        try self.raw.append(self.a, .{
            .inst = i,
            .block = blk,
            .slot = s,
            .offset = offset,
            .memory = memory,
            .kind = if (is_store) .store else .load,
        });
    }

    fn recordCopy(self: *Pass, i: Value, blk: BlockId) Allocator.Error!bool {
        const f = self.f;
        const vs = f.operandList(i);
        const dst_slot = self.slot_of[vs[0]];
        const src_slot = self.slot_of[vs[1]];
        if (src_slot == none or src_slot == dst_slot) return false;
        const flags = f.memFlags(i);
        if (flags.ordering != .plain or flags.@"volatile") return false;
        if (!self.const_known[vs[2]]) return false;
        const len = self.const_val[vs[2]];
        if (len == 0 or len > max_bulk_bytes) return false;
        const src_off = self.offset_of[vs[1]];
        if (@as(u64, src_off) + len > f.slots[src_slot].size) return false;
        if (dst_slot != none) self.state[dst_slot] = .addressed;
        if (self.state[src_slot] == .addressed) return true;
        self.state[src_slot] = .held;
        try self.raw.append(self.a, .{
            .inst = i,
            .block = blk,
            .slot = src_slot,
            .offset = src_off,
            .len = @intCast(len),
            .kind = .copy,
        });
        return true;
    }

    fn recordSet(self: *Pass, i: Value, blk: BlockId) Allocator.Error!bool {
        const f = self.f;
        const vs = f.operandList(i);
        const dst_slot = self.slot_of[vs[0]];
        if (dst_slot == none) return false;
        const flags = f.memFlags(i);
        if (flags.ordering != .plain or flags.@"volatile") return false;
        if (!self.const_known[vs[1]] or !self.const_known[vs[2]]) return false;
        const len = self.const_val[vs[2]];
        if (len == 0 or len > max_bulk_bytes) return false;
        const dst_off = self.offset_of[vs[0]];
        if (@as(u64, dst_off) + len > f.slots[dst_slot].size) return false;
        if (self.state[dst_slot] == .addressed) return true;
        self.state[dst_slot] = .held;
        try self.raw.append(self.a, .{
            .inst = i,
            .block = blk,
            .slot = dst_slot,
            .offset = dst_off,
            .len = @intCast(len),
            .kind = .set,
        });
        return true;
    }

    fn derived(self: *Pass, i: Value, delta: i64) void {
        const f = self.f;
        const s = self.slot_of[f.a(i)];
        const moved = std.math.add(i64, self.offset_of[f.a(i)], delta) catch -1;
        if (moved < 0 or moved > f.slots[s].size) {
            self.state[s] = .addressed;
            return;
        }
        self.slot_of[i] = s;
        self.offset_of[i] = @intCast(moved);
    }

    fn survey(self: *Pass) Allocator.Error!void {
        const f = self.f;
        for (f.facts) |stated| {
            const names = stated.fact.kind == .mem and stated.fact.object == .slot and stated.fact.id < f.slots.len;
            if (!names) continue;
            const own = f.op(stated.value) == .slot_addr and f.a(stated.value) == stated.fact.id;
            if (!own) self.state[stated.fact.id] = .addressed;
        }
        for (self.tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |n| {
                const i: Value = @intCast(n);
                self.evalConst(i);
                switch (f.op(i)) {
                    .slot_addr => {
                        self.slot_of[i] = f.a(i);
                        continue;
                    },
                    .ptr_add => if (self.slot_of[f.a(i)] != none and self.const_known[f.b(i)]) {
                        self.derived(i, @bitCast(self.const_val[f.b(i)]));
                        continue;
                    },
                    .load => if (self.slot_of[f.a(i)] != none) {
                        try self.recordAccess(i, blk, f.a(i), f.memoryType(i), f.ty(i), false);
                        continue;
                    },
                    .store => if (self.slot_of[f.b(i)] != none) {
                        if (self.slot_of[f.a(i)] != none) self.state[self.slot_of[f.a(i)]] = .addressed;
                        try self.recordAccess(i, blk, f.b(i), f.memoryType(i), f.ty(f.a(i)), true);
                        continue;
                    },
                    .mem_copy => if (try self.recordCopy(i, blk)) continue,
                    .mem_set => if (try self.recordSet(i, blk)) continue,
                    else => {},
                }
                var it = f.uses(i);
                while (it.next()) |u| {
                    if (self.slot_of[u] != none) self.state[self.slot_of[u]] = .addressed;
                }
            }
        }
        for (self.raw.items) |r| {
            if (r.kind != .store or self.state[r.slot] != .held) continue;
            const end = @as(u64, r.offset) + r.memory.bytes();
            var seen = self.head[r.slot];
            var found = false;
            var absorbs = false;
            while (seen != none) : (seen = self.pieces.items[seen].next) {
                const other = &self.pieces.items[seen];
                const oend = @as(u64, other.offset) + other.memory.bytes();
                if (other.offset == r.offset and other.memory.bytes() == r.memory.bytes()) {
                    if (other.memory != r.memory) {
                        if (sameWidthPunnable(other.memory, r.memory)) {
                            if (!other.memory.isVector()) other.memory = intOfBytes(r.memory.bytes());
                        } else {
                            self.state[r.slot] = .addressed;
                        }
                    }
                    found = true;
                    break;
                }
                if (r.offset >= other.offset and end <= oend) {
                    if (isScalarSubreadable(other.memory, r.memory)) {
                        other.memory = intOfBytes(other.memory.bytes());
                    } else {
                        self.state[r.slot] = .addressed;
                    }
                    found = true;
                    break;
                }
                if (other.offset >= r.offset and oend <= end and isScalarSubreadable(r.memory, other.memory)) {
                    absorbs = true;
                    continue;
                }
                if (r.offset < oend and other.offset < end) {
                    self.state[r.slot] = .addressed;
                    found = true;
                    break;
                }
            }
            if (found) continue;
            if (absorbs) {
                var link: *u32 = &self.head[r.slot];
                while (link.* != none) {
                    const other = &self.pieces.items[link.*];
                    if (other.offset >= r.offset and @as(u64, other.offset) + other.memory.bytes() <= end) {
                        other.absorbed = true;
                        link.* = other.next;
                    } else {
                        link = &other.next;
                    }
                }
            }
            try self.pieces.append(self.a, .{ .slot = r.slot, .offset = r.offset, .memory = if (absorbs) intOfBytes(r.memory.bytes()) else r.memory, .has_store = true, .next = self.head[r.slot] });
            self.head[r.slot] = @intCast(self.pieces.items.len - 1);
        }
        for (self.raw.items) |r| {
            if (r.kind != .set or self.state[r.slot] != .held) continue;
            const end = @as(u64, r.offset) + r.len;
            var covered: u128 = 0;
            var existing_count: u32 = 0;
            var ok = true;
            var seen = self.head[r.slot];
            while (seen != none) : (seen = self.pieces.items[seen].next) {
                const other = self.pieces.items[seen];
                const oend = @as(u64, other.offset) + other.memory.bytes();
                if (oend <= r.offset or other.offset >= end) continue;
                if (other.offset < r.offset or oend > end or !isCopyPiece(other.memory)) {
                    ok = false;
                    break;
                }
                const rel_lo: u7 = @intCast(other.offset - r.offset);
                const rel_len: u8 = other.memory.bytes();
                const width: u128 = (@as(u128, 1) << @intCast(rel_len)) - 1;
                covered |= width << rel_lo;
                existing_count += 1;
            }
            if (!ok) {
                self.state[r.slot] = .addressed;
                continue;
            }
            var gaps: [max_bulk_pieces]struct { offset: u32, memory: Type } = undefined;
            var gap_count: u32 = 0;
            var pos: u32 = 0;
            while (pos < r.len) {
                if ((covered & (@as(u128, 1) << @intCast(pos))) != 0) {
                    pos += 1;
                    continue;
                }
                var run_end = pos + 1;
                while (run_end < r.len and (covered & (@as(u128, 1) << @intCast(run_end))) == 0) : (run_end += 1) {}
                var cur = pos;
                while (cur < run_end) {
                    const abs_off = r.offset + cur;
                    const rem = run_end - cur;
                    const step: u8 = if (rem >= 8 and (abs_off & 7) == 0)
                        8
                    else if (rem >= 4 and (abs_off & 3) == 0)
                        4
                    else if (rem >= 2 and (abs_off & 1) == 0)
                        2
                    else
                        1;
                    if (existing_count + gap_count >= max_bulk_pieces) {
                        ok = false;
                        break;
                    }
                    gaps[gap_count] = .{ .offset = abs_off, .memory = intOfBytes(step) };
                    gap_count += 1;
                    cur += step;
                }
                if (!ok) break;
                pos = run_end;
            }
            if (!ok) {
                self.state[r.slot] = .addressed;
                continue;
            }
            for (gaps[0..gap_count]) |g| {
                try self.pieces.append(self.a, .{ .slot = r.slot, .offset = g.offset, .memory = g.memory, .has_store = true, .next = self.head[r.slot] });
                self.head[r.slot] = @intCast(self.pieces.items.len - 1);
            }
        }
        for (self.raw.items) |r| {
            if (r.kind != .load or self.state[r.slot] != .held) continue;
            const end = @as(u64, r.offset) + r.memory.bytes();
            var seen = self.head[r.slot];
            var found = false;
            while (seen != none) : (seen = self.pieces.items[seen].next) {
                const other = &self.pieces.items[seen];
                const oend = @as(u64, other.offset) + other.memory.bytes();
                if (other.offset == r.offset and other.memory.bytes() == r.memory.bytes()) {
                    if (other.memory != r.memory) {
                        if (sameWidthPunnable(other.memory, r.memory)) {
                            if (!other.memory.isVector()) other.memory = intOfBytes(r.memory.bytes());
                        } else {
                            self.state[r.slot] = .addressed;
                        }
                    }
                    found = true;
                    break;
                }
                if (other.has_store and r.offset >= other.offset and end <= oend and r.memory.bytes() < other.memory.bytes()) {
                    if (!isScalarSubreadable(other.memory, r.memory)) self.state[r.slot] = .addressed;
                    found = true;
                    break;
                }
                if (r.offset < oend and other.offset < end) {
                    if (!self.tiled(r)) self.state[r.slot] = .addressed;
                    found = true;
                    break;
                }
            }
            if (!found) {
                try self.pieces.append(self.a, .{ .slot = r.slot, .offset = r.offset, .memory = r.memory, .has_store = false, .next = self.head[r.slot] });
                self.head[r.slot] = @intCast(self.pieces.items.len - 1);
            }
        }
        for (self.raw.items) |r| {
            if (r.kind != .copy or self.state[r.slot] != .held) continue;
            if (!self.copyCovered(r)) self.state[r.slot] = .addressed;
        }
        for (self.raw.items) |r| {
            if (self.state[r.slot] != .held) continue;
            const len: u64 = if (r.kind == .load or r.kind == .store) r.memory.bytes() else r.len;
            const end = @as(u64, r.offset) + len;
            var seen = self.head[r.slot];
            const piece: u32 = while (seen != none) : (seen = self.pieces.items[seen].next) {
                const other = self.pieces.items[seen];
                const oend = @as(u64, other.offset) + other.memory.bytes();
                if (r.offset >= other.offset and end <= oend) break seen;
            } else none;
            if (piece != none) {
                self.piece_of[r.inst] = piece;
                try self.accesses.append(self.a, .{ .inst = r.inst, .block = r.block, .piece = piece });
                continue;
            }
            self.cover_of[r.inst] = @intCast(self.covers.items.len);
            const start: u32 = @intCast(self.accesses.items.len);
            seen = self.head[r.slot];
            while (seen != none) : (seen = self.pieces.items[seen].next) {
                const other = self.pieces.items[seen];
                if (other.offset >= r.offset and other.offset < end) try self.accesses.append(self.a, .{ .inst = r.inst, .block = r.block, .piece = seen });
            }
            const added = self.accesses.items[start..];
            if (r.kind == .copy and added.len > 1) {
                const Ctx = struct {
                    pieces: []const Piece,
                    fn less(ctx: @This(), a_item: Access, b_item: Access) bool {
                        return ctx.pieces[a_item.piece].offset < ctx.pieces[b_item.piece].offset;
                    }
                };
                std.mem.sort(Access, added, Ctx{ .pieces = self.pieces.items }, Ctx.less);
            }
            try self.covers.append(self.a, .{ .start = start, .len = @intCast(added.len) });
        }
    }

    fn copyCovered(self: *const Pass, r: RawAccess) bool {
        const end = @as(u64, r.offset) + r.len;
        var covered: u64 = 0;
        var count: u32 = 0;
        var seen = self.head[r.slot];
        while (seen != none) : (seen = self.pieces.items[seen].next) {
            const other = self.pieces.items[seen];
            const oend = @as(u64, other.offset) + other.memory.bytes();
            if (oend <= r.offset or other.offset >= end) continue;
            if (r.offset >= other.offset and end <= oend) {
                if (!other.has_store) return false;
                if (other.offset == r.offset and oend == end) return isCopyPiece(other.memory);
                if (r.len == 1 or r.len == 2 or r.len == 4) {
                    return isScalarSubreadable(other.memory, intOfBytes(@intCast(r.len)));
                }
                return false;
            }
            if (other.offset < r.offset or oend > end or !other.has_store or !isCopyPiece(other.memory)) return false;
            covered += other.memory.bytes();
            count += 1;
        }
        return covered == r.len and count <= max_bulk_pieces;
    }

    fn tiled(self: *const Pass, r: RawAccess) bool {
        if (r.memory.isVector() or r.memory == .i1) return false;
        const end = @as(u64, r.offset) + r.memory.bytes();
        var covered: u64 = 0;
        var seen = self.head[r.slot];
        while (seen != none) : (seen = self.pieces.items[seen].next) {
            const other = self.pieces.items[seen];
            const oend = @as(u64, other.offset) + other.memory.bytes();
            if (oend <= r.offset or other.offset >= end) continue;
            if (other.offset < r.offset or oend > end or !other.has_store or !isTile(other.memory)) return false;
            covered += other.memory.bytes();
        }
        return covered == r.memory.bytes();
    }

    fn edges(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const blocks = f.blockCount();
        self.pred_start = try self.a.alloc(u32, blocks + 1);
        self.place_start = try self.a.alloc(u32, blocks + 1);
        @memset(self.pred_start, 0);
        @memset(self.place_start, 0);
        for (self.tree.order) |blk| {
            const term = f.terminator(blk);
            self.place_start[blk + 1] = f.succCount(term);
            var it = f.successors(term);
            while (it.next()) |e| self.pred_start[e.block + 1] += 1;
        }
        for (1..blocks + 1) |k| {
            self.pred_start[k] += self.pred_start[k - 1];
            self.place_start[k] += self.place_start[k - 1];
        }
        self.preds = try self.a.alloc(Entering, self.pred_start[blocks]);
        self.place = try self.a.alloc(u32, self.place_start[blocks]);
        const fill = try self.a.dupe(u32, self.pred_start[0..blocks]);
        for (self.tree.order) |blk| {
            const term = f.terminator(blk);
            var it = f.successors(term);
            var k: u32 = 0;
            while (it.next()) |e| : (k += 1) {
                const to = e.block;
                self.preds[fill[to]] = .{ .from = blk, .k = k };
                self.place[self.place_start[blk] + k] = fill[to] - self.pred_start[to];
                fill[to] += 1;
            }
        }
    }

    fn entering(self: *const Pass, blk: BlockId) []const Entering {
        return self.preds[self.pred_start[blk]..self.pred_start[blk + 1]];
    }

    fn leaving(self: *Pass, p: u32, gen: u32, blk: BlockId) Allocator.Error!Value {
        if (self.last_gen[blk] == gen) return self.last[blk];
        return self.arriving(p, gen, blk);
    }

    fn arriving(self: *Pass, p: u32, gen: u32, blk: BlockId) Allocator.Error!Value {
        if (self.in_gen[blk] == gen) return self.in[blk];
        var top = blk;
        const r: Value = while (true) {
            if (top == 0) {
                self.unwritten[p] = true;
                break unset;
            }
            const ways = self.entering(top);
            if (ways.len != 1) break try self.join(p, gen, top);
            const from = ways[0].from;
            if (self.last_gen[from] == gen) break self.last[from];
            if (self.in_gen[from] == gen) break self.in[from];
            top = from;
        };
        var c = blk;
        while (true) {
            self.in[c] = r;
            self.in_gen[c] = gen;
            if (c == top) break;
            c = self.entering(c)[0].from;
        }
        return r;
    }

    fn join(self: *Pass, p: u32, gen: u32, blk: BlockId) Allocator.Error!Value {
        const index = self.phis.items.len;
        const r: Value = self.f.instCount() + @as(u32, @intCast(index));
        self.in[blk] = r;
        self.in_gen[blk] = gen;
        const ways = self.entering(blk);
        try self.phis.append(self.a, .{ .block = blk, .variable = p, .args = try self.a.alloc(Value, ways.len) });
        for (ways, 0..) |e, k| {
            const v = try self.leaving(p, gen, e.from);
            self.phis.items[index].args[k] = v;
        }
        return r;
    }

    fn number(self: *Pass) Allocator.Error!void {
        const f = self.f;
        const blocks = f.blockCount();
        self.last = try self.a.alloc(Value, blocks);
        self.last_gen = try self.a.alloc(u32, blocks);
        self.in = try self.a.alloc(Value, blocks);
        self.in_gen = try self.a.alloc(u32, blocks);
        @memset(self.last_gen, 0);
        @memset(self.in_gen, 0);
        self.poisoned = try self.a.alloc(bool, self.count);
        @memset(self.poisoned, false);
        self.unwritten = try self.a.alloc(bool, self.count);
        @memset(self.unwritten, false);

        const var_start = try self.a.alloc(u32, self.count + 1);
        @memset(var_start, 0);
        for (self.accesses.items) |x| {
            const p = self.variable[x.piece];
            if (p != none) var_start[p + 1] += 1;
        }
        for (1..self.count + 1) |k| var_start[k] += var_start[k - 1];
        const var_accesses = try self.a.alloc(u32, var_start[self.count]);
        const var_fill = try self.a.dupe(u32, var_start[0..self.count]);
        for (self.accesses.items, 0..) |x, ai| {
            const p = self.variable[x.piece];
            if (p == none) continue;
            var_accesses[var_fill[p]] = @intCast(ai);
            var_fill[p] += 1;
        }

        for (0..self.count) |p_usize| {
            const p: u32 = @intCast(p_usize);
            const slice = var_accesses[var_start[p]..var_start[p + 1]];
            if (slice.len == 0) continue;
            const gen: u32 = p + 1;
            for (slice) |ai| {
                const x = self.accesses.items[ai];
                const o = f.op(x.inst);
                if (o != .store and o != .mem_set) continue;
                self.last[x.block] = x.inst;
                self.last_gen[x.block] = gen;
            }
            var block: BlockId = none;
            var current: Value = none;
            for (slice) |ai| {
                const x = &self.accesses.items[ai];
                if (x.block != block) {
                    block = x.block;
                    current = none;
                }
                const o = f.op(x.inst);
                if (o == .store) {
                    if (f.memoryType(x.inst).bytes() != self.pieces.items[x.piece].memory.bytes()) {
                        x.ref = if (current != none) current else try self.arriving(p, gen, block);
                        self.ref[x.inst] = x.ref;
                    }
                    current = x.inst;
                    continue;
                }
                if (o == .mem_set) {
                    current = x.inst;
                    continue;
                }
                x.ref = if (current != none) current else try self.arriving(p, gen, block);
                self.ref[x.inst] = x.ref;
            }
        }
        var spread = self.covers.items.len != 0;
        while (spread) {
            spread = false;
            for (self.covers.items) |c| {
                const tiles = self.accesses.items[c.start..][0..c.len];
                if (tiles.len != 0 and f.op(tiles[0].inst) == .mem_set) continue;
                const broken = for (tiles) |x| {
                    const p = self.variable[x.piece];
                    if (p == none or self.poisoned[p]) break true;
                } else false;
                if (!broken) continue;
                for (tiles) |x| {
                    const p = self.variable[x.piece];
                    if (p != none and !self.poisoned[p]) {
                        self.poisoned[p] = true;
                        spread = true;
                    }
                }
            }
        }
    }

    fn promotedCover(self: *const Pass, i: Value) ?[]const Access {
        if (self.cover_of[i] == none) return null;
        const c = self.covers.items[self.cover_of[i]];
        const tiles = self.accesses.items[c.start..][0..c.len];
        for (tiles) |x| {
            const p = self.variable[x.piece];
            if (p == none or self.poisoned[p]) return null;
        }
        return tiles;
    }

    fn promotedPiece(self: *const Pass, i: Value) ?Piece {
        const piece = self.piece_of[i];
        if (piece == none) return null;
        const p = self.variable[piece];
        if (p == none or self.poisoned[p]) return null;
        return self.pieces.items[piece];
    }

    fn settle(self: *Pass) Allocator.Error!void {
        self.gone = try self.a.alloc(bool, self.f.slots.len);
        for (self.gone, self.state) |*gone, state| gone.* = state == .held;
        for (self.pieces.items, self.variable) |piece, p| {
            if (p != none and self.poisoned[p]) self.gone[piece.slot] = false;
        }
    }

    fn resolveRef(self: *const Pass, start: Value) Value {
        var cur = start;
        var hops: u32 = 0;
        while (cur >= self.f.instCount() and cur != unset and hops < 16) : (hops += 1) {
            const phi = self.phis.items[cur - self.f.instCount()];
            var unique: Value = none;
            for (phi.args) |arg| {
                if (arg == cur) continue;
                if (unique == none) {
                    unique = arg;
                } else if (unique != arg) {
                    return cur;
                }
            }
            if (unique == none) return cur;
            cur = unique;
        }
        return cur;
    }

    fn zero(self: *Pass, mem_ty: Type) Error!Value {
        if (mem_ty.isVector()) return self.b.splat(mem_ty, try self.zero(mem_ty.element()));
        return switch (mem_ty) {
            .f32, .f64 => self.b.fconstBits(mem_ty, 0),
            .ptr => self.b.convert(.int_to_ptr, .ptr, try self.b.iconstBits(.i64, 0)),
            else => self.b.iconstBits(mem_ty, 0),
        };
    }

    fn valueFor(self: *Pass, r: Value, mem_ty: Type) Error!Value {
        if (r == unset) return self.zero(mem_ty);
        if (r >= self.f.instCount()) return self.phis.items[r - self.f.instCount()].as;
        if (self.f.op(r) == .mem_set) {
            const byte: u8 = @truncate(self.const_val[self.f.operandList(r)[1]]);
            const bits = repeatByte(byte, mem_ty.bytes());
            return switch (mem_ty) {
                .i8, .i16, .i32, .i64 => self.b.iconstBits(mem_ty, bits),
                .f32, .f64 => self.b.fconstBits(mem_ty, bits),
                .ptr => self.b.convert(.int_to_ptr, .ptr, try self.b.iconstBits(.i64, bits)),
                else => unreachable,
            };
        }
        return self.map[r];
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

    fn targetEdge(self: *Pass, blk: BlockId, e: function_mod.Edge, k: u32) Error!builder_mod.Target {
        const joined = self.phis_of[e.block].items;
        const args = try self.a.alloc(Value, e.args.len + joined.len);
        for (e.args, args[0..e.args.len]) |v, *out| out.* = self.map[v];
        const slot = self.place[self.place_start[blk] + k];
        for (joined, args[e.args.len..]) |index, *out| {
            const phi = self.phis.items[index];
            out.* = try self.valueFor(phi.args[slot], self.memory_of[phi.variable]);
        }
        return .{ .block = self.fresh[e.block], .args = args };
    }

    fn target(self: *Pass, blk: BlockId, term: Value, k: u32) Error!builder_mod.Target {
        return self.targetEdge(blk, self.f.succ(term, k), k);
    }

    fn leave(self: *Pass, blk: BlockId) Error!void {
        const f = self.f;
        const term = f.terminator(blk);
        switch (f.op(term)) {
            .br => try self.b.br(try self.target(blk, term, 0)),
            .cond_br => try self.b.condBr(self.map[f.a(term)], try self.target(blk, term, 0), try self.target(blk, term, 1)),
            .@"switch" => {
                const cases = try self.a.alloc(builder_mod.Case, f.succCount(term) - 1);
                const default = try self.target(blk, term, 0);
                var cit = f.switchCases(term);
                for (cases, 1..) |*case, k| {
                    const sc = cit.next().?;
                    case.* = .{ .value = sc.value, .target = try self.targetEdge(blk, sc.edge, @intCast(k)) };
                }
                try self.b.switch_(self.map[f.a(term)], default, cases);
            },
            else => _ = try self.copy(term),
        }
    }

    fn rebuildInto(self: *Pass, m: *const Module, report: *Report) Error!void {
        const f = self.f;
        const b = self.b;
        b.begin(m, f.sig);
        for (self.tree.order) |blk| self.fresh[blk] = try b.block();
        for (f.slots) |s| _ = try b.slot(s.size, s.align_log2);
        self.phis_of = try self.a.alloc(std.ArrayList(u32), f.blockCount());
        @memset(self.phis_of, .empty);
        for (self.phis.items, 0..) |phi, k| {
            if (!self.poisoned[phi.variable]) try self.phis_of[phi.block].append(self.a, @intCast(k));
        }
        for (self.tree.order) |blk| {
            const old = f.blocks[blk];
            try b.start(self.fresh[blk]);
            if (old.cold) b.markCold(self.fresh[blk]);
            for (old.first..old.first + old.params) |n| self.map[n] = try b.param(f.ty(@intCast(n)));
            for (self.phis_of[blk].items) |k| {
                self.phis.items[k].as = try b.param(self.memory_of[self.phis.items[k].variable]);
                report.params += 1;
            }
            for (old.first + old.params..old.terminator()) |n| {
                const i: Value = @intCast(n);
                b.at(f.loc(i));
                switch (f.op(i)) {
                    .slot_addr => if (self.gone[f.a(i)]) continue,
                    .ptr_add => if (self.slot_of[i] != none and self.gone[self.slot_of[i]]) continue,
                    .load => if (self.promotedPiece(i)) |piece| {
                        const r = self.resolveRef(self.ref[i]);
                        const load_mem = f.memoryType(i);
                        const load_off = self.offset_of[f.a(i)];
                        const extracted = if (load_off == piece.offset and load_mem.bytes() == piece.memory.bytes())
                            if (load_mem == .ptr and r < f.instCount() and f.op(r) == .store and f.memoryType(r) == .ptr and f.ty(f.a(r)) == .ptr)
                                self.map[f.a(r)]
                            else
                                try castSameWidth(b, try self.valueFor(r, piece.memory), piece.memory, load_mem)
                        else sub: {
                            const held = try self.valueFor(r, piece.memory);
                            const wide_int = intOfBytes(piece.memory.bytes());
                            const wide = try castSameWidth(b, held, piece.memory, wide_int);
                            const shift_bits: u64 = @as(u64, load_off - piece.offset) * 8;
                            const shifted = if (shift_bits == 0) wide else try b.binary(.lshr, wide, try b.iconst(wide_int, shift_bits));
                            const narrow_int = intOfBytes(load_mem.bytes());
                            const narrow = try b.convert(.trunc, narrow_int, shifted);
                            break :sub try castSameWidth(b, narrow, narrow_int, load_mem);
                        };
                        self.map[i] = if (f.ty(i) == load_mem) extracted else try b.convert(if (f.memFlags(i).sign) .sext else .zext, f.ty(i), extracted);
                        report.loads += 1;
                        continue;
                    } else if (self.promotedCover(i)) |tiles| {
                        const load_mem = f.memoryType(i);
                        const load_off = self.offset_of[f.a(i)];
                        const wide_int = intOfBytes(load_mem.bytes());
                        var joined: Value = none;
                        for (tiles) |x| {
                            const piece = self.pieces.items[x.piece];
                            const tile_int = intOfBytes(piece.memory.bytes());
                            const part = try b.convert(.zext, wide_int, try castSameWidth(b, try self.valueFor(self.resolveRef(x.ref), piece.memory), piece.memory, tile_int));
                            const shift_bits: u64 = @as(u64, piece.offset - load_off) * 8;
                            const placed = if (shift_bits == 0) part else try b.binary(.shl, part, try b.iconst(wide_int, shift_bits));
                            joined = if (joined == none) placed else try b.binary(.@"or", joined, placed);
                        }
                        const typed = try castSameWidth(b, joined, wide_int, load_mem);
                        self.map[i] = if (f.ty(i) == load_mem) typed else try b.convert(if (f.memFlags(i).sign) .sext else .zext, f.ty(i), typed);
                        report.loads += 1;
                        continue;
                    },
                    .store => if (self.promotedPiece(i)) |piece| {
                        const store_mem = f.memoryType(i);
                        const raw_val = self.map[f.a(i)];
                        const narrowed = if (f.ty(f.a(i)) == store_mem) raw_val else try b.convert(.trunc, store_mem, raw_val);
                        if (store_mem.bytes() == piece.memory.bytes()) {
                            self.map[i] = try castSameWidth(b, narrowed, store_mem, piece.memory);
                        } else {
                            const wide_int = intOfBytes(piece.memory.bytes());
                            const narrow_int = intOfBytes(store_mem.bytes());
                            const shift_bits: u6 = @intCast(@as(u64, self.offset_of[f.b(i)] - piece.offset) * 8);
                            const part = try b.convert(.zext, wide_int, try castSameWidth(b, narrowed, store_mem, narrow_int));
                            const placed = if (shift_bits == 0) part else try b.binary(.shl, part, try b.iconst(wide_int, shift_bits));
                            const held = try castSameWidth(b, try self.valueFor(self.resolveRef(self.ref[i]), piece.memory), piece.memory, wide_int);
                            const kept = try b.binary(.@"and", held, try b.iconstBits(wide_int, ~(narrow_int.mask() << shift_bits) & wide_int.mask()));
                            self.map[i] = try castSameWidth(b, try b.binary(.@"or", kept, placed), wide_int, piece.memory);
                            report.inserts += 1;
                        }
                        report.stores += 1;
                        continue;
                    },
                    .mem_copy => if (self.promotedPiece(i)) |piece| {
                        const vs = f.operandList(i);
                        const dst_base = self.map[vs[0]];
                        const src_off = self.offset_of[vs[1]];
                        const len: u32 = @intCast(self.const_val[vs[2]]);
                        const r = self.resolveRef(self.ref[i]);
                        const to_store = if (src_off == piece.offset and len == piece.memory.bytes())
                            if (r < f.instCount() and f.op(r) == .store and f.memoryType(r) == .ptr and f.ty(f.a(r)) == .ptr)
                                self.map[f.a(r)]
                            else
                                try self.valueFor(r, piece.memory)
                        else sub: {
                            const held = try self.valueFor(r, piece.memory);
                            const wide_int = intOfBytes(piece.memory.bytes());
                            const wide = try castSameWidth(b, held, piece.memory, wide_int);
                            const shift_bits: u64 = @as(u64, src_off - piece.offset) * 8;
                            const shifted = if (shift_bits == 0) wide else try b.binary(.lshr, wide, try b.iconst(wide_int, shift_bits));
                            break :sub try b.convert(.trunc, intOfBytes(@intCast(len)), shifted);
                        };
                        try b.store(to_store, dst_base, .{});
                        if (self.slot_of[vs[0]] != none) self.copy_to_slot = true;
                        report.copies += 1;
                        continue;
                    } else if (self.promotedCover(i)) |tiles| {
                        const vs = f.operandList(i);
                        const dst_base = self.map[vs[0]];
                        const src_off = self.offset_of[vs[1]];
                        for (tiles) |x| {
                            const piece = self.pieces.items[x.piece];
                            const r = self.resolveRef(x.ref);
                            const to_store = if (r < f.instCount() and f.op(r) == .store and f.memoryType(r) == .ptr and f.ty(f.a(r)) == .ptr)
                                self.map[f.a(r)]
                            else
                                try self.valueFor(r, piece.memory);
                            const delta: u64 = piece.offset - src_off;
                            const dst_addr = if (delta == 0) dst_base else try b.ptrAdd(dst_base, try b.iconst(.i64, delta));
                            try b.store(to_store, dst_addr, .{});
                        }
                        if (self.slot_of[vs[0]] != none) self.copy_to_slot = true;
                        report.copies += 1;
                        continue;
                    },
                    .mem_set => if (self.promotedPiece(i) != null or self.promotedCover(i) != null) {
                        report.sets += 1;
                        continue;
                    },
                    else => {},
                }
                self.map[i] = try self.copy(i);
            }
            b.at(f.loc(old.terminator()));
            try self.leave(blk);
            b.at(0);
        }
        for (f.facts) |stated| {
            if (self.map[stated.value] != none) try b.fact(self.map[stated.value], stated.fact);
        }
    }
};

const scratch_retain_limit: usize = 1 << 20;

fn promoteOnceBuild(scratch: *alloc_arena.Bump, m: *const Module, b: *Builder, f: *const Function, out_report: *Report, copy_to_slot: *bool) Error!bool {
    out_report.* = .{ .slots = @intCast(f.slots.len) };
    copy_to_slot.* = false;
    if (f.slots.len == 0) return false;
    _ = scratch.clearRetainingCapacityLimit(scratch_retain_limit);
    const a = scratch.allocator();
    const tree = try dom.Tree.init(a, f);
    const insts = f.instCount();
    var pass: Pass = .{
        .a = a,
        .f = f,
        .b = b,
        .tree = &tree,
        .slot_of = try a.alloc(SlotId, insts),
        .offset_of = try a.alloc(u32, insts),
        .piece_of = try a.alloc(u32, insts),
        .cover_of = try a.alloc(u32, insts),
        .const_known = try a.alloc(bool, insts),
        .const_val = try a.alloc(u64, insts),
        .state = try a.alloc(State, f.slots.len),
        .head = try a.alloc(u32, f.slots.len),
        .ref = try a.alloc(Value, insts),
        .map = try a.alloc(Value, insts),
        .fresh = try a.alloc(BlockId, f.blockCount()),
    };
    @memset(pass.slot_of, none);
    @memset(pass.offset_of, 0);
    @memset(pass.piece_of, none);
    @memset(pass.cover_of, none);
    @memset(pass.const_known, false);
    @memset(pass.const_val, 0);
    @memset(pass.state, .unseen);
    @memset(pass.head, none);
    @memset(pass.ref, none);
    @memset(pass.map, none);
    @memset(pass.fresh, none);
    try pass.survey();
    for (pass.state) |state| {
        if (state == .addressed) out_report.addressed += 1;
    }
    pass.variable = try a.alloc(u32, pass.pieces.items.len);
    for (pass.pieces.items, pass.variable) |piece, *p| {
        p.* = none;
        if (pass.state[piece.slot] != .held or piece.absorbed) continue;
        p.* = pass.count;
        pass.count += 1;
    }
    if (pass.count == 0) return false;
    pass.memory_of = try a.alloc(Type, pass.count);
    for (pass.variable, pass.pieces.items) |p, piece| {
        if (p != none) pass.memory_of[p] = piece.memory;
    }
    try pass.edges();
    try pass.number();
    try pass.settle();
    for (pass.poisoned, pass.unwritten) |poisoned, unwritten| {
        if (poisoned) {
            out_report.broken += 1;
            continue;
        }
        out_report.promoted += 1;
        if (unwritten) out_report.unset += 1;
    }
    if (out_report.promoted == 0) return false;
    try pass.rebuildInto(m, out_report);
    copy_to_slot.* = pass.copy_to_slot;
    return true;
}

pub fn functionInPlace(gpa: Allocator, scratch: *alloc_arena.Bump, m: *const Module, b: *Builder, f: *Function, report: ?*Report) Error!bool {
    var one: Report = .{ .slots = @intCast(f.slots.len) };
    defer if (report) |r| {
        r.* = one;
    };
    var copy_to_slot = false;
    if (!try promoteOnceBuild(scratch, m, b, f, &one, &copy_to_slot)) return false;
    try b.finishInto(gpa, f);
    var round: u32 = 1;
    while (copy_to_slot and round < max_promote_rounds) : (round += 1) {
        var next_report: Report = .{};
        if (!try promoteOnceBuild(scratch, m, b, f, &next_report, &copy_to_slot)) break;
        try b.finishInto(gpa, f);
        one.addressed = next_report.addressed;
        one.unset += next_report.unset;
        one.broken = next_report.broken;
        one.promoted += next_report.promoted;
        one.loads += next_report.loads;
        one.stores += next_report.stores;
        one.inserts += next_report.inserts;
        one.params += next_report.params;
        one.copies += next_report.copies;
        one.sets += next_report.sets;
    }
    return true;
}

pub fn function(gpa: Allocator, m: *const Module, b: *Builder, f: *const Function, report: ?*Report) Error!?Function {
    var one: Report = .{ .slots = @intCast(f.slots.len) };
    defer if (report) |r| {
        r.* = one;
    };
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    var copy_to_slot = false;
    if (!try promoteOnceBuild(&scratch, m, b, f, &one, &copy_to_slot)) return null;
    var cur = try b.finishWith(gpa);
    errdefer cur.deinit(gpa);
    var round: u32 = 1;
    while (copy_to_slot and round < max_promote_rounds) : (round += 1) {
        var next_report: Report = .{};
        if (!try promoteOnceBuild(&scratch, m, b, &cur, &next_report, &copy_to_slot)) break;
        try b.finishInto(gpa, &cur);
        one.addressed = next_report.addressed;
        one.unset += next_report.unset;
        one.broken = next_report.broken;
        one.promoted += next_report.promoted;
        one.loads += next_report.loads;
        one.stores += next_report.stores;
        one.inserts += next_report.inserts;
        one.params += next_report.params;
        one.copies += next_report.copies;
        one.sets += next_report.sets;
    }
    return cur;
}

pub fn module(gpa: Allocator, m: *Module, report: ?*Report) Error!void {
    var b = Builder.init(gpa);
    defer b.deinit();
    var scratch = alloc_arena.Bump.init(gpa);
    defer scratch.deinit();
    var total: Report = .{};
    for (m.symbols.items) |s| {
        if (s.kind != .function or s.def == none) continue;
        const body = &m.bodies.items[s.def];
        var one: Report = .{};
        _ = try functionInPlace(gpa, &scratch, m, &b, body, &one);
        total.add(one);
    }
    if (report) |r| r.* = total;
}
