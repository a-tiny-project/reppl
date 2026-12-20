const std = @import("std");
const isa = @import("isa");

const mcfg = @import("mcfg");
const Allocator = std.mem.Allocator;

pub const Slot = enum {
    word,
    whole,
    wide256,
    wide512,

    pub fn bytes(self: Slot) u32 {
        return switch (self) {
            .word => 8,
            .whole => 16,
            .wide256 => 32,
            .wide512 => 64,
        };
    }
};

pub const EncodeConfig = struct {
    slot: Slot = .word,
    static: bool = false,
    frame_pointers: bool = true,
    async_unwind: bool = false,
    optimize_for_size: bool = false,
};

pub const Code = struct {
    bytes: std.ArrayList(u8) = .empty,
    block_offsets: []u32 = &.{},
    block_instructions: []u32 = &.{},
    block_moves: []u32 = &.{},
    instructions: u32 = 0,
    moves: u32 = 0,
    frame_bytes: u32 = 0,
    bare_entry: bool = false,
    alignment: u32 = 16,
    literal_bytes: u32 = 0,
    required_features: u32 = 0,
    direct: ?u32 = null,
    relocs: std.ArrayList(Reloc) = .empty,
    lines: std.ArrayList(Row) = .empty,
    unwind: std.ArrayList(u8) = .empty,
    tables: std.ArrayList(Table) = .empty,

    pub const Table = struct {
        jump: u32,
        at: u32,
        count: u32,
        absolute: bool = false,

        pub fn entryBytes(self: Table) u32 {
            return if (self.absolute) 8 else 4;
        }
    };

    pub fn trailingDataBytes(self: *const Code) u32 {
        var end = self.bytes.items.len - self.literal_bytes;
        var tables = std.mem.reverseIterator(self.tables.items);
        while (tables.next()) |table| {
            if (table.at + @as(usize, table.count) * table.entryBytes() == end) end = table.at;
        }
        return @intCast(self.bytes.items.len - end);
    }

    pub const Row = struct {
        offset: u32,
        loc: u32,
    };

    pub fn mark(self: *Code, gpa: Allocator, f: *const mcfg.Function, inst: u32) Allocator.Error!void {
        const loc = f.loc(inst);
        if (loc == 0) return;
        const offset: u32 = @intCast(self.bytes.items.len);
        if (self.lines.items.len != 0) {
            const last = &self.lines.items[self.lines.items.len - 1];
            if (last.loc == loc) return;
            if (last.offset == offset) {
                if (self.lines.items.len >= 2 and self.lines.items[self.lines.items.len - 2].loc == loc) {
                    _ = self.lines.pop();
                } else {
                    last.loc = loc;
                }
                return;
            }
        }
        try self.lines.append(gpa, .{ .offset = offset, .loc = loc });
    }

    pub const Reloc = struct {
        offset: u32,
        symbol: u32,
        site: isa.machine.Reloc,
        branch: bool = false,
        addend: i64 = 0,

        pub const own: u32 = std.math.maxInt(u32);

        pub fn apply(self: Reloc, code: []u8, base: u64, target: u64) isa.machine.Reloc.Error!void {
            try self.site.apply(code[self.offset..], target +% @as(u64, @bitCast(self.addend)), base + self.offset);
        }
    };

    pub fn deinit(self: *Code, gpa: Allocator) void {
        self.bytes.deinit(gpa);
        self.relocs.deinit(gpa);
        self.lines.deinit(gpa);
        self.unwind.deinit(gpa);
        self.tables.deinit(gpa);
        gpa.free(self.block_offsets);
        gpa.free(self.block_instructions);
        gpa.free(self.block_moves);
    }

    pub fn copy(self: *const Code, gpa: Allocator) Allocator.Error!Code {
        var out = self.*;
        out.bytes = .empty;
        out.relocs = .empty;
        out.lines = .empty;
        out.unwind = .empty;
        out.tables = .empty;
        out.block_offsets = &.{};
        out.block_instructions = &.{};
        out.block_moves = &.{};
        errdefer out.deinit(gpa);
        out.bytes = .fromOwnedSlice(try gpa.dupe(u8, self.bytes.items));
        out.relocs = .fromOwnedSlice(try gpa.dupe(Reloc, self.relocs.items));
        if (self.lines.items.len != 0) out.lines = .fromOwnedSlice(try gpa.dupe(Row, self.lines.items));
        if (self.unwind.items.len != 0) out.unwind = .fromOwnedSlice(try gpa.dupe(u8, self.unwind.items));
        if (self.tables.items.len != 0) out.tables = .fromOwnedSlice(try gpa.dupe(Table, self.tables.items));
        out.block_offsets = try gpa.dupe(u32, self.block_offsets);
        out.block_instructions = try gpa.dupe(u32, self.block_instructions);
        out.block_moves = try gpa.dupe(u32, self.block_moves);
        return out;
    }

    pub fn blockBytes(self: *const Code, block: usize) u32 {
        const end = if (block + 1 < self.block_offsets.len) self.block_offsets[block + 1] else @as(u32, @intCast(self.bytes.items.len));
        return end - self.block_offsets[block];
    }
};

pub const Cfi = struct {
    code_align: u8 = 1,
    pc: u32 = 0,

    pub fn advance(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8), to: u32) Allocator.Error!void {
        if (to <= self.pc) return;
        const delta = (to - self.pc) / self.code_align;
        if (delta == 0) return;
        self.pc += delta * self.code_align;
        if (delta <= 63) {
            try out.append(gpa, 0x40 | @as(u8, @intCast(delta)));
        } else if (delta <= 0xff) {
            try out.appendSlice(gpa, &.{ 0x02, @intCast(delta) });
        } else if (delta <= 0xffff) {
            var buf: [3]u8 = undefined;
            buf[0] = 0x03;
            std.mem.writeInt(u16, buf[1..3], @intCast(delta), .little);
            try out.appendSlice(gpa, &buf);
        } else {
            var buf: [5]u8 = undefined;
            buf[0] = 0x04;
            std.mem.writeInt(u32, buf[1..5], delta, .little);
            try out.appendSlice(gpa, &buf);
        }
    }

    pub fn defCfa(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8), reg: u32, off: u32) Allocator.Error!void {
        _ = self;
        try out.append(gpa, 0x0c);
        try appendUleb(gpa, out, reg);
        try appendUleb(gpa, out, off);
    }

    pub fn defCfaRegister(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8), reg: u32) Allocator.Error!void {
        _ = self;
        try out.append(gpa, 0x0d);
        try appendUleb(gpa, out, reg);
    }

    pub fn defCfaOffset(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8), off: u32) Allocator.Error!void {
        _ = self;
        try out.append(gpa, 0x0e);
        try appendUleb(gpa, out, off);
    }

    pub fn offset(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8), reg: u32, cfa_offset: i32) Allocator.Error!void {
        _ = self;
        std.debug.assert(cfa_offset < 0 and @rem(-cfa_offset, 8) == 0);
        const factored: u64 = @intCast(@divExact(-cfa_offset, 8));
        if (reg < 64) {
            try out.append(gpa, 0x80 | @as(u8, @intCast(reg)));
        } else {
            try out.append(gpa, 0x05);
            try appendUleb(gpa, out, reg);
        }
        try appendUleb(gpa, out, factored);
    }

    pub fn undefinedReg(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8), reg: u32) Allocator.Error!void {
        _ = self;
        try out.append(gpa, 0x07);
        try appendUleb(gpa, out, reg);
    }

    pub fn sameValue(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8), reg: u32) Allocator.Error!void {
        _ = self;
        try out.append(gpa, 0x08);
        try appendUleb(gpa, out, reg);
    }

    pub fn rememberState(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8)) Allocator.Error!void {
        _ = self;
        try out.append(gpa, 0x0a);
    }

    pub fn restoreState(self: *Cfi, gpa: Allocator, out: *std.ArrayList(u8)) Allocator.Error!void {
        _ = self;
        try out.append(gpa, 0x0b);
    }

    fn appendUleb(gpa: Allocator, out: *std.ArrayList(u8), value: u64) Allocator.Error!void {
        var v = value;
        while (true) {
            var byte: u8 = @intCast(v & 0x7f);
            v >>= 7;
            if (v != 0) byte |= 0x80;
            try out.append(gpa, byte);
            if (v == 0) break;
        }
    }
};

pub const Plan = struct {
    forward: []u32,
    skip: []bool,
    order: []u32,
    rank: []u32,

    pub fn init(gpa: Allocator, f: *const mcfg.Function, a: *const mcfg.Allocation, jump_opcode: u16) !Plan {
        const forward = try gpa.alloc(u32, f.blocks.len);
        errdefer gpa.free(forward);
        const skip = try gpa.alloc(bool, f.blocks.len);
        errdefer gpa.free(skip);
        const order = try gpa.alloc(u32, f.blocks.len);
        errdefer gpa.free(order);
        const rank = try gpa.alloc(u32, f.blocks.len);
        for (forward, 0..) |*to, block| to.* = @intCast(block);
        @memset(skip, false);
        for (0..f.blocks.len) |block| {
            var at: u32 = @intCast(block);
            var steps: usize = 0;
            while (steps <= f.blocks.len) : (steps += 1) {
                at = forwarder(f, a, at, jump_opcode) orelse break;
            }
            if (steps > f.blocks.len) continue;
            forward[block] = at;
            skip[block] = at != block;
        }
        var placed: usize = 0;
        for ([_]bool{ false, true }) |cold| {
            for (f.blocks, 0..) |block, b| {
                if (block.cold != cold) continue;
                order[placed] = @intCast(b);
                rank[b] = @intCast(placed);
                placed += 1;
            }
        }
        rotate(f, forward, skip, order, rank, jump_opcode);
        return .{ .forward = forward, .skip = skip, .order = order, .rank = rank };
    }

    pub fn deinit(self: *Plan, gpa: Allocator) void {
        gpa.free(self.forward);
        gpa.free(self.skip);
        gpa.free(self.order);
        gpa.free(self.rank);
    }

    pub fn following(self: *const Plan, block: u32) u32 {
        var pos = self.rank[block] + 1;
        while (pos < self.order.len and self.skip[self.order[pos]]) pos += 1;
        return if (pos < self.order.len) self.order[pos] else @intCast(self.order.len);
    }
};

fn rotate(f: *const mcfg.Function, forward: []const u32, skip: []const bool, order: []u32, rank: []u32, jump_opcode: u16) void {
    for (1..f.blocks.len) |h| {
        const end = f.loop_end[h];
        if (end == mcfg.function.none or end <= h or f.blocks[h].cold or skip[h]) continue;
        const succs = f.blockSuccs(@intCast(h));
        if (succs.len != 2) continue;
        var inside: u32 = 0;
        for (succs) |s| {
            const to = forward[s.target];
            if (to > h and to <= end) inside += 1;
        }
        if (inside != 1) continue;
        const p = rank[h];
        var q = p;
        var latch: ?u32 = null;
        var pos = p + 1;
        while (pos < order.len) : (pos += 1) {
            const b = order[pos];
            if (b < h or b > end or f.blocks[b].cold) break;
            q = pos;
            if (!skip[b]) latch = b;
        }
        const l = latch orelse continue;
        const span = f.blocks[l].insts;
        if (span.len == 0 or f.insts[span.end() - 1].opcode != jump_opcode) continue;
        const out = f.blockSuccs(l);
        if (out.len != 1 or forward[out[0].target] != h) continue;
        std.mem.copyForwards(u32, order[p..q], order[p + 1 .. q + 1]);
        order[q] = @intCast(h);
        for (order[p .. q + 1], p..) |b, k| rank[b] = @intCast(k);
    }
}

fn soleMultiPred(f: *const mcfg.Function, block: u32) ?u32 {
    const preds = f.blockPreds(block);
    if (preds.len == 0) return null;
    const pred = preds[0];
    if (f.blocks[pred].succs.len < 2) return null;
    for (preds[1..]) |other| if (other != pred) return null;
    return pred;
}

fn forwarder(f: *const mcfg.Function, a: *const mcfg.Allocation, block: u32, jump_opcode: u16) ?u32 {
    if (block == 0) return null;
    const b = f.blocks[block];
    if (b.insts.len == 0) return null;
    const last = b.insts.end() - 1;
    if (f.insts[last].opcode != jump_opcode) return null;
    for (b.insts.start..last) |i| {
        if (!a.isElided(@intCast(i)) or a.gapMoves(@intCast(i)).len != 0) return null;
    }
    if (a.gapMoves(last).len != 0) return null;
    if (b.succs.len != 1 or a.edgeMoves(b.succs.start).len != 0) return null;
    if (soleMultiPred(f, block)) |pred| {
        for (f.blockSuccs(pred), f.blocks[pred].succs.start..) |edge, edge_index| {
            if (edge.target == block and a.edgeMoves(@intCast(edge_index)).len != 0) return null;
        }
    }
    const to = f.edges[b.succs.start].target;
    if (to == block) return null;
    return to;
}

pub fn entryMoves(f: *const mcfg.Function, a: *const mcfg.Allocation, block: u32) []const mcfg.alloc.Move {
    const pred = soleMultiPred(f, block) orelse return &.{};
    var found: ?[]const mcfg.alloc.Move = null;
    for (f.blockSuccs(pred), f.blocks[pred].succs.start..) |edge, edge_index| {
        if (edge.target != block) continue;
        const moves = a.edgeMoves(@intCast(edge_index));
        if (found) |first| {
            std.debug.assert(first.len == moves.len);
            for (first, moves) |x, y| std.debug.assert(x.src.eql(y.src) and x.dst.eql(y.dst));
        } else {
            found = moves;
        }
    }
    return found orelse unreachable;
}

pub fn blockStart(code: *Code, block: usize) void {
    if (block != 0) {
        code.block_instructions[block - 1] = code.instructions;
        code.block_moves[block - 1] = code.moves;
    }
    code.block_offsets[block] = @intCast(code.bytes.items.len);
}

pub fn finishCounts(code: *Code, blocks: usize) void {
    code.block_instructions[blocks - 1] = code.instructions;
    code.block_moves[blocks - 1] = code.moves;
    var k = blocks;
    while (k > 1) {
        k -= 1;
        code.block_instructions[k] -= code.block_instructions[k - 1];
        code.block_moves[k] -= code.block_moves[k - 1];
    }
}
