const std = @import("std");
const function = @import("function.zig");
const moves_mod = @import("moves.zig");
const Working = @import("scratch.zig").Working;

const Allocator = std.mem.Allocator;
const Function = function.Function;
const Target = function.Target;
const Location = function.Location;
const Reg = function.Reg;
const VReg = function.VReg;
const BlockId = function.BlockId;
const InstId = function.InstId;
const Span = function.Span;
const none = function.none;
pub const Source = moves_mod.Source;
pub const Move = moves_mod.Move;

const max_pos: u32 = std.math.maxInt(u32);

pub const Fact = struct {
    vreg: VReg,
    loc: Location,
};

pub const Stats = struct {
    intervals: u32 = 0,
    splits: u32 = 0,
    spilled_vregs: u32 = 0,
    gap_moves: u32 = 0,
    edge_moves: u32 = 0,
    back_edge_moves: u32 = 0,
    cycle_breaks: u32 = 0,
    copies: u32 = 0,
    reloads: u32 = 0,
    remats: u32 = 0,
    stores: u32 = 0,
    memory_moves: u32 = 0,
    elided_copies: u32 = 0,
    emergency_slots: u32 = 0,
    scan_steps: u64 = 0,
};

pub const Options = struct {};

pub const Allocation = struct {
    operand_locs: []Location,
    gap_moves: []Span,
    edge_moves: []Span,
    moves: []Move,
    entry: []Span,
    facts: []Fact,
    slot_classes: []u8,
    elided: []bool = &.{},
    stats: Stats,

    pub fn deinit(self: *Allocation, gpa: Allocator) void {
        gpa.free(self.operand_locs);
        gpa.free(self.gap_moves);
        gpa.free(self.edge_moves);
        gpa.free(self.moves);
        gpa.free(self.entry);
        gpa.free(self.facts);
        gpa.free(self.slot_classes);
        if (self.elided.len != 0) gpa.free(self.elided);
        self.* = undefined;
    }

    pub fn isElided(self: *const Allocation, inst: u32) bool {
        return self.elided.len != 0 and self.elided[inst];
    }

    pub fn gapMoves(self: *const Allocation, inst: u32) []const Move {
        const span = self.gap_moves[inst];
        return self.moves[span.start..span.end()];
    }

    pub fn edgeMoves(self: *const Allocation, edge: u32) []const Move {
        const span = self.edge_moves[edge];
        return self.moves[span.start..span.end()];
    }

    pub fn entryFacts(self: *const Allocation, block: BlockId) []const Fact {
        const span = self.entry[block];
        return self.facts[span.start..span.end()];
    }

    pub fn slotCount(self: *const Allocation) u32 {
        return @intCast(self.slot_classes.len);
    }

    pub fn eql(a: *const Allocation, b: *const Allocation) bool {
        if (a.operand_locs.len != b.operand_locs.len) return false;
        for (a.operand_locs, b.operand_locs) |x, y| if (!x.eql(y)) return false;
        if (!std.mem.eql(u8, std.mem.sliceAsBytes(a.gap_moves), std.mem.sliceAsBytes(b.gap_moves))) return false;
        if (!std.mem.eql(u8, std.mem.sliceAsBytes(a.edge_moves), std.mem.sliceAsBytes(b.edge_moves))) return false;
        if (a.moves.len != b.moves.len) return false;
        for (a.moves, b.moves) |x, y| if (!x.src.eql(y.src) or !x.dst.eql(y.dst)) return false;
        if (a.facts.len != b.facts.len) return false;
        for (a.facts, b.facts) |x, y| if (x.vreg != y.vreg or !x.loc.eql(y.loc)) return false;
        for (0..a.gap_moves.len) |i| if (a.isElided(@intCast(i)) != b.isElided(@intCast(i))) return false;
        return std.mem.eql(u8, a.slot_classes, b.slot_classes);
    }
};

pub const Error = error{
    OutOfMemory,
    UseBeforeDefinition,
    Overconstrained,
    InvalidParallelMove,
    NoVictimRegister,
};

const Range = struct { from: u32, to: u32 };
const Need = enum(u1) { reg, any };
const Use = struct { pos: u32, need: Need };

const View = struct {
    ranges: []const Range,
    from: u32 = 0,
    to: u32 = max_pos,

    fn at(self: View, index: usize) Range {
        const r = self.ranges[index];
        return .{ .from = @max(r.from, self.from), .to = @min(r.to, self.to) };
    }

    fn firstEndingAfter(self: View, pos: u32) usize {
        var lo: usize = 0;
        var hi: usize = self.ranges.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (self.at(mid).to <= pos) lo = mid + 1 else hi = mid;
        }
        return lo;
    }
};

const Child = struct {
    vreg: VReg,
    ranges: Span,
    uses: Span,
    from: u32,
    to: u32,
    next: u32 = none,
    first: bool,
    loc: ?Source = null,

    fn start(self: *const Child) u32 {
        return self.from;
    }

    fn end(self: *const Child) u32 {
        return self.to;
    }

    fn view(self: *const Child, s: *const State) View {
        return .{ .ranges = s.ranges.items[self.ranges.start..][0..self.ranges.len], .from = self.from, .to = self.to };
    }

    fn covers(self: *const Child, s: *const State, pos: u32) bool {
        if (pos < self.from or pos >= self.to) return false;
        if (self.ranges.len == 1) return true;
        const v = self.view(s);
        const at = v.firstEndingAfter(pos);
        return at < v.ranges.len and v.at(at).from <= pos;
    }

    fn nextRegUse(self: *const Child, s: *const State, pos: u32) u32 {
        const uses = s.uses.items[self.uses.start..][0..self.uses.len];
        var lo: usize = 0;
        var hi: usize = uses.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (uses[mid].pos < pos) lo = mid + 1 else hi = mid;
        }
        for (uses[lo..]) |u| {
            if (u.need == .reg) return u.pos;
        }
        return max_pos;
    }

    fn prevUseBefore(self: *const Child, s: *const State, pos: u32) u32 {
        const uses = s.uses.items[self.uses.start..][0..self.uses.len];
        var lo: usize = 0;
        var hi: usize = uses.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (uses[mid].pos < pos) lo = mid + 1 else hi = mid;
        }
        return if (lo == 0) 0 else uses[lo - 1].pos;
    }
};

const Hint = union(enum) {
    none,
    reg: Reg,
    vreg: struct { vreg: VReg, pos: u32 },
};

fn firstIntersection(a: View, b: View, after: u32) u32 {
    var i = a.firstEndingAfter(after);
    var j = b.firstEndingAfter(after);
    while (i < a.ranges.len and j < b.ranges.len) {
        const x = a.at(i);
        const y = b.at(j);
        const lo = @max(@max(x.from, y.from), after);
        const hi = @min(x.to, y.to);
        if (lo < hi) return lo;
        if (x.to <= y.to) i += 1 else j += 1;
    }
    return max_pos;
}

fn firstIntersectionAt(a_ranges: []const Range, a_start: usize, b: View, after: u32) u32 {
    var i = a_start;
    var j: usize = 0;
    const b_len = b.ranges.len;
    while (i < a_ranges.len and j < b_len) {
        const x = a_ranges[i];
        const y = b.at(j);
        const lo = @max(@max(x.from, y.from), after);
        const hi = @min(x.to, y.to);
        if (lo < hi) return lo;
        if (x.to <= y.to) i += 1 else j += 1;
    }
    return max_pos;
}

const ActiveEntry = struct {
    child: u32,
    to: u32,
    reg: Reg,
    single: bool,
};

const InactiveEntry = struct {
    child: u32,
    to: u32,
    next_from: u32,
    reg: Reg,
};

const State = struct {
    gpa: Allocator,
    arena: Allocator,
    f: *const Function,
    target: *const Target,
    options: Options,
    reg_total: u32,
    children: std.ArrayList(Child) = .empty,
    first_child: []u32,
    ranges: std.ArrayList(Range) = .empty,
    uses: std.ArrayList(Use) = .empty,
    hints: []Hint,
    alt_hints: []Hint,
    reg_hint: []?Reg,
    tied_source: []VReg,
    tied_temp: []bool,
    remat_inst: []InstId,
    def_block: []BlockId,
    fixed: []std.ArrayList(Range),
    fixed_cursor: []u32,
    live_in: []std.ArrayList(VReg),
    slot_of: []u32,
    rep: []VReg,
    slot_classes: std.ArrayList(u8) = .empty,
    unhandled: std.PriorityQueue(u64, void, orderKey) = .empty,
    active: std.ArrayList(ActiveEntry) = .empty,
    inactive: std.ArrayList(InactiveEntry) = .empty,
    stats: Stats = .{},

    fn regId(self: *const State, reg: Reg) u32 {
        return self.target.registerBase(reg.class) + reg.index;
    }

    fn blockFrom(self: *const State, block: BlockId) u32 {
        return 2 * self.f.blocks[block].insts.start;
    }

    fn blockTo(self: *const State, block: BlockId) u32 {
        return 2 * self.f.blocks[block].insts.end();
    }

    fn blockOf(self: *const State, pos: u32) BlockId {
        const inst = @min(pos / 2, @as(u32, @intCast(self.f.inst_block.len - 1)));
        return self.f.inst_block[inst];
    }

    fn isBlockStart(self: *const State, pos: u32) bool {
        if (pos % 2 != 0) return false;
        const inst = pos / 2;
        if (inst >= self.f.inst_block.len) return false;
        return self.f.blocks[self.f.inst_block[inst]].insts.start == inst;
    }
};

fn orderKey(_: void, a: u64, b: u64) std.math.Order {
    return std.math.order(a, b);
}

fn keyOf(s: *State, child: u32) u64 {
    const c = &s.children.items[child];
    const tied_first: u64 = if (s.tied_source[c.vreg] != none and c.first) 0 else 1;
    return (@as(u64, c.start()) << 32) | (tied_first << 31) | child;
}

pub fn allocate(gpa: Allocator, f: *const Function, target: *const Target, options: Options) Error!Allocation {
    var arena_state = Working.init(gpa);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const vreg_count = f.vregCount();
    const reg_total = target.registerTotal();

    var s: State = .{
        .gpa = gpa,
        .arena = arena,
        .f = f,
        .target = target,
        .options = options,
        .reg_total = reg_total,
        .first_child = try arena.alloc(u32, vreg_count),
        .hints = try arena.alloc(Hint, vreg_count),
        .alt_hints = try arena.alloc(Hint, vreg_count),
        .reg_hint = try arena.alloc(?Reg, vreg_count),
        .tied_source = try arena.alloc(VReg, vreg_count),
        .tied_temp = try arena.alloc(bool, vreg_count),
        .remat_inst = try arena.alloc(InstId, vreg_count),
        .def_block = try arena.alloc(BlockId, vreg_count),
        .fixed = try arena.alloc(std.ArrayList(Range), reg_total),
        .fixed_cursor = try arena.alloc(u32, reg_total),
        .live_in = try arena.alloc(std.ArrayList(VReg), f.blocks.len),
        .slot_of = try arena.alloc(u32, vreg_count),
        .rep = try arena.alloc(VReg, vreg_count),
    };
    for (s.rep, 0..) |*x, v| x.* = @intCast(v);
    @memset(s.first_child, none);
    @memset(s.hints, .none);
    @memset(s.alt_hints, .none);
    @memset(s.reg_hint, null);
    @memset(s.tied_source, none);
    @memset(s.tied_temp, false);
    @memset(s.remat_inst, none);
    @memset(s.def_block, 0);
    @memset(s.fixed, .empty);
    @memset(s.fixed_cursor, 0);
    @memset(s.live_in, .empty);
    @memset(s.slot_of, none);

    try buildIntervals(&s);
    collectHints(&s);
    try scan(&s);
    return resolve(&s);
}

fn buildIntervals(s: *State) Error!void {
    const f = s.f;
    const arena = s.arena;
    const vreg_count = f.vregCount();
    for (f.blocks, 0..) |block, bid| {
        const b: BlockId = @intCast(bid);
        for (f.blockParams(b)) |p| s.def_block[p] = b;
        for (block.insts.start..block.insts.end()) |inst| {
            const ops = f.instOperands(@intCast(inst));
            for (ops) |operand| {
                if (operand.kind == .def) s.def_block[operand.vreg] = b;
            }
            if (f.insts[inst].remat) s.remat_inst[ops[0].vreg] = @intCast(inst);
        }
    }
    var w: Building = .{
        .range_head = try arena.alloc(u32, vreg_count),
        .use_head = try arena.alloc(u32, vreg_count),
        .use_tail = try arena.alloc(u32, vreg_count),
        .joined = try std.DynamicBitSetUnmanaged.initEmpty(arena, vreg_count),
    };
    @memset(w.range_head, none);
    @memset(w.use_head, none);
    @memset(w.use_tail, none);
    var use_count: usize = 0;
    for (f.operands) |operand| use_count += if (operand.kind == .def and operand.pos == .early) 2 else 1;
    try w.use_nodes.ensureTotalCapacityPrecise(arena, use_count);
    var live: SparseVRegSet = .{
        .pos = try arena.alloc(u32, vreg_count),
    };
    @memset(live.pos, none);
    var merge_buf: std.ArrayList(VReg) = .empty;
    try w.range_nodes.ensureTotalCapacity(arena, f.operands.len + f.blocks.len);

    var block_index = f.blocks.len;
    while (block_index > 0) {
        block_index -= 1;
        const b: BlockId = @intCast(block_index);
        const block = f.blocks[b];
        const from = s.blockFrom(b);
        const to = s.blockTo(b);
        live.clear();
        for (f.blockSuccs(b)) |edge| {
            for (s.live_in[edge.target].items) |v| try live.insert(arena, v);
            for (f.edgeArgs(edge)) |arg| try live.insert(arena, arg);
        }
        for (live.items.items) |v| try w.addRangeBackward(arena, v, from, to);

        var inst = block.insts.end();
        while (inst > block.insts.start) {
            inst -= 1;
            const operands = f.instOperands(inst);
            for (operands) |operand| {
                if (operand.kind != .def) continue;
                const pos = 2 * inst + @backingInt(operand.pos);
                if (live.contains(operand.vreg)) {
                    w.range_nodes.items[w.range_head[operand.vreg]].range.from = pos;
                } else {
                    try w.addRangeBackward(arena, operand.vreg, pos, 2 * inst + 2);
                }
                if (operand.pos == .early) w.addUse(operand.vreg, .{ .pos = 2 * inst + 1, .need = .reg });
                if (!f.insts[inst].remat) w.addUse(operand.vreg, .{ .pos = pos, .need = .reg });
                live.remove(operand.vreg);
                if (operand.constraint == .tied) s.tied_source[operand.vreg] = operands[operand.constraint.tied].vreg;
            }
            for (operands) |operand| {
                if (operand.kind != .use) continue;
                const pos = 2 * inst + @backingInt(operand.pos);
                try w.addRangeBackward(arena, operand.vreg, from, pos + 1);
                const need: Need = if (operand.constraint == .any and s.remat_inst[operand.vreg] == none) .any else .reg;
                w.addUse(operand.vreg, .{ .pos = pos, .need = need });
                try live.insert(arena, operand.vreg);
            }
            for (f.instClobbers(inst)) |clobber| {
                try s.fixed[s.regId(clobber)].append(arena, .{ .from = 2 * inst + 1, .to = 2 * inst + 2 });
            }
        }
        for (f.blockParams(b)) |p| {
            if (!live.contains(p)) try w.addRangeBackward(arena, p, from, from + 1);
            live.remove(p);
        }
        if (live.items.items.len != 0) {
            if (live.items.items.len > 1) {
                std.mem.sort(VReg, live.items.items, {}, std.sort.asc(VReg));
                for (live.items.items, 0..) |v, idx| live.pos[v] = @intCast(idx);
            }
            const loop_end = f.loop_end[b];
            if (loop_end != none) {
                const end_pos = s.blockTo(loop_end);
                for (live.items.items) |v| try w.addRangeBackward(arena, v, from, end_pos);
                for (b + 1..loop_end + 1) |member| {
                    try mergeSortedVRegs(arena, &s.live_in[member], live.items.items, &merge_buf);
                }
            }
            try mergeSortedVRegs(arena, &s.live_in[b], live.items.items, &merge_buf);
        }
    }
    if (s.live_in[0].items.len != 0) return error.UseBeforeDefinition;

    w.join(s);
    try s.ranges.ensureTotalCapacityPrecise(arena, w.range_nodes.items.len);
    try s.uses.ensureTotalCapacityPrecise(arena, w.use_nodes.items.len);
    var child_count: usize = 0;
    for (0..vreg_count) |v| {
        if (w.range_head[v] != none and s.rep[v] == v and f.precoloredReg(@intCast(v)) == null) child_count += 1;
    }
    try s.children.ensureTotalCapacity(arena, child_count + child_count / 2);
    for (0..vreg_count) |v| {
        if (w.range_head[v] == none or s.rep[v] != v) continue;
        if (f.precoloredReg(@intCast(v))) |reg| {
            const id = s.regId(reg);
            var at = w.range_head[v];
            while (at != none) : (at = w.range_nodes.items[at].next) try s.fixed[id].append(arena, w.range_nodes.items[at].range);
            continue;
        }
        const ranges: Span = .{ .start = @intCast(s.ranges.items.len) };
        var at = w.range_head[v];
        while (at != none) : (at = w.range_nodes.items[at].next) s.ranges.appendAssumeCapacity(w.range_nodes.items[at].range);
        const uses: Span = .{ .start = @intCast(s.uses.items.len) };
        at = w.use_head[v];
        var unsorted = w.joined.isSet(v);
        var prev_pos: u32 = 0;
        while (at != none) : (at = w.use_nodes.items[at].next) {
            const u = w.use_nodes.items[at].use;
            if (u.pos < prev_pos) unsorted = true;
            prev_pos = u.pos;
            s.uses.appendAssumeCapacity(u);
        }
        const own_ranges = s.ranges.items[ranges.start..];
        const own_uses = s.uses.items[uses.start..];
        if (unsorted) std.mem.sort(Use, own_uses, {}, earlier);
        const child: u32 = @intCast(s.children.items.len);
        try s.children.append(arena, .{
            .vreg = @intCast(v),
            .ranges = .{ .start = ranges.start, .len = @intCast(own_ranges.len) },
            .uses = .{ .start = uses.start, .len = @intCast(own_uses.len) },
            .from = own_ranges[0].from,
            .to = own_ranges[own_ranges.len - 1].to,
            .first = true,
        });
        s.first_child[v] = child;
        s.stats.intervals += 1;
    }
    for (s.fixed) |*list| {
        std.mem.sort(Range, list.items, {}, struct {
            fn lessThan(_: void, a: Range, b: Range) bool {
                return a.from < b.from;
            }
        }.lessThan);
        var kept: usize = 0;
        for (list.items) |r| {
            if (kept != 0 and r.from <= list.items[kept - 1].to) {
                list.items[kept - 1].to = @max(list.items[kept - 1].to, r.to);
            } else {
                list.items[kept] = r;
                kept += 1;
            }
        }
        list.shrinkRetainingCapacity(kept);
    }
}

const SparseVRegSet = struct {
    items: std.ArrayList(VReg) = .empty,
    pos: []u32,

    fn contains(self: *const SparseVRegSet, v: VReg) bool {
        return self.pos[v] != none;
    }

    fn insert(self: *SparseVRegSet, arena: Allocator, v: VReg) Allocator.Error!void {
        if (self.pos[v] != none) return;
        self.pos[v] = @intCast(self.items.items.len);
        try self.items.append(arena, v);
    }

    fn remove(self: *SparseVRegSet, v: VReg) void {
        const idx = self.pos[v];
        if (idx == none) return;
        const last = self.items.pop().?;
        if (idx < self.items.items.len) {
            self.items.items[idx] = last;
            self.pos[last] = idx;
        }
        self.pos[v] = none;
    }

    fn clear(self: *SparseVRegSet) void {
        for (self.items.items) |v| self.pos[v] = none;
        self.items.clearRetainingCapacity();
    }
};

fn mergeSortedVRegs(arena: Allocator, dst: *std.ArrayList(VReg), src: []const VReg, buf: *std.ArrayList(VReg)) Allocator.Error!void {
    if (src.len == 0) return;
    if (dst.items.len == 0) {
        try dst.appendSlice(arena, src);
        return;
    }
    buf.clearRetainingCapacity();
    var i: usize = 0;
    var j: usize = 0;
    const a = dst.items;
    while (i < a.len and j < src.len) {
        if (a[i] < src[j]) {
            try buf.append(arena, a[i]);
            i += 1;
        } else if (src[j] < a[i]) {
            try buf.append(arena, src[j]);
            j += 1;
        } else {
            try buf.append(arena, a[i]);
            i += 1;
            j += 1;
        }
    }
    if (i < a.len) try buf.appendSlice(arena, a[i..]);
    if (j < src.len) try buf.appendSlice(arena, src[j..]);
    if (buf.items.len > a.len) {
        dst.clearRetainingCapacity();
        try dst.appendSlice(arena, buf.items);
    }
}

const RangeNode = struct { range: Range, next: u32 };
const UseNode = struct { use: Use, next: u32 };

const Building = struct {
    range_nodes: std.ArrayList(RangeNode) = .empty,
    use_nodes: std.ArrayList(UseNode) = .empty,
    range_head: []u32,
    use_head: []u32,
    use_tail: []u32,
    joined: std.DynamicBitSetUnmanaged,

    fn addRangeBackward(self: *Building, arena: Allocator, v: usize, from: u32, to: u32) Error!void {
        var new_to = to;
        var head = self.range_head[v];
        while (head != none) {
            const last = self.range_nodes.items[head];
            if (last.range.from > new_to) break;
            new_to = @max(new_to, last.range.to);
            head = last.next;
        }
        self.range_head[v] = @intCast(self.range_nodes.items.len);
        try self.range_nodes.append(arena, .{ .range = .{ .from = from, .to = new_to }, .next = head });
    }

    fn addUse(self: *Building, v: usize, use: Use) void {
        const at: u32 = @intCast(self.use_nodes.items.len);
        self.use_nodes.appendAssumeCapacity(.{ .use = use, .next = self.use_head[v] });
        if (self.use_head[v] == none) self.use_tail[v] = at;
        self.use_head[v] = at;
    }

    fn lastRange(self: *const Building, v: usize) Range {
        var at = self.range_head[v];
        while (self.range_nodes.items[at].next != none) at = self.range_nodes.items[at].next;
        return self.range_nodes.items[at].range;
    }

    fn findRep(rep: []VReg, v: VReg) VReg {
        var r = v;
        while (rep[r] != r) r = rep[r];
        return r;
    }

    fn join(self: *Building, s: *State) void {
        const f = s.f;
        for (0..f.blocks.len) |index| {
            const b: BlockId = @intCast(index);
            const params = f.blockParams(b);
            if (params.len == 0) continue;
            const preds = f.blockPreds(b);
            if (preds.len != 1 or preds[0] >= b) continue;
            const pred = preds[0];
            const succs = f.blockSuccs(pred);
            var only: ?usize = null;
            var count: u32 = 0;
            for (succs, 0..) |e, k| {
                if (e.target != b) continue;
                only = k;
                count += 1;
            }
            if (count != 1) continue;
            const args = f.edgeArgs(succs[only.?]);
            for (params, args) |p, a| {
                if (f.precoloredReg(p) != null or f.precoloredReg(a) != null) continue;
                if (f.vreg_classes[p] != f.vreg_classes[a]) continue;
                const root = findRep(s.rep, a);
                if (root == p or s.remat_inst[root] != none) continue;
                if (self.range_head[root] == none or self.range_head[p] == none) continue;
                self.unite(root, p);
                if (self.use_head[p] != none) {
                    if (self.use_head[root] == none) {
                        self.use_head[root] = self.use_head[p];
                    } else {
                        self.use_nodes.items[self.use_tail[root]].next = self.use_head[p];
                    }
                    self.use_tail[root] = self.use_tail[p];
                }
                self.joined.set(root);
                self.range_head[p] = none;
                self.use_head[p] = none;
                s.rep[p] = root;
            }
        }
        for (f.insts, 0..) |_, inst| {
            const ops = f.instOperands(@intCast(inst));
            for (ops) |operand| {
                if (operand.kind != .def or operand.constraint != .tied) continue;
                const dst = operand.vreg;
                const temp = ops[operand.constraint.tied].vreg;
                if (f.precoloredReg(temp) != null or f.precoloredReg(dst) != null) continue;
                if (f.vreg_classes[temp] != f.vreg_classes[dst]) continue;
                const root = findRep(s.rep, temp);
                if (s.rep[dst] != dst or root == dst) continue;
                if (s.remat_inst[root] != none or s.remat_inst[dst] != none) continue;
                if (self.range_head[root] == none or self.range_head[dst] == none) continue;
                if (self.lastRange(root).to > self.range_nodes.items[self.range_head[dst]].range.from) continue;
                self.unite(root, dst);
                if (self.use_head[dst] != none) {
                    if (self.use_head[root] == none) {
                        self.use_head[root] = self.use_head[dst];
                    } else {
                        self.use_nodes.items[self.use_tail[root]].next = self.use_head[dst];
                    }
                    self.use_tail[root] = self.use_tail[dst];
                }
                self.joined.set(root);
                self.range_head[dst] = none;
                self.use_head[dst] = none;
                s.rep[dst] = root;
                s.tied_source[dst] = none;
                if (root == temp and s.def_block[temp] == s.def_block[dst] and inst > 0 and f.insts[inst - 1].copy and f.instOperands(@intCast(inst - 1))[0].vreg == temp) {
                    s.tied_temp[temp] = true;
                }
            }
        }
        for (0..s.rep.len) |v| s.rep[v] = findRep(s.rep, @intCast(v));
    }

    fn unite(self: *Building, into: usize, more: usize) void {
        const nodes = self.range_nodes.items;
        var i = self.range_head[into];
        var j = self.range_head[more];
        var head: u32 = none;
        var tail: u32 = none;
        while (i != none or j != none) {
            var picked: u32 = undefined;
            if (j == none or (i != none and nodes[i].range.from <= nodes[j].range.from)) {
                picked = i;
                i = nodes[i].next;
            } else {
                picked = j;
                j = nodes[j].next;
            }
            if (tail != none and nodes[tail].range.to >= nodes[picked].range.from) {
                nodes[tail].range.to = @max(nodes[tail].range.to, nodes[picked].range.to);
            } else {
                if (tail == none) head = picked else nodes[tail].next = picked;
                tail = picked;
            }
        }
        nodes[tail].next = none;
        self.range_head[into] = head;
    }
};

fn earlier(_: void, x: Use, y: Use) bool {
    return x.pos < y.pos;
}

fn addHint(s: *State, v: VReg, h: Hint) void {
    if (s.hints[v] == .none) {
        s.hints[v] = h;
    } else if (s.alt_hints[v] == .none) {
        s.alt_hints[v] = h;
    }
}

fn collectHints(s: *State) void {
    const f = s.f;
    for (f.insts, 0..) |data, inst| {
        if (!data.copy) continue;
        const operands = f.instOperands(@intCast(inst));
        const dst = operands[0].vreg;
        const src = operands[1].vreg;
        if (f.precoloredReg(dst)) |reg| {
            const r = s.rep[src];
            if (s.reg_hint[r] == null) s.reg_hint[r] = reg;
        } else if (f.precoloredReg(src)) |reg| {
            s.reg_hint[s.rep[dst]] = reg;
        } else {
            const rd = s.rep[dst];
            const rs = s.rep[src];
            if (rd != rs) addHint(s, rd, .{ .vreg = .{ .vreg = rs, .pos = 2 * @as(u32, @intCast(inst)) } });
        }
    }
    for (f.blocks, 0..) |_, bid| {
        const b: BlockId = @intCast(bid);
        for (f.blockSuccs(b)) |edge| {
            const succ = edge.target;
            const params = f.blockParams(succ);
            if (params.len == 0) continue;
            const args = f.edgeArgs(edge);
            if (b < succ) {
                for (params, args) |p, a| {
                    const rp = s.rep[p];
                    const ra = s.rep[a];
                    if (rp != ra) addHint(s, rp, .{ .vreg = .{ .vreg = ra, .pos = s.blockTo(b) - 1 } });
                }
            } else {
                for (params, args) |p, a| {
                    const rp = s.rep[p];
                    const ra = s.rep[a];
                    if (rp != ra) addHint(s, ra, .{ .vreg = .{ .vreg = rp, .pos = s.blockFrom(succ) } });
                }
            }
        }
    }
    var pass: u8 = 0;
    while (pass < 6) : (pass += 1) {
        var changed = false;
        var inst = f.insts.len;
        while (inst > 0) {
            inst -= 1;
            const data = f.insts[inst];
            if (data.copy) {
                const operands = f.instOperands(@intCast(inst));
                const dst = operands[0].vreg;
                const src = operands[1].vreg;
                if (f.precoloredReg(dst) == null and f.precoloredReg(src) == null) {
                    const rd = s.rep[dst];
                    const rs = s.rep[src];
                    if (s.reg_hint[rd]) |reg| {
                        if (s.reg_hint[rs] == null and f.vreg_classes[rs] == reg.class) {
                            s.reg_hint[rs] = reg;
                            changed = true;
                        }
                    }
                }
            }
            for (f.instOperands(@intCast(inst))) |operand| {
                if (operand.kind != .def) continue;
                const tied = s.tied_source[operand.vreg];
                if (tied == none) continue;
                const rd = s.rep[operand.vreg];
                const rt = s.rep[tied];
                if (s.reg_hint[rd]) |reg| {
                    if (s.reg_hint[rt] == null and f.vreg_classes[rt] == reg.class) {
                        s.reg_hint[rt] = reg;
                        changed = true;
                    }
                }
            }
        }
        for (f.blocks, 0..) |_, bid| {
            const b: BlockId = @intCast(bid);
            for (f.blockSuccs(b)) |edge| {
                const succ = edge.target;
                const params = f.blockParams(succ);
                if (params.len == 0) continue;
                const args = f.edgeArgs(edge);
                for (params, args) |p, a| {
                    const rp = s.rep[p];
                    const ra = s.rep[a];
                    if (s.reg_hint[rp]) |reg| {
                        if (s.reg_hint[ra] == null and f.vreg_classes[ra] == reg.class) {
                            s.reg_hint[ra] = reg;
                            changed = true;
                        }
                    } else if (s.reg_hint[ra]) |reg| {
                        if (s.reg_hint[rp] == null and f.vreg_classes[rp] == reg.class) {
                            s.reg_hint[rp] = reg;
                            changed = true;
                        }
                    }
                }
            }
        }
        for (f.insts, 0..) |data, i| {
            if (data.copy) {
                const operands = f.instOperands(@intCast(i));
                const dst = operands[0].vreg;
                const src = operands[1].vreg;
                if (f.precoloredReg(dst) == null and f.precoloredReg(src) == null) {
                    const rd = s.rep[dst];
                    const rs = s.rep[src];
                    if (s.reg_hint[rs]) |reg| {
                        if (s.reg_hint[rd] == null and f.vreg_classes[rd] == reg.class) {
                            s.reg_hint[rd] = reg;
                            changed = true;
                        }
                    }
                }
            }
            for (f.instOperands(@intCast(i))) |operand| {
                if (operand.kind != .def) continue;
                const tied = s.tied_source[operand.vreg];
                if (tied == none) continue;
                const rd = s.rep[operand.vreg];
                const rt = s.rep[tied];
                if (s.reg_hint[rt]) |reg| {
                    if (s.reg_hint[rd] == null and f.vreg_classes[rd] == reg.class) {
                        s.reg_hint[rd] = reg;
                        changed = true;
                    }
                }
            }
        }
        if (!changed) break;
    }
}

const Liveness = enum { known, probe };

fn locAt(s: *const State, vreg: VReg, pos: u32, comptime liveness: Liveness) ?Source {
    var child = s.first_child[s.rep[vreg]];
    if (child == none) return if (s.f.precoloredReg(vreg)) |reg| .{ .reg = reg } else null;
    while (child != none) : (child = s.children.items[child].next) {
        const c = &s.children.items[child];
        if (liveness == .known and c.next == none) {
            std.debug.assert(c.covers(s, pos));
            return c.loc;
        }
        if (c.to <= pos) continue;
        if (c.from > pos) break;
        if (c.ranges.len == 1 or c.covers(s, pos)) return c.loc;
    }
    return null;
}

fn locAtHinted(s: *const State, start_child: u32, vreg: VReg, pos: u32) ?Source {
    const rep = s.rep[vreg];
    var child = if (start_child != none and s.children.items[start_child].from <= pos) start_child else s.first_child[rep];
    if (child == none) return if (s.f.precoloredReg(vreg)) |reg| .{ .reg = reg } else null;
    while (child != none) : (child = s.children.items[child].next) {
        const c = &s.children.items[child];
        if (c.next == none) {
            std.debug.assert(c.covers(s, pos));
            return c.loc;
        }
        if (c.to <= pos) continue;
        if (c.from > pos) break;
        if (c.ranges.len == 1 or c.covers(s, pos)) return c.loc;
    }
    return null;
}

fn locAtCached(s: *const State, cursor: []u32, vreg: VReg, pos: u32, comptime liveness: Liveness) ?Source {
    const rep = s.rep[vreg];
    var child = cursor[rep];
    if (child == none) return if (s.f.precoloredReg(vreg)) |reg| .{ .reg = reg } else null;
    if (s.children.items[child].from > pos) child = s.first_child[rep];
    while (child != none) {
        const c = &s.children.items[child];
        if (liveness == .known and c.next == none) {
            std.debug.assert(c.covers(s, pos));
            cursor[rep] = child;
            return c.loc;
        }
        if (c.to <= pos) {
            child = c.next;
            continue;
        }
        if (c.from > pos) break;
        if (c.ranges.len == 1 or c.covers(s, pos)) {
            cursor[rep] = child;
            return c.loc;
        }
        child = c.next;
    }
    return null;
}

fn resolveHintReg(s: *const State, hint: Hint) ?Reg {
    return switch (hint) {
        .none => null,
        .reg => |reg| reg,
        .vreg => |h| blk: {
            const loc = locAt(s, h.vreg, h.pos, .probe) orelse break :blk null;
            break :blk switch (loc) {
                .reg => |reg| reg,
                .slot, .remat => null,
            };
        },
    };
}

fn siblingHintReg(s: *const State, cur_index: u32) ?Reg {
    const cur = &s.children.items[cur_index];
    if (cur.first) return null;
    const cur_block = s.blockOf(cur.start());
    var header_reg: ?Reg = null;
    var any_reg: ?Reg = null;
    var child = s.first_child[cur.vreg];
    while (child != none and child != cur_index) : (child = s.children.items[child].next) {
        const c = &s.children.items[child];
        const loc = c.loc orelse continue;
        if (loc != .reg) continue;
        if (any_reg == null) any_reg = loc.reg;
        const b = s.blockOf(c.start());
        if (s.f.loop_end[b] != none and b <= cur_block and cur_block <= s.f.loop_end[b]) header_reg = loc.reg;
    }
    return header_reg orelse any_reg;
}

fn hintReg(s: *const State, cur_index: u32) ?Reg {
    const cur = &s.children.items[cur_index];
    if (!cur.first) {
        if (siblingHintReg(s, cur_index)) |reg| return reg;
    }
    return resolveHintReg(s, s.hints[cur.vreg]) orelse resolveHintReg(s, s.alt_hints[cur.vreg]) orelse s.reg_hint[cur.vreg];
}

fn nextRangeFrom(s: *const State, it: *const Child, pos: u32) u32 {
    const v = it.view(s);
    const at = v.firstEndingAfter(pos);
    return v.at(at).from;
}

fn scan(s: *State) Error!void {
    for (0..s.children.items.len) |child| try s.unhandled.push(s.arena, keyOf(s, @intCast(child)));
    var prev_pos: u32 = 0;
    while (s.unhandled.pop()) |key| {
        const cur: u32 = @truncate(key & 0x7fff_ffff);
        const pos = s.children.items[cur].start();
        std.debug.assert(pos >= prev_pos);
        prev_pos = pos;
        s.stats.scan_steps += 1;
        var k: usize = 0;
        while (k < s.active.items.len) {
            const entry = s.active.items[k];
            if (entry.to <= pos) {
                _ = s.active.swapRemove(k);
            } else if (!entry.single) {
                const it = &s.children.items[entry.child];
                if (!it.covers(s, pos)) {
                    _ = s.active.swapRemove(k);
                    try s.inactive.append(s.arena, .{
                        .child = entry.child,
                        .to = entry.to,
                        .next_from = nextRangeFrom(s, it, pos),
                        .reg = entry.reg,
                    });
                } else k += 1;
            } else k += 1;
        }
        k = 0;
        while (k < s.inactive.items.len) {
            const entry = &s.inactive.items[k];
            if (entry.to <= pos) {
                _ = s.inactive.swapRemove(k);
            } else if (pos >= entry.next_from) {
                const it = &s.children.items[entry.child];
                if (it.covers(s, pos)) {
                    const moved = s.inactive.swapRemove(k);
                    try s.active.append(s.arena, .{
                        .child = moved.child,
                        .to = moved.to,
                        .reg = moved.reg,
                        .single = it.ranges.len == 1,
                    });
                } else {
                    entry.next_from = nextRangeFrom(s, it, pos);
                    k += 1;
                }
            } else k += 1;
        }
        try leaveCold(s, cur);
        if (!try tryAllocateFree(s, cur)) try allocateBlocked(s, cur);
        const cur_child = &s.children.items[cur];
        if (cur_child.loc.? == .reg) try s.active.append(s.arena, .{
            .child = cur,
            .to = cur_child.to,
            .reg = cur_child.loc.?.reg,
            .single = cur_child.ranges.len == 1,
        });
    }
}

fn coldExit(s: *const State, pos: u32, end: u32) ?u32 {
    const b = s.blockOf(pos);
    if (!s.f.blocks[b].cold) return null;
    var next: usize = b + 1;
    while (next < s.f.blocks.len) : (next += 1) {
        const at = s.blockFrom(@intCast(next));
        if (at >= end) return null;
        if (!s.f.blocks[next].cold) return if (at > pos) at else null;
    }
    return null;
}

fn leaveCold(s: *State, cur: u32) Error!void {
    const c = &s.children.items[cur];
    const at = coldExit(s, c.start(), c.end()) orelse return;
    const child = try splitChild(s, cur, at);
    try requeue(s, child);
}

fn evenFloor(pos: u32) u32 {
    return pos & ~@as(u32, 1);
}

fn optimalSplit(s: *const State, min: u32, max: u32) u32 {
    const even_max = evenFloor(max);
    std.debug.assert(even_max > min);
    const min_block = s.blockOf(min);
    const max_block = s.blockOf(even_max);
    if (min_block == max_block) return even_max;
    var best = even_max;
    var best_depth = s.f.loop_depth[max_block];
    if (best_depth == 0) return best;
    var b = max_block;
    while (b > min_block) : (b -= 1) {
        const depth = if (s.f.loop_end[b] != none) s.f.loop_depth[b] -| 1 else s.f.loop_depth[b];
        if (depth < best_depth) {
            best_depth = depth;
            best = s.blockFrom(b);
            if (best_depth == 0) break;
        }
    }
    return best;
}

fn splitChild(s: *State, child: u32, pos: u32) Error!u32 {
    const new_index: u32 = @intCast(s.children.items.len);
    try s.children.ensureUnusedCapacity(s.arena, 1);
    const c = &s.children.items[child];
    const v = c.view(s);
    const at = v.firstEndingAfter(pos);
    std.debug.assert(at < v.ranges.len);
    const straddles = v.at(at).from < pos;
    const kept: u32 = @intCast(if (straddles) at + 1 else at);
    std.debug.assert(kept != 0);
    const uses = s.uses.items[c.uses.start..][0..c.uses.len];
    var use_keep: u32 = 0;
    for (uses, 0..) |u, index| {
        if (u.pos >= pos) continue;
        if (index != use_keep) {
            std.mem.copyBackwards(Use, uses[use_keep + 1 .. index + 1], uses[use_keep..index]);
            uses[use_keep] = u;
        }
        use_keep += 1;
    }
    s.children.appendAssumeCapacity(.{
        .vreg = c.vreg,
        .ranges = .{ .start = c.ranges.start + @as(u32, @intCast(at)), .len = c.ranges.len - @as(u32, @intCast(at)) },
        .uses = .{ .start = c.uses.start + use_keep, .len = c.uses.len - use_keep },
        .from = if (straddles) pos else v.at(at).from,
        .to = c.to,
        .next = c.next,
        .first = false,
    });
    c.to = if (straddles) pos else v.at(at - 1).to;
    c.ranges.len = kept;
    c.uses.len = use_keep;
    c.next = new_index;
    s.stats.splits += 1;
    return new_index;
}

fn assignSlot(s: *State, child: u32) Error!void {
    const vreg = s.children.items[child].vreg;
    if (s.remat_inst[vreg] != none) {
        s.children.items[child].loc = .{ .remat = s.remat_inst[vreg] };
        return;
    }
    if (s.slot_of[vreg] == none) {
        s.slot_of[vreg] = @intCast(s.slot_classes.items.len);
        try s.slot_classes.append(s.arena, s.f.vreg_classes[vreg]);
        s.stats.spilled_vregs += 1;
    }
    s.children.items[child].loc = .{ .slot = s.slot_of[vreg] };
}

fn blockWeight(f: *const Function, block: BlockId) u64 {
    if (f.blocks[block].cold) return 1;
    const depth: u6 = @intCast(@min(f.loop_depth[block], @as(u8, 6)));
    return @as(u64, 4) << (depth * 3);
}

fn reloadWeight(s: *const State, from: u32, next_use: u32) u64 {
    if (next_use == max_pos) return 0;
    if (evenFloor(next_use) <= from) return blockWeight(s.f, s.blockOf(next_use));
    const split_pos = optimalSplit(s, from, next_use);
    const b = s.blockOf(split_pos);
    if (s.isBlockStart(split_pos) and s.f.loop_end[b] != none and s.blockOf(from) < b) {
        const depth: u6 = @intCast(@min(s.f.loop_depth[b] -| 1, @as(u8, 6)));
        if (s.f.blocks[b].cold) return 1;
        return @as(u64, 4) << (depth * 3);
    }
    return blockWeight(s.f, b);
}

fn remainingUseWeight(s: *const State, start_child: *const Child, pos: u32) u64 {
    var total: u64 = 0;
    var c = start_child;
    while (true) {
        const uses = s.uses.items[c.uses.start..][0..c.uses.len];
        var lo: usize = 0;
        var hi: usize = uses.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (uses[mid].pos < pos) lo = mid + 1 else hi = mid;
        }
        for (uses[lo..]) |u| {
            if (u.need == .reg) total +|= blockWeight(s.f, s.blockOf(u.pos));
        }
        if (c.next == none) break;
        c = &s.children.items[c.next];
    }
    return total;
}

fn spillCost(s: *const State, it: *const Child, pos: u32, include_total: bool) u64 {
    const next = it.nextRegUse(s, pos);
    const freq = reloadWeight(s, pos, next);
    const total: u64 = if (include_total and next != max_pos) remainingUseWeight(s, it, pos) else 0;
    if (s.remat_inst[it.vreg] != none) return freq +| total;
    var cost: u64 = 2 *| freq +| total;
    if (s.slot_of[s.rep[it.vreg]] == none) {
        cost +|= 2 *| blockWeight(s.f, s.def_block[s.rep[it.vreg]]);
    }
    return cost;
}

fn requeue(s: *State, child: u32) Error!void {
    try s.unhandled.push(s.arena, keyOf(s, child));
}

fn fixedNext(s: *State, reg_id: u32, cur: *const Child) u32 {
    const ranges = s.fixed[reg_id].items;
    if (ranges.len == 0) return max_pos;
    const after = cur.from;
    var fi: usize = s.fixed_cursor[reg_id];
    while (fi < ranges.len and ranges[fi].to <= after) fi += 1;
    s.fixed_cursor[reg_id] = @intCast(fi);
    if (fi >= ranges.len) return max_pos;
    if (cur.ranges.len == 1) {
        const r = ranges[fi];
        return if (r.from < cur.to) @max(r.from, after) else max_pos;
    }
    return firstIntersectionAt(ranges, fi, cur.view(s), after);
}

fn tiedReg(s: *const State, cur_index: u32) ?Reg {
    const c = &s.children.items[cur_index];
    const source = s.tied_source[c.vreg];
    if (source == none or !c.first) return null;
    const loc = locAt(s, source, c.start() - 1, .probe) orelse return null;
    return loc.reg;
}

fn tryAllocateFree(s: *State, cur_index: u32) Error!bool {
    const cur = &s.children.items[cur_index];
    const class = s.f.vreg_classes[cur.vreg];
    const desc = s.target.classes[class];
    var free_until: [64]u32 = @splat(0);
    for (desc.allocatable) |index| free_until[index] = max_pos;
    for (s.active.items) |entry| {
        if (entry.reg.class == class) free_until[entry.reg.index] = 0;
    }
    if (!cur.first) for (s.inactive.items) |entry| {
        if (entry.reg.class != class) continue;
        if (cur.to <= entry.next_from) continue;
        const at = if (cur.ranges.len == 1) entry.next_from else firstIntersection(s.children.items[entry.child].view(s), cur.view(s), cur.from);
        free_until[entry.reg.index] = @min(free_until[entry.reg.index], at);
    };
    const base = s.target.registerBase(class);
    const start = cur.start();
    const end = cur.end();
    if (s.remat_inst[cur.vreg] != none) {
        const first_reg_use = cur.nextRegUse(s, start);
        if (first_reg_use == max_pos) {
            try assignSlot(s, cur_index);
            return true;
        }
        const start_blk = s.blockOf(start);
        const use_blk = s.blockOf(first_reg_use);
        if (use_blk != start_blk and evenFloor(first_reg_use) > start and
            s.f.blocks[start_blk].succs.len > 1 and
            s.f.loop_depth[use_blk] <= s.f.loop_depth[start_blk])
        {
            const at = optimalSplit(s, start, first_reg_use);
            if (at > start) {
                try assignSlot(s, cur_index);
                const child = try splitChild(s, cur_index, at);
                try requeue(s, child);
                return true;
            }
        }
    }
    if (!cur.first and s.slot_of[s.rep[cur.vreg]] != none) {
        const first_reg_use = cur.nextRegUse(s, start);
        if (first_reg_use == max_pos) {
            if (siblingHintReg(s, cur_index)) |sib| {
                if (sib.class == class and isAllocatable(desc, sib.index) and
                    free_until[sib.index] >= end and fixedNext(s, base + sib.index, cur) >= end)
                {
                    try take(s, cur_index, sib.index, max_pos);
                    return true;
                }
            }
            try assignSlot(s, cur_index);
            return true;
        }
        const start_blk = s.blockOf(start);
        const use_blk = s.blockOf(first_reg_use);
        var keep_loop_home = false;
        if (s.isBlockStart(start) and s.f.loop_end[start_blk] != none) {
            const loop_to = s.blockTo(s.f.loop_end[start_blk]);
            const uses_in_loop = useWeight(s, cur, start, loop_to);
            for (desc.allocatable) |idx| {
                if (free_until[idx] >= loop_to and !clobberOutweighs(s, base + idx, start, loop_to, uses_in_loop)) {
                    keep_loop_home = true;
                    break;
                }
            }
        }
        if (!keep_loop_home and use_blk != start_blk and evenFloor(first_reg_use) > start) {
            const at = optimalSplit(s, start, first_reg_use);
            const at_blk = s.blockOf(at);
            const at_depth = if (s.isBlockStart(at) and s.f.loop_end[at_blk] != none)
                s.f.loop_depth[at_blk] -| 1
            else
                s.f.loop_depth[at_blk];
            if (at > start and at_depth <= s.f.loop_depth[start_blk]) {
                try assignSlot(s, cur_index);
                const child = try splitChild(s, cur_index, at);
                try requeue(s, child);
                return true;
            }
        }
    }
    const usable = struct {
        fn check(until: u32, from: u32, to: u32) bool {
            return until >= to or evenFloor(until) > from;
        }
    }.check;

    if (tiedReg(s, cur_index)) |reg| {
        const until = @min(free_until[reg.index], fixedNext(s, base + reg.index, cur));
        if (!usable(until, start, end)) return false;
        try take(s, cur_index, reg.index, until);
        return true;
    }

    var chosen: ?u8 = null;
    var best_until: u32 = 0;
    const sibling = siblingHintReg(s, cur_index);
    const candidate_hints = if (!cur.first)
        [_]?Reg{ sibling, resolveHintReg(s, s.hints[cur.vreg]), resolveHintReg(s, s.alt_hints[cur.vreg]), s.reg_hint[cur.vreg] }
    else
        [_]?Reg{ resolveHintReg(s, s.hints[cur.vreg]), resolveHintReg(s, s.alt_hints[cur.vreg]), s.reg_hint[cur.vreg], null };
    for (candidate_hints) |maybe_reg| {
        const reg = maybe_reg orelse continue;
        if (reg.class != class or !isAllocatable(desc, reg.index)) continue;
        const until = @min(free_until[reg.index], fixedNext(s, base + reg.index, cur));
        if (until >= end) {
            try take(s, cur_index, reg.index, until);
            return true;
        }
        free_until[reg.index] = until;
        if (until > best_until) {
            best_until = until;
            chosen = reg.index;
        }
    }
    for (desc.allocatable) |index| {
        if (free_until[index] <= best_until) continue;
        const until = @min(free_until[index], fixedNext(s, base + index, cur));
        if (until <= best_until) continue;
        best_until = until;
        chosen = index;
        if (until == max_pos) break;
    }
    const index = chosen orelse return false;
    if (!usable(best_until, start, end)) return false;
    if (best_until < end) {
        const first_reg_use = cur.nextRegUse(s, start);
        const b = s.blockOf(start);
        const is_loop_header = s.isBlockStart(start) and s.f.loop_end[b] != none;
        const loop_end_pos: u32 = if (is_loop_header) s.blockTo(s.f.loop_end[b]) else 0;
        const rem_uses = useWeight(s, cur, best_until, end);
        if (rem_uses > 0) {
            var has_longer_reg = false;
            for (desc.allocatable) |cand| {
                if (fixedNext(s, base + cand, cur) > best_until) {
                    has_longer_reg = true;
                    break;
                }
            }
            if (has_longer_reg) {
                if (is_loop_header and best_until < loop_end_pos) return false;
                if (s.f.loop_depth[s.blockOf(best_until)] > 0 or s.f.loop_depth[b] > 0) return false;
            }
        }
        if (first_reg_use == max_pos or evenFloor(first_reg_use) > start) {
            const dead_before_split = first_reg_use >= best_until;
            const header_without_home = is_loop_header and
                best_until < loop_end_pos and
                first_reg_use >= s.blockTo(b);
            if (header_without_home) return false;
            if (dead_before_split) {
                try assignSlot(s, cur_index);
                if (first_reg_use != max_pos) {
                    const at = optimalSplit(s, start, first_reg_use);
                    const child = try splitChild(s, cur_index, at);
                    try requeue(s, child);
                }
                return true;
            }
        }
    }
    try take(s, cur_index, index, best_until);
    return true;
}

fn useWeight(s: *const State, c: *const Child, from: u32, to: u32) u64 {
    if (s.remat_inst[c.vreg] != none) return 0;
    var total: u64 = 0;
    var last: BlockId = none;
    for (s.uses.items[c.uses.start..][0..c.uses.len]) |u| {
        if (u.pos < from or u.need != .reg) continue;
        if (u.pos >= to) break;
        const b = s.blockOf(u.pos);
        if (b == last) continue;
        last = b;
        total +|= blockWeight(s.f, b);
    }
    return total;
}

fn clobberWeight(s: *const State, reg_id: u32, from: u32, to: u32, cap: u64) u64 {
    const ranges = s.fixed[reg_id].items;
    var lo: usize = 0;
    var hi: usize = ranges.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (ranges[mid].to <= from) lo = mid + 1 else hi = mid;
    }
    var total: u64 = 0;
    for (ranges[lo..]) |r| {
        if (r.from >= to or total >= cap) break;
        total +|= 2 *| blockWeight(s.f, s.blockOf(@max(r.from, from)));
    }
    return total;
}

fn clobberOutweighs(s: *const State, reg_id: u32, from: u32, to: u32, uses: u64) bool {
    const weight = clobberWeight(s, reg_id, from, to, @max(uses, 1));
    return weight != 0 and weight >= uses;
}

fn hasMultipleBackEdges(f: *const Function, header: BlockId) bool {
    var count: u32 = 0;
    for (f.blockPreds(header)) |pred| {
        if (pred >= header) {
            count += 1;
            if (count >= 2) return true;
        }
    }
    return false;
}

fn isAllocatable(desc: function.ClassDesc, index: u8) bool {
    return std.mem.indexOfScalar(u8, desc.allocatable, index) != null;
}

fn take(s: *State, cur_index: u32, index: u8, until: u32) Error!void {
    const cur = &s.children.items[cur_index];
    const class = s.f.vreg_classes[cur.vreg];
    cur.loc = .{ .reg = .{ .class = class, .index = index } };
    var eff_until = until;
    if (!cur.first and s.slot_of[s.rep[cur.vreg]] != none) {
        var end_b = s.blockOf(cur.start());
        if (s.isBlockStart(cur.start()) and s.f.loop_end[end_b] != none) {
            const loop_end = s.f.loop_end[end_b];
            if (s.blockTo(loop_end) <= eff_until and s.blockTo(loop_end) <= cur.end()) {
                end_b = loop_end;
            }
        }
        while (end_b + 1 < s.f.blocks.len) {
            var falls_to_next = false;
            for (s.f.blockSuccs(end_b)) |edge| {
                if (edge.target == end_b + 1) {
                    falls_to_next = true;
                    break;
                }
            }
            if (!falls_to_next) break;
            if (s.blockTo(end_b) >= eff_until or s.blockTo(end_b) >= cur.end()) break;
            end_b += 1;
        }
        if (end_b + 1 < s.f.blocks.len) {
            const b_end = s.blockTo(end_b);
            if (b_end > cur.start() and b_end < cur.end() and b_end < eff_until) {
                var falls_to_next = false;
                for (s.f.blockSuccs(end_b)) |edge| {
                    if (edge.target == end_b + 1) {
                        falls_to_next = true;
                        break;
                    }
                }
                if (!falls_to_next) eff_until = b_end;
            }
        }
    }
    if (eff_until < cur.end()) {
        const at = optimalSplit(s, cur.start(), eff_until);
        const child = try splitChild(s, cur_index, at);
        try requeue(s, child);
    }
}

fn allocateBlocked(s: *State, cur_index: u32) Error!void {
    const cur = &s.children.items[cur_index];
    const class = s.f.vreg_classes[cur.vreg];
    const desc = s.target.classes[class];
    const start = cur.start();
    const end = cur.end();
    var next_use: [64]u32 = @splat(0);
    var block_pos: [64]u32 = @splat(0);
    var evict_cost: [64]u64 = @splat(0);
    for (desc.allocatable) |index| {
        next_use[index] = max_pos;
        block_pos[index] = max_pos;
    }
    const start_block = s.blockOf(start);
    const loop_to: u32 = if (s.isBlockStart(start) and s.f.loop_end[start_block] != none)
        s.blockTo(s.f.loop_end[start_block])
    else
        0;
    for (s.active.items) |entry| {
        const reg = entry.reg;
        if (reg.class != class) continue;
        const it = &s.children.items[entry.child];
        const next = it.nextRegUse(s, start);
        next_use[reg.index] = @min(next_use[reg.index], next);
        if (next == max_pos or evenFloor(next) > start) {
            const keep_hot = loop_to != 0 or (s.fixed[s.regId(reg)].items.len == 0 and s.slot_of[s.rep[it.vreg]] == none);
            evict_cost[reg.index] +|= spillCost(s, it, start, keep_hot);
        }
    }
    for (s.inactive.items) |entry| {
        const reg = entry.reg;
        if (reg.class != class) continue;
        if (cur.to <= entry.next_from) continue;
        const it = &s.children.items[entry.child];
        if (cur.ranges.len > 1 and firstIntersection(it.view(s), cur.view(s), start) == max_pos) continue;
        const next = it.nextRegUse(s, start);
        next_use[reg.index] = @min(next_use[reg.index], next);
        if (next == max_pos or evenFloor(next) > start) {
            const keep_hot = loop_to != 0 or (s.fixed[s.regId(reg)].items.len == 0 and s.slot_of[s.rep[it.vreg]] == none);
            evict_cost[reg.index] +|= spillCost(s, it, start, keep_hot);
        }
    }
    const forced = tiedReg(s, cur_index);
    const first_reg_use = cur.nextRegUse(s, start);
    const cur_spillable = forced == null and (first_reg_use == max_pos or evenFloor(first_reg_use) > start);
    const cur_cost_if_clobbered: u64 = if (loop_to != 0) spillCost(s, cur, start, true) else 0;
    const uses_in_loop: u64 = if (loop_to != 0) useWeight(s, cur, start, loop_to) else 0;
    for (desc.allocatable) |index| {
        const reg_id = s.regId(.{ .class = class, .index = index });
        const at = fixedNext(s, reg_id, cur);
        block_pos[index] = @min(block_pos[index], at);
        next_use[index] = @min(next_use[index], at);
        if (loop_to != 0 and at < loop_to) {
            const clobbers = clobberWeight(s, reg_id, start, loop_to, @max(uses_in_loop, 1));
            if (clobbers >= uses_in_loop and cur_spillable and end >= loop_to) {
                block_pos[index] = start;
            } else if (clobbers >= uses_in_loop) {
                evict_cost[index] +|= cur_cost_if_clobbered;
            } else {
                evict_cost[index] +|= clobbers;
            }
        } else if (at < end and at > start and evenFloor(at) > start) {
            if (cur_spillable and at <= first_reg_use) {
                block_pos[index] = start;
            } else {
                evict_cost[index] +|= @max(reloadWeight(s, start, at), useWeight(s, cur, at, end));
            }
        }
    }
    var chosen: u8 = undefined;
    var found = false;
    if (forced) |reg| {
        chosen = reg.index;
        found = true;
    } else {
        var best_cost: u64 = std.math.maxInt(u64);
        var best_next: u32 = 0;
        for (desc.allocatable) |index| {
            const can_take = block_pos[index] > start and (block_pos[index] >= end or evenFloor(block_pos[index]) > start);
            const can_evict = next_use[index] == max_pos or evenFloor(next_use[index]) > start;
            if (!can_take or !can_evict) continue;
            const cost = evict_cost[index];
            if (!found or cost < best_cost or (cost == best_cost and next_use[index] > best_next)) {
                best_cost = cost;
                best_next = next_use[index];
                chosen = index;
                found = true;
            }
        }
        if (found) {
            if (hintReg(s, cur_index)) |reg| {
                if (reg.class == class and isAllocatable(desc, reg.index)) {
                    const can_take = block_pos[reg.index] > start and (block_pos[reg.index] >= end or evenFloor(block_pos[reg.index]) > start);
                    const can_evict = next_use[reg.index] == max_pos or evenFloor(next_use[reg.index]) > start;
                    if (can_take and can_evict and evict_cost[reg.index] == best_cost and next_use[reg.index] == best_next) chosen = reg.index;
                }
            }
        }
    }
    if (!found) {
        if (!cur_spillable) return error.Overconstrained;
        try assignSlot(s, cur_index);
        if (first_reg_use != max_pos) {
            const at = optimalSplit(s, start, first_reg_use);
            const child = try splitChild(s, cur_index, at);
            try requeue(s, child);
        }
        return;
    }
    if (cur_spillable) {
        const cur_cost = spillCost(s, cur, start, loop_to != 0);
        if (cur_cost < evict_cost[chosen] or (cur_cost == evict_cost[chosen] and first_reg_use > next_use[chosen])) {
            try assignSlot(s, cur_index);
            if (first_reg_use != max_pos) {
                const at = optimalSplit(s, start, first_reg_use);
                const child = try splitChild(s, cur_index, at);
                try requeue(s, child);
            }
            return;
        }
    }
    if (block_pos[chosen] <= start or (block_pos[chosen] < cur.end() and evenFloor(block_pos[chosen]) <= start)) return error.Overconstrained;
    if (next_use[chosen] <= start and first_reg_use <= start) return error.Overconstrained;
    try take(s, cur_index, chosen, block_pos[chosen]);
    const reg: Reg = .{ .class = class, .index = chosen };

    var k: usize = 0;
    while (k < s.active.items.len) {
        const entry = s.active.items[k];
        if (!entry.reg.eql(reg)) {
            k += 1;
            continue;
        }
        _ = s.active.orderedRemove(k);
        try evict(s, entry.child, start);
    }
    k = 0;
    while (k < s.inactive.items.len) {
        const entry = s.inactive.items[k];
        if (!entry.reg.eql(reg)) {
            k += 1;
            continue;
        }
        const cur_c = &s.children.items[cur_index];
        if (cur_c.to <= entry.next_from or (cur_c.ranges.len > 1 and firstIntersection(s.children.items[entry.child].view(s), cur_c.view(s), start) == max_pos)) {
            k += 1;
            continue;
        }
        _ = s.inactive.orderedRemove(k);
        try evict(s, entry.child, start);
    }
}

fn evict(s: *State, victim: u32, pos: u32) Error!void {
    const it = &s.children.items[victim];
    if (pos >= it.end()) return;
    var spilled = victim;
    const elide_remat = it.first and s.remat_inst[it.vreg] != none and
        s.blockOf(it.start()) == s.blockOf(pos) and it.nextRegUse(s, it.start()) >= pos;
    if (pos > it.start() and !elide_remat) {
        var split_pos = pos;
        if (s.f.loop_depth[s.blockOf(pos)] >= 1) {
            const prev = it.prevUseBefore(s, pos);
            const min_p = @max(it.start(), prev);
            if (evenFloor(pos) > min_p) {
                const opt = optimalSplit(s, min_p, pos);
                const opt_blk = s.blockOf(opt);
                const opt_is_hdr = s.isBlockStart(opt) and s.f.loop_end[opt_blk] != none;
                const opt_depth = if (opt_is_hdr) s.f.loop_depth[opt_blk] -| 1 else s.f.loop_depth[opt_blk];
                if (opt > it.start() and opt < pos and opt_depth < s.f.loop_depth[s.blockOf(pos)] and !(opt_is_hdr and hasMultipleBackEdges(s.f, opt_blk))) {
                    split_pos = opt;
                }
            }
        }
        spilled = try splitChild(s, victim, split_pos);
        if (s.children.items[spilled].start() > pos) {
            try requeue(s, spilled);
            return;
        }
    }
    const next = s.children.items[spilled].nextRegUse(s, pos);
    if (evenFloor(next) <= pos) return error.Overconstrained;
    try assignSlot(s, spilled);
    if (coldExit(s, pos, @min(next, s.children.items[spilled].end()))) |at| {
        const back = try splitChild(s, spilled, at);
        try requeue(s, back);
    } else if (next != max_pos) {
        const at = optimalSplit(s, pos, next);
        const reload = try splitChild(s, spilled, at);
        try requeue(s, reload);
    }
}

fn resolve(s: *State) Error!Allocation {
    const f = s.f;
    const gpa = s.gpa;
    const arena = s.arena;
    const class_count: u32 = @intCast(s.target.classes.len);
    const vreg_slot_count: u32 = @intCast(s.slot_classes.items.len);
    var emergency_used = false;

    const cursor = try arena.dupe(u32, s.first_child);
    const operand_locs = try gpa.alloc(Location, f.operands.len);
    errdefer gpa.free(operand_locs);
    var elided: []bool = &.{};
    errdefer if (elided.len != 0) gpa.free(elided);
    for (f.insts, 0..) |data, inst| {
        for (f.operands[data.operands.start..data.operands.end()], data.operands.start..) |operand, at| {
            const pos = 2 * @as(u32, @intCast(inst)) + @backingInt(operand.pos);
            const src = locAtCached(s, cursor, operand.vreg, pos, .known).?;
            if (src == .remat) {
                std.debug.assert(data.remat and operand.kind == .def);
                if (elided.len == 0) {
                    elided = try gpa.alloc(bool, f.insts.len);
                    @memset(elided, false);
                }
                elided[inst] = true;
                const class = f.vreg_classes[operand.vreg];
                operand_locs[at] = .{ .reg = .{ .class = class, .index = s.target.classes[class].allocatable[0] } };
            } else {
                operand_locs[at] = src.toLocation();
            }
            if (data.copy and operand.kind == .def) {
                const src_v = f.operands[data.operands.start + 1].vreg;
                if (locAtCached(s, cursor, src_v, 2 * @as(u32, @intCast(inst)), .probe)) |src_loc| {
                    if (src_loc.eqlLoc(operand_locs[at])) s.stats.elided_copies += 1;
                }
            }
        }
    }

    var all_moves: std.ArrayList(Move) = .empty;
    defer all_moves.deinit(gpa);
    const gap_moves = try gpa.alloc(Span, f.insts.len);
    errdefer gpa.free(gap_moves);
    var group: std.ArrayList(Move) = .empty;
    @memcpy(cursor, s.first_child);
    try resolveGaps(s, cursor, gap_moves, &all_moves, &group, &emergency_used);

    const edge_moves = try gpa.alloc(Span, f.edges.len);
    errdefer gpa.free(edge_moves);
    const entry = try gpa.alloc(Span, f.blocks.len);
    errdefer gpa.free(entry);
    var facts: std.ArrayList(Fact) = .empty;
    defer facts.deinit(gpa);
    var parallel: std.ArrayList(Move) = .empty;
    @memcpy(cursor, s.first_child);
    for (f.blocks, 0..) |block, b| {
        const fact_start: u32 = @intCast(facts.items.len);
        const entry_pos = s.blockFrom(@intCast(b));
        for (s.live_in[b].items) |v| try appendFacts(s, cursor, gpa, &facts, v, entry_pos);
        for (f.blockParams(@intCast(b))) |p| try appendFacts(s, cursor, gpa, &facts, p, entry_pos);
        entry[b] = .{ .start = fact_start, .len = @as(u32, @intCast(facts.items.len)) - fact_start };
        const end_pos = s.blockTo(@intCast(b)) - 1;
        for (f.blockSuccs(@intCast(b)), block.succs.start..) |edge, edge_index| {
            parallel.clearRetainingCapacity();
            const succ = edge.target;
            const begin = s.blockFrom(succ);
            var occupied: [8]u64 = @splat(0);
            for (s.live_in[succ].items) |v| {
                const src = locAtCached(s, cursor, v, end_pos, .known).?;
                const dst = locAtHinted(s, cursor[s.rep[v]], v, begin).?;
                markOccupied(&occupied, src);
                markOccupied(&occupied, dst);
                if (src.eql(dst) or dst != .reg) continue;
                try parallel.append(arena, .{ .src = src, .dst = dst.toLocation() });
            }
            for (f.blockParams(succ), f.edgeArgs(edge)) |p, a| {
                const src = locAtCached(s, cursor, a, end_pos, .known).?;
                const dst = locAtHinted(s, cursor[s.rep[p]], p, begin).?;
                markOccupied(&occupied, src);
                markOccupied(&occupied, dst);
                const slot = s.slot_of[s.rep[p]];
                const same_slot = dst == .slot and s.rep[a] == s.rep[p] and dst.slot == slot;
                if (!src.eql(dst) and !same_slot) try parallel.append(arena, .{ .src = src, .dst = dst.toLocation() });
                if (slot != none and dst == .reg and s.rep[p] == p and s.rep[a] != s.rep[p] and !(src == .slot and src.slot == slot)) try parallel.append(arena, .{ .src = src, .dst = .{ .slot = slot } });
            }
            const start: u32 = @intCast(all_moves.items.len);
            for (0..class_count) |class| {
                group.clearRetainingCapacity();
                for (parallel.items) |move| {
                    if (moveClass(s, move) == class) try group.append(arena, move);
                }
                if (group.items.len == 0) continue;
                if (hasCycle(group.items)) s.stats.cycle_breaks += 1;
                try resolveGroup(s, group.items, @intCast(class), occupied[class], vreg_slot_count, &all_moves, &emergency_used);
            }
            edge_moves[edge_index] = .{ .start = start, .len = @as(u32, @intCast(all_moves.items.len)) - start };
            s.stats.edge_moves += edge_moves[edge_index].len;
            if (succ <= b) s.stats.back_edge_moves += edge_moves[edge_index].len;
        }
    }

    for (all_moves.items) |move| switch (move.src) {
        .reg => if (move.dst == .reg) {
            s.stats.copies += 1;
        } else {
            s.stats.stores += 1;
        },
        .slot => if (move.dst == .reg) {
            s.stats.reloads += 1;
        } else {
            s.stats.memory_moves += 1;
        },
        .remat => s.stats.remats += 1,
    };

    var slot_classes: std.ArrayList(u8) = .empty;
    defer slot_classes.deinit(gpa);
    try slot_classes.appendSlice(gpa, s.slot_classes.items);
    if (emergency_used) {
        for (0..class_count) |class| {
            try slot_classes.append(gpa, @intCast(class));
            try slot_classes.append(gpa, @intCast(class));
        }
        s.stats.emergency_slots = 2 * class_count;
    }

    const moves = try all_moves.toOwnedSlice(gpa);
    errdefer gpa.free(moves);
    const stated = try facts.toOwnedSlice(gpa);
    errdefer gpa.free(stated);
    return .{
        .operand_locs = operand_locs,
        .gap_moves = gap_moves,
        .edge_moves = edge_moves,
        .moves = moves,
        .entry = entry,
        .facts = stated,
        .slot_classes = try slot_classes.toOwnedSlice(gpa),
        .elided = elided,
        .stats = s.stats,
    };
}

fn resolveGaps(s: *State, cursor: []u32, gap_moves: []Span, all_moves: *std.ArrayList(Move), group: *std.ArrayList(Move), emergency_used: *bool) Error!void {
    if (s.stats.splits == 0 and s.slot_classes.items.len == 0) {
        @memset(gap_moves, .{});
        return;
    }
    const f = s.f;
    const arena = s.arena;
    const class_count = s.target.classes.len;
    const vreg_slot_count: u32 = @intCast(s.slot_classes.items.len);
    const gap_parallel = try arena.alloc(std.ArrayList(Move), f.insts.len);
    @memset(gap_parallel, .empty);
    for (0..f.vregCount()) |v| {
        if (s.rep[v] != v) continue;
        var before = s.first_child[v];
        while (before != none and s.children.items[before].next != none) : (before = s.children.items[before].next) {
            const a = &s.children.items[before];
            const b = &s.children.items[a.next];
            const at = b.start();
            if (a.end() != at or s.isBlockStart(at)) continue;
            const dst = b.loc.?;
            if (dst != .reg) continue;
            std.debug.assert(at % 2 == 0);
            if (a.loc.?.eql(dst)) continue;
            try gap_parallel[at / 2].append(arena, .{ .src = a.loc.?, .dst = dst.toLocation() });
        }
    }
    for (f.insts, 0..) |data, inst| {
        for (f.operands[data.operands.start..data.operands.end()]) |operand| {
            if (operand.kind != .def) continue;
            if (s.tied_temp[operand.vreg]) continue;
            const slot = s.slot_of[s.rep[operand.vreg]];
            if (slot == none) continue;
            const pos = 2 * @as(u32, @intCast(inst)) + @backingInt(operand.pos);
            const loc = locAtCached(s, cursor, operand.vreg, pos, .known).?;
            if (loc != .reg) continue;
            try gap_parallel[inst + 1].append(arena, .{ .src = loc, .dst = .{ .slot = slot } });
        }
    }

    for (gap_parallel, 0..) |parallel, inst| {
        const start: u32 = @intCast(all_moves.items.len);
        if (parallel.items.len != 0) {
            for (0..class_count) |class| {
                group.clearRetainingCapacity();
                for (parallel.items) |move| {
                    if (moveClass(s, move) == class) try group.append(arena, move);
                }
                if (group.items.len == 0) continue;
                var occupied: u64 = 0;
                if (hasCycle(group.items)) {
                    occupied = occupiedAt(s, @intCast(class), 2 * @as(u32, @intCast(inst)));
                    s.stats.cycle_breaks += 1;
                }
                try resolveGroup(s, group.items, @intCast(class), occupied, vreg_slot_count, all_moves, emergency_used);
            }
        }
        gap_moves[inst] = .{ .start = start, .len = @as(u32, @intCast(all_moves.items.len)) - start };
        s.stats.gap_moves += gap_moves[inst].len;
    }
}

fn appendFacts(s: *const State, cursor: []u32, gpa: Allocator, facts: *std.ArrayList(Fact), v: VReg, pos: u32) Error!void {
    const loc = locAtCached(s, cursor, v, pos, .known).?;
    if (loc == .remat) return;
    const concrete = loc.toLocation();
    try facts.append(gpa, .{ .vreg = v, .loc = concrete });
    const slot = s.slot_of[s.rep[v]];
    if (slot != none and !(concrete == .slot and concrete.slot == slot)) try facts.append(gpa, .{ .vreg = v, .loc = .{ .slot = slot } });
}

fn markOccupied(occupied: *[8]u64, loc: Source) void {
    switch (loc) {
        .reg => |reg| occupied[reg.class] |= @as(u64, 1) << @intCast(reg.index),
        .slot, .remat => {},
    }
}

fn moveClass(s: *const State, move: Move) u8 {
    return switch (move.dst) {
        .reg => |reg| reg.class,
        .slot => |k| s.slot_classes.items[k],
    };
}

fn hasCycle(group: []const Move) bool {
    var pending: [64]bool = @splat(true);
    if (group.len > pending.len) return true;
    var remaining = group.len;
    var progress = true;
    while (remaining != 0 and progress) {
        progress = false;
        for (group, 0..) |candidate, index| {
            if (!pending[index]) continue;
            var blocked = false;
            for (group, 0..) |other, j| {
                if (!pending[j] or j == index) continue;
                if (other.src.eqlLoc(candidate.dst)) blocked = true;
            }
            if (!blocked) {
                pending[index] = false;
                remaining -= 1;
                progress = true;
            }
        }
    }
    return remaining != 0;
}

fn occupiedAt(s: *const State, class: u8, pos: u32) u64 {
    var mask: u64 = 0;
    for (s.children.items) |*c| {
        const loc = c.loc orelse continue;
        if (loc != .reg or loc.reg.class != class) continue;
        if (c.covers(s, pos) or (pos > 0 and c.covers(s, pos - 1))) mask |= @as(u64, 1) << @intCast(loc.reg.index);
    }
    const desc = s.target.classes[class];
    for (0..desc.register_count) |index| {
        const id = s.regId(.{ .class = class, .index = @intCast(index) });
        for (s.fixed[id].items) |r| {
            if ((r.from <= pos and pos < r.to) or (pos > 0 and r.from <= pos - 1 and pos - 1 < r.to)) mask |= @as(u64, 1) << @intCast(index);
        }
    }
    return mask;
}

fn resolveGroup(
    s: *State,
    group: []const Move,
    class: u8,
    occupied: u64,
    vreg_slot_count: u32,
    out: *std.ArrayList(Move),
    emergency_used: *bool,
) Error!void {
    var busy = occupied;
    for (group) |move| {
        if (move.src == .reg) busy |= @as(u64, 1) << @intCast(move.src.reg.index);
        if (move.dst == .reg) busy |= @as(u64, 1) << @intCast(move.dst.reg.index);
    }
    var free_buf: [64]u8 = undefined;
    var free_len: usize = 0;
    for (s.target.classes[class].allocatable) |index| {
        if (busy & (@as(u64, 1) << @intCast(index)) == 0) {
            free_buf[free_len] = index;
            free_len += 1;
        }
    }
    const cycle_slot = vreg_slot_count + 2 * @as(u32, class);
    const scratch: moves_mod.Scratch = .{
        .class = class,
        .free = free_buf[0..free_len],
        .victims = s.target.classes[class].allocatable,
        .cycle_slot = cycle_slot,
        .victim_slot = cycle_slot + 1,
    };
    const before = out.items.len;
    moves_mod.resolve(s.gpa, group, scratch, out) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.InvalidParallelMove => return error.InvalidParallelMove,
        error.NoVictimRegister => return error.NoVictimRegister,
    };
    for (out.items[before..]) |move| {
        if (move.src == .slot and move.src.slot >= vreg_slot_count) emergency_used.* = true;
        if (move.dst == .slot and move.dst.slot >= vreg_slot_count) emergency_used.* = true;
    }
}
