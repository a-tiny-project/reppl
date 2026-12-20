const std = @import("std");
const function = @import("function.zig");
const alloc_mod = @import("alloc.zig");

const Allocator = std.mem.Allocator;
const Function = function.Function;
const Target = function.Target;
const Location = function.Location;
const VReg = function.VReg;
const BlockId = function.BlockId;
const none = function.none;
const Allocation = alloc_mod.Allocation;
const Move = alloc_mod.Move;

pub const RefusalKind = enum {
    ValueUnavailable,
    ConstraintViolated,
    ClassMismatch,
    FlagsClobbered,
    DefinitionsOverlap,
    CertificateUnmet,
    MalformedAllocation,
};

pub const Refusal = struct {
    kind: RefusalKind,
    block: BlockId,
    inst: u32 = none,
    edge: u32 = none,
    vreg: VReg = none,
    loc: ?Location = null,
};

pub const Result = union(enum) {
    accepted,
    refused: Refusal,
};

pub const Mode = enum { infer, certify };

pub const Options = struct {
    mode: Mode = .infer,
    moves_clobber_flags: bool = false,
};

pub const Cost = struct {
    blocks_visited: u64 = 0,
    insts_visited: u64 = 0,
    moves_visited: u64 = 0,
    home_scans: u64 = 0,
};

const State = struct {
    names: []VReg,
    lens: []u32,
    flags: u32,
};

const Overflow = error{SetOverflow};

const RegisterClass = struct {
    base: u32,
    count: u8,
    allocatable: u64,
    fixed: u64,
};

const Checker = struct {
    gpa: Allocator,
    f: *const Function,
    a: *const Allocation,
    classes: []const RegisterClass,
    options: Options,
    reg_total: u32,
    home_count: u32,
    expected_flags: u32 = none,
    width: u32,
    scratch: []VReg,
    seen: []BlockId,
    cost: Cost = .{},

    fn home(self: *const Checker, loc: Location) u32 {
        return switch (loc) {
            .reg => |r| self.classes[r.class].base + r.index,
            .slot => |k| self.reg_total + k,
        };
    }

    fn set(self: *const Checker, state: *const State, h: u32) []VReg {
        return state.names[h * self.width ..][0..state.lens[h]];
    }

    fn newState(self: *Checker) !State {
        const lens = try self.gpa.alloc(u32, self.home_count);
        errdefer self.gpa.free(lens);
        @memset(lens, 0);
        return .{ .names = try self.gpa.alloc(VReg, self.home_count * self.width), .lens = lens, .flags = none };
    }

    fn copyState(self: *Checker, from: *const State) !State {
        const lens = try self.gpa.dupe(u32, from.lens);
        errdefer self.gpa.free(lens);
        return .{ .names = try self.gpa.dupe(VReg, from.names), .lens = lens, .flags = from.flags };
    }

    fn freeState(self: *Checker, state: *State) void {
        self.gpa.free(state.names);
        self.gpa.free(state.lens);
    }

    fn contains(self: *const Checker, state: *const State, h: u32, v: VReg) bool {
        const items = self.set(state, h);
        return switch (items.len) {
            0 => false,
            1 => items[0] == v,
            else => std.sort.binarySearch(VReg, items, v, order) != null,
        };
    }

    fn order(key: VReg, item: VReg) std.math.Order {
        return std.math.order(key, item);
    }

    fn add(self: *Checker, state: *State, h: u32, v: VReg) Overflow!void {
        const items = self.set(state, h);
        var at: usize = items.len;
        while (at > 0 and items[at - 1] > v) at -= 1;
        if (at > 0 and items[at - 1] == v) return;
        if (items.len == self.width) return error.SetOverflow;
        const base = state.names[h * self.width ..][0 .. items.len + 1];
        std.mem.copyBackwards(VReg, base[at + 1 ..], base[at..items.len]);
        base[at] = v;
        state.lens[h] += 1;
    }

    fn remove(self: *Checker, state: *State, h: u32, v: VReg) void {
        const items = self.set(state, h);
        const at = std.sort.binarySearch(VReg, items, v, order) orelse return;
        std.mem.copyForwards(VReg, items[at .. items.len - 1], items[at + 1 ..]);
        state.lens[h] -= 1;
    }

    fn meet(self: *Checker, state: *State, h: u32, other: *const State) bool {
        const items = self.set(state, h);
        const theirs = self.set(other, h);
        var kept: usize = 0;
        var j: usize = 0;
        for (items) |x| {
            while (j < theirs.len and theirs[j] < x) j += 1;
            if (j < theirs.len and theirs[j] == x) {
                items[kept] = x;
                kept += 1;
            }
        }
        const changed = kept != items.len;
        state.lens[h] = @intCast(kept);
        return changed;
    }

    fn assign(self: *Checker, state: *State, dst: u32, src: u32) void {
        if (dst == src) return;
        const len = state.lens[src];
        @memcpy(state.names[dst * self.width ..][0..len], state.names[src * self.width ..][0..len]);
        state.lens[dst] = len;
    }

    fn define(self: *Checker, state: *State, block: BlockId, v: VReg, loc: Location) void {
        if (self.options.mode == .infer or self.seen[v] == block) {
            self.cost.home_scans += 1;
            for (state.lens, 0..) |len, h| {
                if (len != 0) self.remove(state, @intCast(h), v);
            }
        }
        if (self.options.mode == .certify) self.seen[v] = block;
        const h = self.home(loc);
        state.names[h * self.width] = v;
        state.lens[h] = 1;
    }

    fn holds(self: *Checker, state: *const State, v: VReg, loc: Location) ?RefusalKind {
        if (self.contains(state, self.home(loc), v)) return null;
        return .ValueUnavailable;
    }

    fn applyMoves(self: *Checker, state: *State, list: []const Move) void {
        for (list) |move| {
            self.cost.moves_visited += 1;
            switch (move.src) {
                .reg, .slot => self.assign(state, self.home(move.dst), self.home(move.src.toLocation())),
                .remat => |inst_id| {
                    const v = self.f.operands[self.f.insts[inst_id].operands.start].vreg;
                    const h = self.home(move.dst);
                    state.names[h * self.width] = v;
                    state.lens[h] = 1;
                },
            }
            if (self.options.moves_clobber_flags) state.flags = none;
        }
    }

    fn constraintOk(self: *const Checker, inst: u32, operand_index: u32) ?RefusalKind {
        const f = self.f;
        const operand = f.operands[operand_index];
        const loc = self.a.operand_locs[operand_index];
        const class = f.vreg_classes[operand.vreg];
        switch (loc) {
            .reg => |r| if (r.class != class) return .ClassMismatch,
            .slot => |k| if (k >= self.a.slotCount() or self.a.slot_classes[k] != class) return .ClassMismatch,
        }
        switch (operand.constraint) {
            .any => {},
            .reg => if (loc != .reg) return .ConstraintViolated,
            .fixed => |index| if (loc != .reg or loc.reg.index != index) return .ConstraintViolated,
            .tied => |use_index| {
                const tied_at = f.insts[inst].operands.start + use_index;
                if (!self.a.operand_locs[tied_at].eql(loc)) return .ConstraintViolated;
            },
        }
        return null;
    }

    fn transfer(self: *Checker, state: *State, block: BlockId, inst: u32, comptime report: bool) !?Refusal {
        const f = self.f;
        const data = f.insts[inst];
        self.cost.insts_visited += 1;
        self.applyMoves(state, self.a.gapMoves(inst));
        if (self.a.isElided(inst)) return null;
        const span = data.operands;
        var early_defs = false;
        var late_uses = false;
        var first_def = span.end();
        if (report) {
            for (span.start..span.end()) |at| {
                const operand = f.operands[at];
                const loc = self.a.operand_locs[at];
                if (self.constraintOk(inst, @intCast(at))) |kind| return .{ .kind = kind, .block = block, .inst = inst, .vreg = f.operands[at].vreg, .loc = self.a.operand_locs[at] };
                if (operand.kind == .use) {
                    if (operand.pos == .late) {
                        late_uses = true;
                    } else if (self.holds(state, operand.vreg, loc)) |kind| {
                        return .{ .kind = kind, .block = block, .inst = inst, .vreg = operand.vreg, .loc = loc };
                    }
                } else {
                    if (operand.pos == .early) early_defs = true;
                    if (at < first_def) {
                        first_def = @intCast(at);
                    } else for (first_def..at) |earlier| {
                        if (f.operands[earlier].kind == .def and self.a.operand_locs[earlier].eql(loc))
                            return .{ .kind = .DefinitionsOverlap, .block = block, .inst = inst, .vreg = operand.vreg, .loc = loc };
                    }
                }
            }
            if (data.flags == .use and (state.flags == none or state.flags != self.expected_flags)) {
                return .{ .kind = .FlagsClobbered, .block = block, .inst = inst };
            }
        }
        var before: ?State = null;
        if (data.predicated) before = try self.copyState(state);
        defer if (before) |*b| self.freeState(b);
        const defs = if (report) first_def else span.start;
        if (!report or early_defs) for (defs..span.end()) |at| {
            const operand = f.operands[at];
            if (operand.kind == .def and operand.pos == .early)
                self.define(state, block, operand.vreg, self.a.operand_locs[at]);
        };
        if (report and late_uses) for (span.start..span.end()) |at| {
            const operand = f.operands[at];
            if (operand.kind == .use and operand.pos == .late) {
                if (self.holds(state, operand.vreg, self.a.operand_locs[at])) |kind|
                    return .{ .kind = kind, .block = block, .inst = inst, .vreg = operand.vreg, .loc = self.a.operand_locs[at] };
            }
        };
        for (f.instClobbers(inst)) |clobber| state.lens[self.home(.{ .reg = clobber })] = 0;
        for (defs..span.end()) |at| {
            const operand = f.operands[at];
            if (operand.kind == .def and operand.pos == .late)
                self.define(state, block, operand.vreg, self.a.operand_locs[at]);
        }
        switch (data.flags) {
            .def => {
                state.flags = inst;
                if (report) self.expected_flags = inst;
            },
            .clobber => {
                state.flags = none;
                if (report) self.expected_flags = none;
            },
            .none, .use => {},
        }
        if (before) |*b| {
            for (0..self.home_count) |h| _ = self.meet(state, @intCast(h), b);
            if (state.flags != b.flags) state.flags = none;
        }
        return null;
    }

    fn edgeState(self: *Checker, from: *const State, block: BlockId, succ_index: u32) !State {
        const f = self.f;
        const edge_index = f.edgeIndex(block, succ_index);
        const edge = f.edges[edge_index];
        var state = try self.copyState(from);
        errdefer self.freeState(&state);
        self.applyMoves(&state, self.a.edgeMoves(edge_index));
        const params = f.blockParams(edge.target);
        const args = f.edgeArgs(edge);
        if (params.len != 0) {
            for (0..self.home_count) |index| {
                const h: u32 = @intCast(index);
                const original = self.scratch[0..state.lens[h]];
                @memcpy(original, self.set(&state, h));
                for (params) |p| self.remove(&state, h, p);
                for (params, args) |p, arg| {
                    if (std.sort.binarySearch(VReg, original, arg, order) != null) try self.add(&state, h, p);
                }
            }
            self.cost.home_scans += 1;
        }
        return state;
    }
};

pub fn check(gpa: Allocator, f: *const Function, a: *const Allocation, target: *const Target, options: Options, cost: ?*Cost) !Result {
    const classes = try gpa.alloc(RegisterClass, target.classes.len);
    defer gpa.free(classes);
    var reg_total: u32 = 0;
    for (target.classes, classes, 0..) |desc, *class, i| {
        const mask = target.allocatableMask(@intCast(i));
        class.* = .{ .base = reg_total, .count = desc.register_count, .allocatable = mask, .fixed = mask };
        reg_total += desc.register_count;
    }
    if (malformed(f, a, classes)) |refusal| return .{ .refused = refusal };
    const vregs = @max(f.vregCount(), 1);
    var width: u32 = @min(8, vregs);
    var total: Cost = .{};
    const seen = try gpa.alloc(BlockId, if (options.mode == .certify) vregs else 0);
    defer gpa.free(seen);
    while (true) {
        @memset(seen, none);
        const scratch = try gpa.alloc(VReg, width);
        defer gpa.free(scratch);
        var c: Checker = .{
            .gpa = gpa,
            .f = f,
            .a = a,
            .classes = classes,
            .options = options,
            .reg_total = reg_total,
            .home_count = reg_total + a.slotCount(),
            .width = width,
            .scratch = scratch,
            .seen = seen,
        };
        const result = switch (options.mode) {
            .infer => infer(&c),
            .certify => certify(&c),
        } catch |err| switch (err) {
            error.SetOverflow => {
                total.blocks_visited += c.cost.blocks_visited;
                total.insts_visited += c.cost.insts_visited;
                total.moves_visited += c.cost.moves_visited;
                total.home_scans += c.cost.home_scans;
                width = @min(width * 2, vregs);
                continue;
            },
            else => |e| return e,
        };
        total.blocks_visited += c.cost.blocks_visited;
        total.insts_visited += c.cost.insts_visited;
        total.moves_visited += c.cost.moves_visited;
        total.home_scans += c.cost.home_scans;
        if (cost) |out| out.* = total;
        return result;
    }
}

fn locationOk(classes: []const RegisterClass, a: *const Allocation, loc: Location, comptime include_fixed: bool) bool {
    return switch (loc) {
        .reg => |r| r.class < classes.len and r.index < classes[r.class].count and r.index < 64 and
            ((if (include_fixed) classes[r.class].fixed else classes[r.class].allocatable) >> @intCast(r.index)) & 1 != 0,
        .slot => |k| k < a.slotCount() and a.slot_classes[k] < classes.len,
    };
}

fn classOf(a: *const Allocation, loc: Location) u8 {
    return switch (loc) {
        .reg => |r| r.class,
        .slot => |k| a.slot_classes[k],
    };
}

fn spanOk(span: function.Span, len: usize) bool {
    return @as(u64, span.start) + span.len <= len;
}

fn malformed(f: *const Function, a: *const Allocation, classes: []RegisterClass) ?Refusal {
    const bad: Refusal = .{ .kind = .MalformedAllocation, .block = 0 };
    if (a.operand_locs.len != f.operands.len or a.gap_moves.len != f.insts.len or
        a.edge_moves.len != f.edges.len or a.entry.len != f.blocks.len) return bad;
    if (a.elided.len != 0) {
        if (a.elided.len != f.insts.len) return bad;
        for (a.elided, f.insts) |skip, data| {
            if (skip and !data.remat) return bad;
        }
    }
    for (f.operands, a.operand_locs, 0..) |operand, loc, at| {
        const own: bool = switch (operand.constraint) {
            .fixed => |index| blk: {
                const class = f.vreg_classes[operand.vreg];
                if (class >= classes.len or index >= 64 or index >= classes[class].count) break :blk false;
                classes[class].fixed |= @as(u64, 1) << @intCast(index);
                break :blk loc == .reg and loc.reg.class < classes.len and loc.reg.index == index and index < classes[loc.reg.class].count;
            },
            else => locationOk(classes, a, loc, false),
        };
        if (!own) return .{ .kind = .MalformedAllocation, .block = f.inst_block[instOfOperand(f, at)], .vreg = operand.vreg, .loc = loc };
    }
    for (a.gap_moves) |span| if (!spanOk(span, a.moves.len)) return bad;
    for (a.edge_moves) |span| if (!spanOk(span, a.moves.len)) return bad;
    for (a.entry) |span| if (!spanOk(span, a.facts.len)) return bad;
    for (a.moves) |move| {
        if (!locationOk(classes, a, move.dst, true)) return bad;
        switch (move.src) {
            .reg, .slot => {
                const src_loc = move.src.toLocation();
                if (!locationOk(classes, a, src_loc, true)) return bad;
                if (classOf(a, src_loc) != classOf(a, move.dst)) return .{ .kind = .ClassMismatch, .block = 0, .loc = move.dst };
            },
            .remat => |inst_id| {
                if (inst_id >= f.insts.len or !f.insts[inst_id].remat or move.dst != .reg) return bad;
                const def_vreg = f.operands[f.insts[inst_id].operands.start].vreg;
                if (f.vreg_classes[def_vreg] != classOf(a, move.dst)) return .{ .kind = .ClassMismatch, .block = 0, .loc = move.dst };
            },
        }
    }
    for (0..f.blocks.len) |b| {
        for (a.entryFacts(@intCast(b))) |fact| {
            if (fact.vreg >= f.vregCount() or !locationOk(classes, a, fact.loc, true)) return .{ .kind = .MalformedAllocation, .block = @intCast(b), .vreg = fact.vreg, .loc = fact.loc };
        }
    }
    return null;
}

fn instOfOperand(f: *const Function, at: usize) u32 {
    var lo: usize = 0;
    var hi: usize = f.insts.len;
    while (hi - lo > 1) {
        const mid = (lo + hi) / 2;
        if (f.insts[mid].operands.start <= at) lo = mid else hi = mid;
    }
    return @intCast(lo);
}

fn infer(c: *Checker) !Result {
    const f = c.f;
    const gpa = c.gpa;
    const in = try gpa.alloc(?State, f.blocks.len);
    @memset(in, null);
    defer {
        for (in) |*s| if (s.*) |*st| c.freeState(st);
        gpa.free(in);
    }
    in[0] = try c.newState();
    var dirty = try std.DynamicBitSetUnmanaged.initEmpty(gpa, f.blocks.len);
    defer dirty.deinit(gpa);
    dirty.set(0);
    while (dirty.findFirstSet() != null) {
        for (0..f.blocks.len) |index| {
            if (!dirty.isSet(index)) continue;
            dirty.unset(index);
            const b: BlockId = @intCast(index);
            c.cost.blocks_visited += 1;
            var state = try c.copyState(&in[b].?);
            defer c.freeState(&state);
            const block = f.blocks[b];
            for (block.insts.start..block.insts.end()) |inst| _ = try c.transfer(&state, b, @intCast(inst), false);
            for (0..block.succs.len) |succ| {
                var out = try c.edgeState(&state, b, @intCast(succ));
                const target_block = f.edges[block.succs.start + succ].target;
                if (in[target_block]) |*existing| {
                    defer c.freeState(&out);
                    var changed = false;
                    for (0..c.home_count) |h| {
                        if (c.meet(existing, @intCast(h), &out)) changed = true;
                    }
                    if (existing.flags != out.flags and existing.flags != none) {
                        existing.flags = none;
                        changed = true;
                    }
                    if (changed) dirty.set(target_block);
                } else {
                    in[target_block] = out;
                    dirty.set(target_block);
                }
            }
        }
    }
    for (0..f.blocks.len) |index| {
        const b: BlockId = @intCast(index);
        const entry = in[b] orelse continue;
        var state = try c.copyState(&entry);
        defer c.freeState(&state);
        const block = f.blocks[b];
        c.expected_flags = none;
        for (block.insts.start..block.insts.end()) |inst| {
            if (try c.transfer(&state, b, @intCast(inst), true)) |refusal| return .{ .refused = refusal };
        }
    }
    return .accepted;
}

const EdgeHome = struct {
    edge: u32 = none,
    source: u32 = 0,
    remat_vreg: VReg = none,
};

fn edgeHolds(c: *Checker, state: *const State, edge_index: u32, homes: []const EdgeHome, fact: alloc_mod.Fact) bool {
    const edge = c.f.edges[edge_index];
    const written = homes[c.home(fact.loc)];
    const remat_vreg = if (written.edge == edge_index) written.remat_vreg else none;
    const h = if (written.edge == edge_index) written.source else c.home(fact.loc);
    const params = c.f.blockParams(edge.target);
    const args = c.f.edgeArgs(edge);
    var bound = false;
    for (params, args) |param, arg| {
        if (param == fact.vreg) {
            bound = true;
            if (remat_vreg != none) {
                if (remat_vreg == arg) return true;
            } else if (c.contains(state, h, arg)) return true;
        }
    }
    if (bound) return false;
    if (remat_vreg != none) return remat_vreg == fact.vreg;
    return c.contains(state, h, fact.vreg);
}

fn certify(c: *Checker) !Result {
    const f = c.f;
    if (c.a.entryFacts(0).len != 0) return .{ .refused = .{ .kind = .CertificateUnmet, .block = 0, .vreg = c.a.entryFacts(0)[0].vreg } };
    var state = try c.newState();
    defer c.freeState(&state);
    const homes = try c.gpa.alloc(EdgeHome, c.home_count);
    defer c.gpa.free(homes);
    @memset(homes, .{});
    for (0..f.blocks.len) |index| {
        const b: BlockId = @intCast(index);
        c.cost.blocks_visited += 1;
        @memset(state.lens, 0);
        state.flags = none;
        for (c.a.entryFacts(b)) |fact| {
            try c.add(&state, c.home(fact.loc), fact.vreg);
            c.seen[fact.vreg] = b;
        }
        const block = f.blocks[b];
        c.expected_flags = none;
        for (block.insts.start..block.insts.end()) |inst| {
            if (try c.transfer(&state, b, @intCast(inst), true)) |refusal| return .{ .refused = refusal };
        }
        for (0..block.succs.len) |succ| {
            const edge_index = block.succs.start + @as(u32, @intCast(succ));
            const target_block = f.edges[edge_index].target;
            const facts = c.a.entryFacts(target_block);
            if (facts.len == 0) continue;
            for (c.a.edgeMoves(edge_index)) |move| {
                switch (move.src) {
                    .reg, .slot => {
                        const src_h = c.home(move.src.toLocation());
                        const written = homes[src_h];
                        if (written.edge == edge_index) {
                            homes[c.home(move.dst)] = written;
                        } else {
                            homes[c.home(move.dst)] = .{ .edge = edge_index, .source = src_h, .remat_vreg = none };
                        }
                    },
                    .remat => |inst_id| {
                        const v = f.operands[f.insts[inst_id].operands.start].vreg;
                        homes[c.home(move.dst)] = .{ .edge = edge_index, .source = 0, .remat_vreg = v };
                    },
                }
                c.cost.moves_visited += 1;
            }
            for (facts) |fact| {
                if (!edgeHolds(c, &state, edge_index, homes, fact)) {
                    return .{ .refused = .{ .kind = .CertificateUnmet, .block = b, .edge = edge_index, .vreg = fact.vreg, .loc = fact.loc } };
                }
            }
        }
    }
    return .accepted;
}
