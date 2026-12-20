const std = @import("std");
const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const dom = @import("../dom.zig");
const primitives = @import("primitives.zig");

const Allocator = std.mem.Allocator;
const Module = module_mod.Module;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const none = function_mod.none;
const OwnerId = primitives.OwnerId;
const ResourceId = primitives.ResourceId;
const ResourceKind = primitives.ResourceKind;

pub const Lifecycle = enum(u3) {
    absent = 0,
    live = 1,
    transferred = 2,
    escaped = 3,
    released = 4,
    replaced = 5,
    reset = 6,
    group_deinitialized = 7,

    pub const count: usize = 8;
};

pub const Knowledge = enum(u2) {
    impossible = 0,
    definite = 1,
    possible = 2,

    pub fn join(lhs: Knowledge, rhs: Knowledge) Knowledge {
        if (lhs == .impossible and rhs == .impossible) return .impossible;
        if (lhs == .definite and rhs == .definite) return .definite;
        return .possible;
    }

    pub fn le(lower: Knowledge, upper: Knowledge) bool {
        if (upper == .possible) return true;
        return lower == upper;
    }

    pub fn isPossible(self: Knowledge) bool {
        return self != .impossible;
    }

    pub fn isDefinite(self: Knowledge) bool {
        return self == .definite;
    }
};

pub const OwnerFact = union(enum) {
    bottom,
    exact: OwnerId,
    top,

    pub fn join(lhs: OwnerFact, rhs: OwnerFact) OwnerFact {
        return switch (lhs) {
            .bottom => rhs,
            .top => .top,
            .exact => |a| switch (rhs) {
                .bottom => lhs,
                .top => .top,
                .exact => |b| if (a == b) lhs else .top,
            },
        };
    }

    pub fn eql(lhs: OwnerFact, rhs: OwnerFact) bool {
        return std.meta.eql(lhs, rhs);
    }

    pub fn le(lower: OwnerFact, upper: OwnerFact) bool {
        return lower.join(upper).eql(upper);
    }
};

pub const Effect = union(enum) {
    frame,
    acquire: ?OwnerId,
    transfer: ?OwnerId,
    release: ?OwnerId,
};

pub const State = struct {
    reachable: bool = false,
    states: [Lifecycle.count]Knowledge = @splat(.impossible),
    preconditions: bool = true,
    owner: OwnerFact = .bottom,

    pub fn bottom() State {
        return .{};
    }

    pub fn singleton(lifecycle: Lifecycle) [Lifecycle.count]Knowledge {
        var out: [Lifecycle.count]Knowledge = @splat(.impossible);
        out[@backingInt(lifecycle)] = .definite;
        return out;
    }

    pub fn entry() State {
        return .{
            .reachable = true,
            .states = singleton(.absent),
            .preconditions = true,
            .owner = .bottom,
        };
    }

    pub fn possible(self: State, lifecycle: Lifecycle) bool {
        if (!self.reachable) return false;
        return self.states[@backingInt(lifecycle)].isPossible();
    }

    pub fn definite(self: State, lifecycle: Lifecycle) bool {
        if (!self.reachable) return false;
        return self.states[@backingInt(lifecycle)].isDefinite();
    }

    pub fn exactOwner(self: State) ?OwnerId {
        if (!self.reachable) return null;
        return switch (self.owner) {
            .exact => |id| id,
            else => null,
        };
    }

    pub fn join(lhs: State, rhs: State) State {
        if (!lhs.reachable) return rhs;
        if (!rhs.reachable) return lhs;
        var out: State = .{
            .reachable = true,
            .preconditions = lhs.preconditions and rhs.preconditions,
            .owner = lhs.owner.join(rhs.owner),
        };
        for (0..Lifecycle.count) |k| {
            out.states[k] = Knowledge.join(lhs.states[k], rhs.states[k]);
        }
        return out;
    }

    pub fn eql(lhs: State, rhs: State) bool {
        if (!lhs.reachable and !rhs.reachable) return true;
        if (lhs.reachable != rhs.reachable) return false;
        if (lhs.preconditions != rhs.preconditions) return false;
        if (!lhs.owner.eql(rhs.owner)) return false;
        return std.mem.eql(Knowledge, &lhs.states, &rhs.states);
    }

    pub fn le(lower: State, upper: State) bool {
        if (!lower.reachable) return true;
        if (!upper.reachable) return false;
        if (upper.preconditions and !lower.preconditions) return false;
        if (!lower.owner.le(upper.owner)) return false;
        for (0..Lifecycle.count) |k| {
            if (!Knowledge.le(lower.states[k], upper.states[k])) return false;
        }
        return true;
    }

    pub fn transfer(self: State, effect: Effect) State {
        if (!self.reachable) return self;
        return switch (effect) {
            .frame => self,
            .acquire => |owner| .{
                .reachable = true,
                .states = singleton(.live),
                .preconditions = self.preconditions and self.states[@backingInt(Lifecycle.absent)].isDefinite(),
                .owner = if (owner) |id| .{ .exact = id } else .top,
            },
            .transfer => |dest| blk: {
                const escaped = dest != null and dest.? == primitives.foreign_owner;
                break :blk .{
                    .reachable = true,
                    .states = singleton(if (escaped) .escaped else .transferred),
                    .preconditions = self.preconditions and self.states[@backingInt(Lifecycle.live)].isDefinite(),
                    .owner = if (dest) |id| .{ .exact = id } else .top,
                };
            },
            .release => |owner| blk: {
                const owner_ok = if (owner) |id| switch (self.owner) {
                    .exact => |cur| cur == id,
                    else => false,
                } else false;
                break :blk .{
                    .reachable = true,
                    .states = singleton(.released),
                    .preconditions = self.preconditions and self.states[@backingInt(Lifecycle.live)].isDefinite() and owner_ok,
                    .owner = .bottom,
                };
            },
        };
    }

    pub fn certifiedTerminal(self: State) bool {
        if (!self.reachable) return true;
        return self.preconditions and (self.definite(.released) or self.definite(.transferred) or self.definite(.escaped));
    }
};

pub const FaultKind = enum(u8) {
    double_acquire,
    double_release,
    release_without_custody,
    owner_mismatch,
    transfer_without_custody,
    leak_at_exit,
};

pub const Fault = struct {
    kind: FaultKind,
    resource: ResourceId,
    block: BlockId,
    inst: Value,
};

pub const ResourceInfo = struct {
    id: ResourceId,
    value: Value,
    def_block: BlockId,
    owner: ?OwnerId,
    kind: ResourceKind,
    demand_val: Value,
    demand_const: ?u64,
};

pub const Certificate = struct {
    resource: ResourceId,
    value: Value,
    owner: ?OwnerId,
    kind: ResourceKind,
    block_in: []State,
    block_out: []State,
    exits: []BlockId,
    certified_terminal: bool,
    preconditions_ok: bool,

    pub fn deinit(self: *Certificate, gpa: Allocator) void {
        gpa.free(self.block_in);
        gpa.free(self.block_out);
        gpa.free(self.exits);
        self.* = undefined;
    }

    pub fn verify(
        self: *const Certificate,
        m: *const Module,
        f: *const Function,
        tree: *const dom.Tree,
        value_resource: []const ResourceId,
    ) bool {
        if (self.block_in.len != f.blockCount() or self.block_out.len != f.blockCount()) return false;
        for (tree.order) |blk| {
            var expected_in = if (blk == 0) State.entry() else State.bottom();
            for (tree.order) |pred| {
                var it = f.successors(f.terminator(pred));
                while (it.next()) |e| {
                    if (e.block == blk) expected_in = expected_in.join(self.block_out[pred]);
                }
            }
            if (!self.block_in[blk].eql(expected_in)) return false;
            const expected_out = transferBlock(m, f, blk, self.resource, value_resource, expected_in);
            if (!self.block_out[blk].eql(expected_out)) return false;
        }
        var all_terminal = true;
        for (self.exits) |exit_blk| {
            if (!self.block_out[exit_blk].certifiedTerminal()) all_terminal = false;
        }
        return all_terminal == self.certified_terminal;
    }
};

pub const FunctionResult = struct {
    resources: []ResourceInfo = &.{},
    certificates: []Certificate = &.{},
    value_resource: []ResourceId = &.{},
    value_owner: []OwnerId = &.{},
    faults: []Fault = &.{},
    incomplete: bool = false,

    pub fn deinit(self: *FunctionResult, gpa: Allocator) void {
        for (self.certificates) |*cert| cert.deinit(gpa);
        gpa.free(self.certificates);
        gpa.free(self.resources);
        gpa.free(self.value_resource);
        gpa.free(self.value_owner);
        gpa.free(self.faults);
        self.* = undefined;
    }
};

fn effectOf(event: primitives.Event, focus: ResourceId, value_resource: []const ResourceId) Effect {
    return switch (event) {
        .acquire => |a| if (value_resource[a.inst] == focus) .{ .acquire = a.owner } else .frame,
        .release => |r| if (r.resource < value_resource.len and value_resource[r.resource] == focus) .{ .release = r.owner } else .frame,
        .transfer => |t| if (t.resource < value_resource.len and value_resource[t.resource] == focus) .{ .transfer = t.destination } else .frame,
        .phase, .foreign => .frame,
    };
}

fn transferBlock(
    m: *const Module,
    f: *const Function,
    blk: BlockId,
    focus: ResourceId,
    value_resource: []const ResourceId,
    input: State,
) State {
    var cur = input;
    const b = f.blocks[blk];
    for (b.first + b.params..b.end()) |k| {
        const i: Value = @intCast(k);
        const ev = primitives.decode(m, f, i) orelse continue;
        cur = cur.transfer(effectOf(ev, focus, value_resource));
    }
    return cur;
}

fn propagateValueResources(
    gpa: Allocator,
    m: *const Module,
    f: *const Function,
    tree: *const dom.Tree,
    resources: *std.ArrayList(ResourceInfo),
) Allocator.Error![]ResourceId {
    const n = f.instCount();
    const res_of = try gpa.alloc(ResourceId, n);
    errdefer gpa.free(res_of);
    @memset(res_of, none);

    for (tree.order) |blk| {
        const b = f.blocks[blk];
        for (b.first + b.params..b.end()) |k| {
            const i: Value = @intCast(k);
            const ev = primitives.decode(m, f, i) orelse continue;
            if (ev == .acquire) {
                const a = ev.acquire;
                const id: ResourceId = @intCast(resources.items.len);
                try resources.append(gpa, .{
                    .id = id,
                    .value = i,
                    .def_block = blk,
                    .owner = a.owner,
                    .kind = a.kind,
                    .demand_val = a.demand_val,
                    .demand_const = a.demand_const,
                });
                res_of[i] = id;
            }
        }
    }

    if (resources.items.len == 0) return res_of;

    var changed = true;
    var rounds: u32 = 0;
    while (changed and rounds < 8) : (rounds += 1) {
        changed = false;
        for (tree.order) |blk| {
            const b = f.blocks[blk];
            for (b.first..b.end()) |k| {
                const i: Value = @intCast(k);
                if (res_of[i] != none) continue;
                const derived: ResourceId = switch (f.op(i)) {
                    .ptr_add => res_of[f.a(i)],
                    .bitcast => res_of[f.a(i)],
                    .select => blk_sel: {
                        const vs = f.operandList(i);
                        const ra = res_of[vs[1]];
                        const rb = res_of[vs[2]];
                        break :blk_sel if (ra != none and ra == rb) ra else none;
                    },
                    else => none,
                };
                if (derived != none) {
                    res_of[i] = derived;
                    changed = true;
                }
            }
            const term = b.terminator();
            var it = f.successors(term);
            while (it.next()) |e| {
                const target = f.blocks[e.block];
                for (e.args, 0..) |arg, idx| {
                    const param_v: Value = target.first + @as(Value, @intCast(idx));
                    if (res_of[arg] != none and res_of[param_v] == none) {
                        var consistent = true;
                        for (tree.order) |other_blk| {
                            var oit = f.successors(f.terminator(other_blk));
                            while (oit.next()) |oe| {
                                if (oe.block != e.block) continue;
                                const oarg = oe.args[idx];
                                if (oarg == param_v) continue;
                                if (res_of[oarg] != res_of[arg]) consistent = false;
                            }
                        }
                        if (consistent) {
                            res_of[param_v] = res_of[arg];
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    return res_of;
}

pub fn analyzeFunction(
    gpa: Allocator,
    m: *const Module,
    f: *const Function,
    tree: *const dom.Tree,
) Allocator.Error!FunctionResult {
    var resources: std.ArrayList(ResourceInfo) = .empty;
    errdefer resources.deinit(gpa);

    const value_resource = try propagateValueResources(gpa, m, f, tree, &resources);
    errdefer gpa.free(value_resource);

    if (resources.items.len == 0) {
        resources.deinit(gpa);
        return .{ .value_resource = value_resource };
    }

    const block_count = f.blockCount();
    const pred_counts = try gpa.alloc(u32, block_count + 1);
    defer gpa.free(pred_counts);
    @memset(pred_counts, 0);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| pred_counts[e.block + 1] += 1;
    }
    for (1..block_count + 1) |k| pred_counts[k] += pred_counts[k - 1];
    const preds = try gpa.alloc(BlockId, pred_counts[block_count]);
    defer gpa.free(preds);
    const fill = try gpa.dupe(u32, pred_counts[0..block_count]);
    defer gpa.free(fill);
    for (tree.order) |blk| {
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            preds[fill[e.block]] = blk;
            fill[e.block] += 1;
        }
    }

    var exits_list: std.ArrayList(BlockId) = .empty;
    defer exits_list.deinit(gpa);
    for (tree.order) |blk| {
        const term = f.terminator(blk);
        const o = f.op(term);
        if (o == .ret or o == .tail_call or o == .tail_call_indirect) {
            try exits_list.append(gpa, blk);
        }
    }

    const certificates = try gpa.alloc(Certificate, resources.items.len);
    var built_certs: usize = 0;
    errdefer {
        for (certificates[0..built_certs]) |*c| c.deinit(gpa);
        gpa.free(certificates);
    }

    var faults: std.ArrayList(Fault) = .empty;
    errdefer faults.deinit(gpa);

    const value_owner = try gpa.alloc(OwnerId, f.instCount());
    errdefer gpa.free(value_owner);
    @memset(value_owner, primitives.no_owner);

    var incomplete = false;

    for (resources.items, 0..) |info, idx| {
        if (info.owner == null) incomplete = true;
        const focus: ResourceId = @intCast(idx);
        const block_in = try gpa.alloc(State, block_count);
        errdefer gpa.free(block_in);
        const block_out = try gpa.alloc(State, block_count);
        errdefer gpa.free(block_out);
        @memset(block_in, State.bottom());
        @memset(block_out, State.bottom());

        var changed = true;
        var iter: u32 = 0;
        const max_iter: u32 = @max(16, block_count * 12);
        while (changed and iter < max_iter) : (iter += 1) {
            changed = false;
            for (tree.order) |blk| {
                var in_state = if (blk == 0) State.entry() else State.bottom();
                for (preds[pred_counts[blk]..pred_counts[blk + 1]]) |p| {
                    in_state = in_state.join(block_out[p]);
                }
                const out_state = transferBlock(m, f, blk, focus, value_resource, in_state);
                if (!block_in[blk].eql(in_state) or !block_out[blk].eql(out_state)) {
                    block_in[blk] = in_state;
                    block_out[blk] = out_state;
                    changed = true;
                }
            }
        }
        if (changed) incomplete = true;

        for (tree.order) |blk| {
            var cur = block_in[blk];
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |k| {
                const i: Value = @intCast(k);
                const ev = primitives.decode(m, f, i) orelse continue;
                const eff = effectOf(ev, focus, value_resource);
                switch (eff) {
                    .frame => {},
                    .acquire => {
                        if (cur.reachable and !cur.definite(.absent)) {
                            try faults.append(gpa, .{ .kind = .double_acquire, .resource = focus, .block = blk, .inst = i });
                        }
                    },
                    .transfer => {
                        if (cur.reachable and !cur.definite(.live)) {
                            try faults.append(gpa, .{ .kind = .transfer_without_custody, .resource = focus, .block = blk, .inst = i });
                        }
                    },
                    .release => |owner| {
                        if (cur.reachable) {
                            if (cur.possible(.released)) {
                                try faults.append(gpa, .{ .kind = .double_release, .resource = focus, .block = blk, .inst = i });
                            } else if (!cur.definite(.live)) {
                                try faults.append(gpa, .{ .kind = .release_without_custody, .resource = focus, .block = blk, .inst = i });
                            } else if (owner == null or cur.exactOwner() == null or owner.? != cur.exactOwner().?) {
                                try faults.append(gpa, .{ .kind = .owner_mismatch, .resource = focus, .block = blk, .inst = i });
                            }
                        }
                    },
                }
                cur = cur.transfer(eff);
            }
        }

        var certified_terminal = true;
        var preconditions_ok = true;
        for (tree.order) |blk| {
            if (!block_out[blk].preconditions) preconditions_ok = false;
        }
        for (exits_list.items) |exit_blk| {
            if (!block_out[exit_blk].certifiedTerminal()) {
                certified_terminal = false;
                if (block_out[exit_blk].possible(.live)) {
                    try faults.append(gpa, .{
                        .kind = .leak_at_exit,
                        .resource = focus,
                        .block = exit_blk,
                        .inst = f.terminator(exit_blk),
                    });
                }
            }
        }

        const exits = try gpa.dupe(BlockId, exits_list.items);
        errdefer gpa.free(exits);

        certificates[idx] = .{
            .resource = focus,
            .value = info.value,
            .owner = info.owner,
            .kind = info.kind,
            .block_in = block_in,
            .block_out = block_out,
            .exits = exits,
            .certified_terminal = certified_terminal,
            .preconditions_ok = preconditions_ok,
        };
        built_certs += 1;

        if (preconditions_ok and info.owner != null) {
            const owner_id = info.owner.?;
            for (tree.order) |blk| {
                var cur = block_in[blk];
                const b = f.blocks[blk];
                for (b.first..b.end()) |k| {
                    const i: Value = @intCast(k);
                    if (i >= b.first + b.params) {
                        if (primitives.decode(m, f, i)) |ev| {
                            cur = cur.transfer(effectOf(ev, focus, value_resource));
                        }
                    }
                    if (value_resource[i] == focus and cur.definite(.live)) {
                        if (cur.exactOwner()) |exact_o| {
                            if (exact_o == owner_id) value_owner[i] = exact_o;
                        }
                    }
                }
            }
        }
    }

    return .{
        .resources = try resources.toOwnedSlice(gpa),
        .certificates = certificates,
        .value_resource = value_resource,
        .value_owner = value_owner,
        .faults = try faults.toOwnedSlice(gpa),
        .incomplete = incomplete,
    };
}
