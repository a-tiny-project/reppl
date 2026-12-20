const std = @import("std");
const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const dom = @import("../dom.zig");
const primitives = @import("primitives.zig");
const capacity = @import("capacity.zig");

const Allocator = std.mem.Allocator;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const Function = function_mod.Function;
const Value = function_mod.Value;
const BlockId = function_mod.BlockId;
const OwnerId = primitives.OwnerId;
const Phase = primitives.Phase;
const Site = primitives.Site;

pub const PhaseSet = packed struct(u8) {
    init: bool = false,
    steady: bool = false,
    teardown: bool = false,
    reserved: u5 = 0,

    pub fn singleton(p: Phase) PhaseSet {
        return switch (p) {
            .init => .{ .init = true },
            .steady => .{ .steady = true },
            .teardown => .{ .teardown = true },
        };
    }

    pub fn bits(self: PhaseSet) u8 {
        return @bitCast(self);
    }

    pub fn join(lhs: PhaseSet, rhs: PhaseSet) PhaseSet {
        return @bitCast(lhs.bits() | rhs.bits());
    }

    pub fn le(lower: PhaseSet, upper: PhaseSet) bool {
        return (lower.bits() & ~upper.bits()) == 0;
    }

    pub fn eql(lhs: PhaseSet, rhs: PhaseSet) bool {
        return lhs.bits() == rhs.bits();
    }

    pub fn isDefinitelySteady(self: PhaseSet) bool {
        return !self.init and self.steady and !self.teardown;
    }

    pub fn isPossiblySteady(self: PhaseSet) bool {
        return self.steady;
    }
};

pub const State = struct {
    reachable: bool = false,
    sealed: bool = false,
    phases: PhaseSet = .{},
    checked_acquire: bool = true,
    checked_wait: bool = true,
    checked_spawn: bool = true,
    checked_transition: bool = true,

    pub fn bottom() State {
        return .{};
    }

    pub fn entry() State {
        return .{
            .reachable = true,
            .sealed = false,
            .phases = PhaseSet.singleton(.init),
            .checked_acquire = true,
            .checked_wait = true,
            .checked_spawn = true,
            .checked_transition = true,
        };
    }

    pub fn checked(self: State) bool {
        return self.checked_acquire and self.checked_wait and self.checked_spawn and self.checked_transition;
    }

    pub fn join(lhs: State, rhs: State) State {
        if (!lhs.reachable) return rhs;
        if (!rhs.reachable) return lhs;
        return .{
            .reachable = true,
            .sealed = lhs.sealed or rhs.sealed,
            .phases = lhs.phases.join(rhs.phases),
            .checked_acquire = lhs.checked_acquire and rhs.checked_acquire,
            .checked_wait = lhs.checked_wait and rhs.checked_wait,
            .checked_spawn = lhs.checked_spawn and rhs.checked_spawn,
            .checked_transition = lhs.checked_transition and rhs.checked_transition,
        };
    }

    pub fn eql(lhs: State, rhs: State) bool {
        if (!lhs.reachable and !rhs.reachable) return true;
        return lhs.reachable == rhs.reachable and
            lhs.sealed == rhs.sealed and
            lhs.phases.eql(rhs.phases) and
            lhs.checked_acquire == rhs.checked_acquire and
            lhs.checked_wait == rhs.checked_wait and
            lhs.checked_spawn == rhs.checked_spawn and
            lhs.checked_transition == rhs.checked_transition;
    }

    pub fn le(lower: State, upper: State) bool {
        if (!lower.reachable) return true;
        if (!upper.reachable) return false;
        if (lower.sealed and !upper.sealed) return false;
        if (!lower.phases.le(upper.phases)) return false;
        if (upper.checked_acquire and !lower.checked_acquire) return false;
        if (upper.checked_wait and !lower.checked_wait) return false;
        if (upper.checked_spawn and !lower.checked_spawn) return false;
        if (upper.checked_transition and !lower.checked_transition) return false;
        return true;
    }

    pub fn applyEvent(self: State, focus: OwnerId, ev: primitives.Event) State {
        if (!self.reachable) return self;
        var out = self;
        switch (ev) {
            .phase => |p| {
                if (p.owner != null and p.owner.? == focus) {
                    const valid = switch (p.next) {
                        .init => !self.sealed and !self.phases.steady and !self.phases.teardown,
                        .steady => self.phases.init and !self.phases.teardown,
                        .teardown => self.phases.steady or self.phases.init,
                    };
                    if (!valid) out.checked_transition = false;
                    if (p.next == .steady) out.sealed = true;
                    out.phases = PhaseSet.singleton(p.next);
                }
            },
            .acquire => |a| {
                const affects = a.owner == null or a.owner.? == focus;
                if (affects) {
                    if (a.kind.isStorage() and self.sealed) out.checked_acquire = false;
                    if (a.kind == .thread and self.sealed) out.checked_spawn = false;
                }
            },
            .foreign => |fg| {
                switch (fg.kind) {
                    .blocking_wait => {
                        if (self.phases.isPossiblySteady()) out.checked_wait = false;
                    },
                    .owned_wait => {},
                    .thread_spawn => {
                        if (self.sealed) out.checked_spawn = false;
                    },
                    .dynamic_alloc => {
                        if (self.sealed) out.checked_acquire = false;
                    },
                    else => {},
                }
            },
            .release, .transfer => {},
        }
        return out;
    }

    pub fn applySummary(self: State, focus: OwnerId, summary: *const FunctionSummary) State {
        if (!self.reachable) return self;
        var out = self;
        if (summary.acquiresStorageFor(focus) and self.sealed) out.checked_acquire = false;
        if ((summary.acquiresThreadFor(focus) or summary.thread_spawn) and self.sealed) out.checked_spawn = false;
        if (summary.blocking_wait and self.phases.isPossiblySteady()) out.checked_wait = false;
        if (summary.sealsOwner(focus)) {
            if (self.phases.teardown) out.checked_transition = false;
            out.sealed = true;
            out.phases = PhaseSet.singleton(.steady);
        }
        if (summary.tearsDownOwner(focus)) {
            out.phases = PhaseSet.singleton(.teardown);
        }
        return out;
    }
};

pub const BlockDecision = struct {
    sealed_at_entry: bool = false,
    acquires_storage: bool = false,
    waits_boundary: bool = false,
    spawns_thread: bool = false,
};

pub const FaultKind = enum(u8) {
    post_seal_acquire,
    boundary_wait_steady,
    post_seal_thread_spawn,
    invalid_transition,
};

pub const Fault = struct {
    kind: FaultKind,
    owner: OwnerId,
    trigger_symbol: SymbolId,
    site: Site,
};

pub const FunctionSummary = struct {
    seals: []OwnerId = &.{},
    teardowns: []OwnerId = &.{},
    acquires_storage: []OwnerId = &.{},
    acquires_thread: []OwnerId = &.{},
    acquires_unknown_storage: bool = false,
    acquires_unknown_thread: bool = false,
    blocking_wait: bool = false,
    thread_spawn: bool = false,
    thread_detach: bool = false,
    thread_join: bool = false,
    opaque_foreign: bool = false,
    acquire_site: ?Site = null,
    wait_site: ?Site = null,
    spawn_site: ?Site = null,
    detach_site: ?Site = null,
    join_site: ?Site = null,
    opaque_site: ?Site = null,

    pub fn deinit(self: *FunctionSummary, gpa: Allocator) void {
        gpa.free(self.seals);
        gpa.free(self.teardowns);
        gpa.free(self.acquires_storage);
        gpa.free(self.acquires_thread);
        self.* = undefined;
    }

    pub fn sealsOwner(self: *const FunctionSummary, owner: OwnerId) bool {
        return std.mem.indexOfScalar(OwnerId, self.seals, owner) != null;
    }

    pub fn tearsDownOwner(self: *const FunctionSummary, owner: OwnerId) bool {
        return std.mem.indexOfScalar(OwnerId, self.teardowns, owner) != null;
    }

    pub fn acquiresStorageFor(self: *const FunctionSummary, owner: OwnerId) bool {
        if (self.acquires_unknown_storage) return true;
        return std.mem.indexOfScalar(OwnerId, self.acquires_storage, owner) != null;
    }

    pub fn acquiresThreadFor(self: *const FunctionSummary, owner: OwnerId) bool {
        if (self.acquires_unknown_thread) return true;
        return std.mem.indexOfScalar(OwnerId, self.acquires_thread, owner) != null;
    }
};

pub const Certificate = struct {
    owner: OwnerId,
    block_in: []State,
    block_out: []State,
    decisions: []BlockDecision,
    checked: bool,

    pub fn deinit(self: *Certificate, gpa: Allocator) void {
        gpa.free(self.block_in);
        gpa.free(self.block_out);
        gpa.free(self.decisions);
        self.* = undefined;
    }

    pub fn verify(
        self: *const Certificate,
        m: *const Module,
        f: *const Function,
        tree: *const dom.Tree,
        summaries: []const FunctionSummary,
        entry_state: State,
    ) bool {
        if (self.block_in.len != f.blockCount() or self.block_out.len != f.blockCount()) return false;
        var all_checked = true;
        for (tree.order) |blk| {
            var expected_in = if (blk == 0) entry_state else State.bottom();
            for (tree.order) |pred| {
                var it = f.successors(f.terminator(pred));
                while (it.next()) |e| {
                    if (e.block == blk) expected_in = expected_in.join(self.block_out[pred]);
                }
            }
            if (!self.block_in[blk].eql(expected_in)) return false;
            const res = transferBlock(m, f, blk, self.owner, summaries, expected_in);
            if (!self.block_out[blk].eql(res.state)) return false;
            if (!res.state.checked()) all_checked = false;
        }
        return all_checked == self.checked;
    }
};

pub const FunctionResult = struct {
    certificates: []Certificate = &.{},

    pub fn deinit(self: *FunctionResult, gpa: Allocator) void {
        for (self.certificates) |*c| c.deinit(gpa);
        gpa.free(self.certificates);
        self.* = undefined;
    }

    pub fn certificateFor(self: *const FunctionResult, owner: OwnerId) ?*const Certificate {
        for (self.certificates) |*c| {
            if (c.owner == owner) return c;
        }
        return null;
    }
};

pub const ModuleResult = struct {
    owners: []OwnerId = &.{},
    sealed_owners: []OwnerId = &.{},
    summaries: []FunctionSummary = &.{},
    functions: []FunctionResult = &.{},
    faults: []Fault = &.{},
    opaque_foreign_sites: []Site = &.{},

    pub fn deinit(self: *ModuleResult, gpa: Allocator) void {
        gpa.free(self.owners);
        gpa.free(self.sealed_owners);
        for (self.summaries) |*s| s.deinit(gpa);
        gpa.free(self.summaries);
        for (self.functions) |*f| f.deinit(gpa);
        gpa.free(self.functions);
        gpa.free(self.faults);
        gpa.free(self.opaque_foreign_sites);
        self.* = undefined;
    }

    pub fn hasSealedOwner(self: *const ModuleResult, owner: OwnerId) bool {
        return std.mem.indexOfScalar(OwnerId, self.sealed_owners, owner) != null;
    }
};

fn addUniqueOwner(gpa: Allocator, list: *std.ArrayList(OwnerId), owner: OwnerId) Allocator.Error!void {
    if (std.mem.indexOfScalar(OwnerId, list.items, owner) == null) {
        try list.append(gpa, owner);
    }
}

fn transferBlock(
    m: *const Module,
    f: *const Function,
    blk: BlockId,
    focus: OwnerId,
    summaries: []const FunctionSummary,
    input: State,
) struct { state: State, decision: BlockDecision } {
    var cur = input;
    var decision: BlockDecision = .{ .sealed_at_entry = input.sealed };
    if (f.coldAbort(blk)) return .{ .state = cur, .decision = decision };
    const b = f.blocks[blk];
    for (b.first + b.params..b.end()) |k| {
        const i: Value = @intCast(k);
        if (primitives.decode(m, f, i)) |ev| {
            switch (ev) {
                .acquire => |a| {
                    if (a.owner == null or a.owner.? == focus) {
                        if (a.kind.isStorage()) decision.acquires_storage = true;
                        if (a.kind == .thread) decision.spawns_thread = true;
                    }
                },
                .foreign => |fg| {
                    if (fg.kind == .blocking_wait) decision.waits_boundary = true;
                    if (fg.kind == .thread_spawn) decision.spawns_thread = true;
                    if (fg.kind == .dynamic_alloc) decision.acquires_storage = true;
                },
                else => {},
            }
            cur = cur.applyEvent(focus, ev);
            continue;
        }
        const o = f.op(i);
        if (o == .call or o == .tail_call) {
            const callee = f.callee(i);
            if (callee < summaries.len) {
                const s = &summaries[callee];
                if (s.acquiresStorageFor(focus)) decision.acquires_storage = true;
                if (s.blocking_wait) decision.waits_boundary = true;
                if (s.acquiresThreadFor(focus) or s.thread_spawn) decision.spawns_thread = true;
                cur = cur.applySummary(focus, s);
            }
        }
    }
    return .{ .state = cur, .decision = decision };
}

pub fn analyzeModule(
    gpa: Allocator,
    m: *const Module,
    trees: []const ?dom.Tree,
    graph: *const capacity.CallGraph,
    extra_owners: []const OwnerId,
) Allocator.Error!ModuleResult {
    const sym_count = m.symbols.items.len;
    var owners_list: std.ArrayList(OwnerId) = .empty;
    errdefer owners_list.deinit(gpa);
    var sealed_list: std.ArrayList(OwnerId) = .empty;
    errdefer sealed_list.deinit(gpa);
    var opaque_sites: std.ArrayList(Site) = .empty;
    errdefer opaque_sites.deinit(gpa);

    for (extra_owners) |o| try addUniqueOwner(gpa, &owners_list, o);

    const summaries = try gpa.alloc(FunctionSummary, sym_count);
    @memset(summaries, .{});
    errdefer {
        for (summaries) |*s| s.deinit(gpa);
        gpa.free(summaries);
    }

    for (graph.postorder) |sym_id| {
        const f = m.body(sym_id) orelse continue;
        const tree = &(trees[sym_id] orelse continue);
        var seals: std.ArrayList(OwnerId) = .empty;
        defer seals.deinit(gpa);
        var teardowns: std.ArrayList(OwnerId) = .empty;
        defer teardowns.deinit(gpa);
        var acq_storage: std.ArrayList(OwnerId) = .empty;
        defer acq_storage.deinit(gpa);
        var acq_thread: std.ArrayList(OwnerId) = .empty;
        defer acq_thread.deinit(gpa);
        var s: FunctionSummary = .{};

        for (tree.order) |blk| {
            if (f.coldAbort(blk)) continue;
            const b = f.blocks[blk];
            for (b.first + b.params..b.end()) |k| {
                const i: Value = @intCast(k);
                const site: Site = .{ .symbol = sym_id, .block = blk, .inst = i, .loc = f.loc(i) };
                if (primitives.decode(m, f, i)) |ev| {
                    switch (ev) {
                        .phase => |p| {
                            if (p.owner) |owner| {
                                try addUniqueOwner(gpa, &owners_list, owner);
                                if (p.next == .steady) {
                                    try addUniqueOwner(gpa, &seals, owner);
                                    try addUniqueOwner(gpa, &sealed_list, owner);
                                } else if (p.next == .teardown) {
                                    try addUniqueOwner(gpa, &teardowns, owner);
                                }
                            }
                        },
                        .acquire => |a| {
                            if (a.owner) |owner| {
                                try addUniqueOwner(gpa, &owners_list, owner);
                                if (a.kind.isStorage()) {
                                    try addUniqueOwner(gpa, &acq_storage, owner);
                                    if (s.acquire_site == null) s.acquire_site = site;
                                } else if (a.kind == .thread) {
                                    try addUniqueOwner(gpa, &acq_thread, owner);
                                    if (s.spawn_site == null) s.spawn_site = site;
                                }
                            } else {
                                if (a.kind.isStorage()) {
                                    s.acquires_unknown_storage = true;
                                    if (s.acquire_site == null) s.acquire_site = site;
                                } else if (a.kind == .thread) {
                                    s.acquires_unknown_thread = true;
                                    if (s.spawn_site == null) s.spawn_site = site;
                                }
                            }
                        },
                        .foreign => |fg| switch (fg.kind) {
                            .blocking_wait => {
                                s.blocking_wait = true;
                                if (s.wait_site == null) s.wait_site = site;
                            },
                            .thread_spawn => {
                                s.thread_spawn = true;
                                if (s.spawn_site == null) s.spawn_site = site;
                            },
                            .dynamic_alloc => {
                                s.acquires_unknown_storage = true;
                                if (s.acquire_site == null) s.acquire_site = site;
                            },
                            .opaque_call, .environment => {
                                s.opaque_foreign = true;
                                if (s.opaque_site == null) s.opaque_site = site;
                                try opaque_sites.append(gpa, site);
                            },
                            .thread_detach => {
                                s.thread_detach = true;
                                if (s.detach_site == null) s.detach_site = site;
                            },
                            .thread_join => {
                                s.thread_join = true;
                                if (s.join_site == null) s.join_site = site;
                            },
                            .owned_wait, .dynamic_free => {},
                        },
                        .release, .transfer => {},
                    }
                    continue;
                }
                const o = f.op(i);
                if (o == .call or o == .tail_call) {
                    const callee = f.callee(i);
                    if (callee < sym_count and callee != sym_id) {
                        const cs = &summaries[callee];
                        for (cs.seals) |owner| try addUniqueOwner(gpa, &seals, owner);
                        for (cs.teardowns) |owner| try addUniqueOwner(gpa, &teardowns, owner);
                        for (cs.acquires_storage) |owner| try addUniqueOwner(gpa, &acq_storage, owner);
                        for (cs.acquires_thread) |owner| try addUniqueOwner(gpa, &acq_thread, owner);
                        if (cs.acquires_unknown_storage) s.acquires_unknown_storage = true;
                        if (cs.acquires_unknown_thread) s.acquires_unknown_thread = true;
                        if (cs.blocking_wait) {
                            s.blocking_wait = true;
                            if (s.wait_site == null) s.wait_site = cs.wait_site orelse site;
                        }
                        if (cs.thread_spawn) {
                            s.thread_spawn = true;
                            if (s.spawn_site == null) s.spawn_site = cs.spawn_site orelse site;
                        }
                        if (cs.thread_detach) {
                            s.thread_detach = true;
                            if (s.detach_site == null) s.detach_site = cs.detach_site orelse site;
                        }
                        if (cs.thread_join) {
                            s.thread_join = true;
                            if (s.join_site == null) s.join_site = cs.join_site orelse site;
                        }
                        if (cs.opaque_foreign) {
                            s.opaque_foreign = true;
                            if (s.opaque_site == null) s.opaque_site = cs.opaque_site orelse site;
                        }
                        if (s.acquire_site == null and cs.acquire_site != null) s.acquire_site = cs.acquire_site;
                    }
                }
            }
        }

        s.seals = try seals.toOwnedSlice(gpa);
        s.teardowns = try teardowns.toOwnedSlice(gpa);
        s.acquires_storage = try acq_storage.toOwnedSlice(gpa);
        s.acquires_thread = try acq_thread.toOwnedSlice(gpa);
        summaries[sym_id] = s;
    }

    const functions = try gpa.alloc(FunctionResult, sym_count);
    @memset(functions, .{});
    errdefer {
        for (functions) |*fr| fr.deinit(gpa);
        gpa.free(functions);
    }

    var faults: std.ArrayList(Fault) = .empty;
    errdefer faults.deinit(gpa);

    if (owners_list.items.len == 0) {
        return .{
            .owners = try owners_list.toOwnedSlice(gpa),
            .sealed_owners = try sealed_list.toOwnedSlice(gpa),
            .summaries = summaries,
            .functions = functions,
            .faults = try faults.toOwnedSlice(gpa),
            .opaque_foreign_sites = try opaque_sites.toOwnedSlice(gpa),
        };
    }

    const entry_states = try gpa.alloc([]State, sym_count);
    defer {
        for (entry_states) |row| gpa.free(row);
        gpa.free(entry_states);
    }
    for (entry_states) |*row| {
        row.* = try gpa.alloc(State, owners_list.items.len);
        @memset(row.*, State.bottom());
    }

    const has_caller = try gpa.alloc(bool, sym_count);
    defer gpa.free(has_caller);
    @memset(has_caller, false);
    for (graph.call_sites) |site| {
        if (site.target) |t| {
            if (t < sym_count and t != site.caller) has_caller[t] = true;
        }
    }
    for (0..sym_count) |sym_id| {
        if (m.body(@intCast(sym_id)) == null) continue;
        if (!has_caller[sym_id] or m.symbols.items[sym_id].linkage == .@"export") {
            @memset(entry_states[sym_id], State.entry());
        }
    }

    var reverse_idx: usize = graph.postorder.len;
    while (reverse_idx > 0) {
        reverse_idx -= 1;
        const sym_id = graph.postorder[reverse_idx];
        const f = m.body(sym_id) orelse continue;
        const tree = &(trees[sym_id] orelse continue);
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

        const certs = try gpa.alloc(Certificate, owners_list.items.len);
        var built: usize = 0;
        errdefer {
            for (certs[0..built]) |*c| c.deinit(gpa);
            gpa.free(certs);
        }

        for (owners_list.items, 0..) |owner, o_idx| {
            const init_state = if (entry_states[sym_id][o_idx].reachable) entry_states[sym_id][o_idx] else State.entry();
            const block_in = try gpa.alloc(State, block_count);
            errdefer gpa.free(block_in);
            const block_out = try gpa.alloc(State, block_count);
            errdefer gpa.free(block_out);
            const decisions = try gpa.alloc(BlockDecision, block_count);
            errdefer gpa.free(decisions);
            @memset(block_in, State.bottom());
            @memset(block_out, State.bottom());
            @memset(decisions, .{});

            var changed = true;
            var iter: u32 = 0;
            const max_iter: u32 = @max(16, block_count * 8);
            while (changed and iter < max_iter) : (iter += 1) {
                changed = false;
                for (tree.order) |blk| {
                    var in_s = if (blk == 0) init_state else State.bottom();
                    for (preds[pred_counts[blk]..pred_counts[blk + 1]]) |p| {
                        in_s = in_s.join(block_out[p]);
                    }
                    const res = transferBlock(m, f, blk, owner, summaries, in_s);
                    if (!block_in[blk].eql(in_s) or !block_out[blk].eql(res.state)) {
                        block_in[blk] = in_s;
                        block_out[blk] = res.state;
                        decisions[blk] = res.decision;
                        changed = true;
                    }
                }
            }

            var all_checked = true;
            for (tree.order) |blk| {
                if (!block_out[blk].checked()) all_checked = false;
                if (f.coldAbort(blk)) continue;
                var cur = block_in[blk];
                const b = f.blocks[blk];
                for (b.first + b.params..b.end()) |k| {
                    const i: Value = @intCast(k);
                    const site: Site = .{ .symbol = sym_id, .block = blk, .inst = i, .loc = f.loc(i) };
                    if (primitives.decode(m, f, i)) |ev| {
                        const next_s = cur.applyEvent(owner, ev);
                        if (cur.checked_acquire and !next_s.checked_acquire) {
                            try faults.append(gpa, .{ .kind = .post_seal_acquire, .owner = owner, .trigger_symbol = sym_id, .site = site });
                        }
                        if (cur.checked_wait and !next_s.checked_wait) {
                            try faults.append(gpa, .{ .kind = .boundary_wait_steady, .owner = owner, .trigger_symbol = sym_id, .site = site });
                        }
                        if (cur.checked_spawn and !next_s.checked_spawn) {
                            try faults.append(gpa, .{ .kind = .post_seal_thread_spawn, .owner = owner, .trigger_symbol = sym_id, .site = site });
                        }
                        if (cur.checked_transition and !next_s.checked_transition) {
                            try faults.append(gpa, .{ .kind = .invalid_transition, .owner = owner, .trigger_symbol = sym_id, .site = site });
                        }
                        cur = next_s;
                        continue;
                    }
                    const o = f.op(i);
                    if (o == .call or o == .tail_call) {
                        const callee = f.callee(i);
                        if (callee < sym_count) {
                            const call_entry: State = .{
                                .reachable = cur.reachable,
                                .sealed = cur.sealed,
                                .phases = cur.phases,
                            };
                            entry_states[callee][o_idx] = entry_states[callee][o_idx].join(call_entry);
                            const cs = &summaries[callee];
                            const next_s = cur.applySummary(owner, cs);
                            if (cur.checked_acquire and !next_s.checked_acquire) {
                                try faults.append(gpa, .{ .kind = .post_seal_acquire, .owner = owner, .trigger_symbol = sym_id, .site = cs.acquire_site orelse site });
                            }
                            if (cur.checked_wait and !next_s.checked_wait) {
                                try faults.append(gpa, .{ .kind = .boundary_wait_steady, .owner = owner, .trigger_symbol = sym_id, .site = cs.wait_site orelse site });
                            }
                            if (cur.checked_spawn and !next_s.checked_spawn) {
                                try faults.append(gpa, .{ .kind = .post_seal_thread_spawn, .owner = owner, .trigger_symbol = sym_id, .site = cs.spawn_site orelse site });
                            }
                            cur = next_s;
                        }
                    }
                }
            }

            certs[o_idx] = .{
                .owner = owner,
                .block_in = block_in,
                .block_out = block_out,
                .decisions = decisions,
                .checked = all_checked,
            };
            built += 1;
        }
        functions[sym_id] = .{ .certificates = certs };
    }

    return .{
        .owners = try owners_list.toOwnedSlice(gpa),
        .sealed_owners = try sealed_list.toOwnedSlice(gpa),
        .summaries = summaries,
        .functions = functions,
        .faults = try faults.toOwnedSlice(gpa),
        .opaque_foreign_sites = try opaque_sites.toOwnedSlice(gpa),
    };
}
