const std = @import("std");
const module_mod = @import("../module.zig");
const function_mod = @import("../function.zig");
const dom = @import("../dom.zig");

const primitives = @import("primitives.zig");
const custody = @import("custody.zig");
const phase = @import("phase.zig");
const capacity = @import("capacity.zig");
const query = @import("query.zig");

const OwnerId = primitives.OwnerId;
const Restriction = primitives.Restriction;
const RestrictionSet = primitives.RestrictionSet;
const Verdict = primitives.Verdict;
const IncompleteReason = primitives.IncompleteReason;
const Site = primitives.Site;
const Spec = primitives.Spec;
const Query = query.Query;

const Allocator = std.mem.Allocator;
const Module = module_mod.Module;
const SymbolId = module_mod.SymbolId;
const none = function_mod.none;

pub const Options = struct {
    smt: ?capacity.SmtOracle = null,
    verify_certificates: bool = true,
};

pub const RestrictionResult = struct {
    restriction: Restriction,
    status: Verdict,
    reason: ?IncompleteReason = null,
    site: ?Site = null,
    bound: ?u64 = null,
};

pub const ClaimVerdict = struct {
    label: []const u8,
    owner: OwnerId,
    status: Verdict,
    peak_stack_bytes: ?u64 = null,
    verified_stack_bytes: ?u64 = null,
    trusted_stack_bytes: ?u64 = null,
    peak_demand_bytes: ?u64 = null,
    ending_demand_bytes: ?u64 = null,
    entries: []SymbolId = &.{},
    analyzed_functions: u32 = 0,
    restrictions: []RestrictionResult = &.{},

    pub fn deinit(self: *ClaimVerdict, gpa: Allocator) void {
        gpa.free(self.entries);
        gpa.free(self.restrictions);
        self.* = undefined;
    }
};

pub const Analysis = struct {
    m: *const Module,
    graph: capacity.CallGraph,
    custodies: []custody.FunctionResult,
    phases: phase.ModuleResult,
    loops: []capacity.FunctionLoops,
    stack: capacity.StackFootprint,
    demand: capacity.DemandFootprint,
    baseline: []RestrictionResult,
    baseline_restrictions: RestrictionSet = RestrictionSet.baseline(),
    claims: []ClaimVerdict,
    analyzed_roots: [][]u8 = &.{},
    missing_roots: [][]u8 = &.{},
    checked_symbols: []bool = &.{},
    certificates_valid: bool,

    pub fn deinit(self: *Analysis, gpa: Allocator) void {
        self.graph.deinit(gpa);
        for (self.custodies) |*c| c.deinit(gpa);
        gpa.free(self.custodies);
        self.phases.deinit(gpa);
        for (self.loops) |*l| l.deinit(gpa);
        gpa.free(self.loops);
        self.stack.deinit(gpa);
        self.demand.deinit(gpa);
        gpa.free(self.baseline);
        for (self.claims) |*cv| cv.deinit(gpa);
        gpa.free(self.claims);
        for (self.analyzed_roots) |s| gpa.free(s);
        gpa.free(self.analyzed_roots);
        for (self.missing_roots) |s| gpa.free(s);
        gpa.free(self.missing_roots);
        gpa.free(self.checked_symbols);
        self.* = undefined;
    }

    pub fn isChecked(self: *const Analysis, sym: usize) bool {
        if (self.checked_symbols.len == 0) return true;
        return sym < self.checked_symbols.len and self.checked_symbols[sym];
    }

    pub fn asQuery(self: *const Analysis) Query {
        return .{
            .m = self.m,
            .custodies = self.custodies,
            .phases = &self.phases,
            .graph = &self.graph,
            .loops = self.loops,
            .stack = &self.stack,
        };
    }

    pub fn overallStatus(self: *const Analysis) Verdict {
        var acc: Verdict = .not_applicable;
        for (self.baseline) |r| {
            if (self.baseline_restrictions.contains(r.restriction)) acc = acc.aggregate(r.status);
        }
        for (self.claims) |cv| acc = acc.aggregate(cv.status);
        var defined_functions: u32 = 0;
        for (self.m.symbols.items, 0..) |sym, idx| {
            if (sym.kind == .function and sym.def != none and self.isChecked(idx)) {
                defined_functions += 1;
            }
        }
        if (defined_functions == 0 or self.missing_roots.len != 0) {
            acc = acc.aggregate(.incomplete);
        }
        if (acc == .not_applicable) return .incomplete;
        return acc;
    }
};

fn inScope(spec: Spec, sym: usize) bool {
    const scope = spec.scope_symbols orelse return true;
    return sym < scope.len and scope[sym];
}

fn collectReachable(
    gpa: Allocator,
    sym_count: usize,
    graph: *const capacity.CallGraph,
    entries: []const SymbolId,
) Allocator.Error![]bool {
    const reached = try gpa.alloc(bool, sym_count);
    errdefer gpa.free(reached);
    if (entries.len == 0) {
        @memset(reached, true);
        return reached;
    }
    @memset(reached, false);
    var work: std.ArrayList(SymbolId) = .empty;
    defer work.deinit(gpa);
    for (entries) |e| {
        if (e < sym_count and !reached[e]) {
            reached[e] = true;
            try work.append(gpa, e);
        }
    }
    while (work.pop()) |u| {
        for (graph.callees(u)) |v| {
            if (v < sym_count and !reached[v]) {
                reached[v] = true;
                try work.append(gpa, v);
            }
        }
    }
    return reached;
}

fn evaluateRestrictionSet(
    gpa: Allocator,
    m: *const Module,
    graph: *const capacity.CallGraph,
    phases: *const phase.ModuleResult,
    loops: []const capacity.FunctionLoops,
    stack: *const capacity.StackFootprint,
    demand: *const capacity.DemandFootprint,
    spec: Spec,
    restrictions: RestrictionSet,
    entries: []const SymbolId,
    focus_owner: ?OwnerId,
    stack_budget: ?u64,
    demand_budget: ?u64,
    require_seal: bool,
    out_reached_defined: ?*u32,
) Allocator.Error![]RestrictionResult {
    const reached = try collectReachable(gpa, m.symbols.items.len, graph, entries);
    defer gpa.free(reached);

    var reached_defined: u32 = 0;
    for (m.symbols.items, 0..) |sym, idx| {
        if (idx < reached.len and reached[idx] and inScope(spec, idx) and sym.kind == .function and sym.def != none) {
            reached_defined += 1;
        }
    }
    if (out_reached_defined) |dst| dst.* = reached_defined;

    var out: std.ArrayList(RestrictionResult) = .empty;
    errdefer out.deinit(gpa);

    const any_seal = if (focus_owner) |o| phases.hasSealedOwner(o) else phases.sealed_owners.len != 0;

    var has_opaque_foreign = false;
    var first_opaque: ?Site = null;
    for (phases.summaries, 0..) |s, sym_idx| {
        if (sym_idx < reached.len and reached[sym_idx] and inScope(spec, sym_idx) and s.opaque_foreign) {
            has_opaque_foreign = true;
            if (first_opaque == null) first_opaque = s.opaque_site orelse .{ .symbol = @intCast(sym_idx) };
        }
    }

    if (restrictions.storage_after_seal) {
        var fault: ?phase.Fault = null;
        for (phases.faults) |fl| {
            if (fl.kind != .post_seal_acquire) continue;
            if (focus_owner != null and fl.owner != focus_owner.?) continue;
            if (fl.trigger_symbol < reached.len and reached[fl.trigger_symbol] and inScope(spec, fl.trigger_symbol)) {
                fault = fl;
                break;
            }
        }
        if (fault) |fl| {
            try out.append(gpa, .{ .restriction = .storage_after_seal, .status = .refuted, .site = fl.site });
        } else if (!any_seal) {
            try out.append(gpa, .{
                .restriction = .storage_after_seal,
                .status = if (require_seal) .incomplete else .not_applicable,
                .reason = if (require_seal) .missing_seal else null,
            });
        } else if (has_opaque_foreign) {
            try out.append(gpa, .{
                .restriction = .storage_after_seal,
                .status = .incomplete,
                .reason = .opaque_foreign,
                .site = first_opaque,
            });
        } else {
            try out.append(gpa, .{ .restriction = .storage_after_seal, .status = .proved });
        }
    }

    if (restrictions.boundary_wait_steady) {
        var fault: ?phase.Fault = null;
        for (phases.faults) |fl| {
            if (fl.kind != .boundary_wait_steady) continue;
            if (focus_owner != null and fl.owner != focus_owner.?) continue;
            if (fl.trigger_symbol < reached.len and reached[fl.trigger_symbol] and inScope(spec, fl.trigger_symbol)) {
                fault = fl;
                break;
            }
        }
        if (fault) |fl| {
            try out.append(gpa, .{ .restriction = .boundary_wait_steady, .status = .refuted, .site = fl.site });
        } else if (!any_seal) {
            try out.append(gpa, .{
                .restriction = .boundary_wait_steady,
                .status = if (require_seal) .incomplete else .not_applicable,
                .reason = if (require_seal) .missing_seal else null,
            });
        } else if (has_opaque_foreign) {
            try out.append(gpa, .{
                .restriction = .boundary_wait_steady,
                .status = .incomplete,
                .reason = .opaque_foreign,
                .site = first_opaque,
            });
        } else {
            try out.append(gpa, .{ .restriction = .boundary_wait_steady, .status = .proved });
        }
    }

    if (restrictions.no_recursion) {
        var rec_sym: ?SymbolId = null;
        for (graph.cycles) |cycle| {
            for (cycle.members) |member| {
                if (member < reached.len and reached[member] and inScope(spec, member)) {
                    var collapsed = false;
                    for (spec.collapsed_components) |cc| {
                        if (std.mem.indexOfScalar(SymbolId, cc.members, member) != null) {
                            collapsed = true;
                            break;
                        }
                    }
                    if (!collapsed) {
                        rec_sym = member;
                        break;
                    }
                }
            }
            if (rec_sym != null) break;
        }
        if (rec_sym) |s| {
            var site: Site = .{ .symbol = s };
            for (graph.call_sites) |cs| {
                if (cs.caller == s and cs.target != null and graph.is_recursive[cs.target.?]) {
                    site = .{ .symbol = cs.caller, .block = cs.block, .inst = cs.inst, .loc = cs.loc };
                    break;
                }
            }
            try out.append(gpa, .{ .restriction = .no_recursion, .status = .refuted, .site = site });
        } else if (reached_defined == 0) {
            try out.append(gpa, .{ .restriction = .no_recursion, .status = .incomplete, .reason = .empty_subject });
        } else {
            try out.append(gpa, .{ .restriction = .no_recursion, .status = .proved });
        }
    }

    if (restrictions.known_call_targets) {
        var open: ?capacity.CallSite = null;
        for (graph.open_indirect_calls) |cs| {
            if (cs.caller < reached.len and reached[cs.caller] and inScope(spec, cs.caller)) {
                open = cs;
                break;
            }
        }
        if (open) |cs| {
            try out.append(gpa, .{
                .restriction = .known_call_targets,
                .status = .refuted,
                .reason = .open_indirect_call,
                .site = .{ .symbol = cs.caller, .block = cs.block, .inst = cs.inst, .loc = cs.loc },
            });
        } else if (reached_defined == 0) {
            try out.append(gpa, .{ .restriction = .known_call_targets, .status = .incomplete, .reason = .empty_subject });
        } else {
            try out.append(gpa, .{ .restriction = .known_call_targets, .status = .proved });
        }
    }

    if (restrictions.bounded_loops) {
        var bad_site: ?Site = null;
        var bad_reason: ?IncompleteReason = null;
        var max_bound: ?u64 = null;
        for (loops, 0..) |fl, sym_idx| {
            if (sym_idx >= reached.len or !reached[sym_idx] or !inScope(spec, sym_idx)) continue;
            for (fl.loops) |l| {
                switch (l.bound) {
                    .exact => |n| max_bound = if (max_bound) |cur| @max(cur, n) else n,
                    .incomplete => |why| {
                        if (bad_site == null) {
                            bad_site = .{ .symbol = @intCast(sym_idx), .block = l.header, .inst = 0, .loc = l.loc };
                            bad_reason = why;
                        }
                    },
                }
            }
        }
        if (bad_site) |s| {
            try out.append(gpa, .{
                .restriction = .bounded_loops,
                .status = .incomplete,
                .reason = bad_reason,
                .site = s,
            });
        } else if (reached_defined == 0) {
            try out.append(gpa, .{ .restriction = .bounded_loops, .status = .incomplete, .reason = .empty_subject });
        } else {
            try out.append(gpa, .{
                .restriction = .bounded_loops,
                .status = .proved,
                .bound = max_bound,
            });
        }
    }

    if (restrictions.startup_only_threads) {
        var fault: ?phase.Fault = null;
        for (phases.faults) |fl| {
            if (fl.kind != .post_seal_thread_spawn) continue;
            if (focus_owner != null and fl.owner != focus_owner.?) continue;
            if (fl.trigger_symbol < reached.len and reached[fl.trigger_symbol] and inScope(spec, fl.trigger_symbol)) {
                fault = fl;
                break;
            }
        }
        if (fault) |fl| {
            try out.append(gpa, .{ .restriction = .startup_only_threads, .status = .refuted, .site = fl.site });
        } else if (!any_seal) {
            try out.append(gpa, .{
                .restriction = .startup_only_threads,
                .status = if (require_seal) .incomplete else .not_applicable,
                .reason = if (require_seal) .missing_seal else null,
            });
        } else if (has_opaque_foreign) {
            try out.append(gpa, .{
                .restriction = .startup_only_threads,
                .status = .incomplete,
                .reason = .opaque_foreign,
                .site = first_opaque,
            });
        } else {
            try out.append(gpa, .{ .restriction = .startup_only_threads, .status = .proved });
        }
    }

    if (restrictions.no_dynamic_attachment) {
        var detach_site: ?Site = null;
        for (phases.summaries, 0..) |s, sym_idx| {
            if (sym_idx < reached.len and reached[sym_idx] and inScope(spec, sym_idx) and s.thread_detach) {
                detach_site = s.detach_site orelse .{ .symbol = @intCast(sym_idx) };
                break;
            }
        }
        if (detach_site) |s| {
            try out.append(gpa, .{ .restriction = .no_dynamic_attachment, .status = .refuted, .site = s });
        } else if (reached_defined == 0) {
            try out.append(gpa, .{ .restriction = .no_dynamic_attachment, .status = .incomplete, .reason = .empty_subject });
        } else if (has_opaque_foreign) {
            try out.append(gpa, .{
                .restriction = .no_dynamic_attachment,
                .status = .incomplete,
                .reason = .opaque_foreign,
                .site = first_opaque,
            });
        } else {
            try out.append(gpa, .{ .restriction = .no_dynamic_attachment, .status = .proved });
        }
    }

    if (restrictions.no_task_termination) {
        var join_site: ?Site = null;
        for (phases.summaries, 0..) |s, sym_idx| {
            if (sym_idx < reached.len and reached[sym_idx] and inScope(spec, sym_idx) and s.thread_join) {
                join_site = s.join_site orelse .{ .symbol = @intCast(sym_idx) };
                break;
            }
        }
        if (join_site) |s| {
            try out.append(gpa, .{ .restriction = .no_task_termination, .status = .refuted, .site = s });
        } else if (reached_defined == 0) {
            try out.append(gpa, .{ .restriction = .no_task_termination, .status = .incomplete, .reason = .empty_subject });
        } else if (has_opaque_foreign) {
            try out.append(gpa, .{
                .restriction = .no_task_termination,
                .status = .incomplete,
                .reason = .opaque_foreign,
                .site = first_opaque,
            });
        } else {
            try out.append(gpa, .{ .restriction = .no_task_termination, .status = .proved });
        }
    }

    if (restrictions.stack_budget or stack_budget != null) {
        const computed = computeEntriesStack(m, stack, spec, entries);
        if (stack.overflow) {
            try out.append(gpa, .{ .restriction = .stack_budget, .status = .incomplete, .reason = .overflow });
        } else if (computed.unmeasured) {
            try out.append(gpa, .{ .restriction = .stack_budget, .status = .incomplete, .reason = .unmeasured_frame });
        } else if (stack_budget) |limit| {
            try out.append(gpa, .{
                .restriction = .stack_budget,
                .status = if (computed.total <= limit) .proved else .refuted,
                .bound = computed.total,
            });
        } else {
            try out.append(gpa, .{ .restriction = .stack_budget, .status = .proved, .bound = computed.total });
        }
    }

    if (restrictions.demand_budget or demand_budget != null) {
        var total: ?u64 = 0;
        if (entries.len != 0) {
            for (entries) |e| {
                if (e >= demand.function_peak.len or demand.function_peak[e] == null) {
                    total = null;
                    break;
                }
                total = std.math.add(u64, total.?, demand.function_peak[e].?) catch null;
                if (total == null) break;
            }
        } else {
            var peak: ?u64 = 0;
            for (demand.function_peak, 0..) |d, sym_idx| {
                if (!reached[sym_idx]) continue;
                if (d == null) {
                    peak = null;
                    break;
                }
                peak = @max(peak.?, d.?);
            }
            total = peak;
        }
        if (total == null) {
            try out.append(gpa, .{
                .restriction = .demand_budget,
                .status = .incomplete,
                .reason = if (demand.overflow) .overflow else .unknown_demand,
            });
        } else if (demand_budget) |limit| {
            try out.append(gpa, .{
                .restriction = .demand_budget,
                .status = if (total.? <= limit) .proved else .refuted,
                .bound = total.?,
            });
        } else {
            try out.append(gpa, .{ .restriction = .demand_budget, .status = .proved, .bound = total.? });
        }
    }

    return out.toOwnedSlice(gpa);
}

fn computeEntriesStack(
    m: *const Module,
    stack: *const capacity.StackFootprint,
    spec: Spec,
    entries: []const SymbolId,
) struct { total: u64, trusted: u64, unmeasured: bool } {
    if (entries.len == 0) {
        var total: u64 = 0;
        var trusted: u64 = 0;
        for (m.symbols.items, 0..) |sym, k| {
            if (sym.kind != .function or sym.def == none) continue;
            if (k < stack.depth.len and stack.depth[k] > total) {
                total = stack.depth[k];
                trusted = stack.trusted[k];
            }
        }
        return .{ .total = total, .trusted = trusted, .unmeasured = stack.has_unmeasured };
    }
    var total: u64 = 0;
    var trusted: u64 = 0;
    var unmeasured = false;
    for (entries) |e| {
        if (e >= stack.depth.len or !stack.measured[e]) {
            unmeasured = true;
            continue;
        }
        var overhead: u64 = 0;
        for (spec.entry_overheads) |ov| {
            if (ov.symbol == e) overhead +|= ov.bytes;
        }
        total +|= stack.depth[e] +| overhead;
        trusted +|= stack.trusted[e];
    }
    return .{ .total = total, .trusted = trusted, .unmeasured = unmeasured };
}

pub fn analyze(
    gpa: Allocator,
    m: *const Module,
    spec: Spec,
    options: Options,
) Allocator.Error!Analysis {
    const sym_count = m.symbols.items.len;
    const trees = try gpa.alloc(?dom.Tree, sym_count);
    @memset(trees, null);
    defer {
        for (trees) |*t| {
            if (t.*) |*tree| tree.deinit(gpa);
        }
        gpa.free(trees);
    }

    for (0..sym_count) |k| {
        const f = m.body(@intCast(k)) orelse continue;
        trees[k] = try dom.Tree.init(gpa, f);
    }

    var graph = try capacity.buildCallGraph(gpa, m, trees, spec.indirect_targets);
    errdefer graph.deinit(gpa);

    const custodies = try gpa.alloc(custody.FunctionResult, sym_count);
    @memset(custodies, .{});
    errdefer {
        for (custodies) |*c| c.deinit(gpa);
        gpa.free(custodies);
    }

    const loops = try gpa.alloc(capacity.FunctionLoops, sym_count);
    @memset(loops, .{});
    errdefer {
        for (loops) |*l| l.deinit(gpa);
        gpa.free(loops);
    }

    for (0..sym_count) |k| {
        const f = m.body(@intCast(k)) orelse continue;
        const tree = &(trees[k].?);
        custodies[k] = try custody.analyzeFunction(gpa, m, f, tree);
        loops[k] = try capacity.analyzeFunctionLoops(gpa, m, f, tree, options.smt);
    }

    var claim_owners: std.ArrayList(OwnerId) = .empty;
    defer claim_owners.deinit(gpa);
    for (spec.claims) |cl| {
        if (std.mem.indexOfScalar(OwnerId, claim_owners.items, cl.owner) == null) {
            try claim_owners.append(gpa, cl.owner);
        }
    }

    var phases = try phase.analyzeModule(gpa, m, trees, &graph, claim_owners.items);
    errdefer phases.deinit(gpa);

    var stack = try capacity.computeStackFootprint(gpa, m, &graph, spec);
    errdefer stack.deinit(gpa);

    var demand = try capacity.computeDemandFootprint(gpa, m, trees, &graph, loops, custodies);
    errdefer demand.deinit(gpa);

    var certificates_valid = true;
    if (options.verify_certificates) {
        for (0..sym_count) |k| {
            const f = m.body(@intCast(k)) orelse continue;
            const tree = &(trees[k].?);
            for (custodies[k].certificates) |*cert| {
                if (!cert.verify(m, f, tree, custodies[k].value_resource)) certificates_valid = false;
            }
            for (phases.functions[k].certificates) |*cert| {
                const entry_s = if (cert.block_in.len != 0) cert.block_in[0] else phase.State.entry();
                if (!cert.verify(m, f, tree, phases.summaries, entry_s)) certificates_valid = false;
            }
        }
    }

    var baseline_entries: std.ArrayList(SymbolId) = .empty;
    defer baseline_entries.deinit(gpa);
    for (spec.claims) |cl| {
        for (cl.entries) |e| {
            if (std.mem.indexOfScalar(SymbolId, baseline_entries.items, e) == null) {
                try baseline_entries.append(gpa, e);
            }
        }
    }

    const checked_symbols = try collectReachable(gpa, sym_count, &graph, baseline_entries.items);
    errdefer gpa.free(checked_symbols);
    for (checked_symbols, 0..) |*slot, idx| {
        if (slot.* and !inScope(spec, idx)) slot.* = false;
    }

    const baseline = try evaluateRestrictionSet(
        gpa,
        m,
        &graph,
        &phases,
        loops,
        &stack,
        &demand,
        spec,
        spec.baseline_restrictions.join(RestrictionSet.ravenscar()),
        baseline_entries.items,
        null,
        null,
        null,
        false,
        null,
    );
    errdefer gpa.free(baseline);

    const claims = try gpa.alloc(ClaimVerdict, spec.claims.len);
    var built_claims: usize = 0;
    errdefer {
        for (claims[0..built_claims]) |*cv| cv.deinit(gpa);
        gpa.free(claims);
    }

    for (spec.claims, 0..) |cl, idx| {
        var analyzed_functions: u32 = 0;
        const res = try evaluateRestrictionSet(
            gpa,
            m,
            &graph,
            &phases,
            loops,
            &stack,
            &demand,
            spec,
            cl.restrictions,
            cl.entries,
            cl.owner,
            cl.stack_budget,
            cl.demand_budget,
            cl.require_seal,
            &analyzed_functions,
        );
        errdefer gpa.free(res);
        var st: Verdict = .not_applicable;
        for (res) |r| st = st.aggregate(r.status);
        if (analyzed_functions == 0) st = st.aggregate(.incomplete);
        if (st == .not_applicable) st = .incomplete;

        const es = computeEntriesStack(m, &stack, spec, cl.entries);
        var peak_demand: ?u64 = 0;
        var ending_demand: ?u64 = 0;
        if (cl.entries.len != 0) {
            for (cl.entries) |e| {
                if (e >= demand.function_peak.len or demand.function_peak[e] == null) {
                    peak_demand = null;
                    break;
                }
                peak_demand = std.math.add(u64, peak_demand.?, demand.function_peak[e].?) catch null;
                if (peak_demand == null) break;
            }
            for (cl.entries) |e| {
                if (e >= demand.function_ending.len or demand.function_ending[e] == null) {
                    ending_demand = null;
                    break;
                }
                ending_demand = std.math.add(u64, ending_demand.?, demand.function_ending[e].?) catch null;
                if (ending_demand == null) break;
            }
        } else {
            for (demand.function_peak) |d| {
                if (d == null) {
                    peak_demand = null;
                    break;
                }
                peak_demand = @max(peak_demand.?, d.?);
            }
            for (demand.function_ending) |d| {
                if (d == null) {
                    ending_demand = null;
                    break;
                }
                ending_demand = @max(ending_demand.?, d.?);
            }
        }

        const owned_entries = try gpa.dupe(SymbolId, cl.entries);
        errdefer gpa.free(owned_entries);

        claims[idx] = .{
            .label = cl.label,
            .owner = cl.owner,
            .status = st,
            .peak_stack_bytes = if (stack.overflow or es.unmeasured) null else es.total,
            .verified_stack_bytes = if (stack.overflow or es.unmeasured) null else es.total -| es.trusted,
            .trusted_stack_bytes = if (stack.overflow or es.unmeasured) null else es.trusted,
            .peak_demand_bytes = peak_demand,
            .ending_demand_bytes = ending_demand,
            .entries = owned_entries,
            .analyzed_functions = analyzed_functions,
            .restrictions = res,
        };
        built_claims += 1;
    }

    const analyzed_roots = try gpa.alloc([]u8, spec.analyzed_roots.len);
    var built_roots: usize = 0;
    errdefer {
        for (analyzed_roots[0..built_roots]) |s| gpa.free(s);
        gpa.free(analyzed_roots);
    }
    for (spec.analyzed_roots, 0..) |name, idx| {
        analyzed_roots[idx] = try gpa.dupe(u8, name);
        built_roots += 1;
    }

    const missing_roots = try gpa.alloc([]u8, spec.missing_roots.len);
    var built_missing: usize = 0;
    errdefer {
        for (missing_roots[0..built_missing]) |s| gpa.free(s);
        gpa.free(missing_roots);
    }
    for (spec.missing_roots, 0..) |name, idx| {
        missing_roots[idx] = try gpa.dupe(u8, name);
        built_missing += 1;
    }

    return .{
        .m = m,
        .graph = graph,
        .custodies = custodies,
        .phases = phases,
        .loops = loops,
        .stack = stack,
        .demand = demand,
        .baseline = baseline,
        .baseline_restrictions = spec.baseline_restrictions,
        .claims = claims,
        .analyzed_roots = analyzed_roots,
        .missing_roots = missing_roots,
        .checked_symbols = checked_symbols,
        .certificates_valid = certificates_valid,
    };
}

pub const FunctionQuery = struct {
    m: *const Module,
    sym: SymbolId,
    custody_res: custody.FunctionResult = .{},
    loops_res: capacity.FunctionLoops = .{},

    pub fn deinit(self: *FunctionQuery, gpa: Allocator) void {
        self.custody_res.deinit(gpa);
        self.loops_res.deinit(gpa);
        self.* = undefined;
    }

    pub fn asQuery(self: *const FunctionQuery) Query {
        return .{
            .m = self.m,
            .single_sym = self.sym,
            .single_custody = &self.custody_res,
            .single_loops = &self.loops_res,
        };
    }
};

fn functionHasOp(f: *const function_mod.Function, target: @import("../op.zig").Op) bool {
    for (f.insts.items(.op)) |o| {
        if (o == target) return true;
    }
    return false;
}

fn functionHasBackedge(f: *const function_mod.Function) bool {
    for (0..f.blockCount()) |blk_u| {
        const blk: function_mod.BlockId = @intCast(blk_u);
        var it = f.successors(f.terminator(blk));
        while (it.next()) |e| {
            if (e.block <= blk) return true;
        }
    }
    return false;
}

pub fn analyzeFunctionCustodyAndLoops(
    gpa: Allocator,
    m: *const Module,
    sym: SymbolId,
    f: *const function_mod.Function,
    existing_tree: ?*const dom.Tree,
    want_loops: bool,
) Allocator.Error!FunctionQuery {
    const acquire_op = m.findIntrinsic(primitives.acquire_name);
    const need_custody = if (acquire_op) |o| functionHasOp(f, o) else false;
    const need_loops = want_loops and functionHasBackedge(f);
    if (!need_custody and !need_loops) {
        return .{ .m = m, .sym = sym };
    }

    var owned_tree: ?dom.Tree = null;
    defer if (owned_tree) |*t| t.deinit(gpa);
    const tree: *const dom.Tree = if (existing_tree) |t| t else blk: {
        owned_tree = try dom.Tree.init(gpa, f);
        break :blk &owned_tree.?;
    };

    var custody_res: custody.FunctionResult = .{};
    errdefer custody_res.deinit(gpa);
    if (need_custody) {
        custody_res = try custody.analyzeFunction(gpa, m, f, tree);
    }

    var loops_res: capacity.FunctionLoops = .{};
    errdefer loops_res.deinit(gpa);
    if (need_loops) {
        loops_res = try capacity.analyzeFunctionLoops(gpa, m, f, tree, null);
    }

    return .{
        .m = m,
        .sym = sym,
        .custody_res = custody_res,
        .loops_res = loops_res,
    };
}

pub const OptimizeOptions = struct {
    want_phase: bool = true,
    want_loops: bool = false,
};

pub const OptimizeQuery = struct {
    m: *const Module,
    custodies: []custody.FunctionResult = &.{},
    phases: ?phase.ModuleResult = null,
    loops: []capacity.FunctionLoops = &.{},

    pub fn deinit(self: *OptimizeQuery, gpa: Allocator) void {
        for (self.custodies) |*c| c.deinit(gpa);
        gpa.free(self.custodies);
        if (self.phases) |*p| p.deinit(gpa);
        for (self.loops) |*l| l.deinit(gpa);
        gpa.free(self.loops);
        self.* = undefined;
    }

    pub fn asQuery(self: *const OptimizeQuery) Query {
        return .{
            .m = self.m,
            .custodies = self.custodies,
            .phases = if (self.phases) |*p| p else null,
            .loops = self.loops,
        };
    }
};

pub fn analyzeForOptimize(
    gpa: Allocator,
    m: *const Module,
    defs_opt: ?[]const u32,
    options: OptimizeOptions,
) Allocator.Error!OptimizeQuery {
    const acquire_op = m.findIntrinsic(primitives.acquire_name);
    const has_acquire = acquire_op != null;
    const need_phase = options.want_phase and m.findIntrinsic(primitives.phase_name) != null;
    const need_loops = options.want_loops;
    if (!has_acquire and !need_phase and !need_loops) {
        return .{ .m = m };
    }

    const sym_count = m.symbols.items.len;
    const selected = if (defs_opt) |defs| blk: {
        const mask = try gpa.alloc(bool, m.bodies.items.len);
        @memset(mask, false);
        for (defs) |def| {
            if (def < mask.len) mask[def] = true;
        }
        break :blk mask;
    } else null;
    defer if (selected) |mask| gpa.free(mask);

    const trees = try gpa.alloc(?dom.Tree, sym_count);
    @memset(trees, null);
    defer {
        for (trees) |*t| {
            if (t.*) |*tree| tree.deinit(gpa);
        }
        gpa.free(trees);
    }

    const custodies: []custody.FunctionResult = if (has_acquire) blk: {
        const arr = try gpa.alloc(custody.FunctionResult, sym_count);
        @memset(arr, .{});
        break :blk arr;
    } else &.{};
    errdefer if (custodies.len != 0) {
        for (custodies) |*c| c.deinit(gpa);
        gpa.free(custodies);
    };

    const loops: []capacity.FunctionLoops = if (need_loops) blk: {
        const arr = try gpa.alloc(capacity.FunctionLoops, sym_count);
        @memset(arr, .{});
        break :blk arr;
    } else &.{};
    errdefer if (loops.len != 0) {
        for (loops) |*l| l.deinit(gpa);
        gpa.free(loops);
    };

    for (0..sym_count) |k| {
        const sym = m.symbols.items[k];
        if (sym.kind != .function or sym.def == none) continue;
        const f = &m.bodies.items[sym.def];
        const in_target = if (selected) |mask| sym.def < mask.len and mask[sym.def] else true;
        const fn_custody = in_target and acquire_op != null and functionHasOp(f, acquire_op.?);
        const fn_loops = in_target and need_loops and functionHasBackedge(f);
        if (!need_phase and !fn_custody and !fn_loops) continue;

        trees[k] = try dom.Tree.init(gpa, f);
        const tree = &(trees[k].?);
        if (fn_custody) custodies[k] = try custody.analyzeFunction(gpa, m, f, tree);
        if (fn_loops) loops[k] = try capacity.analyzeFunctionLoops(gpa, m, f, tree, null);
    }

    var phases_opt: ?phase.ModuleResult = null;
    errdefer if (phases_opt) |*p| p.deinit(gpa);
    if (need_phase) {
        var graph = try capacity.buildCallGraph(gpa, m, trees, &.{});
        defer graph.deinit(gpa);
        phases_opt = try phase.analyzeModule(gpa, m, trees, &graph, &.{});
    }

    return .{
        .m = m,
        .custodies = custodies,
        .phases = phases_opt,
        .loops = loops,
    };
}
