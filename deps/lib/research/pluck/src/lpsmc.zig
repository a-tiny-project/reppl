const std = @import("std");
const random_seed = @import("seed.zig");
const Allocator = std.mem.Allocator;

const bdd = @import("bdd/root.zig");
const Bdd = bdd.Bdd;
const VarLabel = bdd.VarLabel;
const Manager = bdd.Manager;
const WmcParams = bdd.WmcParams;

const runtime = @import("runtime.zig");
const RuntimeValue = runtime.RuntimeValue;
const GuardedWorlds = runtime.GuardedWorlds;

pub const World = runtime.GuardedWorld;

pub const WorldsResult = GuardedWorlds;

const VarLabelSet = bdd.VarLabelSet;

pub const EvaluateThunkFn = *const fn (
    allocator: Allocator,
    val: *RuntimeValue,
    path_condition: Bdd,
    state: *anyopaque,
) anyerror!WorldsResult;

pub const FreeWorldsSliceFn = *const fn (allocator: Allocator, worlds: []World) void;

pub const SetWeightFn = *const fn (wmc_params: *WmcParams, variable: VarLabel, low: f64, high: f64) Allocator.Error!void;

pub const EvaluatorOps = struct {
    evaluateThunk: EvaluateThunkFn,
    freeWorldsSlice: FreeWorldsSliceFn,
    setWeight: SetWeightFn,
    state: *anyopaque,
    wmc_params: *WmcParams,
};

fn setWeightForTests(wmc_params: *WmcParams, variable: VarLabel, low: f64, high: f64) Allocator.Error!void {
    return wmc_params.setWeight(variable, low, high);
}

pub const PathChoice = struct {
    top_k_bdd: Bdd,
    sampled_bdd: ?Bdd,
    sampled_probability: f64,
    k_used: usize,
    ess_ratio: f64,
    depends_on_vars: VarLabelSet,

    const Self = @This();

    pub fn deinit(self: *Self, allocator: Allocator) void {
        self.depends_on_vars.deinit(allocator);
    }
};

pub const SubproblemCache = struct {
    available_info: Bdd,
    return_worlds: std.ArrayList(World),
    multiplier: f64,
    depends_on_vars: VarLabelSet,

    const Self = @This();

    pub fn deinit(self: *Self, allocator: Allocator) void {
        self.return_worlds.deinit(allocator);
        self.depends_on_vars.deinit(allocator);
    }
};

pub const SuspendedComputation = struct {
    continuation: *RuntimeValue,
    guard: Bdd,
    multiplier: f64,
    iteration: u32,

    const Self = @This();

    pub fn init(continuation: *RuntimeValue, guard: Bdd, multiplier: f64, iteration: u32) Self {
        return Self{
            .continuation = continuation,
            .guard = guard,
            .multiplier = multiplier,
            .iteration = iteration,
        };
    }
};

pub const WorkItem = struct {
    continuation: *RuntimeValue,
    available_info: Bdd,
    multiplier: f64,
    iteration: u32,
};

pub const Limits = struct {
    work_items: u32 = 1000,
    suspension_depth: u32 = 1000,
};

pub const Stop = enum {
    complete,
    work_limit,
    depth_limit,
    work_and_depth_limit,
};

pub const Report = struct {
    worker_index: usize = 0,
    stop: Stop,
    limits: Limits,
    processed: u32,
    completed_worlds: usize,
    residual_items: usize,
};

const RandomState = union(enum) {
    owned: std.Random.DefaultPrng,
    borrowed: std.Random,

    fn random(self: *RandomState) std.Random {
        return switch (self.*) {
            .owned => |*prng| prng.random(),
            .borrowed => |stream| stream,
        };
    }
};

pub const RunResult = struct {
    completed: std.ArrayList(World) = .empty,
    residual: std.ArrayList(WorkItem) = .empty,
    stop: Stop = .complete,
    limits: Limits,
    processed: u32 = 0,
    current_k: usize,
    policy: AdaptiveKPolicy,
    variance_stats: LPSMCVarianceStats = .{},
    run_stats: LpsmcRunStats = .{},
    last_multiplier: f64 = 1.0,
    random_state: RandomState,
    allocator: Allocator,
    value_allocator: Allocator,

    pub fn deinit(self: *RunResult) void {
        self.completed.deinit(self.allocator);
        self.residual.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn isComplete(self: *const RunResult) bool {
        return self.stop == .complete;
    }

    pub fn report(self: *const RunResult) Report {
        return .{
            .stop = self.stop,
            .limits = self.limits,
            .processed = self.processed,
            .completed_worlds = self.completed.items.len,
            .residual_items = self.residual.items.len,
        };
    }

    pub fn clone(self: *const RunResult, allocator: Allocator) !RunResult {
        var copy = self.*;
        copy.allocator = allocator;
        copy.completed = .empty;
        copy.residual = .empty;
        errdefer copy.deinit();
        try copy.completed.appendSlice(allocator, self.completed.items);
        try copy.residual.appendSlice(allocator, self.residual.items);
        return copy;
    }
};

const CacheKey = struct {
    source: *RuntimeValue,
    evidence: ?*RuntimeValue,
    k: usize,
    policy: AdaptiveKPolicy,
    limits: Limits,
    manager: *Manager,
    ops: EvaluatorOps,
    value_allocator: Allocator,
};

const CachedRun = struct {
    key: CacheKey,
    result: RunResult,
};

pub const RunToSuspendResult = struct {
    return_worlds: []World,
    suspended: []SuspendedComputation,
    validity_guard: Bdd,

    const Self = @This();

    pub fn hasSuspensions(self: *const Self) bool {
        return self.suspended.len > 0;
    }

    pub fn isComplete(self: *const Self) bool {
        return self.suspended.len == 0;
    }
};

pub const LPSMCVarianceStats = struct {
    sum_weights: f64 = 0.0,
    sum_squared_weights: f64 = 0.0,
    num_samples: u32 = 0,
    max_multiplier: f64 = 1.0,
    high_variance_warning: bool = false,

    pub const DEFAULT_ESS_THRESHOLD: f64 = 0.1;

    pub fn effectiveSampleSize(self: *const LPSMCVarianceStats) f64 {
        if (self.sum_squared_weights == 0.0) return 0.0;
        return (self.sum_weights * self.sum_weights) / self.sum_squared_weights;
    }

    pub fn essRatio(self: *const LPSMCVarianceStats) f64 {
        if (self.num_samples == 0) return 1.0;
        return self.effectiveSampleSize() / @as(f64, @floatFromInt(self.num_samples));
    }

    pub fn recordWeight(self: *LPSMCVarianceStats, weight: f64) void {
        self.sum_weights += weight;
        self.sum_squared_weights += weight * weight;
        self.num_samples += 1;
        if (weight > self.max_multiplier) {
            self.max_multiplier = weight;
        }
    }

    pub fn isHighVariance(self: *const LPSMCVarianceStats, threshold: f64) bool {
        return self.essRatio() < threshold;
    }
};

pub const AdaptiveKPolicy = struct {
    enabled: bool = false,
    min_k: usize = 1,
    max_k: usize = 64,
    ess_low: f64 = 0.25,
    ess_high: f64 = 0.8,
    min_samples: u32 = 2,
    growth_factor: f64 = 2.0,
    shrink_factor: f64 = 0.5,
    sampled_prob_low: f64 = 0.05,
};

pub fn normalizeAdaptiveKPolicy(policy: AdaptiveKPolicy) AdaptiveKPolicy {
    var out = policy;
    if (out.min_k == 0) out.min_k = 1;
    if (out.max_k < out.min_k) out.max_k = out.min_k;
    if (out.ess_low <= 0.0 or out.ess_low >= 1.0) out.ess_low = 0.25;
    if (out.ess_high <= out.ess_low or out.ess_high > 1.0) out.ess_high = 0.8;
    if (out.min_samples == 0) out.min_samples = 1;
    if (out.growth_factor < 1.0) out.growth_factor = 1.0;
    if (out.shrink_factor <= 0.0 or out.shrink_factor >= 1.0) out.shrink_factor = 0.5;
    if (out.sampled_prob_low <= 0.0 or out.sampled_prob_low > 1.0) out.sampled_prob_low = 0.05;
    return out;
}

pub fn clampAdaptiveK(policy: AdaptiveKPolicy, k: usize) usize {
    if (!policy.enabled) return k;
    return std.math.clamp(k, policy.min_k, policy.max_k);
}

pub fn nextAdaptiveK(
    policy: AdaptiveKPolicy,
    current_k: usize,
    stats: *const LPSMCVarianceStats,
    used_sampling: bool,
    sampled_probability: f64,
) usize {
    if (!policy.enabled) return current_k;
    var k = clampAdaptiveK(policy, current_k);

    if (stats.num_samples < policy.min_samples and !used_sampling) {
        return k;
    }

    const ess_ratio = stats.essRatio();
    const low_sample_prob = used_sampling and sampled_probability > 0.0 and sampled_probability < policy.sampled_prob_low;

    if (low_sample_prob or ess_ratio < policy.ess_low) {
        const grown = @ceil(@as(f64, @floatFromInt(k)) * policy.growth_factor);
        const grown_k = @as(usize, @intFromFloat(grown));
        k = std.math.clamp(grown_k, policy.min_k, policy.max_k);
    } else if (ess_ratio > policy.ess_high) {
        const shrunk = @floor(@as(f64, @floatFromInt(k)) * policy.shrink_factor);
        const shrunk_k = @as(usize, @intFromFloat(@max(shrunk, 1.0)));
        k = std.math.clamp(shrunk_k, policy.min_k, policy.max_k);
    }

    return k;
}

pub const LpsmcRunStats = struct {
    total_k: usize = 0,
    subproblem_count: u32 = 0,
    min_k: usize = 0,
    max_k: usize = 0,
    avg_k: f64 = 0.0,
    iterations: u32 = 0,
};

pub const IncrementalLPSMC = struct {
    subproblem_cache: std.AutoHashMapUnmanaged(u32, SubproblemCache),
    path_choices: std.AutoHashMapUnmanaged(u32, PathChoice),
    var_to_subproblems: std.AutoHashMapUnmanaged(VarLabel, std.AutoHashMapUnmanaged(u32, void)),
    last_iteration_count: u32,
    cached_run: ?CachedRun,
    final_multiplier: f64,
    variance_stats: LPSMCVarianceStats,
    last_run_stats: LpsmcRunStats,
    allocator: Allocator,
    prng: std.Random.DefaultPrng,

    pub const DEFAULT_ESS_THRESHOLD: f64 = 0.1;
};

pub fn init(allocator: Allocator) IncrementalLPSMC {
    const prng = std.Random.DefaultPrng.init(random_seed.systemSeed());

    return .{
        .subproblem_cache = .{},
        .path_choices = .{},
        .var_to_subproblems = .{},
        .last_iteration_count = 0,
        .cached_run = null,
        .final_multiplier = 1.0,
        .variance_stats = .{},
        .last_run_stats = .{},
        .allocator = allocator,
        .prng = prng,
    };
}

pub fn deinit(lpsmc: *IncrementalLPSMC) void {
    var cache_iter = lpsmc.subproblem_cache.iterator();
    while (cache_iter.next()) |entry| {
        entry.value_ptr.deinit(lpsmc.allocator);
    }
    lpsmc.subproblem_cache.deinit(lpsmc.allocator);

    var path_iter = lpsmc.path_choices.iterator();
    while (path_iter.next()) |entry| {
        entry.value_ptr.deinit(lpsmc.allocator);
    }
    lpsmc.path_choices.deinit(lpsmc.allocator);

    var var_iter = lpsmc.var_to_subproblems.iterator();
    while (var_iter.next()) |entry| {
        entry.value_ptr.deinit(lpsmc.allocator);
    }
    lpsmc.var_to_subproblems.deinit(lpsmc.allocator);

    if (lpsmc.cached_run) |*cached| cached.result.deinit();
}

pub fn recordDependency(lpsmc: *IncrementalLPSMC, subproblem_idx: u32, var_label: VarLabel) !void {
    const entry = try lpsmc.var_to_subproblems.getOrPut(lpsmc.allocator, var_label);
    if (!entry.found_existing) {
        entry.value_ptr.* = .{};
    }
    try entry.value_ptr.put(lpsmc.allocator, subproblem_idx, {});
}

fn recordBddDependencies(lpsmc: *IncrementalLPSMC, subproblem_idx: u32, bdd_val: Bdd, manager: *const Manager) !VarLabelSet {
    var vars = VarLabelSet{};
    try collectBddVars(lpsmc, bdd_val, manager, &vars);

    var it = vars.iterator();
    while (it.next()) |entry| {
        try recordDependency(lpsmc, subproblem_idx, entry.key_ptr.*);
    }

    return vars;
}

fn collectBddVars(lpsmc: *IncrementalLPSMC, bdd_val: Bdd, manager: *const Manager, vars: *VarLabelSet) !void {
    if (bdd_val.isConst()) return;

    const var_label = manager.topVar(bdd_val);
    try vars.put(lpsmc.allocator, var_label, {});

    const low_bdd = manager.low(bdd_val);
    const high_bdd = manager.high(bdd_val);
    try collectBddVars(lpsmc, low_bdd, manager, vars);
    try collectBddVars(lpsmc, high_bdd, manager, vars);
}

pub fn affectsPathChoices(lpsmc: *const IncrementalLPSMC, affected_var: VarLabel) bool {
    var path_iter = lpsmc.path_choices.iterator();
    while (path_iter.next()) |entry| {
        if (entry.value_ptr.depends_on_vars.contains(affected_var)) {
            return true;
        }
    }
    return false;
}

pub fn getAffectedSubproblems(lpsmc: *const IncrementalLPSMC, affected_var: VarLabel, out: *std.ArrayList(u32)) !void {
    if (lpsmc.var_to_subproblems.get(affected_var)) |subproblems| {
        var it = subproblems.iterator();
        while (it.next()) |entry| {
            try out.append(lpsmc.allocator, entry.key_ptr.*);
        }
    }
}

pub fn invalidateForRefinement(lpsmc: *IncrementalLPSMC, affected_var: VarLabel) bool {
    if (affectsPathChoices(lpsmc, affected_var)) {
        clearCaches(lpsmc);
        return true;
    }

    if (lpsmc.var_to_subproblems.get(affected_var)) |subproblems| {
        var it = subproblems.iterator();
        while (it.next()) |entry| {
            const subproblem_id = entry.key_ptr.*;
            if (lpsmc.subproblem_cache.getPtr(subproblem_id)) |cache_entry| {
                cache_entry.deinit(lpsmc.allocator);
            }
            _ = lpsmc.subproblem_cache.remove(subproblem_id);
            if (lpsmc.path_choices.getPtr(subproblem_id)) |path_choice| {
                path_choice.deinit(lpsmc.allocator);
            }
            _ = lpsmc.path_choices.remove(subproblem_id);
        }
        if (lpsmc.var_to_subproblems.getPtr(affected_var)) |var_entry| {
            var_entry.deinit(lpsmc.allocator);
        }
        _ = lpsmc.var_to_subproblems.remove(affected_var);
    }
    dropCachedRun(lpsmc);
    return false;
}

pub fn clearCaches(lpsmc: *IncrementalLPSMC) void {
    var cache_iter = lpsmc.subproblem_cache.iterator();
    while (cache_iter.next()) |entry| {
        entry.value_ptr.deinit(lpsmc.allocator);
    }
    lpsmc.subproblem_cache.clearRetainingCapacity();

    var path_iter = lpsmc.path_choices.iterator();
    while (path_iter.next()) |entry| {
        entry.value_ptr.deinit(lpsmc.allocator);
    }
    lpsmc.path_choices.clearRetainingCapacity();

    var var_iter = lpsmc.var_to_subproblems.iterator();
    while (var_iter.next()) |entry| {
        entry.value_ptr.deinit(lpsmc.allocator);
    }
    lpsmc.var_to_subproblems.clearRetainingCapacity();

    dropCachedRun(lpsmc);
    lpsmc.last_iteration_count = 0;
    lpsmc.final_multiplier = 1.0;
    lpsmc.variance_stats = .{};
}

fn dropCachedRun(lpsmc: *IncrementalLPSMC) void {
    if (lpsmc.cached_run) |*cached| cached.result.deinit();
    lpsmc.cached_run = null;
}

fn evidenceGuard(
    allocator: Allocator,
    evidence_thunk: ?*RuntimeValue,
    ops: EvaluatorOps,
    manager: *Manager,
) !Bdd {
    var guard = Bdd.TRUE;
    if (evidence_thunk) |ev_thunk| {
        const evidence_result = try ops.evaluateThunk(allocator, ev_thunk, Bdd.TRUE, ops.state);
        defer ops.freeWorldsSlice(allocator, evidence_result.worlds);

        guard = Bdd.FALSE;
        for (evidence_result.worlds) |world| {
            if (world.value.data == .constructed) {
                const c = world.value.data.constructed;
                if (std.mem.eql(u8, c.constructor, "True") and c.args.len == 0) {
                    guard = try manager.bddOr(guard, world.guard);
                }
            }
        }
    }
    return guard;
}

fn appendInitialWork(
    worklist: *std.ArrayList(WorkItem),
    allocator: Allocator,
    suspendible_thunk: *RuntimeValue,
    guard: Bdd,
) !void {
    try worklist.append(allocator, .{
        .continuation = suspendible_thunk,
        .available_info = guard,
        .multiplier = 1.0,
        .iteration = 0,
    });
}

fn appendSubproblemResult(
    lpsmc: *IncrementalLPSMC,
    id: u32,
    item: WorkItem,
    subproblem_vars: VarLabelSet,
    worlds: []const World,
    return_worlds: *std.ArrayList(World),
) !void {
    var cache_entry = SubproblemCache{
        .available_info = item.available_info,
        .return_worlds = .empty,
        .multiplier = item.multiplier,
        .depends_on_vars = subproblem_vars,
    };
    errdefer cache_entry.deinit(lpsmc.allocator);

    for (worlds) |world| {
        try return_worlds.append(lpsmc.allocator, world);
        try cache_entry.return_worlds.append(lpsmc.allocator, world);
    }

    try lpsmc.subproblem_cache.put(lpsmc.allocator, id, cache_entry);
}

fn recordSuspensionStats(run_stats: *LpsmcRunStats, k_used: usize) void {
    run_stats.total_k += k_used;
    run_stats.subproblem_count += 1;
    run_stats.min_k = if (run_stats.subproblem_count == 1) k_used else @min(run_stats.min_k, k_used);
    run_stats.max_k = @max(run_stats.max_k, k_used);
}

fn recordSelectionState(
    lpsmc: *IncrementalLPSMC,
    id: u32,
    selection: SuspensionSelection,
    k_used: usize,
    manager: *Manager,
    variance_stats: *const LPSMCVarianceStats,
) !void {
    const ess_ratio = variance_stats.essRatio();

    var path_vars = try recordBddDependencies(lpsmc, id, selection.top_k_bdd, manager);
    errdefer path_vars.deinit(lpsmc.allocator);

    try lpsmc.path_choices.put(lpsmc.allocator, id, PathChoice{
        .top_k_bdd = selection.top_k_bdd,
        .sampled_bdd = selection.sampled_bdd,
        .sampled_probability = selection.sampled_probability,
        .k_used = k_used,
        .ess_ratio = ess_ratio,
        .depends_on_vars = path_vars,
    });
}

fn enqueueSelectionChildren(
    allocator: Allocator,
    worklist: *std.ArrayList(WorkItem),
    suspended: []const SuspendedComputation,
    selection: SuspensionSelection,
    next_iteration: u32,
    manager: *Manager,
) !void {
    for (suspended) |susp| {
        const child_guard = try manager.bddAnd(selection.selection_guard, susp.guard);
        if (child_guard.isFalse()) continue;
        try worklist.append(allocator, .{
            .continuation = susp.continuation,
            .available_info = child_guard,
            .multiplier = selection.new_multiplier,
            .iteration = next_iteration,
        });
    }
}

fn finishRunStats(result: *RunResult) void {
    result.run_stats.iterations = result.processed;
    if (result.run_stats.subproblem_count > 0) {
        result.run_stats.avg_k = @as(f64, @floatFromInt(result.run_stats.total_k)) /
            @as(f64, @floatFromInt(result.run_stats.subproblem_count));
    }
}

fn drive(
    result: *RunResult,
    limits: Limits,
    ops: EvaluatorOps,
    manager: *Manager,
    recorder: ?*IncrementalLPSMC,
) !void {
    result.limits = limits;
    result.stop = .complete;
    while (result.residual.items.len > 0) {
        const next = result.residual.items[result.residual.items.len - 1];
        const work_limit = result.processed >= limits.work_items;
        const depth_limit = next.iteration >= limits.suspension_depth;
        if (work_limit or depth_limit) {
            result.stop = if (work_limit and depth_limit)
                .work_and_depth_limit
            else if (work_limit)
                .work_limit
            else
                .depth_limit;
            break;
        }
        const item = result.residual.pop().?;
        const id = result.processed;
        result.processed += 1;
        result.last_multiplier = item.multiplier;
        const run_result = try runToSuspend(
            result.value_allocator,
            item.continuation,
            item.available_info,
            item.multiplier,
            item.iteration,
            ops,
            manager,
        );
        defer result.value_allocator.free(run_result.return_worlds);
        defer result.value_allocator.free(run_result.suspended);

        if (recorder) |lpsmc| {
            const variables = try recordBddDependencies(lpsmc, id, item.available_info, manager);
            try appendSubproblemResult(
                lpsmc,
                id,
                item,
                variables,
                run_result.return_worlds,
                &result.completed,
            );
        } else {
            try result.completed.appendSlice(result.allocator, run_result.return_worlds);
        }
        if (!run_result.hasSuspensions()) continue;
        const k_used = result.current_k;
        recordSuspensionStats(&result.run_stats, k_used);
        const selection = (try selectSuspension(
            result.allocator,
            run_result.suspended,
            item.available_info,
            item.multiplier,
            k_used,
            ops,
            manager,
            result.random_state.random(),
        )) orelse continue;
        if (selection.used_sampling) {
            result.variance_stats.recordWeight(selection.new_multiplier);
            if (result.variance_stats.isHighVariance(LPSMCVarianceStats.DEFAULT_ESS_THRESHOLD)) {
                result.variance_stats.high_variance_warning = true;
            }
        }
        if (recorder) |lpsmc| {
            try recordSelectionState(lpsmc, id, selection, k_used, manager, &result.variance_stats);
        }
        result.current_k = nextAdaptiveK(
            result.policy,
            k_used,
            &result.variance_stats,
            selection.used_sampling,
            selection.sampled_probability,
        );
        try enqueueSelectionChildren(
            result.allocator,
            &result.residual,
            run_result.suspended,
            selection,
            item.iteration + 1,
            manager,
        );
    }
    finishRunStats(result);
}

pub fn continueRun(result: *RunResult, limits: Limits, ops: EvaluatorOps, manager: *Manager) !void {
    try drive(result, limits, ops, manager, null);
}

fn start(
    allocator: Allocator,
    value_allocator: Allocator,
    source: *RuntimeValue,
    evidence: ?*RuntimeValue,
    k: usize,
    policy: AdaptiveKPolicy,
    limits: Limits,
    ops: EvaluatorOps,
    manager: *Manager,
    random_state: RandomState,
) !RunResult {
    var result = RunResult{
        .limits = limits,
        .current_k = clampAdaptiveK(normalizeAdaptiveKPolicy(policy), k),
        .policy = normalizeAdaptiveKPolicy(policy),
        .random_state = random_state,
        .allocator = allocator,
        .value_allocator = value_allocator,
    };
    errdefer result.deinit();
    const guard = try evidenceGuard(value_allocator, evidence, ops, manager);
    if (!guard.isFalse()) try appendInitialWork(&result.residual, allocator, source, guard);
    return result;
}

pub fn run(
    lpsmc: *IncrementalLPSMC,
    result_allocator: Allocator,
    suspendible_thunk: *RuntimeValue,
    evidence_thunk: ?*RuntimeValue,
    k: usize,
    k_policy: AdaptiveKPolicy,
    limits: Limits,
    ops: EvaluatorOps,
    manager: *Manager,
) !RunResult {
    const key = CacheKey{
        .source = suspendible_thunk,
        .evidence = evidence_thunk,
        .k = k,
        .policy = k_policy,
        .limits = limits,
        .manager = manager,
        .ops = ops,
        .value_allocator = result_allocator,
    };
    if (lpsmc.cached_run) |*cached| {
        if (std.meta.eql(cached.key, key)) return cached.result.clone(result_allocator);
    }
    clearCaches(lpsmc);
    errdefer clearCaches(lpsmc);
    const estimate_prng = lpsmc.prng;
    lpsmc.prng.jump();
    var result = try start(
        lpsmc.allocator,
        result_allocator,
        suspendible_thunk,
        evidence_thunk,
        k,
        k_policy,
        limits,
        ops,
        manager,
        .{ .owned = estimate_prng },
    );
    errdefer result.deinit();
    try drive(&result, limits, ops, manager, lpsmc);
    lpsmc.last_iteration_count = result.processed;
    lpsmc.final_multiplier = result.last_multiplier;
    lpsmc.variance_stats = result.variance_stats;
    lpsmc.last_run_stats = result.run_stats;
    const copy = try result.clone(result_allocator);
    lpsmc.cached_run = .{ .key = key, .result = result };
    return copy;
}

fn appendWeightedReturnWorld(
    allocator: Allocator,
    output: *std.ArrayList(World),
    value: *RuntimeValue,
    guard: Bdd,
    available_info: Bdd,
    multiplier: f64,
    ops: EvaluatorOps,
    manager: *Manager,
) !void {
    const new_var = try manager.newVar(true);
    const new_guard = try manager.bddAnd(new_var, try manager.bddAnd(guard, available_info));
    try ops.setWeight(ops.wmc_params, manager.topVar(new_var), 1.0, multiplier);
    if (!new_guard.isFalse()) {
        try output.append(allocator, World{
            .value = value,
            .guard = new_guard,
        });
    }
}

fn handleConstructedRunWorld(
    allocator: Allocator,
    world: World,
    available_info: Bdd,
    multiplier: f64,
    iteration: u32,
    ops: EvaluatorOps,
    manager: *Manager,
    return_worlds: *std.ArrayList(World),
    suspended: *std.ArrayList(SuspendedComputation),
) !bool {
    if (world.value.data != .constructed) return false;

    const c = world.value.data.constructed;
    if (std.mem.eql(u8, c.constructor, "Suspend")) {
        if (c.args.len >= 1) {
            try suspended.append(allocator, SuspendedComputation.init(
                c.args[0],
                world.guard,
                multiplier,
                iteration,
            ));
        }
        return true;
    }

    if (std.mem.eql(u8, c.constructor, "FinallyTrue")) {
        const true_val = try RuntimeValue.initConstructed(allocator, "True", &[_]*RuntimeValue{});
        try appendWeightedReturnWorld(allocator, return_worlds, true_val, world.guard, available_info, multiplier, ops, manager);
        return true;
    }

    if (std.mem.eql(u8, c.constructor, "FinallyFalse")) {
        const false_val = try RuntimeValue.initConstructed(allocator, "False", &[_]*RuntimeValue{});
        try appendWeightedReturnWorld(allocator, return_worlds, false_val, world.guard, available_info, multiplier, ops, manager);
        return true;
    }

    return false;
}

pub fn runToSuspend(
    allocator: Allocator,
    thunk: *RuntimeValue,
    available_info: Bdd,
    multiplier: f64,
    iteration: u32,
    ops: EvaluatorOps,
    manager: *Manager,
) !RunToSuspendResult {
    const eval_result = try ops.evaluateThunk(allocator, thunk, available_info, ops.state);
    defer ops.freeWorldsSlice(allocator, eval_result.worlds);

    var return_worlds_list: std.ArrayList(World) = .empty;
    errdefer return_worlds_list.deinit(allocator);

    var suspended_list: std.ArrayList(SuspendedComputation) = .empty;
    errdefer suspended_list.deinit(allocator);

    for (eval_result.worlds) |world| {
        if (try handleConstructedRunWorld(allocator, world, available_info, multiplier, iteration, ops, manager, &return_worlds_list, &suspended_list)) {
            continue;
        }

        try appendWeightedReturnWorld(allocator, &return_worlds_list, world.value, world.guard, available_info, multiplier, ops, manager);
    }

    const return_worlds = try return_worlds_list.toOwnedSlice(allocator);
    errdefer allocator.free(return_worlds);
    return RunToSuspendResult{
        .return_worlds = return_worlds,
        .suspended = try suspended_list.toOwnedSlice(allocator),
        .validity_guard = eval_result.validity_guard,
    };
}

pub const SuspensionSelection = struct {
    selection_guard: Bdd,
    new_multiplier: f64,
    used_sampling: bool,
    top_k_bdd: Bdd,
    sampled_bdd: ?Bdd,
    sampled_probability: f64,
};

const MixResult = struct {
    mixed_bdd: Bdd,
    mult_increment: f64,
};

fn mixTopKAndSample(
    manager: *Manager,
    ops: EvaluatorOps,
    top_k_bdd: Bdd,
    sampled_bdd: Bdd,
    sampled_probability: f64,
) !MixResult {
    const mult_increment = 1.0 + (1.0 / sampled_probability);
    const topk_prob = 1.0 / mult_increment;
    const sampled_prob = 1.0 - topk_prob;

    const mix_var = try manager.newVar(true);
    try ops.setWeight(ops.wmc_params, manager.topVar(mix_var), sampled_prob, topk_prob);

    const mixed_bdd = try manager.ite(mix_var, top_k_bdd, sampled_bdd);

    return MixResult{
        .mixed_bdd = mixed_bdd,
        .mult_increment = mult_increment,
    };
}

pub fn selectSuspension(
    allocator: Allocator,
    suspensions: []const SuspendedComputation,
    available_info: Bdd,
    current_multiplier: f64,
    k: usize,
    ops: EvaluatorOps,
    manager: *Manager,
    random: std.Random,
) !?SuspensionSelection {
    if (suspensions.len == 0) return null;

    var combined_susp_guard = Bdd.FALSE;
    for (suspensions) |susp| {
        combined_susp_guard = try manager.bddOr(combined_susp_guard, susp.guard);
    }

    const new_available = try manager.bddAnd(available_info, combined_susp_guard);

    if (new_available.isFalse()) {
        return null;
    }

    const top_k_bdd = try bdd.topKPaths(manager, new_available, k, ops.wmc_params, allocator);
    const posterior_guard = try manager.bddAnd(new_available, manager.bddNot(top_k_bdd));

    var new_multiplier = current_multiplier;
    var combined_guard = top_k_bdd;
    var used_sampling = false;
    var sampled_bdd: ?Bdd = null;
    var sampled_probability: f64 = 0.0;

    if (!posterior_guard.isFalse()) {
        const posterior_mass = bdd.wmc(manager, posterior_guard, ops.wmc_params);
        if (posterior_mass > 0.0) {
            const sampled = try bdd.weightedSample(manager, posterior_guard, ops.wmc_params, random);

            if (!sampled.sample.isFalse() and sampled.probability > 0.0) {
                const conditional_prob_raw = sampled.probability / posterior_mass;
                const conditional_prob = if (conditional_prob_raw > 1.0) 1.0 else conditional_prob_raw;
                if (conditional_prob > 0.0) {
                    const sampled_guard = try manager.bddAnd(posterior_guard, sampled.sample);
                    sampled_bdd = sampled_guard;
                    sampled_probability = conditional_prob;

                    const mix_result = try mixTopKAndSample(manager, ops, top_k_bdd, sampled_guard, conditional_prob);
                    new_multiplier *= mix_result.mult_increment;
                    combined_guard = mix_result.mixed_bdd;
                    used_sampling = true;
                }
            }
        }
    }

    const selection_guard = try manager.bddAnd(available_info, combined_guard);
    if (selection_guard.isFalse()) return null;

    return SuspensionSelection{
        .selection_guard = selection_guard,
        .new_multiplier = new_multiplier,
        .used_sampling = used_sampling,
        .top_k_bdd = top_k_bdd,
        .sampled_bdd = sampled_bdd,
        .sampled_probability = sampled_probability,
    };
}

pub fn subproblemMonteCarloImpl(
    allocator: Allocator,
    suspendible_thunk: *RuntimeValue,
    evidence_thunk: ?*RuntimeValue,
    k: usize,
    k_policy: AdaptiveKPolicy,
    limits: Limits,
    ops: EvaluatorOps,
    manager: *Manager,
    external_rng: ?std.Random,
) !RunResult {
    var result = try start(
        allocator,
        allocator,
        suspendible_thunk,
        evidence_thunk,
        k,
        k_policy,
        limits,
        ops,
        manager,
        if (external_rng) |random| .{ .borrowed = random } else .{ .owned = std.Random.DefaultPrng.init(random_seed.systemSeed()) },
    );
    errdefer result.deinit();
    try drive(&result, limits, ops, manager, null);
    return result;
}

fn runMixedToSuspend(allocator: Allocator) !void {
    var fixture = try RunFixture.init(.mixed);
    defer fixture.deinit();
    const result = try runToSuspend(
        allocator,
        fixture.nodes[0],
        Bdd.TRUE,
        1.0,
        0,
        fixture.ops(),
        &fixture.manager,
    );
    defer allocator.free(result.return_worlds);
    defer allocator.free(result.suspended);
    try std.testing.expectEqual(1, result.return_worlds.len);
    try std.testing.expectEqual(1, result.suspended.len);
}

const RunFixture = struct {
    arena: std.heap.ArenaAllocator,
    manager: Manager,
    weights: WmcParams,
    nodes: [7]*RuntimeValue,
    suspensions: [6]*RuntimeValue,
    bits: [5]Bdd,
    mode: Mode,
    calls: usize = 0,
    trace: [128]u8 = undefined,

    const Mode = enum { branching, mixed, sampling };

    fn init(mode: Mode) !RunFixture {
        const allocator = std.testing.allocator;
        var arena = std.heap.ArenaAllocator.init(allocator);
        errdefer arena.deinit();
        var manager = try Manager.init(allocator);
        errdefer manager.deinit();
        var weights = WmcParams.init(allocator);
        errdefer weights.deinit();
        var bits: [5]Bdd = undefined;
        for (&bits) |*bit| {
            bit.* = try manager.newVar(true);
            try weights.setWeight(manager.topVar(bit.*), 0.5, 0.5);
        }
        var nodes: [7]*RuntimeValue = undefined;
        for (&nodes, 0..) |*node, id| node.* = try RuntimeValue.initNative(arena.allocator(), .{ .int = @intCast(id) });
        var suspensions: [6]*RuntimeValue = undefined;
        for (&suspensions, 1..) |*suspension, id| {
            const args = try arena.allocator().dupe(*RuntimeValue, &.{nodes[id]});
            suspension.* = try RuntimeValue.initConstructed(arena.allocator(), "Suspend", args);
        }
        return .{ .arena = arena, .manager = manager, .weights = weights, .nodes = nodes, .suspensions = suspensions, .bits = bits, .mode = mode };
    }

    fn deinit(self: *RunFixture) void {
        self.weights.deinit();
        self.manager.deinit();
        self.arena.deinit();
    }

    fn ops(self: *RunFixture) EvaluatorOps {
        return .{ .evaluateThunk = evaluate, .freeWorldsSlice = free, .setWeight = setWeightForTests, .state = self, .wmc_params = &self.weights };
    }

    fn free(allocator: Allocator, worlds: []World) void {
        allocator.free(worlds);
    }

    fn evaluate(
        allocator: Allocator,
        value: *RuntimeValue,
        _: Bdd,
        state: *anyopaque,
    ) !WorldsResult {
        const self: *RunFixture = @ptrCast(@alignCast(state));
        std.debug.assert(self.calls < self.trace.len);
        self.trace[self.calls] = if (value.data == .native) @intCast(value.data.native.int) else 7;
        self.calls += 1;
        var worlds: [3]World = undefined;
        var count: usize = 1;
        if (value.data == .constructed) {
            worlds[0] = .{ .value = value, .guard = Bdd.TRUE };
        } else {
            const id: usize = @intCast(value.data.native.int);
            if (id == 0) {
                worlds[0] = .{ .value = if (self.mode == .mixed) self.nodes[3] else self.suspensions[0], .guard = self.manager.bddNot(self.bits[0]) };
                worlds[1] = .{ .value = self.suspensions[1], .guard = self.bits[0] };
                count = 2;
                if (self.mode == .sampling) {
                    worlds[1].guard = try self.manager.bddAnd(
                        self.bits[0],
                        self.manager.bddNot(self.bits[1]),
                    );
                    const prefix = try self.manager.bddAnd(self.bits[0], self.bits[1]);
                    worlds[2] = .{ .value = self.suspensions[2], .guard = try self.manager.bddAnd(
                        prefix,
                        self.manager.bddNot(self.bits[2]),
                    ) };
                    count = 3;
                }
            } else if (id < 3) {
                const bit = self.bits[if (self.mode == .sampling) id + 2 else id];
                worlds[0] = .{ .value = self.suspensions[id * 2], .guard = self.manager.bddNot(bit) };
                worlds[1] = .{ .value = self.suspensions[id * 2 + 1], .guard = bit };
                count = 2;
            } else {
                worlds[0] = .{ .value = value, .guard = Bdd.TRUE };
            }
        }
        return .{ .worlds = try allocator.dupe(
            World,
            worlds[0..count],
        ), .validity_guard = Bdd.TRUE };
    }

    fn totals(self: *RunFixture, result: *const RunResult) [4]f64 {
        var values: [4]f64 = @splat(0);
        for (result.completed.items) |world| {
            const id: usize = @intCast(world.value.data.native.int - 3);
            values[id] += bdd.wmc(&self.manager, world.guard, &self.weights);
        }
        return values;
    }

    fn exact(mode: Mode) [4]f64 {
        var values: [4]f64 = @splat(0);
        for (0..32) |assignment| {
            const a = assignment & 1 != 0;
            const b = assignment & 2 != 0;
            const c = assignment & 4 != 0;
            const d = assignment & 8 != 0;
            const e = assignment & 16 != 0;
            const leaf: usize = switch (mode) {
                .branching => if (!a) (if (b) 4 else 3) else (if (c) 6 else 5),
                .mixed => if (!a) 3 else (if (c) 6 else 5),
                .sampling => if (!a) (if (d) 4 else 3) else if (!b) (if (e) 6 else 5) else if (!c) 3 else continue,
            };
            values[leaf - 3] += 1.0 / 32.0;
        }
        return values;
    }
};

fn cloneRunResultWithFailures(allocator: Allocator, source: *const RunResult) !void {
    var copy = try source.clone(allocator);
    defer copy.deinit();
    try std.testing.expectEqualDeep(source.report(), copy.report());
}
