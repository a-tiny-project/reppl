const std = @import("std");
const pluck = @import("../root.zig");

const config = @import("config.zig");
const stats = @import("stats.zig");
const callstack = @import("callstack.zig");

const time = pluck.time;
const Allocator = std.mem.Allocator;

const pexpr = pluck.pexpr;
const PExpr = pexpr.PExpr;
const Definitions = pexpr.Definitions;
const Symbol = pexpr.Symbol;

const runtime = pluck.runtime;
const RuntimeValue = runtime.RuntimeValue;

const bdd = pluck.bdd;
const Bdd = bdd.Bdd;
const Manager = bdd.Manager;
const WmcParams = bdd.WmcParams;

const weight_dd = pluck.weight_dd;
const WeightDD = weight_dd.WeightDD;
const Weight = weight_dd.Weight;
const GuardedWeight = weight_dd.GuardedWeight;

const thunk_registry = pluck.thunk_registry;
const ThunkRegistry = thunk_registry.ThunkRegistry;

const LazyKCConfig = config.LazyKCConfig;
const LazyKCStats = stats.LazyKCStats;
const StateCallstackKey = callstack.CallstackKey;
const StateCallstackHashContext = callstack.CallstackHashContext;

pub const LazyKCState = struct {
    allocator: Allocator,

    manager: *Manager,

    wmc_params: WmcParams,

    weight_dd: WeightDD,

    weight_dd_root: Weight,

    weight_dd_one: Weight,

    deferred_weights: std.ArrayListUnmanaged(DeferredWeight),

    cfg: LazyKCConfig,

    stats: LazyKCStats,

    callstack: std.ArrayList(i32),

    var_of_callstack: std.HashMapUnmanaged(StateCallstackKey, Bdd, StateCallstackHashContext, 80),

    sorted_callstacks: std.ArrayList(StateCallstackKey),

    depth: u32,

    definitions: *const Definitions,

    current_def_name: ?Symbol,

    stacktrace_buf: std.ArrayList(*PExpr),

    query: ?*PExpr,

    next_thunk_id: u32,

    start_time: i128,

    registry: ?*ThunkRegistry,

    sampled_flips: std.HashMapUnmanaged(StateCallstackKey, bool, StateCallstackHashContext, 80),

    prng: std.Random.DefaultPrng,

    def_thunks: std.StringHashMapUnmanaged(*RuntimeValue),

    pub const DeferredWeight = struct {
        guards: []GuardedWeight,
    };

    pub const CallstackKey: type = callstack.CallstackKey;
    pub const CallstackHashContext: type = callstack.CallstackHashContext;
};

pub fn init(
    allocator: Allocator,
    manager: *Manager,
    definitions: *const Definitions,
    cfg: LazyKCConfig,
) LazyKCState {
    return initChecked(allocator, manager, definitions, cfg) catch
        @panic("LazyKCState.init: out of memory");
}

pub fn initChecked(
    allocator: Allocator,
    manager: *Manager,
    definitions: *const Definitions,
    cfg: LazyKCConfig,
) !LazyKCState {
    const wmc_params = if (cfg.dual)
        WmcParams.initDual(allocator, cfg.vector_size)
    else
        WmcParams.init(allocator);

    var weight_dd_state = WeightDD.init(allocator, manager) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.NaNWeight, error.NonFiniteWeight => unreachable,
    };
    const weight_one = weight_dd_state.leaf(1.0) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.NaNWeight, error.NonFiniteWeight => unreachable,
    };

    const now = time.nanoTimestamp();
    return LazyKCState{
        .allocator = allocator,
        .manager = manager,
        .wmc_params = wmc_params,
        .weight_dd = weight_dd_state,
        .weight_dd_root = weight_one,
        .weight_dd_one = weight_one,
        .deferred_weights = .empty,
        .cfg = cfg,
        .stats = LazyKCStats{},
        .callstack = .empty,
        .var_of_callstack = .empty,
        .sorted_callstacks = .empty,
        .depth = 0,
        .definitions = definitions,
        .current_def_name = null,
        .stacktrace_buf = .empty,
        .query = null,
        .next_thunk_id = 0,
        .start_time = now,
        .registry = null,
        .sampled_flips = .{},
        .prng = std.Random.DefaultPrng.init(@intCast(@max(0, now))),
        .def_thunks = .{},
    };
}

pub fn deinit(state: *LazyKCState) void {
    state.callstack.deinit(state.allocator);
    var iter = state.var_of_callstack.iterator();
    while (iter.next()) |entry| {
        state.allocator.free(entry.key_ptr.callstack);
    }
    state.var_of_callstack.deinit(state.allocator);
    for (state.sorted_callstacks.items) |key| {
        state.allocator.free(key.callstack);
    }
    state.sorted_callstacks.deinit(state.allocator);
    clearSampledFlips(state);
    state.sampled_flips.deinit(state.allocator);
    state.stacktrace_buf.deinit(state.allocator);
    state.wmc_params.deinit();
    for (state.deferred_weights.items) |deferred| {
        state.allocator.free(deferred.guards);
    }
    state.deferred_weights.deinit(state.allocator);
    state.weight_dd.deinit();
    state.def_thunks.deinit(state.allocator);
}

pub fn clearSampledFlips(state: *LazyKCState) void {
    var sampled_iter = state.sampled_flips.iterator();
    while (sampled_iter.next()) |entry| {
        state.allocator.free(entry.key_ptr.callstack);
    }
    state.sampled_flips.clearRetainingCapacity();
}

pub fn startTimeLimit(state: *LazyKCState) void {
    state.start_time = time.nanoTimestamp();
    if (state.cfg.time_limit) |limit| {
        state.manager.limits.startTimeLimit(limit);
    }
    if (state.cfg.ite_limit) |limit| {
        state.manager.startIteLimit(limit);
    }
}

pub fn stopTimeLimit(state: *LazyKCState) void {
    state.manager.limits.stopTimeLimit();
    state.manager.stopIteLimit();
    const elapsed = time.nanoTimestamp() - state.start_time;
    state.stats.time_ns = @intCast(@max(0, elapsed));
}

pub fn checkLimits(state: *LazyKCState) bool {
    if (state.stats.limit_reason != null) return true;

    if (state.manager.iteLimitExceeded()) {
        state.stats.limit_reason = .ite_limit;
        return true;
    }

    if (state.cfg.max_depth) |max| {
        if (state.depth > max and !state.cfg.sample_after_max_depth) {
            state.stats.limit_reason = .max_depth;
            return true;
        }
    }

    if (state.manager.limits.checkTimeLimit()) {
        state.stats.limit_reason = .time_limit;
        return true;
    }

    if (state.manager.limits.checkIteLimit(state.manager.num_recursive_calls)) {
        state.stats.limit_reason = .ite_limit;
        return true;
    }

    return false;
}

pub fn recordBddSample(state: *LazyKCState) void {
    if (@as(usize, state.stats.bdd_samples_len) >= LazyKCStats.MaxBddSamples) return;
    const idx: usize = @intCast(state.stats.bdd_samples_len);
    state.stats.bdd_samples_forward_calls[idx] = state.stats.num_forward_calls;
    state.stats.bdd_samples_vars[idx] = @intCast(state.manager.var_order.items.len);
    state.stats.bdd_samples_nodes[idx] = @intCast(state.manager.nodes.items.len);
    state.stats.bdd_samples_len += 1;
}

pub fn maybeSampleBdd(state: *LazyKCState) void {
    const calls = state.stats.num_forward_calls;
    if (calls == 0) return;
    if (!std.math.isPowerOfTwo(calls)) return;
    recordBddSample(state);
}

pub fn recordFinalBddSample(state: *LazyKCState) void {
    const calls = state.stats.num_forward_calls;
    if (calls == 0) return;
    if (state.stats.bdd_samples_len > 0) {
        const last_idx: usize = @intCast(state.stats.bdd_samples_len - 1);
        if (state.stats.bdd_samples_forward_calls[last_idx] == calls) return;
    }
    recordBddSample(state);
}

pub fn recordManagerStats(state: *LazyKCState) void {
    if (state.stats.limit_reason == null and state.manager.iteLimitExceeded()) {
        state.stats.limit_reason = .ite_limit;
    }
    if (state.stats.limit_reason == null and state.manager.timeLimitExceeded()) {
        state.stats.limit_reason = .time_limit;
    }
    state.stats.num_recursive_calls = state.manager.num_recursive_calls;
    state.stats.ite_cache_hits = state.manager.ite_cache_hits;
    state.stats.ite_cache_misses = state.manager.ite_cache_misses;
    state.stats.unique_table_grows = state.manager.unique_table_grows;
    state.stats.ite_cache_grows = state.manager.ite_cache_grows;
    state.stats.variable_count = state.manager.var_order.items.len;
    state.stats.node_count = state.manager.nodes.items.len;
}

pub fn currentAddress(state: *LazyKCState, p: f64) !Bdd {
    return currentAddressForCallstack(state, state.callstack.items, p);
}

pub fn currentAddressForCallstack(state: *LazyKCState, callstack_items: []const i32, p: f64) !Bdd {
    const key = StateCallstackKey{
        .callstack = callstack_items,
        .prob = p,
    };

    if (state.var_of_callstack.get(key)) |existing| {
        return existing;
    }

    const addr = if (state.cfg.use_strict_order) blk: {
        const pos = findInsertPosition(state, key);
        const new_var = try state.manager.newVarAtPosition(@intCast(pos), true);
        if (state.manager.iteLimitExceeded()) break :blk Bdd.FALSE;

        const callstack_copy = try state.allocator.dupe(i32, callstack_items);
        const new_key = StateCallstackKey{ .callstack = callstack_copy, .prob = p };
        try state.sorted_callstacks.insert(state.allocator, pos, new_key);

        break :blk new_var;
    } else blk: {
        break :blk try state.manager.newVar(true);
    };

    if (state.manager.iteLimitExceeded()) return Bdd.FALSE;

    const callstack_copy = try state.allocator.dupe(i32, callstack_items);
    try state.var_of_callstack.put(
        state.allocator,
        StateCallstackKey{ .callstack = callstack_copy, .prob = p },
        addr,
    );

    try state.wmc_params.setWeight(state.manager.topVar(addr), 1.0 - p, p);

    return addr;
}

pub fn findInsertPosition(state: *const LazyKCState, key: StateCallstackKey) usize {
    const items = state.sorted_callstacks.items;

    var left: usize = 0;
    var right: usize = items.len;

    while (left < right) {
        const mid = left + (right - left) / 2;
        const cmp = callstack.compareCallstacks(items[mid].callstack, key.callstack);
        if (state.cfg.use_reverse_order) {
            if (cmp == .gt) {
                left = mid + 1;
            } else {
                right = mid;
            }
        } else {
            if (cmp == .lt) {
                left = mid + 1;
            } else {
                right = mid;
            }
        }
    }

    return left;
}

pub fn pushCallstack(state: *LazyKCState, index: i32) !void {
    try state.callstack.append(state.allocator, index);
}

pub fn popCallstack(state: *LazyKCState) void {
    _ = state.callstack.pop();
}
