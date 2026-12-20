const std = @import("std");
const time = @import("time.zig");
const Allocator = std.mem.Allocator;

const pexpr = @import("pexpr.zig");
const PExpr = pexpr.PExpr;
const Symbol = pexpr.Symbol;
const Definitions = pexpr.Definitions;

const runtime = @import("runtime.zig");
const Env = runtime.Env;
const RuntimeValue = runtime.RuntimeValue;
const Closure = runtime.Closure;
const LazyKCThunk = runtime.LazyKCThunk;
const LazyKCThunkUnion = runtime.LazyKCThunkUnion;
const GuardedWorld = runtime.GuardedWorld;
const GuardedWorlds = runtime.GuardedWorlds;

const bdd = @import("bdd/root.zig");
const Bdd = bdd.Bdd;
const Manager = bdd.Manager;
const WmcParams = bdd.WmcParams;
const VarLabel = bdd.VarLabel;

const weight_dd = @import("weight.zig");
const GuardedWeight = weight_dd.GuardedWeight;

const wmc_module = @import("wmc/root.zig");
const thunk_registry = @import("registry.zig");
const lpsmc_module = @import("lpsmc.zig");
const int_dist_module = @import("dist.zig");
const state_module = @import("state/root.zig");
const monad_ops = @import("monad.zig");

pub const Callstack = []const i32;

pub const World = GuardedWorld;

pub const WorldsResult = GuardedWorlds;

pub const CompileError = monad_ops.CompileError;

pub const RuntimeValueContext = runtime.RuntimeValueContext;
pub const NestedWorld = runtime.NestedWorld;

pub const WeightedResult = wmc_module.WeightedResult;
const DeferredWmcCaches = wmc_module.DeferredCaches;
pub const computeWmcParallel = wmc_module.computeWmcParallel;
pub const computeWmcSequential = wmc_module.computeWmcSequential;

pub const ThunkId = thunk_registry.ThunkId;
pub const ThunkIdContext = thunk_registry.ThunkIdContext;
pub const ThunkRegistry = thunk_registry.ThunkRegistry;
pub const ThunkIdSet = thunk_registry.ThunkIdSet;
pub const ThunkDependencies = thunk_registry.ThunkDependencies;

pub const VarLabelSet = bdd.VarLabelSet;

pub const PathChoice = lpsmc_module.PathChoice;
pub const SubproblemCache = lpsmc_module.SubproblemCache;
pub const LPSMCVarianceStats = lpsmc_module.LPSMCVarianceStats;
pub const AdaptiveKPolicy = lpsmc_module.AdaptiveKPolicy;
pub const LpsmcRunStats = lpsmc_module.LpsmcRunStats;
pub const EvaluatorOps = lpsmc_module.EvaluatorOps;
pub const IncrementalLPSMC = lpsmc_module.IncrementalLPSMC;

pub const IntDistWithGuard = int_dist_module.IntDistWithGuard;
pub const CombinedIntDist = int_dist_module.CombinedIntDist;
pub const combineIntDists = int_dist_module.combineIntDists;
pub const intDistAtInt = int_dist_module.intDistAtInt;
pub const enumerateIntDist = int_dist_module.enumerateIntDist;
pub const processIntDistWorlds = int_dist_module.processIntDistWorlds;

pub const LazyKCConfig = state_module.LazyKCConfig;
pub const LimitReason = state_module.LimitReason;
pub const LazyKCStats = state_module.LazyKCStats;
pub const LazyKCState = state_module.LazyKCState;
pub const compareCallstacks = state_module.compareCallstacks;
pub const FallbackMode = state_module.FallbackMode;
pub const InferenceMode = state_module.InferenceMode;

pub const programErrorWorlds = monad_ops.programErrorWorlds;
pub const inferenceErrorWorlds = monad_ops.inferenceErrorWorlds;
pub const falsePathConditionWorlds = monad_ops.falsePathConditionWorlds;
pub const freeWorldsSlice = monad_ops.freeWorldsSlice;
pub const pureMonad = monad_ops.pureMonad;
pub const ifThenElseMonad = monad_ops.ifThenElseMonad;
pub const conditionWorlds = monad_ops.conditionWorlds;
pub const bindMonad = monad_ops.bindMonad;
pub const joinMonad = monad_ops.joinMonad;

const DeferredWmcError = error{
    OutOfMemory,
    NodeLimitExceeded,
};

fn wmcForState(state: *LazyKCState, guard: Bdd) DeferredWmcError!f64 {
    return wmcWithDeferred(state, guard, state.allocator);
}

fn wmcWithDeferred(state: *LazyKCState, guard: Bdd, allocator: Allocator) DeferredWmcError!f64 {
    var caches = DeferredWmcCaches.init(allocator);
    defer caches.deinit();
    return wmcWithDeferredCached(state, guard, &caches);
}

fn wmcWithDeferredCached(state: *LazyKCState, guard: Bdd, caches: *DeferredWmcCaches) DeferredWmcError!f64 {
    if (state.deferred_weights.items.len == 0) {
        return weight_dd.wmcWeightedWithCache(
            &state.weight_dd,
            guard,
            state.weight_dd_root,
            &state.wmc_params,
            &caches.weighted,
        );
    }

    return wmcWithDeferredInner(state, guard, 0, &caches.deferred, &caches.weighted);
}

fn wmcWithDeferredInner(
    state: *LazyKCState,
    guard: Bdd,
    index: usize,
    deferred_cache: *std.AutoHashMap(u64, f64),
    weighted_cache: *std.AutoHashMap(u64, f64),
) DeferredWmcError!f64 {
    if (guard.isFalse()) return 0.0;
    if (index >= state.deferred_weights.items.len) {
        return weight_dd.wmcWeightedWithCache(
            &state.weight_dd,
            guard,
            state.weight_dd_root,
            &state.wmc_params,
            weighted_cache,
        );
    }

    const cache_key: u64 = (@as(u64, @intCast(index)) << 32) | @as(u64, guard.toRaw());
    if (deferred_cache.get(cache_key)) |cached| {
        return cached;
    }

    const deferred = state.deferred_weights.items[index];
    const limit = state.cfg.weight_dd_max_nodes;
    if (limit != 0 and deferred.guards.len > limit) {
        return error.NodeLimitExceeded;
    }

    var total: f64 = 0.0;
    for (deferred.guards) |entry| {
        if (entry.weight == 0.0) continue;
        if (entry.guard.isFalse()) continue;

        const combined = state.manager.bddAnd(guard, entry.guard) catch return error.OutOfMemory;
        if (combined.isFalse()) continue;
        const sub = try wmcWithDeferredInner(state, combined, index + 1, deferred_cache, weighted_cache);
        total += entry.weight * sub;
    }

    deferred_cache.put(cache_key, total) catch {};
    return total;
}

fn evaluateThunkOp(
    allocator: Allocator,
    val: *RuntimeValue,
    path_condition: Bdd,
    state_ptr: *anyopaque,
) anyerror!lpsmc_module.WorldsResult {
    const state: *LazyKCState = @ptrCast(@alignCast(state_ptr));
    return evaluateThunk(allocator, val, path_condition, state);
}

fn freeWorldsSliceOp(allocator: Allocator, worlds: []World) void {
    freeWorldsSlice(allocator, worlds);
}

fn setWeightOp(wmc_params: *WmcParams, variable: VarLabel, low: f64, high: f64) Allocator.Error!void {
    return wmc_params.setWeight(variable, low, high);
}

pub fn createEvaluatorOps(state: *LazyKCState) EvaluatorOps {
    return EvaluatorOps{
        .evaluateThunk = evaluateThunkOp,
        .freeWorldsSlice = freeWorldsSliceOp,
        .setWeight = setWeightOp,
        .state = state,
        .wmc_params = &state.wmc_params,
    };
}

pub fn subproblemMonteCarloImpl(
    allocator: Allocator,
    suspendible_thunk: *RuntimeValue,
    evidence_thunk: ?*RuntimeValue,
    k: usize,
    k_policy: AdaptiveKPolicy,
    limits: lpsmc_module.Limits,
    state: *LazyKCState,
    manager: *Manager,
    external_rng: ?std.Random,
) !lpsmc_module.RunResult {
    const ops = createEvaluatorOps(state);
    var result = try lpsmc_module.subproblemMonteCarloImpl(
        allocator,
        suspendible_thunk,
        evidence_thunk,
        k,
        k_policy,
        limits,
        ops,
        manager,
        external_rng,
    );
    errdefer result.deinit();
    if (result.isComplete()) {
        const worlds = try inferFullDistribution(allocator, result.completed.items, state);
        result.completed.deinit(allocator);
        result.completed = .fromOwnedSlice(worlds);
    }
    return result;
}

pub fn tracedCompileInner(
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
    strict_order_index: i32,
) CompileError!WorldsResult {
    if (path_condition.isFalse()) {
        return falsePathConditionWorlds(state);
    }

    if (state_module.checkLimits(state)) {
        return inferenceErrorWorlds(state);
    }

    state.depth += 1;
    defer state.depth -= 1;

    try state_module.pushCallstack(state, strict_order_index);
    defer state_module.popCallstack(state);

    if (state.cfg.stacktrace) {
        try state.stacktrace_buf.append(state.allocator, expr);
    }
    defer {
        if (state.cfg.stacktrace and state.stacktrace_buf.items.len > 0) {
            _ = state.stacktrace_buf.pop();
        }
    }

    const result = try compileInner(expr, env, path_condition, state);

    state.stats.num_forward_calls += 1;
    state_module.maybeSampleBdd(state);

    if (state_module.checkLimits(state)) {
        return inferenceErrorWorlds(state);
    }

    return result;
}

pub fn compileInner(
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    const allocator = state.allocator;

    return switch (expr.head) {
        .app => compileApp(expr, env, path_condition, state),
        .abs => compileAbs(allocator, expr, env, path_condition, state),
        .var_ref => |v| compileVar(allocator, v.name, env, path_condition, state),
        .defined => |d| compileDefined(d.name, env, path_condition, state),
        .construct => |c| compileConstruct(allocator, c.constructor, expr.args, env, path_condition, state),
        .case_of => compileCaseOf(expr, env, path_condition, state),
        .y_combinator => compileY(allocator, expr, env, path_condition, state),
        .flip => compileFlip(allocator, expr, env, path_condition, state),
        .factor => compileFactor(allocator, expr, env, path_condition, state),
        .const_native => |n| compileConstNative(allocator, n, state),
        .native_eq => compileNativeEq(allocator, expr, env, path_condition, state),
        .get_args => compileGetArgs(allocator, expr, env, path_condition, state),
        .get_constructor => compileGetConstructor(allocator, expr, env, path_condition, state),
        .f_div => compileFloatBinop(allocator, .div, expr, env, path_condition, state),
        .f_mul => compileFloatBinop(allocator, .mul, expr, env, path_condition, state),
        .f_add => compileFloatBinop(allocator, .add, expr, env, path_condition, state),
        .f_sub => compileFloatBinop(allocator, .sub, expr, env, path_condition, state),
        .print_op => tracedCompileInner(expr.args[0], env, path_condition, state, 0),
        .error_op => error.PluckError,
        .pbool => compilePBool(allocator, expr, env, path_condition, state),
        .mk_int => compileMkInt(allocator, expr, state),
        .mk_int_weighted => compileMkIntWeighted(allocator, expr, env, path_condition, state),
        .int_dist_eq => compileIntDistEq(allocator, expr, env, path_condition, state),
        .get_config => compileGetConfig(allocator, state),
        .type_def => error.InvalidExpression,
    };
}

const CompileAppContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        f: *RuntimeValue,
        inner_pc: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) !WorldsResult {
        const thunk = ctx.thunk;
        const orig_env = ctx.env;
        _ = orig_env;

        switch (f.data) {
            .closure => |closure| {
                const thunk_val = try RuntimeValue.initLazyKCThunk(alloc, thunk);
                const new_env = try closure.env.extend(alloc, closure.name, thunk_val);
                return switch (closure.expr) {
                    .pexpr => |body| tracedCompileInner(body, new_env, inner_pc, s, 2),
                    .thunk => error.NotImplemented,
                };
            },
            else => return programErrorWorlds(s),
        }
    }
};

fn compileApp(
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    const allocator = state.allocator;

    const arg_thunk = try makeThunk(allocator, expr.args[1], env, 1, state);

    const func_result = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    return bindMonad(
        allocator,
        func_result,
        path_condition,
        state,
        CompileAppContinuation,
        .{ .thunk = arg_thunk, .env = env },
    );
}

fn compileAbs(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    _ = path_condition;

    const var_name = expr.head.abs.var_name;
    const closure = try Closure.init(allocator, expr.args[0], env, var_name);
    const val = try RuntimeValue.initClosure(allocator, closure);
    return pureMonad(allocator, val, state);
}

fn compileVar(
    allocator: Allocator,
    name: Symbol,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const v = env.get(name) orelse return programErrorWorlds(state);

    if (v.isThunk()) {
        return evaluateThunk(allocator, v, path_condition, state);
    }

    return pureMonad(allocator, v, state);
}

fn compileDefined(
    name: Symbol,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const allocator = state.allocator;

    if (env.get(name)) |v| {
        if (v.isThunk()) {
            return evaluateThunk(allocator, v, path_condition, state);
        }
        return pureMonad(allocator, v, state);
    }

    const def_expr = state.definitions.lookup(name) orelse return programErrorWorlds(state);

    const saved_def = state.current_def_name;
    state.current_def_name = name;
    defer state.current_def_name = saved_def;

    if (state.def_thunks.get(name)) |thunk_val| {
        return evaluateThunk(allocator, thunk_val, path_condition, state);
    }

    var strict_index: i32 = 0;
    if (state.cfg.definition_order) |order| {
        if (order.getIndex(name)) |idx| {
            strict_index = idx;
        }
    }
    const thunk = try makeThunk(allocator, def_expr, Env.empty, strict_index, state);
    const thunk_val = try RuntimeValue.initLazyKCThunk(allocator, thunk);
    try state.def_thunks.put(allocator, name, thunk_val);

    return evaluateThunk(allocator, thunk_val, path_condition, state);
}

fn compileConstruct(
    allocator: Allocator,
    constructor: Symbol,
    args: []const *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    _ = path_condition;

    const thunked_args = try allocator.alloc(*RuntimeValue, args.len);
    for (args, 0..) |arg, i| {
        const thunk = try makeThunk(allocator, arg, env, @intCast(i + 1), state);
        thunked_args[i] = try RuntimeValue.initLazyKCThunk(allocator, thunk);
    }

    const val = try RuntimeValue.initConstructed(allocator, constructor, thunked_args);
    return pureMonad(allocator, val, state);
}

const CaseGuardMatchKind = enum {
    constructor,
    wildcard,
    capture,
};

fn isWildcardCaseGuard(guard: pexpr.CaseOfGuard) bool {
    return guard.args.len == 0 and std.mem.eql(u8, guard.constructor, "_");
}

fn isCaptureCaseGuard(guard: pexpr.CaseOfGuard) bool {
    return guard.args.len == 0 and guard.constructor.len > 0 and !std.ascii.isUpper(guard.constructor[0]) and !std.mem.eql(u8, guard.constructor, "_");
}

const CompileCaseContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        scrutinee: *RuntimeValue,
        inner_pc: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) !WorldsResult {
        const e = ctx.expr;
        const branches_inner = ctx.branches;
        const orig_env = ctx.env;
        const constructed = if (scrutinee.data == .constructed)
            scrutinee.data.constructed
        else
            null;

        var branch_idx: ?usize = null;
        var match_kind: CaseGuardMatchKind = .constructor;
        for (branches_inner, 0..) |guard, i| {
            if (constructed) |c| {
                if (std.mem.eql(u8, guard.constructor, c.constructor)) {
                    branch_idx = i;
                    match_kind = .constructor;
                    break;
                }
            }
            if (isWildcardCaseGuard(guard)) {
                branch_idx = i;
                match_kind = .wildcard;
                break;
            }
            if (isCaptureCaseGuard(guard)) {
                branch_idx = i;
                match_kind = .capture;
                break;
            }
        }

        if (branch_idx == null) {
            return programErrorWorlds(s);
        }

        const idx = branch_idx.?;
        const guard = branches_inner[idx];
        const case_expr = e.args[idx + 1];

        var new_env = orig_env;
        switch (match_kind) {
            .constructor => {
                const c = constructed orelse return programErrorWorlds(s);
                if (guard.args.len != c.args.len) {
                    return programErrorWorlds(s);
                }
                for (guard.args, c.args) |name, arg| {
                    new_env = try new_env.extend(alloc, name, arg);
                }
            },
            .wildcard => {},
            .capture => {
                new_env = try new_env.extend(alloc, guard.constructor, scrutinee);
            },
        }

        return tracedCompileInner(case_expr, new_env, inner_pc, s, @intCast(idx + 1));
    }
};

fn compileCaseOf(
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const allocator = state.allocator;
    const branches = expr.head.case_of.branches;

    const scrutinee_result = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    return bindMonad(
        allocator,
        scrutinee_result,
        path_condition,
        state,
        CompileCaseContinuation,
        .{ .expr = expr, .branches = branches, .env = env },
    );
}

fn compileY(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    _ = path_condition;

    const rec_lambda = expr.args[0];
    if (rec_lambda.head != .abs) return programErrorWorlds(state);

    const arg_lambda = rec_lambda.args[0];
    if (arg_lambda.head != .abs) return programErrorWorlds(state);

    const rec_name = rec_lambda.head.abs.var_name;
    const arg_name = arg_lambda.head.abs.var_name;
    const body = arg_lambda.args[0];

    const closure = try Closure.makeSelfLoop(allocator, body, env, rec_name, arg_name);
    const val = try RuntimeValue.initClosure(allocator, closure);
    return pureMonad(allocator, val, state);
}

fn sampleFlipForCallstack(
    allocator: Allocator,
    callstack: []const i32,
    p: f64,
    state: *LazyKCState,
) CompileError!bool {
    const lookup_key = LazyKCState.CallstackKey{
        .callstack = callstack,
        .prob = p,
    };
    if (state.sampled_flips.get(lookup_key)) |sampled_true| {
        return sampled_true;
    }

    const random = state.prng.random();
    const sampled_true = random.float(f64) < p;
    const callstack_copy = try allocator.dupe(i32, callstack);
    const store_key = LazyKCState.CallstackKey{
        .callstack = callstack_copy,
        .prob = p,
    };
    state.sampled_flips.put(allocator, store_key, sampled_true) catch {
        allocator.free(callstack_copy);
        return CompileError.OutOfMemory;
    };
    return sampled_true;
}

const CompileFlipContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        p_val: *RuntimeValue,
        inner_pc: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) CompileError!WorldsResult {
        _ = ctx;
        _ = inner_pc;

        const p = switch (p_val.data) {
            .native => |n| switch (n) {
                .float => |f| f,
                else => return programErrorWorlds(s),
            },
            else => return programErrorWorlds(s),
        };

        if (p < 0.0 or p > 1.0) {
            return programErrorWorlds(s);
        }

        if (@abs(p) < 1e-10) {
            const false_val = try RuntimeValue.initFalse(alloc);
            return pureMonad(alloc, false_val, s);
        }
        if (@abs(p - 1.0) < 1e-10) {
            const true_val = try RuntimeValue.initTrue(alloc);
            return pureMonad(alloc, true_val, s);
        }

        try state_module.pushCallstack(s, 1);
        defer state_module.popCallstack(s);

        if (s.cfg.sample_constraint) |constraint| {
            const addr = try state_module.currentAddress(s, p);
            const implies_true = try s.manager.bddImplies(constraint, addr);
            if (implies_true.isTrue()) {
                const true_val = try RuntimeValue.initTrue(alloc);
                return pureMonad(alloc, true_val, s);
            }
            const implies_false = try s.manager.bddImplies(constraint, addr.neg());
            if (implies_false.isTrue()) {
                const false_val = try RuntimeValue.initFalse(alloc);
                return pureMonad(alloc, false_val, s);
            }
            const sampled_true = try sampleFlipForCallstack(alloc, s.callstack.items, p, s);
            if (sampled_true) {
                const true_val = try RuntimeValue.initTrue(alloc);
                return pureMonad(alloc, true_val, s);
            } else {
                const false_val = try RuntimeValue.initFalse(alloc);
                return pureMonad(alloc, false_val, s);
            }
        }

        if (s.cfg.sample_after_max_depth) {
            if (s.cfg.max_depth) |max| {
                if (s.depth > max) {
                    const lookup_key = LazyKCState.CallstackKey{
                        .callstack = s.callstack.items,
                        .prob = p,
                    };
                    if (!s.var_of_callstack.contains(lookup_key)) {
                        const sampled_true = try sampleFlipForCallstack(
                            alloc,
                            s.callstack.items,
                            p,
                            s,
                        );
                        if (sampled_true) {
                            const true_val = try RuntimeValue.initTrue(alloc);
                            return pureMonad(alloc, true_val, s);
                        } else {
                            const false_val = try RuntimeValue.initFalse(alloc);
                            return pureMonad(alloc, false_val, s);
                        }
                    }
                }
            }
        }
        const addr = try state_module.currentAddress(s, p);

        const true_val = try RuntimeValue.initTrue(alloc);
        const false_val = try RuntimeValue.initFalse(alloc);

        const worlds = try alloc.alloc(World, 2);
        worlds[0] = World{ .value = true_val, .guard = addr };
        worlds[1] = World{ .value = false_val, .guard = addr.neg() };
        return WorldsResult{
            .worlds = worlds,
            .validity_guard = Bdd.TRUE,
        };
    }
};

fn compileFlip(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const prob_result = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    return bindMonad(allocator, prob_result, path_condition, state, CompileFlipContinuation, {});
}

fn collectFactorWeightWorlds(
    allocator: Allocator,
    out: *std.ArrayList(World),
    value: *RuntimeValue,
    guard: Bdd,
    path_condition: Bdd,
    state: *LazyKCState,
) CompileError!void {
    if (state.stats.limit_reason != null) return;
    if (guard.isFalse()) return;

    switch (value.data) {
        .lazy_kc_thunk, .lazy_kc_thunk_union => {
            const inner_pc = if (state.cfg.disable_path_conditions)
                Bdd.TRUE
            else
                try state.manager.bddAnd(path_condition, guard);
            const result = try evaluateThunk(allocator, value, inner_pc, state);
            defer freeWorldsSlice(allocator, result.worlds);

            for (result.worlds) |world| {
                const combined_guard = try state.manager.bddAnd(guard, world.guard);
                try collectFactorWeightWorlds(
                    allocator,
                    out,
                    world.value,
                    combined_guard,
                    path_condition,
                    state,
                );
                if (state.stats.limit_reason != null) return;
            }
        },
        else => {
            try out.append(allocator, World{ .value = value, .guard = guard });
        },
    }
}

const WeightSymbolicResult = union(enum) {
    ok: []GuardedWeight,
    fail,
    invalid,
};

fn compileWeightSymbolic(
    allocator: Allocator,
    worlds: []const World,
) CompileError!WeightSymbolicResult {
    var guards: std.ArrayList(GuardedWeight) = .empty;
    defer guards.deinit(allocator);

    for (worlds) |world| {
        if (world.guard.isFalse()) continue;
        if (world.value.isThunk()) return .fail;

        const weight = valueToFloat(world.value) orelse return .invalid;
        if (!std.math.isFinite(weight) or weight < 0.0) return .invalid;
        if (weight == 0.0) continue;

        try guards.append(allocator, .{
            .guard = world.guard,
            .weight = weight,
        });
    }

    const owned = try guards.toOwnedSlice(allocator);
    return .{ .ok = owned };
}

fn emptyFactorResult(validity_guard: Bdd) WorldsResult {
    return WorldsResult{
        .worlds = &[_]World{},
        .validity_guard = validity_guard,
    };
}

fn unitFactorResult(allocator: Allocator, guard: Bdd, validity_guard: Bdd) CompileError!WorldsResult {
    const unit_val = try RuntimeValue.initConstructed(allocator, "Unit", &[_]*RuntimeValue{});
    const worlds = try allocator.alloc(World, 1);
    worlds[0] = World{ .value = unit_val, .guard = guard };
    return WorldsResult{
        .worlds = worlds,
        .validity_guard = validity_guard,
    };
}

fn finishFactorFromGuardList(
    allocator: Allocator,
    guards: []const GuardedWeight,
    validity_guard: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    var output: std.ArrayList(World) = .empty;
    defer output.deinit(allocator);

    const unit_val = try RuntimeValue.initConstructed(allocator, "Unit", &[_]*RuntimeValue{});

    for (guards) |entry| {
        if (entry.guard.isFalse()) continue;
        if (entry.weight == 0.0) continue;

        if (@abs(entry.weight - 1.0) < 1e-12) {
            try output.append(allocator, World{ .value = unit_val, .guard = entry.guard });
            continue;
        }

        const factor_var = try state.manager.newVar(true);
        try state.wmc_params.setWeight(state.manager.topVar(factor_var), 1.0, entry.weight);
        const combined_guard = try state.manager.bddAnd(entry.guard, factor_var);
        try output.append(allocator, World{ .value = unit_val, .guard = combined_guard });
    }

    if (output.items.len == 0) {
        return emptyFactorResult(validity_guard);
    }

    const worlds = try output.toOwnedSlice(allocator);
    return WorldsResult{
        .worlds = worlds,
        .validity_guard = validity_guard,
    };
}

fn deferFactorGuards(
    allocator: Allocator,
    guards: []const GuardedWeight,
    path_condition: Bdd,
    validity_guard: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    var restricted: std.ArrayList(GuardedWeight) = .empty;
    defer restricted.deinit(allocator);
    try restricted.ensureTotalCapacity(allocator, guards.len);

    for (guards) |entry| {
        if (entry.weight == 0.0) continue;
        if (entry.guard.isFalse()) continue;
        const combined_guard = if (state.cfg.disable_path_conditions)
            entry.guard
        else
            state.manager.bddAnd(entry.guard, path_condition) catch return error.OutOfMemory;
        if (combined_guard.isFalse()) continue;
        try restricted.append(allocator, .{
            .guard = combined_guard,
            .weight = entry.weight,
        });
    }

    const owned = try restricted.toOwnedSlice(allocator);
    if (owned.len == 0) {
        allocator.free(owned);
        return emptyFactorResult(validity_guard);
    }

    try state.deferred_weights.append(allocator, .{ .guards = owned });
    return unitFactorResult(allocator, Bdd.TRUE, validity_guard);
}

fn finishFactorWeightDdError(
    err: weight_dd.ApplyError,
    allocator: Allocator,
    guards: []const GuardedWeight,
    path_condition: Bdd,
    validity_guard: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.NodeLimitExceeded => deferFactorGuards(allocator, guards, path_condition, validity_guard, state),
        error.NaNWeight, error.NonFiniteWeight => programErrorWorlds(state),
    };
}

fn finishFactorWithWeightDD(
    allocator: Allocator,
    guards: []const GuardedWeight,
    path_condition: Bdd,
    validity_guard: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    const node_limit = if (state.cfg.inference_mode == .lpsmc) 0 else state.cfg.weight_dd_max_nodes;
    const current_pc = if (state.cfg.disable_path_conditions) Bdd.TRUE else path_condition;

    const refine_start = time.nanoTimestamp();
    defer {
        const elapsed = time.nanoTimestamp() - refine_start;
        state.stats.refinement_time_ns += @intCast(@max(0, elapsed));
        state.stats.refinement_count += 1;
    }

    const weight_root = state.weight_dd.refineWeight(guards, node_limit) catch |err| {
        return finishFactorWeightDdError(err, allocator, guards, current_pc, validity_guard, state);
    };

    if (node_limit != 0) {
        _ = state.weight_dd.nodeCountLimited(weight_root, node_limit) catch |err| {
            return finishFactorWeightDdError(err, allocator, guards, current_pc, validity_guard, state);
        };
    }

    const gated_weight = if (node_limit != 0)
        state.weight_dd.iteLimited(current_pc, weight_root, state.weight_dd_one, node_limit) catch |err| {
            return finishFactorWeightDdError(err, allocator, guards, current_pc, validity_guard, state);
        }
    else
        state.weight_dd.ite(current_pc, weight_root, state.weight_dd_one) catch |err| {
            return finishFactorWeightDdError(err, allocator, guards, current_pc, validity_guard, state);
        };

    const new_root = if (node_limit != 0)
        state.weight_dd.mulLimited(state.weight_dd_root, gated_weight, node_limit) catch |err| {
            return finishFactorWeightDdError(err, allocator, guards, current_pc, validity_guard, state);
        }
    else
        state.weight_dd.mul(state.weight_dd_root, gated_weight) catch |err| {
            return finishFactorWeightDdError(err, allocator, guards, current_pc, validity_guard, state);
        };

    state.weight_dd_root = new_root;
    return unitFactorResult(allocator, Bdd.TRUE, validity_guard);
}

fn finishFactorFromGuards(
    allocator: Allocator,
    guards: []const GuardedWeight,
    path_condition: Bdd,
    validity_guard: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    if (guards.len == 0) {
        return emptyFactorResult(validity_guard);
    }

    const use_weight_dd = state.cfg.factor_max_branches != 0 and
        guards.len > state.cfg.factor_max_branches;

    if (guards.len > state.stats.max_factor_guard_branches) {
        state.stats.max_factor_guard_branches = guards.len;
    }

    if (!use_weight_dd) {
        return finishFactorFromGuardList(allocator, guards, validity_guard, state);
    }

    return finishFactorWithWeightDD(allocator, guards, path_condition, validity_guard, state);
}

fn compileFactor(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    const weight_result = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);
    defer freeWorldsSlice(allocator, weight_result.worlds);

    const validity_guard = weight_result.validity_guard;

    if (state.stats.limit_reason != null) {
        return inferenceErrorWorlds(state);
    }

    if (weight_result.worlds.len == 0) {
        return WorldsResult{
            .worlds = &[_]World{},
            .validity_guard = validity_guard,
        };
    }

    const symbolic = try compileWeightSymbolic(allocator, weight_result.worlds);
    switch (symbolic) {
        .ok => |guards| {
            defer allocator.free(guards);
            return finishFactorFromGuards(allocator, guards, path_condition, validity_guard, state);
        },
        .invalid => return programErrorWorlds(state),
        .fail => {},
    }

    const fallback_limit = state.cfg.factor_max_branches;
    if (fallback_limit != 0 and weight_result.worlds.len > fallback_limit) {
        state.stats.limit_reason = .factor_weight_too_complex;
        return inferenceErrorWorlds(state);
    }

    var weight_worlds: std.ArrayList(World) = .empty;
    defer weight_worlds.deinit(allocator);

    for (weight_result.worlds) |world| {
        try collectFactorWeightWorlds(
            allocator,
            &weight_worlds,
            world.value,
            world.guard,
            path_condition,
            state,
        );
        if (state.stats.limit_reason != null) {
            return inferenceErrorWorlds(state);
        }
    }

    if (fallback_limit != 0 and weight_worlds.items.len > fallback_limit) {
        state.stats.limit_reason = .factor_weight_too_complex;
        return inferenceErrorWorlds(state);
    }

    const fallback = try compileWeightSymbolic(allocator, weight_worlds.items);
    switch (fallback) {
        .ok => |guards| {
            defer allocator.free(guards);
            return finishFactorFromGuards(allocator, guards, path_condition, validity_guard, state);
        },
        .invalid => return programErrorWorlds(state),
        .fail => {
            state.stats.limit_reason = .factor_weight_too_complex;
            return inferenceErrorWorlds(state);
        },
    }
}

fn compileConstNative(
    allocator: Allocator,
    native: pexpr.NativeValue,
    state: *LazyKCState,
) !WorldsResult {
    const data: runtime.NativeValueData = switch (native) {
        .int => |i| .{ .int = i },
        .float => |f| .{ .float = f },
        .symbol => |s| .{ .symbol = s },
        .bool_val => |b| .{ .bool_val = b },
    };
    const val = try RuntimeValue.initNative(allocator, data);
    return pureMonad(allocator, val, state);
}

const NativeEqSecondContinuation = struct {
    pub fn cont(
        inner_alloc: Allocator,
        arg2: *RuntimeValue,
        _: Bdd,
        inner_s: *LazyKCState,
        inner_ctx: anytype,
    ) CompileError!WorldsResult {
        const a1 = inner_ctx.arg1;

        const eq = if (a1.data == .native and arg2.data == .native)
            a1.data.native.eql(arg2.data.native)
        else
            false;

        const result_val = if (eq)
            try RuntimeValue.initTrue(inner_alloc)
        else
            try RuntimeValue.initFalse(inner_alloc);

        return pureMonad(inner_alloc, result_val, inner_s);
    }
};

const NativeEqFirstContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        arg1: *RuntimeValue,
        inner_pc: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) CompileError!WorldsResult {
        const result2 = try tracedCompileInner(ctx.expr.args[1], ctx.env, inner_pc, s, 1);
        return bindMonad(
            alloc,
            result2,
            inner_pc,
            s,
            NativeEqSecondContinuation,
            .{ .arg1 = arg1 },
        );
    }
};

fn compileNativeEq(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const result1 = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    return bindMonad(
        allocator,
        result1,
        path_condition,
        state,
        NativeEqFirstContinuation,
        .{ .expr = expr, .env = env },
    );
}

const FloatBinopType = enum { div, mul, add, sub };

fn valueToFloat(val: *RuntimeValue) ?f64 {
    return switch (val.data) {
        .native => |n| switch (n) {
            .float => |f| f,
            .int => |i| @as(f64, @floatFromInt(i)),
            else => null,
        },
        .constructed => {
            if (val.maybeNat()) |nat_val| {
                return @as(f64, @floatFromInt(nat_val));
            }
            return null;
        },
        else => null,
    };
}

const FloatBinopSecondContinuation = struct {
    pub fn cont(
        inner_alloc: Allocator,
        arg2: *RuntimeValue,
        _: Bdd,
        inner_s: *LazyKCState,
        inner_ctx: anytype,
    ) CompileError!WorldsResult {
        const a1 = inner_ctx.arg1;
        const operation = inner_ctx.op;

        const v1 = valueToFloat(a1) orelse return programErrorWorlds(inner_s);
        const v2 = valueToFloat(arg2) orelse return programErrorWorlds(inner_s);

        const result_f = switch (operation) {
            .div => v1 / v2,
            .mul => v1 * v2,
            .add => v1 + v2,
            .sub => v1 - v2,
        };

        const val = try RuntimeValue.initNative(inner_alloc, .{ .float = result_f });
        return pureMonad(inner_alloc, val, inner_s);
    }
};

const FloatBinopFirstContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        arg1: *RuntimeValue,
        inner_pc: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) CompileError!WorldsResult {
        const result2 = try tracedCompileInner(ctx.expr.args[1], ctx.env, inner_pc, s, 1);
        return bindMonad(
            alloc,
            result2,
            inner_pc,
            s,
            FloatBinopSecondContinuation,
            .{ .arg1 = arg1, .op = ctx.op },
        );
    }
};

fn compileFloatBinop(
    allocator: Allocator,
    op: FloatBinopType,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const result1 = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    return bindMonad(
        allocator,
        result1,
        path_condition,
        state,
        FloatBinopFirstContinuation,
        .{ .expr = expr, .env = env, .op = op },
    );
}

const GetArgsContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        val: *RuntimeValue,
        _: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) !WorldsResult {
        _ = ctx;

        if (val.data != .constructed) {
            return programErrorWorlds(s);
        }

        const c = val.data.constructed;

        var list = try RuntimeValue.initConstructed(alloc, "Nil", &[_]*RuntimeValue{});
        var i = c.args.len;
        while (i > 0) {
            i -= 1;
            const args_slice = try alloc.alloc(*RuntimeValue, 2);
            args_slice[0] = c.args[i];
            args_slice[1] = list;
            list = try RuntimeValue.initConstructed(alloc, "Cons", args_slice);
        }

        return pureMonad(alloc, list, s);
    }
};

fn compileGetArgs(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const result = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    return bindMonad(allocator, result, path_condition, state, GetArgsContinuation, {});
}

const GetConstructorContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        val: *RuntimeValue,
        _: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) !WorldsResult {
        _ = ctx;

        if (val.data != .constructed) {
            return programErrorWorlds(s);
        }

        const c = val.data.constructed;
        const sym_val = try RuntimeValue.initNative(alloc, .{ .symbol = c.constructor });
        return pureMonad(alloc, sym_val, s);
    }
};

fn compileGetConstructor(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const result = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    return bindMonad(allocator, result, path_condition, state, GetConstructorContinuation, {});
}

fn logAddExp(a: f64, b: f64) f64 {
    if (a == -std.math.inf(f64)) return b;
    if (b == -std.math.inf(f64)) return a;
    if (a > b) {
        return a + @log(1.0 + @exp(b - a));
    } else {
        return b + @log(1.0 + @exp(a - b));
    }
}

const PBoolContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        cond_val: *RuntimeValue,
        _: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) CompileError!WorldsResult {
        const p_t = ctx;

        if (cond_val.data != .constructed) {
            return programErrorWorlds(s);
        }
        const c = cond_val.data.constructed;

        const prob_val = try RuntimeValue.initNative(alloc, .{ .float = p_t });

        const args = try alloc.alloc(*RuntimeValue, 2);
        args[0] = prob_val;
        args[1] = cond_val;

        if (std.mem.eql(u8, c.constructor, "True") or std.mem.eql(u8, c.constructor, "False")) {
            const pbool_val = try RuntimeValue.initConstructed(alloc, "PBool", args);
            return pureMonad(alloc, pbool_val, s);
        }

        return programErrorWorlds(s);
    }
};

fn compilePBool(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const cond_result = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    var log_p_true: f64 = -std.math.inf(f64);
    var log_p_false: f64 = -std.math.inf(f64);

    for (cond_result.worlds) |world| {
        if (world.value.data != .constructed) continue;
        const c = world.value.data.constructed;
        const prob = wmcForState(state, world.guard) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.NodeLimitExceeded => {
                state.stats.limit_reason = .factor_weight_too_complex;
                freeWorldsSlice(allocator, cond_result.worlds);
                return inferenceErrorWorlds(state);
            },
        };
        const log_prob = if (prob > 0) @log(prob) else -std.math.inf(f64);

        if (std.mem.eql(u8, c.constructor, "True")) {
            log_p_true = logAddExp(log_p_true, log_prob);
        } else if (std.mem.eql(u8, c.constructor, "False")) {
            log_p_false = logAddExp(log_p_false, log_prob);
        }
    }

    const log_total = logAddExp(log_p_true, log_p_false);
    const prob_true: f64 = if (log_total > -std.math.inf(f64))
        @exp(log_p_true - log_total)
    else
        0.0;

    return bindMonad(allocator, cond_result, path_condition, state, PBoolContinuation, prob_true);
}

fn compileMkInt(
    allocator: Allocator,
    expr: *PExpr,
    state: *LazyKCState,
) !WorldsResult {
    const bitwidth_expr = expr.args[0];
    const val_expr = expr.args[1];

    const bitwidth: u6 = switch (bitwidth_expr.head) {
        .const_native => |n| switch (n) {
            .int => |i| @intCast(i),
            else => return programErrorWorlds(state),
        },
        else => return programErrorWorlds(state),
    };

    const value: u64 = switch (val_expr.head) {
        .const_native => |n| switch (n) {
            .int => |i| @bitCast(i),
            else => return programErrorWorlds(state),
        },
        else => return programErrorWorlds(state),
    };

    const bits = try allocator.alloc(Bdd, bitwidth);
    for (0..bitwidth) |i| {
        const bit_set = (value >> @intCast(i)) & 1 == 1;
        bits[i] = if (bit_set) Bdd.TRUE else Bdd.FALSE;
    }

    const int_dist = runtime.IntDist.init(bits);
    const val = try RuntimeValue.initNative(allocator, .{ .int_dist = int_dist });

    return pureMonad(allocator, val, state);
}

const MkIntWeightedContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        list_val: *RuntimeValue,
        inner_pc: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) CompileError!WorldsResult {
        _ = inner_pc;
        const bw = ctx.bitwidth;

        const pairs = try extractListForcingThunks(alloc, list_val, s) orelse
            return programErrorWorlds(s);
        defer alloc.free(pairs);

        if (pairs.len == 0) {
            return programErrorWorlds(s);
        }

        var values = try alloc.alloc(u64, pairs.len);
        defer alloc.free(values);
        var probs = try alloc.alloc(f64, pairs.len);
        defer alloc.free(probs);

        for (pairs, 0..) |pair, i| {
            const forced_pair = try forceValue(alloc, pair, s);

            const p = forced_pair.maybePair() orelse return programErrorWorlds(s);

            const forced_fst = try forceValue(alloc, p.fst, s);
            values[i] = switch (forced_fst.data) {
                .native => |n| switch (n) {
                    .int => |iv| @bitCast(iv),
                    else => return programErrorWorlds(s),
                },
                else => return programErrorWorlds(s),
            };

            const forced_snd = try forceValue(alloc, p.snd, s);
            probs[i] = switch (forced_snd.data) {
                .native => |n| switch (n) {
                    .float => |f| f,
                    else => return programErrorWorlds(s),
                },
                else => return programErrorWorlds(s),
            };
        }

        return createWeightedIntDist(alloc, bw, values, probs, s);
    }
};

fn compileMkIntWeighted(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const bitwidth_expr = expr.args[0];
    const bitwidth: u6 = switch (bitwidth_expr.head) {
        .const_native => |n| switch (n) {
            .int => |i| @intCast(i),
            else => return programErrorWorlds(state),
        },
        else => return programErrorWorlds(state),
    };

    const list_result = try tracedCompileInner(expr.args[1], env, path_condition, state, 0);

    return bindMonad(
        allocator,
        list_result,
        path_condition,
        state,
        MkIntWeightedContinuation,
        .{ .bitwidth = bitwidth },
    );
}

pub fn forceValue(
    allocator: Allocator,
    val: *RuntimeValue,
    state: *LazyKCState,
) !*RuntimeValue {
    switch (val.data) {
        .lazy_kc_thunk, .lazy_kc_thunk_union => {
            const result = try evaluateThunk(allocator, val, Bdd.TRUE, state);
            defer freeWorldsSlice(allocator, result.worlds);
            if (result.worlds.len == 0) return error.PluckError;
            return result.worlds[0].value;
        },
        else => return val,
    }
}

pub fn forceValueDeterministic(
    allocator: Allocator,
    val: *RuntimeValue,
    state: *LazyKCState,
) !*RuntimeValue {
    switch (val.data) {
        .lazy_kc_thunk, .lazy_kc_thunk_union => {
            const result = try evaluateThunk(allocator, val, Bdd.TRUE, state);
            defer freeWorldsSlice(allocator, result.worlds);
            if (result.worlds.len != 1) return error.PluckError;
            return result.worlds[0].value;
        },
        else => return val,
    }
}

fn extractListForcingThunks(
    allocator: Allocator,
    val: *RuntimeValue,
    state: *LazyKCState,
) !?[]*RuntimeValue {
    var items: std.ArrayList(*RuntimeValue) = .empty;
    errdefer items.deinit(allocator);

    var current = val;
    while (true) {
        current = try forceValue(allocator, current, state);

        switch (current.data) {
            .constructed => |c| {
                if (std.mem.eql(u8, c.constructor, "Nil") and c.args.len == 0) {
                    const slice = try items.toOwnedSlice(allocator);
                    return slice;
                } else if (std.mem.eql(u8, c.constructor, "Cons") and c.args.len == 2) {
                    const head = try forceValue(allocator, c.args[0], state);
                    try items.append(allocator, head);
                    current = c.args[1];
                } else {
                    items.deinit(allocator);
                    return null;
                }
            },
            else => {
                items.deinit(allocator);
                return null;
            },
        }
    }
}

pub fn extractNatForcingThunks(
    allocator: Allocator,
    val: *RuntimeValue,
    max_value: i64,
    state: *LazyKCState,
) !?i64 {
    var current = val;
    var count: i64 = 0;

    while (true) {
        current = try forceValueDeterministic(allocator, current, state);

        switch (current.data) {
            .constructed => |c| {
                if (std.mem.eql(u8, c.constructor, "O") and c.args.len == 0) {
                    return count;
                } else if (std.mem.eql(u8, c.constructor, "S") and c.args.len == 1) {
                    count += 1;
                    if (count > max_value) {
                        return null;
                    }
                    current = c.args[0];
                } else {
                    return null;
                }
            },
            else => return null,
        }
    }
}

fn createWeightedIntDist(
    allocator: Allocator,
    bitwidth: u6,
    values: []const u64,
    probs: []const f64,
    state: *LazyKCState,
) !WorldsResult {
    const n = values.len;

    var total_prob: f64 = 0;
    for (probs) |p| {
        if (p < 0 or p != p or std.math.isInf(p)) {
            return programErrorWorlds(state);
        }
        total_prob += p;
    }
    if (total_prob <= 0 or @abs(total_prob - 1.0) > 1e-6) {
        if (total_prob <= 0) {
            return programErrorWorlds(state);
        }
    }

    const norm_probs = try allocator.alloc(f64, n);
    defer allocator.free(norm_probs);
    for (probs, 0..) |p, i| {
        norm_probs[i] = p / total_prob;
    }

    if (n == 1) {
        const bits = try allocator.alloc(Bdd, bitwidth);
        for (0..bitwidth) |i| {
            const bit_set = (values[0] >> @intCast(i)) & 1 == 1;
            bits[i] = if (bit_set) Bdd.TRUE else Bdd.FALSE;
        }
        const int_dist = runtime.IntDist.init(bits);
        const val = try RuntimeValue.initNative(allocator, .{ .int_dist = int_dist });
        return pureMonad(allocator, val, state);
    }

    const selector_guards = try allocator.alloc(Bdd, n);
    defer allocator.free(selector_guards);

    var remaining_prob: f64 = 1.0;
    var not_selected_yet = Bdd.TRUE;

    for (0..n) |i| {
        try state_module.pushCallstack(state, @intCast(i + 100));
        defer state_module.popCallstack(state);

        if (i == n - 1) {
            selector_guards[i] = not_selected_yet;
        } else {
            const cond_prob: f64 = if (remaining_prob > 1e-10)
                norm_probs[i] / remaining_prob
            else
                0.5;

            const flip_var = try state_module.currentAddress(state, cond_prob);

            selector_guards[i] = try state.manager.bddAnd(not_selected_yet, flip_var);

            not_selected_yet = try state.manager.bddAnd(not_selected_yet, flip_var.neg());
            remaining_prob -= norm_probs[i];
        }
    }

    const bits = try allocator.alloc(Bdd, bitwidth);
    for (0..bitwidth) |bit_pos| {
        var bit_bdd = Bdd.FALSE;

        for (values, 0..) |value, val_idx| {
            const bit_set = (value >> @intCast(bit_pos)) & 1 == 1;
            if (bit_set) {
                bit_bdd = try state.manager.bddOr(bit_bdd, selector_guards[val_idx]);
            }
        }

        bits[bit_pos] = bit_bdd;
    }

    const int_dist = runtime.IntDist.init(bits);
    const val = try RuntimeValue.initNative(allocator, .{ .int_dist = int_dist });

    return pureMonad(allocator, val, state);
}

const IntDistEqSecondContinuation = struct {
    pub fn cont(
        inner_alloc: Allocator,
        second_val: *RuntimeValue,
        _: Bdd,
        inner_state: *LazyKCState,
        inner_ctx: anytype,
    ) CompileError!WorldsResult {
        const second_int_dist = switch (second_val.data) {
            .native => |n| switch (n) {
                .int_dist => |d| d,
                else => return programErrorWorlds(inner_state),
            },
            else => return programErrorWorlds(inner_state),
        };

        const eq_bdd = try inner_ctx.first_dist.eql(second_int_dist, inner_state.manager);

        const true_val = try RuntimeValue.initTrue(inner_alloc);
        const false_val = try RuntimeValue.initFalse(inner_alloc);

        return ifThenElseMonad(inner_alloc, true_val, false_val, eq_bdd, inner_state);
    }
};

const IntDistEqFirstContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        first_val: *RuntimeValue,
        inner_pc: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) CompileError!WorldsResult {
        const first_int_dist = switch (first_val.data) {
            .native => |n| switch (n) {
                .int_dist => |d| d,
                else => return programErrorWorlds(s),
            },
            else => return programErrorWorlds(s),
        };

        const second_result = try tracedCompileInner(ctx.expr.args[1], ctx.env, inner_pc, s, 1);
        return bindMonad(
            alloc,
            second_result,
            inner_pc,
            s,
            IntDistEqSecondContinuation,
            .{ .first_dist = first_int_dist },
        );
    }
};

fn compileIntDistEq(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    const first_result = try tracedCompileInner(expr.args[0], env, path_condition, state, 0);

    return bindMonad(
        allocator,
        first_result,
        path_condition,
        state,
        IntDistEqFirstContinuation,
        .{ .expr = expr, .env = env },
    );
}

fn makePair(allocator: Allocator, key: *RuntimeValue, value: *RuntimeValue) !*RuntimeValue {
    const args = try allocator.alloc(*RuntimeValue, 2);
    args[0] = key;
    args[1] = value;
    return RuntimeValue.initConstructed(allocator, "Pair", args);
}

fn makeOptionalInt(allocator: Allocator, maybe_val: ?u64) !*RuntimeValue {
    if (maybe_val) |val| {
        const inner = try RuntimeValue.initNative(allocator, .{ .int = @intCast(val) });
        const args = try allocator.alloc(*RuntimeValue, 1);
        args[0] = inner;
        return RuntimeValue.initConstructed(allocator, "Some", args);
    } else {
        return RuntimeValue.initConstructed(allocator, "None", &[_]*RuntimeValue{});
    }
}

fn makeOptionalFloat(allocator: Allocator, maybe_val: ?f64) !*RuntimeValue {
    if (maybe_val) |val| {
        const inner = try RuntimeValue.initNative(allocator, .{ .float = val });
        const args = try allocator.alloc(*RuntimeValue, 1);
        args[0] = inner;
        return RuntimeValue.initConstructed(allocator, "Some", args);
    } else {
        return RuntimeValue.initConstructed(allocator, "None", &[_]*RuntimeValue{});
    }
}

const ConfigPrepender = struct {
    fn prepend(
        alloc: Allocator,
        l: *RuntimeValue,
        key_str: []const u8,
        val: *RuntimeValue,
    ) !*RuntimeValue {
        const key = try RuntimeValue.initNative(alloc, .{ .symbol = key_str });
        const pair = try makePair(alloc, key, val);
        const cons_args = try alloc.alloc(*RuntimeValue, 2);
        cons_args[0] = pair;
        cons_args[1] = l;
        return RuntimeValue.initConstructed(alloc, "Cons", cons_args);
    }
};

fn compileGetConfig(
    allocator: Allocator,
    state: *LazyKCState,
) !WorldsResult {
    const cfg = state.cfg;

    var list = try RuntimeValue.initConstructed(allocator, "Nil", &[_]*RuntimeValue{});

    const parallel_wmc_val = if (cfg.parallel_wmc)
        try RuntimeValue.initTrue(allocator)
    else
        try RuntimeValue.initFalse(allocator);
    list = try ConfigPrepender.prepend(allocator, list, "parallel_wmc", parallel_wmc_val);

    const use_strict_order_val = if (cfg.use_strict_order)
        try RuntimeValue.initTrue(allocator)
    else
        try RuntimeValue.initFalse(allocator);
    list = try ConfigPrepender.prepend(allocator, list, "use_strict_order", use_strict_order_val);

    const use_reverse_order_val = if (cfg.use_reverse_order)
        try RuntimeValue.initTrue(allocator)
    else
        try RuntimeValue.initFalse(allocator);
    list = try ConfigPrepender.prepend(allocator, list, "use_reverse_order", use_reverse_order_val);

    const ite_limit_val = try makeOptionalInt(allocator, cfg.ite_limit);
    list = try ConfigPrepender.prepend(allocator, list, "ite_limit", ite_limit_val);

    const time_limit_val = try makeOptionalFloat(allocator, cfg.time_limit);
    list = try ConfigPrepender.prepend(allocator, list, "time_limit", time_limit_val);

    const sample_after_max_depth_val = if (cfg.sample_after_max_depth)
        try RuntimeValue.initTrue(allocator)
    else
        try RuntimeValue.initFalse(allocator);
    list = try ConfigPrepender.prepend(
        allocator,
        list,
        "sample_after_max_depth",
        sample_after_max_depth_val,
    );

    const max_depth_u64: ?u64 = if (cfg.max_depth) |d| @as(u64, d) else null;
    const max_depth_val = try makeOptionalInt(allocator, max_depth_u64);
    list = try ConfigPrepender.prepend(allocator, list, "max_depth", max_depth_val);

    return pureMonad(allocator, list, state);
}

pub fn makeThunk(
    allocator: Allocator,
    expr: *PExpr,
    env: Env,
    strict_order_index: i32,
    state: *LazyKCState,
) !*LazyKCThunk {
    if (expr.head == .var_ref) {
        if (env.get(expr.head.var_ref.name)) |v| {
            if (v.data == .lazy_kc_thunk) {
                state.stats.thunk_reuse_hits += 1;
                return v.data.lazy_kc_thunk;
            }
        }
    }
    state.stats.thunk_reuse_misses += 1;

    const thunk = try LazyKCThunk.init(
        allocator,
        expr,
        env,
        strict_order_index,
        state.callstack.items,
    );

    if (state.registry) |registry| {
        try registry.registerWithContext(thunk, expr, state.callstack.items, state.current_def_name);
    }

    return thunk;
}

pub fn evaluateThunk(
    allocator: Allocator,
    val: *RuntimeValue,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    switch (val.data) {
        .lazy_kc_thunk => |thunk| return evaluateLazyKCThunk(allocator, thunk, path_condition, state),
        .lazy_kc_thunk_union => |union_thunk| return evaluateThunkUnion(allocator, union_thunk, path_condition, state),
        else => return pureMonad(allocator, val, state),
    }
}

const ThunkCacheContinuation = struct {
    pub fn cont(
        alloc: Allocator,
        hit_cache: *RuntimeValue,
        inner_pc: Bdd,
        s: *LazyKCState,
        ctx: anytype,
    ) CompileError!WorldsResult {
        const t = ctx.thunk;
        const cached_result = ctx.cached;

        const is_true = switch (hit_cache.data) {
            .constructed => |c| std.mem.eql(u8, c.constructor, "True"),
            else => false,
        };

        if (is_true) {
            const worlds_copy = try alloc.alloc(World, cached_result.worlds.len);
            @memcpy(worlds_copy, cached_result.worlds);
            return WorldsResult{
                .worlds = worlds_copy,
                .validity_guard = cached_result.validity_guard,
            };
        } else {
            return evaluateThunkNoCache(alloc, t, inner_pc, s);
        }
    }
};

fn evaluateLazyKCThunk(
    allocator: Allocator,
    thunk: *LazyKCThunk,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    state.stats.thunk_evaluations += 1;

    if (path_condition.isFalse()) {
        return falsePathConditionWorlds(state);
    }

    if (state.cfg.sample_constraint != null) {
        return evaluateThunkNoCache(allocator, thunk, path_condition, state);
    }

    for (thunk.cache.items) |cached| {
        const cache_valid_for_path = try state.manager.bddImplies(path_condition, cached.validity_guard);
        if (cache_valid_for_path.isTrue()) {
            state.stats.thunk_cache_hits += 1;
            const worlds_copy = try allocator.alloc(World, cached.worlds.len);
            @memcpy(worlds_copy, cached.worlds);
            return WorldsResult{
                .worlds = worlds_copy,
                .validity_guard = cached.validity_guard,
            };
        }
    }

    if (thunk.cache.items.len == 0) {
        const result = try evaluateThunkNoCache(allocator, thunk, path_condition, state);
        const cache_copy = try allocator.alloc(World, result.worlds.len);
        @memcpy(cache_copy, result.worlds);
        try thunk.cache.append(allocator, GuardedWorlds{
            .worlds = cache_copy,
            .validity_guard = result.validity_guard,
        });
        return result;
    }

    const cached = thunk.cache.items[0];
    const cached_validity_guard = cached.validity_guard;

    const true_val = try RuntimeValue.initTrue(allocator);
    defer true_val.deinit(allocator);
    const false_val = try RuntimeValue.initFalse(allocator);
    defer false_val.deinit(allocator);
    const hit_cache_worlds = try ifThenElseMonad(allocator, true_val, false_val, cached_validity_guard, state);

    const extended_pc = try state.manager.bddOr(path_condition, cached_validity_guard);

    const result = try bindMonad(
        allocator,
        hit_cache_worlds,
        extended_pc,
        state,
        ThunkCacheContinuation,
        .{ .thunk = thunk, .cached = cached },
    );

    freeWorldsSlice(allocator, thunk.cache.items[0].worlds);
    const cache_copy = try allocator.alloc(World, result.worlds.len);
    @memcpy(cache_copy, result.worlds);
    thunk.cache.items[0] = GuardedWorlds{
        .worlds = cache_copy,
        .validity_guard = result.validity_guard,
    };

    return result;
}

fn evaluateThunkNoCache(
    allocator: Allocator,
    thunk: *LazyKCThunk,
    path_condition: Bdd,
    state: *LazyKCState,
) CompileError!WorldsResult {
    const old_callstack = try state.allocator.dupe(i32, state.callstack.items);
    defer state.allocator.free(old_callstack);

    state.callstack.clearRetainingCapacity();
    try state.callstack.appendSlice(state.allocator, thunk.callstack);
    defer {
        state.callstack.clearRetainingCapacity();
        state.callstack.appendSlice(state.allocator, old_callstack) catch {};
    }

    return switch (thunk.expr) {
        .pexpr => |e| tracedCompileInner(e, thunk.env, path_condition, state, thunk.strict_order_index),
        .thunk => |inner| evaluateLazyKCThunk(allocator, inner, path_condition, state),
    };
}

fn evaluateThunkUnion(
    allocator: Allocator,
    union_thunk: *LazyKCThunkUnion,
    path_condition: Bdd,
    state: *LazyKCState,
) !WorldsResult {
    if (path_condition.isFalse()) {
        return falsePathConditionWorlds(state);
    }

    var all_worlds: std.ArrayList(World) = .empty;
    defer all_worlds.deinit(allocator);

    var overall_validity_guard = Bdd.TRUE;

    for (union_thunk.thunks) |tg| {
        const inner_pc = try state.manager.bddAnd(path_condition, tg.guard);
        if (inner_pc.isFalse()) {
            if (!state.cfg.disable_validity_tracking) {
                overall_validity_guard = try state.manager.bddAnd(overall_validity_guard, tg.guard.neg());
            }
            continue;
        }

        const result = try evaluateLazyKCThunk(allocator, tg.thunk, inner_pc, state);
        defer freeWorldsSlice(allocator, result.worlds);

        for (result.worlds) |world| {
            const combined_guard = try state.manager.bddAnd(world.guard, tg.guard);
            try all_worlds.append(allocator, World{ .value = world.value, .guard = combined_guard });
        }

        if (!state.cfg.disable_validity_tracking) {
            const branch_validity_guard = try state.manager.bddImplies(tg.guard, result.validity_guard);
            overall_validity_guard = try state.manager.bddAnd(overall_validity_guard, branch_validity_guard);
        }
    }

    const worlds = try all_worlds.toOwnedSlice(allocator);
    return WorldsResult{
        .worlds = worlds,
        .validity_guard = overall_validity_guard,
    };
}

pub const CompileResult = struct {
    weighted_results: []WeightedResult,
    stats: LazyKCStats,
    raw_worlds: ?[]World,
};

fn computeWmcDeferredSequential(
    allocator: Allocator,
    worlds: []const World,
    state: *LazyKCState,
) DeferredWmcError![]WeightedResult {
    var weighted_results = try allocator.alloc(WeightedResult, worlds.len);
    errdefer allocator.free(weighted_results);

    var caches = DeferredWmcCaches.init(allocator);
    defer caches.deinit();

    for (worlds, 0..) |world, i| {
        const prob = try wmcWithDeferredCached(state, world.guard, &caches);
        weighted_results[i] = WeightedResult{
            .value = world.value,
            .probability = prob,
        };
    }
    return weighted_results;
}

pub fn compile(
    allocator: Allocator,
    cache_allocator: Allocator,
    expr: *PExpr,
    definitions: *const Definitions,
    manager: *Manager,
    cfg: LazyKCConfig,
) !CompileResult {
    const start_time = time.nanoTimestamp();

    var state = try state_module.initChecked(allocator, manager, definitions, cfg);
    defer state_module.deinit(&state);

    state.query = expr;
    state_module.startTimeLimit(&state);
    defer state_module.stopTimeLimit(&state);

    const worlds_result = tracedCompileInner(expr, Env.empty, Bdd.TRUE, &state, 0) catch |err| switch (err) {
        error.PluckError => {
            state.stats.program_error = true;
            state.stats.time_ns = @intCast(@max(0, time.nanoTimestamp() - start_time));
            return CompileResult{
                .weighted_results = &[_]WeightedResult{},
                .stats = state.stats,
                .raw_worlds = null,
            };
        },
        else => return err,
    };

    if (state.stats.limit_reason != null) {
        freeWorldsSlice(allocator, worlds_result.worlds);
        state.stats.time_ns = @intCast(@max(0, time.nanoTimestamp() - start_time));
        return CompileResult{
            .weighted_results = &[_]WeightedResult{},
            .stats = state.stats,
            .raw_worlds = null,
        };
    }

    var worlds = worlds_result.worlds;

    if (cfg.full_dist) {
        const new_worlds = try inferFullDistribution(allocator, worlds, &state);
        freeWorldsSlice(allocator, worlds);
        worlds = new_worlds;
    }

    if (try processIntDistWorlds(allocator, worlds, manager)) |int_worlds| {
        freeWorldsSlice(allocator, worlds);
        worlds = int_worlds;
    }

    const has_deferred = state.deferred_weights.items.len > 0;
    const use_parallel = !has_deferred and cfg.parallel_wmc and worlds.len >= cfg.parallel_wmc_threshold;
    const wmc_start = time.nanoTimestamp();
    defer {
        const elapsed = time.nanoTimestamp() - wmc_start;
        state.stats.wmc_time_ns = @intCast(@max(0, elapsed));
    }

    const weighted_results = if (has_deferred)
        computeWmcDeferredSequential(allocator, worlds, &state) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.NodeLimitExceeded => {
                state.stats.limit_reason = .factor_weight_too_complex;
                freeWorldsSlice(allocator, worlds);
                state.stats.time_ns = @intCast(@max(0, time.nanoTimestamp() - start_time));
                return CompileResult{
                    .weighted_results = &[_]WeightedResult{},
                    .stats = state.stats,
                    .raw_worlds = null,
                };
            },
        }
    else if (use_parallel)
        try computeWmcParallel(
            allocator,
            cache_allocator,
            worlds,
            &state.wmc_params,
            &state.weight_dd,
            state.weight_dd_root,
            cfg.parallel_wmc_threads,
        )
    else
        try computeWmcSequential(
            allocator,
            worlds,
            &state.wmc_params,
            &state.weight_dd,
            state.weight_dd_root,
        );

    state_module.recordFinalBddSample(&state);
    state_module.recordManagerStats(&state);
    state.stats.time_ns = @intCast(@max(0, time.nanoTimestamp() - start_time));

    return CompileResult{
        .weighted_results = weighted_results,
        .stats = state.stats,
        .raw_worlds = worlds,
    };
}

pub fn processPosteriorQuery(
    allocator: Allocator,
    query_thunk: *RuntimeValue,
    evidence_thunk: *RuntimeValue,
    state: *LazyKCState,
) ![]World {
    const evidence_result = try evaluateThunk(allocator, evidence_thunk, Bdd.TRUE, state);
    defer freeWorldsSlice(allocator, evidence_result.worlds);

    var query_worlds: std.ArrayList(World) = .empty;
    errdefer {
        for (query_worlds.items) |w| {
            _ = w;
        }
        query_worlds.deinit(allocator);
    }

    for (evidence_result.worlds) |evidence_world| {
        if (evidence_world.value.data == .constructed) {
            const c = evidence_world.value.data.constructed;
            if (std.mem.eql(u8, c.constructor, "True") and c.args.len == 0) {
                const query_result = try evaluateThunk(
                    allocator,
                    query_thunk,
                    evidence_world.guard,
                    state,
                );
                defer freeWorldsSlice(allocator, query_result.worlds);

                for (query_result.worlds) |query_world| {
                    const combined_guard = try state.manager.bddAnd(evidence_world.guard, query_world.guard);
                    if (!combined_guard.isFalse()) {
                        try query_worlds.append(allocator, World{
                            .value = query_world.value,
                            .guard = combined_guard,
                        });
                    }
                }
            }
        }
    }

    const initial_worlds = try query_worlds.toOwnedSlice(allocator);
    defer allocator.free(initial_worlds);

    return inferFullDistribution(allocator, initial_worlds, state);
}

pub fn processMarginalQuery(
    allocator: Allocator,
    query_thunk: *RuntimeValue,
    state: *LazyKCState,
) ![]World {
    const query_result = try evaluateThunk(allocator, query_thunk, Bdd.TRUE, state);
    defer freeWorldsSlice(allocator, query_result.worlds);

    return inferFullDistribution(allocator, query_result.worlds, state);
}

pub fn inferFullDistribution(
    allocator: Allocator,
    initial_worlds: []World,
    state: *LazyKCState,
) ![]World {
    var queue: std.ArrayList(World) = .empty;
    defer queue.deinit(allocator);

    var resolved: std.ArrayList(World) = .empty;
    defer resolved.deinit(allocator);

    var thunk_path: std.ArrayList(usize) = .empty;
    defer thunk_path.deinit(allocator);

    try queue.appendSlice(allocator, initial_worlds);

    while (queue.items.len > 0) {
        if (state.manager.limits.checkTimeLimit()) {
            state.stats.limit_reason = .time_limit;
            break;
        }

        const current = queue.pop().?;

        if (!try runtime.findFirstThunkInto(allocator, current.value, &thunk_path)) {
            try resolved.append(allocator, current);
            continue;
        }

        const path = thunk_path.items;
        const thunk_val = runtime.getValueAtPath(current.value, path) orelse {
            try resolved.append(allocator, current);
            continue;
        };

        const sub_result = try evaluateThunk(allocator, thunk_val, current.guard, state);
        defer freeWorldsSlice(allocator, sub_result.worlds);

        for (sub_result.worlds) |sub_world| {
            const new_val = try runtime.replaceAtPath(
                allocator,
                current.value,
                path,
                sub_world.value,
            );
            const combined_guard = try state.manager.bddAnd(current.guard, sub_world.guard);
            try queue.append(allocator, World{ .value = new_val, .guard = combined_guard });
        }
    }

    return resolved.toOwnedSlice(allocator);
}

const self_file = @This();

pub const testing = struct {
    pub const compileWeightSymbolic = self_file.compileWeightSymbolic;
    pub const evaluateLazyKCThunk = self_file.evaluateLazyKCThunk;
    pub const wmcForState = self_file.wmcForState;
};
