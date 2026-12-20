const std = @import("std");
const Allocator = std.mem.Allocator;
const manager_mod = @import("manager.zig");
const wmc_mod = @import("../wmc/root.zig");

const Bdd = manager_mod.Bdd;
const Manager = manager_mod.Manager;
const Node = manager_mod.Node;
const VarLabel = manager_mod.VarLabel;
const WmcParams = wmc_mod.WmcParams;
const WmcDenseCache = wmc_mod.WmcDenseCache;
const wmcHelper = wmc_mod.wmcHelper;

pub const WeightedSampleResult = struct {
    sample: Bdd,
    probability: f64,
};

pub const WeightedSampler = struct {
    allocator: Allocator,
    manager: *Manager,
    bdd: Bdd,
    params: *const WmcParams,
    cache: WmcDenseCache,
    var_bdds: []Bdd,
    total_wmc: f64,

    pub fn init(
        allocator: Allocator,
        manager: *Manager,
        bdd: Bdd,
        params: *const WmcParams,
    ) !WeightedSampler {
        const var_bdds = try allocator.alloc(Bdd, manager.numVars());
        errdefer allocator.free(var_bdds);
        for (var_bdds, 0..) |*var_bdd, label| {
            var_bdd.* = try manager.getOrInsert(Node.init(@intCast(label), Bdd.FALSE, Bdd.TRUE));
        }

        var cache = try WmcDenseCache.init(allocator, manager.nodes.items.len);
        errdefer cache.deinit();
        const total_wmc = wmcHelper(manager, bdd, params, &cache);
        return WeightedSampler{
            .allocator = allocator,
            .manager = manager,
            .bdd = bdd,
            .params = params,
            .cache = cache,
            .var_bdds = var_bdds,
            .total_wmc = total_wmc,
        };
    }

    pub fn deinit(self: *WeightedSampler) void {
        self.cache.deinit();
        self.allocator.free(self.var_bdds);
    }

    pub fn sample(self: *WeightedSampler, rng: std.Random) Allocator.Error!WeightedSampleResult {
        if (self.bdd.isTrue()) {
            return WeightedSampleResult{
                .sample = Bdd.TRUE,
                .probability = 1.0,
            };
        }
        if (self.bdd.isFalse() or self.total_wmc == 0.0) {
            return WeightedSampleResult{
                .sample = Bdd.FALSE,
                .probability = 0.0,
            };
        }

        return try weightedSampleFromCache(self.manager, self.bdd, self.params, rng, 1.0, &self.cache, self.var_bdds);
    }
};

fn weightedSampleLiteral(manager: *const Manager, bdd: Bdd, params: *const WmcParams) ?WeightedSampleResult {
    if (bdd.isConst()) return null;

    const node = manager.getNode(bdd);
    const low_child = if (bdd.complement) node.low.neg() else node.low;
    const high_child = if (bdd.complement) node.high.neg() else node.high;
    const weight = params.getWeight(node.var_label);

    if (low_child.isFalse() and high_child.isTrue()) {
        return .{ .sample = bdd, .probability = weight.high };
    }
    if (low_child.isTrue() and high_child.isFalse()) {
        return .{ .sample = bdd, .probability = weight.low };
    }
    return null;
}

pub fn weightedSample(
    manager: *Manager,
    bdd: Bdd,
    params: *const WmcParams,
    rng: std.Random,
) Allocator.Error!WeightedSampleResult {
    if (bdd.isTrue()) {
        return WeightedSampleResult{
            .sample = Bdd.TRUE,
            .probability = 1.0,
        };
    }
    if (bdd.isFalse()) {
        return WeightedSampleResult{
            .sample = Bdd.FALSE,
            .probability = 0.0,
        };
    }
    if (weightedSampleLiteral(manager, bdd, params)) |sample| {
        return sample;
    }

    var cache = try WmcDenseCache.init(manager.allocator, manager.nodes.items.len);
    defer cache.deinit();

    const total_wmc = wmcHelper(manager, bdd, params, &cache);
    if (total_wmc == 0.0) {
        return WeightedSampleResult{
            .sample = Bdd.FALSE,
            .probability = 0.0,
        };
    }

    return try weightedSampleFromCache(manager, bdd, params, rng, 1.0, &cache, &.{});
}

fn cachedWmc(
    manager: *const Manager,
    bdd: Bdd,
    params: *const WmcParams,
    cache: *WmcDenseCache,
) f64 {
    if (bdd.isTrue()) return 1.0;
    if (bdd.isFalse()) return 0.0;

    if (cache.get(bdd)) |cached| {
        return cached;
    }

    return wmcHelper(manager, bdd, params, cache);
}

fn sampleVarBdd(manager: *Manager, var_bdds: []const Bdd, label: VarLabel) Allocator.Error!Bdd {
    const index: usize = @intCast(label);
    if (index < var_bdds.len) return var_bdds[index];
    return manager.getOrInsert(Node.init(label, Bdd.FALSE, Bdd.TRUE));
}

fn weightedSampleFromCache(
    manager: *Manager,
    bdd: Bdd,
    params: *const WmcParams,
    rng: std.Random,
    accumulated_weight: f64,
    cache: *WmcDenseCache,
    var_bdds: []const Bdd,
) Allocator.Error!WeightedSampleResult {
    if (bdd.isTrue()) {
        return WeightedSampleResult{
            .sample = Bdd.TRUE,
            .probability = accumulated_weight,
        };
    }
    if (bdd.isFalse()) {
        return WeightedSampleResult{
            .sample = Bdd.FALSE,
            .probability = 0.0,
        };
    }

    const node = manager.getNode(bdd);
    const weight = params.getWeight(node.var_label);

    const low_child = if (bdd.complement) node.low.neg() else node.low;
    const high_child = if (bdd.complement) node.high.neg() else node.high;

    const wmc_low = cachedWmc(manager, low_child, params, cache);
    const wmc_high = cachedWmc(manager, high_child, params, cache);

    const weighted_low = weight.low * wmc_low;
    const weighted_high = weight.high * wmc_high;
    const total = weighted_low + weighted_high;

    if (total == 0.0) {
        return WeightedSampleResult{
            .sample = Bdd.FALSE,
            .probability = 0.0,
        };
    }

    const prob_high = weighted_high / total;

    const r = rng.float(f64);

    const var_bdd = try sampleVarBdd(manager, var_bdds, node.var_label);

    if (r < prob_high) {
        const sub_result = try weightedSampleFromCache(
            manager,
            high_child,
            params,
            rng,
            accumulated_weight * weight.high,
            cache,
            var_bdds,
        );
        if (sub_result.sample.isFalse()) {
            return sub_result;
        }
        const sample_bdd = try manager.bddAnd(var_bdd, sub_result.sample);
        return WeightedSampleResult{
            .sample = sample_bdd,
            .probability = sub_result.probability,
        };
    } else {
        const sub_result = try weightedSampleFromCache(
            manager,
            low_child,
            params,
            rng,
            accumulated_weight * weight.low,
            cache,
            var_bdds,
        );
        if (sub_result.sample.isFalse()) {
            return sub_result;
        }
        const sample_bdd = try manager.bddAnd(var_bdd.neg(), sub_result.sample);
        return WeightedSampleResult{
            .sample = sample_bdd,
            .probability = sub_result.probability,
        };
    }
}

const BddPath = struct {
    bdd: Bdd,
    probability: f64,
};

fn bdd_path_more_probable(_: void, a: BddPath, b: BddPath) bool {
    return a.probability > b.probability;
}

pub fn topKPaths(
    manager: *Manager,
    bdd: Bdd,
    k: usize,
    params: *const WmcParams,
    allocator: Allocator,
) !Bdd {
    if (bdd.isFalse() or k == 0) {
        return Bdd.FALSE;
    }
    if (bdd.isTrue()) {
        return Bdd.TRUE;
    }

    var paths: std.ArrayList(BddPath) = .empty;
    defer paths.deinit(allocator);

    try enumeratePaths(manager, bdd, Bdd.TRUE, params, 1.0, &paths, allocator);

    std.mem.sort(BddPath, paths.items, {}, bdd_path_more_probable);

    var result = Bdd.FALSE;
    const limit = @min(k, paths.items.len);
    for (paths.items[0..limit]) |path| {
        result = try manager.bddOr(result, path.bdd);
    }

    return result;
}

fn enumeratePaths(
    manager: *Manager,
    bdd: Bdd,
    current_path: Bdd,
    params: *const WmcParams,
    current_prob: f64,
    paths: *std.ArrayList(BddPath),
    allocator: Allocator,
) !void {
    if (bdd.isFalse()) {
        return;
    }
    if (bdd.isTrue()) {
        try paths.append(allocator, BddPath{
            .bdd = current_path,
            .probability = current_prob,
        });
        return;
    }

    const node = manager.getNode(bdd);
    const weight = params.getWeight(node.var_label);

    const low_child = if (bdd.complement) node.low.neg() else node.low;
    const high_child = if (bdd.complement) node.high.neg() else node.high;

    const var_bdd = try manager.getOrInsert(Node.init(node.var_label, Bdd.FALSE, Bdd.TRUE));

    if (!high_child.isFalse()) {
        const new_path = try manager.bddAnd(current_path, var_bdd);
        try enumeratePaths(manager, high_child, new_path, params, current_prob * weight.high, paths, allocator);
    }

    if (!low_child.isFalse()) {
        const new_path = try manager.bddAnd(current_path, var_bdd.neg());
        try enumeratePaths(manager, low_child, new_path, params, current_prob * weight.low, paths, allocator);
    }
}
