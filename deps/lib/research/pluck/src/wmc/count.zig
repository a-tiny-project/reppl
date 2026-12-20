const std = @import("std");
const Allocator = std.mem.Allocator;
const bdd_mod = @import("../bdd/root.zig");

const Bdd = bdd_mod.Bdd;
const Manager = bdd_mod.Manager;
const VarLabel = bdd_mod.VarLabel;

const DualNumber = struct {
    primal: f64,
    partials: []f64,
    allocator: Allocator,

    pub fn init(allocator: Allocator, primal: f64, num_partials: usize) !DualNumber {
        const partials = try allocator.alloc(f64, num_partials);
        @memset(partials, 0.0);
        return DualNumber{
            .primal = primal,
            .partials = partials,
            .allocator = allocator,
        };
    }

    pub fn initWithPartials(allocator: Allocator, primal: f64, partials: []const f64) !DualNumber {
        const owned_partials = try allocator.alloc(f64, partials.len);
        @memcpy(owned_partials, partials);
        return DualNumber{
            .primal = primal,
            .partials = owned_partials,
            .allocator = allocator,
        };
    }

    pub fn constant(allocator: Allocator, value: f64, num_partials: usize) !DualNumber {
        return init(allocator, value, num_partials);
    }

    pub fn deinit(self: *DualNumber) void {
        self.allocator.free(self.partials);
    }

    pub fn add(self: DualNumber, other: DualNumber) DualNumber {
        for (self.partials, other.partials) |*sp, op| {
            sp.* += op;
        }
        return DualNumber{
            .primal = self.primal + other.primal,
            .partials = self.partials,
            .allocator = self.allocator,
        };
    }

    pub fn mul(self: DualNumber, other: DualNumber) DualNumber {
        for (self.partials, other.partials) |*sp, op| {
            sp.* = self.primal * op + other.primal * sp.*;
        }
        return DualNumber{
            .primal = self.primal * other.primal,
            .partials = self.partials,
            .allocator = self.allocator,
        };
    }

    pub fn clone(self: DualNumber) !DualNumber {
        return initWithPartials(self.allocator, self.primal, self.partials);
    }
};

pub const VarWeight = struct {
    low: f64,
    high: f64,
};

const VarWeightDual = struct {
    low: f64,
    low_partials: []f64,
    high: f64,
    high_partials: []f64,
};

pub const WmcParams = struct {
    allocator: Allocator,

    num_partials: usize,

    weights: std.ArrayListUnmanaged(VarWeight),

    dual_weights: std.ArrayListUnmanaged(VarWeightDual),

    is_dual: bool,

    pub fn init(allocator: Allocator) WmcParams {
        return WmcParams{
            .allocator = allocator,
            .num_partials = 0,
            .weights = std.ArrayListUnmanaged(VarWeight).empty,
            .dual_weights = std.ArrayListUnmanaged(VarWeightDual).empty,
            .is_dual = false,
        };
    }

    pub fn initDual(allocator: Allocator, num_partials: usize) WmcParams {
        return WmcParams{
            .allocator = allocator,
            .num_partials = num_partials,
            .weights = std.ArrayListUnmanaged(VarWeight).empty,
            .dual_weights = std.ArrayListUnmanaged(VarWeightDual).empty,
            .is_dual = true,
        };
    }

    pub fn deinit(self: *WmcParams) void {
        self.weights.deinit(self.allocator);
        for (self.dual_weights.items) |*dw| {
            self.allocator.free(dw.low_partials);
            self.allocator.free(dw.high_partials);
        }
        self.dual_weights.deinit(self.allocator);
    }

    fn ensureCapacity(self: *WmcParams, variable: VarLabel) !void {
        const needed = variable + 1;
        while (self.weights.items.len < needed) {
            try self.weights.append(self.allocator, VarWeight{ .low = 1.0, .high = 1.0 });
        }
    }

    fn ensureCapacityDual(self: *WmcParams, variable: VarLabel) !void {
        const needed = variable + 1;
        while (self.dual_weights.items.len < needed) {
            const low_partials = try self.allocator.alloc(f64, self.num_partials);
            @memset(low_partials, 0.0);
            const high_partials = try self.allocator.alloc(f64, self.num_partials);
            @memset(high_partials, 0.0);
            try self.dual_weights.append(self.allocator, VarWeightDual{
                .low = 1.0,
                .low_partials = low_partials,
                .high = 1.0,
                .high_partials = high_partials,
            });
        }
    }

    pub fn setWeight(self: *WmcParams, variable: VarLabel, low: f64, high: f64) !void {
        try self.ensureCapacity(variable);
        self.weights.items[variable] = VarWeight{ .low = low, .high = high };

        if (self.is_dual) {
            try self.ensureCapacityDual(variable);
            self.dual_weights.items[variable].low = low;
            self.dual_weights.items[variable].high = high;
            @memset(self.dual_weights.items[variable].low_partials, 0.0);
            @memset(self.dual_weights.items[variable].high_partials, 0.0);
        }
    }

    pub fn setWeightDeriv(
        self: *WmcParams,
        variable: VarLabel,
        low: f64,
        low_partials: []const f64,
        high: f64,
        high_partials: []const f64,
    ) !void {
        std.debug.assert(self.is_dual);
        std.debug.assert(low_partials.len == self.num_partials);
        std.debug.assert(high_partials.len == self.num_partials);

        try self.ensureCapacity(variable);
        self.weights.items[variable] = VarWeight{ .low = low, .high = high };

        try self.ensureCapacityDual(variable);
        self.dual_weights.items[variable].low = low;
        self.dual_weights.items[variable].high = high;
        @memcpy(self.dual_weights.items[variable].low_partials, low_partials);
        @memcpy(self.dual_weights.items[variable].high_partials, high_partials);
    }

    pub fn getWeight(self: *const WmcParams, variable: VarLabel) VarWeight {
        if (variable >= self.weights.items.len) {
            return VarWeight{ .low = 1.0, .high = 1.0 };
        }
        return self.weights.items[variable];
    }

    fn getDualWeight(self: *const WmcParams, variable: VarLabel) ?VarWeightDual {
        if (!self.is_dual or variable >= self.dual_weights.items.len) {
            return null;
        }
        return self.dual_weights.items[variable];
    }
};

pub const WmcDualResult = struct {
    primal: f64,
    partials: []f64,
    allocator: Allocator,

    pub fn deinit(self: *WmcDualResult) void {
        self.allocator.free(self.partials);
    }

    pub fn varPartial(self: *const WmcDualResult, index: usize) f64 {
        if (index >= self.partials.len) return 0.0;
        return self.partials[index];
    }

    pub fn numPartials(self: *const WmcDualResult) usize {
        return self.partials.len;
    }
};

pub fn wmc(manager: *const Manager, bdd: Bdd, params: *const WmcParams) f64 {
    return wmcWithAllocator(manager, bdd, params, manager.allocator);
}

pub fn wmcWithAllocator(manager: *const Manager, bdd: Bdd, params: *const WmcParams, allocator: Allocator) f64 {
    var cache = WmcDenseCache.init(allocator, manager.nodes.items.len) catch {
        var hash_cache = std.AutoHashMap(u32, f64).init(allocator);
        defer hash_cache.deinit();

        return wmcHelperHash(manager, bdd, params, &hash_cache);
    };
    defer cache.deinit();

    return wmcHelper(manager, bdd, params, &cache);
}

pub const WmcDenseCache = struct {
    const bits_per_valid_word = @bitSizeOf(usize);

    allocator: Allocator,
    values: []f64,
    valid_words: []usize,

    pub fn init(allocator: Allocator, node_count: usize) Allocator.Error!WmcDenseCache {
        const entry_count = node_count * 2;
        const values = try allocator.alloc(f64, entry_count);
        errdefer allocator.free(values);
        const valid_words = try allocator.alloc(usize, validWordCount(entry_count));
        @memset(valid_words, 0);
        return WmcDenseCache{
            .allocator = allocator,
            .values = values,
            .valid_words = valid_words,
        };
    }

    pub fn deinit(self: *WmcDenseCache) void {
        self.allocator.free(self.valid_words);
        self.allocator.free(self.values);
    }

    pub fn get(self: *const WmcDenseCache, bdd: Bdd) ?f64 {
        const index = cacheIndex(bdd);
        if (index >= self.values.len) return null;
        if (!self.isValid(index)) return null;
        return self.values[index];
    }

    pub fn put(self: *WmcDenseCache, bdd: Bdd, value: f64) void {
        const index = cacheIndex(bdd);
        if (index < self.values.len) {
            self.values[index] = value;
            self.markValid(index);
        }
    }

    fn cacheIndex(bdd: Bdd) usize {
        return @as(usize, bdd.index) * 2 + @intFromBool(bdd.complement);
    }

    fn validWordCount(entry_count: usize) usize {
        return (entry_count + bits_per_valid_word - 1) / bits_per_valid_word;
    }

    fn validMask(index: usize) usize {
        const shift: std.math.Log2Int(usize) = @intCast(index % bits_per_valid_word);
        return @as(usize, 1) << shift;
    }

    fn isValid(self: *const WmcDenseCache, index: usize) bool {
        const word_index = index / bits_per_valid_word;
        return self.valid_words[word_index] & validMask(index) != 0;
    }

    fn markValid(self: *WmcDenseCache, index: usize) void {
        const word_index = index / bits_per_valid_word;
        self.valid_words[word_index] |= validMask(index);
    }
};

pub fn wmcHelper(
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

    const node = manager.getNode(bdd);
    const weight = params.getWeight(node.var_label);

    const low_child = if (bdd.complement) node.low.neg() else node.low;
    const high_child = if (bdd.complement) node.high.neg() else node.high;

    const low_result = wmcHelper(manager, low_child, params, cache);
    const high_result = wmcHelper(manager, high_child, params, cache);

    const result = weight.low * low_result + weight.high * high_result;

    cache.put(bdd, result);

    return result;
}

fn wmcHelperHash(
    manager: *const Manager,
    bdd: Bdd,
    params: *const WmcParams,
    cache: *std.AutoHashMap(u32, f64),
) f64 {
    if (bdd.isTrue()) return 1.0;
    if (bdd.isFalse()) return 0.0;

    const cache_key = bdd.toRaw();
    if (cache.get(cache_key)) |cached| {
        return cached;
    }

    const node = manager.getNode(bdd);
    const weight = params.getWeight(node.var_label);

    const low_child = if (bdd.complement) node.low.neg() else node.low;
    const high_child = if (bdd.complement) node.high.neg() else node.high;

    const low_result = wmcHelperHash(manager, low_child, params, cache);
    const high_result = wmcHelperHash(manager, high_child, params, cache);

    const result = weight.low * low_result + weight.high * high_result;

    cache.put(cache_key, result) catch {};

    return result;
}

pub fn wmcDual(
    manager: *const Manager,
    bdd: Bdd,
    params: *const WmcParams,
    allocator: Allocator,
) !WmcDualResult {
    std.debug.assert(params.is_dual);

    var cache = std.AutoHashMap(u32, DualNumber).init(allocator);
    defer {
        var it = cache.valueIterator();
        while (it.next()) |val| {
            var v = val.*;
            v.deinit();
        }
        cache.deinit();
    }

    var result = try wmcDualHelper(manager, bdd, params, allocator, &cache);

    const partials = result.partials;
    result.partials = &[_]f64{};

    return WmcDualResult{
        .primal = result.primal,
        .partials = partials,
        .allocator = allocator,
    };
}

fn wmcDualHelper(
    manager: *const Manager,
    bdd: Bdd,
    params: *const WmcParams,
    allocator: Allocator,
    cache: *std.AutoHashMap(u32, DualNumber),
) !DualNumber {
    if (bdd.isTrue()) {
        return DualNumber.constant(allocator, 1.0, params.num_partials);
    }
    if (bdd.isFalse()) {
        return DualNumber.constant(allocator, 0.0, params.num_partials);
    }

    const cache_key = bdd.toRaw();
    if (cache.get(cache_key)) |cached| {
        return cached.clone();
    }

    const node = manager.getNode(bdd);

    const maybe_dual_weight = params.getDualWeight(node.var_label);

    const low_child = if (bdd.complement) node.low.neg() else node.low;
    const high_child = if (bdd.complement) node.high.neg() else node.high;

    var result = result: {
        var low_result = try wmcDualHelper(manager, low_child, params, allocator, cache);
        defer low_result.deinit();

        var high_result = try wmcDualHelper(manager, high_child, params, allocator, cache);
        defer high_result.deinit();

        var low_weight_dual: DualNumber = undefined;
        var high_weight_dual: DualNumber = undefined;

        if (maybe_dual_weight) |dual_weight| {
            low_weight_dual = try DualNumber.initWithPartials(
                allocator,
                dual_weight.low,
                dual_weight.low_partials,
            );
            errdefer low_weight_dual.deinit();
            high_weight_dual = try DualNumber.initWithPartials(
                allocator,
                dual_weight.high,
                dual_weight.high_partials,
            );
        } else {
            low_weight_dual = try DualNumber.constant(allocator, 1.0, params.num_partials);
            errdefer low_weight_dual.deinit();
            high_weight_dual = try DualNumber.constant(allocator, 1.0, params.num_partials);
        }

        var low_term = low_weight_dual.mul(low_result);
        var high_term = high_weight_dual.mul(high_result);
        defer high_term.deinit();

        break :result low_term.add(high_term);
    };
    errdefer result.deinit();

    const cached = try result.clone();
    cache.put(cache_key, cached) catch {
        var mutable_cached = cached;
        mutable_cached.deinit();
    };

    return result;
}

const WmcCacheEntry = struct {
    value: f64 = 0.0,
    generation: u64 = 0,
};

pub const WmcCacheStats = struct {
    hits: u64 = 0,
    misses: u64 = 0,
    invalidations: u64 = 0,
    evictions: u64 = 0,

    pub fn hitRate(self: WmcCacheStats) f64 {
        const total = self.hits + self.misses;
        if (total == 0) return 0.0;
        return @as(f64, @floatFromInt(self.hits)) / @as(f64, @floatFromInt(total));
    }
};

pub const WmcContext = struct {
    cache: std.ArrayListUnmanaged(WmcCacheEntry),

    entry_count: usize,

    params_version: u64,

    structure_version: u64,

    cache_generation: u64,

    stats: WmcCacheStats,

    allocator: Allocator,

    manager: ?*const Manager,

    pub fn init(allocator: Allocator) WmcContext {
        return WmcContext{
            .cache = .empty,
            .entry_count = 0,
            .params_version = 0,
            .structure_version = 0,
            .cache_generation = 1,
            .stats = .{},
            .allocator = allocator,
            .manager = null,
        };
    }

    pub fn deinit(self: *WmcContext) void {
        self.cache.deinit(self.allocator);
    }

    pub fn wmcCached(
        self: *WmcContext,
        manager: *const Manager,
        bdd: Bdd,
        params: *const WmcParams,
    ) f64 {
        if (bdd.isTrue()) return 1.0;
        if (bdd.isFalse()) return 0.0;
        self.bindManager(manager);
        if (!self.ensureCapacity(manager.nodes.items.len)) {
            self.stats.misses += 1;
            return wmcWithAllocator(manager, bdd, params, self.allocator);
        }

        if (self.getCached(bdd)) |cached| {
            self.stats.hits += 1;
            return cached;
        }

        self.stats.misses += 1;
        return self.wmcHelperCached(manager, bdd, params);
    }

    fn wmcHelperCached(
        self: *WmcContext,
        manager: *const Manager,
        bdd: Bdd,
        params: *const WmcParams,
    ) f64 {
        if (bdd.isTrue()) return 1.0;
        if (bdd.isFalse()) return 0.0;

        if (self.getCached(bdd)) |cached| {
            return cached;
        }

        const node = manager.getNode(bdd);
        const weight = params.getWeight(node.var_label);

        const low_child = if (bdd.complement) node.low.neg() else node.low;
        const high_child = if (bdd.complement) node.high.neg() else node.high;

        const low_result = self.wmcHelperCached(manager, low_child, params);
        const high_result = self.wmcHelperCached(manager, high_child, params);

        const result = weight.low * low_result + weight.high * high_result;

        self.putCached(bdd, result);

        return result;
    }

    fn ensureCapacity(self: *WmcContext, node_count: usize) bool {
        const required = node_count * 2;
        if (self.cache.items.len >= required) return true;

        const old_len = self.cache.items.len;
        self.cache.ensureTotalCapacity(self.allocator, required) catch return false;
        self.cache.items.len = required;
        @memset(self.cache.items[old_len..], .{});
        return true;
    }

    fn bindManager(self: *WmcContext, manager: *const Manager) void {
        if (self.manager) |bound| {
            if (bound == manager) return;
            self.clearEntries();
        }
        self.manager = manager;
    }

    fn clearEntries(self: *WmcContext) void {
        @memset(self.cache.items, .{});
        self.entry_count = 0;
    }

    fn getCached(self: *const WmcContext, bdd: Bdd) ?f64 {
        const index = cacheIndex(bdd);
        if (index >= self.cache.items.len) return null;
        const entry = self.cache.items[index];
        if (entry.generation != self.cache_generation) return null;
        return entry.value;
    }

    fn putCached(self: *WmcContext, bdd: Bdd, value: f64) void {
        const index = cacheIndex(bdd);
        if (index >= self.cache.items.len) return;
        const was_occupied = self.cache.items[index].generation != 0;
        self.cache.items[index] = .{
            .value = value,
            .generation = self.cache_generation,
        };
        if (!was_occupied) {
            self.entry_count += 1;
        }
    }

    pub fn invalidateAll(self: *WmcContext) void {
        self.structure_version += 1;
        self.advanceGeneration();
        self.stats.invalidations += 1;
    }

    pub fn invalidateWeights(self: *WmcContext) void {
        self.params_version += 1;
        self.advanceGeneration();
        self.stats.invalidations += 1;
    }

    fn advanceGeneration(self: *WmcContext) void {
        self.cache_generation +%= 1;
        if (self.cache_generation == 0) {
            self.clearEntries();
            self.cache_generation = 1;
        }
    }

    pub fn invalidateForVars(
        self: *WmcContext,
        manager: *const Manager,
        vars: []const VarLabel,
    ) void {
        self.stats.invalidations += 1;

        var removed: usize = 0;
        for (self.cache.items, 0..) |*entry, index| {
            if (entry.generation == 0) continue;
            const bdd = bddFromCacheIndex(index);
            for (vars) |var_label| {
                if (manager.hasVariable(bdd, var_label)) {
                    entry.* = .{};
                    removed += 1;
                    self.entry_count -= 1;
                    break;
                }
            }
        }

        self.stats.evictions += removed;
    }

    pub fn trimToSize(self: *WmcContext, max_entries: usize) usize {
        const current = self.entry_count;
        if (current <= max_entries) return 0;

        const to_evict = current - max_entries;
        var evicted: usize = 0;

        for (self.cache.items) |*entry| {
            if (evicted >= to_evict) break;
            if (entry.generation != 0) {
                entry.* = .{};
                evicted += 1;
            }
        }

        self.entry_count -= evicted;
        self.stats.evictions += evicted;
        return evicted;
    }

    pub fn clear(self: *WmcContext) void {
        self.clearEntries();
        self.stats = .{};
        self.params_version = 0;
        self.structure_version = 0;
        self.cache_generation = 1;
        self.manager = null;
    }

    pub fn cacheSize(self: *const WmcContext) usize {
        return self.entry_count;
    }

    pub fn getStats(self: *const WmcContext) WmcCacheStats {
        return self.stats;
    }

    fn cacheIndex(bdd: Bdd) usize {
        return @as(usize, bdd.index) * 2 + @intFromBool(bdd.complement);
    }

    fn bddFromCacheIndex(index: usize) Bdd {
        return Bdd{
            .index = @intCast(index / 2),
            .complement = index % 2 == 1,
        };
    }
};
