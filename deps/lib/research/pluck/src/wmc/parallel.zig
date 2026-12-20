const std = @import("std");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;

const threads_supported = builtin.os.tag != .freestanding and builtin.os.tag != .wasi and !builtin.single_threaded;

const count = @import("count.zig");
const WmcParams = count.WmcParams;

const weight_dd = @import("../weight.zig");
const WeightDD = weight_dd.WeightDD;
const Weight = weight_dd.Weight;

const runtime = @import("../runtime.zig");
const RuntimeValue = runtime.RuntimeValue;

pub const World = runtime.GuardedWorld;

pub const WeightedResult = struct {
    value: *RuntimeValue,
    probability: f64,
};

pub const DeferredCaches = struct {
    deferred: std.AutoHashMap(u64, f64),
    weighted: std.AutoHashMap(u64, f64),

    pub fn init(allocator: Allocator) DeferredCaches {
        return .{
            .deferred = std.AutoHashMap(u64, f64).init(allocator),
            .weighted = std.AutoHashMap(u64, f64).init(allocator),
        };
    }

    pub fn deinit(self: *DeferredCaches) void {
        self.weighted.deinit();
        self.deferred.deinit();
    }
};

const ParallelWmcContext = struct {
    cache_allocator: Allocator,
    worlds: []const World,
    weighted_results: []WeightedResult,
    wmc_params: *const WmcParams,
    weight_dd: *const WeightDD,
    weight_root: Weight,
};

fn parallelWmcWorker(ctx: *const ParallelWmcContext, start: usize, end: usize) void {
    var cache = std.AutoHashMap(u64, f64).init(ctx.cache_allocator);
    defer cache.deinit();

    for (start..end) |i| {
        ctx.weighted_results[i] = WeightedResult{
            .value = ctx.worlds[i].value,
            .probability = weight_dd.wmcWeightedWithCache(
                ctx.weight_dd,
                ctx.worlds[i].guard,
                ctx.weight_root,
                ctx.wmc_params,
                &cache,
            ),
        };
    }
}

pub fn computeWmcParallel(
    result_allocator: Allocator,
    cache_allocator: Allocator,
    worlds: []const World,
    wmc_params: *const WmcParams,
    weight_dd_ctx: *const WeightDD,
    weight_root: Weight,
    num_threads: ?usize,
) ![]WeightedResult {
    if (comptime !threads_supported) {
        return computeWmcSequential(result_allocator, worlds, wmc_params, weight_dd_ctx, weight_root);
    } else {
        if (worlds.len == 0) {
            return try result_allocator.alloc(WeightedResult, 0);
        }

        const weighted_results = try result_allocator.alloc(WeightedResult, worlds.len);
        errdefer result_allocator.free(weighted_results);

        const worker_count = @max(1, num_threads orelse 1);

        const ctx = ParallelWmcContext{
            .cache_allocator = cache_allocator,
            .worlds = worlds,
            .weighted_results = weighted_results,
            .wmc_params = wmc_params,
            .weight_dd = weight_dd_ctx,
            .weight_root = weight_root,
        };

        if (worker_count == 1 or worlds.len < 2) {
            parallelWmcWorker(&ctx, 0, worlds.len);
            return weighted_results;
        }

        const total_threads = @min(worker_count, worlds.len);
        const worker_threads = total_threads - 1;
        const threads = try result_allocator.alloc(std.Thread, worker_threads);
        defer result_allocator.free(threads);
        var spawned_threads: usize = 0;
        errdefer {
            for (threads[0..spawned_threads]) |thread| {
                thread.join();
            }
        }

        var start: usize = 0;
        const base_chunk_size = worlds.len / total_threads;
        const remainder = worlds.len % total_threads;

        for (threads, 0..) |*thread, i| {
            const extra: usize = if (i < remainder) 1 else 0;
            const chunk_size = base_chunk_size + extra;
            const end = start + chunk_size;
            thread.* = try std.Thread.spawn(.{}, parallelWmcWorker, .{ &ctx, start, end });
            spawned_threads += 1;
            start = end;
        }

        if (start < worlds.len) {
            parallelWmcWorker(&ctx, start, worlds.len);
        }

        for (threads) |thread| {
            thread.join();
        }

        return weighted_results;
    }
}

pub fn computeWmcSequential(
    allocator: Allocator,
    worlds: []const World,
    wmc_params: *const WmcParams,
    weight_dd_ctx: *const WeightDD,
    weight_root: Weight,
) ![]WeightedResult {
    var weighted_results = try allocator.alloc(WeightedResult, worlds.len);
    errdefer allocator.free(weighted_results);

    var cache = std.AutoHashMap(u64, f64).init(allocator);
    defer cache.deinit();

    for (worlds, 0..) |world, i| {
        weighted_results[i] = WeightedResult{
            .value = world.value,
            .probability = weight_dd.wmcWeightedWithCache(weight_dd_ctx, world.guard, weight_root, wmc_params, &cache),
        };
    }
    return weighted_results;
}
