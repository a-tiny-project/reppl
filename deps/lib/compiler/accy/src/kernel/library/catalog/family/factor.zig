const std = @import("std");

const descriptor_mod = @import("../root.zig");
const factor_mod = @import("../../root.zig").factor;
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const FactorQuery = query_mod.FactorQuery;

pub fn selectFactor(
    backing_allocator: std.mem.Allocator,
    query: FactorQuery,
) !?OwnedDescriptor {
    return descriptor_mod.admitSchedule(try selectFactorUnadmitted(backing_allocator, query), query.schedule);
}

fn selectFactorUnadmitted(backing_allocator: std.mem.Allocator, query: FactorQuery) !?OwnedDescriptor {
    if (query.dtype != .f32) return null;
    const threads = factorQueryThreads(query) orelse return null;
    switch (query.kind) {
        .batched_cholesky => |facts| {
            const instance = factor_mod.BatchedCholesky{
                .batch = facts.batch,
                .n = facts.n,
                .threads = threads,
                .layout = factorInstanceLayout(query.layout),
            };
            if (!factor_mod.batchedCholeskyInstanceValid(instance)) return null;
            return try (Recipe{ .batched_cholesky = instance }).describe(backing_allocator);
        },
        .batched_cholesky_solve => |facts| {
            const instance = factor_mod.BatchedCholeskySolve{
                .batch = facts.batch,
                .n = facts.n,
                .threads = threads,
                .layout = factorInstanceLayout(query.layout),
            };
            if (!factor_mod.batchedCholeskySolveInstanceValid(instance)) return null;
            return try (Recipe{ .batched_cholesky_solve = instance }).describe(backing_allocator);
        },
        .batched_inverse => |facts| {
            const instance = factor_mod.BatchedInverse{
                .batch = facts.batch,
                .n = facts.n,
                .threads = threads,
                .layout = factorInstanceLayout(query.layout),
            };
            if (!factor_mod.batchedInverseInstanceValid(instance)) return null;
            return try (Recipe{ .batched_inverse = instance }).describe(backing_allocator);
        },
    }
}

fn factorInstanceLayout(layout: query_mod.FactorTileLayout) factor_mod.TileLayout {
    return switch (layout) {
        .row_major => .row_major,
        .interleaved => .interleaved,
    };
}

fn factorQueryThreads(query: FactorQuery) ?u32 {
    if (query.schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads == 0) return null;
                return threads;
            },
        }
    }
    return 256;
}
