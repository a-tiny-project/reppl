const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const linalg = @import("../../../root.zig").linalg;
const match_mod = @import("../../match/root.zig");
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const BatchedMatrixProductQuery = query_mod.BatchedMatrixProductQuery;
const BatchedMatrixProductSchedule = query_mod.BatchedMatrixProductSchedule;

pub fn selectBatchedMatrixProduct(
    backing_allocator: std.mem.Allocator,
    query: BatchedMatrixProductQuery,
) !?OwnedDescriptor {
    return descriptor_mod.admitSchedule(try selectBatchedMatrixProductUnadmitted(backing_allocator, query), query.schedule);
}

fn selectBatchedMatrixProductUnadmitted(backing_allocator: std.mem.Allocator, query: BatchedMatrixProductQuery) !?OwnedDescriptor {
    if (query.dtype != .f32) return null;
    if (!match_mod.canonicalBatchedMatrixProduct(query)) return null;
    const shape = match_mod.batchedMatrixProductShape(
        query.lhs_dims,
        query.rhs_dims,
        query.output_dims,
    ) orelse return null;
    const instance = batchedMatrixProductFamilyInstance(shape, query.schedule) orelse return null;
    return try (Recipe{ .batched_matrix_product = instance }).describe(backing_allocator);
}

fn batchedMatrixProductFamilyInstance(
    shape: match_mod.BatchedMatrixProductShape,
    schedule: ?BatchedMatrixProductSchedule,
) ?linalg.BatchedMatrixProduct {
    var instance = linalg.BatchedMatrixProduct{
        .batch = shape.batch,
        .m = shape.m,
        .n = shape.n,
        .k = shape.k,
        .threads = linalg.batchedMatrixProductThreadsForExtents(shape.batch, shape.m, shape.n),
    };
    if (schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads.x == 0 or threads.y == 0 or threads.z == 0) return null;
                instance.threads = threads;
            },
        }
    }
    return instance;
}
