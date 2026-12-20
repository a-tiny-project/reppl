const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const linalg = @import("../../../root.zig").linalg;
const match_mod = @import("../../match/root.zig");
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const MatrixVectorProductQuery = query_mod.MatrixVectorProductQuery;
const MatrixVectorProductSchedule = query_mod.MatrixVectorProductSchedule;

pub fn selectMatrixVectorProduct(
    backing_allocator: std.mem.Allocator,
    query: MatrixVectorProductQuery,
) !?OwnedDescriptor {
    return descriptor_mod.admitSchedule(try selectMatrixVectorProductUnadmitted(backing_allocator, query), query.schedule);
}

fn selectMatrixVectorProductUnadmitted(backing_allocator: std.mem.Allocator, query: MatrixVectorProductQuery) !?OwnedDescriptor {
    if (query.dtype != .f32) return null;
    if (!match_mod.canonicalMatrixVectorProduct(query)) return null;
    const shape = match_mod.matrixVectorProductShape(
        query.matrix_dims,
        query.vector_dims,
        query.output_dims,
    ) orelse return null;
    const instance = matrixVectorProductFamilyInstance(shape, query.schedule) orelse return null;
    return try (Recipe{ .matrix_vector_product = instance }).describe(backing_allocator);
}

fn matrixVectorProductFamilyInstance(
    shape: match_mod.MatrixVectorProductShape,
    schedule: ?MatrixVectorProductSchedule,
) ?linalg.MatrixVectorProduct {
    var instance = linalg.MatrixVectorProduct{
        .m = shape.m,
        .k = shape.k,
        .threads = linalg.matrixVectorProductThreadsForExtents(shape.m),
    };
    if (schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads == 0) return null;
                instance.threads = threads;
            },
        }
    }
    return instance;
}
