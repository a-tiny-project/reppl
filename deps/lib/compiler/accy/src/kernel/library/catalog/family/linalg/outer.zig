const std = @import("std");

const descriptor_mod = @import("../../root.zig");
const linalg = @import("../../../root.zig").linalg;
const match_mod = @import("../../match/root.zig");
const query_mod = descriptor_mod;

const OwnedDescriptor = descriptor_mod.OwnedDescriptor;
const Recipe = descriptor_mod.Recipe;
const OuterProductQuery = query_mod.OuterProductQuery;
const OuterProductSchedule = query_mod.OuterProductSchedule;

pub fn selectOuterProduct(
    backing_allocator: std.mem.Allocator,
    query: OuterProductQuery,
) !?OwnedDescriptor {
    return descriptor_mod.admitSchedule(try selectOuterProductUnadmitted(backing_allocator, query), query.schedule);
}

fn selectOuterProductUnadmitted(backing_allocator: std.mem.Allocator, query: OuterProductQuery) !?OwnedDescriptor {
    if (query.dtype != .f32) return null;
    if (!match_mod.canonicalOuterProduct(query)) return null;
    const shape = match_mod.outerProductShape(
        query.lhs_dims,
        query.rhs_dims,
        query.output_dims,
    ) orelse return null;
    const instance = outerProductFamilyInstance(shape, query.schedule) orelse return null;
    return try (Recipe{ .outer_product = instance }).describe(backing_allocator);
}

fn outerProductFamilyInstance(
    shape: match_mod.OuterProductShape,
    schedule: ?OuterProductSchedule,
) ?linalg.OuterProduct {
    var instance = linalg.OuterProduct{
        .m = shape.m,
        .n = shape.n,
        .threads = linalg.outerProductThreadsForExtents(shape.m, shape.n),
    };
    if (schedule) |requested| {
        switch (requested) {
            .thread_blocks => |threads| {
                if (threads.x == 0 or threads.y == 0) return null;
                instance.threads = threads;
            },
        }
    }
    return instance;
}
