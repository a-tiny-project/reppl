const descriptor_mod = @import("../../root.zig");
const linalg = @import("../../../root.zig").linalg;
const match_mod = @import("../../match/root.zig");
const query_mod = descriptor_mod;

const Descriptor = descriptor_mod.Descriptor;
const MatrixProductQuery = query_mod.MatrixProductQuery;

pub fn selectMatrixProduct(query: MatrixProductQuery) ?Descriptor {
    if (!match_mod.canonicalMatrixProduct(query)) return null;
    const shape = match_mod.matrixProductShape(
        query.lhs_dims,
        query.rhs_dims,
        query.output_dims,
    ) orelse return null;
    if (matches(query, shape, linalg.matrix_product_4x16x8_f32)) {
        return of(linalg.MatrixProduct4x16x8F32);
    }
    if (matches(query, shape, linalg.matrix_product_4x16x8_thread_blocks_4x2_f32)) {
        return of(linalg.MatrixProduct4x16x8ThreadBlocks4x2F32);
    }
    return null;
}

fn matches(
    query: MatrixProductQuery,
    shape: match_mod.MatrixProductShape,
    instance: linalg.MatrixProduct,
) bool {
    if (query.dtype != instance.dtype or shape.m != instance.m or shape.n != instance.n or
        shape.k != instance.k) return false;
    const requested = query.schedule orelse return true;
    return switch (requested) {
        .thread_blocks => |threads| threads.x == instance.threads.x and
            threads.y == instance.threads.y,
    };
}

fn of(comptime Entry: type) Descriptor {
    return .{ .name = Entry.name, .metadata = Entry.metadata };
}
