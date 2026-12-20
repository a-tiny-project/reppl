pub const CmpPredicate = enum {
    eq,
    ne,
    lt,
    le,
    gt,
    ge,
    slt,
    sle,
    sgt,
    sge,
    ult,
    ule,
    ugt,
    uge,

    pub fn toString(self: CmpPredicate) []const u8 {
        return @tagName(self);
    }
};

const scalar = @import("scalar.zig");
const types = @import("types.zig");

pub fn unsignedOrder(predicate: CmpPredicate, kind: types.ScalarKind) ?bool {
    return switch (predicate) {
        .ult, .ule, .ugt, .uge => true,
        .slt, .sle, .sgt, .sge => false,
        .lt, .le, .gt, .ge => if (types.scalarKindIsInteger(kind))
            types.scalarKindIsUnsignedInteger(kind)
        else
            null,
        else => null,
    };
}

pub fn resolve(predicate: CmpPredicate, kind: types.ScalarKind) CmpPredicate {
    const unsigned = unsignedOrder(predicate, kind) orelse return predicate;
    return switch (predicate) {
        .lt => if (unsigned) .ult else .slt,
        .le => if (unsigned) .ule else .sle,
        .gt => if (unsigned) .ugt else .sgt,
        .ge => if (unsigned) .uge else .sge,
        else => predicate,
    };
}

pub fn holdsInteger(predicate: CmpPredicate, kind: types.ScalarKind, lhs: i64, rhs: i64) bool {
    const bits = types.scalarBitWidth(kind);
    const lhs_bits = scalar.maskToBits(lhs, bits);
    const rhs_bits = scalar.maskToBits(rhs, bits);
    const lhs_signed = scalar.truncate(lhs, bits);
    const rhs_signed = scalar.truncate(rhs, bits);
    const unsigned = unsignedOrder(predicate, kind) orelse false;
    return switch (predicate) {
        .eq => lhs_bits == rhs_bits,
        .ne => lhs_bits != rhs_bits,
        .lt, .slt, .ult => if (unsigned) lhs_bits < rhs_bits else lhs_signed < rhs_signed,
        .le, .sle, .ule => if (unsigned) lhs_bits <= rhs_bits else lhs_signed <= rhs_signed,
        .gt, .sgt, .ugt => if (unsigned) lhs_bits > rhs_bits else lhs_signed > rhs_signed,
        .ge, .sge, .uge => if (unsigned) lhs_bits >= rhs_bits else lhs_signed >= rhs_signed,
    };
}

pub fn holdsFloat(predicate: CmpPredicate, lhs: f64, rhs: f64) ?bool {
    return switch (predicate) {
        .eq => lhs == rhs,
        .ne => lhs != rhs,
        .lt => lhs < rhs,
        .le => lhs <= rhs,
        .gt => lhs > rhs,
        .ge => lhs >= rhs,
        else => null,
    };
}

pub fn holdsBool(predicate: CmpPredicate, lhs: bool, rhs: bool) ?bool {
    return switch (predicate) {
        .eq => lhs == rhs,
        .ne => lhs != rhs,
        else => null,
    };
}
