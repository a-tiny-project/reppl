const std = @import("std");
const arith = @import("dialects").arith;
const ScalarKind = arith.ScalarKind;

pub const Target = enum { ptx, spirv, metal, wgsl };

pub fn indexLayout(target: Target) @import("core").interfaces.EvalContext.IndexLayout {
    return switch (target) {
        .ptx => .{ .word = .u64, .for_order = .signed },
        .spirv, .metal, .wgsl => .{ .word = .u32, .for_order = .unsigned },
    };
}

pub fn indexKind(target: Target) ScalarKind {
    return arith.types.physicalKind(.index, indexLayout(target));
}

pub fn narrowIntegerBits(kind: ScalarKind) ?u5 {
    if (!arith.scalarKindIsInteger(kind)) return null;
    return std.math.cast(u5, arith.scalarBitWidth(kind));
}

pub fn scalarByteSize(target: Target, kind: ScalarKind) u32 {
    return switch (kind) {
        .bool, .i8, .u8 => 1,
        .i16, .u16, .f16, .bf16 => 2,
        .i32, .u32, .f32 => 4,
        .i64, .u64, .f64 => 8,
        .index => scalarByteSize(target, indexKind(target)),
    };
}
