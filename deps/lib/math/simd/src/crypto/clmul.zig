const builtin = @import("builtin");
const arm = @import("arm.zig");
const portable = @import("portable.zig");
const x86 = @import("x86.zig");
const Lowering = @import("lowering.zig").Lowering;
const loweringFor = @import("lowering.zig").loweringFor;

pub const lowering: Lowering = loweringFor(.clmul, builtin.cpu, builtin.zig_backend);

pub fn Lowered(comptime with: Lowering) type {
    if (!lowering.covers(with)) {
        @compileError("this build's " ++ @tagName(lowering) ++
            " carryless multiplication lowering does not cover " ++ @tagName(with));
    }
    return switch (with) {
        .portable => portable,
        .sse, .vex128, .vex256, .evex512 => x86.ClMul(with),
        .arm => arm,
    };
}

pub fn clMulLower(comptime D: type, a: D.Vector, b: D.Vector) D.Vector {
    if (@inComptime()) return portable.clMulLower(D, a, b);
    return Lowered(lowering).clMulLower(D, a, b);
}

pub fn clMulUpper(comptime D: type, a: D.Vector, b: D.Vector) D.Vector {
    if (@inComptime()) return portable.clMulUpper(D, a, b);
    return Lowered(lowering).clMulUpper(D, a, b);
}
