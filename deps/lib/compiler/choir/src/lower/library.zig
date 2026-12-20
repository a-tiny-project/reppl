const std = @import("std");
const ir = @import("core");

pub const Profile = ir.interfaces.effects.ArithmeticPolicy.Library;

pub const coremath_commit = "ff2f71f635e95d395a6646b7e7b2c72e7b03a5d8";

pub const coremath_binary64 = "binary64 correctly rounded (RN ties-even, gradual underflow), " ++
    "NaN 0x7ff8000000000000, CORE-MATH " ++ coremath_commit;

pub const Function = enum { exp, log, log1p, expm1, sin, cos, tan, tanh, exp2, log2, pow, atan2 };

pub const Format = enum { f32, f64 };

pub const coremath = [_]Function{ .exp, .log, .log1p, .expm1, .sin, .cos };

pub const coremath_symbols = blk: {
    var names: [coremath.len][]const u8 = undefined;
    for (coremath, 0..) |function, index| names[index] = "coremath_" ++ @tagName(function);
    break :blk names;
};

pub const Choice = union(enum) {
    symbol: []const u8,
    refused: []const u8,
};

pub fn choose(function: Function, format: Format, profile: Profile) Choice {
    return switch (profile) {
        .hardware => hardware(function, format),
        .correctly_rounded => if (format == .f64) correctlyRounded(function) else .{
            .refused = "library.correctly_rounded: binary32 has no correctly rounded library",
        },
    };
}

pub fn classify(operation_name: []const u8) ?Function {
    if (!std.mem.startsWith(u8, operation_name, "arith.")) return null;
    return std.meta.stringToEnum(Function, operation_name["arith.".len..]);
}

pub fn covers(function: Function) bool {
    return std.mem.indexOfScalar(Function, &coremath, function) != null;
}

fn correctlyRounded(function: Function) Choice {
    inline for (coremath, coremath_symbols) |covered, name| {
        if (function == covered) return .{ .symbol = name };
    }
    return .{ .refused = "library.correctly_rounded: CORE-MATH supplies only binary64 " ++
        "exp, log, log1p, expm1, sin and cos" };
}

fn hardware(function: Function, format: Format) Choice {
    return switch (format) {
        .f64 => .{ .symbol = @tagName(function) },
        .f32 => switch (function) {
            .log1p, .expm1 => .{ .refused = "library.hardware: log1p and expm1 require binary64" },
            inline else => |tag| .{ .symbol = @tagName(tag) ++ "f" },
        },
    };
}
