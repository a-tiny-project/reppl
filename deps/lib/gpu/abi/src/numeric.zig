const std = @import("std");

/// A caller picks the math tier, the arithmetic contract compiled code follows, before compiling
/// for a device. Two choices exist: `exact`, the default, and `tf32_tensor`, which uses the
/// reduced-precision TF32 format on NVIDIA tensor cores. The option `tf32_tensor` is accepted only
/// for a CUDA backend, one device runtime behind the common interface, emitting PTX on a device
/// with tensor cores. Compiling fails with an error when a kernel cannot be compiled under
/// `tf32_tensor`, and the code never falls back to another tier on its own. The chosen tier is
/// hashed into the identity of the compiled artifact, so code compiled under one tier remains
/// distinct from code compiled under the other. A tier chooses arithmetic precision alone, and it
/// gives no license for algebraic rewrites that change which values are NaN, infinities or the sign
/// of zero.
pub const MathTier = enum(u8) {
    exact = 0,
    tf32_tensor = 1,

    pub fn parse(text: []const u8) ?MathTier {
        inline for (
            @typeInfo(MathTier).@"enum".field_names,
            @typeInfo(MathTier).@"enum".field_values,
        ) |field_name, field_name_value| {
            const field = .{ .name = field_name, .value = field_name_value };
            const value: MathTier = @fromBackingInt(@intCast(field.value));
            if (std.mem.eql(u8, text, @tagName(value))) return value;
        }
        return null;
    }
};

pub const FloatControlWidths = struct {
    f16: bool = false,
    f32: bool = false,
    f64: bool = false,
};

pub const FloatControlIndependence = enum(u32) {
    bit32_only = 0,
    all = 1,
    none = 2,
};

pub const FloatArithmeticProfile = enum {
    exact,
    flush_permitting,
};

pub const FloatControlFacts = struct {
    denorm_preserve: FloatControlWidths = .{},
    signed_zero_inf_nan_preserve: FloatControlWidths = .{},
    rounding_rte: FloatControlWidths = .{},
    denorm_behavior_independence: ?FloatControlIndependence = null,

    pub fn f32Profile(self: FloatControlFacts) error{CapabilityMismatch}!FloatArithmeticProfile {
        if (!self.signed_zero_inf_nan_preserve.f32) return error.CapabilityMismatch;
        return if (self.denorm_preserve.f32) .exact else .flush_permitting;
    }
};
