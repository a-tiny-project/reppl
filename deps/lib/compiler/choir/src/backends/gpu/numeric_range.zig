const std = @import("std");
const ir = @import("core");
const arith = @import("dialects").arith;

pub const IntegerType = struct {
    bits: u7,
    signed: bool,

    pub fn limits(self: IntegerType) Integer {
        std.debug.assert(self.bits > 0 and self.bits <= 64);
        const upper: i256 = @as(i256, 1) << @intCast(self.bits - @as(u7, @intFromBool(self.signed)));
        return .{ .lower = if (self.signed) -upper else 0, .upper = upper - 1 };
    }
};

pub const Binary = enum { add, sub, mul, min, max };

pub const Integer = struct {
    lower: i256,
    upper: i256,

    pub fn fits(self: Integer, target: IntegerType) bool {
        const bounds = target.limits();
        return self.lower <= self.upper and self.lower >= bounds.lower and self.upper <= bounds.upper;
    }

    pub fn binary(a: Integer, b: Integer, operation: Binary, target: IntegerType) ?Integer {
        if (a.lower > a.upper or b.lower > b.upper) return null;
        const result: Integer = switch (operation) {
            .add => .{
                .lower = std.math.add(i256, a.lower, b.lower) catch return null,
                .upper = std.math.add(i256, a.upper, b.upper) catch return null,
            },
            .sub => .{
                .lower = std.math.sub(i256, a.lower, b.upper) catch return null,
                .upper = std.math.sub(i256, a.upper, b.lower) catch return null,
            },
            .mul => blk: {
                const products = [_]i256{
                    std.math.mul(i256, a.lower, b.lower) catch return null,
                    std.math.mul(i256, a.lower, b.upper) catch return null,
                    std.math.mul(i256, a.upper, b.lower) catch return null,
                    std.math.mul(i256, a.upper, b.upper) catch return null,
                };
                var lo = products[0];
                var hi = products[0];
                for (products[1..]) |product| {
                    lo = @min(lo, product);
                    hi = @max(hi, product);
                }
                break :blk .{ .lower = lo, .upper = hi };
            },
            .min => .{ .lower = @min(a.lower, b.lower), .upper = @min(a.upper, b.upper) },
            .max => .{ .lower = @max(a.lower, b.lower), .upper = @max(a.upper, b.upper) },
        };
        return if (result.fits(target)) result else null;
    }

    pub fn dividePositive(self: Integer, divisor: i256) ?Integer {
        if (self.lower < 0 or divisor <= 0 or self.lower > self.upper) return null;
        return .{ .lower = @divTrunc(self.lower, divisor), .upper = @divTrunc(self.upper, divisor) };
    }

    pub fn remainderPositive(self: Integer, divisor: i256) ?Integer {
        if (self.lower < 0 or divisor <= 0 or self.lower > self.upper) return null;
        return .{ .lower = 0, .upper = @min(self.upper, divisor - 1) };
    }

    pub fn bitAnd(a: Integer, b: Integer) ?Integer {
        if (a.lower > a.upper or b.lower > b.upper) return null;
        if (a.lower < 0 and b.lower < 0) return null;
        const upper = if (a.lower < 0) b.upper else if (b.lower < 0) a.upper else @min(a.upper, b.upper);
        return .{ .lower = 0, .upper = upper };
    }

    pub fn withinExtent(self: Integer, extent: u64) bool {
        return extent > 0 and self.lower >= 0 and self.lower <= self.upper and self.upper < @as(i256, extent);
    }

    pub fn exactlyRepresentable(self: Integer, target: arith.ScalarKind) bool {
        const precision = integerPrecision(target) orelse return false;
        const limit: i256 = @as(i256, 1) << precision;
        if (self.lower > self.upper) return false;
        if (self.lower >= -limit and self.upper <= limit) return true;
        if (self.lower != self.upper) return false;
        const integer = std.math.cast(i128, self.lower) orelse return false;
        const rounded = integerFloat(integer, target) orelse return false;
        return std.math.isFinite(rounded) and integerFromIntegral(rounded) == self.lower;
    }

    pub fn toFloat(self: Integer, target: arith.ScalarKind) ?Floating {
        if (self.lower > self.upper) return null;
        const lo = std.math.cast(i128, self.lower) orelse return null;
        const hi = std.math.cast(i128, self.upper) orelse return null;
        return Floating.hull(Floating.exact(integerFloat(lo, target) orelse return null), Floating.exact(integerFloat(hi, target) orelse return null));
    }
};

pub fn integerPrecision(kind: arith.ScalarKind) ?u7 {
    return switch (kind) {
        .f16 => 11,
        .bf16 => 8,
        .f32 => 24,
        .f64 => 53,
        else => null,
    };
}

fn integerFromIntegral(value: f64) i256 {
    if (@abs(value) < 0x1p127) return @as(i128, @intFromFloat(value));
    return @as(i256, @as(i128, @intFromFloat(value / 4))) * 4;
}

fn integerFloat(value: i128, target: arith.ScalarKind) ?f64 {
    return switch (target) {
        .f16 => @as(f16, @floatFromInt(value)),
        .bf16 => if (value == std.math.minInt(i128)) null else arith.scalar.integerBfloat(value),
        .f32 => @as(f32, @floatFromInt(value)),
        .f64 => @floatFromInt(value),
        else => null,
    };
}

pub const Floating = struct {
    lower: f64,
    upper: f64,
    lower_inclusive: bool = true,
    upper_inclusive: bool = true,
    has_numeric: bool = true,
    may_nan: bool = false,
    may_negative_inf: bool = false,
    may_positive_inf: bool = false,
    integral_when_finite: bool = false,

    pub fn unknown() Floating {
        return .{
            .lower = -std.math.inf(f64),
            .upper = std.math.inf(f64),
            .may_nan = true,
            .may_negative_inf = true,
            .may_positive_inf = true,
        };
    }

    pub fn exact(value: f64) Floating {
        return .{
            .lower = if (std.math.isNan(value)) 0 else value,
            .upper = if (std.math.isNan(value)) 0 else value,
            .has_numeric = !std.math.isNan(value),
            .may_nan = std.math.isNan(value),
            .may_negative_inf = value == -std.math.inf(f64),
            .may_positive_inf = value == std.math.inf(f64),
            .integral_when_finite = !std.math.isFinite(value) or @trunc(value) == value,
        };
    }

    pub fn finite(self: Floating) bool {
        return self.has_numeric and !self.may_nan and !self.may_negative_inf and !self.may_positive_inf and
            std.math.isFinite(self.lower) and std.math.isFinite(self.upper) and
            (self.lower < self.upper or (self.lower == self.upper and self.lower_inclusive and self.upper_inclusive));
    }

    pub fn hull(a: Floating, b: Floating) Floating {
        var result = a;
        if (b.has_numeric) {
            if (a.has_numeric) {
                result.lower = @min(a.lower, b.lower);
                result.upper = @max(a.upper, b.upper);
                result.lower_inclusive = if (a.lower == b.lower) a.lower_inclusive or b.lower_inclusive else if (a.lower < b.lower) a.lower_inclusive else b.lower_inclusive;
                result.upper_inclusive = if (a.upper == b.upper) a.upper_inclusive or b.upper_inclusive else if (a.upper > b.upper) a.upper_inclusive else b.upper_inclusive;
            } else {
                result.lower = b.lower;
                result.upper = b.upper;
                result.lower_inclusive = b.lower_inclusive;
                result.upper_inclusive = b.upper_inclusive;
            }
        }
        result.has_numeric = a.has_numeric or b.has_numeric;
        result.may_nan = a.may_nan or b.may_nan;
        result.may_negative_inf = a.may_negative_inf or b.may_negative_inf;
        result.may_positive_inf = a.may_positive_inf or b.may_positive_inf;
        result.integral_when_finite = a.integral_when_finite and b.integral_when_finite;
        return result;
    }

    pub fn minMaxNumber(a: Floating, b: Floating, maximum: bool) Floating {
        var result = Floating.exact(std.math.nan(f64));
        result.may_nan = a.may_nan and b.may_nan;
        result.integral_when_finite = a.integral_when_finite and b.integral_when_finite;
        if (a.has_numeric and b.has_numeric) {
            result.has_numeric = true;
            result.lower = if (maximum) @max(a.lower, b.lower) else @min(a.lower, b.lower);
            result.upper = if (maximum) @max(a.upper, b.upper) else @min(a.upper, b.upper);
            result.lower_inclusive = if (a.lower == b.lower)
                if (maximum) a.lower_inclusive and b.lower_inclusive else a.lower_inclusive or b.lower_inclusive
            else if ((a.lower > b.lower) == maximum)
                a.lower_inclusive
            else
                b.lower_inclusive;
            result.upper_inclusive = if (a.upper == b.upper)
                if (maximum) a.upper_inclusive or b.upper_inclusive else a.upper_inclusive and b.upper_inclusive
            else if ((a.upper > b.upper) == maximum)
                a.upper_inclusive
            else
                b.upper_inclusive;
        }
        if (a.may_nan and b.has_numeric) {
            var bypass = b;
            bypass.may_nan = false;
            result = hull(result, bypass);
        }
        if (b.may_nan and a.has_numeric) {
            var bypass = a;
            bypass.may_nan = false;
            result = hull(result, bypass);
        }
        result.may_nan = a.may_nan and b.may_nan;
        result.may_negative_inf = result.has_numeric and result.lower == -std.math.inf(f64);
        result.may_positive_inf = result.has_numeric and result.upper == std.math.inf(f64);
        return result;
    }

    pub fn floor(self: Floating) Floating {
        var result = self;
        result.lower = @floor(self.lower);
        result.upper = @floor(self.upper);
        result.lower_inclusive = true;
        result.upper_inclusive = self.upper_inclusive or @floor(self.upper) != self.upper;
        result.integral_when_finite = true;
        return result;
    }

    pub fn trunc(self: Floating) Floating {
        var result = self;
        result.lower = @trunc(self.lower);
        result.upper = @trunc(self.upper);
        result.lower_inclusive = self.lower_inclusive or self.lower >= 0 or @trunc(self.lower) != self.lower;
        result.upper_inclusive = self.upper_inclusive or self.upper <= 0 or @trunc(self.upper) != self.upper;
        result.integral_when_finite = true;
        return result;
    }

    pub fn abs(self: Floating) Floating {
        var result = self;
        result.lower = if (self.lower <= 0 and self.upper >= 0) 0 else @min(@abs(self.lower), @abs(self.upper));
        result.upper = @max(@abs(self.lower), @abs(self.upper));
        result.may_negative_inf = false;
        result.may_positive_inf = self.may_negative_inf or self.may_positive_inf;
        result.lower_inclusive = true;
        result.upper_inclusive = true;
        return result;
    }

    pub fn toInteger(self: Floating, target: IntegerType) ?Integer {
        if (!self.finite() or @abs(self.lower) > 0x1p128 or @abs(self.upper) > 0x1p128) return null;
        if (self.integral_when_finite) {
            const result = self.integralBounds() orelse return null;
            return if (result.fits(target)) result else null;
        }
        var result = Integer{
            .lower = integerFromIntegral(@trunc(self.lower)),
            .upper = integerFromIntegral(@trunc(self.upper)),
        };
        if (!self.lower_inclusive and self.lower < 0 and @trunc(self.lower) == self.lower) result.lower += 1;
        if (!self.upper_inclusive and self.upper > 0 and @trunc(self.upper) == self.upper) result.upper -= 1;
        return if (result.fits(target)) result else null;
    }

    fn integralBounds(self: Floating) ?Integer {
        if (!self.finite() or !self.integral_when_finite or @abs(self.lower) > 0x1p128 or @abs(self.upper) > 0x1p128) return null;
        var result = Integer{ .lower = integerFromIntegral(@ceil(self.lower)), .upper = integerFromIntegral(@floor(self.upper)) };
        if (!self.lower_inclusive and @ceil(self.lower) == self.lower) result.lower += 1;
        if (!self.upper_inclusive and @floor(self.upper) == self.upper) result.upper -= 1;
        return if (result.lower <= result.upper) result else null;
    }

    pub fn includingFlushToZero(self: Floating, kind: arith.ScalarKind) Floating {
        const minimum: f64 = switch (kind) {
            .f16 => 0x1p-14,
            .bf16, .f32 => 0x1p-126,
            .f64 => 0x1p-1022,
            else => return self,
        };
        var result = self;
        if (result.lower > 0 and result.lower < minimum) {
            result.lower = 0;
            result.lower_inclusive = true;
        }
        if (result.upper < 0 and result.upper > -minimum) {
            result.upper = 0;
            result.upper_inclusive = true;
        }
        return result;
    }

    pub fn binary(original_a: Floating, original_b: Floating, operation: Binary, kind: arith.ScalarKind, policy: ir.interfaces.effects.ArithmeticPolicy) ?Floating {
        const a = if (policy.subnormals == .flush_permitted) original_a.includingFlushToZero(kind) else original_a;
        const b = if (policy.subnormals == .flush_permitted) original_b.includingFlushToZero(kind) else original_b;
        if (!policy.permitsFloatingValues() or policy.shader != .strict) return null;
        if (operation == .min or operation == .max) return minMaxNumber(a, b, operation == .max);
        if (!a.finite() or !b.finite()) return null;
        if (a.integralBounds()) |integers_a| {
            if (b.integralBounds()) |integers_b| {
                if (Integer.binary(integers_a, integers_b, operation, .{ .bits = 64, .signed = true })) |integers| {
                    if (integers.exactlyRepresentable(kind)) return integers.toFloat(kind);
                }
            }
        }
        if (kind == .f32 and policy.f32_basic != .strict) return null;
        if (kind != .f32 and kind != .f64) return null;
        const bounds: struct { f64, f64 } = switch (operation) {
            .add => .{ a.lower + b.lower, a.upper + b.upper },
            .sub => .{ a.lower - b.upper, a.upper - b.lower },
            .mul => blk: {
                const products = [_]f64{ a.lower * b.lower, a.lower * b.upper, a.upper * b.lower, a.upper * b.upper };
                var lo = products[0];
                var hi = products[0];
                for (products[1..]) |product| {
                    lo = @min(lo, product);
                    hi = @max(hi, product);
                }
                break :blk .{ lo, hi };
            },
            else => unreachable,
        };
        var lo = std.math.nextAfter(f64, bounds[0], -std.math.inf(f64));
        var hi = std.math.nextAfter(f64, bounds[1], std.math.inf(f64));
        if (kind == .f32) {
            lo = std.math.nextAfter(f32, @floatCast(lo), -std.math.inf(f32));
            hi = std.math.nextAfter(f32, @floatCast(hi), std.math.inf(f32));
        }
        const minimum: f64 = if (kind == .f32) 0x1p-126 else 0x1p-1022;
        if (lo > 0 and lo < minimum) lo = 0;
        if (hi < 0 and hi > -minimum) hi = 0;
        return .{
            .lower = lo,
            .upper = hi,
            .may_negative_inf = lo == -std.math.inf(f64),
            .may_positive_inf = hi == std.math.inf(f64),
            .integral_when_finite = a.integral_when_finite and b.integral_when_finite,
        };
    }
};

pub const Coordinate = struct {
    stride: i64,
    extent: i64,
    elements: i64,

    pub fn init(dimensions: []const i64, axis: usize, index_bits: u7) ?Coordinate {
        if (axis >= dimensions.len or (index_bits != 32 and index_bits != 64)) return null;
        const limit = @min(std.math.maxInt(i64), (IntegerType{ .bits = index_bits, .signed = false }).limits().upper);
        var elements: i256 = 1;
        var stride: i256 = 1;
        for (dimensions, 0..) |extent, position| {
            if (extent <= 0) return null;
            elements = std.math.mul(i256, elements, extent) catch return null;
            if (elements > limit) return null;
            if (position > axis) {
                stride = std.math.mul(i256, stride, extent) catch return null;
                if (stride > limit) return null;
            }
        }
        return .{ .stride = @intCast(stride), .extent = dimensions[axis], .elements = @intCast(elements) };
    }
};

pub const Goal = union(enum) {
    nonzero,
    quotient_representable: struct { dividend: *ir.Value, signed: ?bool = null },
    shift_count: struct { width: u7 },
    conversion_representable: struct { destination: arith.ScalarKind },
    exact_integer_to_float: struct { destination: arith.ScalarKind },
    index_within_extent: struct { extent: u64 },
};

pub const Query = struct {
    goal: Goal,
    value: *ir.Value,
    source: arith.ScalarKind,
    destination: ?arith.ScalarKind,
    profile: [ir.interfaces.effects.ArithmeticPolicy.canonical_len]u8,
    target_index_bits: u7,
    root: *ir.Operation,
    index_context: union(enum) {
        whole_tensor,
        scalar: struct { index: *ir.Value, mapping: u64 },
    },
    control: *ir.Block,
    generation: u64,

    pub fn eql(a: Query, b: Query) bool {
        return std.meta.eql(a, b);
    }

    pub fn hash(self: Query) u64 {
        var hasher = std.hash.Wyhash.init(0);
        std.hash.autoHash(&hasher, self);
        return hasher.final();
    }
};

fn oracleFloat(value: std.json.Value) !f64 {
    return switch (value) {
        .string => |word| if (std.mem.eql(u8, word, "nan")) std.math.nan(f64) else if (std.mem.eql(u8, word, "inf")) std.math.inf(f64) else if (std.mem.eql(u8, word, "-inf")) -std.math.inf(f64) else error.InvalidOracleFloat,
        .object => |object| if (object.get("integer")) |integer|
            try std.fmt.parseFloat(f64, integer.string)
        else
            (try std.fmt.parseFloat(f64, object.get("numerator").?.string)) / (try std.fmt.parseFloat(f64, object.get("denominator").?.string)),
        else => error.InvalidOracleFloat,
    };
}

fn oracleInteger(value: std.json.Value) !i256 {
    return switch (value) {
        .integer => |integer| integer,
        .string => |word| try std.fmt.parseInt(i256, word, 10),
        .object => |object| if (object.get("integer")) |integer|
            try std.fmt.parseInt(i256, integer.string, 10)
        else
            std.math.divExact(i256, try std.fmt.parseInt(i256, object.get("numerator").?.string, 10), try std.fmt.parseInt(i256, object.get("denominator").?.string, 10)),
        else => error.InvalidOracleInteger,
    };
}

fn oracleIntegerType(name: []const u8) !IntegerType {
    return .{ .bits = try std.fmt.parseInt(u7, name[1..], 10), .signed = name[0] == 'i' };
}
