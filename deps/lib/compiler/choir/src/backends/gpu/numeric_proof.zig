const std = @import("std");
const Sequence64 = @import("work").parallel.Sequence64;
const ir = @import("core");
const arith = @import("dialects").arith;
const facts = ir.interfaces.effects;

pub const ranges = @import("numeric_range.zig");
pub const mapping = @import("numeric_mapping.zig");
pub const Goal = ranges.Goal;
pub const Query = ranges.Query;

pub const Error = error{RecipeBudgetExceeded};
pub const max_recipe_nodes = 128;
var generations: Sequence64 = .init(0);

fn freshFrom(counter: *Sequence64) error{WorkOverflow}!u64 {
    const value = counter.take() orelse return error.WorkOverflow;
    if (value == 0 or value == std.math.maxInt(u64)) return error.WorkOverflow;
    return value;
}

pub fn freshGeneration() error{WorkOverflow}!u64 {
    return freshFrom(&generations);
}

pub const Domain = struct {
    requirement: facts.RequirementKind,
    bits: u7,
    signed: bool,
    dividend: ?*ir.Value = null,
    source: ?arith.ScalarKind = null,
};

pub const Recipe = struct {
    values: [max_recipe_nodes]*ir.Value = undefined,
    len: usize = 0,

    pub fn interior(self: *const Recipe) []const *ir.Value {
        return self.values[0..self.len];
    }

    pub fn contains(self: *const Recipe, value: *ir.Value) bool {
        for (self.interior()) |known| if (known == value) return true;
        return false;
    }

    pub fn add(self: *Recipe, value: *ir.Value) Error!void {
        if (self.contains(value)) return;
        if (self.len == self.values.len) return error.RecipeBudgetExceeded;
        self.values[self.len] = value;
        self.len += 1;
    }
    pub fn merge(self: *Recipe, other: Recipe) Error!void {
        for (other.interior()) |value| try self.add(value);
    }
};

pub fn Evidence(comptime T: type) type {
    return struct {
        value: T,
        dependencies: Recipe = .{},
    };
}

pub fn queryWorkspaceBound() u64 {
    const Number = @import("numeric_range_ir.zig").Number;
    return max_recipe_nodes * 8 * (@sizeOf(Evidence(Number)) + @sizeOf(Recipe));
}

pub fn Solver(comptime Language: type) type {
    return struct {
        const Self = @This();
        const kind = Language.kind;
        const int = Language.int;
        const float = Language.float;
        const is = Language.is;
        recipe: *Recipe,

        pub fn proveQuery(query: Query, recipe: *Recipe) Error!bool {
            return @import("numeric_range_ir.zig").Solver(Language).prove(query, recipe);
        }

        pub fn proveTypedQuery(query: Query, recipe: *Recipe) Error!bool {
            return @import("numeric_range_ir.zig").Solver(Language).proveTyped(query, recipe);
        }

        pub fn prove(value: *ir.Value, domain: Domain, recipe: *Recipe) Error!bool {
            recipe.len = 0;
            var dependencies: Recipe = .{};
            var self = Self{ .recipe = &dependencies };
            if (try self.rawProves(value, domain)) {
                recipe.* = dependencies;
                return true;
            }
            if (domain.requirement == .conversion_representable) {
                var remaining: usize = max_recipe_nodes;
                if (try floatBounds(value, &remaining)) |bounds| {
                    if (arith.scalar.floatToInt(bounds.value.lo, domain.bits, domain.signed) != null and
                        arith.scalar.floatToInt(bounds.value.hi, domain.bits, domain.signed) != null)
                    {
                        recipe.* = bounds.dependencies;
                        return true;
                    }
                }
            }
            return false;
        }

        fn guarded(predicate: *ir.Value, value: *ir.Value, domain: Domain, remaining: *usize) Error!?Recipe {
            var dependencies: Recipe = .{};
            var self = Self{ .recipe = &dependencies };
            if (!try self.rawGuarded(predicate, value, domain, remaining)) return null;
            return dependencies;
        }

        fn guardedFloatBounds(predicate: *ir.Value, value: *ir.Value, remaining: *usize) Error!?Evidence(FloatBounds) {
            var dependencies: Recipe = .{};
            var self = Self{ .recipe = &dependencies };
            const bounds = (try self.rawGuardedFloatBounds(predicate, value, remaining)) orelse return null;
            return .{ .value = bounds, .dependencies = dependencies };
        }

        fn defining(value: *ir.Value) ?*ir.Operation {
            return if (value.getDefiningOp()) |op| @ptrCast(@alignCast(op)) else null;
        }
        fn literalSafe(value: *ir.Value, domain: Domain) Error!?Recipe {
            if (domain.requirement == .conversion_representable) {
                const number = (try float(value)) orelse return null;
                if (arith.scalar.floatToInt(number.value, domain.bits, domain.signed) == null) return null;
                return number.dependencies;
            }
            var number = (try int(value)) orelse return null;
            const raw = number.value;
            const safe = switch (domain.requirement) {
                .nonzero => arith.scalar.maskToBits(raw, domain.bits) != 0,
                .in_bounds => arith.scalar.shiftCount(raw, domain.bits) != null,
                .quotient_representable => blk: {
                    if (arith.scalar.truncate(raw, domain.bits) != -1) break :blk true;
                    const lhs = (try int(domain.dividend.?)) orelse return null;
                    if (@as(i128, arith.scalar.truncate(lhs.value, domain.bits)) == arith.scalar.intLimits(domain.bits).min) return null;
                    try number.dependencies.merge(lhs.dependencies);
                    break :blk true;
                },
                else => false,
            };
            return if (safe) number.dependencies else null;
        }

        fn rawProves(self: *Self, value: *ir.Value, domain: Domain) Error!bool {
            var pending: [max_recipe_nodes]*ir.Value = undefined;
            pending[0] = value;
            var count: usize = 1;
            var remaining: usize = max_recipe_nodes;
            while (count != 0) {
                if (remaining == 0) return error.RecipeBudgetExceeded;
                remaining -= 1;
                count -= 1;
                const current = pending[count];
                try self.recipe.add(current);
                if (Language.transparent(current)) |source| {
                    pending[count] = source;
                    count += 1;
                    continue;
                }
                if (try literalSafe(current, domain)) |dependencies| {
                    try self.recipe.merge(dependencies);
                    continue;
                }
                const op = defining(current) orelse return false;
                if (domain.requirement == .in_bounds and !domain.signed and
                    is(op.name.name, "arith", &.{"min"}) and op.getNumOperands() == 2)
                {
                    if ((try literalSafe(op.getOperand(0).?, domain)) orelse (try literalSafe(op.getOperand(1).?, domain))) |dependencies| {
                        try self.recipe.merge(dependencies);
                        continue;
                    }
                }
                if (!is(op.name.name, "arith", &.{"select"}) or op.getNumOperands() != 3) return false;
                const predicate = op.getOperand(0).?;
                const yes = op.getOperand(1).?;
                const no = op.getOperand(2).?;
                if (try guarded(predicate, yes, domain, &remaining)) |guard| {
                    if (try literalSafe(no, domain)) |fallback| {
                        try self.recipe.merge(guard);
                        try self.recipe.merge(fallback);
                        continue;
                    }
                }
                if (count + 2 > pending.len) return error.RecipeBudgetExceeded;
                pending[count] = yes;
                pending[count + 1] = no;
                count += 2;
            }
            return true;
        }

        const Compare = struct { predicate: arith.CmpPredicate, lhs: *ir.Value, rhs: *ir.Value };
        fn compare(_: *Self, value: *ir.Value) ?Compare {
            const op = defining(value) orelse return null;
            if (!is(op.name.name, "arith", &.{"cmp"}) or op.getNumOperands() != 2) return null;
            if (!op.getOperand(0).?.type.eql(op.getOperand(1).?.type) or kind(value.type) != .bool) {
                return null;
            }
            return .{
                .predicate = Language.predicate(op) orelse return null,
                .lhs = op.getOperand(0).?,
                .rhs = op.getOperand(1).?,
            };
        }

        fn integerCompare(
            self: *Self,
            value: *ir.Value,
            predicate: arith.CmpPredicate,
            operand: *ir.Value,
            literal: i64,
        ) Error!?Recipe {
            const cmp = self.compare(value) orelse return null;
            if (cmp.predicate != predicate or cmp.lhs != operand) return null;
            var bound = (try int(cmp.rhs)) orelse return null;
            if (bound.value != literal) return null;
            try bound.dependencies.add(value);
            return bound.dependencies;
        }

        fn unsignedBelow(self: *Self, value: *ir.Value, operand: *ir.Value, bits: u7) Error!?Recipe {
            const cmp = self.compare(value) orelse return null;
            if (cmp.predicate != .ult or cmp.lhs != operand) return null;
            var bound = (try int(cmp.rhs)) orelse return null;
            if (arith.scalar.maskToBits(bound.value, bits) > bits) return null;
            try bound.dependencies.add(value);
            return bound.dependencies;
        }

        fn rawGuarded(self: *Self, predicate: *ir.Value, value: *ir.Value, domain: Domain, remaining: *usize) Error!bool {
            var pending: [max_recipe_nodes]*ir.Value = undefined;
            pending[0] = predicate;
            var count: usize = 1;
            var lower = false;
            var upper = false;
            while (count != 0) {
                if (remaining.* == 0) return error.RecipeBudgetExceeded;
                remaining.* -= 1;
                count -= 1;
                const condition = pending[count];
                const op = defining(condition) orelse continue;
                if (is(op.name.name, "arith", &.{"and"}) and op.getNumOperands() == 2) {
                    if (count + 2 > pending.len) return error.RecipeBudgetExceeded;
                    try self.recipe.add(condition);
                    pending[count] = op.getOperand(0).?;
                    pending[count + 1] = op.getOperand(1).?;
                    count += 2;
                    continue;
                }
                switch (domain.requirement) {
                    .nonzero => if (try self.integerCompare(condition, .ne, value, 0)) |dependencies| {
                        try self.recipe.merge(dependencies);
                        return true;
                    },
                    .in_bounds => if (try self.unsignedBelow(condition, value, domain.bits)) |dependencies| {
                        try self.recipe.merge(dependencies);
                        return true;
                    },
                    .quotient_representable => {
                        if (!is(op.name.name, "arith", &.{"not"}) or op.getNumOperands() != 1) continue;
                        const bad = defining(op.getOperand(0).?) orelse continue;
                        if (!is(bad.name.name, "arith", &.{"and"}) or bad.getNumOperands() != 2) continue;
                        const min: i64 = @intCast(arith.scalar.intLimits(domain.bits).min);
                        const a = bad.getOperand(0).?;
                        const b = bad.getOperand(1).?;
                        const lhs = (try self.integerCompare(a, .eq, domain.dividend.?, min)) orelse
                            (try self.integerCompare(b, .eq, domain.dividend.?, min)) orelse continue;
                        const rhs = (try self.integerCompare(b, .eq, value, -1)) orelse
                            (try self.integerCompare(a, .eq, value, -1)) orelse continue;
                        try self.recipe.merge(lhs);
                        try self.recipe.merge(rhs);
                        try self.recipe.add(condition);
                        try self.recipe.add(op.getOperand(0).?);
                        return true;
                    },
                    .conversion_representable => {
                        const cmp = self.compare(condition) orelse continue;
                        const range = conversionRange(domain);
                        if (cmp.lhs == value) {
                            const evidence = (try float(cmp.rhs)) orelse continue;
                            const bound = evidence.value;
                            try self.recipe.merge(evidence.dependencies);
                            try self.recipe.add(condition);
                            if (!std.math.isFinite(bound)) continue;
                            lower = lower or
                                ((cmp.predicate == .ge or cmp.predicate == .gt) and bound >= range.lo);
                            upper = upper or ((cmp.predicate == .lt and bound <= range.hi) or
                                (cmp.predicate == .le and
                                    (bound < range.hi or (range.inclusive and bound == range.hi))));
                        } else if (cmp.rhs == value) {
                            const evidence = (try float(cmp.lhs)) orelse continue;
                            const bound = evidence.value;
                            try self.recipe.merge(evidence.dependencies);
                            try self.recipe.add(condition);
                            if (!std.math.isFinite(bound)) continue;
                            lower = lower or
                                ((cmp.predicate == .le or cmp.predicate == .lt) and bound >= range.lo);
                            upper = upper or ((cmp.predicate == .gt and bound <= range.hi) or
                                (cmp.predicate == .ge and
                                    (bound < range.hi or (range.inclusive and bound == range.hi))));
                        }
                    },
                    else => {},
                }
            }
            return lower and upper;
        }

        const Range = struct { lo: f64, hi: f64, inclusive: bool };

        const FloatBounds = struct { lo: f64, hi: f64 };

        fn finiteBounds(lo: f64, hi: f64) ?FloatBounds {
            if (!std.math.isFinite(lo) or !std.math.isFinite(hi) or lo > hi) return null;
            return .{ .lo = lo, .hi = hi };
        }

        fn outwardBounds(source: arith.ScalarKind, lo: f64, hi: f64) ?FloatBounds {
            const lower = std.math.nextAfter(f64, lo, -std.math.inf(f64));
            const upper = std.math.nextAfter(f64, hi, std.math.inf(f64));
            return switch (source) {
                .f64 => finiteBounds(lower, upper),
                .f32 => finiteBounds(
                    std.math.nextAfter(f32, @floatCast(lower), -std.math.inf(f32)),
                    std.math.nextAfter(f32, @floatCast(upper), std.math.inf(f32)),
                ),
                else => null,
            };
        }

        fn floatBounds(value: *ir.Value, remaining: *usize) Error!?Evidence(FloatBounds) {
            var dependencies: Recipe = .{};
            var self = Self{ .recipe = &dependencies };
            var bounds = (try self.rawFloatBounds(value, remaining)) orelse return null;
            const minimum: f64 = switch (kind(value.type) orelse return null) {
                .f16 => 0x1p-14,
                .bf16, .f32 => 0x1p-126,
                .f64 => 0x1p-1022,
                else => return null,
            };
            if (bounds.lo > 0 and bounds.lo < minimum) bounds.lo = 0;
            if (bounds.hi < 0 and bounds.hi > -minimum) bounds.hi = 0;
            try dependencies.add(value);
            return .{ .value = bounds, .dependencies = dependencies };
        }

        fn rawFloatBounds(self: *Self, value: *ir.Value, remaining: *usize) Error!?FloatBounds {
            if (remaining.* == 0) return error.RecipeBudgetExceeded;
            remaining.* -= 1;
            if (try float(value)) |number| {
                try self.recipe.merge(number.dependencies);
                return finiteBounds(number.value, number.value);
            }
            if (Language.transparent(value)) |source| {
                const bounds = (try floatBounds(source, remaining)) orelse return null;
                try self.recipe.merge(bounds.dependencies);
                return bounds.value;
            }
            const op = defining(value) orelse return null;
            const source = kind(value.type) orelse return null;
            if (source != .f32 and source != .f64) return null;
            if (source == .f32 and op.getContext().arithmetic_policy.f32_basic != .strict) return null;
            if (is(op.name.name, "arith", &.{"select"}) and op.getNumOperands() == 3) {
                const yes = op.getOperand(1).?;
                const a = (try floatBounds(yes, remaining)) orelse
                    (try guardedFloatBounds(op.getOperand(0).?, yes, remaining)) orelse return null;
                const b = (try floatBounds(op.getOperand(2).?, remaining)) orelse return null;
                try self.recipe.merge(a.dependencies);
                try self.recipe.merge(b.dependencies);
                return finiteBounds(@min(a.value.lo, b.value.lo), @max(a.value.hi, b.value.hi));
            }
            if (is(op.name.name, "arith", &.{ "abs", "floor", "trunc" }) and op.getNumOperands() == 1) {
                const a = (try floatBounds(op.getOperand(0).?, remaining)) orelse return null;
                try self.recipe.merge(a.dependencies);
                if (is(op.name.name, "arith", &.{"floor"})) return finiteBounds(@floor(a.value.lo), @floor(a.value.hi));
                if (is(op.name.name, "arith", &.{"trunc"})) return finiteBounds(@trunc(a.value.lo), @trunc(a.value.hi));
                return finiteBounds(if (a.value.lo <= 0 and a.value.hi >= 0) 0 else @min(@abs(a.value.lo), @abs(a.value.hi)), @max(@abs(a.value.lo), @abs(a.value.hi)));
            }
            if (!is(op.name.name, "arith", &.{ "add", "sub", "mul" }) or op.getNumOperands() != 2) return null;
            const a = (try floatBounds(op.getOperand(0).?, remaining)) orelse return null;
            const b = (try floatBounds(op.getOperand(1).?, remaining)) orelse return null;
            try self.recipe.merge(a.dependencies);
            try self.recipe.merge(b.dependencies);
            if (is(op.name.name, "arith", &.{"add"})) return outwardBounds(source, a.value.lo + b.value.lo, a.value.hi + b.value.hi);
            if (is(op.name.name, "arith", &.{"sub"})) return outwardBounds(source, a.value.lo - b.value.hi, a.value.hi - b.value.lo);
            const products = [_]f64{ a.value.lo * b.value.lo, a.value.lo * b.value.hi, a.value.hi * b.value.lo, a.value.hi * b.value.hi };
            var lo = products[0];
            var hi = products[0];
            for (products) |product| {
                if (!std.math.isFinite(product)) return null;
                lo = @min(lo, product);
                hi = @max(hi, product);
            }
            return outwardBounds(source, lo, hi);
        }

        fn rawGuardedFloatBounds(self: *Self, predicate: *ir.Value, value: *ir.Value, remaining: *usize) Error!?FloatBounds {
            var pending: [max_recipe_nodes]*ir.Value = undefined;
            pending[0] = predicate;
            var count: usize = 1;
            var lo = -std.math.inf(f64);
            var hi = std.math.inf(f64);
            while (count != 0) {
                if (remaining.* == 0) return error.RecipeBudgetExceeded;
                remaining.* -= 1;
                count -= 1;
                const condition = pending[count];
                const op = defining(condition) orelse continue;
                if (is(op.name.name, "arith", &.{"and"}) and op.getNumOperands() == 2) {
                    if (count + 2 > pending.len) return error.RecipeBudgetExceeded;
                    try self.recipe.add(condition);
                    pending[count] = op.getOperand(0).?;
                    pending[count + 1] = op.getOperand(1).?;
                    count += 2;
                    continue;
                }
                const cmp = self.compare(condition) orelse continue;
                const direct = cmp.lhs == value;
                const reversed = cmp.rhs == value;
                const lhs_abs = defining(cmp.lhs);
                const rhs_abs = defining(cmp.rhs);
                const abs_left = if (lhs_abs) |producer| is(producer.name.name, "arith", &.{"abs"}) and producer.getNumOperands() == 1 and producer.getOperand(0).? == value else false;
                const abs_right = if (rhs_abs) |producer| is(producer.name.name, "arith", &.{"abs"}) and producer.getNumOperands() == 1 and producer.getOperand(0).? == value else false;
                if (!direct and !reversed and !abs_left and !abs_right) continue;
                const evidence = (try float(if (direct or abs_left) cmp.rhs else cmp.lhs)) orelse continue;
                const bound = evidence.value;
                try self.recipe.merge(evidence.dependencies);
                try self.recipe.add(condition);
                if (abs_left) try self.recipe.add(cmp.lhs);
                if (abs_right) try self.recipe.add(cmp.rhs);
                if (!std.math.isFinite(bound)) continue;
                if (abs_left or abs_right) {
                    if (bound < 0) continue;
                    if ((abs_left and (cmp.predicate == .le or cmp.predicate == .lt)) or
                        (abs_right and (cmp.predicate == .ge or cmp.predicate == .gt)))
                    {
                        lo = @max(lo, -bound);
                        hi = @min(hi, bound);
                    }
                } else if (direct) {
                    if (cmp.predicate == .ge or cmp.predicate == .gt) lo = @max(lo, bound);
                    if (cmp.predicate == .le or cmp.predicate == .lt) hi = @min(hi, bound);
                } else {
                    if (cmp.predicate == .le or cmp.predicate == .lt) lo = @max(lo, bound);
                    if (cmp.predicate == .ge or cmp.predicate == .gt) hi = @min(hi, bound);
                }
            }
            return finiteBounds(lo, hi);
        }

        fn conversionRange(domain: Domain) Range {
            const exponent = domain.bits - @as(u7, @intFromBool(domain.signed));
            const limit: f64 = @floatFromInt(@as(u128, 1) << exponent);
            const clamp = domain.source == .f16 and limit > 65504;
            return .{
                .lo = if (domain.signed) -@min(limit, if (clamp) @as(f64, 65504) else limit) else 0,
                .hi = if (clamp) 65504 else limit,
                .inclusive = clamp,
            };
        }
    };
}
