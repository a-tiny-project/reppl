const std = @import("std");
const ir = @import("core");
const arith = @import("dialects").arith;
const proof = @import("numeric_proof.zig");
const ranges = proof.ranges;

pub const Number = union(enum) { integer: ranges.Integer, floating: ranges.Floating };
const Error = proof.Error || error{ InvalidMapping, UnprovedConversion };

pub fn Solver(comptime Language: type) type {
    return struct {
        const Self = @This();
        const Witness = proof.Evidence(Number);
        query: proof.Query,
        remaining: usize = proof.max_recipe_nodes,
        exhausted: bool = false,
        frames: *[proof.max_recipe_nodes]Frame,
        depth: usize = 0,

        const Step = union(enum) {
            visit: *ir.Value,
            result: Error!Witness,
        };

        const Rule = union(enum) {
            leaf,
            transparent,
            cast,
            abs,
            floor,
            trunc,
            select,
            bit_and,
            division,
            remainder,
            binary: ranges.Binary,
        };

        const Frame = struct {
            value: *ir.Value,
            kind: arith.ScalarKind,
            rule: Rule = .leaf,
            operand: *ir.Value = undefined,
            next: ?*ir.Value = null,
            saved: Witness = undefined,

            fn request(frame: *Frame, rule: Rule, operand: *ir.Value, next: ?*ir.Value) Step {
                frame.rule = rule;
                frame.operand = operand;
                frame.next = next;
                return .{ .visit = operand };
            }
        };

        pub fn prove(query: proof.Query, recipe: *proof.Recipe) proof.Error!bool {
            return proveWithLegacy(query, recipe, true);
        }

        pub fn proveTyped(query: proof.Query, recipe: *proof.Recipe) proof.Error!bool {
            return proveWithLegacy(query, recipe, false);
        }

        fn proveWithLegacy(query: proof.Query, recipe: *proof.Recipe, comptime include_legacy: bool) proof.Error!bool {
            recipe.len = 0;
            if (!valid(query) or !Language.validMapping(query.value, query.target_index_bits)) return false;
            var frames: [proof.max_recipe_nodes]Frame = undefined;
            var self = Self{ .query = query, .frames = &frames };
            if (include_legacy) if (legacyDomain(query)) |domain| {
                var legacy: proof.Recipe = .{};
                if (try proof.Solver(Language).prove(query.value, domain, &legacy)) {
                    self.validateRecipe(legacy) catch |err| switch (err) {
                        error.InvalidMapping, error.UnprovedConversion => return false,
                        error.RecipeBudgetExceeded => return error.RecipeBudgetExceeded,
                    };
                    recipe.* = legacy;
                    return true;
                }
            };
            var result = self.bounds(query.value) catch |err| switch (err) {
                error.InvalidMapping, error.UnprovedConversion => return false,
                error.RecipeBudgetExceeded => return error.RecipeBudgetExceeded,
            };
            const accepted = switch (query.goal) {
                .nonzero => result.value == .integer and (result.value.integer.upper < 0 or result.value.integer.lower > 0),
                .shift_count => |goal| result.value == .integer and result.value.integer.withinExtent(goal.width),
                .index_within_extent => |goal| if (result.value == .integer)
                    result.value.integer.withinExtent(goal.extent)
                else if (result.value.floating.integral_when_finite)
                    if (result.value.floating.toInteger(.{ .bits = 64, .signed = false })) |integer| integer.withinExtent(goal.extent) else false
                else
                    false,
                .conversion_representable => |goal| if (integerType(goal.destination, query.target_index_bits)) |target|
                    if (result.value == .integer) result.value.integer.fits(target) else result.value.floating.toInteger(target) != null
                else
                    false,
                .exact_integer_to_float => |goal| result.value == .integer and result.value.integer.exactlyRepresentable(goal.destination),
                .quotient_representable => |goal| quotient: {
                    if (result.value != .integer) break :quotient false;
                    const target = integerType(query.source, query.target_index_bits) orelse break :quotient false;
                    if (!(goal.signed orelse target.signed)) break :quotient true;
                    const minus_one = if (target.signed) @as(i256, -1) else target.limits().upper;
                    if (result.value.integer.upper < minus_one or result.value.integer.lower > minus_one) break :quotient true;
                    const dividend = self.bounds(goal.dividend) catch |err| switch (err) {
                        error.InvalidMapping, error.UnprovedConversion => return false,
                        error.RecipeBudgetExceeded => return error.RecipeBudgetExceeded,
                    };
                    if (dividend.value != .integer) break :quotient false;
                    const minimum = if (target.signed) target.limits().lower else @as(i256, 1) << @intCast(target.bits - 1);
                    if (dividend.value.integer.lower <= minimum and dividend.value.integer.upper >= minimum) break :quotient false;
                    try result.dependencies.merge(dividend.dependencies);
                    break :quotient true;
                },
            };
            if (accepted) {
                recipe.* = result.dependencies;
            } else if (self.exhausted) {
                return error.RecipeBudgetExceeded;
            }
            return accepted;
        }

        fn valid(query: proof.Query) bool {
            if (query.generation == 0 or (query.target_index_bits != 32 and query.target_index_bits != 64)) return false;
            if (query.root.getBlock() != query.control or query.root.context.arithmetic_policy.shader != .strict) return false;
            if (!std.mem.eql(u8, &query.profile, &query.root.context.arithmetic_policy.canonicalBytes())) return false;
            if (Language.kind(query.value.type) != query.source or !visible(query.value, query.root, query.control)) return false;
            if (query.index_context == .scalar) {
                const coordinate = query.index_context.scalar;
                if (coordinate.mapping == 0 or !visible(coordinate.index, query.root, query.control)) return false;
                const index_kind = Language.kind(coordinate.index.type) orelse return false;
                const index_type = integerType(index_kind, query.target_index_bits) orelse return false;
                if (index_type.signed or index_type.bits != query.target_index_bits) return false;
            }
            return switch (query.goal) {
                .conversion_representable => |goal| query.destination == goal.destination,
                .exact_integer_to_float => |goal| query.destination == goal.destination,
                .quotient_representable => |goal| Language.kind(goal.dividend.type) == query.source and visible(goal.dividend, query.root, query.control),
                .shift_count => |goal| goal.width > 0 and goal.width <= 64,
                .index_within_extent => |goal| goal.extent > 0,
                .nonzero => true,
            };
        }

        fn visible(value: *ir.Value, root: *ir.Operation, control: *ir.Block) bool {
            const producer = defining(value);
            const block: *ir.Block = if (producer) |op|
                op.getBlock() orelse return false
            else
                @ptrCast(@alignCast(value.getOwnerBlock() orelse return false));
            const parent = block.getParentOperation() orelse return false;
            if (parent.context != root.context) return false;
            var scope = control;
            var use = root;
            while (scope != block) {
                use = scope.getParentOperation() orelse return false;
                if (std.mem.eql(u8, use.name.name, "scf.while")) {
                    if (use.getRegion(1)) |after| if (after.getEntryBlock() == scope) {
                        if (use.getRegion(0)) |before| if (before.getEntryBlock() == block) {
                            return true;
                        };
                    };
                }
                scope = use.getBlock() orelse return false;
            }
            const definition = producer orelse return true;
            var operations = block.getOperations();
            while (operations.next()) |op| {
                if (op == definition) return true;
                if (op == use) return false;
            }
            return false;
        }

        fn legacyDomain(query: proof.Query) ?proof.Domain {
            const target = switch (query.goal) {
                .conversion_representable => |goal| integerType(goal.destination, query.target_index_bits) orelse return null,
                else => integerType(query.source, query.target_index_bits) orelse return null,
            };
            return .{
                .requirement = switch (query.goal) {
                    .nonzero => .nonzero,
                    .quotient_representable => .quotient_representable,
                    .shift_count => .in_bounds,
                    .conversion_representable => .conversion_representable,
                    else => return null,
                },
                .bits = switch (query.goal) {
                    .shift_count => |goal| goal.width,
                    else => target.bits,
                },
                .signed = switch (query.goal) {
                    .quotient_representable => |goal| goal.signed orelse target.signed,
                    else => target.signed,
                },
                .dividend = switch (query.goal) {
                    .quotient_representable => |goal| goal.dividend,
                    else => null,
                },
                .source = query.source,
            };
        }

        fn validateRecipe(self: *Self, recipe: proof.Recipe) Error!void {
            for (recipe.interior()) |value| {
                if (!visible(value, self.query.root, self.query.control) or !Language.validMapping(value, self.query.target_index_bits)) return error.InvalidMapping;
            }
        }

        fn bounds(self: *Self, value: *ir.Value) Error!Witness {
            const base = self.depth;
            var step = Step{ .visit = value };
            while (true) switch (step) {
                .visit => |input| step = self.enter(input) catch |err| .{ .result = err },
                .result => |outcome| {
                    if (self.depth == base) return outcome;
                    const frame = &self.frames[self.depth - 1];
                    step = self.resumeFrame(frame, outcome) catch |err| .{ .result = err };
                    if (step == .result) self.depth -= 1;
                },
            };
        }

        fn enter(self: *Self, value: *ir.Value) Error!Step {
            if (self.remaining == 0) return error.RecipeBudgetExceeded;
            self.remaining -= 1;
            if (!visible(value, self.query.root, self.query.control) or !Language.validMapping(value, self.query.target_index_bits)) return error.InvalidMapping;
            const kind = Language.kind(value.type) orelse return error.InvalidMapping;
            for (self.frames[0..self.depth]) |*seen| {
                if (seen.value == value) return .{ .result = unknown(kind, self.query.target_index_bits) };
            }
            const frame = &self.frames[self.depth];
            frame.* = .{ .value = value, .kind = kind };
            self.depth += 1;

            if (integerType(kind, self.query.target_index_bits)) |target| {
                if (try Language.int(value)) |literal| {
                    try self.validateRecipe(literal.dependencies);
                    const integer: i256 = if (target.signed)
                        arith.scalar.truncate(literal.value, target.bits)
                    else
                        arith.scalar.maskToBits(literal.value, target.bits);
                    return .{ .result = .{ .value = .{ .integer = .{ .lower = integer, .upper = integer } }, .dependencies = literal.dependencies } };
                }
            } else if (ranges.integerPrecision(kind) != null) {
                if (try Language.float(value)) |literal| {
                    try self.validateRecipe(literal.dependencies);
                    return .{ .result = .{ .value = .{ .floating = self.floating(ranges.Floating.exact(literal.value), kind) }, .dependencies = literal.dependencies } };
                }
                if (try Language.numericalZero(value)) |dependencies| {
                    try self.validateRecipe(dependencies);
                    return .{ .result = .{ .value = .{ .floating = ranges.Floating.exact(0) }, .dependencies = dependencies } };
                }
            }
            if (Language.transparent(value)) |source| return frame.request(.transparent, source, null);
            if (try Language.iota(value, self.query.target_index_bits)) |description| {
                var result: Witness = .{
                    .value = if (integerType(kind, self.query.target_index_bits)) |target|
                        .{ .integer = if (description.fits(target)) description else target.limits() }
                    else
                        .{ .floating = description.toFloat(kind) orelse return error.InvalidMapping },
                };
                try result.dependencies.add(value);
                return .{ .result = result };
            }
            const op = defining(value) orelse return .{ .result = unknown(kind, self.query.target_index_bits) };
            switch (op.getNumOperands()) {
                1 => {
                    const source = op.getOperand(0).?;
                    if (Language.is(op.name.name, "arith", &.{"cast"})) return frame.request(.cast, source, null);
                    if (Language.is(op.name.name, "arith", &.{"abs"})) return frame.request(.abs, source, null);
                    if (Language.is(op.name.name, "arith", &.{"floor"})) return frame.request(.floor, source, null);
                    if (Language.is(op.name.name, "arith", &.{"trunc"})) return frame.request(.trunc, source, null);
                },
                2 => {
                    if (try self.remainderIdentity(value, kind)) |result| return .{ .result = result };
                    const lhs = op.getOperand(0).?;
                    const rhs = op.getOperand(1).?;
                    if (Language.is(op.name.name, "arith", &.{"and"}) and integerType(kind, self.query.target_index_bits) != null)
                        return frame.request(.bit_and, lhs, rhs);
                    if (binaryKind(op.name.name)) |operation| return frame.request(.{ .binary = operation }, rhs, lhs);
                    if (Language.is(op.name.name, "arith", &.{"div"}) or Language.is(op.name.name, "spirv", &.{ "sdiv", "udiv" }))
                        return frame.request(.division, lhs, rhs);
                    if (Language.is(op.name.name, "arith", &.{"rem"})) return frame.request(.remainder, lhs, rhs);
                },
                3 => if (Language.is(op.name.name, "arith", &.{"select"}))
                    return frame.request(.select, op.getOperand(1).?, op.getOperand(2).?),
                else => {},
            }
            return .{ .result = unknown(kind, self.query.target_index_bits) };
        }

        fn resumeFrame(self: *Self, frame: *Frame, outcome: Error!Witness) Error!Step {
            const child = outcome catch |err| switch (err) {
                error.RecipeBudgetExceeded => try self.exhaustedOperand(frame),
                else => return err,
            };
            if (frame.next) |second| {
                frame.saved = child;
                frame.next = null;
                frame.operand = second;
                return .{ .visit = second };
            }
            var result = try self.combine(frame, child);
            if (result.value == .integer and result.value.integer.lower < result.value.integer.upper) {
                try self.applyControlBounds(frame.value, frame.kind, &result);
            }
            return .{ .result = result };
        }

        fn exhaustedOperand(self: *Self, frame: *const Frame) Error!Witness {
            if (frame.rule != .binary or ranges.integerPrecision(frame.kind) == null or
                (frame.rule.binary != .min and frame.rule.binary != .max)) return error.RecipeBudgetExceeded;
            const value = frame.operand;
            if (!visible(value, self.query.root, self.query.control) or !Language.validMapping(value, self.query.target_index_bits)) return error.InvalidMapping;
            const kind = Language.kind(value.type) orelse return error.InvalidMapping;
            if (ranges.integerPrecision(kind) == null) return error.RecipeBudgetExceeded;
            self.exhausted = true;
            return unknown(kind, self.query.target_index_bits);
        }

        fn combine(self: *Self, frame: *const Frame, child: Witness) Error!Witness {
            const kind = frame.kind;
            const bits = self.query.target_index_bits;
            var result = child;
            switch (frame.rule) {
                .leaf => return child,
                .transparent => {},
                .cast => {
                    if (integerType(kind, self.query.target_index_bits)) |target| {
                        if (result.value == .floating) {
                            if (result.value.floating.toInteger(target)) |converted| {
                                result.value = .{ .integer = converted };
                            } else {
                                var validity: proof.Recipe = .{};
                                if (!try proof.Solver(Language).prove(frame.operand, .{
                                    .requirement = .conversion_representable,
                                    .bits = target.bits,
                                    .signed = target.signed,
                                    .source = Language.kind(frame.operand.type),
                                }, &validity)) return error.UnprovedConversion;
                                try self.validateRecipe(validity);
                                result.dependencies = validity;
                                result.value = .{ .integer = target.limits() };
                            }
                        } else {
                            result.value = .{ .integer = if (result.value.integer.fits(target)) result.value.integer else target.limits() };
                        }
                    } else if (result.value == .integer) {
                        const converted = result.value.integer.toFloat(kind) orelse return error.InvalidMapping;
                        result.value = .{ .floating = self.floating(converted, kind) };
                    } else {
                        const converted = convertFloat(result.value.floating, kind) orelse return error.InvalidMapping;
                        result.value = .{ .floating = self.floating(converted, kind) };
                    }
                },
                .abs, .floor, .trunc => {
                    if (result.value != .floating) return unknown(kind, bits);
                    result.value.floating = switch (frame.rule) {
                        .abs => result.value.floating.abs(),
                        .floor => result.value.floating.floor(),
                        .trunc => result.value.floating.trunc(),
                        else => unreachable,
                    };
                },
                .select, .bit_and, .division, .remainder, .binary => {
                    const right_first = frame.rule == .binary;
                    result = if (right_first) child else frame.saved;
                    const other = if (right_first) frame.saved else child;
                    result.value = try self.combinePair(frame, result.value, other.value) orelse return unknown(kind, bits);
                    try result.dependencies.merge(other.dependencies);
                },
            }
            try result.dependencies.add(frame.value);
            return result;
        }

        fn combinePair(self: *Self, frame: *const Frame, a: Number, b: Number) Error!?Number {
            const kind = frame.kind;
            const op = defining(frame.value).?;
            switch (frame.rule) {
                .select => {
                    if (a == .integer and b == .integer) return .{ .integer = .{
                        .lower = @min(a.integer.lower, b.integer.lower),
                        .upper = @max(a.integer.upper, b.integer.upper),
                    } };
                    if (a == .floating and b == .floating) return .{ .floating = ranges.Floating.hull(a.floating, b.floating) };
                    return error.InvalidMapping;
                },
                .bit_and => {
                    if (a != .integer or b != .integer) return error.InvalidMapping;
                    return .{ .integer = ranges.Integer.bitAnd(a.integer, b.integer) orelse return null };
                },
                .division, .remainder => {
                    if (a != .integer or b != .integer or b.integer.lower != b.integer.upper) return null;
                    const divisor = b.integer.lower;
                    const integer = if (frame.rule == .division) a.integer.dividePositive(divisor) else a.integer.remainderPositive(divisor);
                    return .{ .integer = integer orelse return null };
                },
                .binary => |operation| {
                    if (a == .integer and b == .integer) {
                        const target = integerType(kind, self.query.target_index_bits) orelse return error.InvalidMapping;
                        return .{ .integer = ranges.Integer.binary(a.integer, b.integer, operation, target) orelse return null };
                    }
                    if (a == .floating and b == .floating)
                        return .{ .floating = ranges.Floating.binary(a.floating, b.floating, operation, kind, op.context.arithmetic_policy) orelse return null };
                    return error.InvalidMapping;
                },
                else => unreachable,
            }
        }

        fn remainderIdentity(self: *Self, value: *ir.Value, kind: arith.ScalarKind) Error!?Witness {
            const target = integerType(kind, self.query.target_index_bits) orelse return null;
            if (target.signed) return null;
            const subtract = defining(value) orelse return null;
            if (!Language.is(subtract.name.name, "arith", &.{"sub"}) and !Language.is(subtract.name.name, "spirv", &.{"isub"})) return null;
            if (subtract.getNumOperands() != 2) return null;
            const dividend = subtract.getOperand(0).?;
            const product = subtract.getOperand(1).?;
            const multiply = defining(product) orelse return null;
            if (!Language.is(multiply.name.name, "arith", &.{"mul"}) and !Language.is(multiply.name.name, "spirv", &.{"imul"})) return null;
            if (multiply.getNumOperands() != 2) return null;
            if (!dividend.type.eql(value.type) or !product.type.eql(value.type)) return null;
            for (0..2) |position| {
                const quotient = multiply.getOperand(position).?;
                const divisor = multiply.getOperand(1 - position).?;
                const divide = defining(quotient) orelse continue;
                if (!Language.is(divide.name.name, "arith", &.{"div"}) and !Language.is(divide.name.name, "spirv", &.{"udiv"})) continue;
                if (divide.getNumOperands() != 2) continue;
                if (divide.getOperand(0).? != dividend or divide.getOperand(1).? != divisor) continue;
                if (!quotient.type.eql(value.type) or !divisor.type.eql(value.type)) continue;
                if (self.remaining < 3) return error.RecipeBudgetExceeded;
                self.remaining -= 3;
                var literal = (try Language.int(divisor)) orelse continue;
                const extent: i256 = arith.scalar.maskToBits(literal.value, target.bits);
                if (extent <= 0) continue;
                try literal.dependencies.add(quotient);
                try literal.dependencies.add(product);
                try literal.dependencies.add(value);
                try self.validateRecipe(literal.dependencies);
                if (!visible(dividend, self.query.root, self.query.control) or !Language.validMapping(dividend, self.query.target_index_bits)) return error.InvalidMapping;
                return .{ .value = .{ .integer = .{ .lower = 0, .upper = extent - 1 } }, .dependencies = literal.dependencies };
            }
            return null;
        }

        fn boundsAt(self: *Self, value: *ir.Value, root: *ir.Operation, control: *ir.Block) Error!Witness {
            var nested = self.*;
            nested.query.root = root;
            nested.query.control = control;
            const result = try nested.bounds(value);
            self.remaining = nested.remaining;
            self.exhausted = self.exhausted or nested.exhausted;
            return result;
        }

        fn applyControlBounds(self: *Self, value: *ir.Value, kind: arith.ScalarKind, result: *Witness) Error!void {
            const target = integerType(kind, self.query.target_index_bits) orelse return;
            var scope = self.query.control;
            var control_budget: usize = proof.max_recipe_nodes;
            while (scope.getParentOperation()) |parent| {
                if (control_budget == 0) {
                    self.exhausted = true;
                    return;
                }
                control_budget -= 1;
                if (std.mem.eql(u8, parent.name.name, "scf.if") and parent.getNumOperands() == 1) {
                    const region = parent.getRegion(0) orelse return error.InvalidMapping;
                    if (region.getEntryBlock() == scope) {
                        self.tightenFromCondition(parent, value, target, parent.getOperand(0).?, result, &control_budget) catch |err| switch (err) {
                            error.RecipeBudgetExceeded => {
                                self.exhausted = true;
                                return;
                            },
                            error.InvalidMapping, error.UnprovedConversion => {},
                        };
                    }
                } else if (std.mem.eql(u8, parent.name.name, "scf.for") and parent.getNumOperands() >= 3) {
                    const region = parent.getRegion(0) orelse return error.InvalidMapping;
                    if (region.getEntryBlock() == scope and scope.arguments.items.len > 0 and scope.arguments.items[0] == value) {
                        self.tightenFromFor(parent, target, result) catch |err| switch (err) {
                            error.RecipeBudgetExceeded => {
                                self.exhausted = true;
                                return;
                            },
                            error.InvalidMapping, error.UnprovedConversion => {},
                        };
                    }
                } else if (std.mem.eql(u8, parent.name.name, "scf.while")) {
                    if (parent.getRegion(1)) |after_region| {
                        if (after_region.getEntryBlock() == scope) {
                            self.tightenFromWhile(parent, scope, value, target, result, &control_budget) catch |err| switch (err) {
                                error.RecipeBudgetExceeded => {
                                    self.exhausted = true;
                                    return;
                                },
                                error.InvalidMapping, error.UnprovedConversion => {},
                            };
                        }
                    }
                }
                scope = parent.getBlock() orelse break;
            }
        }

        fn tightenFromFor(self: *Self, for_op: *ir.Operation, target: ranges.IntegerType, result: *Witness) Error!void {
            const outer = for_op.getBlock() orelse return;
            const lb = for_op.getOperand(0) orelse return;
            const ub = for_op.getOperand(1) orelse return;
            const step = for_op.getOperand(2) orelse return;
            const step_w = self.boundsAt(step, for_op, outer) catch |err| switch (err) {
                error.InvalidMapping, error.UnprovedConversion => return,
                error.RecipeBudgetExceeded => return error.RecipeBudgetExceeded,
            };
            if (step_w.value != .integer or step_w.value.integer.lower <= 0) return;
            const lb_w = self.boundsAt(lb, for_op, outer) catch |err| switch (err) {
                error.InvalidMapping, error.UnprovedConversion => null,
                error.RecipeBudgetExceeded => return error.RecipeBudgetExceeded,
            };
            if (lb_w) |bound| if (bound.value == .integer and bound.value.integer.lower > result.value.integer.lower and bound.value.integer.lower <= result.value.integer.upper) {
                var deps = step_w.dependencies;
                try deps.merge(bound.dependencies);
                try self.validateRecipe(deps);
                try result.dependencies.merge(deps);
                result.value.integer.lower = bound.value.integer.lower;
            };
            const ub_w = self.boundsAt(ub, for_op, outer) catch |err| switch (err) {
                error.InvalidMapping, error.UnprovedConversion => null,
                error.RecipeBudgetExceeded => return error.RecipeBudgetExceeded,
            };
            if (ub_w) |bound| if (bound.value == .integer and bound.value.integer.upper > target.limits().lower) {
                const candidate = bound.value.integer.upper - 1;
                if (candidate < result.value.integer.upper and candidate >= result.value.integer.lower) {
                    var deps = step_w.dependencies;
                    try deps.merge(bound.dependencies);
                    try self.validateRecipe(deps);
                    try result.dependencies.merge(deps);
                    result.value.integer.upper = candidate;
                }
            };
        }

        fn tightenFromWhile(
            self: *Self,
            while_op: *ir.Operation,
            after_block: *ir.Block,
            value: *ir.Value,
            target: ranges.IntegerType,
            result: *Witness,
            control_budget: *usize,
        ) Error!void {
            var arg_index: ?usize = null;
            for (after_block.arguments.items, 0..) |arg, idx| {
                if (arg == value) {
                    arg_index = idx;
                    break;
                }
            }
            const idx = arg_index orelse return;
            const before = while_op.getRegion(0) orelse return;
            const before_block = before.getEntryBlock() orelse return;
            var condition_op: ?*ir.Operation = null;
            var ops = before_block.getOperations();
            while (ops.next()) |op| {
                if (std.mem.eql(u8, op.name.name, "scf.condition")) condition_op = op;
            }
            const stop = condition_op orelse return;
            if (stop.getNumOperands() <= 1 + idx) return;
            const cond = stop.getOperand(0) orelse return;
            const carried = stop.getOperand(1 + idx) orelse return;
            try self.tightenFromCondition(while_op, carried, target, cond, result, control_budget);
            if (target.signed and while_op.getNumOperands() > idx) {
                if (self.whileYieldsMonotonicIncrement(after_block, value, idx)) |step_deps| {
                    if (while_op.getBlock()) |outer| {
                        const init = while_op.getOperand(idx).?;
                        const init_w = self.boundsAt(init, while_op, outer) catch |err| switch (err) {
                            error.InvalidMapping, error.UnprovedConversion => null,
                            error.RecipeBudgetExceeded => return error.RecipeBudgetExceeded,
                        };
                        if (init_w) |bound| if (bound.value == .integer and bound.value.integer.lower > result.value.integer.lower and bound.value.integer.lower <= result.value.integer.upper) {
                            var deps = bound.dependencies;
                            try deps.merge(step_deps);
                            try self.validateRecipe(deps);
                            try result.dependencies.merge(deps);
                            result.value.integer.lower = bound.value.integer.lower;
                        };
                    }
                }
            }
        }

        fn whileYieldsMonotonicIncrement(self: *Self, after_block: *ir.Block, value: *ir.Value, idx: usize) ?proof.Recipe {
            _ = self;
            var yield_op: ?*ir.Operation = null;
            var ops = after_block.getOperations();
            while (ops.next()) |op| {
                if (std.mem.eql(u8, op.name.name, "scf.yield")) yield_op = op;
            }
            const yield = yield_op orelse return null;
            if (yield.getNumOperands() <= idx) return null;
            const next = yield.getOperand(idx) orelse return null;
            const add = defining(next) orelse return null;
            if (!Language.is(add.name.name, "arith", &.{"add"}) and !Language.is(add.name.name, "spirv", &.{"iadd"})) return null;
            if (add.getNumOperands() != 2) return null;
            const other = if (add.getOperand(0).? == value)
                add.getOperand(1).?
            else if (add.getOperand(1).? == value)
                add.getOperand(0).?
            else
                return null;
            const lit = (Language.int(other) catch return null) orelse return null;
            if (lit.value <= 0) return null;
            var deps = lit.dependencies;
            deps.add(next) catch return null;
            return deps;
        }

        const CondNode = struct { value: *ir.Value, parent: ?u16 };

        fn tightenFromCondition(
            self: *Self,
            guard_op: *ir.Operation,
            subject: *ir.Value,
            target: ranges.IntegerType,
            root_condition: *ir.Value,
            result: *Witness,
            control_budget: *usize,
        ) Error!void {
            var nodes: [proof.max_recipe_nodes]CondNode = undefined;
            var len: usize = 1;
            nodes[0] = .{ .value = root_condition, .parent = null };
            var cursor: usize = 0;
            while (cursor < len) : (cursor += 1) {
                if (control_budget.* == 0) {
                    self.exhausted = true;
                    return;
                }
                control_budget.* -= 1;
                const current = nodes[cursor].value;
                const op = defining(current) orelse continue;
                if (Language.is(op.name.name, "arith", &.{"and"}) and op.getNumOperands() == 2 and Language.kind(current.type) == .bool) {
                    if (len + 2 <= nodes.len) {
                        nodes[len] = .{ .value = op.getOperand(0).?, .parent = @intCast(cursor) };
                        nodes[len + 1] = .{ .value = op.getOperand(1).?, .parent = @intCast(cursor) };
                        len += 2;
                    }
                    continue;
                }
                if (!Language.is(op.name.name, "arith", &.{"cmp"}) or op.getNumOperands() != 2 or Language.kind(current.type) != .bool) continue;
                const lhs = op.getOperand(0).?;
                const rhs = op.getOperand(1).?;
                if (!lhs.type.eql(rhs.type)) continue;
                const raw_pred = Language.predicate(op) orelse continue;
                const pred: arith.CmpPredicate, const other: *ir.Value = if (lhs == subject)
                    .{ raw_pred, rhs }
                else if (rhs == subject)
                    .{ flipComparison(raw_pred) orelse continue, lhs }
                else
                    continue;

                const BoundDir = enum { upper_strict, upper_inclusive, lower_strict, lower_inclusive };
                const dir: BoundDir = if (target.signed) switch (pred) {
                    .lt, .slt => .upper_strict,
                    .le, .sle => .upper_inclusive,
                    .gt, .sgt => .lower_strict,
                    .ge, .sge => .lower_inclusive,
                    else => continue,
                } else switch (pred) {
                    .ult => .upper_strict,
                    .ule => .upper_inclusive,
                    .ugt => .lower_strict,
                    .uge => .lower_inclusive,
                    else => continue,
                };

                var other_bound: ranges.Integer = undefined;
                var other_deps: proof.Recipe = .{};
                if (try Language.int(other)) |lit| {
                    const value: i256 = if (target.signed)
                        arith.scalar.truncate(lit.value, target.bits)
                    else
                        arith.scalar.maskToBits(lit.value, target.bits);
                    other_bound = .{ .lower = value, .upper = value };
                    other_deps = lit.dependencies;
                } else if (guard_op.getBlock()) |outer| {
                    if (!visible(other, guard_op, outer)) continue;
                    const evaluated = self.boundsAt(other, guard_op, outer) catch |err| switch (err) {
                        error.InvalidMapping, error.UnprovedConversion => continue,
                        error.RecipeBudgetExceeded => {
                            self.exhausted = true;
                            continue;
                        },
                    };
                    if (evaluated.value != .integer) continue;
                    const limits = target.limits();
                    if (evaluated.value.integer.lower == limits.lower and evaluated.value.integer.upper == limits.upper) continue;
                    other_bound = evaluated.value.integer;
                    other_deps = evaluated.dependencies;
                } else continue;

                var new_lower = result.value.integer.lower;
                var new_upper = result.value.integer.upper;
                switch (dir) {
                    .upper_strict => {
                        if (other_bound.upper <= target.limits().lower) continue;
                        new_upper = @min(new_upper, other_bound.upper - 1);
                    },
                    .upper_inclusive => {
                        new_upper = @min(new_upper, other_bound.upper);
                    },
                    .lower_strict => {
                        if (other_bound.lower >= target.limits().upper) continue;
                        new_lower = @max(new_lower, other_bound.lower + 1);
                    },
                    .lower_inclusive => {
                        new_lower = @max(new_lower, other_bound.lower);
                    },
                }
                if (new_lower > new_upper) continue;
                if (new_lower == result.value.integer.lower and new_upper == result.value.integer.upper) continue;

                var dependencies = other_deps;
                var walk: ?usize = cursor;
                while (walk) |at| {
                    try dependencies.add(nodes[at].value);
                    walk = if (nodes[at].parent) |p| p else null;
                }
                try self.validateRecipe(dependencies);
                try result.dependencies.merge(dependencies);
                result.value.integer.lower = new_lower;
                result.value.integer.upper = new_upper;
            }
        }

        fn flipComparison(predicate: arith.CmpPredicate) ?arith.CmpPredicate {
            return switch (predicate) {
                .ult => .ugt,
                .ule => .uge,
                .ugt => .ult,
                .uge => .ule,
                .slt => .sgt,
                .sle => .sge,
                .sgt => .slt,
                .sge => .sle,
                .lt => .gt,
                .le => .ge,
                .gt => .lt,
                .ge => .le,
                else => null,
            };
        }

        fn floating(self: *Self, value: ranges.Floating, kind: arith.ScalarKind) ranges.Floating {
            return if (self.query.root.context.arithmetic_policy.subnormals == .flush_permitted) value.includingFlushToZero(kind) else value;
        }

        fn binaryKind(name: []const u8) ?ranges.Binary {
            if (Language.is(name, "arith", &.{"add"}) or Language.is(name, "spirv", &.{ "iadd", "fadd" })) return .add;
            if (Language.is(name, "arith", &.{"sub"}) or Language.is(name, "spirv", &.{ "isub", "fsub" })) return .sub;
            if (Language.is(name, "arith", &.{"mul"}) or Language.is(name, "spirv", &.{ "imul", "fmul" })) return .mul;
            if (Language.is(name, "arith", &.{"min"})) return .min;
            if (Language.is(name, "arith", &.{"max"})) return .max;
            return null;
        }
    };
}

pub fn integerType(kind: arith.ScalarKind, index_bits: u7) ?ranges.IntegerType {
    if (kind == .index) return .{ .bits = index_bits, .signed = false };
    if (!arith.scalarKindIsInteger(kind) or kind == .bool) return null;
    return .{ .bits = @intCast(arith.scalarBitWidth(kind)), .signed = arith.scalarKindIsSignedInteger(kind) };
}

fn defining(value: *ir.Value) ?*ir.Operation {
    return if (value.getDefiningOp()) |operation| @ptrCast(@alignCast(operation)) else null;
}

fn unknown(kind: arith.ScalarKind, index_bits: u7) proof.Evidence(Number) {
    return .{ .value = if (integerType(kind, index_bits)) |target|
        .{ .integer = target.limits() }
    else
        .{ .floating = ranges.Floating.unknown() } };
}

fn convertFloat(source: ranges.Floating, target: arith.ScalarKind) ?ranges.Floating {
    var result = source;
    if (!source.has_numeric) return result;
    result.lower = arith.eval.roundedFloat(source.lower, target) catch return null;
    result.upper = arith.eval.roundedFloat(source.upper, target) catch return null;
    result.may_negative_inf = result.lower == -std.math.inf(f64);
    result.may_positive_inf = result.upper == std.math.inf(f64);
    result.lower_inclusive = true;
    result.upper_inclusive = true;
    return result;
}
