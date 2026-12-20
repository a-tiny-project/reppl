const std = @import("std");
const spec = @import("spec.zig");

const Name = @EnumLiteral();

pub fn compose(comptime source: anytype) spec.Spec {
    @setEvalBranchQuota(100_000);
    const inputs: []const spec.Input = source.inputs;
    const selectors: []const spec.TypeSelector = if (@hasField(@TypeOf(source), "type_selectors"))
        source.type_selectors
    else
        &.{};
    const names = std.meta.fieldNames(@TypeOf(source.nodes));
    const assertions = source.assertions;
    const expressions = comptime blk: {
        if (names.len > spec.nodes_max) @compileError("too many capacity expressions");
        var nodes: [names.len]spec.Node = undefined;
        for (names, 0..) |name, index| {
            const context = Context{
                .inputs = inputs,
                .types = selectors,
                .names = names[0..index],
            };
            nodes[index] = context.lower(@field(source.nodes, name));
        }
        break :blk nodes;
    };
    const claims = comptime blk: {
        if (assertions.len > spec.assertions_max) @compileError("too many capacity assertions");
        var result: [assertions.len]spec.Assertion = undefined;
        for (assertions, 0..) |a, index| {
            result[index] = .{
                .scope = a.scope,
                .measure = a.measure,
                .relation = a.relation,
                .expression = reference(names, a.expression),
            };
        }
        break :blk result;
    };
    const result = spec.Spec{
        .inputs = inputs,
        .type_selectors = selectors,
        .nodes = &expressions,
        .assertions = &claims,
    };
    if (comptime spec.validate(if (inputs.len == 0) void else inputs[0].limits_type, result)) |v| {
        @compileError("invalid capacity expression: " ++ @tagName(v));
    }
    return result;
}

fn reference(comptime names: []const [:0]const u8, comptime name: Name) u16 {
    for (names, 0..) |known, i| {
        if (std.mem.eql(u8, known, @tagName(name))) return @intCast(i);
    }
    @compileError("unknown or forward capacity reference: " ++ @tagName(name));
}

fn binding(comptime values: anytype, comptime name: Name) u16 {
    for (values, 0..) |value, i| {
        if (std.mem.eql(u8, value.id, @tagName(name))) return @intCast(i);
    }
    @compileError("unknown capacity binding: " ++ @tagName(name));
}

fn onlyField(comptime value: anytype) []const u8 {
    const fields = std.meta.fieldNames(@TypeOf(value));
    if (fields.len != 1) @compileError("expected one capacity operation");
    return fields[0];
}

const Context = struct {
    inputs: []const spec.Input,
    types: []const spec.TypeSelector,
    names: []const [:0]const u8,

    fn ref(comptime self: Context, comptime name: Name) u16 {
        return reference(self.names, name);
    }

    fn lower(comptime self: Context, comptime expression: anytype) spec.Node {
        const key = onlyField(expression);
        const op = @field(std.meta.Tag(spec.Node), key);
        const arg = @field(expression, key);
        return switch (op) {
            .constant => .{ .constant = arg },
            .input => .{ .input = binding(self.inputs, arg) },
            .add, .maximum, .product, .ceiling_division => blk: {
                if (arg.len != 2) @compileError("expected two capacity operands");
                break :blk @unionInit(spec.Node, key, .{
                    .left = self.ref(arg[0]),
                    .right = self.ref(arg[1]),
                });
            },
            .scale => blk: {
                if (arg.len != 2) @compileError("expected an expression and a coefficient");
                const coefficient: spec.Coefficient = switch (@typeInfo(@TypeOf(arg[1]))) {
                    .enum_literal => .{ .size_of_concrete_type = binding(self.types, arg[1]) },
                    .comptime_int, .int => .{ .literal = arg[1] },
                    else => arg[1],
                };
                break :blk .{ .scale = .{ .node = self.ref(arg[0]), .coefficient = coefficient } };
            },
            .alignment => blk: {
                if (arg.len != 2) @compileError("expected an expression and an alignment");
                const alignment: spec.Alignment = if (@TypeOf(arg[1]) == Name)
                    .{ .concrete_type = binding(self.types, arg[1]) }
                else
                    .{ .literal = arg[1] };
                break :blk .{ .alignment = .{ .node = self.ref(arg[0]), .alignment = alignment } };
            },
            .conditional => blk: {
                if (arg.len != 3 or arg[0].len != 3)
                    @compileError("expected a predicate and two alternatives");
                const predicate = arg[0];
                break :blk .{ .conditional = .{
                    .predicate = .{
                        .comparison = predicate[0],
                        .left = self.ref(predicate[1]),
                        .right = self.ref(predicate[2]),
                    },
                    .when_true = self.ref(arg[1]),
                    .when_false = self.ref(arg[2]),
                } };
            },
            .next_power_of_two => .{ .next_power_of_two = self.ref(arg) },
            .collection => .{ .collection = self.project(arg) },
        };
    }

    fn project(comptime self: Context, comptime arg: anytype) spec.CollectionProjection {
        const projection = onlyField(arg);
        const value = @field(arg, projection);
        return switch (@field(std.meta.Tag(spec.CollectionProjection), projection)) {
            .length => .{ .length = binding(self.inputs, value) },
            .byte_count => blk: {
                if (value.len != 2) @compileError("expected a byte collection and a byte");
                break :blk .{ .byte_count = .{
                    .input = binding(self.inputs, value[0]),
                    .byte = value[1],
                } };
            },
        };
    }
};
