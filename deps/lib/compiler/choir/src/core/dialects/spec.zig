const std = @import("std");
const core = @import("../root.zig");
const registry = @import("registry.zig");
const op_spec_mod = @import("op_spec.zig");
const template_mod = @import("template.zig");
const IrValue = core.Value;
const Location = core.Location;
const Operation = core.Operation;
const Block = core.Block;
const Region = core.Region;
const Attribute = core.Attribute;
const interfaces = core.interfaces;
const VerifyOpInterface = core.VerifyOpInterface;
const VerifyRegionOpInterface = core.VerifyRegionOpInterface;
const Context = core.Context;
const Dialect = registry.Dialect;
const OpInterfaceFallbackEntry = registry.OpInterfaceFallbackEntry;
const TypeInterfaceFallbackEntry = registry.TypeInterfaceFallbackEntry;

pub const shape = op_spec_mod.shape;
pub const segments = op_spec_mod.segments;
pub const opSpec = op_spec_mod.opSpec;
pub const typeConstraint = op_spec_mod.typeConstraint;
pub const operationTemplate = template_mod.operationTemplate;

pub const OperationTraitSpec = struct {
    id: interfaces.TraitId,
    entry: ?interfaces.TraitEntry = null,
    traits: interfaces.OperationTraits = .{},
};

pub const AttributeStorage = union(enum) {
    any,
    i64,
    bool,
    string,
    dialect: []const u8,
};

pub const AttributeSpec = struct {
    name: []const u8,
    storage: AttributeStorage = .any,
};

pub const OperationSpec = struct {
    name: []const u8,
    traits: interfaces.OperationTraits = .{},
    shape: interfaces.OperationShape = .{},
    operand_names: []const []const u8 = &.{},
    result_names: []const []const u8 = &.{},
    region_names: []const []const u8 = &.{},
    successor_names: []const []const u8 = &.{},
    inherent_attribute_names: []const []const u8 = &.{},
    required_attribute_names: []const []const u8 = &.{},
    attribute_specs: []const AttributeSpec = &.{},
    operand_segments: ?interfaces.OperationSegmentSpec = null,
    result_segments: ?interfaces.OperationSegmentSpec = null,
    operand_type_constraints: []const interfaces.OperationTypeConstraint = &.{},
    result_type_constraints: []const interfaces.OperationTypeConstraint = &.{},
    properties_model: ?interfaces.OperationPropertiesModel = null,
    interfaces: []const interfaces.InterfaceEntry = &.{},
    dynamic_traits: []const OperationTraitSpec = &.{},
};

pub const OperationLayout = struct {
    operands: []const []const u8 = &.{},
    results: []const []const u8 = &.{},
    regions: []const []const u8 = &.{},
    successors: []const []const u8 = &.{},
};

pub fn operand(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) *IrValue {
    return op.getOperand(operandIndex(spec, component_name)).?;
}

pub fn optionalOperand(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) ?*IrValue {
    return op.getOperand(operandIndex(spec, component_name));
}

pub fn result(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) *IrValue {
    return op.getResult(resultIndex(spec, component_name)).?;
}

pub fn optionalResult(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) ?*IrValue {
    return op.getResult(resultIndex(spec, component_name));
}

pub fn region(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) *Region {
    return op.getRegion(regionIndex(spec, component_name)).?;
}

pub fn optionalRegion(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) ?*Region {
    return op.getRegion(regionIndex(spec, component_name));
}

pub fn successor(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) *Block {
    return op.getSuccessor(successorIndex(spec, component_name)).?;
}

pub fn optionalSuccessor(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) ?*Block {
    return op.getSuccessor(successorIndex(spec, component_name));
}

pub fn setOperandSegmentSizes(comptime spec: OperationSpec, op: *Operation, sizes: []const usize) !void {
    const segment_spec = spec.operand_segments orelse @compileError("operation has no operand segments: " ++ spec.name);
    try setSegmentSizes(segment_spec, op, sizes);
}

pub fn setResultSegmentSizes(comptime spec: OperationSpec, op: *Operation, sizes: []const usize) !void {
    const segment_spec = spec.result_segments orelse @compileError("operation has no result segments: " ++ spec.name);
    try setSegmentSizes(segment_spec, op, sizes);
}

pub fn setSegmentSizes(comptime segment_spec: interfaces.OperationSegmentSpec, op: *Operation, sizes: []const usize) !void {
    try op.setAttr(segment_spec.attribute_name, try segmentSizeAttribute(segment_spec, op.getContext(), sizes));
}

pub fn segmentSizeAttribute(comptime segment_spec: interfaces.OperationSegmentSpec, ctx: *Context, sizes: []const usize) !Attribute {
    if (sizes.len != segment_spec.segments.len) return error.OperationSegmentSizeCountMismatch;
    var attrs: [segment_spec.segments.len]Attribute = undefined;
    for (sizes, 0..) |size, index| {
        if (!segment_spec.segments[index].allows(size)) return error.OperationSegmentSizeOutOfRange;
        const value = std.math.cast(i64, size) orelse return error.OperationSegmentSizeOverflow;
        attrs[index] = try ctx.getI64Attr(value);
    }
    return ctx.getArrayAttr(attrs[0..]);
}

pub fn operandSegmentValues(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) ?[]const *IrValue {
    const segment_spec = spec.operand_segments orelse @compileError("operation has no operand segments: " ++ spec.name);
    const index = comptime operandIndex(spec, component_name);
    const bounds = segmentBounds(segment_spec, op, index) orelse return null;
    if (bounds.offset > op.operand_values.len) return null;
    if (bounds.size > op.operand_values.len - bounds.offset) return null;
    return op.operand_values[bounds.offset .. bounds.offset + bounds.size];
}

pub fn operandSegmentValue(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) ?*IrValue {
    const values = operandSegmentValues(spec, op, component_name) orelse return null;
    if (values.len != 1) return null;
    return values[0];
}

pub fn resultSegmentValues(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) ?[]IrValue {
    const segment_spec = spec.result_segments orelse @compileError("operation has no result segments: " ++ spec.name);
    const index = comptime resultIndex(spec, component_name);
    const bounds = segmentBounds(segment_spec, op, index) orelse return null;
    if (bounds.offset > op.results.items.len) return null;
    if (bounds.size > op.results.items.len - bounds.offset) return null;
    return op.results.items[bounds.offset .. bounds.offset + bounds.size];
}

pub fn resultSegmentValue(comptime spec: OperationSpec, op: *Operation, comptime component_name: []const u8) ?*IrValue {
    const values = resultSegmentValues(spec, op, component_name) orelse return null;
    if (values.len != 1) return null;
    return &values[0];
}

pub fn operandIndex(comptime spec: OperationSpec, comptime component_name: []const u8) usize {
    return componentIndex(spec.operand_names, "operand", component_name);
}

pub fn resultIndex(comptime spec: OperationSpec, comptime component_name: []const u8) usize {
    return componentIndex(spec.result_names, "result", component_name);
}

pub fn regionIndex(comptime spec: OperationSpec, comptime component_name: []const u8) usize {
    return componentIndex(spec.region_names, "region", component_name);
}

pub fn successorIndex(comptime spec: OperationSpec, comptime component_name: []const u8) usize {
    return componentIndex(spec.successor_names, "successor", component_name);
}

fn componentIndex(comptime names: []const []const u8, comptime kind: []const u8, comptime component_name: []const u8) usize {
    if (component_name.len == 0) @compileError("operation " ++ kind ++ " name cannot be empty");
    const index = comptime lookup: {
        for (names, 0..) |name, index| {
            if (std.mem.eql(u8, name, component_name)) break :lookup index;
        }
        @compileError("unknown operation " ++ kind ++ " name: " ++ component_name);
    };
    return index;
}

const SegmentBounds = struct {
    offset: usize,
    size: usize,
};

fn segmentBounds(comptime segment_spec: interfaces.OperationSegmentSpec, op: *const Operation, index: usize) ?SegmentBounds {
    const size = segment_spec.size(op, index) orelse return null;
    const offset = segment_spec.offset(op, index) orelse return null;
    return .{
        .offset = offset,
        .size = size,
    };
}

pub fn tryComponentNames(comptime values: anytype, comptime field_name: []const u8) void {
    _ = componentNamesFromValue(values, field_name);
}

pub fn componentNamesFromValue(comptime values: anytype, comptime field_name: []const u8) []const []const u8 {
    const Values = @TypeOf(values);
    if (Values == interfaces.CountRange) return &.{};
    return switch (@typeInfo(Values)) {
        .comptime_int, .int => &.{},
        .pointer => |pointer_info| switch (pointer_info.size) {
            .one => switch (@typeInfo(pointer_info.child)) {
                .array => |array_info| blk: {
                    if (array_info.child == u8) {
                        @compileError("operation " ++ field_name ++ " field must use a list of component names, not one component name");
                    }
                    break :blk componentNamesFromArray(values.*, field_name);
                },
                .@"struct" => |struct_info| blk: {
                    if (struct_info.field_names.len == 0) return &.{};
                    break :blk componentNamesFromTuple(values.*, field_name);
                },
                else => &.{},
            },
            .slice => componentNamesFromSlice(values, field_name),
            else => &.{},
        },
        .array => |array_info| blk: {
            if (array_info.child == u8) {
                @compileError("operation " ++ field_name ++ " field must use a list of component names, not one component name");
            }
            break :blk componentNamesFromArray(values, field_name);
        },
        .@"struct" => |struct_info| blk: {
            if (struct_info.field_names.len == 0) return &.{};
            break :blk componentNamesFromTuple(values, field_name);
        },
        else => &.{},
    };
}

fn componentNamesFromSlice(comptime values: anytype, comptime field_name: []const u8) []const []const u8 {
    const names = comptime blk: {
        var out: [values.len][]const u8 = undefined;
        for (values, 0..) |value, index| {
            out[index] = componentName(value, field_name);
        }
        validateComponentNames(out[0..], field_name);
        break :blk out;
    };
    return &names;
}

fn componentNamesFromArray(comptime values: anytype, comptime field_name: []const u8) []const []const u8 {
    const names = comptime blk: {
        var out: [values.len][]const u8 = undefined;
        for (values, 0..) |value, index| {
            out[index] = componentName(value, field_name);
        }
        validateComponentNames(out[0..], field_name);
        break :blk out;
    };
    return &names;
}

fn componentNamesFromTuple(comptime values: anytype, comptime field_name: []const u8) []const []const u8 {
    const struct_info = @typeInfo(@TypeOf(values)).@"struct";
    const names = comptime blk: {
        var out: [struct_info.field_names.len][]const u8 = undefined;
        for (struct_info.field_names, 0..) |name, index| {
            out[index] = componentName(@field(values, name), field_name);
        }
        validateComponentNames(out[0..], field_name);
        break :blk out;
    };
    return &names;
}

fn componentName(comptime value: anytype, comptime field_name: []const u8) []const u8 {
    const name: []const u8 = value;
    if (name.len == 0) @compileError("operation " ++ field_name ++ " component name cannot be empty");
    return name;
}

fn validateComponentNames(comptime names: []const []const u8, comptime field_name: []const u8) void {
    inline for (names, 0..) |name, index| {
        inline for (names[0..index]) |existing| {
            if (std.mem.eql(u8, existing, name)) {
                @compileError("operation " ++ field_name ++ " component name is duplicated: " ++ name);
            }
        }
    }
}

pub const attribute = struct {
    pub fn any(comptime name: []const u8) AttributeSpec {
        return attributeSpec(name, .any);
    }

    pub fn integer(comptime name: []const u8) AttributeSpec {
        return attributeSpec(name, .i64);
    }

    pub fn boolean(comptime name: []const u8) AttributeSpec {
        return attributeSpec(name, .bool);
    }

    pub fn string(comptime name: []const u8) AttributeSpec {
        return attributeSpec(name, .string);
    }

    pub fn dialect(comptime name: []const u8, comptime dialect_attr_name: []const u8) AttributeSpec {
        if (dialect_attr_name.len == 0) @compileError("dialect attribute storage name cannot be empty");
        return attributeSpec(name, .{ .dialect = dialect_attr_name });
    }
};

fn attributeSpec(comptime name: []const u8, comptime storage: AttributeStorage) AttributeSpec {
    if (name.len == 0) @compileError("operation attribute name cannot be empty");
    return .{ .name = name, .storage = storage };
}

fn attributeSpecFromValue(comptime value: anytype, comptime field_name: []const u8) AttributeSpec {
    const Value = @TypeOf(value);
    if (Value == AttributeSpec) return validateAttributeSpec(value);
    return switch (@typeInfo(Value)) {
        .pointer => |pointer_info| switch (pointer_info.size) {
            .one => switch (@typeInfo(pointer_info.child)) {
                .array => |array_info| blk: {
                    if (array_info.child != u8) @compileError("operation declaration field " ++ field_name ++ " must contain attribute names or AttributeSpec values");
                    const name: []const u8 = value;
                    break :blk attribute.any(name);
                },
                else => @compileError("operation declaration field " ++ field_name ++ " must contain attribute names or AttributeSpec values"),
            },
            .slice => blk: {
                if (pointer_info.child != u8) @compileError("operation declaration field " ++ field_name ++ " must contain attribute names or AttributeSpec values");
                const name: []const u8 = value;
                break :blk attribute.any(name);
            },
            else => @compileError("operation declaration field " ++ field_name ++ " must contain attribute names or AttributeSpec values"),
        },
        .array => |array_info| blk: {
            if (array_info.child != u8) @compileError("operation declaration field " ++ field_name ++ " must contain attribute names or AttributeSpec values");
            const name: []const u8 = &value;
            break :blk attribute.any(name);
        },
        else => @compileError("operation declaration field " ++ field_name ++ " must contain attribute names or AttributeSpec values"),
    };
}

fn validateAttributeSpec(comptime spec: AttributeSpec) AttributeSpec {
    if (spec.name.len == 0) @compileError("operation attribute name cannot be empty");
    switch (spec.storage) {
        .dialect => |dialect_attr_name| {
            if (dialect_attr_name.len == 0) @compileError("dialect attribute storage name cannot be empty");
        },
        else => {},
    }
    return spec;
}

pub fn attributeSpecsFromDecl(comptime spec: anytype, comptime name: []const u8) []const AttributeSpec {
    if (comptime !@hasField(@TypeOf(spec), name)) return &.{};
    return attributeSpecsFromValue(@field(spec, name), name);
}

fn attributeSpecsFromValue(comptime values: anytype, comptime field_name: []const u8) []const AttributeSpec {
    const Values = @TypeOf(values);
    if (Values == []const AttributeSpec) return values;
    return switch (@typeInfo(Values)) {
        .pointer => |pointer_info| switch (pointer_info.size) {
            .one => switch (@typeInfo(pointer_info.child)) {
                .array => |array_info| blk: {
                    if (array_info.child == u8) {
                        @compileError("operation declaration field " ++ field_name ++ " must use a list of attribute specs, not one attribute name");
                    }
                    break :blk attributeSpecsFromArray(values.*, field_name);
                },
                .@"struct" => |struct_info| blk: {
                    if (!struct_info.is_tuple) @compileError("operation declaration field " ++ field_name ++ " must be a comptime slice, array, or tuple");
                    break :blk attributeSpecsFromTuple(values.*, field_name);
                },
                else => @compileError("operation declaration field " ++ field_name ++ " must be a comptime slice, array, or tuple"),
            },
            .slice => attributeSpecsFromSlice(values, field_name),
            else => @compileError("operation declaration field " ++ field_name ++ " must be a comptime slice, array, or tuple"),
        },
        .array => |array_info| blk: {
            if (array_info.child == u8) {
                @compileError("operation declaration field " ++ field_name ++ " must use a list of attribute specs, not one attribute name");
            }
            break :blk attributeSpecsFromArray(values, field_name);
        },
        .@"struct" => |struct_info| blk: {
            if (!struct_info.is_tuple) @compileError("operation declaration field " ++ field_name ++ " must be a comptime slice, array, or tuple");
            break :blk attributeSpecsFromTuple(values, field_name);
        },
        else => @compileError("operation declaration field " ++ field_name ++ " must be a comptime slice, array, or tuple"),
    };
}

fn attributeSpecsFromSlice(comptime values: anytype, comptime field_name: []const u8) []const AttributeSpec {
    const specs = comptime blk: {
        var out: [values.len]AttributeSpec = undefined;
        for (values, 0..) |value, index| {
            out[index] = attributeSpecFromValue(value, field_name);
        }
        validateAttributeSpecs(out[0..], field_name);
        break :blk out;
    };
    return &specs;
}

fn attributeSpecsFromArray(comptime values: anytype, comptime field_name: []const u8) []const AttributeSpec {
    const specs = comptime blk: {
        var out: [values.len]AttributeSpec = undefined;
        for (values, 0..) |value, index| {
            out[index] = attributeSpecFromValue(value, field_name);
        }
        validateAttributeSpecs(out[0..], field_name);
        break :blk out;
    };
    return &specs;
}

fn attributeSpecsFromTuple(comptime values: anytype, comptime field_name: []const u8) []const AttributeSpec {
    const struct_info = @typeInfo(@TypeOf(values)).@"struct";
    const specs = comptime blk: {
        var out: [struct_info.field_names.len]AttributeSpec = undefined;
        for (struct_info.field_names, 0..) |name, index| {
            out[index] = attributeSpecFromValue(@field(values, name), field_name);
        }
        validateAttributeSpecs(out[0..], field_name);
        break :blk out;
    };
    return &specs;
}

fn validateAttributeSpecs(comptime specs: []const AttributeSpec, comptime field_name: []const u8) void {
    @setEvalBranchQuota(32_000);
    inline for (specs, 0..) |spec, index| {
        _ = validateAttributeSpec(spec);
        inline for (specs[0..index]) |existing| {
            if (std.mem.eql(u8, existing.name, spec.name)) {
                @compileError("operation declaration field " ++ field_name ++ " duplicates attribute: " ++ spec.name);
            }
        }
    }
}

pub fn attributeNamesFromSpecs(comptime specs: []const AttributeSpec) []const []const u8 {
    const names = comptime blk: {
        var out: [specs.len][]const u8 = undefined;
        for (specs, 0..) |spec, index| {
            out[index] = spec.name;
        }
        break :blk out;
    };
    return &names;
}

fn attribute_names_with_required_storage(
    comptime attrs: []const []const u8,
    comptime required_attrs: []const []const u8,
) type {
    return struct {
        const values = blk: {
            var extra: usize = 0;
            for (required_attrs, 0..) |required, required_index| {
                if (required.len == 0) @compileError("required attribute name cannot be empty");
                for (required_attrs[0..required_index]) |existing_required| {
                    if (std.mem.eql(u8, existing_required, required)) {
                        @compileError("required attribute name is duplicated");
                    }
                }
                var found = false;
                for (attrs) |attr| {
                    if (std.mem.eql(u8, attr, required)) {
                        found = true;
                        break;
                    }
                }
                if (!found) extra += 1;
            }
            var out: [attrs.len + extra][]const u8 = undefined;
            for (attrs, 0..) |attr, index| {
                if (attr.len == 0) @compileError("operation attribute name cannot be empty");
                for (attrs[0..index]) |existing| {
                    if (std.mem.eql(u8, existing, attr)) {
                        @compileError("operation attribute name is duplicated");
                    }
                }
                out[index] = attr;
            }
            var index = attrs.len;
            for (required_attrs) |required| {
                var found = false;
                for (attrs) |attr| {
                    if (std.mem.eql(u8, attr, required)) {
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    out[index] = required;
                    index += 1;
                }
            }
            break :blk out;
        };
    };
}

pub fn attributeNamesWithRequired(
    comptime attrs: []const []const u8,
    comptime required_attrs: []const []const u8,
) []const []const u8 {
    if (required_attrs.len == 0) return attrs;
    return &attribute_names_with_required_storage(attrs, required_attrs).values;
}

fn attribute_specs_with_required_storage(
    comptime attrs: []const AttributeSpec,
    comptime required_attrs: []const AttributeSpec,
) type {
    return struct {
        const values = blk: {
            var extra: usize = 0;
            for (required_attrs, 0..) |required, required_index| {
                _ = validateAttributeSpec(required);
                for (required_attrs[0..required_index]) |existing_required| {
                    if (std.mem.eql(u8, existing_required.name, required.name)) {
                        @compileError("required attribute name is duplicated");
                    }
                }
                var found = false;
                for (attrs) |candidate| {
                    if (std.mem.eql(u8, candidate.name, required.name)) {
                        validateCompatibleAttributeSpecs(candidate, required);
                        found = true;
                        break;
                    }
                }
                if (!found) extra += 1;
            }
            var out: [attrs.len + extra]AttributeSpec = undefined;
            for (attrs, 0..) |candidate, attr_index| {
                var merged = validateAttributeSpec(candidate);
                for (attrs[0..attr_index]) |existing| {
                    if (std.mem.eql(u8, existing.name, candidate.name)) {
                        @compileError("operation attribute name is duplicated");
                    }
                }
                for (required_attrs) |required| {
                    if (std.mem.eql(u8, required.name, candidate.name)) {
                        validateCompatibleAttributeSpecs(candidate, required);
                        if (std.meta.activeTag(merged.storage) == .any) merged = required;
                        break;
                    }
                }
                out[attr_index] = merged;
            }
            var index = attrs.len;
            for (required_attrs) |required| {
                var found = false;
                for (attrs) |candidate| {
                    if (std.mem.eql(u8, candidate.name, required.name)) {
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    out[index] = required;
                    index += 1;
                }
            }
            break :blk out;
        };
    };
}

pub fn attributeSpecsWithRequired(
    comptime attrs: []const AttributeSpec,
    comptime required_attrs: []const AttributeSpec,
) []const AttributeSpec {
    if (required_attrs.len == 0) return attrs;
    return &attribute_specs_with_required_storage(attrs, required_attrs).values;
}

fn validateCompatibleAttributeSpecs(comptime lhs: AttributeSpec, comptime rhs: AttributeSpec) void {
    if (!std.mem.eql(u8, lhs.name, rhs.name)) return;
    if (std.meta.activeTag(lhs.storage) == .any or std.meta.activeTag(rhs.storage) == .any) return;
    switch (lhs.storage) {
        .i64 => if (std.meta.activeTag(rhs.storage) != .i64) @compileError("operation attribute storage is duplicated with incompatible kinds"),
        .bool => if (std.meta.activeTag(rhs.storage) != .bool) @compileError("operation attribute storage is duplicated with incompatible kinds"),
        .string => if (std.meta.activeTag(rhs.storage) != .string) @compileError("operation attribute storage is duplicated with incompatible kinds"),
        .dialect => |lhs_name| switch (rhs.storage) {
            .dialect => |rhs_name| {
                if (!std.mem.eql(u8, lhs_name, rhs_name)) {
                    @compileError("operation dialect attribute storage name is duplicated with incompatible names");
                }
            },
            else => @compileError("operation attribute storage is duplicated with incompatible kinds"),
        },
        .any => {},
    }
}

fn attribute_specs_with_names_storage(
    comptime specs: []const AttributeSpec,
    comptime names: []const []const u8,
) type {
    return struct {
        const values = blk: {
            var missing: usize = 0;
            for (names) |name| {
                var found = false;
                for (specs) |spec| {
                    if (std.mem.eql(u8, spec.name, name)) {
                        found = true;
                        break;
                    }
                }
                if (!found) missing += 1;
            }
            var out: [specs.len + missing]AttributeSpec = undefined;
            for (specs, 0..) |spec, index| {
                out[index] = validateAttributeSpec(spec);
            }
            var index = specs.len;
            for (names) |name| {
                var found = false;
                for (specs) |spec| {
                    if (std.mem.eql(u8, spec.name, name)) {
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    out[index] = attribute.any(name);
                    index += 1;
                }
            }
            validateAttributeSpecs(out[0..], "attribute_specs");
            break :blk out;
        };
    };
}

pub fn attributeSpecsWithNames(
    comptime specs: []const AttributeSpec,
    comptime names: []const []const u8,
) []const AttributeSpec {
    if (names.len == 0) return specs;
    return &attribute_specs_with_names_storage(specs, names).values;
}

pub const TypeSpec = struct {
    name: []const u8,
    interfaces: []const interfaces.InterfaceEntry = &.{},
};

pub const DialectSpec = struct {
    pub const default_version: u32 = 0;

    name: []const u8,
    version: u32 = default_version,
    operations: []const OperationSpec = &.{},
    types: []const TypeSpec = &.{},
    dialect_attributes: []const []const u8 = &.{},
    interfaces: []const interfaces.InterfaceEntry = &.{},
    op_interface_fallbacks: []const OpInterfaceFallbackEntry = &.{},
    type_interface_fallbacks: []const TypeInterfaceFallbackEntry = &.{},
};

pub const DialectSpecOptions = struct {
    version: u32 = DialectSpec.default_version,
    types: []const TypeSpec = &.{},
    dialect_attributes: []const []const u8 = &.{},
    interfaces: []const interfaces.InterfaceEntry = &.{},
    op_interface_fallbacks: []const OpInterfaceFallbackEntry = &.{},
    type_interface_fallbacks: []const TypeInterfaceFallbackEntry = &.{},
};

pub fn specNames(comptime spec: DialectSpec) []const []const u8 {
    const Names = struct {
        const values = blk: {
            var names: [spec.operations.len][]const u8 = undefined;
            for (spec.operations, &names) |operation_spec, *name| name.* = operation_spec.name;
            break :blk names;
        };
    };
    return &Names.values;
}

pub fn ResolvedKinds(comptime spec: DialectSpec) type {
    return struct {
        registry: *const interfaces.SealedOperationRegistry,
        operation_kinds: []const interfaces.OperationKindId,

        const Self = @This();

        const absent_kinds = blk: {
            var kinds: [spec.operations.len]interfaces.OperationKindId = undefined;
            @memset(&kinds, .invalid);
            break :blk kinds;
        };

        pub fn absent(sealed: *const interfaces.SealedOperationRegistry) Self {
            return .{ .registry = sealed, .operation_kinds = &absent_kinds };
        }

        pub inline fn named(self: Self, comptime name: []const u8) interfaces.OperationKind {
            const index = comptime index: {
                for (spec.operations, 0..) |op, index| {
                    if (std.mem.eql(u8, op.name, name)) break :index index;
                }
                @compileError("operation is absent from dialect spec: " ++ name);
            };
            return .{ .registry = self.registry, .id = self.operation_kinds[index], .name = name };
        }

        pub inline fn kind(self: Self, comptime Op: type) interfaces.OperationKind {
            return self.named(operationNameFor(Op));
        }
    };
}

pub fn resolveKinds(ctx: *Context, comptime spec: DialectSpec) error{DialectSchemaMismatch}!ResolvedKinds(spec) {
    const sealed = ctx.dialect_registry.operation_registry.sealed.?;
    const dialect = ctx.getDialect(spec.name) orelse return .absent(sealed);
    const names = specNames(spec);
    if (dialect.operation_names.len == 0) return .absent(sealed);
    if (dialect.operation_names.ptr != names.ptr) {
        if (dialect.operation_names.len != names.len) return error.DialectSchemaMismatch;
        for (dialect.operation_names, names) |loaded, expected| {
            if (!std.mem.eql(u8, loaded, expected)) return error.DialectSchemaMismatch;
        }
    }
    std.debug.assert(dialect.operation_kinds.len == names.len);
    return .{ .registry = sealed, .operation_kinds = dialect.operation_kinds };
}

pub fn dialectSpec(comptime DialectType: type, comptime options: DialectSpecOptions) DialectSpec {
    if (!@hasDecl(DialectType, "name")) @compileError("dialect type must declare name");
    return .{
        .version = options.version,
        .name = DialectType.name,
        .operations = operations(DialectType),
        .types = options.types,
        .dialect_attributes = options.dialect_attributes,
        .interfaces = options.interfaces,
        .op_interface_fallbacks = options.op_interface_fallbacks,
        .type_interface_fallbacks = options.type_interface_fallbacks,
    };
}

pub fn operationName(comptime dialect_name: []const u8, comptime mnemonic: []const u8) []const u8 {
    if (dialect_name.len == 0) @compileError("dialect name cannot be empty");
    if (mnemonic.len == 0) @compileError("operation mnemonic cannot be empty");
    return dialect_name ++ "." ++ mnemonic;
}

pub fn operationAttribute(comptime spec: OperationSpec, comptime attr_name: []const u8) AttributeSpec {
    inline for (spec.attribute_specs) |attribute_spec| {
        if (comptime std.mem.eql(u8, attribute_spec.name, attr_name)) return attribute_spec;
    }
    @compileError("unknown operation attribute: " ++ attr_name);
}

pub fn operationDialectAttributeName(comptime spec: OperationSpec, comptime attr_name: []const u8) []const u8 {
    const attribute_spec = comptime operationAttribute(spec, attr_name);
    return switch (attribute_spec.storage) {
        .dialect => |dialect_attr_name| dialect_attr_name,
        .any => @compileError("operation attribute does not declare dialect storage: " ++ attr_name),
        else => @compileError("operation attribute is not dialect-backed: " ++ attr_name),
    };
}

pub fn operationNames(comptime DialectType: type) type {
    return struct {
        pub fn name(comptime mnemonic: []const u8) []const u8 {
            return operationName(DialectType.name, mnemonic);
        }

        pub fn state(comptime OpType: type, loc: Location) Operation.State {
            return Operation.State.initStatic(operationNameFor(OpType), loc);
        }
    };
}

pub fn operationNameFor(comptime OpType: type) []const u8 {
    if (@hasDecl(OpType, "operation_name")) return OpType.operation_name;
    if (@hasDecl(OpType, "operation_spec")) return OpType.operation_spec.name;
    if (nestedOperationSpec(OpType)) |spec| return spec.name;
    @compileError("operation type must declare operation_name, operation_spec, or a nested operation template");
}

pub fn trait(comptime Trait: type) OperationTraitSpec {
    return .{
        .id = Trait.id,
        .entry = Trait.entry(),
        .traits = if (@hasDecl(Trait, "traits")) Trait.traits else .{},
    };
}

pub fn operation(comptime OpType: type) OperationSpec {
    return operationSpecWithName(operationNameFor(OpType), OpType);
}

fn operationSpecWithName(comptime name: []const u8, comptime OpType: type) OperationSpec {
    if (comptime @hasDecl(OpType, "operation_spec")) {
        validateOperationSpecSource(OpType);
        const metadata = OpType.operation_spec;
        if (!std.mem.eql(u8, metadata.name, name)) {
            @compileError("operation_spec.name must match operation_name");
        }
        return operationSpecFromMetadata(name, metadata, OpType);
    }

    if (comptime nestedOperationSpec(OpType)) |metadata| {
        validateNestedOperationSpecSource(OpType);
        if (!std.mem.eql(u8, metadata.name, name)) {
            @compileError("nested operation template name must match operation_name");
        }
        return operationSpecFromMetadata(name, metadata, OpType);
    }

    @compileError("operation type must declare operation_spec or a nested operation template");
}

fn operationSpecFromMetadata(comptime name: []const u8, comptime metadata: OperationSpec, comptime OpType: type) OperationSpec {
    return .{
        .name = name,
        .traits = metadata.traits,
        .shape = metadata.shape,
        .operand_names = metadata.operand_names,
        .result_names = metadata.result_names,
        .region_names = metadata.region_names,
        .successor_names = metadata.successor_names,
        .inherent_attribute_names = attributeNamesWithRequired(metadata.inherent_attribute_names, metadata.required_attribute_names),
        .required_attribute_names = metadata.required_attribute_names,
        .attribute_specs = attributeSpecsWithNames(metadata.attribute_specs, attributeNamesWithRequired(metadata.inherent_attribute_names, metadata.required_attribute_names)),
        .operand_segments = metadata.operand_segments,
        .result_segments = metadata.result_segments,
        .operand_type_constraints = metadata.operand_type_constraints,
        .result_type_constraints = metadata.result_type_constraints,
        .properties_model = metadata.properties_model,
        .interfaces = operationInterfaces(OpType, metadata.interfaces),
        .dynamic_traits = metadata.dynamic_traits,
    };
}

fn validateOperationSpecSource(comptime OpType: type) void {
    if (@hasDecl(OpType, "traits")) @compileError("operation_spec operations must not declare traits");
    if (@hasDecl(OpType, "shape")) @compileError("operation_spec operations must not declare shape");
    if (@hasDecl(OpType, "operand_names")) @compileError("operation_spec operations must not declare operand_names");
    if (@hasDecl(OpType, "result_names")) @compileError("operation_spec operations must not declare result_names");
    if (@hasDecl(OpType, "region_names")) @compileError("operation_spec operations must not declare region_names");
    if (@hasDecl(OpType, "successor_names")) @compileError("operation_spec operations must not declare successor_names");
    if (@hasDecl(OpType, "inherent_attribute_names")) @compileError("operation_spec operations must not declare inherent_attribute_names");
    if (@hasDecl(OpType, "required_attribute_names")) @compileError("operation_spec operations must not declare required_attribute_names");
    if (@hasDecl(OpType, "attribute_specs")) @compileError("operation_spec operations must not declare attribute_specs");
    if (@hasDecl(OpType, "operand_segments")) @compileError("operation_spec operations must not declare operand_segments");
    if (@hasDecl(OpType, "result_segments")) @compileError("operation_spec operations must not declare result_segments");
    if (@hasDecl(OpType, "operand_type_constraints")) @compileError("operation_spec operations must not declare operand_type_constraints");
    if (@hasDecl(OpType, "result_type_constraints")) @compileError("operation_spec operations must not declare result_type_constraints");
    if (@hasDecl(OpType, "properties_model")) @compileError("operation_spec operations must not declare properties_model");
    if (@hasDecl(OpType, "operation_interfaces")) @compileError("operation_spec operations must not declare operation_interfaces");
    if (@hasDecl(OpType, "dynamic_traits")) @compileError("operation_spec operations must not declare dynamic_traits");
}

fn validateNestedOperationSpecSource(comptime OpType: type) void {
    if (@hasDecl(OpType, "operation_spec")) @compileError("nested operation template operations must not declare operation_spec");
    if (@hasDecl(OpType, "traits")) @compileError("nested operation template operations must not declare traits");
    if (@hasDecl(OpType, "shape")) @compileError("nested operation template operations must not declare shape");
    if (@hasDecl(OpType, "operand_names")) @compileError("nested operation template operations must not declare operand_names");
    if (@hasDecl(OpType, "result_names")) @compileError("nested operation template operations must not declare result_names");
    if (@hasDecl(OpType, "region_names")) @compileError("nested operation template operations must not declare region_names");
    if (@hasDecl(OpType, "successor_names")) @compileError("nested operation template operations must not declare successor_names");
    if (@hasDecl(OpType, "inherent_attribute_names")) @compileError("nested operation template operations must not declare inherent_attribute_names");
    if (@hasDecl(OpType, "required_attribute_names")) @compileError("nested operation template operations must not declare required_attribute_names");
    if (@hasDecl(OpType, "attribute_specs")) @compileError("nested operation template operations must not declare attribute_specs");
    if (@hasDecl(OpType, "operand_segments")) @compileError("nested operation template operations must not declare operand_segments");
    if (@hasDecl(OpType, "result_segments")) @compileError("nested operation template operations must not declare result_segments");
    if (@hasDecl(OpType, "operand_type_constraints")) @compileError("nested operation template operations must not declare operand_type_constraints");
    if (@hasDecl(OpType, "result_type_constraints")) @compileError("nested operation template operations must not declare result_type_constraints");
    if (@hasDecl(OpType, "properties_model")) @compileError("nested operation template operations must not declare properties_model");
    if (@hasDecl(OpType, "operation_interfaces")) @compileError("nested operation template operations must not declare operation_interfaces");
    if (@hasDecl(OpType, "dynamic_traits")) @compileError("nested operation template operations must not declare dynamic_traits");
}

fn operation_spec_storage(comptime DialectType: type, comptime count: usize) type {
    const decls = comptime std.meta.declarations(DialectType);
    return struct {
        const values = blk: {
            const branches_per_declaration = 64 * 512;
            @setEvalBranchQuota(@max(1000, decls.len * branches_per_declaration));
            var out: [count]OperationSpec = undefined;
            var index: usize = 0;
            for (decls) |decl_name| {
                if (std.mem.eql(u8, decl_name, "spec")) continue;
                const decl_value = @field(DialectType, decl_name);
                if (isDialectOperationValue(decl_value)) {
                    out[index] = operation(decl_value);
                    index += 1;
                }
            }
            break :blk out;
        };
    };
}

pub fn operations(comptime DialectType: type) []const OperationSpec {
    const decls = comptime std.meta.declarations(DialectType);
    comptime var count: usize = 0;
    inline for (decls) |decl_name| {
        if (comptime std.mem.eql(u8, decl_name, "spec")) continue;
        const decl_value = @field(DialectType, decl_name);
        if (comptime isDialectOperationValue(decl_value)) count += 1;
    }
    return &operation_spec_storage(DialectType, count).values;
}

pub fn typeName(name: []const u8) TypeSpec {
    return .{ .name = name };
}

pub fn typeNames(comptime Names: type) []const TypeSpec {
    const decls = comptime std.meta.declarations(Names);
    comptime var count: usize = 0;
    inline for (decls) |decl_name| {
        const decl_value = @field(Names, decl_name);
        if (comptime typeSpecFromValue(decl_value) != null) count += 1;
    }

    const values = comptime blk: {
        var out: [count]TypeSpec = undefined;
        var index: usize = 0;
        for (decls) |decl_name| {
            const decl_value = @field(Names, decl_name);
            if (typeSpecFromValue(decl_value)) |spec| {
                out[index] = spec;
                index += 1;
            }
        }
        break :blk out;
    };
    return &values;
}

const LoadableDialectSpec = struct {
    spec: DialectSpec,
    operation_names: []const []const u8,
};

pub fn loadDialectSpec(ctx: *Context, comptime spec: DialectSpec) !void {
    const Loadable = struct {
        const value: LoadableDialectSpec = .{ .spec = spec, .operation_names = specNames(spec) };
    };
    return loadDialectSpecRuntime(ctx, &Loadable.value);
}

fn loadDialectSpecRuntime(ctx: *Context, loadable: *const LoadableDialectSpec) !void {
    const spec = loadable.spec;
    if (dialectSpecLoaded(ctx, loadable)) return;
    if (spec.operations.len != 0 and ctx.isSealed()) return error.RegistrySealed;
    const kinds = try ctx.prepareDialectLoadRecordStorage(spec.name, spec.operations.len, spec.types.len);
    const allocator = core.context.configurationInterfaceAllocator(ctx);
    ensureDialectSpecLoaded(ctx, spec) catch |err| {
        allocator.free(kinds);
        return err;
    };
    const dialect = ctx.getDialect(spec.name).?;
    allocator.free(dialect.operation_kinds);
    dialect.operation_kinds = kinds;
    dialect.operation_names = loadable.operation_names;
    try registerDialectAttributes(ctx, spec.dialect_attributes);
    try ctx.registerOperationBatch(spec.operations);

    for (spec.operations) |op| try registerOperationDetails(ctx, op);

    try ctx.registerTypeBatch(spec.types);
    for (spec.types) |typ| {
        for (typ.interfaces) |entry| {
            ctx.registerTypeInterface(typ.name, entry) catch |err| switch (err) {
                error.DuplicateInterface => {},
                else => return err,
            };
        }
    }

    for (spec.interfaces) |entry| {
        ctx.registerDialectInterface(spec.name, entry) catch |err| switch (err) {
            error.DuplicateInterface => {},
            else => return err,
        };
    }

    for (spec.op_interface_fallbacks) |entry| {
        ctx.registerDialectOpInterfaceFallback(spec.name, entry.id, entry.fallback) catch |err| switch (err) {
            error.DuplicateInterface => {},
            else => return err,
        };
    }

    for (spec.type_interface_fallbacks) |entry| {
        ctx.registerDialectTypeInterfaceFallback(spec.name, entry.id, entry.fallback) catch |err| switch (err) {
            error.DuplicateInterface => {},
            else => return err,
        };
    }
    dialect.loaded_spec = &loadable.spec;
}

fn registerOperationDetails(ctx: *Context, op: OperationSpec) !void {
    if (op.shape.hasConstraints()) {
        try ctx.registerOperationShape(op.name, op.shape);
    }
    if (op.operand_segments) |segment_spec| {
        try ctx.registerOperationOperandSegments(op.name, segment_spec);
    }
    if (op.result_segments) |segment_spec| {
        try ctx.registerOperationResultSegments(op.name, segment_spec);
    }
    for (op.operand_type_constraints) |constraint| {
        ctx.registerOperationOperandTypeConstraint(op.name, constraint) catch |err| switch (err) {
            error.DuplicateOperandTypeConstraint => {},
            else => return err,
        };
    }
    for (op.result_type_constraints) |constraint| {
        ctx.registerOperationResultTypeConstraint(op.name, constraint) catch |err| switch (err) {
            error.DuplicateResultTypeConstraint => {},
            else => return err,
        };
    }
    for (op.inherent_attribute_names) |attr_name| {
        ctx.registerOperationInherentAttributeName(op.name, attr_name) catch |err| switch (err) {
            error.DuplicateInherentAttributeName => {},
            else => return err,
        };
    }
    for (op.required_attribute_names) |attr_name| {
        ctx.registerOperationRequiredAttributeName(op.name, attr_name) catch |err| switch (err) {
            error.DuplicateRequiredAttributeName => {},
            error.DuplicateInherentAttributeName => {},
            else => return err,
        };
    }
    if (op.properties_model) |model| {
        ctx.registerOperationPropertiesModel(op.name, model) catch |err| switch (err) {
            error.DuplicateOperationProperties => {},
            else => return err,
        };
    }
    for (op.interfaces) |entry| {
        ctx.registerOperationInterface(op.name, entry) catch |err| switch (err) {
            error.DuplicateInterface => {},
            else => return err,
        };
    }
    for (op.dynamic_traits) |trait_spec| {
        _ = try ctx.registerOperation(op.name, trait_spec.traits);
        if (trait_spec.entry) |entry| {
            ctx.registerTraitDefinition(entry) catch |err| switch (err) {
                error.DuplicateTrait => {},
                else => return err,
            };
        }
        ctx.registerOperationTraitId(op.name, trait_spec.id) catch |err| switch (err) {
            error.DuplicateTrait => {},
            else => return err,
        };
    }
}

fn registerDialectAttributes(ctx: *Context, names: []const []const u8) !void {
    const equality = interfaces.AttributeEqualInterface.entry(&core.attribute.dialect_attr_eql_vtable);
    for (names) |name| {
        _ = try ctx.registerAttributeType(name, &.{equality});
    }
}

fn ensureDialectSpecLoaded(ctx: *Context, spec: DialectSpec) !void {
    if (ctx.dialect_registry.loaded.get(spec.name) != null) return;
    if (ctx.dialect_registry.load_state.get(spec.name)) |state| switch (state) {
        .loading => return,
        .loaded => {},
    };

    const table_allocator = core.context.configurationTableAllocator(ctx);
    const name_allocator = core.context.configurationNameAllocator(ctx);
    const interned = try ctx.dialect_registry.internDialectName(
        table_allocator,
        name_allocator,
        spec.name,
    );
    const state = try ctx.dialect_registry.load_state.getOrPut(table_allocator, interned);
    state.key_ptr.* = interned;
    const created_state = !state.found_existing;
    if (created_state) state.value_ptr.* = .loading;
    errdefer {
        if (created_state) _ = ctx.dialect_registry.load_state.remove(interned);
    }

    const dialect = try table_allocator.create(Dialect);
    errdefer table_allocator.destroy(dialect);
    dialect.* = Dialect.init(interned, ctx);

    const loaded = try ctx.dialect_registry.loaded.getOrPut(interned);
    loaded.key_ptr.* = interned;
    if (loaded.found_existing) {
        table_allocator.destroy(dialect);
    } else {
        loaded.value_ptr.* = dialect;
    }

    state.value_ptr.* = .loaded;
}

fn dialectSpecLoaded(ctx: *Context, loadable: *const LoadableDialectSpec) bool {
    const dialect = ctx.getDialect(loadable.spec.name) orelse return false;
    if (dialect.loaded_spec == &loadable.spec) return true;
    std.debug.assert(dialect.loaded_spec == null);
    return false;
}

fn operationInterfaces(comptime OpType: type, comptime metadata_interfaces: []const interfaces.InterfaceEntry) []const interfaces.InterfaceEntry {
    const explicit_interfaces = comptime if (@hasDecl(OpType, "operation_interfaces")) OpType.operation_interfaces else metadata_interfaces;
    const has_verify = comptime @hasDecl(OpType, "verify");
    const has_verify_regions = comptime @hasDecl(OpType, "verifyRegions");
    const has_verify_symbol_uses = comptime @hasDecl(OpType, "verifySymbolUses");
    const has_cse = comptime @hasDecl(OpType, "cseIncludeAttr");
    const has_fold = comptime @hasDecl(OpType, "fold");
    const include_verify = has_verify and !interfaceListHasId(explicit_interfaces, VerifyOpInterface.id);
    const include_verify_regions = has_verify_regions and !interfaceListHasId(explicit_interfaces, VerifyRegionOpInterface.id);
    const include_verify_symbol_uses = has_verify_symbol_uses and !interfaceListHasId(explicit_interfaces, interfaces.SymbolUserOpInterface.id);
    const include_cse = has_cse and !interfaceListHasId(explicit_interfaces, interfaces.CseOpInterface.id);
    const include_fold = has_fold and !interfaceListHasId(explicit_interfaces, interfaces.FoldOpInterface.id);

    comptime var count: usize = explicit_interfaces.len;
    if (include_verify) count += 1;
    if (include_verify_regions) count += 1;
    if (include_verify_symbol_uses) count += 1;
    if (include_cse) count += 1;
    if (include_fold) count += 1;

    const values = comptime blk: {
        var out: [count]interfaces.InterfaceEntry = undefined;
        var index: usize = 0;
        for (explicit_interfaces) |entry| {
            out[index] = entry;
            index += 1;
        }
        if (include_verify) {
            out[index] = VerifyOpInterface.entryFor(OpType.verify);
            index += 1;
        }
        if (include_verify_regions) {
            out[index] = VerifyRegionOpInterface.entryFor(OpType.verifyRegions);
            index += 1;
        }
        if (include_verify_symbol_uses) {
            out[index] = interfaces.SymbolUserOpInterface.entryFor(OpType.verifySymbolUses);
            index += 1;
        }
        if (include_cse) {
            out[index] = cseEntry(OpType);
            index += 1;
        }
        if (include_fold) {
            out[index] = interfaces.FoldOpInterface.entryFor(OpType.fold);
            index += 1;
        }
        break :blk out;
    };
    return &values;
}

fn interfaceListHasId(comptime entries: []const interfaces.InterfaceEntry, comptime id: interfaces.InterfaceId) bool {
    for (entries) |entry| {
        if (entry.id == id) return true;
    }
    return false;
}

fn cseEntry(comptime OpType: type) interfaces.InterfaceEntry {
    if (comptime @hasDecl(OpType, "cseCommuteOperands")) {
        return interfaces.CseOpInterface.keyPolicyEntryFor(
            OpType.cseIncludeAttr,
            OpType.cseCommuteOperands,
        );
    }
    return interfaces.CseOpInterface.entryFor(OpType.cseIncludeAttr);
}

fn isDialectOperationValue(comptime value: anytype) bool {
    if (@typeInfo(@TypeOf(value)) != .type) return false;
    switch (@typeInfo(value)) {
        .@"struct", .@"enum", .@"union", .@"opaque" => {},
        else => return false,
    }
    return @hasDecl(value, "operation_name") or
        @hasDecl(value, "operation_spec") or
        nestedOperationSpec(value) != null;
}

fn nestedOperationSpec(comptime OpType: type) ?OperationSpec {
    inline for (.{ "def", "leaf", "term", "template" }) |decl_name| {
        if (comptime @hasDecl(OpType, decl_name)) {
            if (nestedOperationSpecFromValue(@field(OpType, decl_name))) |spec| return spec;
        }
    }
    return null;
}

fn nestedOperationSpecFromValue(comptime value: anytype) ?OperationSpec {
    if (@typeInfo(@TypeOf(value)) != .type) return null;
    switch (@typeInfo(value)) {
        .@"struct", .@"enum", .@"union", .@"opaque" => {},
        else => return null,
    }
    if (!@hasDecl(value, "operation_spec")) return null;
    return value.operation_spec;
}

fn typeSpecFromValue(comptime value: anytype) ?TypeSpec {
    if (@TypeOf(value) == TypeSpec) return value;
    const name = asString(value);
    if (name.len == 0) return null;
    return typeName(name);
}

fn asString(comptime value: anytype) []const u8 {
    const value_type = @TypeOf(value);
    return switch (@typeInfo(value_type)) {
        .pointer => |ptr_info| switch (ptr_info.size) {
            .slice => if (ptr_info.child == u8) value else "",
            .one => switch (@typeInfo(ptr_info.child)) {
                .array => |arr_info| if (arr_info.child == u8) value[0..] else "",
                else => "",
            },
            else => "",
        },
        else => "",
    };
}
