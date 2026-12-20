const std = @import("std");
const core = @import("../root.zig");
const spec_mod = @import("spec.zig");
const Operation = core.Operation;
const Location = core.Location;
const interfaces = core.interfaces;
const core_traits = core.traits;
const VerifyOpInterface = core.VerifyOpInterface;

const AttributeSpec = spec_mod.AttributeSpec;
const OperationLayout = spec_mod.OperationLayout;
const OperationSpec = spec_mod.OperationSpec;
const OperationTraitSpec = spec_mod.OperationTraitSpec;
const attributeNamesFromSpecs = spec_mod.attributeNamesFromSpecs;
const attributeNamesWithRequired = spec_mod.attributeNamesWithRequired;
const attributeSpecsFromDecl = spec_mod.attributeSpecsFromDecl;
const attributeSpecsWithNames = spec_mod.attributeSpecsWithNames;
const attributeSpecsWithRequired = spec_mod.attributeSpecsWithRequired;
const componentNamesFromValue = spec_mod.componentNamesFromValue;
const operationNames = spec_mod.operationNames;
const trait = spec_mod.trait;
const tryComponentNames = spec_mod.tryComponentNames;

pub const shape = struct {
    pub fn of(comptime spec: anytype) interfaces.OperationShape {
        comptime validateSpec(@TypeOf(spec));
        return .{
            .operands = field(spec, "operands"),
            .results = field(spec, "results"),
            .regions = field(spec, "regions"),
            .successors = field(spec, "successors"),
        };
    }

    pub fn fixed(
        comptime operands: anytype,
        comptime results: anytype,
        comptime regions: anytype,
        comptime successors: anytype,
    ) interfaces.OperationShape {
        return of(.{
            .operands = operands,
            .results = results,
            .regions = regions,
            .successors = successors,
        });
    }

    pub fn leaf(comptime operands: anytype, comptime results: anytype) interfaces.OperationShape {
        return of(.{
            .operands = operands,
            .results = results,
            .regions = 0,
            .successors = 0,
        });
    }

    pub fn noNested(comptime spec: anytype) interfaces.OperationShape {
        comptime validateNoNestedSpec(@TypeOf(spec));
        const base = of(spec);
        return .{
            .operands = base.operands,
            .results = base.results,
            .regions = interfaces.CountRange.exactly(0),
            .successors = interfaces.CountRange.exactly(0),
        };
    }

    pub fn exactly(comptime count: usize) interfaces.CountRange {
        return interfaces.CountRange.exactly(count);
    }

    pub fn atLeast(comptime count: usize) interfaces.CountRange {
        return interfaces.CountRange.atLeast(count);
    }

    pub fn atMost(comptime count: usize) interfaces.CountRange {
        return interfaces.CountRange.atMost(count);
    }

    pub fn between(comptime min: usize, comptime max: usize) interfaces.CountRange {
        return interfaces.CountRange.between(min, max);
    }

    pub fn any() interfaces.CountRange {
        return .{};
    }

    pub fn range(comptime value: anytype) interfaces.CountRange {
        return rangeFrom(value);
    }

    fn field(comptime spec: anytype, comptime name: []const u8) interfaces.CountRange {
        if (comptime @hasField(@TypeOf(spec), name)) {
            return rangeFrom(@field(spec, name));
        }
        return .{};
    }

    fn rangeFrom(comptime value: anytype) interfaces.CountRange {
        const Value = @TypeOf(value);
        if (Value == interfaces.CountRange) return value;
        return switch (@typeInfo(Value)) {
            .comptime_int => blk: {
                if (value < 0) @compileError("operation shape count cannot be negative");
                break :blk interfaces.CountRange.exactly(@as(usize, value));
            },
            .int => |int_info| blk: {
                if (int_info.signedness == .signed and value < 0) {
                    @compileError("operation shape count cannot be negative");
                }
                break :blk interfaces.CountRange.exactly(@intCast(value));
            },
            .pointer => |pointer_info| switch (pointer_info.size) {
                .one => switch (@typeInfo(pointer_info.child)) {
                    .array => |array_info| blk: {
                        if (array_info.child == u8) {
                            @compileError("operation shape fields must use a list of component names, not one component name");
                        }
                        tryComponentNames(value.*, "shape");
                        break :blk interfaces.CountRange.exactly(array_info.len);
                    },
                    .@"struct" => |struct_info| blk: {
                        tryComponentNames(value.*, "shape");
                        break :blk interfaces.CountRange.exactly(struct_info.field_names.len);
                    },
                    else => @compileError("operation shape fields must be integer counts, CountRange values, or component name lists"),
                },
                .slice => blk: {
                    tryComponentNames(value, "shape");
                    break :blk interfaces.CountRange.exactly(value.len);
                },
                else => @compileError("operation shape fields must be integer counts, CountRange values, or component name lists"),
            },
            .array => |array_info| blk: {
                if (array_info.child == u8) {
                    @compileError("operation shape fields must use a list of component names, not one component name");
                }
                tryComponentNames(value, "shape");
                break :blk interfaces.CountRange.exactly(array_info.len);
            },
            .@"struct" => |struct_info| blk: {
                tryComponentNames(value, "shape");
                break :blk interfaces.CountRange.exactly(struct_info.field_names.len);
            },
            else => @compileError("operation shape fields must be integer counts or CountRange values"),
        };
    }

    fn validateSpec(comptime Spec: type) void {
        switch (@typeInfo(Spec)) {
            .@"struct" => |struct_info| {
                inline for (struct_info.field_names) |field_name| {
                    if (!std.mem.eql(u8, field_name, "operands") and
                        !std.mem.eql(u8, field_name, "results") and
                        !std.mem.eql(u8, field_name, "regions") and
                        !std.mem.eql(u8, field_name, "successors"))
                    {
                        @compileError("unknown operation shape field: " ++ field_name);
                    }
                }
            },
            else => @compileError("operation shape spec must be a struct literal"),
        }
    }

    fn validateNoNestedSpec(comptime Spec: type) void {
        validateSpec(Spec);
        if (@hasField(Spec, "regions")) @compileError("noNested operation shape cannot specify regions");
        if (@hasField(Spec, "successors")) @compileError("noNested operation shape cannot specify successors");
    }
};

pub const segments = struct {
    pub const operand_attribute_name = "operand_segment_sizes";
    pub const result_attribute_name = "result_segment_sizes";

    pub fn operands(comptime values: anytype) interfaces.OperationSegmentSpec {
        return sized(operand_attribute_name, values);
    }

    pub fn results(comptime values: anytype) interfaces.OperationSegmentSpec {
        return sized(result_attribute_name, values);
    }

    pub fn sized(comptime attribute_name: []const u8, comptime values: anytype) interfaces.OperationSegmentSpec {
        if (attribute_name.len == 0) @compileError("operation segment attribute name cannot be empty");
        const segment_ranges = ranges(values);
        if (segment_ranges.len == 0) @compileError("operation segment declaration cannot be empty");
        return .{
            .attribute_name = attribute_name,
            .segments = segment_ranges,
        };
    }

    fn ranges(comptime values: anytype) []const interfaces.CountRange {
        const Values = @TypeOf(values);
        if (Values == []const interfaces.CountRange) return values;
        return switch (@typeInfo(Values)) {
            .pointer => |pointer_info| switch (pointer_info.size) {
                .one => switch (@typeInfo(pointer_info.child)) {
                    .array => rangesFromArray(values.*),
                    .@"struct" => |struct_info| blk: {
                        if (!struct_info.is_tuple) @compileError("operation segment values must be a comptime slice, array, or tuple");
                        break :blk rangesFromTuple(values.*);
                    },
                    else => @compileError("operation segment values must be a comptime slice, array, or tuple"),
                },
                .slice => rangesFromSlice(values),
                else => @compileError("operation segment values must be a comptime slice, array, or tuple"),
            },
            .array => rangesFromArray(values),
            .@"struct" => |struct_info| blk: {
                if (!struct_info.is_tuple) @compileError("operation segment values must be a comptime slice, array, or tuple");
                break :blk rangesFromTuple(values);
            },
            else => @compileError("operation segment values must be a comptime slice, array, or tuple"),
        };
    }

    fn rangesFromSlice(comptime values: anytype) []const interfaces.CountRange {
        const value = comptime blk: {
            var out: [values.len]interfaces.CountRange = undefined;
            for (values, 0..) |segment, index| {
                out[index] = shape.range(segment);
            }
            break :blk out;
        };
        return &value;
    }

    fn rangesFromArray(comptime values: anytype) []const interfaces.CountRange {
        const value = comptime blk: {
            var out: [values.len]interfaces.CountRange = undefined;
            for (values, 0..) |segment, index| {
                out[index] = shape.range(segment);
            }
            break :blk out;
        };
        return &value;
    }

    fn rangesFromTuple(comptime values: anytype) []const interfaces.CountRange {
        const struct_info = @typeInfo(@TypeOf(values)).@"struct";
        const value = comptime blk: {
            var out: [struct_info.field_names.len]interfaces.CountRange = undefined;
            for (struct_info.field_names, 0..) |name, index| {
                out[index] = shape.range(@field(values, name));
            }
            break :blk out;
        };
        return &value;
    }
};

pub const opSpec = struct {
    pub const Options = struct {
        traits: interfaces.OperationTraits = .{},
        attrs: []const []const u8 = &.{},
        required_attrs: []const []const u8 = &.{},
        attribute_specs: []const AttributeSpec = &.{},
        operand_segments: ?interfaces.OperationSegmentSpec = null,
        result_segments: ?interfaces.OperationSegmentSpec = null,
        operand_types: []const interfaces.OperationTypeConstraint = &.{},
        result_types: []const interfaces.OperationTypeConstraint = &.{},
        properties: ?interfaces.OperationPropertiesModel = null,
        interfaces: []const interfaces.InterfaceEntry = &.{},
        dynamic_traits: []const OperationTraitSpec = &.{},
    };

    pub fn dialect(comptime Target: type) type {
        const Names = namesFor(Target);
        return struct {
            pub fn name(comptime mnemonic: []const u8) []const u8 {
                return Names.name(mnemonic);
            }

            pub fn state(comptime OpType: type, loc: Location) Operation.State {
                return Names.state(OpType, loc);
            }

            pub fn define(comptime spec: anytype) OperationSpec {
                comptime validateDecl(@TypeOf(spec), "mnemonic");
                return shapedWithLayout(Names.name(@field(spec, "mnemonic")), shapeFromDecl(spec), layoutFromDecl(spec), optionsFromDecl(spec));
            }

            pub fn leaf(comptime spec: anytype) OperationSpec {
                comptime validateDecl(@TypeOf(spec), "mnemonic");
                return shapedWithLayout(Names.name(@field(spec, "mnemonic")), leafShapeFromDecl(spec), layoutFromDecl(spec), optionsFromDecl(spec));
            }

            pub fn terminator(comptime spec: anytype) OperationSpec {
                comptime validateDecl(@TypeOf(spec), "mnemonic");
                return shapedWithLayout(Names.name(@field(spec, "mnemonic")), terminatorShapeFromDecl(spec), layoutFromDecl(spec), terminatorOptionsFromDecl(spec));
            }
        };
    }

    pub fn define(comptime spec: anytype) OperationSpec {
        comptime validateDecl(@TypeOf(spec), "name");
        return shapedWithLayout(@field(spec, "name"), shapeFromDecl(spec), layoutFromDecl(spec), optionsFromDecl(spec));
    }

    pub fn terminator(comptime spec: anytype) OperationSpec {
        comptime validateDecl(@TypeOf(spec), "name");
        return shapedWithLayout(@field(spec, "name"), terminatorShapeFromDecl(spec), layoutFromDecl(spec), terminatorOptionsFromDecl(spec));
    }

    pub fn shaped(comptime full_name: []const u8, comptime op_shape: interfaces.OperationShape, comptime options: Options) OperationSpec {
        return shapedWithLayout(full_name, op_shape, .{}, options);
    }

    pub fn dynamicTraits(comptime values: anytype) []const OperationTraitSpec {
        return asSlice(OperationTraitSpec, values, "dynamic_traits");
    }

    pub fn verifier(comptime verify_fn: *const fn (op_ptr: *const anyopaque) anyerror!void) interfaces.InterfaceEntry {
        return VerifyOpInterface.entryFor(verify_fn);
    }

    fn shapedWithLayout(comptime full_name: []const u8, comptime op_shape: interfaces.OperationShape, comptime op_layout: OperationLayout, comptime options: Options) OperationSpec {
        if (full_name.len == 0) @compileError("operation name cannot be empty");
        validateLayout(op_shape, op_layout);
        return .{
            .name = full_name,
            .shape = op_shape,
            .operand_names = op_layout.operands,
            .result_names = op_layout.results,
            .region_names = op_layout.regions,
            .successor_names = op_layout.successors,
            .traits = options.traits,
            .inherent_attribute_names = attributeNamesWithRequired(options.attrs, options.required_attrs),
            .required_attribute_names = options.required_attrs,
            .attribute_specs = attributeSpecsWithNames(options.attribute_specs, attributeNamesWithRequired(options.attrs, options.required_attrs)),
            .operand_segments = options.operand_segments,
            .result_segments = options.result_segments,
            .operand_type_constraints = options.operand_types,
            .result_type_constraints = options.result_types,
            .properties_model = options.properties,
            .interfaces = options.interfaces,
            .dynamic_traits = options.dynamic_traits,
        };
    }

    fn layoutFromDecl(comptime spec: anytype) OperationLayout {
        return .{
            .operands = layoutField(spec, "operands", "operand_names"),
            .results = layoutField(spec, "results", "result_names"),
            .regions = layoutField(spec, "regions", "region_names"),
            .successors = layoutField(spec, "successors", "successor_names"),
        };
    }

    fn shapeFromDecl(comptime spec: anytype) interfaces.OperationShape {
        const Spec = @TypeOf(spec);
        if (comptime @hasField(Spec, "shape")) {
            if (@hasField(Spec, "operands")) @compileError("operation declaration cannot specify both shape and operands");
            if (@hasField(Spec, "results")) @compileError("operation declaration cannot specify both shape and results");
            if (@hasField(Spec, "regions")) @compileError("operation declaration cannot specify both shape and regions");
            if (@hasField(Spec, "successors")) @compileError("operation declaration cannot specify both shape and successors");
            return shapeFromValue(@field(spec, "shape"));
        }
        return .{
            .operands = shapeField(spec, "operands"),
            .results = shapeField(spec, "results"),
            .regions = shapeField(spec, "regions"),
            .successors = shapeField(spec, "successors"),
        };
    }

    fn terminatorShapeFromDecl(comptime spec: anytype) interfaces.OperationShape {
        const Spec = @TypeOf(spec);
        if (@hasField(Spec, "shape")) @compileError("terminator operation declaration cannot specify shape");
        return .{
            .operands = shapeField(spec, "operands"),
            .results = shapeFieldOrExact(spec, "results", 0),
            .regions = shapeFieldOrExact(spec, "regions", 0),
            .successors = shapeFieldOrExact(spec, "successors", 0),
        };
    }

    fn shapeFromValue(comptime value: anytype) interfaces.OperationShape {
        const Value = @TypeOf(value);
        if (Value == interfaces.OperationShape) return value;
        return shape.of(value);
    }

    fn leafShapeFromDecl(comptime spec: anytype) interfaces.OperationShape {
        const Spec = @TypeOf(spec);
        if (@hasField(Spec, "shape")) @compileError("leaf operation declaration cannot specify shape");
        if (@hasField(Spec, "regions")) @compileError("leaf operation declaration cannot specify regions");
        if (@hasField(Spec, "successors")) @compileError("leaf operation declaration cannot specify successors");
        return .{
            .operands = shapeField(spec, "operands"),
            .results = shapeField(spec, "results"),
            .regions = interfaces.CountRange.exactly(0),
            .successors = interfaces.CountRange.exactly(0),
        };
    }

    fn shapeField(comptime spec: anytype, comptime name: []const u8) interfaces.CountRange {
        if (comptime @hasField(@TypeOf(spec), name)) return shape.rangeFrom(@field(spec, name));
        return .{};
    }

    fn layoutField(comptime spec: anytype, comptime shape_name: []const u8, comptime names_name: []const u8) []const []const u8 {
        const inferred = if (comptime @hasField(@TypeOf(spec), shape_name))
            componentNamesFromValue(@field(spec, shape_name), shape_name)
        else
            &.{};
        if (comptime @hasField(@TypeOf(spec), names_name)) {
            const explicit = componentNamesFromValue(@field(spec, names_name), names_name);
            if (inferred.len != 0) {
                @compileError("operation declaration cannot specify both named " ++ shape_name ++ " and " ++ names_name);
            }
            return explicit;
        }
        return inferred;
    }

    fn validateLayout(comptime op_shape: interfaces.OperationShape, comptime op_layout: OperationLayout) void {
        validateLayoutRange(op_shape.operands, op_layout.operands, "operand");
        validateLayoutRange(op_shape.results, op_layout.results, "result");
        validateLayoutRange(op_shape.regions, op_layout.regions, "region");
        validateLayoutRange(op_shape.successors, op_layout.successors, "successor");
    }

    fn validateLayoutRange(comptime range: interfaces.CountRange, comptime names: []const []const u8, comptime kind: []const u8) void {
        if (range.max) |max| {
            if (names.len > max) {
                @compileError("operation " ++ kind ++ " names cannot exceed the operation shape maximum");
            }
        }
    }

    fn shapeFieldOrExact(comptime spec: anytype, comptime name: []const u8, comptime count: usize) interfaces.CountRange {
        if (comptime @hasField(@TypeOf(spec), name)) return shape.rangeFrom(@field(spec, name));
        return interfaces.CountRange.exactly(count);
    }

    fn optionsFromDecl(comptime spec: anytype) Options {
        const attr_specs = attributeSpecsFromDecl(spec, "attrs");
        const required_attr_specs = attributeSpecsFromDecl(spec, "required_attrs");
        return .{
            .traits = declField(spec, "traits", interfaces.OperationTraits{}),
            .attrs = attributeNamesFromSpecs(attr_specs),
            .required_attrs = attributeNamesFromSpecs(required_attr_specs),
            .attribute_specs = attributeSpecsWithRequired(attr_specs, required_attr_specs),
            .operand_segments = segmentDecl(spec, "operand_segments"),
            .result_segments = segmentDecl(spec, "result_segments"),
            .operand_types = declSlice(interfaces.OperationTypeConstraint, spec, "operand_types"),
            .result_types = declSlice(interfaces.OperationTypeConstraint, spec, "result_types"),
            .properties = declField(spec, "properties", @as(?interfaces.OperationPropertiesModel, null)),
            .interfaces = declSlice(interfaces.InterfaceEntry, spec, "interfaces"),
            .dynamic_traits = if (comptime @hasField(@TypeOf(spec), "dynamic_traits")) dynamicTraits(@field(spec, "dynamic_traits")) else &.{},
        };
    }

    fn terminatorOptionsFromDecl(comptime spec: anytype) Options {
        return optionsWithDynamicTrait(optionsFromDecl(spec), trait(core_traits.Terminator));
    }

    fn declField(comptime spec: anytype, comptime name: []const u8, comptime default: anytype) @TypeOf(default) {
        if (comptime @hasField(@TypeOf(spec), name)) return @field(spec, name);
        return default;
    }

    fn declSlice(comptime Element: type, comptime spec: anytype, comptime name: []const u8) []const Element {
        if (comptime !@hasField(@TypeOf(spec), name)) return &.{};
        return asSlice(Element, @field(spec, name), name);
    }

    fn segmentDecl(comptime spec: anytype, comptime name: []const u8) ?interfaces.OperationSegmentSpec {
        if (comptime !@hasField(@TypeOf(spec), name)) return null;
        const value = @field(spec, name);
        if (@TypeOf(value) != interfaces.OperationSegmentSpec) {
            @compileError("operation declaration field " ++ name ++ " must be an OperationSegmentSpec");
        }
        return value;
    }

    fn asSlice(comptime Element: type, comptime values: anytype, comptime name: []const u8) []const Element {
        const Values = @TypeOf(values);
        if (Values == []const Element) return values;
        switch (@typeInfo(Values)) {
            .pointer => |pointer_info| {
                switch (pointer_info.size) {
                    .one => switch (@typeInfo(pointer_info.child)) {
                        .array => |array_info| {
                            const typed = comptime blk: {
                                var out: [array_info.len]Element = undefined;
                                for (values.*, 0..) |value, index| {
                                    out[index] = asElement(Element, value);
                                }
                                break :blk out;
                            };
                            return &typed;
                        },
                        .@"struct" => |struct_info| {
                            if (!struct_info.is_tuple) @compileError("operation declaration field " ++ name ++ " must be a comptime slice, array, or tuple");
                            const typed = comptime blk: {
                                var out: [struct_info.field_names.len]Element = undefined;
                                for (struct_info.field_names, 0..) |field_name, index| {
                                    out[index] = asElement(Element, @field(values.*, field_name));
                                }
                                break :blk out;
                            };
                            return &typed;
                        },
                        else => @compileError("operation declaration field " ++ name ++ " must be a comptime slice or array pointer"),
                    },
                    .slice => {
                        const typed = comptime blk: {
                            var out: [values.len]Element = undefined;
                            for (values, 0..) |value, index| {
                                out[index] = asElement(Element, value);
                            }
                            break :blk out;
                        };
                        return &typed;
                    },
                    else => @compileError("operation declaration field " ++ name ++ " must be a comptime slice or array pointer"),
                }
            },
            .array => |array_info| {
                const typed = comptime blk: {
                    var out: [array_info.len]Element = undefined;
                    for (values, 0..) |value, index| {
                        out[index] = asElement(Element, value);
                    }
                    break :blk out;
                };
                return &typed;
            },
            .@"struct" => |struct_info| {
                if (!struct_info.is_tuple) @compileError("operation declaration field " ++ name ++ " must be a comptime slice, array, or tuple");
                const typed = comptime blk: {
                    var out: [struct_info.field_names.len]Element = undefined;
                    for (struct_info.field_names, 0..) |field_name, index| {
                        out[index] = asElement(Element, @field(values, field_name));
                    }
                    break :blk out;
                };
                return &typed;
            },
            else => @compileError("operation declaration field " ++ name ++ " must be a comptime slice or array pointer"),
        }
    }

    fn asElement(comptime Element: type, comptime value: anytype) Element {
        const Value = @TypeOf(value);
        if (Element == OperationTraitSpec and Value == type) return trait(value);
        if (Value == Element) return value;
        return switch (@typeInfo(Element)) {
            .@"struct" => |element_info| blk: {
                var out: Element = undefined;
                for (element_info.field_names) |field_name| {
                    @field(out, field_name) = @field(value, field_name);
                }
                break :blk out;
            },
            else => value,
        };
    }

    fn optionsWithDynamicTrait(comptime options: Options, comptime trait_spec: OperationTraitSpec) Options {
        return .{
            .traits = options.traits.merge(trait_spec.traits),
            .attrs = options.attrs,
            .required_attrs = options.required_attrs,
            .attribute_specs = options.attribute_specs,
            .operand_segments = options.operand_segments,
            .result_segments = options.result_segments,
            .operand_types = options.operand_types,
            .result_types = options.result_types,
            .properties = options.properties,
            .interfaces = options.interfaces,
            .dynamic_traits = dynamicTraitsWith(options.dynamic_traits, trait_spec),
        };
    }

    fn dynamicTraitsWith(comptime dynamic_traits: []const OperationTraitSpec, comptime trait_spec: OperationTraitSpec) []const OperationTraitSpec {
        for (dynamic_traits) |existing| {
            if (existing.id == trait_spec.id) @compileError("operation dynamic trait is duplicated");
        }
        const values = comptime blk: {
            var out: [dynamic_traits.len + 1]OperationTraitSpec = undefined;
            for (dynamic_traits, 0..) |existing, index| {
                out[index] = existing;
            }
            out[dynamic_traits.len] = trait_spec;
            break :blk out;
        };
        return &values;
    }

    fn validateDecl(comptime Spec: type, comptime name_field: []const u8) void {
        switch (@typeInfo(Spec)) {
            .@"struct" => |struct_info| {
                if (!@hasField(Spec, name_field)) @compileError("operation declaration must declare " ++ name_field);
                inline for (struct_info.field_names) |field_name| {
                    if (!isDeclField(field_name, name_field)) {
                        @compileError("unknown operation declaration field: " ++ field_name);
                    }
                }
            },
            else => @compileError("operation declaration must be a struct literal"),
        }
    }

    fn isDeclField(comptime field_name: []const u8, comptime name_field: []const u8) bool {
        return std.mem.eql(u8, field_name, name_field) or
            std.mem.eql(u8, field_name, "shape") or
            std.mem.eql(u8, field_name, "operands") or
            std.mem.eql(u8, field_name, "operand_names") or
            std.mem.eql(u8, field_name, "results") or
            std.mem.eql(u8, field_name, "result_names") or
            std.mem.eql(u8, field_name, "regions") or
            std.mem.eql(u8, field_name, "region_names") or
            std.mem.eql(u8, field_name, "successors") or
            std.mem.eql(u8, field_name, "successor_names") or
            std.mem.eql(u8, field_name, "traits") or
            std.mem.eql(u8, field_name, "attrs") or
            std.mem.eql(u8, field_name, "required_attrs") or
            std.mem.eql(u8, field_name, "operand_segments") or
            std.mem.eql(u8, field_name, "result_segments") or
            std.mem.eql(u8, field_name, "operand_types") or
            std.mem.eql(u8, field_name, "result_types") or
            std.mem.eql(u8, field_name, "properties") or
            std.mem.eql(u8, field_name, "interfaces") or
            std.mem.eql(u8, field_name, "dynamic_traits");
    }

    fn namesFor(comptime Target: type) type {
        if (comptime isDialectType(Target)) return operationNames(Target);
        if (comptime isOperationNamesType(Target)) return Target;
        @compileError("opSpec.dialect expects a dialect type or operationNames result");
    }

    fn isDialectType(comptime Target: type) bool {
        if (!@hasDecl(Target, "name")) return false;
        return switch (@typeInfo(@TypeOf(@field(Target, "name")))) {
            .pointer => true,
            else => false,
        };
    }

    fn isOperationNamesType(comptime Target: type) bool {
        if (!@hasDecl(Target, "name")) return false;
        if (!@hasDecl(Target, "state")) return false;
        return switch (@typeInfo(@TypeOf(@field(Target, "name")))) {
            .@"fn" => true,
            else => false,
        };
    }
};

pub const typeConstraint = struct {
    pub fn exact(comptime index: usize, comptime type_name: []const u8) interfaces.OperationTypeConstraint {
        return .{
            .index = index,
            .type_name = type_name,
        };
    }

    pub fn parameterized(comptime index: usize, comptime type_name: []const u8) interfaces.OperationTypeConstraint {
        return .{
            .index = index,
            .type_name = type_name,
            .allow_parameterized = true,
        };
    }
};
