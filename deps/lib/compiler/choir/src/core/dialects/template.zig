const std = @import("std");
const core = @import("../root.zig");
const spec_mod = @import("spec.zig");
const op_spec_mod = @import("op_spec.zig");
const Type = core.Type;
const IrValue = core.Value;
const Location = core.Location;
const Operation = core.Operation;
const Block = core.Block;
const Region = core.Region;
const OperationBuilder = core.OperationBuilder;
const Attribute = core.Attribute;
const interfaces = core.interfaces;
const Context = core.Context;

const AttributeStorage = spec_mod.AttributeStorage;
const OperationSpec = spec_mod.OperationSpec;
const attributeSpecsWithNames = spec_mod.attributeSpecsWithNames;
const opSpec = op_spec_mod.opSpec;
const operand = spec_mod.operand;
const operandSegmentValue = spec_mod.operandSegmentValue;
const operandSegmentValues = spec_mod.operandSegmentValues;
const operationAttribute = spec_mod.operationAttribute;
const operationDialectAttributeName = spec_mod.operationDialectAttributeName;
const operationName = spec_mod.operationName;
const optionalOperand = spec_mod.optionalOperand;
const optionalRegion = spec_mod.optionalRegion;
const optionalResult = spec_mod.optionalResult;
const optionalSuccessor = spec_mod.optionalSuccessor;
const region = spec_mod.region;
const result = spec_mod.result;
const resultSegmentValue = spec_mod.resultSegmentValue;
const resultSegmentValues = spec_mod.resultSegmentValues;
const shape = op_spec_mod.shape;
const successor = spec_mod.successor;

fn validateOperationAttributeStorage(comptime spec: OperationSpec, comptime attr_name: []const u8, comptime expected: std.meta.Tag(AttributeStorage)) void {
    const attribute_spec = comptime operationAttribute(spec, attr_name);
    const actual = comptime std.meta.activeTag(attribute_spec.storage);
    if (actual == expected) return;
    if (actual == .any) @compileError("operation attribute does not declare storage kind: " ++ attr_name);
    @compileError("operation attribute storage kind does not match accessor: " ++ attr_name);
}

fn operationAttributeAccessors(comptime OpType: type, comptime spec: OperationSpec) type {
    return struct {
        pub fn setI64Attr(self: OpType, comptime attr_name: []const u8, value: i64) !void {
            validateOperationAttributeStorage(spec, attr_name, .i64);
            try self.op.setAttr(attr_name, try self.op.getContext().getI64Attr(value));
        }

        pub fn getI64Attr(self: OpType, comptime attr_name: []const u8) ?i64 {
            validateOperationAttributeStorage(spec, attr_name, .i64);
            const attribute_value = self.op.getAttrAs(Attribute.IntegerAttr, attr_name) orelse return null;
            return attribute_value.getValue();
        }

        pub fn setBoolAttr(self: OpType, comptime attr_name: []const u8, value: bool) !void {
            validateOperationAttributeStorage(spec, attr_name, .bool);
            try self.op.setAttr(attr_name, try self.op.getContext().getBoolAttr(value));
        }

        pub fn getBoolAttr(self: OpType, comptime attr_name: []const u8) ?bool {
            validateOperationAttributeStorage(spec, attr_name, .bool);
            const attribute_value = self.op.getAttrAs(Attribute.BoolAttr, attr_name) orelse return null;
            return attribute_value.getValue();
        }

        pub fn setStringAttr(self: OpType, comptime attr_name: []const u8, value: []const u8) !void {
            validateOperationAttributeStorage(spec, attr_name, .string);
            try self.op.setAttr(attr_name, try self.op.getContext().getStringAttr(value));
        }

        pub fn getStringAttr(self: OpType, comptime attr_name: []const u8) ?[]const u8 {
            validateOperationAttributeStorage(spec, attr_name, .string);
            const attribute_value = self.op.getAttrAs(Attribute.StringAttr, attr_name) orelse return null;
            return attribute_value.getValue();
        }

        pub fn setDialectAttrPayload(self: OpType, comptime attr_name: []const u8, payload: []const u8) !void {
            try self.op.setAttr(attr_name, try self.op.getContext().getDialectAttr(operationDialectAttributeName(spec, attr_name), payload));
        }

        pub fn getDialectAttrPayload(self: OpType, comptime attr_name: []const u8) ?[]const u8 {
            const attribute_value = self.op.getAttr(attr_name) orelse return null;
            if (!std.mem.eql(u8, attribute_value.abstract.name, operationDialectAttributeName(spec, attr_name))) return null;
            const dialect_attr = attribute_value.cast(Attribute.DialectAttr) orelse return null;
            return dialect_attr.payload;
        }

        pub fn dialectAttrName(comptime attr_name: []const u8) []const u8 {
            return operationDialectAttributeName(spec, attr_name);
        }
    };
}

pub const operationTemplate = struct {
    pub const FoldFn = *const fn (
        op: *const anyopaque,
        results: *interfaces.FoldResults,
    ) anyerror!void;

    pub const FixedResultTypeFn = *const fn (ctx: *Context) anyerror!Type;

    pub fn dialect(comptime DialectType: type) type {
        return struct {
            pub fn binarySameType(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
            ) type {
                return operationTemplate.binarySameType(DialectType, mnemonic, options);
            }

            pub fn binarySameTypeFold(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
                comptime fold_fn: FoldFn,
            ) type {
                return operationTemplate.binarySameTypeFold(DialectType, mnemonic, options, fold_fn);
            }

            pub fn binaryFixedResult(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
                comptime result_type_fn: FixedResultTypeFn,
            ) type {
                return operationTemplate.binaryFixedResult(DialectType, mnemonic, options, result_type_fn);
            }

            pub fn unarySameType(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
            ) type {
                return operationTemplate.unarySameType(DialectType, mnemonic, options);
            }

            pub fn unarySameTypeFold(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
                comptime fold_fn: FoldFn,
            ) type {
                return operationTemplate.unarySameTypeFold(DialectType, mnemonic, options, fold_fn);
            }

            pub fn unaryFixedResult(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
                comptime result_type_fn: FixedResultTypeFn,
            ) type {
                return operationTemplate.unaryFixedResult(DialectType, mnemonic, options, result_type_fn);
            }

            pub fn unarySameTypeStringAttr(
                comptime mnemonic: []const u8,
                comptime attr_name: []const u8,
                comptime attr_value: []const u8,
                comptime options: opSpec.Options,
            ) type {
                return operationTemplate.unarySameTypeStringAttr(DialectType, mnemonic, attr_name, attr_value, options);
            }

            pub fn unaryExplicitTypeFold(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
                comptime fold_fn: FoldFn,
            ) type {
                return operationTemplate.unaryExplicitTypeFold(DialectType, mnemonic, options, fold_fn);
            }

            pub fn unaryExplicitType(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
            ) type {
                return operationTemplate.unaryExplicitType(DialectType, mnemonic, options);
            }

            pub fn unaryNoResult(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
            ) type {
                return operationTemplate.unaryNoResult(DialectType, mnemonic, options);
            }

            pub fn ternarySameType(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
            ) type {
                return operationTemplate.ternarySameType(DialectType, mnemonic, options);
            }

            pub fn ternarySameTypeFold(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
                comptime fold_fn: FoldFn,
            ) type {
                return operationTemplate.ternarySameTypeFold(DialectType, mnemonic, options, fold_fn);
            }

            pub fn selectSameType(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
            ) type {
                return operationTemplate.selectSameType(DialectType, mnemonic, options);
            }

            pub fn selectSameTypeFold(
                comptime mnemonic: []const u8,
                comptime options: opSpec.Options,
                comptime fold_fn: FoldFn,
            ) type {
                return operationTemplate.selectSameTypeFold(DialectType, mnemonic, options, fold_fn);
            }

            pub fn explicitLeaf(
                comptime OpType: type,
                comptime spec: anytype,
            ) type {
                return operationTemplate.explicitLeaf(DialectType, OpType, spec);
            }

            pub fn explicit(
                comptime OpType: type,
                comptime spec: anytype,
            ) type {
                return operationTemplate.explicit(DialectType, OpType, spec);
            }

            pub fn explicitTerminator(
                comptime OpType: type,
                comptime spec: anytype,
            ) type {
                return operationTemplate.explicitTerminator(DialectType, OpType, spec);
            }
        };
    }

    pub fn binarySameType(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
    ) type {
        return binarySameTypeImpl(DialectType, mnemonic, options, null);
    }

    pub fn binarySameTypeFold(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: FoldFn,
    ) type {
        return binarySameTypeImpl(DialectType, mnemonic, options, fold_fn);
    }

    pub fn binaryFixedResult(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime result_type_fn: FixedResultTypeFn,
    ) type {
        return binaryFixedResultImpl(DialectType, mnemonic, options, result_type_fn);
    }

    pub fn unarySameType(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
    ) type {
        return unarySameTypeImpl(DialectType, mnemonic, options, null);
    }

    pub fn unarySameTypeFold(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: FoldFn,
    ) type {
        return unarySameTypeImpl(DialectType, mnemonic, options, fold_fn);
    }

    pub fn unaryFixedResult(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime result_type_fn: FixedResultTypeFn,
    ) type {
        return unaryFixedResultImpl(DialectType, mnemonic, options, result_type_fn);
    }

    pub fn unarySameTypeStringAttr(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime attr_name: []const u8,
        comptime attr_value: []const u8,
        comptime options: opSpec.Options,
    ) type {
        return unarySameTypeStringAttrImpl(DialectType, mnemonic, attr_name, attr_value, options);
    }

    pub fn unaryExplicitTypeFold(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: FoldFn,
    ) type {
        return unaryExplicitTypeImpl(DialectType, mnemonic, options, fold_fn);
    }

    pub fn unaryExplicitType(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
    ) type {
        return unaryExplicitTypeImpl(DialectType, mnemonic, options, null);
    }

    pub fn unaryNoResult(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
    ) type {
        return unaryNoResultImpl(DialectType, mnemonic, options);
    }

    pub fn ternarySameType(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
    ) type {
        return ternarySameTypeImpl(DialectType, mnemonic, options, null);
    }

    pub fn ternarySameTypeFold(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: FoldFn,
    ) type {
        return ternarySameTypeImpl(DialectType, mnemonic, options, fold_fn);
    }

    pub fn selectSameType(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
    ) type {
        return selectSameTypeImpl(DialectType, mnemonic, options, null);
    }

    pub fn selectSameTypeFold(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: FoldFn,
    ) type {
        return selectSameTypeImpl(DialectType, mnemonic, options, fold_fn);
    }

    pub fn explicitLeaf(
        comptime DialectType: type,
        comptime OpType: type,
        comptime spec: anytype,
    ) type {
        const op_specs = opSpec.dialect(DialectType);
        const generated_spec = op_specs.leaf(spec);
        const accessors = operationAttributeAccessors(OpType, generated_spec);
        return struct {
            pub const operation_spec = generated_spec;
            pub const operation_name = generated_spec.name;
            pub const setI64Attr = accessors.setI64Attr;
            pub const getI64Attr = accessors.getI64Attr;
            pub const setBoolAttr = accessors.setBoolAttr;
            pub const getBoolAttr = accessors.getBoolAttr;
            pub const setStringAttr = accessors.setStringAttr;
            pub const getStringAttr = accessors.getStringAttr;
            pub const setDialectAttrPayload = accessors.setDialectAttrPayload;
            pub const getDialectAttrPayload = accessors.getDialectAttrPayload;
            pub const dialectAttrName = accessors.dialectAttrName;

            pub fn createLeaf(
                ctx: *Context,
                loc: Location,
                operands: []const *IrValue,
                result_types: []const Type,
            ) !OpType {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(operands);
                state.addTypes(result_types);
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getOperand(self: OpType, comptime component_name: []const u8) *IrValue {
                return operand(operation_spec, self.op, component_name);
            }

            pub fn getOptionalOperand(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return optionalOperand(operation_spec, self.op, component_name);
            }

            pub fn getOperandSegment(self: OpType, comptime component_name: []const u8) ?[]const *IrValue {
                return operandSegmentValues(operation_spec, self.op, component_name);
            }

            pub fn getOperandSegmentValue(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return operandSegmentValue(operation_spec, self.op, component_name);
            }

            pub fn getNamedResult(self: OpType, comptime component_name: []const u8) *IrValue {
                return result(operation_spec, self.op, component_name);
            }

            pub fn getOptionalResult(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return optionalResult(operation_spec, self.op, component_name);
            }

            pub fn getResultSegment(self: OpType, comptime component_name: []const u8) ?[]IrValue {
                return resultSegmentValues(operation_spec, self.op, component_name);
            }

            pub fn getResultSegmentValue(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return resultSegmentValue(operation_spec, self.op, component_name);
            }

            pub fn getResult(self: OpType) *IrValue {
                if (operation_spec.result_names.len != 1) {
                    @compileError("operationTemplate.explicitLeaf getResult requires exactly one named result");
                }
                return result(operation_spec, self.op, operation_spec.result_names[0]);
            }
        };
    }

    pub fn explicit(
        comptime DialectType: type,
        comptime OpType: type,
        comptime spec: anytype,
    ) type {
        const op_specs = opSpec.dialect(DialectType);
        const generated_spec = op_specs.define(spec);
        const accessors = operationAttributeAccessors(OpType, generated_spec);
        return struct {
            pub const operation_spec = generated_spec;
            pub const operation_name = generated_spec.name;
            pub const setI64Attr = accessors.setI64Attr;
            pub const getI64Attr = accessors.getI64Attr;
            pub const setBoolAttr = accessors.setBoolAttr;
            pub const getBoolAttr = accessors.getBoolAttr;
            pub const setStringAttr = accessors.setStringAttr;
            pub const getStringAttr = accessors.getStringAttr;
            pub const setDialectAttrPayload = accessors.setDialectAttrPayload;
            pub const getDialectAttrPayload = accessors.getDialectAttrPayload;
            pub const dialectAttrName = accessors.dialectAttrName;

            pub fn createOperation(
                ctx: *Context,
                loc: Location,
                operands: []const *IrValue,
                result_types: []const Type,
                region_bodies: []const *Region,
                successors: []const *Block,
            ) !OpType {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(operands);
                state.addTypes(result_types);
                state.addRegionBodies(region_bodies);
                state.addSuccessors(successors);
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getOperand(self: OpType, comptime component_name: []const u8) *IrValue {
                return operand(operation_spec, self.op, component_name);
            }

            pub fn getOptionalOperand(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return optionalOperand(operation_spec, self.op, component_name);
            }

            pub fn getOperandSegment(self: OpType, comptime component_name: []const u8) ?[]const *IrValue {
                return operandSegmentValues(operation_spec, self.op, component_name);
            }

            pub fn getOperandSegmentValue(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return operandSegmentValue(operation_spec, self.op, component_name);
            }

            pub fn getNamedResult(self: OpType, comptime component_name: []const u8) *IrValue {
                return result(operation_spec, self.op, component_name);
            }

            pub fn getOptionalResult(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return optionalResult(operation_spec, self.op, component_name);
            }

            pub fn getResultSegment(self: OpType, comptime component_name: []const u8) ?[]IrValue {
                return resultSegmentValues(operation_spec, self.op, component_name);
            }

            pub fn getResultSegmentValue(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return resultSegmentValue(operation_spec, self.op, component_name);
            }

            pub fn getRegion(self: OpType, comptime component_name: []const u8) *Region {
                return region(operation_spec, self.op, component_name);
            }

            pub fn getOptionalRegion(self: OpType, comptime component_name: []const u8) ?*Region {
                return optionalRegion(operation_spec, self.op, component_name);
            }

            pub fn getSuccessor(self: OpType, comptime component_name: []const u8) *Block {
                return successor(operation_spec, self.op, component_name);
            }

            pub fn getOptionalSuccessor(self: OpType, comptime component_name: []const u8) ?*Block {
                return optionalSuccessor(operation_spec, self.op, component_name);
            }
        };
    }

    pub fn explicitTerminator(
        comptime DialectType: type,
        comptime OpType: type,
        comptime spec: anytype,
    ) type {
        const op_specs = opSpec.dialect(DialectType);
        const generated_spec = op_specs.terminator(spec);
        const accessors = operationAttributeAccessors(OpType, generated_spec);
        return struct {
            pub const operation_spec = generated_spec;
            pub const operation_name = generated_spec.name;
            pub const setI64Attr = accessors.setI64Attr;
            pub const getI64Attr = accessors.getI64Attr;
            pub const setBoolAttr = accessors.setBoolAttr;
            pub const getBoolAttr = accessors.getBoolAttr;
            pub const setStringAttr = accessors.setStringAttr;
            pub const getStringAttr = accessors.getStringAttr;
            pub const setDialectAttrPayload = accessors.setDialectAttrPayload;
            pub const getDialectAttrPayload = accessors.getDialectAttrPayload;
            pub const dialectAttrName = accessors.dialectAttrName;

            pub fn createTerminator(
                ctx: *Context,
                loc: Location,
                operands: []const *IrValue,
                successors: []const *Block,
            ) !OpType {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(operands);
                state.addSuccessors(successors);
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getOperand(self: OpType, comptime component_name: []const u8) *IrValue {
                return operand(operation_spec, self.op, component_name);
            }

            pub fn getOptionalOperand(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return optionalOperand(operation_spec, self.op, component_name);
            }

            pub fn getOperandSegment(self: OpType, comptime component_name: []const u8) ?[]const *IrValue {
                return operandSegmentValues(operation_spec, self.op, component_name);
            }

            pub fn getOperandSegmentValue(self: OpType, comptime component_name: []const u8) ?*IrValue {
                return operandSegmentValue(operation_spec, self.op, component_name);
            }

            pub fn getSuccessor(self: OpType, comptime component_name: []const u8) *Block {
                return successor(operation_spec, self.op, component_name);
            }

            pub fn getOptionalSuccessor(self: OpType, comptime component_name: []const u8) ?*Block {
                return optionalSuccessor(operation_spec, self.op, component_name);
            }
        };
    }

    fn binarySameTypeImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: ?FoldFn,
    ) type {
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(2, 1), options);
        if (fold_fn) |fold_impl| {
            return struct {
                op: *Operation,

                pub const operation_spec = generated_spec;
                pub const operation_name = operation_spec.name;
                pub const fold = fold_impl;

                pub fn create(ctx: *Context, loc: Location, lhs: *IrValue, rhs: *IrValue) !@This() {
                    var builder = OperationBuilder.init(ctx);
                    var state = Operation.State.initStatic(operation_name, loc);
                    state.addOperands(&.{ lhs, rhs });
                    state.addTypes(&.{lhs.type});
                    const op = try builder.create(state);
                    return .{ .op = op };
                }

                pub fn getResult(self: *const @This()) *IrValue {
                    return self.op.getResult(0).?;
                }

                pub fn getLhs(self: @This()) *IrValue {
                    return self.op.getOperand(0).?;
                }

                pub fn getRhs(self: @This()) *IrValue {
                    return self.op.getOperand(1).?;
                }
            };
        }

        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, lhs: *IrValue, rhs: *IrValue) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{ lhs, rhs });
                state.addTypes(&.{lhs.type});
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getResult(self: *const @This()) *IrValue {
                return self.op.getResult(0).?;
            }

            pub fn getLhs(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }

            pub fn getRhs(self: @This()) *IrValue {
                return self.op.getOperand(1).?;
            }
        };
    }

    fn binaryFixedResultImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime result_type_fn: FixedResultTypeFn,
    ) type {
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(2, 1), options);
        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, lhs: *IrValue, rhs: *IrValue) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{ lhs, rhs });
                state.addTypes(&.{try result_type_fn(ctx)});
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getResult(self: *const @This()) *IrValue {
                return self.op.getResult(0).?;
            }

            pub fn getLhs(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }

            pub fn getRhs(self: @This()) *IrValue {
                return self.op.getOperand(1).?;
            }
        };
    }

    fn unarySameTypeImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: ?FoldFn,
    ) type {
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(1, 1), options);
        if (fold_fn) |fold_impl| {
            return struct {
                op: *Operation,

                pub const operation_spec = generated_spec;
                pub const operation_name = operation_spec.name;
                pub const fold = fold_impl;

                pub fn create(ctx: *Context, loc: Location, input: *IrValue) !@This() {
                    var builder = OperationBuilder.init(ctx);
                    var state = Operation.State.initStatic(operation_name, loc);
                    state.addOperands(&.{input});
                    state.addTypes(&.{input.type});
                    const op = try builder.create(state);
                    return .{ .op = op };
                }

                pub fn getResult(self: *const @This()) *IrValue {
                    return self.op.getResult(0).?;
                }

                pub fn getInput(self: @This()) *IrValue {
                    return self.op.getOperand(0).?;
                }
            };
        }

        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, input: *IrValue) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{input});
                state.addTypes(&.{input.type});
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getResult(self: *const @This()) *IrValue {
                return self.op.getResult(0).?;
            }

            pub fn getInput(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }
        };
    }

    fn unaryFixedResultImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime result_type_fn: FixedResultTypeFn,
    ) type {
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(1, 1), options);
        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, input: *IrValue) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{input});
                state.addTypes(&.{try result_type_fn(ctx)});
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getResult(self: *const @This()) *IrValue {
                return self.op.getResult(0).?;
            }

            pub fn getInput(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }
        };
    }

    fn unarySameTypeStringAttrImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime attr_name: []const u8,
        comptime attr_value: []const u8,
        comptime options: opSpec.Options,
    ) type {
        const generated_options = optionsWithAttr(options, attr_name);
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(1, 1), generated_options);
        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, input: *IrValue) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{input});
                state.addTypes(&.{input.type});
                const op = try builder.create(state);
                try op.setAttr(attr_name, try ctx.getStringAttr(attr_value));
                return .{ .op = op };
            }

            pub fn getResult(self: *const @This()) *IrValue {
                return self.op.getResult(0).?;
            }

            pub fn getInput(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }

            pub fn getStringAttr(self: @This()) ?[]const u8 {
                const attr = self.op.getAttrAs(Attribute.StringAttr, attr_name) orelse return null;
                return attr.getValue();
            }
        };
    }

    fn unaryExplicitTypeImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: ?FoldFn,
    ) type {
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(1, 1), options);
        if (fold_fn) |fold_impl| {
            return struct {
                op: *Operation,

                pub const operation_spec = generated_spec;
                pub const operation_name = operation_spec.name;
                pub const fold = fold_impl;

                pub fn create(ctx: *Context, loc: Location, input: *IrValue, result_type: Type) !@This() {
                    var builder = OperationBuilder.init(ctx);
                    var state = Operation.State.initStatic(operation_name, loc);
                    state.addOperands(&.{input});
                    state.addTypes(&.{result_type});
                    const op = try builder.create(state);
                    return .{ .op = op };
                }

                pub fn getResult(self: *const @This()) *IrValue {
                    return self.op.getResult(0).?;
                }

                pub fn getInput(self: @This()) *IrValue {
                    return self.op.getOperand(0).?;
                }
            };
        }

        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, input: *IrValue, result_type: Type) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{input});
                state.addTypes(&.{result_type});
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getResult(self: *const @This()) *IrValue {
                return self.op.getResult(0).?;
            }

            pub fn getInput(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }
        };
    }

    fn unaryNoResultImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
    ) type {
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(1, 0), options);
        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, input: *IrValue) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{input});
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getInput(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }
        };
    }

    fn ternarySameTypeImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: ?FoldFn,
    ) type {
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(3, 1), options);
        if (fold_fn) |fold_impl| {
            return struct {
                op: *Operation,

                pub const operation_spec = generated_spec;
                pub const operation_name = operation_spec.name;
                pub const fold = fold_impl;

                pub fn create(ctx: *Context, loc: Location, a: *IrValue, b: *IrValue, c: *IrValue) !@This() {
                    var builder = OperationBuilder.init(ctx);
                    var state = Operation.State.initStatic(operation_name, loc);
                    state.addOperands(&.{ a, b, c });
                    state.addTypes(&.{a.type});
                    const op = try builder.create(state);
                    return .{ .op = op };
                }

                pub fn getResult(self: *const @This()) *IrValue {
                    return self.op.getResult(0).?;
                }

                pub fn getA(self: @This()) *IrValue {
                    return self.op.getOperand(0).?;
                }

                pub fn getB(self: @This()) *IrValue {
                    return self.op.getOperand(1).?;
                }

                pub fn getC(self: @This()) *IrValue {
                    return self.op.getOperand(2).?;
                }
            };
        }

        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, a: *IrValue, b: *IrValue, c: *IrValue) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{ a, b, c });
                state.addTypes(&.{a.type});
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getResult(self: *const @This()) *IrValue {
                return self.op.getResult(0).?;
            }

            pub fn getA(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }

            pub fn getB(self: @This()) *IrValue {
                return self.op.getOperand(1).?;
            }

            pub fn getC(self: @This()) *IrValue {
                return self.op.getOperand(2).?;
            }
        };
    }

    fn selectSameTypeImpl(
        comptime DialectType: type,
        comptime mnemonic: []const u8,
        comptime options: opSpec.Options,
        comptime fold_fn: ?FoldFn,
    ) type {
        const generated_spec = opSpec.shaped(operationName(DialectType.name, mnemonic), shape.leaf(3, 1), options);
        if (fold_fn) |fold_impl| {
            return struct {
                op: *Operation,

                pub const operation_spec = generated_spec;
                pub const operation_name = operation_spec.name;
                pub const fold = fold_impl;

                pub fn create(ctx: *Context, loc: Location, condition: *IrValue, true_value: *IrValue, false_value: *IrValue) !@This() {
                    var builder = OperationBuilder.init(ctx);
                    var state = Operation.State.initStatic(operation_name, loc);
                    state.addOperands(&.{ condition, true_value, false_value });
                    state.addTypes(&.{true_value.type});
                    const op = try builder.create(state);
                    return .{ .op = op };
                }

                pub fn getResult(self: *const @This()) *IrValue {
                    return self.op.getResult(0).?;
                }

                pub fn getCondition(self: @This()) *IrValue {
                    return self.op.getOperand(0).?;
                }

                pub fn getTrueValue(self: @This()) *IrValue {
                    return self.op.getOperand(1).?;
                }

                pub fn getFalseValue(self: @This()) *IrValue {
                    return self.op.getOperand(2).?;
                }
            };
        }

        return struct {
            op: *Operation,

            pub const operation_spec = generated_spec;
            pub const operation_name = operation_spec.name;

            pub fn create(ctx: *Context, loc: Location, condition: *IrValue, true_value: *IrValue, false_value: *IrValue) !@This() {
                var builder = OperationBuilder.init(ctx);
                var state = Operation.State.initStatic(operation_name, loc);
                state.addOperands(&.{ condition, true_value, false_value });
                state.addTypes(&.{true_value.type});
                const op = try builder.create(state);
                return .{ .op = op };
            }

            pub fn getResult(self: *const @This()) *IrValue {
                return self.op.getResult(0).?;
            }

            pub fn getCondition(self: @This()) *IrValue {
                return self.op.getOperand(0).?;
            }

            pub fn getTrueValue(self: @This()) *IrValue {
                return self.op.getOperand(1).?;
            }

            pub fn getFalseValue(self: @This()) *IrValue {
                return self.op.getOperand(2).?;
            }
        };
    }

    fn optionsWithAttr(comptime options: opSpec.Options, comptime attr_name: []const u8) opSpec.Options {
        return .{
            .traits = options.traits,
            .attrs = attrsWithName(options.attrs, attr_name),
            .required_attrs = attrsWithName(options.required_attrs, attr_name),
            .attribute_specs = attributeSpecsWithNames(options.attribute_specs, attrsWithName(options.attrs, attr_name)),
            .operand_segments = options.operand_segments,
            .result_segments = options.result_segments,
            .operand_types = options.operand_types,
            .result_types = options.result_types,
            .properties = options.properties,
            .interfaces = options.interfaces,
            .dynamic_traits = options.dynamic_traits,
        };
    }

    fn attrsWithName(comptime attrs: []const []const u8, comptime attr_name: []const u8) []const []const u8 {
        if (attr_name.len == 0) @compileError("operation attribute name cannot be empty");
        for (attrs) |existing| {
            if (std.mem.eql(u8, existing, attr_name)) @compileError("operation attribute name is duplicated");
        }
        const values = comptime blk: {
            var out: [attrs.len + 1][]const u8 = undefined;
            for (attrs, 0..) |attr, index| {
                out[index] = attr;
            }
            out[attrs.len] = attr_name;
            break :blk out;
        };
        return &values;
    }
};
