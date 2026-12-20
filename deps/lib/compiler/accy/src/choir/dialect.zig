const std = @import("std");
const gpu_abi = @import("gpu_abi");
const builtin = @import("builtin");
const choir = @import("choir");
const ir = choir.ir;
const dialects_mod = choir.dialects;
const semantics = @import("semantics.zig");
const arith_mod = dialects_mod.arith;

const native_endian = builtin.cpu.arch.endian();

const effect_facts = ir.interfaces.effects;

const tensor = @import("tensor_type.zig");
const verification = @import("verify.zig");
const verifyAccyChoirOp = verification.verifyAccyChoirOp;

pub const AccyChoirVerifyError = verification.AccyChoirVerifyError;
pub const isTrueSplat = verification.isTrueSplat;
pub const tensor_type_name = tensor.tensor_type_name;
pub const TensorTypeView = tensor.TensorTypeView;
pub const tensorTypeView = tensor.tensorTypeView;
pub const tensorDType = tensor.tensorDType;
pub const decodeTensorType = tensor.decodeTensorType;
pub const accyTensorType = tensor.accyTensorType;

pub const AccyDialect = struct {
    pub const name = "accy";
    const op_templates = ir.dialects.operationTemplate.dialect(@This());
    const op_attr = ir.dialects.attribute;
    pub const spec = ir.dialects.dialectSpec(@This(), .{
        .types = &.{ir.dialects.typeName(tensor_type_name)},
    });

    pub const IotaOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "iota",
            .interfaces = &.{accyEffectsEntry()},
            .operands = 0,
            .results = .{"result"},

            .required_attrs = .{op_attr.integer("iota_dimension")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            result_type: ir.Type,
            iota_dimension: i64,
        ) !IotaOp {
            const self = try leaf.createLeaf(ctx, loc, &.{}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "iota_dimension", iota_dimension);
            return self;
        }
    };

    pub const ConstantOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "constant",
            .interfaces = &.{accyEffectsEntry()},
            .operands = 0,
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("payload", "accy.constant_payload")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const payload_attr_name = leaf.dialectAttrName("payload");

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            payload: []const u8,
            result_type: ir.Type,
        ) !ConstantOp {
            const self = try leaf.createLeaf(ctx, loc, &.{}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "payload", payload);
            return self;
        }

        pub fn getPayload(self: ConstantOp) ?[]const u8 {
            return leaf.getDialectAttrPayload(self, "payload");
        }
    };

    pub const AddOp: type = op_templates.binarySameType("add", verifiedOptions());
    pub const SubOp: type = op_templates.binarySameType("sub", verifiedOptions());
    pub const MulOp: type = op_templates.binarySameType("mul", verifiedOptions());
    pub const DivOp: type = op_templates.binarySameType("div", verifiedOptions());
    pub const RemOp: type = op_templates.binarySameType("rem", verifiedOptions());
    pub const AndOp: type = op_templates.binarySameType("and", verifiedOptions());
    pub const OrOp: type = op_templates.binarySameType("or", verifiedOptions());
    pub const XorOp: type = op_templates.binarySameType("xor", verifiedOptions());
    pub const ShlOp: type = op_templates.binarySameType("shl", verifiedOptions());
    pub const ShrOp: type = op_templates.binarySameType("shr", verifiedOptions());
    pub const UshrOp: type = op_templates.binarySameType("ushr", verifiedOptions());
    pub const UmulhiOp: type = op_templates.binarySameType("umulhi", verifiedOptions());
    pub const NotOp: type = op_templates.unarySameType("not", verifiedOptions());
    pub const MaxOp: type = op_templates.binarySameType("max", verifiedOptions());
    pub const MinOp: type = op_templates.binarySameType("min", verifiedOptions());
    pub const NegOp: type = op_templates.unarySameType("neg", verifiedOptions());
    pub const ExpOp: type = op_templates.unarySameType("exp", verifiedOptions());
    pub const LogOp: type = op_templates.unarySameType("log", verifiedOptions());
    pub const TanhOp: type = op_templates.unarySameType("tanh", verifiedOptions());
    pub const Exp2Op: type = op_templates.unarySameType("exp2", verifiedOptions());
    pub const Log2Op: type = op_templates.unarySameType("log2", verifiedOptions());
    pub const SqrtOp: type = op_templates.unarySameType("sqrt", verifiedOptions());

    pub const ActivationOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "activation",
            .operands = .{"input"},
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("activation_kind", "accy.activation_kind")},
            .interfaces = &.{ ir.dialects.opSpec.verifier(verifyAccyChoirOp), accyEffectsEntry() },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;
        pub const activation_kind_attr_name = leaf.dialectAttrName("activation_kind");

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            result_type: ir.Type,
            kind: semantics.ActivationKind,
        ) !ActivationOp {
            const self = try leaf.createLeaf(ctx, loc, &.{input}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "activation_kind", @tagName(kind));
            return self;
        }

        pub fn getKind(self: ActivationOp) ?[]const u8 {
            return leaf.getDialectAttrPayload(self, "activation_kind");
        }
    };

    pub const AbsOp: type = op_templates.unarySameType("abs", verifiedOptions());
    pub const SinOp: type = op_templates.unarySameType("sin", verifiedOptions());
    pub const CosOp: type = op_templates.unarySameType("cos", verifiedOptions());
    pub const TanOp: type = op_templates.unarySameType("tan", verifiedOptions());
    pub const StopGradientOp: type = op_templates.unarySameType("stop_gradient", verifiedOptions());
    pub const FloorOp: type = op_templates.unarySameType("floor", verifiedOptions());
    pub const RoundOp: type = op_templates.unarySameType("round", verifiedOptions());
    pub const TruncOp: type = op_templates.unarySameType("trunc", verifiedOptions());
    pub const PowOp: type = op_templates.binarySameType("pow", verifiedOptions());
    pub const Atan2Op: type = op_templates.binarySameType("atan2", verifiedOptions());

    pub const CompareOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "compare",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{ "lhs", "rhs" },
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("compare_direction", "accy.compare_direction")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            lhs: *ir.Value,
            rhs: *ir.Value,
            result_type: ir.Type,
            direction: []const u8,
        ) !CompareOp {
            const self = try leaf.createLeaf(ctx, loc, &.{ lhs, rhs }, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "compare_direction", direction);
            return self;
        }
    };

    pub const ConvertOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "convert",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{"input"},
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("convert_to", "accy.convert_to")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            result_type: ir.Type,
            target_dtype: []const u8,
        ) !ConvertOp {
            const self = try leaf.createLeaf(ctx, loc, &.{input}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "convert_to", target_dtype);
            return self;
        }
    };

    pub const BitcastOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "bitcast",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{"input"},
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("bitcast_to", "accy.bitcast_to")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            result_type: ir.Type,
            target_dtype: []const u8,
        ) !BitcastOp {
            const self = try leaf.createLeaf(ctx, loc, &.{input}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "bitcast_to", target_dtype);
            return self;
        }
    };

    pub const SelectOp: type = op_templates.selectSameType("select", verifiedOptions());

    pub const ReduceOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "reduce",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{ "operand", "init" },
            .results = .{"result"},

            .required_attrs = .{
                op_attr.dialect("dimensions", "accy.reduce_dimensions"),
                op_attr.dialect("reducer_kind", "accy.reducer_kind"),
            },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            operand: *ir.Value,
            init: *ir.Value,
            result_type: ir.Type,
            reducer_kind: []const u8,
            dimensions: []const i64,
        ) !ReduceOp {
            const self = try leaf.createLeaf(ctx, loc, &.{ operand, init }, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "reducer_kind", reducer_kind);
            try leaf.setDialectAttrPayload(self, "dimensions", std.mem.sliceAsBytes(dimensions));
            return self;
        }
    };

    pub const DotGeneralOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "dot_general",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{ "lhs", "rhs" },
            .results = .{"result"},

            .required_attrs = .{
                op_attr.dialect("lhs_batch", "accy.dot_lhs_batch"),
                op_attr.dialect("lhs_contract", "accy.dot_lhs_contract"),
                op_attr.dialect("rhs_batch", "accy.dot_rhs_batch"),
                op_attr.dialect("rhs_contract", "accy.dot_rhs_contract"),
            },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            lhs: *ir.Value,
            rhs: *ir.Value,
            result_type: ir.Type,
            lhs_batch: []const i64,
            rhs_batch: []const i64,
            lhs_contract: []const i64,
            rhs_contract: []const i64,
        ) !DotGeneralOp {
            const self = try leaf.createLeaf(ctx, loc, &.{ lhs, rhs }, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "lhs_batch", std.mem.sliceAsBytes(lhs_batch));
            try leaf.setDialectAttrPayload(self, "rhs_batch", std.mem.sliceAsBytes(rhs_batch));
            try leaf.setDialectAttrPayload(
                self,
                "lhs_contract",
                std.mem.sliceAsBytes(lhs_contract),
            );
            try leaf.setDialectAttrPayload(
                self,
                "rhs_contract",
                std.mem.sliceAsBytes(rhs_contract),
            );
            return self;
        }

        pub fn getLhsBatchPayload(self: DotGeneralOp) ?[]const u8 {
            return leaf.getDialectAttrPayload(self, "lhs_batch");
        }

        pub fn getRhsBatchPayload(self: DotGeneralOp) ?[]const u8 {
            return leaf.getDialectAttrPayload(self, "rhs_batch");
        }

        pub fn getLhsContractPayload(self: DotGeneralOp) ?[]const u8 {
            return leaf.getDialectAttrPayload(self, "lhs_contract");
        }

        pub fn getRhsContractPayload(self: DotGeneralOp) ?[]const u8 {
            return leaf.getDialectAttrPayload(self, "rhs_contract");
        }
    };

    pub const EinsumOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "einsum",
            .operands = ir.dialects.shape.atLeast(1),
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("equation", "accy.einsum_equation")},
            .interfaces = &.{ ir.dialects.opSpec.verifier(verifyAccyChoirOp), accyEffectsEntry() },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;
        pub const equation_attr_name = leaf.dialectAttrName("equation");

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            operands: []const *ir.Value,
            result_type: ir.Type,
            equation: []const u8,
        ) !EinsumOp {
            const self = try leaf.createLeaf(ctx, loc, operands, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "equation", equation);
            return self;
        }

        pub fn getEquation(self: EinsumOp) ?[]const u8 {
            return leaf.getDialectAttrPayload(self, "equation");
        }
    };

    pub const BroadcastOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "broadcast",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{"input"},
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("sizes", "accy.broadcast_sizes")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            result_type: ir.Type,
            sizes: []const i64,
        ) !BroadcastOp {
            const self = try leaf.createLeaf(ctx, loc, &.{input}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "sizes", std.mem.sliceAsBytes(sizes));
            return self;
        }
    };

    pub const BroadcastInDimOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "broadcast_in_dim",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{"input"},
            .results = .{"result"},

            .required_attrs = .{
                op_attr.dialect("broadcast_dims", "accy.broadcast_dims"),
                op_attr.dialect("result_shape", "accy.broadcast_result_shape"),
            },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            result_type: ir.Type,
            broadcast_dims: []const i64,
            result_shape: []const i64,
        ) !BroadcastInDimOp {
            const self = try leaf.createLeaf(ctx, loc, &.{input}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(
                self,
                "broadcast_dims",
                std.mem.sliceAsBytes(broadcast_dims),
            );
            try leaf.setDialectAttrPayload(
                self,
                "result_shape",
                std.mem.sliceAsBytes(result_shape),
            );
            return self;
        }
    };

    pub const ReshapeOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "reshape",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{"input"},
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("new_shape", "accy.reshape_new_shape")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            result_type: ir.Type,
            new_shape: []const i64,
        ) !ReshapeOp {
            const self = try leaf.createLeaf(ctx, loc, &.{input}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "new_shape", std.mem.sliceAsBytes(new_shape));
            return self;
        }
    };

    pub const TransposeOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "transpose",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{"input"},
            .results = .{"result"},

            .required_attrs = .{op_attr.dialect("permutation", "accy.transpose_permutation")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            result_type: ir.Type,
            permutation: []const i64,
        ) !TransposeOp {
            const self = try leaf.createLeaf(ctx, loc, &.{input}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "permutation", std.mem.sliceAsBytes(permutation));
            return self;
        }
    };

    pub const SliceOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "slice",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{"input"},
            .results = .{"result"},

            .required_attrs = .{
                op_attr.dialect("limits", "accy.slice_limits"),
                op_attr.dialect("starts", "accy.slice_starts"),
                op_attr.dialect("strides", "accy.slice_strides"),
            },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            result_type: ir.Type,
            starts: []const i64,
            limits: []const i64,
            strides: []const i64,
        ) !SliceOp {
            const self = try leaf.createLeaf(ctx, loc, &.{input}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "starts", std.mem.sliceAsBytes(starts));
            try leaf.setDialectAttrPayload(self, "limits", std.mem.sliceAsBytes(limits));
            try leaf.setDialectAttrPayload(self, "strides", std.mem.sliceAsBytes(strides));
            return self;
        }
    };

    pub const GatherOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "gather",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{ "input", "indices" },
            .results = .{"result"},

            .required_attrs = .{ op_attr.integer("axis"), op_attr.integer("batch_dims") },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            indices: *ir.Value,
            result_type: ir.Type,
            options: semantics.Indexing,
        ) !GatherOp {
            const self = try leaf.createLeaf(ctx, loc, &.{ input, indices }, &.{result_type});
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "axis", options.axis);
            try leaf.setI64Attr(self, "batch_dims", options.batch_dims);
            return self;
        }

        pub fn getAxis(self: GatherOp) ?i64 {
            const attr = self.op.getAttrAs(ir.Attribute.IntegerAttr, "axis") orelse return null;
            return attr.getValue();
        }
    };

    pub const ScatterOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "scatter",
            .interfaces = &.{accyEffectsEntry()},
            .operands = ir.dialects.shape.between(3, 4),
            .results = .{"result"},

            .required_attrs = .{ op_attr.integer("axis"), op_attr.integer("batch_dims") },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            indices: *ir.Value,
            updates: *ir.Value,
            result_type: ir.Type,
            options: semantics.Indexing,
        ) !ScatterOp {
            const self = try leaf.createLeaf(
                ctx,
                loc,
                &.{ input, indices, updates },
                &.{result_type},
            );
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "axis", options.axis);
            try leaf.setI64Attr(self, "batch_dims", options.batch_dims);
            return self;
        }

        pub fn winnerOperand(op: *ir.Operation) ?*ir.Value {
            if (!std.mem.eql(u8, op.name.name, operation_name)) return null;
            return op.getOperand(3);
        }

        pub fn createWithWinner(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            indices: *ir.Value,
            updates: *ir.Value,
            winner: *ir.Value,
            result_type: ir.Type,
            options: semantics.Indexing,
        ) !ScatterOp {
            const self = try leaf.createLeaf(
                ctx,
                loc,
                &.{ input, indices, updates, winner },
                &.{result_type},
            );
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "axis", options.axis);
            try leaf.setI64Attr(self, "batch_dims", options.batch_dims);
            return self;
        }

        pub fn getAxis(self: ScatterOp) ?i64 {
            const attr = self.op.getAttrAs(ir.Attribute.IntegerAttr, "axis") orelse return null;
            return attr.getValue();
        }
    };

    pub const ScatterAddOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "scatter_add",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{ "input", "indices", "updates" },
            .results = .{"result"},

            .required_attrs = .{ op_attr.integer("axis"), op_attr.integer("batch_dims") },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            indices: *ir.Value,
            updates: *ir.Value,
            result_type: ir.Type,
            options: semantics.Indexing,
        ) !ScatterAddOp {
            const self = try leaf.createLeaf(
                ctx,
                loc,
                &.{ input, indices, updates },
                &.{result_type},
            );
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "axis", options.axis);
            try leaf.setI64Attr(self, "batch_dims", options.batch_dims);
            return self;
        }

        pub fn getAxis(self: ScatterAddOp) ?i64 {
            const attr = self.op.getAttrAs(ir.Attribute.IntegerAttr, "axis") orelse return null;
            return attr.getValue();
        }
    };

    pub const PadOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "pad",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{ "input", "padding_value" },
            .results = .{"result"},

            .required_attrs = .{
                op_attr.dialect("edge_high", "accy.pad_edge_high"),
                op_attr.dialect("edge_low", "accy.pad_edge_low"),
                op_attr.dialect("interior", "accy.pad_interior"),
            },
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: *ir.Value,
            padding_value: *ir.Value,
            result_type: ir.Type,
            edge_low: []const i64,
            edge_high: []const i64,
            interior: []const i64,
        ) !PadOp {
            const self = try leaf.createLeaf(ctx, loc, &.{ input, padding_value }, &.{result_type});
            errdefer self.op.erase();
            try leaf.setDialectAttrPayload(self, "edge_low", std.mem.sliceAsBytes(edge_low));
            try leaf.setDialectAttrPayload(self, "edge_high", std.mem.sliceAsBytes(edge_high));
            try leaf.setDialectAttrPayload(self, "interior", std.mem.sliceAsBytes(interior));
            return self;
        }
    };

    pub const ConcatenateOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "concatenate",
            .interfaces = &.{accyEffectsEntry()},
            .operands = ir.dialects.shape.atLeast(1),
            .results = .{"result"},

            .required_attrs = .{op_attr.integer("dimension")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            operands: []const *ir.Value,
            result_type: ir.Type,
            dimension: i64,
        ) !ConcatenateOp {
            const self = try leaf.createLeaf(ctx, loc, operands, &.{result_type});
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "dimension", dimension);
            return self;
        }
    };

    pub const StackOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "stack",
            .interfaces = &.{accyEffectsEntry()},
            .operands = ir.dialects.shape.atLeast(1),
            .results = .{"result"},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            rows: []const *ir.Value,
            result_type: ir.Type,
        ) !StackOp {
            return try leaf.createLeaf(ctx, loc, rows, &.{result_type});
        }
    };

    pub const UnstackOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "unstack",
            .interfaces = &.{accyEffectsEntry()},
            .operands = .{"stacked"},
            .results = .{"result"},

            .required_attrs = .{op_attr.integer("index")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            stacked: *ir.Value,
            row: i64,
            result_type: ir.Type,
        ) !UnstackOp {
            const self = try leaf.createLeaf(ctx, loc, &.{stacked}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "index", row);
            return self;
        }

        pub fn index(self: UnstackOp) ?usize {
            const attr = self.op.getAttrAs(ir.Attribute.IntegerAttr, "index") orelse return null;
            return std.math.cast(usize, attr.getValue());
        }
    };

    pub const KernelCallOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "kernel_call",
            .results = ir.dialects.shape.atLeast(1),
            .required_attrs = .{
                op_attr.dialect("target", "accy.kernel_call_target"),
                op_attr.integer("version"),
                op_attr.boolean("has_side_effects"),
                op_attr.dialect("operand_effects", "accy.kernel_call_operand_effects"),
                op_attr.dialect("result_aliases", "accy.kernel_call_result_aliases"),
            },
            .interfaces = &.{
                ir.dialects.opSpec.verifier(verifyAccyChoirOp),
                effect_facts.EffectOpInterface.entryFor(.{
                    .capacity = .{ .entries = 2, .per_operand = 2, .per_result = 1 },
                    .enumerate = kernelCallEffects,
                }),
            },
        });
        pub const operation_name = leaf.operation_name;
        pub const verify = verifyAccyChoirOp;
        pub const target_attr_name = leaf.dialectAttrName("target");
        pub const operand_effects_attr_name = leaf.dialectAttrName("operand_effects");
        pub const result_aliases_attr_name = leaf.dialectAttrName("result_aliases");
        pub const runtime_scalars_attr_name = "accy.kernel_call_runtime_scalars";
        pub const dialectAttrName = leaf.dialectAttrName;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            operands: []const *ir.Value,
            result_types: []const ir.Type,
            target: []const u8,
            version: u32,
            has_side_effects: bool,
            operand_effects: []const semantics.KernelOperandEffect,
            result_aliases: []const ?usize,
        ) !KernelCallOp {
            const kernel_call = try leaf.createLeaf(ctx, loc, operands, result_types);
            errdefer kernel_call.op.erase();
            try leaf.setDialectAttrPayload(kernel_call, "target", target);
            try leaf.setI64Attr(kernel_call, "version", @intCast(version));
            try leaf.setBoolAttr(kernel_call, "has_side_effects", has_side_effects);
            try leaf.setDialectAttrPayload(
                kernel_call,
                "operand_effects",
                std.mem.sliceAsBytes(operand_effects),
            );
            try setKernelCallResultAliasesAttr(ctx, kernel_call.op, result_aliases);
            return kernel_call;
        }

        pub fn getResult(self: KernelCallOp, index: usize) ?*ir.Value {
            return self.op.getResult(index);
        }

        pub fn getFirstResult(self: KernelCallOp) *ir.Value {
            return self.op.getResult(0).?;
        }
    };

    pub const KernelCallScalarKind = enum(u64) {
        i32,
        u32,
        i64,
        u64,
        f32,
        f64,
    };

    pub const KernelCallScalar = extern struct {
        kind: KernelCallScalarKind,
        bits: u64,
    };

    pub const max_kernel_call_runtime_scalars = 16;

    pub const KernelCallRuntimeScalars = struct {
        count: usize = 0,
        items: [max_kernel_call_runtime_scalars]KernelCallScalar = undefined,

        pub fn slice(self: *const KernelCallRuntimeScalars) []const KernelCallScalar {
            return self.items[0..self.count];
        }
    };

    pub const ScratchOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "scratch",
            .interfaces = &.{accyEffectsEntry()},
            .results = .{"result"},
            .required_attrs = .{op_attr.integer("words")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            result_type: ir.Type,
            words: i64,
        ) !ScratchOp {
            const self = try leaf.createLeaf(ctx, loc, &.{}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "words", words);
            return self;
        }
    };

    pub const CumsumOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "cumsum",
            .interfaces = &.{accyEffectsEntry()},
            .operands = ir.dialects.shape.between(1, 2),
            .results = .{"result"},

            .required_attrs = .{op_attr.integer("axis")},
        });
        pub const operation_name = leaf.operation_name;
        pub const getResult = leaf.getResult;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            operand: *ir.Value,
            result_type: ir.Type,
            axis: i64,
        ) !CumsumOp {
            const self = try leaf.createLeaf(ctx, loc, &.{operand}, &.{result_type});
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "axis", axis);
            return self;
        }

        pub fn createWithScratch(
            ctx: *ir.Context,
            loc: ir.Location,
            operand: *ir.Value,
            scratch: *ir.Value,
            result_type: ir.Type,
            axis: i64,
        ) !CumsumOp {
            const self = try leaf.createLeaf(ctx, loc, &.{ operand, scratch }, &.{result_type});
            errdefer self.op.erase();
            try leaf.setI64Attr(self, "axis", axis);
            return self;
        }
    };

    pub const IterateOp = struct {
        op: *ir.Operation,

        pub const template = op_templates.explicit(@This(), .{
            .mnemonic = "iterate",
            .interfaces = &.{accyEffectsEntry()},
            .operands = ir.dialects.shape.atLeast(0),
            .results = ir.dialects.shape.atLeast(1),
            .regions = ir.dialects.shape.exactly(1),
            .region_names = .{"body"},

            .required_attrs = .{op_attr.integer("max_iters")},
            .attrs = .{
                op_attr.integer("consts_in"),
                op_attr.integer("rows_in"),
                op_attr.integer("rows_out"),
                op_attr.boolean("reverse"),
                op_attr.boolean("host"),
                op_attr.dialect("scan_axis", "accy.scan_axis"),
            },
        });
        pub const operation_name = template.operation_name;
        pub const verify = verifyAccyChoirOp;
        pub const getRegion = template.getRegion;
        pub const scan_axis_attr_name = template.dialectAttrName("scan_axis");

        pub const Stacked = struct {
            consts: []const *ir.Value = &.{},
            xs: []const *ir.Value,
            ys: []const ir.Type,
            reverse: bool,
            axis: []const u8 = &.{},

            pub const carries_only: Stacked = .{ .xs = &.{}, .ys = &.{}, .reverse = false };
        };

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            carries: []const *ir.Value,
            stacked: Stacked,
            max_iters: i64,
        ) !IterateOp {
            const non_row_count = std.math.add(usize, stacked.consts.len, carries.len) catch
                return error.IterateArityOverflow;
            const argument_count = std.math.add(usize, non_row_count, stacked.xs.len) catch
                return error.IterateArityOverflow;
            const result_count = std.math.add(usize, carries.len, stacked.ys.len) catch
                return error.IterateArityOverflow;
            const allocator = ir.context.transientAllocator(ctx);
            const storage = try allocator.alloc(
                u8,
                try arrayScratchDemand(non_row_count, stacked.xs.len, stacked.ys.len),
            );
            defer allocator.free(storage);
            var scratch = std.heap.FixedBufferAllocator.init(storage);
            const operands_buffer = try scratch.allocator().alloc(*ir.Value, argument_count);
            const argument_types = try scratch.allocator().alloc(ir.Type, argument_count);
            const result_types = try scratch.allocator().alloc(ir.Type, result_count);
            var body = ir.context.initRegion(ctx);
            defer body.deinit();
            var body_builder = ir.OperationBuilder.init(ctx);
            for (stacked.consts, 0..) |constant, index| {
                operands_buffer[index] = constant;
                argument_types[index] = constant.type;
            }
            for (carries, 0..) |carry, index| {
                const operand_index = stacked.consts.len + index;
                operands_buffer[operand_index] = carry;
                argument_types[operand_index] = carry.type;
                result_types[index] = carry.type;
            }
            for (stacked.xs, non_row_count..) |x, index| {
                operands_buffer[index] = x;
                argument_types[index] = try stackedRowType(ctx, x.type);
            }
            for (stacked.ys, carries.len..) |y, index| result_types[index] = y;
            _ = try body_builder.createBlockWithLoc(&body, argument_types[0..argument_count], loc);
            var regions = [_]*ir.Region{&body};
            const self = try template.createOperation(
                ctx,
                loc,
                operands_buffer[0..argument_count],
                result_types[0 .. carries.len + stacked.ys.len],
                &regions,
                &.{},
            );
            errdefer self.op.erase();
            try template.setI64Attr(self, "max_iters", max_iters);
            if (stacked.consts.len > 0) {
                try template.setI64Attr(self, "consts_in", @intCast(stacked.consts.len));
            }
            if (stacked.xs.len > 0) {
                try template.setI64Attr(self, "rows_in", @intCast(stacked.xs.len));
            }
            if (stacked.ys.len > 0) {
                try template.setI64Attr(self, "rows_out", @intCast(stacked.ys.len));
            }
            if (stacked.reverse) try template.setBoolAttr(self, "reverse", true);
            if (stacked.axis.len > 0) {
                try template.setDialectAttrPayload(self, "scan_axis", stacked.axis);
            }
            return self;
        }

        pub fn arrayScratchDemand(carries: usize, xs: usize, ys: usize) !usize {
            const arguments = std.math.add(usize, carries, xs) catch
                return error.IterateArityOverflow;
            const results = std.math.add(usize, carries, ys) catch
                return error.IterateArityOverflow;
            const types = std.math.add(usize, arguments, results) catch
                return error.IterateArityOverflow;
            const value_bytes = std.math.mul(usize, arguments, @sizeOf(*ir.Value)) catch
                return error.IterateArityOverflow;
            const type_bytes = std.math.mul(usize, types, @sizeOf(ir.Type)) catch
                return error.IterateArityOverflow;
            const bytes = std.math.add(usize, value_bytes, type_bytes) catch
                return error.IterateArityOverflow;
            const padding = 3 * @max(@alignOf(ir.Type), @alignOf(*ir.Value));
            return std.math.add(usize, bytes, padding) catch error.IterateArityOverflow;
        }

        pub fn bodyBlock(self: IterateOp) ?*ir.Block {
            const region = self.op.getRegion(0) orelse return null;
            return region.getEntryBlock();
        }

        pub fn getMaxIters(self: IterateOp) ?i64 {
            return template.getI64Attr(self, "max_iters");
        }

        pub fn constsIn(self: IterateOp) usize {
            return @intCast(template.getI64Attr(self, "consts_in") orelse 0);
        }

        pub fn rowsIn(self: IterateOp) usize {
            return @intCast(template.getI64Attr(self, "rows_in") orelse 0);
        }

        pub fn rowsOut(self: IterateOp) usize {
            return @intCast(template.getI64Attr(self, "rows_out") orelse 0);
        }

        pub fn getScanAxis(self: IterateOp) ?[]const u8 {
            return template.getDialectAttrPayload(self, "scan_axis");
        }

        pub fn isReverse(self: IterateOp) bool {
            const attribute = self.op.getAttrAs(ir.Attribute.BoolAttr, "reverse") orelse
                return false;
            return attribute.getValue();
        }

        pub fn isHost(self: IterateOp) bool {
            const attribute = self.op.getAttrAs(ir.Attribute.BoolAttr, "host") orelse
                return false;
            return attribute.getValue();
        }

        pub fn setHost(self: IterateOp) !void {
            try template.setBoolAttr(self, "host", true);
        }

        pub fn carryCount(self: IterateOp) usize {
            return self.op.getNumOperands() - self.constsIn() - self.rowsIn();
        }

        pub fn getResult(self: IterateOp, index: usize) ?*ir.Value {
            return self.op.getResult(index);
        }
    };

    pub const IterateYieldOp = struct {
        op: *ir.Operation,

        pub const term = op_templates.explicitTerminator(@This(), .{
            .mnemonic = "iterate_yield",
            .interfaces = &.{accyEffectsEntry()},
        });
        pub const operation_name = term.operation_name;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            predicate: *ir.Value,
            carries: []const *ir.Value,
            rows: []const *ir.Value,
        ) !IterateYieldOp {
            const values = std.math.add(usize, carries.len, rows.len) catch
                return error.IterateArityOverflow;
            const count = std.math.add(usize, 1, values) catch return error.IterateArityOverflow;
            const allocator = ir.context.transientAllocator(ctx);
            const storage = try allocator.alloc(u8, try arrayScratchDemand(carries.len, rows.len));
            defer allocator.free(storage);
            var scratch = std.heap.FixedBufferAllocator.init(storage);
            const operands_buffer = try scratch.allocator().alloc(*ir.Value, count);
            operands_buffer[0] = predicate;
            for (carries, 1..) |carry, index| operands_buffer[index] = carry;
            for (rows, 1 + carries.len..) |row, index| operands_buffer[index] = row;
            return try term.createTerminator(ctx, loc, operands_buffer[0..count], &.{});
        }

        pub fn arrayScratchDemand(carries: usize, rows: usize) !usize {
            const values = std.math.add(usize, carries, rows) catch
                return error.IterateArityOverflow;
            const count = std.math.add(usize, 1, values) catch return error.IterateArityOverflow;
            const bytes = std.math.mul(usize, count, @sizeOf(*ir.Value)) catch
                return error.IterateArityOverflow;
            return std.math.add(usize, bytes, @alignOf(*ir.Value)) catch error.IterateArityOverflow;
        }
    };

    pub const ReturnOp = struct {
        op: *ir.Operation,

        pub const term = op_templates.explicitTerminator(@This(), .{
            .mnemonic = "return",
        });
        pub const operation_name = term.operation_name;
        pub const verify = verifyAccyChoirOp;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            operands: []const *ir.Value,
        ) !ReturnOp {
            return try term.createTerminator(ctx, loc, operands, &.{});
        }
    };

    fn verifiedOptions() ir.dialects.opSpec.Options {
        return .{
            .interfaces = &.{ ir.dialects.opSpec.verifier(verifyAccyChoirOp), accyEffectsEntry() },
        };
    }

    pub fn setKernelCallRuntimeScalars(
        ctx: *ir.Context,
        op: *ir.Operation,
        scalars: []const KernelCallScalar,
    ) !void {
        if (scalars.len > max_kernel_call_runtime_scalars) return error.InvalidKernelCallContract;
        try op.setAttr(
            "runtime_scalars",
            try ctx.getDialectAttr(
                KernelCallOp.runtime_scalars_attr_name,
                std.mem.sliceAsBytes(scalars),
            ),
        );
    }

    pub fn kernelCallRuntimeScalars(op: *const ir.Operation) !?KernelCallRuntimeScalars {
        const attr = op.getAttr("runtime_scalars") orelse return null;
        if (!std.mem.eql(u8, attr.abstract.name, KernelCallOp.runtime_scalars_attr_name)) {
            return error.InvalidKernelCallContract;
        }
        const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse
            return error.InvalidKernelCallContract;
        const payload = dialect_attr.payload;
        const record_size = @sizeOf(KernelCallScalar);
        if (payload.len % record_size != 0) return error.InvalidKernelCallContract;
        const count = payload.len / record_size;
        if (count > max_kernel_call_runtime_scalars) return error.InvalidKernelCallContract;

        var decoded = KernelCallRuntimeScalars{ .count = count };
        for (0..count) |index| {
            const record = payload[index * record_size ..][0..record_size];
            const kind_bits = std.mem.readInt(u64, record[0..8], native_endian);
            const kind = std.enums.fromInt(KernelCallScalarKind, kind_bits) orelse {
                return error.InvalidKernelCallContract;
            };
            decoded.items[index] = .{
                .kind = kind,
                .bits = std.mem.readInt(u64, record[8..16], native_endian),
            };
        }
        return decoded;
    }
};

fn setKernelCallResultAliasesAttr(
    ctx: *ir.Context,
    op: *ir.Operation,
    result_aliases: []const ?usize,
) !void {
    const allocator = ir.context.transientAllocator(ctx);
    const aliases = try allocator.alloc(i64, result_aliases.len);
    defer allocator.free(aliases);
    for (result_aliases, 0..) |alias, i| {
        aliases[i] = if (alias) |operand_index| @intCast(operand_index) else -1;
    }
    try op.setAttr(
        "result_aliases",
        try ctx.getDialectAttr(
            AccyDialect.KernelCallOp.result_aliases_attr_name,
            std.mem.sliceAsBytes(aliases),
        ),
    );
}

fn stackedRowType(ctx: *ir.Context, stacked: ir.Type) !ir.Type {
    const allocator = ir.context.transientAllocator(ctx);
    const stacked_type = try decodeTensorType(allocator, stacked);
    defer allocator.free(stacked_type.dims);
    if (stacked_type.dims.len == 0) return AccyChoirVerifyError.ResultTypeMismatch;
    return accyTensorType(ctx, stacked_type.dtype, stacked_type.dims[1..]);
}

pub fn accyKindFromChoirName(choir_name: []const u8) ?semantics.OpKind {
    const prefix = "accy.";
    if (!std.mem.startsWith(u8, choir_name, prefix)) return null;
    return std.meta.stringToEnum(semantics.OpKind, choir_name[prefix.len..]);
}

fn loadAccyDialect(ctx: *ir.Context) !void {
    try ir.dialects.loadDialectSpec(ctx, AccyDialect.spec);
}

pub const axis_names_attr_name: []const u8 = "accy.axis_names";
pub const param_axis_names_attr_name: []const u8 = "accy.param_axis_names";

pub fn setAxisNamesAttr(
    ctx: *ir.Context,
    op: *ir.Operation,
    key: []const u8,
    dialect_attr_name: []const u8,
    groups: []const []const []const u8,
) !void {
    const allocator = ir.context.transientAllocator(ctx);
    var bytes: std.ArrayListUnmanaged(u8) = .empty;
    defer bytes.deinit(allocator);
    try appendU32(&bytes, allocator, @intCast(groups.len));
    for (groups) |names| {
        try appendU32(&bytes, allocator, @intCast(names.len));
        for (names) |axis_name| {
            try appendU32(&bytes, allocator, @intCast(axis_name.len));
            try bytes.appendSlice(allocator, axis_name);
        }
    }
    try op.setAttr(key, try ctx.getDialectAttr(dialect_attr_name, bytes.items));
}

pub fn readAxisNamesAttr(
    allocator: std.mem.Allocator,
    op: *const ir.Operation,
    key: []const u8,
    dialect_attr_name: []const u8,
) !?[]const []const []const u8 {
    const attr = op.getAttr(key) orelse return null;
    if (!std.mem.eql(u8, attr.abstract.name, dialect_attr_name)) {
        return AccyChoirVerifyError.AttributeKindMismatch;
    }
    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse
        return AccyChoirVerifyError.AttributeKindMismatch;
    const payload = dialect_attr.payload;
    var cursor: usize = 0;
    const group_count = try readU32(payload, &cursor);
    const groups = try allocator.alloc([]const []const u8, group_count);
    var built: usize = 0;
    errdefer {
        for (groups[0..built]) |group| allocator.free(group);
        allocator.free(groups);
    }
    for (groups) |*group| {
        const rank = try readU32(payload, &cursor);
        const names = try allocator.alloc([]const u8, rank);
        errdefer allocator.free(names);
        for (names) |*name| {
            const len = try readU32(payload, &cursor);
            if (cursor + len > payload.len) return AccyChoirVerifyError.AttributeKindMismatch;
            name.* = payload[cursor..][0..len];
            cursor += len;
        }
        group.* = names;
        built += 1;
    }
    if (cursor != payload.len) return AccyChoirVerifyError.AttributeKindMismatch;
    return groups;
}

fn appendU32(bytes: *std.ArrayListUnmanaged(u8), allocator: std.mem.Allocator, value: u32) !void {
    var encoded: [4]u8 = undefined;
    std.mem.writeInt(u32, &encoded, value, .little);
    try bytes.appendSlice(allocator, &encoded);
}

fn readU32(payload: []const u8, cursor: *usize) AccyChoirVerifyError!u32 {
    if (cursor.* + 4 > payload.len) return AccyChoirVerifyError.AttributeKindMismatch;
    const value = std.mem.readInt(u32, payload[cursor.*..][0..4], .little);
    cursor.* += 4;
    return value;
}

pub const accy_package_extension = choir.extensions.PackageExtension{
    .name = "accy-choir-dialect",
    .dialects = &.{.{
        .name = "accy",
        .load = loadAccyDialect,
    }},
};

pub fn registerAccyDialect(ctx: *ir.Context) !void {
    try accy_package_extension.registerContext(ctx);
}

comptime {
    _ = arith_mod;
}

fn kernelCallEffects(subject: effect_facts.EffectSubject, collector: *effect_facts.Collector) void {
    collector.append(.{ .event = .{ .kind = .foreign } });
    collector.append(.{ .requirement = .{ .kind = .callee_contract, .subject = .operation } });
    kernelCallAccessEffects(subject, collector);
    const aliases = subject.attrAs(ir.Attribute.DialectAttr, "result_aliases");
    for (0..subject.resultCount()) |index| {
        var result = effect_facts.ResultFact{ .index = index };
        if (aliases) |attribute| {
            const width = @sizeOf(i64);
            if (index < attribute.payload.len / width) {
                const bytes = attribute.payload[index * width ..][0..width];
                const alias = std.mem.readInt(i64, bytes, native_endian);
                if (std.math.cast(usize, alias)) |operand_index| {
                    if (operand_index < subject.operandCount()) {
                        result.alias = .{ .operand = operand_index };
                    }
                }
            }
        }
        collector.append(.{ .result = result });
    }
}

fn kernelCallAccessEffects(
    subject: effect_facts.EffectSubject,
    collector: *effect_facts.Collector,
) void {
    const raw = subject.attr("operand_effects") orelse return;
    const attribute = raw.cast(ir.Attribute.DialectAttr) orelse return;
    if (!std.mem.eql(u8, raw.abstract.name, AccyDialect.KernelCallOp.operand_effects_attr_name)) {
        return;
    }
    const count = @min(subject.operandCount(), attribute.payload.len);
    for (attribute.payload[0..count], 0..) |byte, index| {
        const access = semantics.KernelOperandEffect.fromByte(byte) orelse continue;
        const resource = effect_facts.Resource{ .subject = .{ .operand = index } };
        if (access == .read or access == .read_write) {
            collector.append(.{ .event = .{ .kind = .read, .resource = resource } });
        }
        if (access == .write or access == .read_write) {
            collector.append(.{ .event = .{ .kind = .write, .resource = resource } });
        }
    }
}

const constant_literal = effect_facts.LiteralSource{
    .operation = "accy.constant",
    .attribute = "payload",
    .payload_kind = "accy.constant_payload",
};

comptime {
    const constant = AccyDialect.ConstantOp;
    std.debug.assert(std.mem.eql(u8, constant_literal.operation, constant.operation_name));
    std.debug.assert(std.mem.eql(u8, constant_literal.payload_kind.?, constant.payload_attr_name));
}

fn accyEffectsEntry() ir.interfaces.InterfaceEntry {
    return effect_facts.EffectOpInterface.entryFor(.{
        .capacity = .{ .entries = 6, .per_operand = 1, .per_result = 1, .per_region = 1 },
        .literal = constant_literal,
        .enumerate = accyEffects,
    });
}

const StaticTensor = struct {
    dtype: gpu_abi.DType,
    elements: usize,
    dimensions: []const u8,

    fn extent(self: StaticTensor, axis: usize) ?usize {
        var dims = std.mem.splitScalar(u8, self.dimensions, 'x');
        var index: usize = 0;
        while (dims.next()) |part| : (index += 1) {
            if (index == axis) return std.fmt.parseInt(usize, part, 10) catch null;
        }
        return null;
    }

    fn rank(self: StaticTensor) usize {
        if (self.dimensions.len == 0) return 0;
        return std.mem.count(u8, self.dimensions, "x") + 1;
    }
};

fn staticTensor(typ: ir.Type, collector: *effect_facts.Collector) ?StaticTensor {
    if (!std.mem.eql(u8, typ.getDialectTypeName() orelse return null, tensor_type_name)) {
        return null;
    }
    const key = typ.getDialectParamKey() orelse return null;
    for (0..8) |_| if (!collector.charge(key.len)) return null;
    const comma = std.mem.indexOfScalar(u8, key, ',') orelse return null;
    const dtype = gpu_abi.DType.fromName(key[0..comma]) orelse return null;
    const dimensions = key[comma + 1 ..];
    var elements: usize = 1;
    if (dimensions.len != 0) {
        var dims = std.mem.splitScalar(u8, dimensions, 'x');
        while (dims.next()) |part| {
            const dim = std.fmt.parseInt(usize, part, 10) catch return null;
            elements = std.math.mul(usize, elements, dim) catch return null;
        }
    }
    return .{ .dtype = dtype, .elements = elements, .dimensions = dimensions };
}

fn accyEffects(subject: effect_facts.EffectSubject, collector: *effect_facts.Collector) void {
    const kind = accyKindFromChoirName(subject.name()) orelse return;
    if (subject.attr("has_side_effects") != null) return;
    switch (kind) {
        .kernel_call, .@"return", .parameter => return,
        .scratch => return scratchEffects(subject, collector),
        .iterate, .iterate_yield => return iterationEffects(subject, collector),
        else => {},
    }
    var floating = false;
    for (0..subject.operandCount()) |index| {
        const typ = staticTensor(subject.operandType(index), collector) orelse return;
        floating = floating or typ.dtype.isFloat();
    }
    for (0..subject.resultCount()) |index| {
        const typ = staticTensor(subject.resultType(index), collector) orelse return;
        floating = floating or typ.dtype.isFloat();
    }
    switch (kind) {
        .max, .min, .neg, .abs => if (!floating) return,
        else => {},
    }
    collector.complete = true;
    collector.valueResults(subject);
    if (floating) floatingEnvironmentEffects(subject, collector);
    switch (kind) {
        .div, .rem => integerDivisionEffects(subject, collector),
        .shl, .shr, .ushr => shiftEffects(subject, collector),
        .@"and", .@"or", .xor, .not, .bitcast => {},
        .convert => conversionEffects(subject, collector),
        .gather, .scatter, .scatter_add => indexEffects(subject, collector),
        .constant,
        .iota,
        .add,
        .sub,
        .mul,
        .umulhi,
        .max,
        .min,
        .pow,
        .compare,
        .neg,
        .exp,
        .log,
        .tanh,
        .exp2,
        .log2,
        .sqrt,
        .activation,
        .abs,
        .sin,
        .cos,
        .tan,
        .stop_gradient,
        .floor,
        .round,
        .trunc,
        .atan2,
        .reduce,
        .dot_general,
        .einsum,
        .broadcast,
        .broadcast_in_dim,
        .reshape,
        .transpose,
        .slice,
        .pad,
        .concatenate,
        .stack,
        .unstack,
        .select,
        .cumsum,
        => {},
        .kernel_call, .@"return", .parameter, .scratch, .iterate, .iterate_yield => unreachable,
    }
}

fn floatingEnvironmentEffects(
    subject: effect_facts.EffectSubject,
    collector: *effect_facts.Collector,
) void {
    if (subject.arithmeticPolicy().permitsFloatingValues()) {
        collector.append(.{ .premise = .floating_environment });
        return;
    }
    collector.append(.{ .event = .{
        .kind = .state_observe,
        .resource = .{
            .subject = .{ .global = "arithmetic.environment" },
            .state_key = "floating_environment",
        },
    } });
    collector.append(.{ .requirement = .{ .kind = .execution_context, .subject = .operation } });
}

fn conditionedFailure(
    collector: *effect_facts.Collector,
    kind: effect_facts.RequirementKind,
    subject: effect_facts.Subject,
    name: []const u8,
) void {
    collector.append(.{ .requirement = .{ .kind = kind, .subject = subject } });
    collector.append(.{ .event = .{ .kind = .failure, .failure_name = name } });
}

const ConstantTensor = struct {
    typ: StaticTensor,
    payload: []const u8,

    fn number(self: ConstantTensor, index: usize) union(enum) { integer: i128, float: f64 } {
        std.debug.assert(index < self.typ.elements);
        const width = self.typ.dtype.sizeOf();
        const bytes = self.payload[index * width ..][0..width];
        return switch (self.typ.dtype) {
            .i1 => .{ .integer = if (bytes[0] == 0) 0 else 1 },
            .bf16 => .{ .float = (gpu_abi.Bf16{ .bits = std.mem.readInt(
                u16,
                bytes[0..2],
                native_endian,
            ) }).toF32() },
            inline else => |dt| value: {
                const T = dt.ZigType();
                const value = std.mem.bytesAsValue(T, bytes[0..@sizeOf(T)]).*;
                if (comptime dt.isFloat()) break :value .{ .float = @floatCast(value) };
                break :value .{ .integer = @intCast(value) };
            },
        };
    }
};

fn constantTensor(subject: effect_facts.EffectSubject, index: usize, collector: *effect_facts.Collector) ?ConstantTensor {
    const typ = staticTensor(subject.operandType(index), collector) orelse return null;
    const payload = subject.operandLiteralBytes(index) orelse return null;
    const bytes = std.math.mul(usize, typ.elements, typ.dtype.sizeOf()) catch return null;
    if (payload.len != bytes) return null;
    return .{ .typ = typ, .payload = payload };
}

fn integerDivisionEffects(
    subject: effect_facts.EffectSubject,
    collector: *effect_facts.Collector,
) void {
    if (subject.operandCount() != 2) return;
    const typ = staticTensor(subject.operandType(1), collector) orelse return;
    if (typ.dtype.isFloat()) return;
    const divisor = constantTensor(subject, 1, collector);
    const dividend = constantTensor(subject, 0, collector);
    var nonzero = divisor != null;
    var representable = !typ.dtype.isSignedInt() or divisor != null;
    if (divisor) |constant| {
        const bits: u7 = @intCast(typ.dtype.sizeOf() * 8);
        const minimum = -(@as(i128, 1) << @intCast(bits - 1));
        for (0..constant.typ.elements) |index| {
            const d = constant.number(index).integer;
            if (d == 0) nonzero = false;
            if (typ.dtype.isSignedInt() and d == -1) {
                if (dividend) |numerator| {
                    if (index >= numerator.typ.elements) {
                        representable = false;
                    } else if (numerator.number(index).integer == minimum) {
                        representable = false;
                    }
                } else representable = false;
            }
        }
    }
    if (!nonzero) conditionedFailure(collector, .nonzero, .{ .operand = 1 }, "DivisionByZero");
    if (!representable) {
        conditionedFailure(
            collector,
            .quotient_representable,
            .operation,
            "SignedDivisionOverflow",
        );
    }
}

fn shiftEffects(subject: effect_facts.EffectSubject, collector: *effect_facts.Collector) void {
    const typ = staticTensor(subject.operandType(0), collector) orelse return;
    if (constantTensor(subject, 1, collector)) |counts| {
        var valid = true;
        for (0..counts.typ.elements) |index| {
            const count = counts.number(index).integer;
            valid = valid and count >= 0 and count < typ.dtype.sizeOf() * 8;
        }
        if (valid) return;
    }
    conditionedFailure(collector, .in_bounds, .{ .operand = 1 }, "InvalidShiftAmount");
}

fn conversionEffects(subject: effect_facts.EffectSubject, collector: *effect_facts.Collector) void {
    if (subject.operandCount() != 1 or subject.resultCount() != 1) return;
    const source = staticTensor(subject.operandType(0), collector) orelse return;
    const target = staticTensor(subject.resultType(0), collector) orelse return;
    if (!source.dtype.isFloat() or target.dtype.isFloat()) return;
    if (floatConversionInRange(subject, target.dtype, collector)) return;
    conditionedFailure(
        collector,
        .conversion_representable,
        .{ .operand = 0 },
        "InvalidFloatToInteger",
    );
}

fn floatConversionInRange(subject: effect_facts.EffectSubject, target: gpu_abi.DType, collector: *effect_facts.Collector) bool {
    const constant = constantTensor(subject, 0, collector) orelse return false;
    if (!target.isSignedInt() and !target.isUnsignedInt() and target != .i1) return false;
    const bits: u7 = if (target == .i1) 1 else @intCast(target.sizeOf() * 8);
    const exponent = bits - @as(u7, if (target.isSignedInt()) 1 else 0);
    const upper: f64 = @floatFromInt(@as(u128, 1) << exponent);
    const lower: f64 = if (target.isSignedInt()) -upper else 0;
    for (0..constant.typ.elements) |index| {
        const value = @trunc(constant.number(index).float);
        if (!std.math.isFinite(value) or value < lower or value >= upper) return false;
    }
    return true;
}

fn indexEffects(
    subject: effect_facts.EffectSubject,
    collector: *effect_facts.Collector,
) void {
    if (subject.operandCount() < 2) return;
    const source = staticTensor(subject.operandType(0), collector) orelse return;
    const axis: ?usize = blk: {
        const attr = subject.attrAs(ir.Attribute.IntegerAttr, "axis") orelse break :blk null;
        break :blk std.math.cast(usize, attr.value);
    };
    const extent = if (axis) |value| source.extent(value) else null;
    const indices = constantTensor(subject, 1, collector);
    if (extent != null and indices != null and !indices.?.typ.dtype.isFloat()) {
        var in_bounds = true;
        for (0..indices.?.typ.elements) |index| {
            const value = indices.?.number(index).integer;
            if (value < 0 or value >= extent.?) in_bounds = false;
        }
        if (in_bounds) return;
    }
    conditionedFailure(collector, .in_bounds, .{ .operand = 1 }, "IndexOutOfBounds");
}

fn scratchEffects(subject: effect_facts.EffectSubject, collector: *effect_facts.Collector) void {
    collector.append(.{ .event = .{
        .kind = .allocate,
        .resource = .{ .allocator_domain = "accy.scratch" },
    } });
    collector.append(.{ .event = .{ .kind = .failure, .failure_name = "AllocationFailure" } });
    for (0..subject.resultCount()) |index| {
        collector.append(.{ .result = .{
            .index = index,
            .fresh_identity = true,
            .ownership = .owned,
        } });
    }
}

fn iterationEffects(subject: effect_facts.EffectSubject, collector: *effect_facts.Collector) void {
    collector.complete = true;
    collector.valueResults(subject);
    const zero = if (subject.attr("max_iters")) |attribute|
        if (attribute.cast(ir.Attribute.IntegerAttr)) |bound| bound.getValue() == 0 else false
    else
        false;
    for (0..subject.regionCount()) |index| {
        collector.append(
            .{ .region = .{ .index = index, .execution = if (zero) .latent else .repeated } },
        );
        for (0..subject.operandCount()) |argument| {
            collector.append(.{ .binding = .{
                .region = index,
                .argument = argument,
                .source = .{ .operand = argument },
            } });
        }
    }
    if (subject.regionCount() == 0) {
        for (0..subject.operandCount()) |index| {
            collector.append(.{ .event = .{
                .kind = .move,
                .resource = .{ .subject = .{ .operand = index } },
            } });
        }
    }
}
