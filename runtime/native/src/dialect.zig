const choir = @import("choir");

const ir = choir.ir;
const operation_table = @import("operations.zig");
const Mnemonic = operation_table.Mnemonic;
const CountRange = @TypeOf(ir.dialects.shape.any());

pub const type_name: []const u8 = "church.ty";

pub const ChurchDialect = struct {
    pub const name = "church";

    const op_templates = ir.dialects.operationTemplate.dialect(@This());

    pub const spec = ir.dialects.dialectSpec(@This(), .{
        .types = &.{ir.dialects.typeName(type_name)},
    });

    pub const DataRollOp: type = Op(.data_roll);
    pub const DataUnrollOp: type = Op(.data_unroll);
    pub const DataFoldOp: type = Op(.data_fold);
    pub const DataChainOp: type = Op(.data_chain);
    pub const PositionsOp: type = Op(.positions);
    pub const ShapeChainOp: type = Op(.shape_chain);

    pub const ReduceSumOp: type = Op(.reduce_sum);
    pub const ReduceMaxOp: type = Op(.reduce_max);
    pub const ReduceMinOp: type = Op(.reduce_min);
    pub const ReduceProdOp: type = Op(.reduce_prod);

    pub const NatToRealOp: type = Op(.nat_to_real);

    pub const IndexAddOp: type = Op(.index_add);
    pub const IndexSubOp: type = Op(.index_sub);

    fn count(comptime value: operation_table.Count) CountRange {
        return switch (value) {
            .exactly => |exactly| ir.dialects.shape.exactly(exactly),
            .at_least => |at_least| ir.dialects.shape.atLeast(at_least),
        };
    }

    fn leafOperands(comptime mnemonic: Mnemonic) CountRange {
        const declared = operation_table.shape(mnemonic);
        switch (declared.regions) {
            .exactly => |regions| if (regions != 0) @compileError(@tagName(mnemonic) ++ " has regions"),
            .at_least => @compileError(@tagName(mnemonic) ++ " has regions"),
        }
        return count(declared.operands);
    }

    fn storage(comptime value: operation_table.Storage) ir.dialects.AttributeStorage {
        return switch (value) {
            .any => .any,
            .i64 => .i64,
            .bool => .bool,
            .string => .string,
        };
    }

    fn attributeSpecs(comptime mnemonic: Mnemonic, comptime required: bool) []const ir.dialects.AttributeSpec {
        comptime {
            var found: []const ir.dialects.AttributeSpec = &.{};
            for (operation_table.attributes(mnemonic)) |attribute| {
                if (attribute.required == required) found = found ++ [_]ir.dialects.AttributeSpec{.{
                    .name = attribute.name,
                    .storage = storage(attribute.storage),
                }};
            }
            const fixed = found[0..found.len].*;
            return &fixed;
        }
    }

    fn Op(comptime mnemonic: Mnemonic) type {
        const declared = operation_table.shape(mnemonic);
        const leaf_operation = switch (declared.regions) {
            .exactly => |regions| regions == 0,
            .at_least => false,
        };
        if (leaf_operation) return struct {
            op: *ir.Operation,

            pub const leaf = op_templates.explicitLeaf(@This(), .{
                .mnemonic = @tagName(mnemonic),
                .operands = count(declared.operands),
                .results = .{"result"},
                .attrs = attributeSpecs(mnemonic, false),
                .required_attrs = attributeSpecs(mnemonic, true),
            });
            pub const operation_name = leaf.operation_name;
        };
        return struct {
            op: *ir.Operation,

            pub const leaf = op_templates.explicit(@This(), .{
                .mnemonic = @tagName(mnemonic),
                .operands = count(declared.operands),
                .results = .{"result"},
                .regions = count(declared.regions),
                .attrs = attributeSpecs(mnemonic, false),
                .required_attrs = attributeSpecs(mnemonic, true),
            });
            pub const operation_name = leaf.operation_name;
        };
    }

    pub const UnitOp = Op(.unit);
    pub const BoolOp = Op(.bool);
    pub const AtomOp = Op(.atom);
    pub const NatOp = Op(.nat);
    pub const RealOp = Op(.real);
    pub const NnrealOp = Op(.nnreal);
    pub const PositiveOp: type = Op(.positive);
    pub const IntervalOp = Op(.interval);
    pub const AtomEqOp = Op(.atom_eq);
    pub const IndexEqOp = Op(.index_eq);
    pub const NatAddOp: type = Op(.nat_add);
    pub const NatSubOp: type = Op(.nat_sub);
    pub const NatMulOp: type = Op(.nat_mul);
    pub const NatDivOp: type = Op(.nat_div);
    pub const NatModOp: type = Op(.nat_mod);
    pub const NatLtOp: type = Op(.nat_lt);
    pub const NatFloorOp: type = Op(.nat_floor);
    pub const IndexOp = Op(.index);
    pub const TensorOp = Op(.tensor);
    pub const PairOp = Op(.pair);
    pub const FirstOp = Op(.first);
    pub const SecondOp = Op(.second);
    pub const InlOp = Op(.inl);
    pub const InrOp = Op(.inr);

    pub const SelectOp = Op(.select);
    pub const AppOp = Op(.app);
    pub const RealExpOp: type = Op(.real_exp);
    pub const RealLogOp: type = Op(.real_log);
    pub const RealLgammaOp: type = Op(.real_lgamma);
    pub const RealLog1pOp: type = Op(.real_log1p);
    pub const RealSinOp: type = Op(.real_sin);
    pub const RealCosOp: type = Op(.real_cos);
    pub const RealNormalCdfOp: type = Op(.real_normal_cdf);
    pub const RealLogNormalCdfOp: type = Op(.real_log_normal_cdf);
    pub const RealTanhOp: type = Op(.real_tanh);
    pub const RealLogisticOp: type = Op(.real_logistic);
    pub const RealSqrtOp: type = Op(.real_sqrt);
    pub const RealPiOp: type = Op(.real_pi);

    pub const RealAddOp = Op(.real_add);
    pub const RealMulOp = Op(.real_mul);
    pub const RealSubOp = Op(.real_sub);
    pub const RealDivOp = Op(.real_div);
    pub const RealNegOp = Op(.real_neg);
    pub const RealLtOp = Op(.real_lt);
    pub const RealWidenOp = Op(.real_widen);
    pub const RealClassifyOp = Op(.real_classify);
    pub const ToNnrealOp: type = Op(.to_nnreal);

    pub const TensorIndexOp = Op(.tensor_index);
    pub const DotGeneralOp = Op(.dot_general);
    pub const ScatterAddOp = Op(.scatter_add);
    pub const RetOp = Op(.ret);
    pub const UniformOp = Op(.uniform);
    pub const CategoricalOp = Op(.categorical);
    pub const RequirePositiveTotalOp = Op(.require_positive_total);

    pub const ValueCaseOp = Op(.value_case);
    pub const CaseOp = Op(.case);
    pub const LamOp = Op(.lam);
    pub const TabulateOp = Op(.tabulate);
    pub const VmapOp = Op(.vmap);
    pub const ProgramOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicit(@This(), .{
            .mnemonic = "program",
            .operands = 0,
            .results = .{"result"},
            .regions = 1,
            .required_attrs = &.{},
        });
        pub const operation_name = leaf.operation_name;
    };

    pub const FailOp: type = Op(.fail);

    pub const StateLoopOp: type = Op(.state_loop);

    pub const YieldOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitTerminator(@This(), .{
            .mnemonic = "yield",
            .operands = leafOperands(.yield),
        });
        pub const operation_name = leaf.operation_name;
    };
};

pub fn setReal(op: *ir.Operation, value: f64) !void {
    try op.setAttr("value", try op.getContext().getF64Attr(value));
}

pub fn load(ctx: *ir.Context) anyerror!void {
    try ir.dialects.loadDialectSpec(ctx, ChurchDialect.spec);
}

pub const package_extension = choir.extensions.PackageExtension{
    .name = "reppl-church-dialect",
    .dialects = &.{.{ .name = ChurchDialect.name, .load = load }},
};

pub fn register(ctx: *ir.Context) anyerror!void {
    try package_extension.registerContext(ctx);
}
