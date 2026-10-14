//! The `church` dialect, as Choir registers it.
//!
//! The Lean side owns the dialect's meaning: `RePPL/Choir/Dialect.lean` fixes
//! the mnemonics and `RePPL/Choir/Writer.lean` fixes the bytes. This file is
//! the same dialect stated to Choir, so that its reader can resolve
//! `church.ty` and its verifier can check what the writer produced.
//!
//! Registration buys two different things, and only one of them is needed to
//! read a module back. Operations decode without any dialect: `decodeOperation`
//! interns the name as a string and builds the operation from it. Types do not:
//! `decodeType` resolves the dialect and asks it for the type, and a dialect
//! with no loader makes that `error.UnknownDialect`. So the type below is what
//! makes a written module readable, and the operations below are what make a
//! read module checkable.

const std = @import("std");
const choir = @import("choir");

const ir = choir.ir;

/// The one dialect type. Its parameter is `RePPL.Choir.typeKey` of the
/// lambda-Ch value type, which is a string, so Choir needs no second type
/// syntax to keep in step with Lean's.
pub const type_name: []const u8 = "church.ty";

pub const ChurchDialect = struct {
    pub const name = "church";

    const op_templates = ir.dialects.operationTemplate.dialect(@This());

    pub const spec = ir.dialects.dialectSpec(@This(), .{
        .types = &.{ir.dialects.typeName(type_name)},
    });

    /// List operations have a wire schema and a Lean interpretation. Native
    /// conversion refuses them until the runtime owns finite-list storage.
    pub const ListNilOp: type = Value("list_nil", 0);
    pub const ListConsOp: type = Value("list_cons", 2);
    pub const ListViewOp: type = Value("list_view", 1);
    pub const ListFoldOp: type = Value("list_fold", 3);

    /// Tensor reductions have a wire schema and a Lean interpretation, and
    /// native conversion carries them over tensors in the caller's workspace.
    /// A sum or product runs in eight partials combined by a fixed tree, and a
    /// maximum or minimum propagates a NaN entry; `conversion.zig` states the
    /// order and the error bound. Fusing a reduction into the loop of its
    /// `vmap` belongs to the loop lowering. The carrier is the result type, so
    /// one operation serves the real and the nonnegative reduction.
    pub const ReduceSumOp: type = Value("reduce_sum", 1);
    pub const ReduceMaxOp: type = Value("reduce_max", 1);
    pub const ReduceMinOp: type = Value("reduce_min", 1);
    pub const ReduceProdOp: type = Value("reduce_prod", 1);

    /// A natural lane rounded to the nearest double, including high-bit inputs.
    pub const NatToRealOp: type = Value("nat_to_real", 1);

    /// Checked rank-one arithmetic carries below, above, or inside.
    pub const IndexAddOp: type = Value("index_add", 2);
    pub const IndexSubOp: type = Value("index_sub", 2);

    /// A value-producing operation with no regions, stated by its operand
    /// count. Every `church` operation has exactly one result, because every
    /// construct of the runnable fragment denotes one value.
    fn Value(comptime mnemonic: []const u8, comptime operands: comptime_int) type {
        return struct {
            op: *ir.Operation,

            pub const leaf = op_templates.explicitLeaf(@This(), .{
                .mnemonic = mnemonic,
                .operands = operands,
                .results = .{"result"},
            });
            pub const operation_name = leaf.operation_name;
        };
    }

    /// A value-producing operation that carries attributes. The writer puts a
    /// literal's payload in attributes rather than in its type, and declaring
    /// them here is what lets a reader use the typed accessors: an undeclared
    /// attribute rides the raw dictionary, which `getAttr` finds and the
    /// comptime accessors refuse. Declaring them also makes the verifier
    /// require them, which is right, since the lowering never emits one of
    /// these without its payload.
    fn Attributed(
        comptime mnemonic: []const u8,
        comptime operands: comptime_int,
        comptime attrs: []const ir.dialects.AttributeSpec,
    ) type {
        return struct {
            op: *ir.Operation,

            pub const leaf = op_templates.explicitLeaf(@This(), .{
                .mnemonic = mnemonic,
                .operands = operands,
                .results = .{"result"},
                .required_attrs = attrs,
            });
            pub const operation_name = leaf.operation_name;
        };
    }

    /// The one name a real literal wears on the wire: `value`, a 64-bit float
    /// attribute holding the double nearest the literal's exact rational. The
    /// Lean writer rounds it once, and conversion reads its bits as they are.
    /// Choir declares no float storage kind, so the spec leaves it `any`, and
    /// `setReal` below and the conversion's reader agree on its type.
    const real_attrs: []const ir.dialects.AttributeSpec = &.{
        .{ .name = "value" },
    };

    /// The loop's attempt budget, which the lowering writes as an integer.
    const bound_attrs: []const ir.dialects.AttributeSpec = &.{
        .{ .name = "bound", .storage = .i64 },
    };

    pub const UnitOp = Value("unit", 0);
    pub const BoolOp = Attributed("bool", 0, &.{.{ .name = "value", .storage = .bool }});
    pub const AtomOp = Attributed("atom", 0, &.{.{ .name = "value", .storage = .string }});
    pub const NatOp = Attributed("nat", 0, &.{.{ .name = "value", .storage = .i64 }});
    pub const RealOp = Attributed("real", 0, real_attrs);
    pub const NnrealOp = Attributed("nnreal", 0, real_attrs);
    pub const PositiveOp: type = Attributed("positive", 0, real_attrs);
    pub const IntervalOp = Attributed("interval", 0, real_attrs);
    pub const AtomEqOp = Value("atom_eq", 2);
    /// Whether two indexes of one shape name the same entry.
    pub const IndexEqOp = Value("index_eq", 2);
    /// The sum of two naturals. A sum past `2^64 - 1` refuses the call.
    pub const NatAddOp: type = Value("nat_add", 2);
    /// The difference of two naturals, zero where the second is larger.
    pub const NatSubOp: type = Value("nat_sub", 2);
    /// Whether the first natural is below the second.
    pub const NatLtOp: type = Value("nat_lt", 2);
    /// The floor of a real as a natural, zero below zero. NaN, `±∞` and a
    /// real at or above `2^64` refuse the call.
    pub const NatFloorOp: type = Value("nat_floor", 1);
    /// An index built from its operands, one natural per axis, as `pair`
    /// builds a pair. It has as many operands as its shape has axes.
    pub const IndexOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "index",
            .operands = ir.dialects.shape.any(),
            .results = .{"result"},
        });
        pub const operation_name = leaf.operation_name;
    };
    /// A tensor literal, with no operands. Typed `entries` nests arrays for
    /// axes, product pairs and index coordinates; real leaves are floats.
    /// Lane order is row-major, product left/right, then index axes.
    pub const TensorOp = Attributed("tensor", 0, &.{.{ .name = "entries" }});
    pub const PairOp = Value("pair", 2);
    pub const FirstOp = Value("first", 1);
    pub const SecondOp = Value("second", 1);
    pub const InlOp = Value("inl", 1);
    pub const InrOp = Value("inr", 1);

    pub const SelectOp = Value("select", 3);
    pub const AppOp = Value("app", 2);
    pub const RealExpOp: type = Value("real_exp", 1);
    pub const RealLogOp: type = Value("real_log", 1);
    pub const RealLog1pOp: type = Value("real_log1p", 1);
    pub const RealSinOp: type = Value("real_sin", 1);
    pub const RealCosOp: type = Value("real_cos", 1);
    pub const RealSqrtOp: type = Value("real_sqrt", 1);
    pub const RealPiOp: type = Value("real_pi", 1);
    pub const IntervalToRealOp: type = Value("interval_to_real", 1);
    pub const IntervalToNnrealOp: type = Value("interval_to_nnreal", 1);
    pub const IntervalLtOp = Value("interval_lt", 2);

    /// The arithmetic of the value layer. None of these carries an attribute:
    /// a literal spends `num` and `den` because its value is in the operation
    /// and nowhere else, while an arithmetic operation's values are its
    /// operands, so there is nothing left to write down.
    pub const RealAddOp = Value("real_add", 2);
    pub const RealMulOp = Value("real_mul", 2);
    pub const RealSubOp = Value("real_sub", 2);
    pub const RealDivOp = Value("real_div", 2);
    pub const RealNegOp = Value("real_neg", 1);
    pub const RealLtOp = Value("real_lt", 2);
    pub const NnrealAddOp = Value("nnreal_add", 2);
    pub const NnrealMulOp = Value("nnreal_mul", 2);
    /// The clamp at zero, from a real to a nonnegative real.
    pub const ToNnrealOp: type = Value("to_nnreal", 1);
    /// The inclusion of nonnegative reals, which keeps the value.
    pub const NnrealToRealOp: type = Value("nnreal_to_real", 1);
    /// The inclusion of positive reals, which keeps the value.
    pub const PositiveToRealOp: type = Value("positive_to_real", 1);
    /// A positive real read as a nonnegative one, which keeps the value.
    pub const PositiveToNnrealOp: type = Value("positive_to_nnreal", 1);
    /// The positive guard: `inr x` at a positive real `x` and `inl ()` at any
    /// other, NaN included.
    pub const ToPositiveOp: type = Value("to_positive", 1);

    pub const TensorIndexOp = Value("tensor_index", 2);
    pub const RetOp = Value("ret", 1);
    pub const UniformOp = Value("uniform", 0);
    /// Fusion of the checked categorical library call over one uniform draw.
    /// A lane drawn from a vector of nonnegative weights: lane `k` with
    /// probability `w_k / W` at a positive total `W`, and every lane alike at
    /// `W = 0`. `conversion.zig` states the native search and its rounding.
    pub const CategoricalOp = struct {
        op: *ir.Operation,

        /// Absence preserves the ordinary zero-total rule. True requests a
        /// per-call numerical refusal; the attribute is optional, never defaulted.
        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "categorical",
            .operands = 1,
            .results = .{"result"},
            .attrs = &[_]ir.dialects.AttributeSpec{.{ .name = "positive", .storage = .bool }},
        });
        pub const operation_name = leaf.operation_name;
    };

    /// A value-producing operation carrying regions. A binder of lambda-Ch is
    /// a region with one block argument, and a case analysis is two such
    /// regions, so the count varies, and only the loop carries an attribute.
    fn Nested(
        comptime mnemonic: []const u8,
        comptime operands: comptime_int,
        comptime regions: comptime_int,
        comptime attrs: []const ir.dialects.AttributeSpec,
    ) type {
        return struct {
            op: *ir.Operation,

            pub const leaf = op_templates.explicit(@This(), .{
                .mnemonic = mnemonic,
                .operands = operands,
                .results = .{"result"},
                .regions = regions,
                .required_attrs = attrs,
            });
            pub const operation_name = leaf.operation_name;
        };
    }

    pub const ValueCaseOp = Nested("value_case", 1, 2, &.{});
    pub const CaseOp = Nested("case", 1, 2, &.{});
    pub const LamOp = Nested("lam", 0, 1, &.{});
    pub const TabulateOp = Nested("tabulate", 0, 1, &.{});
    pub const VmapOp = Nested("vmap", 1, 1, &.{});
    pub const ProgramOp = Nested("program", 0, 1, &.{});

    /// The guarded loop: its one region is the attempt, run at most `bound`
    /// times, and its result has the loop's source type. The Lean semantics
    /// reads it as the accepted part of `bound` attempts. Native conversion
    /// carries it anywhere but inside another loop's attempt, and the
    /// program's first result is the tag that every loop accepted.
    pub const LoopOp: type = Nested("loop", 0, 1, bound_attrs);

    /// The forward fold: from the start, its one region runs on the pair of
    /// each element of the list, first to last, and the state the last run
    /// answered, and the result is the state after the last element.
    pub const ListIterateOp: type = Nested("list_iterate", 2, 1, &.{});

    /// The terminator the writer appends to every region, carrying the value
    /// that region produces. It is not lambda-Ch's `ret`: `ret` is a grade
    /// boundary and `yield` is control flow.
    pub const YieldOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitTerminator(@This(), .{
            .mnemonic = "yield",
            .operands = 1,
        });
        pub const operation_name = leaf.operation_name;
    };
};

/// Give a real literal its value, as the writer carries it: the double's bits in
/// a 64-bit float attribute named `value`.
pub fn setReal(op: *ir.Operation, value: f64) !void {
    try op.setAttr("value", try op.getContext().getF64Attr(value));
}

/// Load the dialect into a context.
pub fn load(ctx: *ir.Context) anyerror!void {
    try ir.dialects.loadDialectSpec(ctx, ChurchDialect.spec);
}

/// The package extension RePPL publishes. Nothing church-shaped lives in
/// `lib/compiler/choir`; this is how a dialect defined outside it joins a context.
pub const package_extension = choir.extensions.PackageExtension{
    .name = "reppl-church-dialect",
    .dialects = &.{.{ .name = ChurchDialect.name, .load = load }},
};

/// Register the dialect in `ctx`, so that its reader resolves `church.ty`.
pub fn register(ctx: *ir.Context) anyerror!void {
    try package_extension.registerContext(ctx);
}
