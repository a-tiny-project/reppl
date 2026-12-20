const std = @import("std");
const gpu_abi = @import("gpu_abi");
const ir = @import("choir").ir;
const semantics = @import("semantics.zig");
const tensor = @import("tensor_type.zig");
const dialect = @import("dialect.zig");
const AccyDialect = dialect.AccyDialect;
const tensorTypeView = tensor.tensorTypeView;
const tensorDType = tensor.tensorDType;
const TensorTypeView = tensor.TensorTypeView;
const ShapeIndex = tensor.ShapeIndex;

pub const AccyChoirVerifyError = tensor.DecodeError || error{
    UnknownAccyOperation,
    MissingAttribute,
    AttributeKindMismatch,
    ResultTypeMismatch,
    UnsupportedDType,
    ConstantPayloadLengthMismatch,
    InvalidKernelContract,
};

pub fn verifyAccyChoirOp(op_ptr: *const anyopaque) anyerror!void {
    const op: *ir.Operation = @ptrCast(@alignCast(@constCast(op_ptr)));
    const kind = dialect.accyKindFromChoirName(op.name.name) orelse
        return AccyChoirVerifyError.UnknownAccyOperation;

    if (kind == .einsum) return verifyEinsum(op);
    const spec = semantics.info(kind);
    if (spec.pointwise) |rule| return verifyPointwise(op, rule, spec.supported_dtypes);
    return verifyShape(op, kind);
}

const TensorReader = struct {
    previous: ?ir.Type = null,
    view: TensorTypeView = undefined,
    cells: u64 = undefined,

    fn read(self: *TensorReader, typ: ir.Type) !TensorTypeView {
        if (self.previous) |last| {
            if (typ.isDialectType() and typ.eql(last)) return self.view;
        }
        const view = try tensorTypeView(typ);
        self.cells = try view.elementCount();
        self.previous = typ;
        self.view = view;
        return view;
    }
};

const Signature = struct {
    op: *ir.Operation,
    inputs: [3]TensorTypeView = undefined,
    result: TensorTypeView = undefined,
    first_cells: u64 = undefined,
    result_cells: u64 = undefined,

    fn read(op: *ir.Operation) !Signature {
        var reader: TensorReader = .{};
        var sig: Signature = .{ .op = op };
        for (op.getOperandValues(), 0..) |operand, i| {
            const view = try reader.read(operand.type);
            if (i < sig.inputs.len) sig.inputs[i] = view;
            if (i == 0) sig.first_cells = reader.cells;
        }
        for (op.getResultTypes()) |typ| {
            sig.result = try reader.read(typ);
            sig.result_cells = reader.cells;
        }
        return sig;
    }

    fn single(self: *const Signature) !TensorTypeView {
        if (self.op.getNumResults() != 1) return AccyChoirVerifyError.ResultTypeMismatch;
        return self.result;
    }

    fn expect(self: *const Signature, expected: TensorTypeView) !void {
        if (!expected.eql(try self.single())) return AccyChoirVerifyError.ResultTypeMismatch;
    }
};

fn pointwiseAttribute(op: *ir.Operation, rule: semantics.Pointwise.Form) !?semantics.Attribute {
    switch (rule) {
        .compare => {
            const payload = try requireDialectPayload(op, "compare_direction", AccyDialect.CompareOp.dialectAttrName("compare_direction"));
            return .{ .compare_direction = try parseEnumTag(semantics.CompareDirection, payload) };
        },
        .activation => {
            const payload = try requireDialectPayload(op, "activation_kind", AccyDialect.ActivationOp.activation_kind_attr_name);
            return .{ .activation_kind = try parseEnumTag(semantics.ActivationKind, payload) };
        },
        .bitcast, .convert => {
            const payload = if (rule == .bitcast)
                try requireDialectPayload(op, "bitcast_to", AccyDialect.BitcastOp.dialectAttrName("bitcast_to"))
            else
                try requireDialectPayload(op, "convert_to", AccyDialect.ConvertOp.dialectAttrName("convert_to"));
            return .{ .dtype = gpu_abi.DType.fromName(payload) orelse return AccyChoirVerifyError.UnknownAccyDType };
        },
        else => return null,
    }
}

noinline fn verifyPointwise(op: *ir.Operation, rule: semantics.Pointwise, supported: semantics.SupportedDTypes) !void {
    const sig = try Signature.read(op);
    const attr = try pointwiseAttribute(op, rule.form);
    const count = op.getNumOperands();
    if (count > sig.inputs.len) {
        const strict = rule.required;
        if (strict != .any) {
            for (op.getOperandValues()) |operand| {
                if (!strict.allows(try tensorDType(operand.type))) return error.DTypeMismatch;
            }
        }
        return error.ArityMismatch;
    }
    const operands = sig.inputs[0..count];
    const expected = try rule.result(TensorTypeView, operands, if (attr) |value| &.{value} else &.{});
    if (rule.form == .convert) _ = try semantics.bytesForElements(expected.dtype, sig.first_cells);
    for (operands) |operand| {
        if (!supported.allows(operand.dtype)) return AccyChoirVerifyError.UnsupportedDType;
    }
    return sig.expect(expected);
}

noinline fn verifyEinsum(op: *ir.Operation) !void {
    const equation = requireDialectPayload(op, "equation", AccyDialect.EinsumOp.equation_attr_name);
    var shape: semantics.EinsumShape = undefined;
    shape.begin(equation catch "", op.getNumOperands());
    var dims: semantics.EinsumShape.Dimensions = undefined;
    var previous: ?ir.Type = null;
    var input: semantics.Type = undefined;
    for (op.getOperandValues()) |operand| {
        const typ = operand.type;
        if (previous == null or !typ.isDialectType() or !typ.eql(previous.?)) {
            const view = try tensorTypeView(typ);
            input = try view.decodeBounded(&dims) orelse {
                previous = null;
                shape.input(view.dtype, null);
                continue;
            };
            previous = typ;
        }
        shape.input(input.dtype, input.dims);
    }
    var result: ?semantics.Type = null;
    for (op.getResultTypes()) |typ| {
        result = try (try tensorTypeView(typ)).decodeBounded(&dims);
    }
    _ = try equation;

    var buffer: semantics.EinsumShape.Dimensions = undefined;
    const expected = try shape.result(&buffer);
    _ = try semantics.storageBytes(expected);
    if (!semantics.info(.einsum).supported_dtypes.allows(expected.dtype)) {
        return AccyChoirVerifyError.UnsupportedDType;
    }
    if (op.getNumResults() != 1 or result == null or !expected.eql(result.?)) {
        return AccyChoirVerifyError.ResultTypeMismatch;
    }
}

const Projection = struct {
    dtype: gpu_abi.DType,
    remaining: TensorTypeView,
    agrees: bool,
    cells: semantics.ElementCount = .{},

    fn init(sig: *const Signature, dtype: gpu_abi.DType) Projection {
        return .{
            .dtype = dtype,
            .remaining = if (sig.op.getNumResults() == 1) sig.result else .{ .dtype = dtype, .dimensions = "" },
            .agrees = sig.op.getNumResults() == 1 and sig.result.dtype == dtype,
        };
    }

    fn emit(self: *Projection, extent: i64) !void {
        try self.cells.include(extent);
        if (self.agrees) self.agrees = self.remaining.take() == extent;
    }

    fn append(self: *Projection, input: TensorTypeView) !void {
        var dims = input;
        while (dims.take()) |extent| try self.emit(extent);
    }

    fn freeAxes(self: *Projection, input: TensorTypeView, excluded: semantics.Excluded) !void {
        var dims = input;
        var index: usize = 0;
        while (dims.take()) |extent| : (index += 1) {
            if (!excluded.contains(index)) try self.emit(extent);
        }
    }

    fn map(self: *Projection, input: TensorTypeView, lists: [3][]align(1) const i64, comptime transform: anytype) !void {
        try semantics.checkAxisLengths(input.rank(), &lists);
        var dims = input;
        for (lists[0], lists[1], lists[2]) |a, b, c| {
            try self.emit(try transform(dims.take().?, a, b, c));
        }
    }

    fn finish(self: Projection) !void {
        return self.finishSupported(true);
    }

    fn finishSupported(self: Projection, supported: bool) !void {
        _ = try semantics.bytesForElements(self.dtype, try self.cells.finish());
        if (!supported) return AccyChoirVerifyError.UnsupportedDType;
        if (!self.agrees or !self.remaining.scalar()) return AccyChoirVerifyError.ResultTypeMismatch;
    }
};

fn packedList(op: *ir.Operation, comptime Op: type, comptime name: []const u8) ![]align(1) const i64 {
    const payload = try requireDialectPayload(op, name, Op.dialectAttrName(name));
    if (payload.len % @sizeOf(i64) != 0) return AccyChoirVerifyError.AttributeKindMismatch;
    return std.mem.bytesAsSlice(i64, payload);
}

noinline fn verifyTranspose(sig: *const Signature) !void {
    const op = sig.op;
    const axes = try packedList(op, AccyDialect.TransposeOp, "permutation");
    if (op.getNumOperands() != 1) return error.ArityMismatch;
    const index = ShapeIndex.init(sig.inputs[0]);
    try semantics.checkPermutation(index.rank(), axes);
    var out = Projection.init(sig, index.dtype);
    for (axes) |axis| try out.emit(index.extent(@intCast(axis)));
    return out.finish();
}

noinline fn verifyDotGeneral(sig: *const Signature) !void {
    const op = sig.op;
    const Op = AccyDialect.DotGeneralOp;
    const result = try sig.single();
    const groups: semantics.DotGeneralGroups = .{
        .lhs_batch = try packedList(op, Op, "lhs_batch"),
        .rhs_batch = try packedList(op, Op, "rhs_batch"),
        .lhs_contract = try packedList(op, Op, "lhs_contract"),
        .rhs_contract = try packedList(op, Op, "rhs_contract"),
    };
    if (op.getNumOperands() != 2) return error.ArityMismatch;
    const lhs = ShapeIndex.init(sig.inputs[0]);
    const rhs = ShapeIndex.init(sig.inputs[1]);
    _ = try semantics.checkDotGeneral(&lhs, &rhs, groups, result.dtype);
    var out = Projection.init(sig, result.dtype);
    for (groups.lhs_batch) |axis| try out.emit(lhs.extent(@intCast(axis)));
    try out.freeAxes(sig.inputs[0], semantics.Excluded.init(&.{ groups.lhs_batch, groups.lhs_contract }));
    try out.freeAxes(sig.inputs[1], semantics.Excluded.init(&.{ groups.rhs_batch, groups.rhs_contract }));
    return out.finishSupported(semantics.info(.dot_general).supported_dtypes.allows(lhs.dtype));
}

fn verifyIndexing(sig: *const Signature, scatter: bool) !void {
    const op = sig.op;
    const axis = try requireIntegerAttr(op, "axis");
    const batch = try requireIntegerAttr(op, "batch_dims");
    const inputs = op.getOperandValues();
    const valid_arity = if (scatter) inputs.len == 3 or inputs.len == 4 else inputs.len == 2;
    if (!valid_arity) return error.ArityMismatch;
    const options = try semantics.Indexing.init(axis, batch);
    const data = sig.inputs[0];
    if (scatter and sig.inputs[2].dtype != data.dtype) return error.DTypeMismatch;
    const read = try options.read(data, sig.inputs[1]);
    var out = Projection.init(sig, data.dtype);
    if (scatter) {
        if (sig.inputs[2].rank() != read.rank) return error.RankMismatch;
        out.remaining = sig.inputs[2];
        out.agrees = true;
    }
    for (read.segments) |part| {
        var src = sig.inputs[part.input];
        for (0..part.start) |_| _ = src.take().?;
        for (part.start..part.end) |_| try out.emit(src.take().?);
    }
    if (!scatter) return out.finish();
    if (!out.agrees or !out.remaining.scalar()) return error.ShapeMismatch;
    if (inputs.len == 4) {
        var winner = try tensorTypeView(inputs[3].type);
        if (winner.dtype != .u32) return error.DTypeMismatch;
        if (winner.rank() != 1) return error.RankMismatch;
        var prefix = data;
        var rows: semantics.ElementCount = .{};
        for (0..read.prefix()) |_| try rows.include(prefix.take().?);
        if (winner.take().? != try rows.finish()) return error.ShapeMismatch;
    }
    try sig.expect(data);
}

fn verifyKernelCall(op: *ir.Operation) !void {
    const Op = AccyDialect.KernelCallOp;
    const Contract = semantics.KernelCallContract;
    const version = std.math.cast(u32, try requireIntegerAttr(op, "version")) orelse
        return AccyChoirVerifyError.AttributeKindMismatch;
    const target = try requireDialectPayload(op, "target", Op.target_attr_name);
    _ = try requireBoolAttr(op, "has_side_effects");
    const inputs = op.getOperandValues();
    const results = op.getResultTypes();
    const effects = try requireDialectPayload(op, "operand_effects", Op.operand_effects_attr_name);
    if (effects.len != inputs.len) return error.InvalidKernelContract;
    for (effects) |byte| {
        _ = semantics.KernelOperandEffect.fromByte(byte) orelse return error.InvalidKernelContract;
    }
    const aliases = try packedList(op, Op, "result_aliases");
    try Contract.check(target, version, inputs.len, effects.len, results.len, aliases);
    for (results, aliases) |result, value| {
        const index = try Contract.alias(value) orelse continue;
        const effect = semantics.KernelOperandEffect.fromByte(effects[index]).?;
        try Contract.checkAlias(effect, try tensorTypeView(inputs[index].type), try tensorTypeView(result));
    }
}

noinline fn verifyShape(op: *ir.Operation, kind: semantics.OpKind) !void {
    const sig = try Signature.read(op);
    const inputs = op.getOperandValues();
    switch (kind) {
        .kernel_call => return verifyKernelCall(op),
        .parameter => return AccyChoirVerifyError.UnknownAccyOperation,
        .gather, .scatter, .scatter_add => return verifyIndexing(&sig, kind != .gather),
        .reduce => {
            const Op = AccyDialect.ReduceOp;
            const reducer = try requireDialectPayload(op, "reducer_kind", Op.dialectAttrName("reducer_kind"));
            _ = try parseEnumTag(semantics.ReducerKind, reducer);
            const axes = try packedList(op, Op, "dimensions");
            if (inputs.len != 2) return error.ArityMismatch;
            const source = sig.inputs[0];
            try semantics.checkScalar(source, sig.inputs[1]);
            try semantics.checkAxes(source.rank(), &.{axes});
            var out = Projection.init(&sig, source.dtype);
            try out.freeAxes(source, semantics.Excluded.init(&.{axes}));
            return out.finish();
        },
        .dot_general => return verifyDotGeneral(&sig),
        .transpose => return verifyTranspose(&sig),
        .slice => {
            const Op = AccyDialect.SliceOp;
            const starts = try packedList(op, Op, "starts");
            const limits = try packedList(op, Op, "limits");
            const strides = try packedList(op, Op, "strides");
            if (inputs.len != 1) return error.ArityMismatch;
            var out = Projection.init(&sig, sig.inputs[0].dtype);
            try out.map(sig.inputs[0], .{ starts, limits, strides }, semantics.sliceExtent);
            return out.finish();
        },
        .pad => {
            const Op = AccyDialect.PadOp;
            const low = try packedList(op, Op, "edge_low");
            const high = try packedList(op, Op, "edge_high");
            const interior = try packedList(op, Op, "interior");
            if (inputs.len != 2) return error.ArityMismatch;
            try semantics.checkScalar(sig.inputs[0], sig.inputs[1]);
            var out = Projection.init(&sig, sig.inputs[0].dtype);
            try out.map(sig.inputs[0], .{ low, high, interior }, semantics.paddedExtent);
            return out.finish();
        },
        .constant => {
            const result = try sig.single();
            const bytes = try requireDialectPayload(op, "payload", AccyDialect.ConstantOp.payload_attr_name);
            if (inputs.len != 0) return error.ArityMismatch;
            const length = try semantics.bytesForElements(result.dtype, sig.result_cells);
            if (length != bytes.len) return AccyChoirVerifyError.ConstantPayloadLengthMismatch;
        },
        .iota => {
            const result = try sig.single();
            const axis = try requireIntegerAttr(op, "iota_dimension");
            if (inputs.len != 0) return error.ArityMismatch;
            try semantics.checkAxes(result.rank(), &.{&.{axis}});
        },
        .scratch => {
            const words = try requireIntegerAttr(op, "words");
            const result = try sig.single();
            try semantics.checkScratch(inputs.len, words, result.dtype);
            var out = Projection.init(&sig, result.dtype);
            try out.emit(words);
            return out.finish();
        },
        .cumsum => {
            const axis = try requireIntegerAttr(op, "axis");
            if (inputs.len > sig.inputs.len) return error.ArityMismatch;
            const operands = sig.inputs[0..inputs.len];
            const expected = try semantics.cumsum(TensorTypeView, operands, axis);
            const supported = semantics.info(.cumsum).supported_dtypes;
            for (operands) |operand| {
                if (!supported.allows(operand.dtype)) return AccyChoirVerifyError.UnsupportedDType;
            }
            return sig.expect(expected);
        },
        .concatenate => {
            const axis = try requireIntegerAttr(op, "dimension");
            if (inputs.len == 0) return error.ArityMismatch;
            const first = sig.inputs[0];
            var concat = try semantics.Concatenation.init(first, axis);
            for (inputs[1..]) |operand| try concat.include(first, try tensorTypeView(operand.type));
            var out = Projection.init(&sig, first.dtype);
            var dims = first;
            for (0..concat.rank) |i| {
                const d = dims.take().?;
                try out.emit(if (i == concat.axis) concat.extent else d);
            }
            return out.finish();
        },
        .broadcast => {
            const sizes = try packedList(op, AccyDialect.BroadcastOp, "sizes");
            if (inputs.len != 1) return error.ArityMismatch;
            const source = sig.inputs[0];
            var out = Projection.init(&sig, source.dtype);
            for (sizes) |extent| try out.emit(extent);
            try out.append(source);
            return out.finish();
        },
        .broadcast_in_dim => {
            const axes = try packedList(op, AccyDialect.BroadcastInDimOp, "broadcast_dims");
            const shape = try packedList(op, AccyDialect.BroadcastInDimOp, "result_shape");
            if (inputs.len != 1) return error.ArityMismatch;
            const source = sig.inputs[0];
            try semantics.checkBroadcastInDim(source, axes, shape);
            var out = Projection.init(&sig, source.dtype);
            for (shape) |extent| try out.emit(extent);
            return out.finish();
        },
        .reshape => {
            const shape = try packedList(op, AccyDialect.ReshapeOp, "new_shape");
            if (inputs.len != 1) return error.ArityMismatch;
            var out = Projection.init(&sig, sig.inputs[0].dtype);
            for (shape) |extent| try out.emit(extent);
            if (sig.first_cells != try out.cells.finish()) return error.ElementCountMismatch;
            return out.finish();
        },
        .stack => {
            if (inputs.len == 0) return error.ArityMismatch;
            const first = sig.inputs[0];
            for (inputs) |operand| try semantics.checkStackInput(first, try tensorTypeView(operand.type));
            const height = std.math.cast(i64, inputs.len) orelse return error.DimensionOverflow;
            const cells = std.math.mul(u64, inputs.len, sig.first_cells) catch
                return error.ElementCountOverflow;
            _ = try semantics.bytesForElements(.u64, cells);
            const result = try sig.single();
            const top = result.leading() orelse return AccyChoirVerifyError.ResultTypeMismatch;
            if (result.dtype != .u64 or top.extent != height or !first.sameShape(top.row)) {
                return AccyChoirVerifyError.ResultTypeMismatch;
            }
        },
        .unstack => {
            const result = try sig.single();
            const index = try requireIntegerAttr(op, "index");
            if (inputs.len != 1) return error.ArityMismatch;
            try sig.expect(try semantics.unstack(sig.inputs[0], index, result.dtype));
        },
        .iterate => return verifyIterate(op),
        .iterate_yield => {
            if (inputs.len < 2) return error.ArityMismatch;
            const predicate = sig.inputs[0];
            if (predicate.dtype != .i1) return error.DTypeMismatch;
            if (!predicate.scalar()) {
                for (inputs[1..]) |operand| {
                    if (!predicate.prefixOf(try tensorTypeView(operand.type))) return error.ShapeMismatch;
                }
            }
            if (op.getNumResults() != 0) return AccyChoirVerifyError.ResultTypeMismatch;
        },
        .@"return" => if (op.getNumResults() != 0) return AccyChoirVerifyError.ResultTypeMismatch,
        .einsum => unreachable,
        inline else => |other| {
            comptime std.debug.assert(semantics.info(other).pointwise != null);
            unreachable;
        },
    }
}

fn verifyIterate(op: *ir.Operation) !void {
    const iterate = AccyDialect.IterateOp{ .op = op };
    const template = AccyDialect.IterateOp.template;
    const operands = op.getOperandValues();
    const results = op.getResultTypes();
    const output_count = template.getI64Attr(iterate, "rows_out") orelse 0;
    const rows_out = std.math.cast(usize, output_count) orelse return error.ArityMismatch;
    if (rows_out > results.len) return AccyChoirVerifyError.ResultTypeMismatch;
    const max_iters = try requireIntegerAttr(op, "max_iters");
    const consts_in = std.math.cast(usize, template.getI64Attr(iterate, "consts_in") orelse 0) orelse
        return AccyChoirVerifyError.InvalidKernelContract;
    if (consts_in > operands.len) return AccyChoirVerifyError.InvalidKernelContract;
    if (max_iters < 0) return error.InvalidDimension;
    const inputs = operands[consts_in..];
    const layout = try semantics.Iteration.split(
        inputs.len,
        template.getI64Attr(iterate, "rows_in") orelse 0,
        output_count,
    );
    for (inputs[layout.carries..]) |operand| {
        const row = try semantics.Iteration.row(try tensorTypeView(operand.type), max_iters);
        _ = try row.elementCount();
    }
    for (results[results.len - rows_out ..]) |stacked| {
        const row = try semantics.Iteration.row(try tensorTypeView(stacked), max_iters);
        _ = try row.elementCount();
    }
    if (results.len != layout.results) return AccyChoirVerifyError.ResultTypeMismatch;
    for (inputs[0..layout.carries], results[0..layout.carries]) |input, result| {
        if (input.type.eql(result)) continue;
        const expected = try tensorTypeView(input.type);
        if (!expected.eql(try tensorTypeView(result))) return AccyChoirVerifyError.ResultTypeMismatch;
    }
    try verifyIterateRegion(iterate, consts_in, layout);
}

fn verifyIterateRegion(iterate: AccyDialect.IterateOp, consts_in: usize, layout: semantics.Iteration) anyerror!void {
    const op = iterate.op;
    if (op.regions.items.len != 1) return AccyChoirVerifyError.InvalidKernelContract;
    const carry_count = layout.carries;
    const rows_out = layout.results - carry_count;
    const block = iterate.bodyBlock() orelse return AccyChoirVerifyError.InvalidKernelContract;
    if (block.arguments.items.len != op.getNumOperands()) {
        return AccyChoirVerifyError.InvalidKernelContract;
    }
    const operands = op.getOperandValues();
    const arguments = block.arguments.items;
    const prefix = consts_in + carry_count;
    for (arguments[0..prefix], operands[0..prefix]) |arg, operand| {
        if (!arg.type.eql(operand.type)) return AccyChoirVerifyError.ResultTypeMismatch;
    }
    for (arguments[prefix..], operands[prefix..]) |arg, operand| {
        try verifyStackedRow(operand.type, arg.type);
    }
    const terminator_any = block.operations.tail orelse
        return AccyChoirVerifyError.InvalidKernelContract;
    const terminator: *ir.Operation = @ptrCast(@alignCast(terminator_any));
    if (!std.mem.eql(u8, terminator.name.name, AccyDialect.IterateYieldOp.operation_name)) {
        return AccyChoirVerifyError.InvalidKernelContract;
    }
    if (terminator.getNumOperands() != 1 + carry_count + rows_out) {
        return AccyChoirVerifyError.InvalidKernelContract;
    }
    const yields = terminator.getOperandValues();
    for (yields[1..][0..carry_count], operands[consts_in..][0..carry_count]) |yielded, operand| {
        if (!yielded.type.eql(operand.type)) return AccyChoirVerifyError.ResultTypeMismatch;
    }
    for (yields[1 + carry_count ..], op.getResultTypes()[carry_count..]) |yielded, stacked| {
        try verifyStackedRow(stacked, yielded.type);
    }
    if (rows_out > 0 and iterate.getMaxIters() != 0 and !isTrueSplat(yields[0])) {
        return AccyChoirVerifyError.InvalidKernelContract;
    }
    if (iterate.isHost()) {
        if (rows_out > 0) return AccyChoirVerifyError.InvalidKernelContract;
        const predicate = try tensorTypeView(yields[0].type);
        _ = try predicate.elementCount();
        if (!predicate.scalar() or predicate.dtype != .i1) {
            return AccyChoirVerifyError.InvalidKernelContract;
        }
    }
}

fn verifyStackedRow(stacked: ir.Type, row: ir.Type) !void {
    const expected = (try tensorTypeView(stacked)).leading() orelse return AccyChoirVerifyError.ResultTypeMismatch;
    const actual = try tensorTypeView(row);
    _ = try actual.elementCount();
    if (!expected.row.eql(actual)) return AccyChoirVerifyError.ResultTypeMismatch;
}

pub fn isTrueSplat(value: *ir.Value) bool {
    var current = value;
    var checkpoint = value;
    var period: usize = 1;
    var steps: usize = 0;
    const def_op: *ir.Operation = while (true) {
        const def_any = current.getDefiningOp() orelse return false;
        const op: *ir.Operation = @ptrCast(@alignCast(def_any));
        if (!std.mem.eql(u8, op.name.name, AccyDialect.BroadcastOp.operation_name) and
            !std.mem.eql(u8, op.name.name, AccyDialect.BroadcastInDimOp.operation_name)) break op;
        current = op.getOperand(0) orelse return false;
        if (current == checkpoint) return false;
        steps += 1;
        if (steps == period) {
            checkpoint = current;
            period *|= 2;
            steps = 0;
        }
    };
    if (!std.mem.eql(u8, def_op.name.name, AccyDialect.ConstantOp.operation_name)) return false;
    const constant = AccyDialect.ConstantOp{ .op = def_op };
    const payload = constant.getPayload() orelse return false;
    if (payload.len == 0) return false;
    for (payload) |byte| {
        if (byte != 1) return false;
    }
    return true;
}

fn requireDialectPayload(
    op: *const ir.Operation,
    attr_name: []const u8,
    dialect_attr_name: []const u8,
) AccyChoirVerifyError![]const u8 {
    const attr = op.getAttr(attr_name) orelse return AccyChoirVerifyError.MissingAttribute;
    if (!std.mem.eql(u8, attr.abstract.name, dialect_attr_name)) {
        return AccyChoirVerifyError.AttributeKindMismatch;
    }
    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse
        return AccyChoirVerifyError.AttributeKindMismatch;
    return dialect_attr.payload;
}

fn requireIntegerAttr(op: *const ir.Operation, attr_name: []const u8) AccyChoirVerifyError!i64 {
    const attr = op.getAttr(attr_name) orelse return AccyChoirVerifyError.MissingAttribute;
    if (!std.mem.eql(u8, attr.abstract.name, "builtin.integer")) {
        return AccyChoirVerifyError.AttributeKindMismatch;
    }
    const int_attr = attr.cast(ir.Attribute.IntegerAttr) orelse
        return AccyChoirVerifyError.AttributeKindMismatch;
    return int_attr.getValue();
}

fn requireBoolAttr(op: *const ir.Operation, attr_name: []const u8) AccyChoirVerifyError!bool {
    const attr = op.getAttr(attr_name) orelse return AccyChoirVerifyError.MissingAttribute;
    if (!std.mem.eql(u8, attr.abstract.name, "builtin.bool")) {
        return AccyChoirVerifyError.AttributeKindMismatch;
    }
    const bool_attr = attr.cast(ir.Attribute.BoolAttr) orelse
        return AccyChoirVerifyError.AttributeKindMismatch;
    return bool_attr.getValue();
}

fn parseEnumTag(comptime E: type, payload: []const u8) AccyChoirVerifyError!E {
    inline for (
        @typeInfo(E).@"enum".field_names,
        @typeInfo(E).@"enum".field_values,
    ) |field_name, field_name_value| {
        const field = .{ .name = field_name, .value = field_name_value };
        if (std.mem.eql(u8, payload, field.name)) return @fromBackingInt(@intCast(field.value));
    }
    return AccyChoirVerifyError.AttributeKindMismatch;
}
