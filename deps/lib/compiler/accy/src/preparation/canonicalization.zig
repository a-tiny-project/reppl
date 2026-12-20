const std = @import("std");
const alloc_fixed = @import("alloc_fixed");
const choir = @import("choir");
const accy_choir = @import("accy_choir");
const target_facts = @import("target.zig");
const dialect_mod = accy_choir.dialect;

const ir = choir.ir;
const rewrite = ir.rewrite;
const passes = choir.passes;
const work = passes.pass.work;
const AccyDialect = dialect_mod.AccyDialect;

pub const canonicalization_pass_name = "accy-choir-canonicalize";
pub const canonicalization_pass_description =
    "Canonicalize identity Accy Choir tensor operations";
const RewriteFn = *const fn (*ir.Operation, *rewrite.PatternRewriter) rewrite.PatternResult;

pub const CanonicalizationPatternEntry = struct {
    spec: rewrite.RewritePatternSpec,
    rewrite: RewriteFn,
};

pub const canonicalization_pattern_entries = [_]CanonicalizationPatternEntry{
    .{ .spec = .{
        .name = "accy-reshape-identity",
        .root_op_name = AccyDialect.ReshapeOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteReshape },
    .{ .spec = .{
        .name = "accy-bitcast-round-trip",
        .root_op_name = AccyDialect.BitcastOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteBitcastRoundTrip },
    .{ .spec = .{
        .name = "accy-select-equal-arms",
        .root_op_name = AccyDialect.SelectOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteSelectEqualArms },
    .{ .spec = .{
        .name = "accy-select-spread-scalar-predicate",
        .root_op_name = AccyDialect.SelectOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteSelectScalarPredicate },
    .{ .spec = .{
        .name = "accy-and-idempotence",
        .root_op_name = AccyDialect.AndOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteBooleanIdempotence },
    .{ .spec = .{
        .name = "accy-or-idempotence",
        .root_op_name = AccyDialect.OrOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteBooleanIdempotence },
    .{ .spec = .{
        .name = "accy-transpose-identity",
        .root_op_name = AccyDialect.TransposeOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteTranspose },
    .{ .spec = .{
        .name = "accy-broadcast-identity",
        .root_op_name = AccyDialect.BroadcastOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteBroadcast },
    .{ .spec = .{
        .name = "accy-broadcast-in-dim-identity",
        .root_op_name = AccyDialect.BroadcastInDimOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteBroadcastInDim },
    .{ .spec = .{
        .name = "accy-slice-identity",
        .root_op_name = AccyDialect.SliceOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteSlice },
    .{ .spec = .{
        .name = "accy-concatenate-single-input",
        .root_op_name = AccyDialect.ConcatenateOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteConcatenate },
    .{ .spec = .{
        .name = "accy-dot-canonical-layout",
        .root_op_name = AccyDialect.DotGeneralOp.operation_name,
        .products = .{ .operations = &.{
            AccyDialect.TransposeOp.operation_name,
            AccyDialect.ReshapeOp.operation_name,
            AccyDialect.DotGeneralOp.operation_name,
            AccyDialect.ConstantOp.operation_name,
            AccyDialect.BroadcastInDimOp.operation_name,
        } },
    }, .rewrite = rewriteDotGeneral },
    .{ .spec = .{
        .name = "accy-cumsum-attach-scratch",
        .root_op_name = AccyDialect.CumsumOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteCumsum },
    .{ .spec = .{
        .name = "accy-iterate-zero",
        .root_op_name = AccyDialect.IterateOp.operation_name,
        .products = .{ .operations = &.{AccyDialect.ConstantOp.operation_name} },
    }, .rewrite = rewriteZeroIterate },
    .{ .spec = .{
        .name = "accy-reduce-empty",
        .root_op_name = AccyDialect.ReduceOp.operation_name,
        .products = .{ .operations = &.{AccyDialect.BroadcastInDimOp.operation_name} },
    }, .rewrite = rewriteEmptyReduction },
    .{ .spec = .{
        .name = "accy-stop-gradient-identity",
        .root_op_name = AccyDialect.StopGradientOp.operation_name,
        .products = .none,
    }, .rewrite = rewriteStopGradient },
};

const greedy_config: passes.conversion.GreedyRewriteConfig = .{};

const AccyCanonicalizationPass = passes.canonicalization.CanonicalizationPass(.{
    .name = canonicalization_pass_name,
    .description = canonicalization_pass_description,
    .populate_patterns = populateCanonicalizationPatterns,
    .greedy_config = greedy_config,
});

pub fn canonicalizationPass() passes.Pass {
    var result = AccyCanonicalizationPass.init();
    result.work_contract = .{
        .identity = .{ .name = canonicalization_pass_name, .version = 5 },
        .estimate = canonicalizationWork,
    };
    return result;
}

pub const source_pass_name = "accy-source-canonicalize";
const SourceCanonicalizationPass = passes.canonicalization.CanonicalizationPass(.{
    .name = source_pass_name,
    .description = "Canonicalize immutable Accy source values",
    .populate_patterns = populateSourcePatterns,
    .greedy_config = greedy_config,
});

pub fn sourceCanonicalizationPass() passes.Pass {
    var result = SourceCanonicalizationPass.init();
    result.work_contract = .{
        .identity = .{ .name = source_pass_name, .version = 5 },
        .estimate = canonicalizationWork,
    };
    return result;
}

fn populateSourcePatterns(patterns: *rewrite.RewritePatternSet) !void {
    for (canonicalization_pattern_entries) |entry| {
        if (entry.rewrite == rewriteCumsum) continue;
        try patterns.add(rewrite.RewritePattern.init(entry.spec, entry.rewrite));
    }
}

const CanonicalizationWorkFacts = struct {
    type_key_bytes: u64 = 0,
    list_bytes: u64 = 0,
    broadcasts: u64 = 0,
    dots: u64 = 0,
    scans: u64 = 0,
    selects: u64 = 0,
    empty_results: u64 = 0,
    max_replacements: u64 = 0,

    fn visit(self: *CanonicalizationWorkFacts, op: *ir.Operation) !ir.WalkResult {
        const namespace = op.name.getDialectNamespace();
        if (!std.mem.eql(u8, namespace, "accy") and !std.mem.eql(u8, namespace, "func") and
            !std.mem.eql(u8, namespace, "builtin")) return error.UnsupportedDialect;
        if (op.hasInterface(ir.interfaces.FoldOpInterface)) return error.MissingWorkContract;
        const name = op.name.name;
        if (std.mem.eql(u8, name, AccyDialect.BroadcastOp.operation_name) or
            std.mem.eql(u8, name, AccyDialect.BroadcastInDimOp.operation_name) or
            std.mem.eql(u8, name, AccyDialect.ReduceOp.operation_name))
        {
            self.broadcasts = try work.add(self.broadcasts, 1);
        }
        if (std.mem.eql(u8, name, AccyDialect.SelectOp.operation_name)) {
            self.selects = try work.add(self.selects, 1);
        }
        if (std.mem.eql(u8, name, AccyDialect.DotGeneralOp.operation_name)) {
            self.dots = try work.add(self.dots, 1);
        }
        if (std.mem.eql(u8, name, AccyDialect.CumsumOp.operation_name)) {
            self.scans = try work.add(self.scans, 1);
        }
        if (std.mem.eql(u8, name, AccyDialect.IterateOp.operation_name)) {
            const iterate = AccyDialect.IterateOp{ .op = op };
            if (iterate.getMaxIters() == 0) {
                self.empty_results = try work.add(self.empty_results, iterate.rowsOut());
                self.max_replacements = @max(self.max_replacements, op.getNumResults());
            }
        }
        for (op.results.items) |*value| self.typeKey(value.type);
        for (op.getOperandValues()) |value| self.typeKey(value.type);
        var attributes = op.getAttrs();
        while (attributes.next()) |entry| {
            if (entry.value.cast(ir.Attribute.DialectAttr)) |attr| {
                self.list_bytes = @max(self.list_bytes, attr.payload.len);
            }
        }
        return .advance;
    }

    fn typeKey(self: *CanonicalizationWorkFacts, typ: ir.Type) void {
        if (typ.getDialectParamKey()) |key| {
            self.type_key_bytes = @max(self.type_key_bytes, key.len);
        }
    }
};

fn canonicalizationWork(input: work.Input) !work.Bounds {
    const counts = try work.Census.inspect(input.operation);
    var facts: CanonicalizationWorkFacts = .{};
    _ = try input.operation.walk(.{ .order = .pre_order }, &facts, CanonicalizationWorkFacts.visit);
    const patterns = try canonicalizationPatternStorage(input.operation.context);
    const broadcasts = try work.multiply(facts.broadcasts, try work.add(facts.broadcasts, 1));
    const dot_and_scan = try work.add(
        try work.multiply(6, facts.dots),
        try work.multiply(2, facts.scans),
    );
    const generated = try work.add(
        try work.add(facts.empty_results, facts.selects),
        try work.add(broadcasts, dot_and_scan),
    );
    const traversed = try work.add(counts.operations, try work.multiply(2, generated));
    const attempts = try work.multiply(greedy_config.max_iterations, traversed);
    const dimensions = try work.multiply(try work.add(facts.type_key_bytes, 128), @sizeOf(i64));
    const scratch = try work.multiply(12, try work.add(
        try work.add(dimensions, facts.list_bytes),
        try work.add(@alignOf(i64), try work.multiply(facts.max_replacements, @sizeOf(*ir.Value))),
    ));
    const queues = try work.multiply(2, try work.arrayListGrowth(*ir.Operation, traversed));
    const iterations = try work.multiply(greedy_config.max_iterations, queues);
    const workspace = try work.add(patterns.bytes, try work.add(
        iterations,
        try work.multiply(attempts, scratch),
    ));
    const units = try work.add(try work.add(counts.atoms, counts.input_bytes), generated);
    const scans = try work.multiply(
        try work.add(patterns.patterns, 64),
        try work.multiply(attempts, try work.add(units, 1)),
    );
    return .{
        .work = .{
            .input_bytes = try work.add(counts.input_bytes, patterns.name_bytes),
            .output_bytes = input.operation.context.capacity.storage_bytes,
            .structural_visits = try work.add(scans, patterns.visits),
            .rewrite_attempts = try work.multiply(attempts, canonicalization_pattern_entries.len),
            .allocation_capacity = workspace,
        },
        .workspace = workspace,
    };
}

fn canonicalizationPatternStorage(
    context: *ir.Context,
) !passes.canonicalization.PatternPopulationBounds {
    const Interface = rewrite.DialectCanonicalizationInterface;
    const known = choir.dialects.arith.canonicalization_patterns[0..];
    var interfaces = context.dialect_registry.interfaces.iterator();
    while (interfaces.next()) |entry| {
        for (entry.value_ptr.items) |interface| {
            if (interface.id != Interface.id) continue;
            const patterns = Interface.fromOpaque(interface.vtable).patterns;
            if (patterns.len != 0 and (patterns.len != known.len or patterns.ptr != known.ptr)) {
                return error.MissingWorkContract;
            }
        }
    }
    const extra = comptime blk: {
        var specs: [canonicalization_pattern_entries.len]rewrite.RewritePatternSpec = undefined;
        for (canonicalization_pattern_entries, 0..) |entry, index| specs[index] = entry.spec;
        break :blk specs;
    };
    return passes.canonicalization.patternPopulationBounds(context, &extra);
}

pub const CanonicalizationResult = union(enum) {
    modified: usize,
    failure: passes.PipelineFailure,
};

pub fn canonicalizeModule(
    allocator: std.mem.Allocator,
    choir_module: *ir.Operation,
    ctx: *ir.Context,
) !CanonicalizationResult {
    var pm = passes.PassManager.init(allocator);
    defer pm.deinit();
    pm.enableVerifier();
    try pm.addPass(canonicalizationPass());
    return switch (pm.run(choir_module, ctx)) {
        .success => .{ .modified = pm.stats.passes_modified },
        .failure => |failure| .{ .failure = failure },
    };
}

pub fn populateCanonicalizationPatterns(patterns: *rewrite.RewritePatternSet) !void {
    for (canonicalization_pattern_entries) |entry| {
        try patterns.add(rewrite.RewritePattern.init(entry.spec, entry.rewrite));
    }
}

fn rewriteResult(result: anyerror!bool) rewrite.PatternResult {
    return if (result catch return .failure) .success else .failure;
}

fn rewriteStopGradient(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    const input = op.getOperand(0) orelse return .failure;
    rewriter.replaceOpWithValue(op, input) catch return .failure;
    return .success;
}

fn rewriteReshape(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeReshape(rewriter.allocator, op, rewriter));
}

fn rewriteTranspose(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeTranspose(rewriter.allocator, op, rewriter));
}

fn rewriteBroadcast(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeBroadcast(rewriter.allocator, op, rewriter));
}

fn rewriteBroadcastInDim(
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) rewrite.PatternResult {
    return rewriteResult(canonicalizeBroadcastInDim(rewriter.allocator, op, rewriter));
}

fn rewriteSlice(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeSlice(rewriter.allocator, op, rewriter));
}

fn rewriteZeroIterate(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeZeroIterate(op, rewriter));
}

fn rewriteEmptyReduction(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeEmptyReduction(op, rewriter));
}

fn canonicalizeEmptyReduction(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    if (op.getNumOperands() != 2 or op.getNumResults() != 1) return false;
    const input = op.getOperand(0).?;
    const init = op.getOperand(1).?;
    const result = op.getResult(0).?;
    const allocator = rewriter.allocator;
    const shape = try tensorShapeAlloc(allocator, input.type) orelse return false;
    defer allocator.free(shape);
    const axes = try readI64ListAttrAlloc(allocator, op, "dimensions", AccyDialect.ReduceOp.dialectAttrName("dimensions")) orelse return false;
    defer allocator.free(axes);
    var empty = false;
    for (axes) |axis| {
        const index = std.math.cast(usize, axis) orelse return false;
        if (index >= shape.len) return false;
        empty = empty or shape[index] == 0;
    }
    if (!empty) return false;
    if (init.type.eql(result.type)) {
        try rewriter.replaceOpWithValue(op, init);
        return true;
    }
    const output_shape = try tensorShapeAlloc(allocator, result.type) orelse return false;
    defer allocator.free(output_shape);
    const replacement = try AccyDialect.BroadcastInDimOp.create(rewriter.ir_ctx, op.location, init, result.type, &.{}, output_shape);
    _ = try rewriter.insert(replacement.op);
    try rewriter.replaceOpWithOperation(op, replacement.op);
    return true;
}

fn canonicalizeZeroIterate(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    const iterate = AccyDialect.IterateOp{ .op = op };
    if (iterate.getMaxIters() != 0) return false;
    const replacements = try rewriter.allocator.alloc(*ir.Value, op.getNumResults());
    defer rewriter.allocator.free(replacements);
    const carries = iterate.carryCount();
    for (replacements[0..carries], 0..) |*value, index| value.* = op.getOperand(index).?;
    for (replacements[carries..], op.getResultTypes()[carries..]) |*value, typ| {
        const empty = try AccyDialect.ConstantOp.create(rewriter.ir_ctx, op.location, &.{}, typ);
        errdefer if (empty.op.getBlock() == null) empty.op.erase();
        _ = try rewriter.insert(empty.op);
        value.* = empty.getResult();
    }
    try rewriter.replaceOp(op, replacements);
    return true;
}

fn rewriteConcatenate(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeConcatenate(rewriter.allocator, op, rewriter));
}

fn broadcastBatchedSource(rhs: *ir.Value) ?*ir.Value {
    const def_any = rhs.getDefiningOp() orelse return null;
    const def_op: *ir.Operation = @ptrCast(@alignCast(def_any));
    if (!std.mem.eql(
        u8,
        def_op.name.name,
        dialect_mod.AccyDialect.BroadcastInDimOp.operation_name,
    )) return null;
    if (def_op.getNumOperands() != 1) return null;
    var dims_buffer: [8]i64 = undefined;
    const attr = def_op.getAttrAs(ir.Attribute.DialectAttr, "broadcast_dims") orelse return null;
    if (attr.payload.len != 2 * @sizeOf(i64)) return null;
    @memcpy(std.mem.sliceAsBytes(dims_buffer[0..2]), attr.payload[0 .. 2 * @sizeOf(i64)]);
    if (dims_buffer[0] != 1 or dims_buffer[1] != 2) return null;
    return def_op.getOperand(0);
}

fn rewriteDotGeneral(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeDotGeneral(rewriter.allocator, op, rewriter));
}

fn rewriteCumsum(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeCumsum(rewriter.allocator, op, rewriter));
}

fn canonicalizeCumsum(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (op.getNumOperands() != 1 or op.getNumResults() != 1) return false;
    const input = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;

    const shape = try tensorShapeAlloc(allocator, input.type) orelse return false;
    defer allocator.free(shape);
    if (shape.len != 1) return false;
    if (shape[0] < 1) return false;
    const scratch_words = target_facts.generatedScanScratchWords(@intCast(shape[0]));
    if (scratch_words == 0) return false;
    const words = std.math.cast(i64, scratch_words) orelse return false;

    var dtype_arena_buffer: [256]u8 = undefined;
    var dtype_arena = alloc_fixed.FixedBuffer.init(dtype_arena_buffer[0..]);
    const input_type = dialect_mod.decodeTensorType(dtype_arena.allocator(), input.type) catch
        return false;
    const word = target_facts.generatedScanScratchDType(input_type.dtype);

    const ctx = rewriter.ir_ctx;
    const scratch_type = try dialect_mod.accyTensorType(ctx, word, &.{words});
    const scratch = try AccyDialect.ScratchOp.create(ctx, op.location, scratch_type, words);
    _ = try rewriter.insert(scratch.op);

    const axis_attr = op.getAttrAs(ir.Attribute.IntegerAttr, "axis") orelse return false;
    const replacement = try AccyDialect.CumsumOp.createWithScratch(
        ctx,
        op.location,
        input,
        scratch.getResult(),
        result.type,
        axis_attr.getValue(),
    );
    _ = try rewriter.insert(replacement.op);
    try rewriter.replaceOpWithOperation(op, replacement.op);
    return true;
}

const DotForm = struct {
    lhs_shape: []i64,
    rhs_shape: []i64,
    result_shape: []i64,
    lhs_batch: []i64,
    rhs_batch: []i64,
    lhs_contract: []i64,
    rhs_contract: []i64,
    lhs_order: []i64,
    rhs_order: []i64,
    batch: i64,
    m: i64,
    k: i64,
    n: i64,

    fn deinit(self: *const DotForm, allocator: std.mem.Allocator) void {
        for ([_][]i64{
            self.lhs_shape,    self.rhs_shape, self.result_shape,
            self.lhs_batch,    self.rhs_batch, self.lhs_contract,
            self.rhs_contract, self.lhs_order, self.rhs_order,
        }) |list| allocator.free(list);
    }

    fn lhsFree(self: *const DotForm) []const i64 {
        return self.lhs_order[self.lhs_batch.len .. self.lhs_order.len - self.lhs_contract.len];
    }

    fn rhsFree(self: *const DotForm) []const i64 {
        return self.rhs_order[self.rhs_batch.len + self.rhs_contract.len ..];
    }

    fn canonical(self: *const DotForm) bool {
        const lhs_rank = self.lhs_shape.len;
        const rhs_rank = self.rhs_shape.len;
        if (self.lhs_contract.len != 1) return false;
        return switch (self.lhs_batch.len) {
            0 => lhs_rank == 2 and rhs_rank == 2 and
                self.lhs_contract[0] == 1 and self.rhs_contract[0] == 0,
            1 => lhs_rank == 3 and rhs_rank == 3 and
                self.lhs_batch[0] == 0 and self.rhs_batch[0] == 0 and
                self.lhs_contract[0] == 2 and self.rhs_contract[0] == 1,
            else => false,
        };
    }
};

fn readDotList(allocator: std.mem.Allocator, op: *ir.Operation, comptime name: []const u8) !?[]i64 {
    return readI64ListAttrAlloc(
        allocator,
        op,
        name,
        AccyDialect.DotGeneralOp.dialectAttrName(name),
    );
}

fn groupedOrder(
    allocator: std.mem.Allocator,
    rank: usize,
    batch: []const i64,
    contract: []const i64,
    contract_last: bool,
) !?[]i64 {
    if (batch.len + contract.len > rank) return null;
    const order = try allocator.alloc(i64, rank);
    errdefer allocator.free(order);
    var used = try allocator.alloc(bool, rank);
    defer allocator.free(used);
    @memset(used, false);
    for ([_][]const i64{ batch, contract }) |group| for (group) |axis| {
        const index = std.math.cast(usize, axis) orelse {
            allocator.free(order);
            return null;
        };
        if (index >= rank or used[index]) {
            allocator.free(order);
            return null;
        }
        used[index] = true;
    };
    var len: usize = 0;
    for (batch) |axis| {
        order[len] = axis;
        len += 1;
    }
    if (!contract_last) for (contract) |axis| {
        order[len] = axis;
        len += 1;
    };
    for (used, 0..) |taken, axis| if (!taken) {
        order[len] = @intCast(axis);
        len += 1;
    };
    if (contract_last) for (contract) |axis| {
        order[len] = axis;
        len += 1;
    };
    return order;
}

fn extentProduct(shape: []const i64, axes: []const i64) ?i64 {
    var total: i64 = 1;
    for (axes) |axis| total = std.math.mul(i64, total, shape[@intCast(axis)]) catch return null;
    return total;
}

fn readDotForm(allocator: std.mem.Allocator, op: *ir.Operation) !?DotForm {
    if (op.getNumOperands() != 2 or op.getNumResults() != 1) return null;
    var lists: [9]?[]i64 = @splat(null);
    errdefer for (lists) |list| if (list) |owned| allocator.free(owned);
    lists[0] = try tensorShapeAlloc(allocator, op.getOperand(0).?.type) orelse return null;
    lists[1] = try tensorShapeAlloc(allocator, op.getOperand(1).?.type) orelse return error.NotDot;
    lists[2] = try tensorShapeAlloc(allocator, op.getResult(0).?.type) orelse return error.NotDot;
    lists[3] = try readDotList(allocator, op, "lhs_batch") orelse return error.NotDot;
    lists[4] = try readDotList(allocator, op, "rhs_batch") orelse return error.NotDot;
    lists[5] = try readDotList(allocator, op, "lhs_contract") orelse return error.NotDot;
    lists[6] = try readDotList(allocator, op, "rhs_contract") orelse return error.NotDot;
    if (lists[3].?.len != lists[4].?.len or lists[5].?.len != lists[6].?.len) return error.NotDot;
    lists[7] = try groupedOrder(allocator, lists[0].?.len, lists[3].?, lists[5].?, true) orelse return error.NotDot;
    lists[8] = try groupedOrder(allocator, lists[1].?.len, lists[4].?, lists[6].?, false) orelse return error.NotDot;
    var form: DotForm = .{
        .lhs_shape = lists[0].?,
        .rhs_shape = lists[1].?,
        .result_shape = lists[2].?,
        .lhs_batch = lists[3].?,
        .rhs_batch = lists[4].?,
        .lhs_contract = lists[5].?,
        .rhs_contract = lists[6].?,
        .lhs_order = lists[7].?,
        .rhs_order = lists[8].?,
        .batch = 0,
        .m = 0,
        .k = 0,
        .n = 0,
    };
    const lhs_free = form.lhsFree();
    const rhs_free = form.rhsFree();
    if (form.result_shape.len != form.lhs_batch.len + lhs_free.len + rhs_free.len) return error.NotDot;
    for (form.lhs_batch, form.rhs_batch, 0..) |l, r, at| {
        const extent = form.lhs_shape[@intCast(l)];
        if (form.rhs_shape[@intCast(r)] != extent or form.result_shape[at] != extent) return error.NotDot;
    }
    for (form.lhs_contract, form.rhs_contract) |l, r| {
        if (form.lhs_shape[@intCast(l)] != form.rhs_shape[@intCast(r)]) return error.NotDot;
    }
    const free_results = form.result_shape[form.lhs_batch.len..];
    for (lhs_free, free_results[0..lhs_free.len]) |axis, extent| {
        if (form.lhs_shape[@intCast(axis)] != extent) return error.NotDot;
    }
    for (rhs_free, free_results[lhs_free.len..]) |axis, extent| {
        if (form.rhs_shape[@intCast(axis)] != extent) return error.NotDot;
    }
    form.batch = extentProduct(form.lhs_shape, form.lhs_batch) orelse return error.NotDot;
    form.m = extentProduct(form.lhs_shape, lhs_free) orelse return error.NotDot;
    form.k = extentProduct(form.lhs_shape, form.lhs_contract) orelse return error.NotDot;
    form.n = extentProduct(form.rhs_shape, rhs_free) orelse return error.NotDot;
    return form;
}

fn canonicalizeDotGeneral(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    const form = readDotForm(allocator, op) catch |err| switch (err) {
        error.NotDot => return false,
        else => return err,
    } orelse return false;
    defer form.deinit(allocator);
    const result = op.getResult(0).?;
    const ctx = rewriter.ir_ctx;
    const elements = std.math.mul(i64, form.batch, std.math.mul(i64, form.m, form.n) catch return false) catch
        return false;
    if (elements == 0) {
        const empty = try AccyDialect.ConstantOp.create(ctx, op.location, &.{}, result.type);
        _ = try rewriter.insert(empty.op);
        try rewriter.replaceOpWithOperation(op, empty.op);
        return true;
    }
    if (form.k == 0) {
        const dtype = (dialect_mod.tensorTypeView(result.type) catch return false).dtype;
        const scalar_type = try dialect_mod.accyTensorType(ctx, dtype, &.{});
        const zero_bytes: [16]u8 = @splat(0);
        const width = dtype.sizeOf();
        if (width > zero_bytes.len) return false;
        const zero = try AccyDialect.ConstantOp.create(ctx, op.location, zero_bytes[0..width], scalar_type);
        _ = try rewriter.insert(zero.op);
        const filled = try AccyDialect.BroadcastInDimOp.create(ctx, op.location, zero.getResult(), result.type, &.{}, form.result_shape);
        _ = try rewriter.insert(filled.op);
        try rewriter.replaceOpWithOperation(op, filled.op);
        return true;
    }
    if (try flattenSharedRhs(allocator, op, rewriter)) return true;
    if (form.canonical()) return false;
    return relayoutDot(op, rewriter, &form);
}

fn arrangeOperand(
    rewriter: *rewrite.PatternRewriter,
    location: ir.Location,
    value: *ir.Value,
    shape: []const i64,
    order: []const i64,
    target: []const i64,
) !*ir.Value {
    const dtype = (try dialect_mod.tensorTypeView(value.type)).dtype;
    const ctx = rewriter.ir_ctx;
    var current = value;
    if (!isIdentityPermutation(order)) {
        var dims: [16]i64 = undefined;
        if (order.len > dims.len) return error.UnsupportedRank;
        for (order, dims[0..order.len]) |axis, *dim| dim.* = shape[@intCast(axis)];
        const transposed_type = try dialect_mod.accyTensorType(ctx, dtype, dims[0..order.len]);
        const transposed = try AccyDialect.TransposeOp.create(ctx, location, current, transposed_type, order);
        _ = try rewriter.insert(transposed.op);
        current = transposed.getResult();
    }
    if (shape.len == target.len and blk: {
        for (order, target) |axis, extent| if (shape[@intCast(axis)] != extent) break :blk false;
        break :blk true;
    }) return current;
    const reshaped_type = try dialect_mod.accyTensorType(ctx, dtype, target);
    const reshaped = try AccyDialect.ReshapeOp.create(ctx, location, current, reshaped_type, target);
    _ = try rewriter.insert(reshaped.op);
    return reshaped.getResult();
}

fn relayoutDot(op: *ir.Operation, rewriter: *rewrite.PatternRewriter, form: *const DotForm) !bool {
    const ctx = rewriter.ir_ctx;
    const location = op.location;
    const result = op.getResult(0).?;
    const dtype = (dialect_mod.tensorTypeView(result.type) catch return false).dtype;
    const batched = form.batch != 1;
    const lhs_dims = [_]i64{ form.batch, form.m, form.k };
    const rhs_dims = [_]i64{ form.batch, form.k, form.n };
    const out_dims = [_]i64{ form.batch, form.m, form.n };
    const from: usize = if (batched) 0 else 1;
    const lhs = arrangeOperand(rewriter, location, op.getOperand(0).?, form.lhs_shape, form.lhs_order, lhs_dims[from..]) catch
        return false;
    const rhs = arrangeOperand(rewriter, location, op.getOperand(1).?, form.rhs_shape, form.rhs_order, rhs_dims[from..]) catch
        return false;
    const dot_type = try dialect_mod.accyTensorType(ctx, dtype, out_dims[from..]);
    const dot = if (batched)
        try AccyDialect.DotGeneralOp.create(ctx, location, lhs, rhs, dot_type, &.{0}, &.{0}, &.{2}, &.{1})
    else
        try AccyDialect.DotGeneralOp.create(ctx, location, lhs, rhs, dot_type, &.{}, &.{}, &.{1}, &.{0});
    _ = try rewriter.insert(dot.op);
    if (dot_type.eql(result.type)) {
        try rewriter.replaceOpWithOperation(op, dot.op);
        return true;
    }
    const restored = try AccyDialect.ReshapeOp.create(ctx, location, dot.getResult(), result.type, form.result_shape);
    _ = try rewriter.insert(restored.op);
    try rewriter.replaceOpWithOperation(op, restored.op);
    return true;
}

fn flattenSharedRhs(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (op.getNumOperands() != 2 or op.getNumResults() != 1) return false;
    const lhs = op.getOperand(0) orelse return false;
    var rhs = op.getOperand(1) orelse return false;
    const result = op.getResult(0) orelse return false;

    const lhs_shape = try tensorShapeAlloc(allocator, lhs.type) orelse return false;
    defer allocator.free(lhs_shape);
    const result_shape = try tensorShapeAlloc(allocator, result.type) orelse return false;
    defer allocator.free(result_shape);
    if (lhs_shape.len != 3 or result_shape.len != 3) return false;

    const lhs_contract = try readI64ListAttrAlloc(
        allocator,
        op,
        "lhs_contract",
        dialect_mod.AccyDialect.DotGeneralOp.dialectAttrName("lhs_contract"),
    ) orelse return false;
    defer allocator.free(lhs_contract);
    const rhs_contract = try readI64ListAttrAlloc(
        allocator,
        op,
        "rhs_contract",
        dialect_mod.AccyDialect.DotGeneralOp.dialectAttrName("rhs_contract"),
    ) orelse return false;
    defer allocator.free(rhs_contract);
    const lhs_batch = try readI64ListAttrAlloc(
        allocator,
        op,
        "lhs_batch",
        dialect_mod.AccyDialect.DotGeneralOp.dialectAttrName("lhs_batch"),
    ) orelse return false;
    defer allocator.free(lhs_batch);
    const rhs_batch = try readI64ListAttrAlloc(
        allocator,
        op,
        "rhs_batch",
        dialect_mod.AccyDialect.DotGeneralOp.dialectAttrName("rhs_batch"),
    ) orelse return false;
    defer allocator.free(rhs_batch);

    if (lhs_contract.len != 1 or rhs_contract.len != 1) return false;
    if (lhs_contract[0] != 2) return false;

    if (rhs_batch.len == 0) {
        if (rhs_contract[0] != 0) return false;
        if (lhs_batch.len > 1) return false;
        if (lhs_batch.len == 1 and lhs_batch[0] != 0) return false;
    } else {
        if (lhs_batch.len != 1 or rhs_batch.len != 1) return false;
        if (lhs_batch[0] != 0 or rhs_batch[0] != 0) return false;
        if (rhs_contract[0] != 1) return false;
        rhs = broadcastBatchedSource(rhs) orelse return false;
    }

    const rhs_shape = try tensorShapeAlloc(allocator, rhs.type) orelse return false;
    defer allocator.free(rhs_shape);
    if (rhs_shape.len != 2) return false;

    const batch = lhs_shape[0];
    const m = lhs_shape[1];
    const k = lhs_shape[2];
    const n = rhs_shape[1];
    if (rhs_shape[0] != k) return false;
    if (result_shape[0] != batch or result_shape[1] != m or result_shape[2] != n) return false;
    const flat_m = std.math.mul(i64, batch, m) catch return false;

    var dtype_arena_buffer: [256]u8 = undefined;
    var dtype_arena = alloc_fixed.FixedBuffer.init(dtype_arena_buffer[0..]);
    const lhs_decoded = dialect_mod.decodeTensorType(
        dtype_arena.allocator(),
        lhs.type,
    ) catch return false;

    const ctx = rewriter.ir_ctx;
    const flat_lhs_type = try dialect_mod.accyTensorType(ctx, lhs_decoded.dtype, &.{ flat_m, k });
    const flat_out_type = try dialect_mod.accyTensorType(ctx, lhs_decoded.dtype, &.{ flat_m, n });

    const flat_lhs = try dialect_mod.AccyDialect.ReshapeOp.create(
        ctx,
        op.location,
        lhs,
        flat_lhs_type,
        &.{ flat_m, k },
    );
    _ = try rewriter.insert(flat_lhs.op);
    const flat_dot = try dialect_mod.AccyDialect.DotGeneralOp.create(
        ctx,
        op.location,
        flat_lhs.getResult(),
        rhs,
        flat_out_type,
        &.{},
        &.{},
        &.{1},
        &.{0},
    );
    _ = try rewriter.insert(flat_dot.op);
    const restored = try dialect_mod.AccyDialect.ReshapeOp.create(
        ctx,
        op.location,
        flat_dot.getResult(),
        result.type,
        result_shape,
    );
    _ = try rewriter.insert(restored.op);
    try rewriter.replaceOpWithOperation(op, restored.op);
    return true;
}

fn canonicalizeReshape(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    var input = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    const output_view = dialect_mod.tensorTypeView(result.type) catch return false;
    const output_count = output_view.elementCount() catch return false;
    if (definingOpNamed(input, AccyDialect.ReshapeOp.operation_name)) |inner| {
        const original = inner.getOperand(0) orelse return false;
        const source_view = dialect_mod.tensorTypeView(original.type) catch return false;
        const middle_view = dialect_mod.tensorTypeView(input.type) catch return false;
        if (source_view.dtype != output_view.dtype or middle_view.dtype != output_view.dtype or
            (source_view.elementCount() catch return false) != output_count or
            (middle_view.elementCount() catch return false) != output_count) return false;
        if (original.type.eql(result.type)) return replaceWithInput(op, original, rewriter);
        rewriter.setOperandValue(op, 0, original);
        return true;
    }
    input = identityUnaryInput(op) orelse return false;
    const input_shape = try tensorShapeAlloc(allocator, input.type) orelse return false;
    defer allocator.free(input_shape);
    const new_shape = try readI64ListAttrAlloc(
        allocator,
        op,
        "new_shape",
        dialect_mod.AccyDialect.ReshapeOp.dialectAttrName("new_shape"),
    ) orelse return false;
    defer allocator.free(new_shape);
    if (!std.mem.eql(i64, input_shape, new_shape)) return false;
    return replaceWithInput(op, input, rewriter);
}

fn definingOpNamed(value: *ir.Value, name: []const u8) ?*ir.Operation {
    const op: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp() orelse return null));
    return if (std.mem.eql(u8, op.name.name, name)) op else null;
}

fn rewriteBitcastRoundTrip(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeBitcastRoundTrip(op, rewriter));
}

fn canonicalizeBitcastRoundTrip(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    const input = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    const inner = definingOpNamed(input, AccyDialect.BitcastOp.operation_name) orelse return false;
    const original = inner.getOperand(0) orelse return false;
    if (!original.type.eql(result.type)) return false;
    const input_view = dialect_mod.tensorTypeView(input.type) catch return false;
    const output_view = dialect_mod.tensorTypeView(result.type) catch return false;
    if (input_view.dtype.sizeOf() != output_view.dtype.sizeOf() or !std.mem.eql(u8, input_view.dimensions, output_view.dimensions)) return false;
    return replaceWithInput(op, original, rewriter);
}

fn rewriteSelectEqualArms(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeSelectEqualArms(op, rewriter));
}

fn canonicalizeSelectEqualArms(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    const on_true = op.getOperand(1) orelse return false;
    const on_false = op.getOperand(2) orelse return false;
    const result = op.getResult(0) orelse return false;
    if (on_true != on_false or !result.type.eql(on_true.type)) return false;
    return replaceWithInput(op, on_true, rewriter);
}

fn rewriteSelectScalarPredicate(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeSelectScalarPredicate(op, rewriter));
}

fn canonicalizeSelectScalarPredicate(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    const pred = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    const pred_shape = try tensorShapeAlloc(rewriter.allocator, pred.type) orelse return false;
    defer rewriter.allocator.free(pred_shape);
    if (pred_shape.len != 0) return false;
    const shape = try tensorShapeAlloc(rewriter.allocator, result.type) orelse return false;
    defer rewriter.allocator.free(shape);
    if (shape.len == 0) return false;
    const spread_type = try dialect_mod.accyTensorType(rewriter.ir_ctx, .i1, shape);
    const spread = try AccyDialect.BroadcastInDimOp.create(rewriter.ir_ctx, op.location, pred, spread_type, &.{}, shape);
    _ = try rewriter.insert(spread.op);
    rewriter.setOperandValue(op, 0, spread.getResult());
    return true;
}

fn rewriteBooleanIdempotence(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    return rewriteResult(canonicalizeBooleanIdempotence(op, rewriter));
}

fn canonicalizeBooleanIdempotence(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) !bool {
    const lhs = op.getOperand(0) orelse return false;
    const rhs = op.getOperand(1) orelse return false;
    const result = op.getResult(0) orelse return false;
    if (lhs != rhs or !result.type.eql(lhs.type) or (dialect_mod.tensorDType(lhs.type) catch return false) != .i1) return false;
    return replaceWithInput(op, lhs, rewriter);
}

fn canonicalizeTranspose(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    const input = identityUnaryInput(op) orelse return false;
    const input_shape = try tensorShapeAlloc(allocator, input.type) orelse return false;
    defer allocator.free(input_shape);
    const permutation = try readI64ListAttrAlloc(
        allocator,
        op,
        "permutation",
        dialect_mod.AccyDialect.TransposeOp.dialectAttrName("permutation"),
    ) orelse return false;
    defer allocator.free(permutation);
    if (permutation.len != input_shape.len) return false;
    if (!isIdentityPermutation(permutation)) return false;
    return replaceWithInput(op, input, rewriter);
}

fn canonicalizeBroadcast(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (op.getNumOperands() != 1 or op.getNumResults() != 1) return false;
    const input = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    const sizes = try readI64ListAttrAlloc(
        allocator,
        op,
        "sizes",
        dialect_mod.AccyDialect.BroadcastOp.dialectAttrName("sizes"),
    ) orelse return false;
    defer allocator.free(sizes);
    if (sizes.len == 0) {
        if (!result.type.eql(input.type)) return false;
        return replaceWithInput(op, input, rewriter);
    }

    const input_shape = try tensorShapeAlloc(allocator, input.type) orelse return false;
    defer allocator.free(input_shape);

    const result_shape = try allocator.alloc(i64, sizes.len + input_shape.len);
    defer allocator.free(result_shape);
    @memcpy(result_shape[0..sizes.len], sizes);
    @memcpy(result_shape[sizes.len..], input_shape);

    const broadcast_dims = try allocator.alloc(i64, input_shape.len);
    defer allocator.free(broadcast_dims);
    for (broadcast_dims, 0..) |*dim, index| dim.* = @intCast(sizes.len + index);

    const replacement = try dialect_mod.AccyDialect.BroadcastInDimOp.create(
        rewriter.ir_ctx,
        op.location,
        input,
        result.type,
        broadcast_dims,
        result_shape,
    );
    _ = try rewriter.insert(replacement.op);
    try rewriter.replaceOpWithOperation(op, replacement.op);
    return true;
}

fn canonicalizeBroadcastInDim(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (try collapseChainedBroadcastInDim(allocator, op, rewriter)) return true;
    const input = identityUnaryInput(op) orelse return false;
    const input_shape = try tensorShapeAlloc(allocator, input.type) orelse return false;
    defer allocator.free(input_shape);
    const broadcast_dims = try readI64ListAttrAlloc(
        allocator,
        op,
        "broadcast_dims",
        dialect_mod.AccyDialect.BroadcastInDimOp.dialectAttrName("broadcast_dims"),
    ) orelse return false;
    defer allocator.free(broadcast_dims);
    const result_shape = try readI64ListAttrAlloc(
        allocator,
        op,
        "result_shape",
        dialect_mod.AccyDialect.BroadcastInDimOp.dialectAttrName("result_shape"),
    ) orelse return false;
    defer allocator.free(result_shape);
    if (broadcast_dims.len != input_shape.len) return false;
    if (!isIdentityPermutation(broadcast_dims)) return false;
    if (!std.mem.eql(i64, input_shape, result_shape)) return false;
    return replaceWithInput(op, input, rewriter);
}

fn collapseChainedBroadcastInDim(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (op.getNumOperands() != 1 or op.getNumResults() != 1) return false;
    const mid = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    const inner_any = mid.getDefiningOp() orelse return false;
    const inner: *ir.Operation = @ptrCast(@alignCast(inner_any));
    if (!std.mem.eql(
        u8,
        inner.name.name,
        dialect_mod.AccyDialect.BroadcastInDimOp.operation_name,
    )) return false;
    if (inner.getNumOperands() != 1) return false;
    const source = inner.getOperand(0) orelse return false;

    const outer_dims = try readI64ListAttrAlloc(
        allocator,
        op,
        "broadcast_dims",
        dialect_mod.AccyDialect.BroadcastInDimOp.dialectAttrName("broadcast_dims"),
    ) orelse return false;
    defer allocator.free(outer_dims);
    const outer_shape = try readI64ListAttrAlloc(
        allocator,
        op,
        "result_shape",
        dialect_mod.AccyDialect.BroadcastInDimOp.dialectAttrName("result_shape"),
    ) orelse return false;
    defer allocator.free(outer_shape);
    const inner_dims = try readI64ListAttrAlloc(
        allocator,
        inner,
        "broadcast_dims",
        dialect_mod.AccyDialect.BroadcastInDimOp.dialectAttrName("broadcast_dims"),
    ) orelse return false;
    defer allocator.free(inner_dims);

    const composed = try allocator.alloc(i64, inner_dims.len);
    defer allocator.free(composed);
    for (inner_dims, 0..) |mid_dim, index| {
        if (mid_dim < 0 or mid_dim >= outer_dims.len) return false;
        composed[index] = outer_dims[@intCast(mid_dim)];
    }

    const replacement = try dialect_mod.AccyDialect.BroadcastInDimOp.create(
        rewriter.ir_ctx,
        op.location,
        source,
        result.type,
        composed,
        outer_shape,
    );
    _ = try rewriter.insert(replacement.op);
    try rewriter.replaceOpWithOperation(op, replacement.op);
    return true;
}

fn canonicalizeSlice(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    const input = identityUnaryInput(op) orelse return false;
    const input_shape = try tensorShapeAlloc(allocator, input.type) orelse return false;
    defer allocator.free(input_shape);
    const starts = try readI64ListAttrAlloc(
        allocator,
        op,
        "starts",
        dialect_mod.AccyDialect.SliceOp.dialectAttrName("starts"),
    ) orelse return false;
    defer allocator.free(starts);
    const limits = try readI64ListAttrAlloc(
        allocator,
        op,
        "limits",
        dialect_mod.AccyDialect.SliceOp.dialectAttrName("limits"),
    ) orelse return false;
    defer allocator.free(limits);
    const strides = try readI64ListAttrAlloc(
        allocator,
        op,
        "strides",
        dialect_mod.AccyDialect.SliceOp.dialectAttrName("strides"),
    ) orelse return false;
    defer allocator.free(strides);

    if (starts.len != input_shape.len or
        limits.len != input_shape.len or
        strides.len != input_shape.len)
    {
        return false;
    }
    for (starts, limits, strides, input_shape) |start, limit, stride, dim| {
        if (start != 0 or limit != dim or stride != 1) return false;
    }
    return replaceWithInput(op, input, rewriter);
}

fn canonicalizeConcatenate(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    if (op.getNumOperands() != 1 or op.getNumResults() != 1) return false;
    const input = op.getOperand(0) orelse return false;
    const result = op.getResult(0) orelse return false;
    if (!result.type.eql(input.type)) return false;
    const input_shape = try tensorShapeAlloc(allocator, input.type) orelse return false;
    defer allocator.free(input_shape);
    const dimension = readIntegerAttr(op, "dimension") orelse return false;
    if (dimension < 0 or dimension >= @as(i64, @intCast(input_shape.len))) return false;
    try rewriter.replaceOpWithValue(op, input);
    return true;
}

fn identityUnaryInput(op: *ir.Operation) ?*ir.Value {
    if (op.getNumOperands() != 1 or op.getNumResults() != 1) return null;
    const input = op.getOperand(0) orelse return null;
    const result = op.getResult(0) orelse return null;
    if (!result.type.eql(input.type)) return null;
    return input;
}

fn replaceWithInput(
    op: *ir.Operation,
    input: *ir.Value,
    rewriter: *rewrite.PatternRewriter,
) !bool {
    try rewriter.replaceOpWithValue(op, input);
    return true;
}

pub fn readDialectPayload(
    op: *const ir.Operation,
    attr_name: []const u8,
    dialect_attr_name: []const u8,
) ?[]const u8 {
    const attr = op.getAttr(attr_name) orelse return null;
    if (!std.mem.eql(u8, attr.abstract.name, dialect_attr_name)) return null;
    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse return null;
    return dialect_attr.payload;
}

pub fn readI64ListAttrAlloc(
    allocator: std.mem.Allocator,
    op: *const ir.Operation,
    attr_name: []const u8,
    dialect_attr_name: []const u8,
) !?[]i64 {
    const payload = readDialectPayload(op, attr_name, dialect_attr_name) orelse return null;
    if (payload.len % @sizeOf(i64) != 0) return null;
    const values = try allocator.alloc(i64, payload.len / @sizeOf(i64));
    for (values, 0..) |*value, i| {
        const start = i * @sizeOf(i64);
        @memcpy(std.mem.asBytes(value), payload[start..][0..@sizeOf(i64)]);
    }
    return values;
}

fn readIntegerAttr(op: *const ir.Operation, attr_name: []const u8) ?i64 {
    const attr = op.getAttr(attr_name) orelse return null;
    if (!std.mem.eql(u8, attr.abstract.name, "builtin.integer")) return null;
    const int_attr = attr.cast(ir.Attribute.IntegerAttr) orelse return null;
    return int_attr.getValue();
}

fn tensorShapeAlloc(allocator: std.mem.Allocator, typ: ir.Type) !?[]i64 {
    const type_name = typ.getDialectTypeName() orelse return null;
    if (!std.mem.eql(u8, type_name, dialect_mod.tensor_type_name)) return null;
    const key = typ.getDialectParamKey() orelse return null;
    const comma = std.mem.indexOfScalar(u8, key, ',') orelse return null;
    const dims_text = key[comma + 1 ..];
    if (dims_text.len == 0) return try allocator.alloc(i64, 0);

    var dim_count: usize = 1;
    for (dims_text) |ch| {
        if (ch == 'x') dim_count += 1;
    }

    const dims = try allocator.alloc(i64, dim_count);
    errdefer allocator.free(dims);
    var iter = std.mem.splitScalar(u8, dims_text, 'x');
    var index: usize = 0;
    while (iter.next()) |part| {
        if (part.len == 0 or index >= dim_count) {
            allocator.free(dims);
            return null;
        }
        const dim = std.fmt.parseInt(i64, part, 10) catch {
            allocator.free(dims);
            return null;
        };
        if (dim < 0) {
            allocator.free(dims);
            return null;
        }
        dims[index] = dim;
        index += 1;
    }
    if (index != dim_count) {
        allocator.free(dims);
        return null;
    }
    return dims;
}

fn isIdentityPermutation(values: []const i64) bool {
    for (values, 0..) |value, i| {
        if (value != @as(i64, @intCast(i))) return false;
    }
    return true;
}

const testing = std.testing;
const semantic = accy_choir.semantic;

fn findOpNamedInBlock(block: *ir.Block, name: []const u8) ?*ir.Operation {
    var iter = block.operations.head;
    while (iter) |op_ptr| {
        const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
        if (std.mem.eql(u8, op.name.name, name)) return op;
        iter = op.next_op;
    }
    return null;
}

const DotCase = struct {
    lhs: []const i64,
    rhs: []const i64,
    out: []const i64,
    lhs_contract: []const i64,
    rhs_contract: []const i64,
    lhs_batch: []const i64 = &.{},
    rhs_batch: []const i64 = &.{},
};

fn dotModule(allocator: std.mem.Allocator, case: DotCase) !*semantic.SemanticModule {
    var builder = try semantic.Builder.init(allocator, .testing);
    defer builder.deinit();
    const lhs = try builder.tensor(.f32, case.lhs);
    const rhs = try builder.tensor(.f32, case.rhs);
    const output = try builder.tensor(.f32, case.out);
    var function = try builder.beginFunction("grouped_dot", &.{ lhs, rhs }, &.{output});
    const value = try function.dotGeneral(
        function.parameter(0),
        function.parameter(1),
        output,
        case.lhs_contract,
        case.rhs_contract,
        case.lhs_batch,
        case.rhs_batch,
    );
    try function.return_(&.{value});
    try function.finish();
    return builder.finish();
}

fn checkCanonicalizationAccounting(module: *semantic.SemanticModule, rewrites: u64) !void {
    const allocator = testing.allocator;
    const selected = canonicalizationPass();
    const declared = try selected.work_contract.?.estimate(.{ .operation = module.choir_module });
    const ledger = try choir.work.AccountingV1.create(allocator, .{
        .allowance = .uniform(std.math.maxInt(u64)),
        .workspace = declared.workspace,
        .events = 16,
    }, &.{.{ .name = canonicalization_pass_name, .version = 5 }});
    defer ledger.destroy();
    var observed = testing.FailingAllocator.init(allocator, .{});
    var cache = try passes.AnalysisCache.initAccounted(observed.allocator(), null, ledger, .{}, 8);
    defer cache.deinit();
    var manager = passes.PassManager.init(observed.allocator());
    defer manager.deinit();
    try manager.addPass(selected);
    const before = observed.allocated_bytes;
    try testing.expect(manager.runWithAnalysisCache(
        module.choir_module,
        module.context(),
        &cache,
        .{ .max_threads = 1 },
    ) == .success);
    const worker_bytes = observed.allocated_bytes - before;
    try ledger.producersComplete();
    const receipt = ledger.view();
    try testing.expectEqual(1, receipt.executed.counters.pass_runs);
    try testing.expectEqual(@intFromBool(rewrites != 0), receipt.executed.counters.passes_modified);
    try testing.expectEqual(rewrites, receipt.executed.counters.successful_rewrites);
    const iterations: u64 = if (rewrites == 0) 1 else 2;
    try testing.expectEqual(iterations, receipt.executed.counters.rewrite_iterations);
    var pass_events: u32 = 0;
    for (receipt.events) |event| {
        if (event.phase != .pass) continue;
        pass_events += 1;
        try testing.expectEqual(declared.workspace, event.workspace);
        try testing.expect(event.workspace >= worker_bytes);
        try testing.expect(event.charged.allocation_capacity >= worker_bytes);
        try testing.expect(event.charged.rewrite_attempts >= rewrites);
    }
    try testing.expectEqual(1, pass_events);
    try module.verify();
}

fn accountingIdentityModule(allocator: std.mem.Allocator) !*semantic.SemanticModule {
    var builder = try semantic.Builder.init(allocator, .testing);
    defer builder.deinit();
    const typ = try builder.tensor(.f32, &.{ 2, 3 });
    var function = try builder.beginFunction("accounted_identity", &.{typ}, &.{typ});
    const reshape = try function.reshape(function.parameter(0), typ, &.{ 2, 3 });
    const transpose = try function.transpose(reshape, typ, &.{ 0, 1 });
    const broadcast = try function.broadcast(transpose, typ, &.{});
    const in_dim = try function.broadcastInDim(broadcast, typ, &.{ 2, 3 }, &.{ 0, 1 });
    const slice = try function.slice(in_dim, typ, &.{ 0, 0 }, &.{ 2, 3 }, &.{ 1, 1 });
    const concat = try function.concatenate(&.{slice}, typ, 0);
    try function.return_(&.{concat});
    try function.finish();
    const module = try builder.finish();
    return module;
}

fn checkCanonicalizationRefusal(exhaust_workspace: bool) !void {
    const allocator = testing.allocator;
    const module = try accountingIdentityModule(allocator);
    defer module.deinit();
    const selected = canonicalizationPass();
    const declared = try selected.work_contract.?.estimate(.{ .operation = module.choir_module });
    try testing.expect(declared.workspace > 0);
    try testing.expect(declared.work.rewrite_attempts > 0);
    var allowance = choir.work.WorkVector.uniform(std.math.maxInt(u64));
    if (!exhaust_workspace) allowance.rewrite_attempts = declared.work.rewrite_attempts - 1;
    const ledger = try choir.work.AccountingV1.create(allocator, .{
        .allowance = allowance,
        .workspace = declared.workspace - @intFromBool(exhaust_workspace),
        .events = 16,
    }, &.{.{ .name = canonicalization_pass_name, .version = 5 }});
    defer ledger.destroy();
    var cache = try passes.AnalysisCache.initAccounted(allocator, null, ledger, .{}, 8);
    defer cache.deinit();
    var manager = passes.PassManager.init(allocator);
    defer manager.deinit();
    try manager.addPass(selected);
    try testing.expect(manager.runWithAnalysisCache(
        module.choir_module,
        module.context(),
        &cache,
        .{ .max_threads = 1 },
    ) == .failure);
    const receipt = ledger.view();
    try testing.expectEqual(.exhausted, receipt.outcome);
    try testing.expectEqual(0, receipt.executed.counters.pass_runs);
    try testing.expectEqual(0, receipt.executed.counters.passes_modified);
    try testing.expectEqual(0, receipt.executed.counters.successful_rewrites);
    try testing.expectEqual(0, receipt.executed.counters.rewrite_iterations);
    try testing.expectEqual(1, ir.inspection.countOperationsNamed(
        module.choir_module,
        AccyDialect.ReshapeOp.operation_name,
    ));
    try testing.expectError(error.WorkExhausted, ledger.producersComplete());
    try module.verify();
}

fn accountingDotModule(allocator: std.mem.Allocator) !*semantic.SemanticModule {
    var builder = try semantic.Builder.init(allocator, .testing);
    defer builder.deinit();
    const lhs = try builder.tensor(.f32, &.{ 8, 2, 4 });
    const rhs = try builder.tensor(.f32, &.{ 4, 3 });
    const output = try builder.tensor(.f32, &.{ 8, 2, 3 });
    var function = try builder.beginFunction("accounted_dot", &.{ lhs, rhs }, &.{output});
    const value = try function.dotGeneral(
        function.parameter(0),
        function.parameter(1),
        output,
        &.{2},
        &.{0},
        &.{},
        &.{},
    );
    try function.return_(&.{value});
    try function.finish();
    return builder.finish();
}

fn accountingScanModule(allocator: std.mem.Allocator) !*semantic.SemanticModule {
    var builder = try semantic.Builder.init(allocator, .testing);
    defer builder.deinit();
    const typ = try builder.tensor(.f32, &.{16384});
    var function = try builder.beginFunction("accounted_scan", &.{typ}, &.{typ});
    const value = try function.cumsum(function.parameter(0), typ, 0);
    try function.return_(&.{value});
    try function.finish();
    return builder.finish();
}

fn accountingBroadcastModule(allocator: std.mem.Allocator, depth: u32) !*semantic.SemanticModule {
    std.debug.assert(depth <= 16);
    var builder = try semantic.Builder.init(allocator, .testing);
    defer builder.deinit();
    var dimensions: [17]i64 = @splat(2);
    dimensions[depth] = 1;
    const typ = try builder.tensor(.f32, &.{1});
    const output = try builder.tensor(.f32, dimensions[0 .. depth + 1]);
    var function = try builder.beginFunction("accounted_broadcast", &.{typ}, &.{output});
    var value = function.parameter(0);
    for (0..depth) |index| {
        const result = try builder.tensor(.f32, dimensions[depth - index - 1 .. depth + 1]);
        value = try function.broadcast(value, result, &.{2});
    }
    try function.return_(&.{value});
    try function.finish();
    return builder.finish();
}

fn unmodeledCanonicalization(_: *ir.Operation, _: *rewrite.PatternRewriter) rewrite.PatternResult {
    @panic("an unmodeled callback reached accounted work");
}

fn zeroTripModule(allocator: std.mem.Allocator, rows: usize) !*semantic.SemanticModule {
    var builder = try semantic.Builder.init(allocator, .testing);
    defer builder.deinit();
    const carry_type = try builder.tensor(.f32, &.{2});
    const xs_type = try builder.tensor(.f32, &.{ 0, 2 });
    const ys_type = try builder.tensor(.f32, &.{ 0, 3 });
    const row_type = try builder.tensor(.f32, &.{3});
    const bit = try builder.tensor(.i1, &.{});
    var results: [33]ir.Type = @splat(ys_type);
    results[0] = carry_type;
    var function = try builder.beginFunction(
        "zero_trip",
        &.{ carry_type, xs_type },
        results[0 .. rows + 1],
    );
    var iterate = try function.beginIterate(&.{function.parameter(0)}, .{
        .xs = &.{function.parameter(1)},
        .ys = results[1 .. rows + 1],
        .reverse = true,
    }, 0);
    const predicate = try iterate.inner().constant(bit, &.{0});
    const zeros = [_]f32{ 0, 0, 0 };
    const row = try iterate.inner().constant(row_type, std.mem.asBytes(&zeros));
    const declaration = try choir.dialects.FuncDialect.FuncOp.createDeclaration(
        builder.module.?.context(),
        .unknown,
        "never_called",
        &.{carry_type},
        &.{},
    );
    try builder.module.?.choir_module.getRegion(0).?.getEntryBlock().?.addOperation(declaration.op);
    try ir.interfaces.host.attach(allocator, declaration.op, .{
        .arguments = &.{.{}},
        .results = &.{},
        .steps = .{},
        .scratch_bytes = .{},
        .resources = &.{.{ .name = "counter", .capacity = 1 }},
        .resource_access = &.{.{ .resource = 0, .access = .{ .write = true }, .ordered = true }},
    }, .standard);
    const call = try choir.dialects.FuncDialect.CallOp.create(
        builder.module.?.context(),
        .unknown,
        "never_called",
        &.{iterate.carry(0)},
        &.{},
    );
    try iterate.inner().entry.addOperation(call.op);
    const yielded: [32]*ir.Value = @splat(row);
    try iterate.yield_(predicate, &.{iterate.carry(0)}, yielded[0..rows]);
    var outputs: [33]*ir.Value = undefined;
    for (outputs[0 .. rows + 1], 0..) |*output, index| output.* = iterate.result(index);
    try function.return_(outputs[0 .. rows + 1]);
    try function.finish();
    return builder.finish();
}

fn checkZeroTripResults(root: *ir.Operation, rows: usize) !void {
    try testing.expectEqual(@as(usize, 0), ir.inspection.countOperationsNamed(root, "func.call"));
    try testing.expectEqual(
        @as(usize, 0),
        ir.inspection.countOperationsNamed(root, AccyDialect.IterateOp.operation_name),
    );
    const module_body = root.getRegion(0).?.getEntryBlock().?;
    const function = ir.inspection.functionByNameInBlock(module_body, "zero_trip").?;
    const block = function.getRegion(0).?.getEntryBlock().?;
    const ret = findOpNamedInBlock(block, "func.return").?;
    try testing.expectEqual(block.getArgument(0).?, ret.getOperand(0).?);
    try testing.expectEqual(rows + 1, ret.getNumOperands());
    for (ret.getOperandValues()[1..]) |value| {
        const definition = value.getDefiningOp().?;
        const constant = AccyDialect.ConstantOp{ .op = @ptrCast(@alignCast(definition)) };
        try testing.expectEqual(@as(usize, 0), constant.getPayload().?.len);
    }
}
