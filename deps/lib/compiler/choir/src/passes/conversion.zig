const std = @import("std");
const alloc_observe = @import("alloc_observe");
const alloc_arena = @import("alloc_arena");
const alloc_phase = @import("alloc_phase");
const ir = @import("core");
const rewrite = ir.rewrite;
const pass_model = @import("pass/root.zig");

pub const Legality = enum {
    legal,
    recursively_legal,
    dynamic,
    illegal,
    unknown,
};

pub const ConversionTarget = struct {
    allocator: std.mem.Allocator,

    legal_ops: std.StringHashMap(void),

    dynamic_ops: std.StringHashMap(*const fn (*ir.Operation) bool),

    recursively_legal_ops: std.StringHashMap(void),

    illegal_ops: std.StringHashMap(void),

    legal_dialects: std.StringHashMap(void),

    recursively_legal_dialects: std.StringHashMap(void),

    illegal_dialects: std.StringHashMap(void),

    pub fn init(allocator: std.mem.Allocator) ConversionTarget {
        return .{
            .allocator = allocator,
            .legal_ops = std.StringHashMap(void).init(allocator),
            .dynamic_ops = std.StringHashMap(*const fn (*ir.Operation) bool).init(allocator),
            .recursively_legal_ops = std.StringHashMap(void).init(allocator),
            .illegal_ops = std.StringHashMap(void).init(allocator),
            .legal_dialects = std.StringHashMap(void).init(allocator),
            .recursively_legal_dialects = std.StringHashMap(void).init(allocator),
            .illegal_dialects = std.StringHashMap(void).init(allocator),
        };
    }

    pub fn deinit(self: *ConversionTarget) void {
        self.legal_ops.deinit();
        self.dynamic_ops.deinit();
        self.recursively_legal_ops.deinit();
        self.illegal_ops.deinit();
        self.legal_dialects.deinit();
        self.recursively_legal_dialects.deinit();
        self.illegal_dialects.deinit();
    }

    pub fn addLegalOp(self: *ConversionTarget, op_name: []const u8) !void {
        try self.legal_ops.put(op_name, {});
    }

    pub fn addDynamicallyLegalOp(
        self: *ConversionTarget,
        op_name: []const u8,
        predicate: *const fn (*ir.Operation) bool,
    ) !void {
        try self.dynamic_ops.put(op_name, predicate);
    }

    pub fn addRecursivelyLegalOp(self: *ConversionTarget, op_name: []const u8) !void {
        try self.recursively_legal_ops.put(op_name, {});
    }

    pub fn addIllegalOp(self: *ConversionTarget, op_name: []const u8) !void {
        try self.illegal_ops.put(op_name, {});
    }

    pub fn addLegalDialect(self: *ConversionTarget, dialect_name: []const u8) !void {
        try self.legal_dialects.put(dialect_name, {});
    }

    pub fn addRecursivelyLegalDialect(self: *ConversionTarget, dialect_name: []const u8) !void {
        try self.recursively_legal_dialects.put(dialect_name, {});
    }

    pub fn addIllegalDialect(self: *ConversionTarget, dialect_name: []const u8) !void {
        try self.illegal_dialects.put(dialect_name, {});
    }

    pub fn getOpLegality(self: *const ConversionTarget, op: *ir.Operation) Legality {
        const op_name = op.name.name;

        if (self.illegal_ops.contains(op_name)) {
            return .illegal;
        }
        if (self.legal_ops.contains(op_name)) {
            return .legal;
        }
        if (self.recursively_legal_ops.contains(op_name)) {
            return .recursively_legal;
        }
        if (self.dynamic_ops.get(op_name)) |predicate| {
            return if (predicate(op)) .legal else .illegal;
        }

        const dialect_name = op.name.getDialectNamespace();
        if (self.illegal_dialects.contains(dialect_name)) {
            return .illegal;
        }
        if (self.legal_dialects.contains(dialect_name)) {
            return .legal;
        }
        if (self.recursively_legal_dialects.contains(dialect_name)) {
            return .recursively_legal;
        }

        return .unknown;
    }

    pub fn isRecursivelyLegal(self: *const ConversionTarget, op: *ir.Operation) bool {
        return self.getOpLegality(op) == .recursively_legal;
    }

    pub fn isLegal(self: *const ConversionTarget, op: *ir.Operation) bool {
        const legality = self.getOpLegality(op);
        return legality == .legal or legality == .recursively_legal or legality == .unknown;
    }

    pub fn isIllegal(self: *const ConversionTarget, op: *ir.Operation) bool {
        return self.getOpLegality(op) == .illegal;
    }
};

pub const ConversionResult = pass_model.PassResult;

pub const ConversionOptions = struct {
    type_converter: ?*const rewrite.TypeConverter = null,
    allow_unknown_ops: ?bool = null,
    max_iterations: u32 = 100,
};

pub fn applyPartialConversion(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    op: *ir.Operation,
    target: *const ConversionTarget,
    patterns: *rewrite.RewritePatternSet,
) ConversionResult {
    return applyPartialConversionWithOptions(allocator, ir_ctx, op, target, patterns, .{});
}

pub fn applyPartialConversionWithOptions(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    op: *ir.Operation,
    target: *const ConversionTarget,
    patterns: *rewrite.RewritePatternSet,
    options: ConversionOptions,
) ConversionResult {
    patterns.seal() catch |err| return pass_model.failure(err, op, "sealing the partial conversion's patterns");
    var rewriter = rewrite.PatternRewriter.initWithTypeConverter(allocator, ir_ctx, options.type_converter);
    defer rewriter.deinit();

    return runConversion(&rewriter, op, target, patterns, false, options);
}

pub fn applyFullConversion(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    op: *ir.Operation,
    target: *const ConversionTarget,
    patterns: *rewrite.RewritePatternSet,
) ConversionResult {
    return applyFullConversionWithOptions(allocator, ir_ctx, op, target, patterns, .{});
}

pub fn applyFullConversionWithOptions(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    op: *ir.Operation,
    target: *const ConversionTarget,
    patterns: *rewrite.RewritePatternSet,
    options: ConversionOptions,
) ConversionResult {
    patterns.seal() catch |err| return pass_model.failure(err, op, "sealing the full conversion's patterns");
    var rewriter = rewrite.PatternRewriter.initWithTypeConverter(allocator, ir_ctx, options.type_converter);
    defer rewriter.deinit();

    return runConversion(&rewriter, op, target, patterns, true, options);
}

const OperationSnapshotFacts = struct {
    context_operation_count: usize,
};

const OperationSnapshotLimits = struct {
    root_op: *ir.Operation,
    target: ?*const ConversionTarget,
    facts: OperationSnapshotFacts,

    fn inspect(
        root_op: *ir.Operation,
        target: ?*const ConversionTarget,
    ) OperationSnapshotLimits {
        return .{
            .root_op = root_op,
            .target = target,
            .facts = .{
                .context_operation_count = root_op.getContext().operationCount(),
            },
        };
    }
};

const OperationSnapshotCapacity = struct {
    facts: OperationSnapshotFacts,
    pointer_count: usize,
    storage_bytes: usize,

    pub fn derive(
        limits: OperationSnapshotLimits,
    ) error{CapacityOverflow}!OperationSnapshotCapacity {
        const storage_bytes = std.math.mul(
            usize,
            limits.facts.context_operation_count,
            @sizeOf(*ir.Operation),
        ) catch return error.CapacityOverflow;
        return .{
            .facts = limits.facts,
            .pointer_count = limits.facts.context_operation_count,
            .storage_bytes = storage_bytes,
        };
    }
};

pub const OperationSnapshot = struct {
    pub const claim: alloc_phase.capacity.Declaration = .{
        .source = .{
            .id = "choir.conversion_initial_snapshot",
            .kind = .phase_static,
            .limit_source = .caller,
            .storage = .{
                .covered = &.{
                    .{
                        .id = "one_pointer_slot_per_operation_tracked_by_the_root_166d4a84fb6a",
                        .lifetime = .steady,
                        .detail = "one pointer slot per operation tracked by the root Context at snapshot admission",
                    },
                },
                .excluded = &.{
                    "rewrite-created operation extension storage and pattern-rewriter state",
                    "borrowed IR, conversion targets, callbacks, and Context registry storage",
                },
            },
            .capacity = .{
                .inputs = &.{
                    alloc_phase.capacity.bindInput(Limits, "facts_context_operation_count", "facts.context_operation_count"),
                },
                .type_selectors = &.{
                    alloc_phase.capacity.bindType(*ir.Operation, "operation"),
                },
                .nodes = &.{
                    .{ .input = 0 },
                    .{ .scale = .{ .node = 0, .coefficient = .{ .size_of_concrete_type = 0 } } },
                },
                .assertions = &.{.{
                    .scope = .closure_total,
                    .measure = .retained,
                    .relation = .exact,
                    .expression = 1,
                }},
            },
            .overload = .{
                .kind = .reject_before_seal,
                .detail = "byte overflow, OOM, foreign-Context nesting, or snapshot capacity exhaustion rejects before conversion mutation and leaves admission retryable",
            },
            .risks = .{
                .transitive = .{
                    .status = .open,
                    .detail = "recursive Operation.walk has no machine-closed call-graph or nesting certificate",
                },
                .foreign = .{
                    .status = .open,
                    .detail = "recursive-legality lookup may invoke a caller-provided dynamic legality predicate",
                },
            },
            .obligations = &.{
                .{ .key = "conversion_snapshot_capacity_capacity_model", .role = .capacity_model },
                .{ .key = "conversion_snapshot_capacity_overload", .role = .overload },
                .{ .key = "conversion_snapshot_sealed_reuse_transitive_risk", .role = .transitive_risk },
                .{ .key = "conversion_snapshot_sealed_reuse_foreign_risk", .role = .foreign_risk },
                .{ .key = "conversion_snapshot_context", .role = .overload },
                .{ .key = "conversion_snapshot_oom_retry", .role = .overload },
            },
        },
        .bindings = .{
            .owner = @This(),
            .seal = .{
                .family = alloc_phase.capacity.selector(@This().activate),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
            .teardown = .{
                .family = alloc_phase.capacity.selector(@This().deinit),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
        },
    };

    phase: alloc_phase.capacity.Phase,
    capacity: OperationSnapshotCapacity,
    storage: []*ir.Operation,
    operation_count: usize,

    pub const Limits = OperationSnapshotLimits;
    pub const Capacity = OperationSnapshotCapacity;

    const FillContext = struct {
        root_context: *ir.Context,
        target: ?*const ConversionTarget,
        storage: []*ir.Operation,
        operation_count: usize,

        fn visit(
            self: *FillContext,
            op: *ir.Operation,
        ) error{ SnapshotCapacityExceeded, ForeignOperationContext }!ir.WalkResult {
            if (op.getContext() != self.root_context) {
                return error.ForeignOperationContext;
            }
            if (self.operation_count >= self.storage.len) {
                return error.SnapshotCapacityExceeded;
            }
            self.storage[self.operation_count] = op;
            self.operation_count = std.math.add(
                usize,
                self.operation_count,
                1,
            ) catch unreachable;
            if (self.target) |target| {
                if (target.isRecursivelyLegal(op)) return .skip;
            }
            return .advance;
        }
    };

    pub fn init(
        allocator: std.mem.Allocator,
        limits: OperationSnapshotLimits,
    ) !OperationSnapshot {
        const capacity = try OperationSnapshotCapacity.derive(limits);
        const storage = try allocator.alloc(*ir.Operation, capacity.pointer_count);
        errdefer allocator.free(storage);

        var fill = FillContext{
            .root_context = limits.root_op.getContext(),
            .target = limits.target,
            .storage = storage,
            .operation_count = 0,
        };
        const result = try limits.root_op.walk(
            .{ .order = .pre_order },
            &fill,
            FillContext.visit,
        );
        std.debug.assert(result == .advance);

        const snapshot = OperationSnapshot{
            .phase = .initialization,
            .capacity = capacity,
            .storage = storage,
            .operation_count = fill.operation_count,
        };
        snapshot.assertInvariant();
        return snapshot;
    }

    pub fn activate(self: *OperationSnapshot) void {
        if (self.phase != .initialization) {
            @panic("conversion operation snapshot activation is one-way");
        }
        self.phase = .steady;
        self.assertInvariant();
    }

    fn operations(self: *const OperationSnapshot) []const *ir.Operation {
        if (self.phase != .steady) {
            @panic("conversion operation snapshot is not active");
        }
        self.assertInvariant();
        return self.storage[0..self.operation_count];
    }

    pub fn deinit(
        self: *OperationSnapshot,
        allocator: std.mem.Allocator,
    ) void {
        if (self.phase == .teardown) {
            @panic("conversion operation snapshot teardown is terminal");
        }
        self.assertInvariant();
        self.phase = .teardown;
        allocator.free(self.storage);
        self.storage = undefined;
        self.operation_count = undefined;
    }

    fn assertInvariant(self: *const OperationSnapshot) void {
        std.debug.assert(self.phase != .teardown);
        std.debug.assert(self.storage.len == self.capacity.pointer_count);
        std.debug.assert(self.capacity.storage_bytes ==
            self.capacity.pointer_count * @sizeOf(*ir.Operation));
        std.debug.assert(self.operation_count <= self.storage.len);
    }
};

comptime {
    alloc_phase.capacity.requireAllocatorExactOwnerShape(OperationSnapshot);
}

fn collectNestedOps(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    target: ?*const ConversionTarget,
    worklist: *std.ArrayListUnmanaged(*ir.Operation),
) !void {
    var context = CollectNestedOpsContext{
        .allocator = allocator,
        .target = target,
        .worklist = worklist,
    };
    _ = try op.walk(.{ .order = .pre_order }, &context, CollectNestedOpsContext.visit);
}

const CollectNestedOpsContext = struct {
    allocator: std.mem.Allocator,
    target: ?*const ConversionTarget,
    worklist: *std.ArrayListUnmanaged(*ir.Operation),

    fn visit(self: *CollectNestedOpsContext, op: *ir.Operation) !ir.WalkResult {
        try self.worklist.append(self.allocator, op);
        if (self.target) |target| {
            if (target.isRecursivelyLegal(op)) return .skip;
        }
        return .advance;
    }
};

const ConversionWorklist = struct {
    initial: OperationSnapshot,
    created: std.ArrayListUnmanaged(*ir.Operation),

    fn init(
        allocator: std.mem.Allocator,
        root_op: *ir.Operation,
        target: ?*const ConversionTarget,
    ) !ConversionWorklist {
        var initial = try OperationSnapshot.init(
            allocator,
            OperationSnapshotLimits.inspect(root_op, target),
        );
        initial.activate();
        return .{
            .initial = initial,
            .created = .empty,
        };
    }

    fn deinit(
        self: *ConversionWorklist,
        allocator: std.mem.Allocator,
    ) void {
        self.created.deinit(allocator);
        self.initial.deinit(allocator);
    }

    fn len(self: *const ConversionWorklist) usize {
        return std.math.add(
            usize,
            self.initial.operations().len,
            self.created.items.len,
        ) catch unreachable;
    }

    fn get(
        self: *const ConversionWorklist,
        index: usize,
    ) *ir.Operation {
        const initial = self.initial.operations();
        std.debug.assert(index < self.len());
        if (index < initial.len) return initial[index];
        return self.created.items[index - initial.len];
    }

    fn appendNested(
        self: *ConversionWorklist,
        allocator: std.mem.Allocator,
        op: *ir.Operation,
        target: ?*const ConversionTarget,
    ) !void {
        try collectNestedOps(allocator, op, target, &self.created);
    }
};

fn opTypesLegal(op: *ir.Operation, converter: *const rewrite.TypeConverter) bool {
    for (op.operands.items) |operand| {
        if (!converter.isTypeLegal(operand.value.type)) return false;
    }

    for (op.results.items) |*result| {
        if (!converter.isTypeLegal(result.type)) return false;
    }

    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            for (block.arguments.items) |arg| {
                if (!converter.isTypeLegal(arg.type)) return false;
            }
        }
    }

    return true;
}

fn resolveAllowUnknownOps(options: ConversionOptions, require_full: bool) bool {
    return options.allow_unknown_ops orelse !require_full;
}

fn isOpLegal(target: *const ConversionTarget, op: *ir.Operation, options: ConversionOptions, allow_unknown_ops: bool) bool {
    const legality = target.getOpLegality(op);
    const base_legal = switch (legality) {
        .legal => true,
        .recursively_legal => true,
        .illegal => false,
        .unknown => allow_unknown_ops,
        .dynamic => allow_unknown_ops,
    };
    if (!base_legal) return false;

    if (options.type_converter) |converter| {
        if (!opTypesLegal(op, converter)) return false;
    }

    return true;
}

fn mustLegalizeOp(target: *const ConversionTarget, op: *ir.Operation, allow_unknown_ops: bool, require_full: bool) bool {
    if (require_full) return true;
    return switch (target.getOpLegality(op)) {
        .illegal => true,
        .unknown, .dynamic => !allow_unknown_ops,
        .legal, .recursively_legal => false,
    };
}

fn runConversion(
    rewriter: *rewrite.PatternRewriter,
    root_op: *ir.Operation,
    target: *const ConversionTarget,
    patterns: *const rewrite.RewritePatternSet,
    require_full: bool,
    options: ConversionOptions,
) ConversionResult {
    var worklist = ConversionWorklist.init(
        rewriter.allocator,
        root_op,
        target,
    ) catch |err| return pass_model.failure(err, root_op, "collecting the conversion's worklist");
    defer worklist.deinit(rewriter.allocator);

    var changed = true;
    var iterations: u32 = 0;
    const max_iterations: u32 = if (options.max_iterations == 0) std.math.maxInt(u32) else options.max_iterations;
    const allow_unknown_ops = resolveAllowUnknownOps(options, require_full);

    while (changed and iterations < max_iterations) {
        changed = false;
        iterations += 1;

        const initial_worklist_len = worklist.len();

        var i: usize = 0;
        while (i < initial_worklist_len) {
            const op = worklist.get(i);

            if (rewriter.isScheduledForErase(op)) {
                i += 1;
                continue;
            }

            if (isOpLegal(target, op, options, allow_unknown_ops)) {
                i += 1;
                continue;
            }

            var pattern_applied = false;
            for (patterns.getMatchingPatterns(op)) |pattern| {
                if (pattern.matchesAfterRoot(op)) {
                    const created_before = rewriter.created_ops.items.len;

                    const result = blk: {
                        var guard = rewriter.insertionGuard();
                        defer guard.deinit();
                        rewriter.setInsertionPointBefore(op);
                        break :blk pattern.apply(op, rewriter);
                    };
                    if (result == .success) {
                        pattern_applied = true;
                        changed = true;

                        for (rewriter.created_ops.items[created_before..]) |new_op| {
                            worklist.appendNested(
                                rewriter.allocator,
                                new_op,
                                target,
                            ) catch |err| return pass_model.failure(err, new_op, "scheduling a created operation for conversion");
                        }
                        break;
                    }
                }
            }

            if (!pattern_applied and mustLegalizeOp(target, op, allow_unknown_ops, require_full)) {
                return pass_model.failure(error.IllegalOperation, op, "legalizing an operation no pattern converts");
            }

            i += 1;
        }
    }

    const hit_iteration_limit = changed and iterations >= max_iterations;
    if (require_full and hit_iteration_limit) {
        var work_index: usize = 0;
        while (work_index < worklist.len()) : (work_index += 1) {
            const work_op = worklist.get(work_index);
            if (rewriter.isScheduledForErase(work_op)) continue;
            if (!isOpLegal(target, work_op, options, allow_unknown_ops)) return pass_model.failureExceeding(
                error.IllegalOperation,
                work_op,
                "legalizing within the conversion's iteration limit",
                .{ .bound = "conversion iterations", .limit = max_iterations, .in_use = iterations, .request = 1 },
            );
        }
    }

    rewriter.finalize(root_op);
    return .success;
}

pub const GreedyRewriteStrictness = enum {
    existing_ops,
    existing_and_new_ops,
};

pub const GreedyRewriteConfig = struct {
    max_iterations: u32 = 10,
    max_rewrites: u32 = 0,
    strictness: GreedyRewriteStrictness = .existing_and_new_ops,
};

const GreedyRewriteTermination = enum {
    converged,
    iteration_limit,
    rewrite_limit,
    invalid_context,
    invalid_patterns,
};

pub const GreedyRewriteResult = struct {
    termination: Termination,
    changed: bool = false,
    iterations: u32 = 0,
    rewrites: u32 = 0,

    pub const Termination: type = GreedyRewriteTermination;
};

const GreedyRewriteIterationStorage = struct {
    pub const inline_bytes: usize = 2 * 1024;

    buffer: [inline_bytes]u8 = undefined,
    fallback_allocator: std.mem.Allocator,
    stack_fallback: alloc_observe.buffer.First = undefined,

    fn init(fallback_allocator: std.mem.Allocator) GreedyRewriteIterationStorage {
        return .{ .fallback_allocator = fallback_allocator };
    }

    fn allocator(self: *GreedyRewriteIterationStorage) std.mem.Allocator {
        self.stack_fallback = .init(&self.buffer, self.fallback_allocator);
        return self.stack_fallback.allocator();
    }
};

fn GreedyRewriteWalk(comptime PatternSource: type) type {
    return struct {
        source: *PatternSource,
        rewriter: *rewrite.PatternRewriter,
        creation_boundary: u31,
        rewrite_limit: u32,
        rewrites: *u32,
        changed: bool = false,
        limit_reached: bool = false,
        invalid_context: bool = false,

        const Self = @This();

        fn visit(self: *Self, op: *ir.Operation) ir.WalkResult {
            if (op.getContext() != self.rewriter.ir_ctx) {
                self.invalid_context = true;
                return .interrupt;
            }
            if (!op.createdBefore(self.creation_boundary)) return .skip;
            if (self.rewriter.isScheduledForErase(op)) return .skip;

            const before = op.prev_op;
            if (self.source.applyFirstMatchingPattern(op, self.rewriter)) {
                self.changed = true;
                self.rewrites.* += 1;
                if (self.rewrites.* >= self.rewrite_limit) {
                    self.limit_reached = true;
                    return .interrupt;
                }
                if (self.rewriter.isScheduledForErase(op)) {
                    return if (self.reach(op, before)) .skip else .interrupt;
                }
            }
            return .advance;
        }

        fn reach(self: *Self, op: *ir.Operation, before: ?*ir.Operation) bool {
            const block = op.parent_block orelse return true;
            var placed: ?*ir.Operation = if (before) |earlier|
                earlier.next_op
            else
                @ptrCast(@alignCast(block.operations.head));
            while (placed) |moved| {
                if (moved == op) return true;
                placed = moved.next_op;
                if (!self.apply(moved)) return false;
            }
            return true;
        }

        fn apply(self: *Self, op: *ir.Operation) bool {
            const result = op.walk(.{ .order = .pre_order }, self, visit) catch unreachable;
            return result == .advance;
        }

        fn assertInterrupted(self: *const Self) void {
            if (self.limit_reached) return;
            std.debug.assert(self.invalid_context);
        }
    };
}

pub fn applyPatternsGreedily(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    root_op: *ir.Operation,
    patterns: *rewrite.RewritePatternSet,
    config: GreedyRewriteConfig,
) GreedyRewriteResult {
    patterns.seal() catch return .{ .termination = .invalid_patterns };

    return applyPatternsGreedilyFromSource(
        allocator,
        ir_ctx,
        root_op,
        patterns,
        config,
    );
}

pub fn applyPatternsGreedilyFromSource(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    root_op: *ir.Operation,
    source: anytype,
    config: GreedyRewriteConfig,
) GreedyRewriteResult {
    const PatternSource = @TypeOf(source.*);
    const Walk = GreedyRewriteWalk(PatternSource);
    const iteration_limit = if (config.max_iterations == 0) std.math.maxInt(u32) else config.max_iterations;
    const rewrite_limit = if (config.max_rewrites == 0) std.math.maxInt(u32) else config.max_rewrites;

    var result = GreedyRewriteResult{ .termination = .iteration_limit };
    var waiting: Waiting = .{};
    defer waiting.deinit(allocator);

    while (result.iterations < iteration_limit) {
        result.iterations += 1;
        if (!sweepGreedily(Walk, allocator, ir_ctx, root_op, source, config, rewrite_limit, &result, &waiting)) {
            return result;
        }
        if (!revisitWaiting(allocator, ir_ctx, root_op, source, rewrite_limit, &result, &waiting)) {
            return result;
        }
        if (result.termination == .converged) return result;
    }

    return result;
}

fn sweepGreedily(
    comptime Walk: type,
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    root_op: *ir.Operation,
    source: anytype,
    config: GreedyRewriteConfig,
    rewrite_limit: u32,
    result: *GreedyRewriteResult,
    waiting: *Waiting,
) bool {
    var rewrite_storage = GreedyRewriteIterationStorage.init(allocator);
    var rewriter = rewrite.PatternRewriter.init(rewrite_storage.allocator(), ir_ctx);
    defer rewriter.deinit();
    defer rewriter.finalize(root_op);

    const process_new_ops = config.strictness == .existing_and_new_ops;
    var walk = Walk{
        .source = source,
        .rewriter = &rewriter,
        .creation_boundary = ir_ctx.operationCreationBoundary(),
        .rewrite_limit = rewrite_limit,
        .rewrites = &result.rewrites,
    };
    if (!walk.apply(root_op)) {
        walk.assertInterrupted();
        result.changed = result.changed or walk.changed;
        result.termination = if (walk.limit_reached) .rewrite_limit else .invalid_context;
        return false;
    }

    if (process_new_ops) {
        var created_index: usize = 0;
        while (created_index < rewriter.created_ops.items.len) : (created_index += 1) {
            walk.creation_boundary = ir_ctx.operationCreationBoundary();
            if (!walk.apply(rewriter.created_ops.items[created_index])) {
                walk.assertInterrupted();
                result.changed = result.changed or walk.changed;
                result.termination = if (walk.limit_reached) .rewrite_limit else .invalid_context;
                return false;
            }
        }
    }

    result.changed = result.changed or walk.changed;
    if (!walk.changed) result.termination = .converged;
    waiting.collect(allocator, &rewriter);
    return true;
}

fn revisitWaiting(
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    root_op: *ir.Operation,
    source: anytype,
    rewrite_limit: u32,
    result: *GreedyRewriteResult,
    waiting: *Waiting,
) bool {
    while (waiting.count() > 0) {
        var rewrite_storage = GreedyRewriteIterationStorage.init(allocator);
        var rewriter = rewrite.PatternRewriter.init(rewrite_storage.allocator(), ir_ctx);
        defer rewriter.deinit();
        defer rewriter.finalize(root_op);

        var index = waiting.count();
        while (index > 0) {
            index -= 1;
            const op = waiting.at(index);
            if (nestsWithScheduled(&rewriter, op)) continue;
            if (!source.applyFirstMatchingPattern(op, &rewriter)) continue;
            result.changed = true;
            result.rewrites += 1;
            if (result.rewrites >= rewrite_limit) {
                result.termination = .rewrite_limit;
                waiting.clear();
                return false;
            }
        }
        waiting.clear();
        waiting.collect(allocator, &rewriter);
    }
    return true;
}

const Waiting = struct {
    const inline_capacity = 64;

    held: [inline_capacity]*ir.Operation = undefined,
    held_count: usize = 0,
    spilled: std.ArrayListUnmanaged(*ir.Operation) = .empty,

    fn deinit(self: *Waiting, allocator: std.mem.Allocator) void {
        self.spilled.deinit(allocator);
    }

    fn count(self: *const Waiting) usize {
        return self.held_count + self.spilled.items.len;
    }

    fn at(self: *const Waiting, index: usize) *ir.Operation {
        if (index < self.held_count) return self.held[index];
        return self.spilled.items[index - self.held_count];
    }

    fn clear(self: *Waiting) void {
        self.held_count = 0;
        self.spilled.clearRetainingCapacity();
    }

    fn collect(
        self: *Waiting,
        allocator: std.mem.Allocator,
        rewriter: *const rewrite.PatternRewriter,
    ) void {
        for (rewriter.ops_to_erase.items) |erased| {
            const parent = erased.getParentOp() orelse continue;
            if (self.count() > 0 and self.at(self.count() - 1) == parent) continue;
            if (self.held_count < inline_capacity) {
                self.held[self.held_count] = parent;
                self.held_count += 1;
            } else {
                self.spilled.append(allocator, parent) catch return;
            }
        }
    }
};

fn nestsWithScheduled(rewriter: *const rewrite.PatternRewriter, op: *ir.Operation) bool {
    for (rewriter.ops_to_erase.items) |erased| {
        if (op.isAncestor(erased) or erased.isAncestor(op)) return true;
    }
    return false;
}

fn checkGreedyEraseIterationStorage(
    operation_count: usize,
    fail_index: usize,
    expected_allocations: usize,
    expected_allocated_bytes: usize,
    expected_failure: bool,
) !void {
    const testing = std.testing;
    const test_dialect = @import("dialects_fixture");

    var arena = alloc_arena.Arena.init(testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer ctx.deinit(allocator);
    try ctx.allowUnregistered();

    const module_op = try test_dialect.TestDialect.ModuleOp.create(
        &ctx,
        .unknown,
    );
    const module_block = module_op.getBodyBlock();
    var builder = ir.OperationBuilder.init(&ctx);
    for (0..operation_count) |_| {
        try module_block.addOperation(try builder.create(
            ir.Operation.State.init("test.source", .unknown),
        ));
    }

    var patterns = rewrite.RewritePatternSet.init(testing.allocator);
    defer patterns.deinit();
    try patterns.add(rewrite.RewritePattern.init(
        testRewriteSpec("test.source", 1),
        dummyRewrite,
    ));
    try patterns.seal();

    var failing = testing.FailingAllocator.init(
        testing.allocator,
        .{ .fail_index = fail_index },
    );
    const result = applyPatternsGreedily(
        failing.allocator(),
        &ctx,
        module_op.op,
        &patterns,
        .{},
    );
    try testing.expectEqual(.converged, result.termination);
    try testing.expect(result.changed);
    try testing.expectEqual(expected_allocations, failing.alloc_index);
    try testing.expectEqual(expected_allocated_bytes, failing.allocated_bytes);
    try testing.expectEqual(expected_failure, failing.has_induced_failure);
    var remaining = module_block.getOperations();
    try testing.expect(remaining.next() == null);
}

fn rewriteToLow(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    const state = ir.Operation.State.init("test.low", op.location);
    _ = rewriter.replaceOpWithNewOp(op, state) catch return .failure;
    return .success;
}

fn rewriteToHigh(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    const state = ir.Operation.State.init("test.high", op.location);
    _ = rewriter.replaceOpWithNewOp(op, state) catch return .failure;
    return .success;
}

fn matchNever(_: *ir.Operation) bool {
    return false;
}

fn rewriteAToB(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    const state = ir.Operation.State.init("test.b", op.location);
    _ = rewriter.replaceOpWithNewOp(op, state) catch return .failure;
    return .success;
}

fn rewriteBToC(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    const state = ir.Operation.State.init("test.c", op.location);
    _ = rewriter.replaceOpWithNewOp(op, state) catch return .failure;
    return .success;
}

fn rewriteInsertBeforeFutureOp(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    const middle = op.next_op orelse return .failure;
    const future = middle.next_op orelse return .failure;
    rewriter.setInsertionPointBefore(future);
    _ = rewriter.create(ir.Operation.State.init("test.new", op.location)) catch return .failure;
    rewriter.eraseOp(op) catch return .failure;
    return .success;
}

fn checkOperationSnapshotInitFailures(
    allocator: std.mem.Allocator,
    root_op: *ir.Operation,
) !void {
    var snapshot = try OperationSnapshot.init(
        allocator,
        OperationSnapshotLimits.inspect(root_op, null),
    );
    defer snapshot.deinit(allocator);
    snapshot.activate();
    try std.testing.expect(snapshot.operations().len > 0);
}

fn testRewriteSpec(root_op_name: []const u8, benefit: rewrite.PatternBenefit) rewrite.RewritePatternSpec {
    return .{ .name = root_op_name, .root_op_name = root_op_name, .benefit = benefit };
}

fn dummyRewrite(op: *ir.Operation, rewriter: *rewrite.PatternRewriter) rewrite.PatternResult {
    rewriter.eraseOp(op) catch return .failure;
    return .success;
}

fn expectRewriterBlockNames(block: *ir.Block, expected: []const []const u8) !void {
    var iter = block.getOperations();
    for (expected) |name| {
        const op = iter.next() orelse return error.TestExpectedOperation;
        try std.testing.expectEqualStrings(name, op.name.name);
    }
    try std.testing.expect(iter.next() == null);
}

fn checkGreedyTermination(
    config: GreedyRewriteConfig,
    termination: GreedyRewriteResult.Termination,
    iterations: u32,
    rewrites: u32,
) !void {
    const expected = GreedyRewriteResult{
        .termination = termination,
        .changed = true,
        .iterations = iterations,
        .rewrites = rewrites,
    };
    const fixture = @import("dialects_fixture");
    const allocator = std.testing.allocator;
    var context = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer context.deinit(allocator);
    try context.allowUnregistered();
    const module = try fixture.TestDialect.ModuleOp.create(&context, .unknown);
    const block = module.getBodyBlock();
    const source = try context.createOperation(ir.Operation.State.init("test.a", .unknown));
    try block.addOperation(source);
    var patterns = rewrite.RewritePatternSet.init(allocator);
    defer patterns.deinit();
    try patterns.add(rewrite.RewritePattern.init(testRewriteSpec("test.a", 1), rewriteAToB));
    try patterns.add(rewrite.RewritePattern.init(testRewriteSpec("test.b", 1), rewriteBToC));
    const result = applyPatternsGreedily(allocator, &context, module.op, &patterns, config);
    try std.testing.expectEqualDeep(expected, result);
    try expectRewriterBlockNames(block, if (expected.rewrites == 1) &.{"test.b"} else &.{"test.c"});
    const settled = applyPatternsGreedily(allocator, &context, module.op, &patterns, .{});
    try std.testing.expectEqualDeep(GreedyRewriteResult{
        .termination = .converged,
        .changed = expected.rewrites == 1,
        .iterations = if (expected.rewrites == 1) 2 else 1,
        .rewrites = if (expected.rewrites == 1) 1 else 0,
    }, settled);
}
