const std = @import("std");
const ir = @import("core");
const vocabulary = @import("work");
const passes = @import("../root.zig");
const subject = @import("root.zig");
const instrumentation = passes.instrumentation;

const textual_pipeline = passes.textual_pipeline;
const diagnostics = ir.diagnostics;
const AnalysisCache = subject.AnalysisCache;
const Pass = subject.Pass;
const PassContext = subject.PassContext;
const PassName = subject.PassName;
const PassFailureKind = subject.PassFailureKind;
const PassFailureReproducer = subject.PassFailureReproducer;
const PassInfo = instrumentation.PassInfo;
const PassInstrumentation = instrumentation.PassInstrumentation;
const PassInstrumentor = instrumentation.PassInstrumentor;
const PassManagerFixedPointResult = subject.PassManagerFixedPointResult;
const PassManagerRunOptions = subject.PassManagerRunOptions;
const PassManagerStats = subject.PassManagerStats;
const PassResult = subject.PassResult;
const PassVerifierFailure = subject.PassVerifierFailure;
const PipelineInfo = instrumentation.PipelineInfo;
const PassCause = subject.PassCause;
const PipelineFailure = subject.PipelineFailure;
const ReproducedCause = subject.ReproducedCause;
const RunResult = subject.RunResult;

const Step = union(enum) {
    proceed,
    stop: PipelineFailure,
};

fn stoppedKind(outcome: vocabulary.Outcome) ?PassFailureKind {
    return switch (outcome) {
        .running => null,
        .exhausted => .exhausted,
        .success, .rejected, .cancelled => .manager,
    };
}

fn stopAt(kind: PassFailureKind, op: *ir.Operation, pass_name: ?PassName) PipelineFailure {
    return .{
        .kind = kind,
        .pass_name = pass_name,
        .target_op_name = .of(op.name.name),
        .target_symbol_name = if (ir.SymbolTable.getSymbolName(op)) |name| .of(name) else null,
    };
}

fn causeAt(op: *ir.Operation, err: anyerror, message: []const u8) PassCause {
    return PassCause.of(.{ .err = err, .operation = op, .message = message });
}

fn managerFailure(op: *ir.Operation, err: anyerror, message: []const u8) Step {
    var stop = stopAt(.manager, op, null);
    stop.cause = causeAt(op, err, message);
    return .{ .stop = stop };
}

const PassVerifierConfig = struct {
    options: ir.verify.VerifyOptions,
    failure: *?PassVerifierFailure,

    fn verifyAfterPass(self: *PassVerifierConfig, info: PassInfo) ?anyerror {
        const op = info.target_op orelse return null;
        ir.verify.verifyOperation(op, self.options) catch |err| {
            self.failure.* = .{
                .pass_name = info.name,
                .target_op_name = op.name.name,
                .err = err,
            };
            return err;
        };
        return null;
    }
};

const PipelineRun = struct {
    op: *ir.Operation,
    ir_ctx: *ir.Context,
    analysis_cache: *AnalysisCache,
    stats: *PassManagerStats,
    instrumentor: ?*const PassInstrumentor,
    verifier: ?*PassVerifierConfig,
    options: PassManagerRunOptions,
    allocator: std.mem.Allocator,
};

const PassWork = struct {
    ledger: ?*vocabulary.AccountingV1,
    token: ?u32 = null,
    admitted: bool = true,
    refusal: anyerror = error.WorkExhausted,
    before: PassManagerStats,

    fn begin(pass: Pass, run: *PipelineRun) PassWork {
        var work = PassWork{
            .ledger = run.analysis_cache.accounting,
            .before = run.stats.*,
        };
        if (work.ledger) |ledger| {
            if (run.analysis_cache.allocation_failure.exhausted()) {
                ledger.fail(.exhausted);
                work.admitted = false;
                return work;
            }
        }
        work.token = subject.work.begin(work.ledger, .pass, pass.work_contract, .{
            .operation = run.op,
            .state = pass.state,
            .options = run.options,
        }) catch |err| {
            work.admitted = false;
            work.refusal = err;
            return work;
        };
        return work;
    }

    fn stopped(self: PassWork, run: *PipelineRun) ?PassFailureKind {
        const ledger = self.ledger orelse return null;
        if (run.analysis_cache.allocation_failure.exhausted()) ledger.fail(.exhausted);
        return stoppedKind(ledger.view().outcome);
    }

    fn finish(self: PassWork, succeeded: bool, after: PassManagerStats) void {
        const ledger = self.ledger orelse return;
        const counters = vocabulary.Counters{
            .pass_runs = after.pass_runs - self.before.pass_runs,
            .passes_modified = after.passes_modified - self.before.passes_modified,
        };
        if (self.token) |token| {
            if (!succeeded) ledger.fail(.rejected);
            ledger.finish(token, if (succeeded) .success else .rejected, .{
                .counters = counters,
            }) catch ledger.fail(.rejected);
        } else {
            ledger.observeCounters(counters) catch ledger.fail(.rejected);
            if (!succeeded) ledger.fail(.rejected);
        }
    }
};

pub const PipelineEntry = union(enum) {
    pass: Pass,
    nested: *OpPassManager,
};

pub const OpPassManagerTargetKind = enum {
    root,
    any,
    op,
};

pub const OpPassManager = struct {
    allocator: std.mem.Allocator,
    target_op_name: ?[]const u8,
    target_key: ?ir.interfaces.OperationNameKey,
    target_kind: OpPassManagerTargetKind,
    pipeline: std.ArrayListUnmanaged(PipelineEntry),
    nested_managers: std.ArrayListUnmanaged(*OpPassManager),
    parent: ?*OpPassManager,

    pub fn init(allocator: std.mem.Allocator, target_op_name: ?[]const u8) OpPassManager {
        return initWithTarget(
            allocator,
            if (target_op_name == null) .root else .op,
            target_op_name,
        );
    }

    pub fn initAny(allocator: std.mem.Allocator) OpPassManager {
        return initWithTarget(allocator, .any, null);
    }

    pub fn initWithTarget(
        allocator: std.mem.Allocator,
        target_kind: OpPassManagerTargetKind,
        target_op_name: ?[]const u8,
    ) OpPassManager {
        return .{
            .allocator = allocator,
            .target_op_name = target_op_name,
            .target_key = if (target_op_name) |name| .of(name) else null,
            .target_kind = target_kind,
            .pipeline = .empty,
            .nested_managers = .empty,
            .parent = null,
        };
    }

    pub fn deinit(self: *OpPassManager) void {
        for (self.nested_managers.items) |nested| {
            nested.deinit();
            self.allocator.destroy(nested);
        }
        for (self.pipeline.items) |*entry| {
            switch (entry.*) {
                .pass => |*pass| pass.deinit(self.allocator),
                .nested => {},
            }
        }
        self.nested_managers.deinit(self.allocator);
        self.pipeline.deinit(self.allocator);
    }

    pub fn addPass(self: *OpPassManager, pass: Pass) !void {
        if (!pass.validRerunContract()) return error.InvalidPassRerunContract;
        try self.pipeline.append(self.allocator, .{ .pass = pass });
    }

    pub fn nest(self: *OpPassManager, op_name: []const u8) !*OpPassManager {
        const nested = try self.allocator.create(OpPassManager);
        nested.* = OpPassManager.init(self.allocator, op_name);
        nested.parent = self;

        try self.nested_managers.append(self.allocator, nested);
        try self.pipeline.append(self.allocator, .{ .nested = nested });

        return nested;
    }

    pub fn nestAny(self: *OpPassManager) !*OpPassManager {
        const nested = try self.allocator.create(OpPassManager);
        nested.* = OpPassManager.initAny(self.allocator);
        nested.parent = self;

        try self.nested_managers.append(self.allocator, nested);
        try self.pipeline.append(self.allocator, .{ .nested = nested });

        return nested;
    }

    pub fn collectDependentDialects(
        self: *const OpPassManager,
        allocator: std.mem.Allocator,
        names: *std.ArrayListUnmanaged([]const u8),
    ) !void {
        for (self.pipeline.items) |entry| {
            switch (entry) {
                .pass => |pass| {
                    for (pass.dependent_dialects) |dialect_name| {
                        try appendDependentDialectName(allocator, names, dialect_name);
                    }
                },
                .nested => |nested_pm| try nested_pm.collectDependentDialects(allocator, names),
            }
        }
    }

    fn matchesOp(self: *const OpPassManager, op: *ir.Operation) bool {
        return switch (self.target_kind) {
            .root, .any => true,
            .op => op.name.isNamedKey(self.target_key.?, self.target_op_name.?),
        };
    }

    fn matchesScheduledOp(
        self: *const OpPassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
    ) bool {
        return switch (self.target_kind) {
            .root => true,
            .op => self.matchesOp(op),
            .any => self.isRegisteredIsolatedTarget(op, ir_ctx),
        };
    }

    fn canRunOnTarget(
        self: *const OpPassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
    ) bool {
        if (self.target_kind == .root) return true;
        if (self.target_kind == .any) return self.isRegisteredIsolatedTarget(op, ir_ctx);
        const info = op.name.getRegisteredInfo() orelse
            ir_ctx.lookupOperation(op.name.name) orelse return false;
        return info.hasTraitId(ir.traits.IsolatedFromAbove.id);
    }

    fn isRegisteredIsolatedTarget(
        _: *const OpPassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
    ) bool {
        const info = op.name.getRegisteredInfo() orelse
            ir_ctx.lookupOperation(op.name.name) orelse return false;
        return info.hasTraitId(ir.traits.IsolatedFromAbove.id);
    }

    fn instrumentationTargetName(self: *const OpPassManager) ?[]const u8 {
        return switch (self.target_kind) {
            .root => null,
            .any => "any",
            .op => self.target_op_name,
        };
    }

    pub fn runOnOperation(
        self: *OpPassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
        analysis_cache: *AnalysisCache,
        stats: *PassManagerStats,
        instrumentor: ?*const PassInstrumentor,
        verifier: ?*PassVerifierConfig,
        options: PassManagerRunOptions,
        run_allocator: std.mem.Allocator,
    ) Step {
        if (!self.matchesScheduledOp(op, ir_ctx)) {
            return .proceed;
        }

        const pipeline_info = PipelineInfo{
            .target_op_name = self.instrumentationTargetName(),
            .depth = self.getNestingDepth(),
        };

        if (instrumentor) |inst| {
            inst.runBeforePipeline(pipeline_info, op);
        }

        if (!self.canRunOnTarget(op, ir_ctx)) {
            if (instrumentor) |inst| {
                inst.runAfterPipeline(pipeline_info, op, true);
            }
            var stop = stopAt(.target, op, null);
            stop.cause = causeAt(op, error.TargetNotIsolated, "running a nested pipeline on an operation not isolated from above");
            return .{ .stop = stop };
        }

        var run = PipelineRun{
            .op = op,
            .ir_ctx = ir_ctx,
            .analysis_cache = analysis_cache,
            .stats = stats,
            .instrumentor = instrumentor,
            .verifier = verifier,
            .options = options,
            .allocator = run_allocator,
        };
        const result = self.runPipelineEntries(&run);
        if (instrumentor) |inst| {
            inst.runAfterPipeline(pipeline_info, op, result == .stop);
        }
        return result;
    }

    fn runPipelineEntries(self: *const OpPassManager, run: *PipelineRun) Step {
        var revision_start: usize = 0;

        for (self.pipeline.items, 0..) |entry, entry_index| {
            const result = switch (entry) {
                .pass => |pass| self.runPassEntry(
                    pass,
                    entry_index,
                    &revision_start,
                    run,
                ),
                .nested => |nested_pm| runNestedEntry(
                    nested_pm,
                    entry_index,
                    &revision_start,
                    run,
                ),
            };
            if (result == .stop) return result;
        }
        return .proceed;
    }

    fn runPassEntry(
        self: *const OpPassManager,
        pass: Pass,
        entry_index: usize,
        revision_start: *usize,
        run: *PipelineRun,
    ) Step {
        if (run.analysis_cache.accounting == null and
            self.hasRerunIdentity(pass, revision_start.*, entry_index))
        {
            run.stats.passes_skipped += 1;
            return .proceed;
        }

        const pass_info = PassInfo{
            .name = pass.name.slice(),
            .description = pass.description,
            .target_op = run.op,
            .mutation_scope = pass.mutation_scope,
        };
        if (run.instrumentor) |inst| inst.runBeforePass(pass_info);

        var ctx = PassContext.initWithInstrumentorAndOptions(
            run.op,
            run.ir_ctx,
            run.allocator,
            run.analysis_cache,
            run.instrumentor,
            run.options,
        );
        ctx.pass_info = pass_info;
        defer ctx.deinit();

        const work = PassWork.begin(pass, run);
        var succeeded = false;
        defer work.finish(succeeded, run.stats.*);
        const native: PassResult = if (work.admitted)
            pass.run(&ctx)
        else
            ctx.fail(work.refusal, null, "admitting the pass's work");
        const cause: ?PassCause = switch (native) {
            .success => null,
            .failure => |failure| PassCause.of(failure),
        };
        if (work.admitted) run.stats.pass_runs += 1;
        if (ctx.modified) {
            run.stats.passes_modified += 1;
            run.analysis_cache.invalidate(&ctx.preserved);
            revision_start.* = entry_index;
        }
        const ledger_kind = work.stopped(run);
        const kind: ?PassFailureKind = if (ledger_kind == .exhausted)
            .exhausted
        else if (!work.admitted)
            .manager
        else if (cause != null)
            .pass
        else
            ledger_kind;
        if (kind) |stopped_kind| {
            run.stats.pass_failures += 1;
            const reported = cause orelse PassCause.named(
                if (stopped_kind == .exhausted) error.WorkExhausted else error.WorkRejected,
                "accounting the pass's work",
            );
            if (run.instrumentor) |inst| inst.runAfterPassFailed(pass_info, reported);
            var stop = stopAt(stopped_kind, run.op, pass.name);
            stop.cause = reported;
            return .{ .stop = stop };
        }

        if (run.instrumentor) |inst| inst.runAfterPass(pass_info, ctx.modified);
        const verified = verifyPass(pass, pass_info, run);
        succeeded = verified == .proceed;
        return verified;
    }

    fn verifyPass(pass: Pass, pass_info: PassInfo, run: *PipelineRun) Step {
        const verifier = run.verifier orelse return .proceed;
        const err = verifier.verifyAfterPass(pass_info) orelse return .proceed;

        run.stats.verifier_failures += 1;
        var stop = stopAt(.verifier, run.op, pass.name);
        stop.verifier_error = err;
        return .{ .stop = stop };
    }

    fn runNestedEntry(
        nested: *OpPassManager,
        entry_index: usize,
        revision_start: *usize,
        run: *PipelineRun,
    ) Step {
        const modified_before = run.stats.passes_modified;
        const result = nested.walkAndRun(
            run.op,
            run.ir_ctx,
            run.analysis_cache,
            run.stats,
            run.instrumentor,
            run.verifier,
            run.options,
            run.allocator,
        );
        if (result == .stop) return result;
        if (run.stats.passes_modified != modified_before) {
            revision_start.* = entry_index + 1;
        }
        return .proceed;
    }

    fn hasRerunIdentity(
        self: *const OpPassManager,
        pass: Pass,
        revision_start: usize,
        entry_index: usize,
    ) bool {
        std.debug.assert(revision_start <= entry_index);
        std.debug.assert(entry_index <= self.pipeline.items.len);
        var previous_index = entry_index;
        while (previous_index > revision_start) {
            previous_index -= 1;
            switch (self.pipeline.items[previous_index]) {
                .pass => |previous| if (pass.sameRerunIdentity(previous)) return true,
                .nested => {},
            }
        }
        return false;
    }

    fn walkAndRun(
        self: *OpPassManager,
        root: *ir.Operation,
        ir_ctx: *ir.Context,
        analysis_cache: *AnalysisCache,
        stats: *PassManagerStats,
        instrumentor: ?*const PassInstrumentor,
        verifier: ?*PassVerifierConfig,
        options: PassManagerRunOptions,
        run_allocator: std.mem.Allocator,
    ) Step {
        if (self.canRunNestedTargetsParallel(instrumentor, verifier, options)) {
            const targets = self.collectMatchingTargets(root, ir_ctx) catch |err|
                return managerFailure(root, err, "collecting nested targets");
            defer if (targets.len != 0) self.allocator.free(targets);

            if (targets.len > 1) {
                return self.runTargetsParallel(
                    root,
                    targets,
                    ir_ctx,
                    stats,
                    verifier,
                    options,
                );
            }
        }
        return self.walkAndRunSerial(
            root,
            ir_ctx,
            analysis_cache,
            stats,
            instrumentor,
            verifier,
            options,
            run_allocator,
        );
    }

    fn walkAndRunSerial(
        self: *OpPassManager,
        root: *ir.Operation,
        ir_ctx: *ir.Context,
        analysis_cache: *AnalysisCache,
        stats: *PassManagerStats,
        instrumentor: ?*const PassInstrumentor,
        verifier: ?*PassVerifierConfig,
        options: PassManagerRunOptions,
        run_allocator: std.mem.Allocator,
    ) Step {
        for (root.regions.items) |*region| {
            var block_iter = region.getBlocks();
            while (block_iter.next()) |block| {
                var current_op: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
                while (current_op) |nested_op| {
                    if (self.matchesScheduledOp(nested_op, ir_ctx)) {
                        const result = self.runOnOperation(
                            nested_op,
                            ir_ctx,
                            analysis_cache,
                            stats,
                            instrumentor,
                            verifier,
                            options,
                            run_allocator,
                        );
                        if (result == .stop) return result;
                    }
                    const walk_result = self.walkAndRunSerial(
                        nested_op,
                        ir_ctx,
                        analysis_cache,
                        stats,
                        instrumentor,
                        verifier,
                        options,
                        run_allocator,
                    );
                    if (walk_result == .stop) return walk_result;
                    current_op = nested_op.next_op;
                }
            }
        }
        return .proceed;
    }

    fn canRunNestedTargetsParallel(
        self: *const OpPassManager,
        instrumentor: ?*const PassInstrumentor,
        verifier: ?*PassVerifierConfig,
        options: PassManagerRunOptions,
    ) bool {
        if (instrumentor != null) return false;
        _ = verifier;
        if (!options.requestsParallelism()) return false;
        return self.parallelReadOnlyPipeline();
    }

    fn parallelReadOnlyPipeline(self: *const OpPassManager) bool {
        for (self.pipeline.items) |entry| {
            switch (entry) {
                .pass => |pass| {
                    if (!pass.readOnly() or !pass.parallelStateSafe()) return false;
                },
                .nested => |nested_pm| if (!nested_pm.parallelReadOnlyPipeline()) return false,
            }
        }
        return true;
    }

    fn cloneForParallelTarget(
        self: *const OpPassManager,
        allocator: std.mem.Allocator,
    ) anyerror!OpPassManager {
        var cloned = OpPassManager.initWithTarget(
            allocator,
            self.target_kind,
            self.target_op_name,
        );
        errdefer cloned.deinit();

        for (self.pipeline.items) |entry| {
            switch (entry) {
                .pass => |pass| {
                    var pass_clone = try pass.cloneForParallelTarget(allocator);
                    var pass_registered = false;
                    errdefer if (!pass_registered) pass_clone.deinit(allocator);
                    try cloned.pipeline.append(allocator, .{ .pass = pass_clone });
                    pass_registered = true;
                },
                .nested => |nested_pm| {
                    const nested = try allocator.create(OpPassManager);
                    var nested_initialized = false;
                    var nested_registered = false;
                    errdefer if (!nested_registered) {
                        if (nested_initialized) nested.deinit();
                        allocator.destroy(nested);
                    };
                    nested.* = try nested_pm.cloneForParallelTarget(allocator);
                    nested_initialized = true;
                    nested.parent = &cloned;
                    try cloned.nested_managers.append(allocator, nested);
                    nested_registered = true;
                    try cloned.pipeline.append(allocator, .{ .nested = nested });
                },
            }
        }

        return cloned;
    }

    fn cloneParallelLanes(
        self: *const OpPassManager,
        allocator: std.mem.Allocator,
        lanes: []OpPassManager,
    ) anyerror!void {
        var cloned: usize = 0;
        errdefer for (lanes[0..cloned]) |*lane| lane.deinit();
        for (lanes) |*lane| {
            lane.* = try self.cloneForParallelTarget(allocator);
            cloned += 1;
            lane.refreshParentLinks(null);
        }
    }

    fn carriesClonedState(self: *const OpPassManager) bool {
        for (self.pipeline.items) |entry| switch (entry) {
            .pass => |pass| if (pass.state != null and pass.state_clone_fn != null) return true,
            .nested => |nested| if (nested.carriesClonedState()) return true,
        };
        return false;
    }

    fn refreshParallelState(
        self: *OpPassManager,
        original: *const OpPassManager,
        allocator: std.mem.Allocator,
    ) anyerror!void {
        std.debug.assert(self.pipeline.items.len == original.pipeline.items.len);
        for (self.pipeline.items, original.pipeline.items) |*entry, source| switch (entry.*) {
            .pass => |*pass| {
                if (source.pass.state == null) continue;
                const clone_fn = source.pass.state_clone_fn orelse continue;
                const fresh = try clone_fn(source.pass.state, allocator);
                if (pass.state_deinit_fn) |deinit_fn| deinit_fn(pass.state, allocator);
                pass.state = fresh;
            },
            .nested => |nested| try nested.refreshParallelState(source.nested, allocator),
        };
    }

    fn refreshParentLinks(self: *OpPassManager, parent: ?*OpPassManager) void {
        self.parent = parent;
        for (self.nested_managers.items) |nested| {
            nested.refreshParentLinks(self);
        }
    }

    fn collectMatchingTargets(
        self: *OpPassManager,
        root: *ir.Operation,
        ir_ctx: *ir.Context,
    ) ![]*ir.Operation {
        var targets: std.ArrayListUnmanaged(*ir.Operation) = .empty;
        errdefer targets.deinit(self.allocator);

        try self.collectMatchingTargetsInto(root, ir_ctx, &targets);
        return if (targets.items.len == 0)
            &.{}
        else
            try targets.toOwnedSlice(self.allocator);
    }

    fn collectMatchingTargetsInto(
        self: *OpPassManager,
        root: *ir.Operation,
        ir_ctx: *ir.Context,
        targets: *std.ArrayListUnmanaged(*ir.Operation),
    ) !void {
        for (root.regions.items) |*region| {
            var block_iter = region.getBlocks();
            while (block_iter.next()) |block| {
                var current_op: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
                while (current_op) |nested_op| {
                    if (self.matchesScheduledOp(nested_op, ir_ctx)) {
                        try targets.append(self.allocator, nested_op);
                    } else {
                        try self.collectMatchingTargetsInto(nested_op, ir_ctx, targets);
                    }
                    current_op = nested_op.next_op;
                }
            }
        }
    }

    fn runTargetsParallel(
        self: *OpPassManager,
        root: *ir.Operation,
        targets: []const *ir.Operation,
        ir_ctx: *ir.Context,
        stats: *PassManagerStats,
        verifier: ?*PassVerifierConfig,
        options: PassManagerRunOptions,
    ) Step {
        const worker_allocator = options.workerAllocator(self.allocator);
        const slots = self.allocator.alloc(ParallelTargetSlot, targets.len) catch |err|
            return managerFailure(root, err, "allocating parallel target slots");
        defer self.allocator.free(slots);
        for (slots) |*slot| slot.* = ParallelTargetSlot.init(worker_allocator);
        defer deinitParallelTargetSlots(slots);

        const lane_count = options.workerCount(targets.len);
        const lanes = self.allocator.alloc(OpPassManager, lane_count) catch |err|
            return managerFailure(root, err, "allocating parallel lanes");
        defer self.allocator.free(lanes);
        self.cloneParallelLanes(worker_allocator, lanes) catch |err|
            return managerFailure(root, err, "cloning the pipeline for parallel lanes");
        defer for (lanes) |*lane| lane.deinit();
        const fresh_state = self.carriesClonedState();
        const lanes_unused: []bool = if (fresh_state)
            self.allocator.alloc(bool, lane_count) catch |err|
                return managerFailure(root, err, "allocating parallel lane state")
        else
            &.{};
        defer if (fresh_state) self.allocator.free(lanes_unused);
        @memset(lanes_unused, true);

        var batch = ParallelTargetBatch{
            .manager = self,
            .allocator = worker_allocator,
            .ir_ctx = ir_ctx,
            .targets = targets,
            .verifier = verifier,
            .options = options,
            .slots = slots,
            .lanes = lanes,
            .lanes_unused = lanes_unused,
            .fresh_state = fresh_state,
        };

        var execution_guard: ?ir.ThreadingExecutionGuard = null;
        if (lane_count > 1) {
            execution_guard = ir_ctx.enterMultithreadedExecution();
        }
        defer if (execution_guard) |*guard| guard.deinit();

        ir.threading.parallelForEachLane(
            options,
            targets.len,
            &batch,
            runParallelTarget,
        ) catch |err| return managerFailure(root, err, "running parallel lanes");

        var result: Step = .proceed;
        for (slots) |*slot| {
            mergeStats(stats, slot.stats);
            switch (slot.result) {
                .proceed => {},
                .stop => |failure| if (result == .proceed) {
                    var slot_failure = failure;
                    slot_failure.worker_count = lane_count;
                    result = .{ .stop = slot_failure };
                },
            }
            if (slot.verifier_failure) |verifier_failure| {
                if (verifier) |verify| {
                    if (verify.failure.* == null) verify.failure.* = verifier_failure;
                }
            }
            _ = ir_ctx.replayDiagnostics(&slot.diagnostics) catch |err| {
                if (result == .proceed) result = managerFailure(root, err, "replaying a lane's diagnostics");
                continue;
            };
        }
        return result;
    }

    pub fn getNestingDepth(self: *const OpPassManager) usize {
        var depth: usize = 0;
        var current: ?*const OpPassManager = self;
        while (current) |pm| {
            if (pm.parent) |parent| {
                depth += 1;
                current = parent;
            } else {
                break;
            }
        }
        return depth;
    }
};

pub const PassManager = struct {
    allocator: std.mem.Allocator,
    root: OpPassManager,
    stats: PassManagerStats,
    instrumentor: ?PassInstrumentor,
    verifier_enabled: bool,
    verifier_options: ir.verify.VerifyOptions,
    last_verifier_failure: ?PassVerifierFailure,
    last_failure_reproducer: ?PassFailureReproducer,

    pub fn init(allocator: std.mem.Allocator) PassManager {
        return .{
            .allocator = allocator,
            .root = OpPassManager.init(allocator, null),
            .stats = .{},
            .instrumentor = null,
            .verifier_enabled = false,
            .verifier_options = ir.verify.default_options,
            .last_verifier_failure = null,
            .last_failure_reproducer = null,
        };
    }

    pub fn deinit(self: *PassManager) void {
        self.clearLastFailureReproducer();
        if (self.instrumentor) |*inst| {
            inst.deinit();
        }
        self.root.deinit();
    }

    pub fn addPass(self: *PassManager, pass: Pass) !void {
        try self.root.addPass(pass);
    }

    pub fn nest(self: *PassManager, op_name: []const u8) !*OpPassManager {
        return self.root.nest(op_name);
    }

    pub fn nestAny(self: *PassManager) !*OpPassManager {
        return self.root.nestAny();
    }

    pub fn resetStats(self: *PassManager) void {
        self.stats.reset();
    }

    pub fn addInstrumentation(self: *PassManager, inst: PassInstrumentation) !void {
        if (self.instrumentor == null) {
            self.instrumentor = PassInstrumentor.init(self.allocator);
        }
        try self.instrumentor.?.addInstrumentation(inst);
    }

    pub fn getInstrumentor(self: *PassManager) ?*const PassInstrumentor {
        if (self.instrumentor) |*inst| {
            return inst;
        }
        return null;
    }

    pub fn enableVerifier(self: *PassManager) void {
        self.enableVerifierWithOptions(ir.verify.default_options);
    }

    pub fn enableVerifierWithOptions(self: *PassManager, options: ir.verify.VerifyOptions) void {
        self.verifier_enabled = true;
        self.verifier_options = options;
        self.last_verifier_failure = null;
    }

    pub fn disableVerifier(self: *PassManager) void {
        self.verifier_enabled = false;
        self.last_verifier_failure = null;
    }

    pub fn verifierEnabled(self: *const PassManager) bool {
        return self.verifier_enabled;
    }

    pub fn getLastVerifierFailure(self: *const PassManager) ?PassVerifierFailure {
        return self.last_verifier_failure;
    }

    pub fn getLastFailureReproducer(self: *const PassManager) ?*const PassFailureReproducer {
        if (self.last_failure_reproducer) |*reproducer| return reproducer;
        return null;
    }

    pub fn run(self: *PassManager, op: *ir.Operation, ir_ctx: *ir.Context) RunResult {
        return self.runWithOptions(op, ir_ctx, .{});
    }

    pub fn runWithOptions(
        self: *PassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
        options: PassManagerRunOptions,
    ) RunResult {
        var analysis_cache = AnalysisCache.init(self.allocator, null);
        defer analysis_cache.deinit();

        return self.runWithAnalysisCache(op, ir_ctx, &analysis_cache, options);
    }

    pub fn runWithAnalysisCache(
        self: *PassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
        analysis_cache: *AnalysisCache,
        options: PassManagerRunOptions,
    ) RunResult {
        if (analysis_cache.accounting) |ledger| {
            if (stoppedKind(ledger.view().outcome)) |kind| {
                var refusal = managerFailure(
                    op,
                    if (kind == .exhausted) error.WorkExhausted else error.WorkNotRunning,
                    "starting a run whose work ledger has already stopped",
                );
                refusal.stop.kind = kind;
                return self.stopped(op, options, refusal);
            }
        }
        self.clearLastFailureReproducer();
        self.last_verifier_failure = null;
        if (analysis_cache.accounting) |ledger| {
            if (options.max_threads != 1 or options.worker_allocator != null) {
                ledger.missingContract();
                ledger.fail(.rejected);
                var stop = stopAt(.target, op, null);
                stop.cause = causeAt(op, error.WorkContractMissing, "running an accounted pipeline on more than one thread");
                return self.stopped(op, options, .{ .stop = stop });
            }
        }

        const prepared = self.prepareDependentDialects(op, ir_ctx);
        if (prepared == .stop) return self.stopped(op, options, prepared);
        ir_ctx.seal();

        const previous_stats = analysis_cache.stats;
        analysis_cache.stats = &self.stats;
        defer analysis_cache.stats = previous_stats;

        const inst_ptr: ?*const PassInstrumentor = if (self.instrumentor) |*inst| inst else null;
        var verifier_config = self.beginVerifierRun();
        const verifier_ptr: ?*PassVerifierConfig = if (verifier_config) |*config| config else null;

        const pass_runs_before = self.stats.pass_runs;
        defer ir_ctx.recordPassRuns(self.stats.pass_runs - pass_runs_before);
        const result = self.root.runOnOperation(
            op,
            ir_ctx,
            analysis_cache,
            &self.stats,
            inst_ptr,
            verifier_ptr,
            options,
            self.allocator,
        );
        return self.stopped(op, options, result);
    }

    pub fn runToFixedPoint(
        self: *PassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
        max_iterations: usize,
    ) PassManagerFixedPointResult {
        return self.runToFixedPointWithOptions(op, ir_ctx, max_iterations, .{});
    }

    pub fn runToFixedPointWithOptions(
        self: *PassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
        max_iterations: usize,
        options: PassManagerRunOptions,
    ) PassManagerFixedPointResult {
        var fixed_point: PassManagerFixedPointResult = .{};
        self.clearLastFailureReproducer();
        self.last_verifier_failure = null;

        const prepared = self.prepareDependentDialects(op, ir_ctx);
        if (prepared == .stop) {
            fixed_point.result = self.stopped(op, options, prepared);
            return fixed_point;
        }
        ir_ctx.seal();

        var analysis_cache = AnalysisCache.init(self.allocator, &self.stats);
        defer analysis_cache.deinit();

        const inst_ptr: ?*const PassInstrumentor = if (self.instrumentor) |*inst| inst else null;
        var verifier_config = self.beginVerifierRun();
        const verifier_ptr: ?*PassVerifierConfig = if (verifier_config) |*config| config else null;

        const pass_runs_before = self.stats.pass_runs;
        defer ir_ctx.recordPassRuns(self.stats.pass_runs - pass_runs_before);
        for (0..max_iterations) |_| {
            const before_modified = self.stats.passes_modified;
            fixed_point.iterations += 1;

            const result = self.root.runOnOperation(
                op,
                ir_ctx,
                &analysis_cache,
                &self.stats,
                inst_ptr,
                verifier_ptr,
                options,
                self.allocator,
            );
            if (result == .stop) {
                fixed_point.result = self.stopped(op, options, result);
                return fixed_point;
            }

            const iteration_changed = self.stats.passes_modified != before_modified;
            fixed_point.changed = fixed_point.changed or iteration_changed;
            if (!iteration_changed) break;
        }

        return fixed_point;
    }

    fn stopped(self: *PassManager, op: *ir.Operation, options: PassManagerRunOptions, step: Step) RunResult {
        switch (step) {
            .proceed => return .success,
            .stop => |failure| {
                self.captureFailureReproducer(op, options, failure);
                return .{ .failure = failure };
            },
        }
    }

    fn clearLastFailureReproducer(self: *PassManager) void {
        if (self.last_failure_reproducer) |*reproducer| {
            reproducer.deinit(self.allocator);
            self.last_failure_reproducer = null;
        }
    }

    fn captureFailureReproducer(
        self: *PassManager,
        op: *ir.Operation,
        options: PassManagerRunOptions,
        failure: PipelineFailure,
    ) void {
        self.clearLastFailureReproducer();

        const pipeline_text = textual_pipeline.formatPassManagerPipelineAlloc(
            self.allocator,
            self,
        ) catch return;

        const ir_text = ir.dump.operationAlloc(self.allocator, op) catch {
            self.allocator.free(pipeline_text);
            return;
        };

        var reproducer = PassFailureReproducer{
            .pipeline = pipeline_text,
            .ir = ir_text,
            .max_threads = options.max_threads,
            .worker_count = failure.worker_count,
            .verifier_enabled = self.verifier_enabled,
            .failure_kind = failure.kind,
            .verifier_error = failure.verifier_error,
        };
        var stored = false;
        defer if (!stored) reproducer.deinit(self.allocator);

        if (failure.cause) |cause| {
            var reproduced = ReproducedCause.of(cause);
            reproduced.error_name = self.allocator.dupe(u8, reproduced.error_name) catch return;
            reproducer.cause = reproduced;
        }
        if (failure.pass_name) |name| {
            reproducer.pass_name = self.allocator.dupe(u8, name.slice()) catch return;
        }
        reproducer.target_op_name = failure.target_op_name;
        reproducer.target_symbol_name = failure.target_symbol_name;
        if (failure.verifier_error) |err| {
            reproducer.verifier_error_name = self.allocator.dupe(u8, @errorName(err)) catch return;
        }

        self.last_failure_reproducer = reproducer;
        stored = true;
    }

    fn beginVerifierRun(self: *PassManager) ?PassVerifierConfig {
        if (!self.verifier_enabled) return null;
        return .{
            .options = self.verifier_options,
            .failure = &self.last_verifier_failure,
        };
    }

    fn prepareDependentDialects(
        self: *PassManager,
        op: *ir.Operation,
        ir_ctx: *ir.Context,
    ) Step {
        var names: std.ArrayListUnmanaged([]const u8) = .empty;
        defer names.deinit(self.allocator);

        self.root.collectDependentDialects(self.allocator, &names) catch |err|
            return managerFailure(op, err, "collecting the pipeline's dependent dialects");

        for (names.items) |name| {
            _ = ir_ctx.getOrLoadDialect(name) catch |err| {
                if (err == error.RegistrySealed) reportSealedDependentDialect(op, name);
                return managerFailure(op, err, "loading a dependent dialect");
            };
        }

        return .proceed;
    }
};

fn reportSealedDependentDialect(op: *ir.Operation, name: []const u8) void {
    var buffer: [160]u8 = undefined;
    const message = std.fmt.bufPrint(
        &buffer,
        "dependent dialect '{s}' was not loaded before the operation registry was sealed",
        .{name},
    ) catch "a dependent dialect was not loaded before the operation registry was sealed";
    var in_flight = op.emitError(message);
    defer in_flight.deinit();
    in_flight.addMetadata("choir.dialect", name) catch {};
    _ = in_flight.emit() catch {};
}

fn appendDependentDialectName(
    allocator: std.mem.Allocator,
    names: *std.ArrayListUnmanaged([]const u8),
    name: []const u8,
) !void {
    if (name.len == 0) return error.EmptyDependentDialectName;
    for (names.items) |existing| {
        if (std.mem.eql(u8, existing, name)) return;
    }
    try names.append(allocator, name);
}

fn mergeStats(into: *PassManagerStats, other: PassManagerStats) void {
    into.pass_runs += other.pass_runs;
    into.passes_skipped += other.passes_skipped;
    into.pass_failures += other.pass_failures;
    into.verifier_failures += other.verifier_failures;
    into.passes_modified += other.passes_modified;
    into.analysis_hits += other.analysis_hits;
    into.analysis_misses += other.analysis_misses;
    into.analyses_invalidated += other.analyses_invalidated;
}

const ParallelTargetSlot = struct {
    result: Step = .proceed,
    stats: PassManagerStats = .{},
    verifier_failure: ?PassVerifierFailure = null,
    diagnostics: diagnostics.CaptureBuffer,

    fn init(allocator: std.mem.Allocator) ParallelTargetSlot {
        return .{ .diagnostics = diagnostics.CaptureBuffer.init(allocator) };
    }

    fn deinit(self: *ParallelTargetSlot) void {
        self.diagnostics.deinit();
        self.* = undefined;
    }
};

fn deinitParallelTargetSlots(slots: []ParallelTargetSlot) void {
    for (slots) |*slot| slot.deinit();
}

const ParallelTargetBatch = struct {
    manager: *OpPassManager,
    allocator: std.mem.Allocator,
    ir_ctx: *ir.Context,
    targets: []const *ir.Operation,
    verifier: ?*PassVerifierConfig,
    options: PassManagerRunOptions,
    slots: []ParallelTargetSlot,
    lanes: []OpPassManager,
    lanes_unused: []bool,
    fresh_state: bool,
    cloning: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),

    fn refreshLane(self: *ParallelTargetBatch, lane: *OpPassManager) anyerror!void {
        while (self.cloning.cmpxchgWeak(false, true, .acquire, .monotonic) != null) {
            std.atomic.spinLoopHint();
        }
        defer self.cloning.store(false, .release);
        try lane.refreshParallelState(self.manager, self.allocator);
    }
};

const LaneRun = struct {
    batch: *ParallelTargetBatch,
    lane: usize,
    manager: *OpPassManager,
    analysis_cache: *AnalysisCache,
    stats: *PassManagerStats,
    verifier: ?*PassVerifierConfig,

    fn runMatch(self: LaneRun, op: *ir.Operation) Step {
        if (self.batch.fresh_state) {
            const unused = &self.batch.lanes_unused[self.lane];
            if (!unused.*) self.batch.refreshLane(self.manager) catch |err|
                return managerFailure(op, err, "refreshing a parallel lane's pass state");
            unused.* = false;
        }
        return self.manager.runOnOperation(
            op,
            self.batch.ir_ctx,
            self.analysis_cache,
            self.stats,
            null,
            self.verifier,
            self.batch.options,
            self.batch.allocator,
        );
    }

    fn runNested(self: LaneRun, root: *ir.Operation) Step {
        for (root.regions.items) |*region| {
            var block_iter = region.getBlocks();
            while (block_iter.next()) |block| {
                var current_op: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
                while (current_op) |nested_op| {
                    if (self.manager.matchesScheduledOp(nested_op, self.batch.ir_ctx)) {
                        const matched = self.runMatch(nested_op);
                        if (matched == .stop) return matched;
                    }
                    const nested = self.runNested(nested_op);
                    if (nested == .stop) return nested;
                    current_op = nested_op.next_op;
                }
            }
        }
        return .proceed;
    }
};

fn runParallelTarget(batch: *ParallelTargetBatch, index: usize, lane: usize) void {
    var capture = batch.ir_ctx.captureDiagnostics(&batch.slots[index].diagnostics);
    var capture_guard = capture.enter();
    defer capture_guard.deinit();

    var stats: PassManagerStats = .{};
    var analysis_cache = AnalysisCache.init(batch.allocator, &stats);
    defer analysis_cache.deinit();

    var local_verifier: PassVerifierConfig = undefined;
    const verifier_ptr: ?*PassVerifierConfig = if (batch.verifier) |verify| blk: {
        local_verifier = .{
            .options = verify.options,
            .failure = &batch.slots[index].verifier_failure,
        };
        break :blk &local_verifier;
    } else null;

    const run = LaneRun{
        .batch = batch,
        .lane = lane,
        .manager = &batch.lanes[lane],
        .analysis_cache = &analysis_cache,
        .stats = &stats,
        .verifier = verifier_ptr,
    };
    const target = batch.targets[index];
    var result = run.runMatch(target);
    if (result == .proceed) result = run.runNested(target);
    batch.slots[index].result = result;
    batch.slots[index].stats = stats;
}
