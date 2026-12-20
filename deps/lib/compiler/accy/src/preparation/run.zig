const std = @import("std");
const choir = @import("choir");

fn defaultNow() i128 {
    return choir.work.parallel.nowNanos(null);
}

const stage = @import("stage.zig");
const target_profile = @import("target.zig");

const passes = choir.passes;

pub const BackendPreparationStats = struct {
    pass_runs: u64 = 0,
    pass_failures: u64 = 0,
    passes_modified: u64 = 0,
    analysis_hits: u64 = 0,
    analysis_misses: u64 = 0,
    analyses_invalidated: u64 = 0,
};

pub const BackendPreparationFailureKind = passes.PassFailureKind;

pub const BackendPreparationFailure = struct {
    pipeline_name: ?[]const u8 = null,
    failure: ?passes.PipelineFailure = null,

    const Self = @This();

    pub fn capture(self: *Self, comptime pipeline_name: []const u8, failure: passes.PipelineFailure) void {
        self.* = .{ .pipeline_name = pipeline_name, .failure = failure };
    }

    pub fn failureKind(self: *const Self) ?BackendPreparationFailureKind {
        return if (self.failure) |found| found.kind else null;
    }

    pub fn passName(self: *const Self) ?[]const u8 {
        if (self.failure) |found| if (found.pass_name) |name| return name.slice();
        return null;
    }

    pub fn targetOpName(self: *const Self) ?[]const u8 {
        if (self.failure) |*found| return found.target_op_name.slice();
        return null;
    }

    pub fn targetSymbolName(self: *const Self) ?[]const u8 {
        if (self.failure) |*found| if (found.target_symbol_name) |*name| return name.slice();
        return null;
    }

    pub fn verifierErrorName(self: *const Self) ?[]const u8 {
        if (self.failure) |found| if (found.verifier_error) |err| return @errorName(err);
        return null;
    }

    pub fn causeErrorName(self: *const Self) ?[]const u8 {
        if (self.failure) |found| if (found.cause) |cause| return @errorName(cause.err);
        return null;
    }

    pub fn causeOperationName(self: *const Self) ?[]const u8 {
        if (self.failure) |*found| if (found.cause) |*cause| if (cause.operation_name) |*name| return name.slice();
        return null;
    }

    pub fn causeLocation(self: *const Self) ?*const passes.CauseLocation {
        if (self.failure) |*found| if (found.cause) |*cause| if (cause.location) |*location| return location;
        return null;
    }

    pub fn causeMessage(self: *const Self) ?[]const u8 {
        if (self.failure) |*found| if (found.cause) |*cause| return cause.message.slice();
        return null;
    }

    pub fn causeExcess(self: *const Self) ?*const passes.CauseExcess {
        if (self.failure) |*found| if (found.cause) |*cause| if (cause.excess) |*excess| return excess;
        return null;
    }

    pub fn workerCount(self: *const Self) usize {
        return if (self.failure) |found| found.worker_count else 0;
    }

    pub fn jsonStringify(self: *const Self, writer: anytype) !void {
        try writer.beginObject();
        try writer.objectField("pipeline_name");
        try writer.write(self.pipeline_name);
        try writer.objectField("failure_kind");
        try writer.write(if (self.failureKind()) |kind| @tagName(kind) else null);
        try writer.objectField("pass_name");
        try writer.write(self.passName());
        try writer.objectField("target_op_name");
        try writer.write(self.targetOpName());
        try writer.objectField("target_symbol_name");
        try writer.write(self.targetSymbolName());
        try writer.objectField("verifier_error_name");
        try writer.write(self.verifierErrorName());
        try writer.objectField("cause_error_name");
        try writer.write(self.causeErrorName());
        try writer.objectField("cause_operation_name");
        try writer.write(self.causeOperationName());
        try writer.objectField("cause_location");
        if (self.causeLocation()) |location| {
            const text = location.render();
            try writer.write(text.slice());
        } else try writer.write(null);
        try writer.objectField("cause_message");
        try writer.write(self.causeMessage());
        try writer.objectField("cause_excess");
        if (self.causeExcess()) |excess| {
            try writer.beginObject();
            try writer.objectField("bound");
            try writer.write(excess.bound.slice());
            try writer.objectField("limit");
            try writer.write(excess.limit);
            try writer.objectField("in_use");
            try writer.write(excess.in_use);
            try writer.objectField("request");
            try writer.write(excess.request);
            try writer.endObject();
        } else try writer.write(null);
        try writer.objectField("worker_count");
        try writer.write(self.workerCount());
        try writer.endObject();
    }
};

pub const BackendPreparationTiming = struct {
    inner: passes.instrumentation.TimingInstrumentation,

    pub const TimingOptions: type = passes.instrumentation.PassTimingOptions;
    pub const AllocationSnapshot: type = passes.instrumentation.PassAllocationSnapshot;
    pub const AllocationSnapshotProvider: type =
        passes.instrumentation.PassAllocationSnapshotProvider;

    pub fn init(allocator: std.mem.Allocator) BackendPreparationTiming {
        return .{ .inner = passes.instrumentation.TimingInstrumentation.init(allocator) };
    }

    pub fn initWithOptions(
        allocator: std.mem.Allocator,
        options: TimingOptions,
    ) BackendPreparationTiming {
        return .{ .inner = passes.instrumentation.TimingInstrumentation.initWithOptions(allocator, options) };
    }

    pub fn deinit(self: *BackendPreparationTiming) void {
        self.inner.deinit();
        self.* = undefined;
    }

    fn instrumentation(self: *BackendPreparationTiming) passes.instrumentation.PassInstrumentation {
        return self.inner.instrumentation();
    }

    pub fn getPassTime(self: *const BackendPreparationTiming, name: []const u8) ?i128 {
        return self.inner.getPassTime(name);
    }

    pub fn getPassCount(self: *const BackendPreparationTiming, name: []const u8) ?u64 {
        return self.inner.getPassCount(name);
    }

    pub fn getPassOpCountBefore(self: *const BackendPreparationTiming, name: []const u8) ?u64 {
        return self.inner.getPassOpCountBefore(name);
    }

    pub fn getPassOpCountAfter(self: *const BackendPreparationTiming, name: []const u8) ?u64 {
        return self.inner.getPassOpCountAfter(name);
    }

    pub fn getPassOpCountDelta(self: *const BackendPreparationTiming, name: []const u8) ?i128 {
        return self.inner.getPassOpCountDelta(name);
    }

    pub fn setAllocationSnapshotProvider(
        self: *BackendPreparationTiming,
        provider: ?AllocationSnapshotProvider,
    ) void {
        self.inner.setAllocationSnapshotProvider(provider);
    }

    pub fn getPassAllocCount(self: *const BackendPreparationTiming, name: []const u8) ?u64 {
        return self.inner.getPassAllocCount(name);
    }

    pub fn getPassFreeCount(self: *const BackendPreparationTiming, name: []const u8) ?u64 {
        return self.inner.getPassFreeCount(name);
    }

    pub fn getPassAllocBytes(self: *const BackendPreparationTiming, name: []const u8) ?u64 {
        return self.inner.getPassAllocBytes(name);
    }

    pub fn getAnalysisTime(self: *const BackendPreparationTiming, name: []const u8) ?i128 {
        return self.inner.getAnalysisTime(name);
    }

    pub fn getAnalysisCount(self: *const BackendPreparationTiming, name: []const u8) ?u64 {
        return self.inner.getAnalysisCount(name);
    }

    pub fn collectsPassIrSizes(self: *const BackendPreparationTiming) bool {
        return self.inner.collectsPassIrSizes();
    }
};

pub const BackendPreparationRunOptions = struct {
    timing: ?*BackendPreparationTiming = null,
    failure: ?*BackendPreparationFailure = null,
    target_profile: ?target_profile.BackendTargetProfile = null,
    numerical_profile: ?target_profile.NumericalProfile = null,
    partition_fingerprint: ?u64 = null,
    materialized_operations: []const u32 = &.{},
    generated_scan_schedules: []const target_profile.GeneratedScanScheduleDecision = &.{},
    generated_row_pipeline_schedules: []const target_profile.GeneratedRowPipelineScheduleDecision = &.{},
    tensor: stage.TensorLoweringOptions = .{},
    now: *const fn () i128 = defaultNow,
};

pub const BackendPreparationRun = struct {
    total_ns: u64,
    contract_ns: u64 = 0,
    tensor_ns: u64 = 0,
    dispatch_ns: u64 = 0,
    memory_ns: u64 = 0,
    kernel_ns: u64 = 0,
    target_ns: u64 = 0,
    initial_choir_ops: u64,
    final_choir_ops: u64,
    semantic_fingerprint: ?u64 = null,
    contract_fingerprint: u64 = 0,
    tensor_fingerprint: u64 = 0,
    dispatch_fingerprint: u64 = 0,
    memory_fingerprint: u64 = 0,
    kernel_fingerprint: u64 = 0,
    target_fingerprint: u64 = 0,
    contract_stats: BackendPreparationStats = .{},
    tensor_stats: BackendPreparationStats = .{},
    dispatch_stats: BackendPreparationStats = .{},
    memory_stats: BackendPreparationStats = .{},
    kernel_stats: BackendPreparationStats = .{},
    target_stats: BackendPreparationStats = .{},
    target_profile: ?target_profile.BackendTargetProfile = null,
    numerical_profile: target_profile.NumericalProfile = .reproducible,
    partition_fingerprint: ?u64 = null,
};

pub fn addTimingInstrumentation(pm: *passes.PassManager, timing: *BackendPreparationTiming) !void {
    try pm.addInstrumentation(timing.instrumentation());
}

pub fn backendPreparationStats(stats: passes.PassManagerStats) BackendPreparationStats {
    return .{
        .pass_runs = stats.pass_runs,
        .pass_failures = stats.pass_failures,
        .passes_modified = stats.passes_modified,
        .analysis_hits = stats.analysis_hits,
        .analysis_misses = stats.analysis_misses,
        .analyses_invalidated = stats.analyses_invalidated,
    };
}

pub fn stageTotal(run: BackendPreparationRun) u64 {
    return run.contract_ns +|
        run.tensor_ns +|
        run.dispatch_ns +|
        run.memory_ns +|
        run.kernel_ns +|
        run.target_ns;
}
