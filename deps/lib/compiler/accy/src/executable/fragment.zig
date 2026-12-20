const std = @import("std");
const gpu = @import("gpu");
const gpu_cpu = @import("gpu_cpu");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const accy_choir = @import("accy_choir");
const artifact_product = @import("../artifact/root.zig");
const kernel_library = @import("../kernel/library/root.zig");
const exec_product = @import("plan.zig");
const preparation = @import("../preparation/root.zig");
const tuning_mod = @import("tuning.zig");
const schedule_tuning = @import("schedule.zig");
const binding_mod = @import("binding.zig");
const loaded_mod = @import("loaded.zig");

const semantic = accy_choir.semantic;
const candidate_mod = @import("candidate.zig");
const phase_mod = @import("phase.zig");
const policy_mod = @import("policy.zig");

pub const SchedulePolicyKey = policy_mod.SchedulePolicyKey;
pub const SchedulePolicy = policy_mod.SchedulePolicy;
pub const SchedulePolicyTable = policy_mod.SchedulePolicyTable;
pub const TuningDomain = policy_mod.TuningDomain;
pub const FamilyTuningSource = policy_mod.FamilyTuningSource;
pub const TuningBinding = policy_mod.TuningBinding;
pub const TuningBundle = policy_mod.TuningBundle;

pub const LaunchCandidateMeasurement = tuning_mod.LaunchCandidateMeasurement;
pub const LaunchTuningSelection = tuning_mod.LaunchTuningSelection;
pub const launch_tuning_cache_record_version = tuning_mod.launch_tuning_cache_record_version;
pub const launch_tuning_artifact_magic = tuning_mod.launch_tuning_artifact_magic;
pub const launch_tuning_artifact_version = tuning_mod.launch_tuning_artifact_version;
pub const LaunchTuningCacheRecord = tuning_mod.LaunchTuningCacheRecord;
pub const LaunchTuning = tuning_mod.LaunchTuning;
pub const encodeLaunchTuningArtifact = tuning_mod.encodeLaunchTuningArtifact;
pub const decodeLaunchTuningArtifact = tuning_mod.decodeLaunchTuningArtifact;

const LaunchTuningCache = tuning_mod.LaunchTuningCache;
const LaunchGraphPlan = exec_product.LaunchGraphPlan;
const OwnedLaunchGraphPlan = exec_product.OwnedLaunchGraphPlan;
pub const LaunchCandidateSynchronization = candidate_mod.LaunchCandidateSynchronization;
pub const LaunchCandidateBenchmarkOptions = candidate_mod.LaunchCandidateBenchmarkOptions;
pub const LaunchCandidateRecord = candidate_mod.LaunchCandidateRecord;
pub const FragmentPhase = phase_mod.FragmentPhase;
pub const FragmentPhaseObserver = phase_mod.FragmentPhaseObserver;
pub const FragmentInstrumentation = phase_mod.FragmentInstrumentation;

const launchCandidateRecord = candidate_mod.launchCandidateRecord;
const plannedKernelForLaunchCandidateRecord = candidate_mod.plannedKernelForLaunchCandidateRecord;
const copyKernelArtifactToAllocator = candidate_mod.copyKernelArtifactToAllocator;

const SlotBinding = binding_mod.SlotBinding;
const ElementCountBufferBinding = binding_mod.ElementCountBufferBinding;
const PreparedLaunchBindings = binding_mod.PreparedLaunchBindings;
const LoadedKernels = loaded_mod.LoadedKernels;
const loadKernelsWithInstrumentation = loaded_mod.loadKernelsWithInstrumentation;

pub const BodyAdmissionFailure = loaded_mod.BodyAdmissionFailure;

pub const FragmentCompilerOptions = struct {
    body_compilation_policy: gpu_abi.body.CompilationPolicy = .{},
    body_resource_policy: ?gpu_abi.body.Policy = null,
    body_admission_failure: ?*?BodyAdmissionFailure = null,
    semantic_context_limits: semantic.Builder.ContextLimits = .standard,
    artifact_format: ?gpu_abi.ArtifactFormat = null,
    math_tier: gpu_abi.MathTier = .exact,
    numerical_profile: preparation.NumericalProfile = .reproducible,
    partition_fingerprint: ?u64 = null,
    kernel_call_registry: ?*const artifact_product.KernelCallRegistry = null,
    schedules: SchedulePolicyTable = .{},
    indexing_limits: @import("../indexing.zig").Limits = .{},
    tuning: TuningBundle = .{},
    authored_kernel_diagnostic_id: ?[]const u8 = null,
    preparation_failure: ?*preparation.BackendPreparationFailure = null,
    compile_failure: ?*artifact_product.KernelCompileFailure = null,
    load_refusal: ?*gpu_abi.Refusal = null,
    instrumentation: FragmentInstrumentation = .{},
    library_schedule_recognizer: ?*const kernel_library.schedule_recognizer.Options = null,
};

pub const KernelCompilerOptions = struct {
    body_compilation_policy: gpu_abi.body.CompilationPolicy = .{},
    artifact_format: ?gpu_abi.ArtifactFormat = null,
    compile_failure: ?*artifact_product.KernelCompileFailure = null,
    authored_kernel_diagnostic_id: ?[]const u8 = null,
    instrumentation: FragmentInstrumentation = .{},
};

pub const LaunchOptions = exec_product.LaunchOptions;

const LoadedFragmentState = struct {
    allocator: std.mem.Allocator,
    compiled_fragment: *exec_product.CompiledFragment,
    loaded_kernels: LoadedKernels,
    tuning_cache: LaunchTuningCache,
    references: std.atomic.Value(usize) = .init(1),

    fn deinit(self: *LoadedFragmentState) void {
        self.tuning_cache.deinit();
        self.loaded_kernels.deinit();
        self.compiled_fragment.deinit();
        self.* = undefined;
    }
};

pub const LoadedFragment = opaque {
    fn stateConst(self: *const LoadedFragment) *const LoadedFragmentState {
        return @ptrCast(@alignCast(self));
    }

    fn stateMut(self: *LoadedFragment) *LoadedFragmentState {
        return @ptrCast(@alignCast(self));
    }

    pub fn artifactPlan(self: *const LoadedFragment) *const artifact_product.BackendArtifactPlan {
        const state = self.stateConst();
        return state.compiled_fragment.artifactPlan();
    }

    pub fn provenance(self: *const LoadedFragment) exec_product.Provenance {
        return self.stateConst().compiled_fragment.provenance();
    }

    pub fn deinit(self: *LoadedFragment) void {
        const state = self.stateMut();
        if (state.references.fetchSub(1, .acq_rel) != 1) return;
        const allocator = state.allocator;
        state.deinit();
        allocator.destroy(state);
    }

    pub fn retain(self: *LoadedFragment) void {
        const previous = self.stateMut().references.fetchAdd(1, .monotonic);
        std.debug.assert(previous != 0);
        std.debug.assert(previous != std.math.maxInt(usize));
    }

    pub fn backendHandle(self: *const LoadedFragment) gpu.BackendHandle {
        return self.stateConst().loaded_kernels.handle();
    }

    pub fn prepareKernelLaunch(self: *const LoadedFragment, kernel_index: usize, slots: []const SlotBinding, counts: []const ElementCountBufferBinding, options: LaunchOptions) gpu.BackendError!gpu.PreparedKernelLaunch {
        const state = self.stateConst();
        const kernel_id = try state.loaded_kernels.kernelId(kernel_index);
        return state.loaded_kernels.prepareKernelLaunch(self.artifactPlan(), kernel_index, slots, binding_mod.elementCountBufferForKernel(counts, kernel_id), options);
    }

    pub fn bindPreparedScalars(self: *const LoadedFragment, prepared: *gpu.PreparedKernelLaunch, values: []const gpu_abi.ScalarArgument, tuning: LaunchTuning) gpu.BackendError!void {
        try self.stateConst().loaded_kernels.bindPreparedScalars(self.artifactPlan(), prepared, values, tuning);
    }

    pub fn launchPreparedKernel(self: *const LoadedFragment, prepared: *gpu.PreparedKernelLaunch, options: LaunchOptions) gpu.BackendError!void {
        try self.stateConst().loaded_kernels.launchPreparedKernel(self.artifactPlan(), prepared, options);
    }

    pub fn launchResolvedKernel(self: *const LoadedFragment, resolved: loaded_mod.ResolvedKernelLaunch, options: LaunchOptions) gpu.BackendError!void {
        try self.stateConst().loaded_kernels.launchResolved(self.artifactPlan(), resolved, options);
    }

    pub fn prepareSequenceDispatch(self: *const LoadedFragment, resolved: loaded_mod.ResolvedKernelLaunch, tuning: LaunchTuning) gpu.BackendError!loaded_mod.PreparedSequenceDispatch {
        return self.stateConst().loaded_kernels.prepareSequenceDispatch(self.artifactPlan(), resolved, tuning);
    }

    pub fn executeOrderedFills(self: *const LoadedFragment, fills: []const gpu.OrderedFill, stream: ?gpu.StreamHandle) gpu.BackendError!void {
        try self.stateConst().loaded_kernels.executeOrderedFills(fills, stream);
    }

    pub fn validateRuntimeScalars(self: *const LoadedFragment, kernel_index: usize, values: []const gpu_abi.ScalarArgument) gpu.BackendError!void {
        try self.stateConst().loaded_kernels.validateRuntimeScalars(self.artifactPlan(), kernel_index, values);
    }

    pub fn tuningRecordCount(self: *const LoadedFragment) usize {
        return self.stateConst().tuning_cache.count();
    }

    pub fn compiledFingerprint(self: *const LoadedFragment) u64 {
        return self.stateConst().compiled_fragment.fingerprint();
    }

    pub fn admitBodyGeometry(self: *const LoadedFragment, kernel_index: usize, geometry: gpu_abi.LaunchGeometry, failure: ?*?BodyAdmissionFailure) gpu.BackendError!void {
        return self.stateConst().loaded_kernels.admitBodyGeometry(kernel_index, geometry, failure);
    }

    pub fn loadedKernels(self: *const LoadedFragment) []const gpu.LoadedKernel {
        return self.stateConst().loaded_kernels.kernels();
    }

    pub fn kernelCount(self: *const LoadedFragment) usize {
        return self.artifactPlan().kernelCount();
    }

    pub fn kernelSummary(
        self: *const LoadedFragment,
        kernel_index: usize,
    ) gpu.BackendError!artifact_product.KernelSummary {
        return try artifact_product.summarizePlannedKernel(try self.plannedKernel(kernel_index));
    }

    pub fn plannedKernelsForWork(
        self: *const LoadedFragment,
        work_item_id: usize,
    ) gpu.BackendError![]const artifact_product.PlannedKernel {
        const run = preparation.kernelization.product.workRun(
            artifact_product.PlannedKernel,
            self.artifactPlan().kernels.items,
            work_item_id,
        );
        if (run.len == 0) return error.InvalidArtifact;
        return run;
    }

    pub fn copyKernelSummaries(
        self: *const LoadedFragment,
        result_allocator: std.mem.Allocator,
    ) gpu.BackendError!artifact_product.KernelSummaries {
        const kernels = self.artifactPlan().kernels.items;
        const items = result_allocator.alloc(
            artifact_product.KernelSummary,
            kernels.len,
        ) catch return error.OutOfMemory;
        var copied: usize = 0;
        errdefer {
            for (items[0..copied]) |summary| {
                result_allocator.free(summary.entry_name);
            }
            result_allocator.free(items);
        }

        for (items, kernels) |*item, kernel| {
            item.* = try artifact_product.copyKernelSummary(
                result_allocator,
                try artifact_product.summarizePlannedKernel(kernel),
            );
            copied += 1;
        }

        return .{
            .allocator = result_allocator,
            .items = items,
        };
    }

    pub fn copyKernelArtifact(
        self: *const LoadedFragment,
        allocator: std.mem.Allocator,
        kernel_index: usize,
    ) gpu.BackendError!gpu.KernelArtifact {
        const planned = try self.plannedKernel(kernel_index);
        return try copyKernelArtifactToAllocator(allocator, planned.artifact);
    }

    pub fn plannedKernel(
        self: *const LoadedFragment,
        kernel_index: usize,
    ) gpu.BackendError!artifact_product.PlannedKernel {
        const artifact_plan = self.artifactPlan();
        if (kernel_index >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
        return artifact_plan.kernels.items[kernel_index];
    }

    pub fn launchResourceCandidate(
        self: *const LoadedFragment,
        kernel_index: usize,
        candidate_index: usize,
    ) gpu.BackendError!artifact_product.LaunchResourceCandidate {
        const kernel = try self.plannedKernel(kernel_index);
        if (candidate_index >= kernel.launch_resources.candidate_count) {
            return error.LaunchArgumentMismatch;
        }
        return kernel.launch_resources.candidates[candidate_index];
    }

    pub fn importLaunchTuningArtifact(
        self: *LoadedFragment,
        scratch: std.mem.Allocator,
        bytes: []const u8,
    ) gpu.BackendError!void {
        const state = self.stateMut();
        const records = try decodeLaunchTuningArtifact(scratch, bytes);
        defer scratch.free(records);
        try state.tuning_cache.importRecords(records);
    }

    pub fn replaceLaunchTuningArtifact(
        self: *LoadedFragment,
        scratch: std.mem.Allocator,
        bytes: []const u8,
    ) gpu.BackendError!void {
        const state = self.stateMut();
        var tuning_cache = LaunchTuningCache.init(state.allocator);
        errdefer tuning_cache.deinit();
        if (bytes.len != 0) {
            const records = try decodeLaunchTuningArtifact(scratch, bytes);
            defer scratch.free(records);
            try tuning_cache.importRecords(records);
        }
        state.tuning_cache.deinit();
        state.tuning_cache = tuning_cache;
    }

    pub fn exportLaunchTuningArtifact(
        self: *const LoadedFragment,
        result_allocator: std.mem.Allocator,
    ) gpu.BackendError![]u8 {
        const state = self.stateConst();
        const records = try state.tuning_cache.exportRecords(result_allocator);
        defer result_allocator.free(records);
        return try encodeLaunchTuningArtifact(result_allocator, records);
    }

    pub fn recordLaunchCandidateRecords(
        self: *LoadedFragment,
        records: []const LaunchCandidateRecord,
    ) gpu.BackendError!void {
        const state = self.stateMut();
        const artifact_plan = state.compiled_fragment.artifactPlan();
        const caps = try state.loaded_kernels.handle().queryCapabilities();
        for (records) |record| _ = try plannedKernelForLaunchCandidateRecord(artifact_plan, record);
        for (records) |record| {
            const planned = try plannedKernelForLaunchCandidateRecord(artifact_plan, record);
            try state.tuning_cache.recordMeasuredSelection(caps, planned, .{
                .kernel_id = record.kernel.kernel_id,
                .candidate_index = record.candidate_index,
                .median_ns = record.median_ns,
                .sample_count = record.sample_count,
            });
        }
    }

    pub fn createLaunchGraphPlan(
        self: *const LoadedFragment,
        allocator: std.mem.Allocator,
        launch_options: LaunchOptions,
    ) gpu.BackendError!OwnedLaunchGraphPlan {
        const state = self.stateConst();
        var graph = try state.compiled_fragment.createLaunchGraphPlan(allocator, launch_options);
        errdefer graph.deinit();
        if (state.tuning_cache.count() != 0 and
            tuning_mod.launchTuningIsEmpty(launch_options.tuning))
        {
            try graph.applyCachedLaunchTuning(
                try state.loaded_kernels.handle().queryCapabilities(),
                state.compiled_fragment.artifactPlan(),
                &state.tuning_cache,
            );
            graph.validated = false;
            const view = graph.plan();
            try exec_product.validateLaunchGraph(
                allocator,
                state.compiled_fragment.artifactPlan(),
                view,
                exec_product.launchGraphNeedsDependencyEvents(view),
            );
            graph.validated = true;
        }
        return graph;
    }

    pub fn outputCount(self: *const LoadedFragment) usize {
        return self.artifactPlan().output_slot_ids.len;
    }

    pub fn outputSlot(
        self: *const LoadedFragment,
        index: usize,
    ) ?*const artifact_product.PlannedSlot {
        const plan = self.artifactPlan();
        if (index >= plan.output_slot_ids.len) return null;
        return plan.slotById(plan.output_slot_ids[index]);
    }

    pub fn readInvocationOutput(
        self: *const LoadedFragment,
        bindings: *const PreparedLaunchBindings,
        index: usize,
        host_bytes: []u8,
    ) gpu.BackendError!void {
        const state = self.stateConst();
        const plan = state.compiled_fragment.artifactPlan();
        if (index >= plan.output_slot_ids.len) return error.InvalidArtifact;
        const slot_id = plan.output_slot_ids[index];
        const slot = plan.slotById(slot_id) orelse return error.InvalidArtifact;
        const byte_size_u64 = slot.byte_size orelse return error.UnsupportedOperation;
        const byte_size = std.math.cast(usize, byte_size_u64) orelse return error.InvalidArtifact;
        if (host_bytes.len < byte_size) return error.ReadBufferDestinationTooSmall;
        if (host_bytes.len > byte_size) return error.InvalidBuffer;
        if (byte_size == 0) return;
        const binding = try binding_mod.bindingForSlot(
            binding_mod.slotBindings(bindings),
            slot_id,
            .read_only,
        );
        try state.loaded_kernels.handle().readBuffer(.{
            .handle = binding.handle,
            .bytes = host_bytes,
        });
    }

    pub fn measureInvocationLaunchCandidates(
        self: *const LoadedFragment,
        result_allocator: std.mem.Allocator,
        scratch: std.mem.Allocator,
        kernel_index: usize,
        bindings: *const PreparedLaunchBindings,
        options: LaunchCandidateBenchmarkOptions,
    ) gpu.BackendError![]LaunchCandidateRecord {
        const state = self.stateConst();
        const kernel = try self.plannedKernel(kernel_index);
        const artifact_plan = state.compiled_fragment.artifactPlan();
        const measurements = try state.loaded_kernels.measureLaunchCandidates(
            scratch,
            scratch,
            artifact_plan,
            kernel_index,
            binding_mod.slotBindings(bindings),
            binding_mod.elementCountBindingForKernel(bindings, kernel.kernel_id),
            options,
        );
        defer scratch.free(measurements);

        const records = result_allocator.alloc(
            LaunchCandidateRecord,
            measurements.len,
        ) catch return error.OutOfMemory;
        errdefer result_allocator.free(records);
        for (measurements, 0..) |measurement, index| {
            const candidate = try self.launchResourceCandidate(
                kernel_index,
                measurement.candidate_index,
            );
            records[index] = try launchCandidateRecord(kernel, candidate, measurement);
        }
        return records;
    }

    pub fn measureAndRecordInvocationLaunchCandidates(
        self: *LoadedFragment,
        result_allocator: std.mem.Allocator,
        scratch: std.mem.Allocator,
        bindings: *const PreparedLaunchBindings,
        options: LaunchCandidateBenchmarkOptions,
    ) gpu.BackendError![]LaunchCandidateRecord {
        var records = std.ArrayListUnmanaged(LaunchCandidateRecord).empty;
        errdefer records.deinit(result_allocator);

        var kernel_index: usize = 0;
        while (kernel_index < self.kernelCount()) : (kernel_index += 1) {
            const kernel = try self.plannedKernel(kernel_index);
            if (kernel.launch_resources.candidate_count <= 1) continue;

            const measured = try self.measureInvocationLaunchCandidates(
                scratch,
                scratch,
                kernel_index,
                bindings,
                options,
            );
            defer scratch.free(measured);
            records.appendSlice(result_allocator, measured) catch return error.OutOfMemory;
        }

        const owned_records = records.toOwnedSlice(result_allocator) catch return error.OutOfMemory;
        errdefer result_allocator.free(owned_records);
        try self.recordLaunchCandidateRecords(owned_records);
        return owned_records;
    }

    pub fn launchGraph(
        self: *const LoadedFragment,
        scratch: std.mem.Allocator,
        slot_bindings: []const SlotBinding,
        element_count_buffers: []const ElementCountBufferBinding,
        graph: LaunchGraphPlan,
    ) gpu.BackendError!void {
        const state = self.stateConst();
        const artifact_plan = state.compiled_fragment.artifactPlan();
        try state.loaded_kernels.launchGraph(
            scratch,
            artifact_plan,
            slot_bindings,
            element_count_buffers,
            graph,
        );
    }

    pub fn launchKernelWithArguments(
        self: *const LoadedFragment,
        kernel_index: usize,
        buffers: []const gpu.BufferBinding,
        scalar_arguments: []const gpu_abi.ScalarArgument,
        launch_options: LaunchOptions,
    ) gpu.BackendError!void {
        const state = self.stateConst();
        const artifact_plan = state.compiled_fragment.artifactPlan();
        try state.loaded_kernels.launchKernelWithArguments(
            artifact_plan,
            kernel_index,
            buffers,
            scalar_arguments,
            launch_options,
        );
    }
};

fn artifactPlanOptions(options: FragmentCompilerOptions) artifact_product.ArtifactPlanOptions {
    return .{
        .format = options.artifact_format,
        .numerical_profile = options.numerical_profile,
        .partition_fingerprint = options.partition_fingerprint,
        .body_compilation_policy = options.body_compilation_policy,
        .kernel_call_registry = options.kernel_call_registry,
        .compile_failure = options.compile_failure,
        .library_schedule_recognizer = options.library_schedule_recognizer,
    };
}

pub const CpuCompilationTarget = struct {
    allocator: std.mem.Allocator,

    pub fn init(allocator: std.mem.Allocator) CpuCompilationTarget {
        return .{ .allocator = allocator };
    }

    pub fn handle(self: *CpuCompilationTarget) gpu.BackendHandle {
        return .{
            .ptr = self,
            .vtable = &vtable,
            .kind = .cpu,
        };
    }

    const vtable = gpu.BackendVTable{
        .query_capabilities = queryCapabilities,
    };

    fn queryCapabilities(ptr: *anyopaque) gpu.BackendError!gpu.BackendCapabilities {
        const self: *CpuCompilationTarget = @ptrCast(@alignCast(ptr));
        var state = gpu_cpu.State.init(self.allocator);
        defer state.deinit();
        var caps = try state.handle().queryCapabilities();
        if (@import("../target/root.zig").native_cpu_artifacts_supported) {
            caps.artifact_formats = gpu_abi.ArtifactFormatSet.init(&.{ .cpu_machine_code, .cpu_object });
        }
        return caps;
    }
};

pub fn backendTargetProfile(
    handle: gpu.BackendHandle,
    requested_format: ?gpu_abi.ArtifactFormat,
    math_tier: gpu_abi.MathTier,
) gpu.BackendError!preparation.BackendTargetProfile {
    const caps = try handle.queryCapabilities();
    const kind = handle.backendKind() orelse caps.identity.backend;
    const format = requested_format orelse
        caps.defaultArtifactFormat(kind) orelse return error.UnsupportedOperation;
    return try caps.targetProfileFor(kind, format, math_tier);
}

pub fn recordBackendPreparationRun(
    instrumentation: FragmentInstrumentation,
    run: preparation.BackendPreparationRun,
) !void {
    try instrumentation.recordElapsed(.run_contract_pipeline, run.contract_ns);
    try instrumentation.recordElapsed(.run_tensor_pipeline, run.tensor_ns);
    try instrumentation.recordElapsed(.run_dispatch_pipeline, run.dispatch_ns);
    try instrumentation.recordElapsed(.run_memory_pipeline, run.memory_ns);
    try instrumentation.recordElapsed(.run_kernel_pipeline, run.kernel_ns);
    try instrumentation.recordElapsed(.run_target_pipeline, run.target_ns);
}

pub fn loadFragment(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    compiled_fragment: *exec_product.CompiledFragment,
    options: FragmentCompilerOptions,
) !*LoadedFragment {
    var compiled_owned = true;
    defer if (compiled_owned) compiled_fragment.deinit();

    var tuning_cache = LaunchTuningCache.init(allocator);
    var tuning_owned = true;
    errdefer if (tuning_owned) tuning_cache.deinit();
    const tuning_start = nowNs();
    const launch_tuning_artifact = options.tuning.artifact(.launch);
    if (launch_tuning_artifact.len != 0) {
        const records = try decodeLaunchTuningArtifact(allocator, launch_tuning_artifact);
        defer allocator.free(records);
        try tuning_cache.importRecords(records);
        try options.instrumentation.record(.import_launch_tuning, tuning_start);
    }

    var loaded_kernels = try loadKernelsWithInstrumentation(
        allocator,
        handle,
        compiled_fragment.artifactPlan(),
        options.instrumentation,
        options.load_refusal,
        options.body_compilation_policy,
        options.body_resource_policy,
        options.body_admission_failure,
    );
    var kernels_owned = true;
    errdefer if (kernels_owned) loaded_kernels.deinit();

    const state = allocator.create(LoadedFragmentState) catch return error.OutOfMemory;
    var state_owned = true;
    errdefer if (state_owned) allocator.destroy(state);
    state.* = .{
        .allocator = allocator,
        .compiled_fragment = compiled_fragment,
        .loaded_kernels = loaded_kernels,
        .tuning_cache = tuning_cache,
    };
    compiled_owned = false;
    tuning_owned = false;
    kernels_owned = false;
    state_owned = false;
    const fragment: *LoadedFragment = @ptrCast(state);
    errdefer fragment.deinit();
    return fragment;
}

pub fn compileFragmentFromPreparedModule(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    prepared: *const preparation.pipeline.BackendPreparedModule,
    options: FragmentCompilerOptions,
    workspace: []u8,
    comptime configuration: choir.product.operation.Configuration,
) !*exec_product.CompiledFragment {
    const job = try createArtifactJobFromPreparedModule(
        allocator,
        handle,
        prepared,
        options,
        workspace,
        configuration,
    );
    defer job.deinit();
    const start = nowNs();
    const fragment = try exec_product.compileFragmentFromArtifactJob(allocator, job);
    errdefer fragment.deinit();
    try options.instrumentation.record(.compile_fragment, start);
    return fragment;
}

pub fn createArtifactJobFromPreparedModule(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    prepared: *const preparation.pipeline.BackendPreparedModule,
    options: FragmentCompilerOptions,
    workspace: []u8,
    comptime configuration: choir.product.operation.Configuration,
) !*artifact_product.ArtifactJob {
    const start = nowNs();
    const profile = try backendTargetProfile(
        handle,
        options.artifact_format,
        options.math_tier,
    );
    var plan = try artifact_product.createBackendArtifactPlanFromPreparedModule(
        allocator,
        profile,
        prepared,
        artifactPlanOptions(options),
        workspace,
        configuration,
    );
    var plan_owned = true;
    errdefer if (plan_owned) plan.deinit();
    const job = try artifact_product.ArtifactJob.init(allocator, plan);
    plan_owned = false;
    errdefer job.deinit();
    try options.instrumentation.record(.plan_create_backend_artifacts, start);
    return job;
}

pub fn compileFragmentFromPreparedJob(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    prepared: *preparation.BackendPreparedJob,
    options: FragmentCompilerOptions,
) !*exec_product.CompiledFragment {
    const artifact_module = try createArtifactJobFromPreparedJob(
        allocator,
        handle,
        prepared,
        options,
    );
    defer artifact_module.deinit();
    const exec_start = nowNs();
    const fragment = try exec_product.compileFragmentFromArtifactJob(allocator, artifact_module);
    errdefer fragment.deinit();
    try options.instrumentation.record(.compile_fragment, exec_start);
    return fragment;
}

pub fn createArtifactJobFromPreparedJob(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    prepared: *preparation.BackendPreparedJob,
    options: FragmentCompilerOptions,
) !*artifact_product.ArtifactJob {
    const target_module = try prepared.targetModule();
    const existing_profile = preparation.target.readBackendTargetProfile(target_module.choir_module);
    const requested_format = options.artifact_format orelse
        if (existing_profile) |existing| existing.artifact_format else null;
    const profile = try backendTargetProfile(
        handle,
        requested_format,
        options.math_tier,
    );
    const artifact_start = nowNs();
    const artifact_module = try artifact_product.createArtifactJobFromTargetJob(
        allocator,
        profile,
        target_module,
        artifactPlanOptions(options),
    );
    errdefer artifact_module.deinit();
    try options.instrumentation.record(.plan_create_backend_artifacts, artifact_start);
    return artifact_module;
}

pub const FragmentPreparationPlan = struct {
    allocator: std.mem.Allocator,
    decoded_family_tuning: ?kernel_library.tuning.OwnedFamilyTuningRecords,
    decoded_family_tuning_reader: kernel_library.tuning.FamilyTuningReader,
    matrix_product_tuning_records: []kernel_library.tuning.MatrixProductFamilyScheduleTuningRecord,
    generated_scan_schedule_decisions: []preparation.target.GeneratedScanScheduleDecision,
    generated_row_pipeline_schedule_decisions: []preparation.target.GeneratedRowPipelineScheduleDecision,
    run_options: preparation.BackendPreparationRunOptions,

    pub fn init(
        self: *FragmentPreparationPlan,
        allocator: std.mem.Allocator,
        handle: gpu.BackendHandle,
        options: FragmentCompilerOptions,
    ) !void {
        if (options.numerical_profile == .reproducible and options.math_tier != .exact) {
            return error.CapabilityMismatch;
        }
        const target_profile = try backendTargetProfile(
            handle,
            options.artifact_format,
            options.math_tier,
        );
        self.allocator = allocator;
        self.decoded_family_tuning = null;
        self.matrix_product_tuning_records = &.{};
        self.generated_scan_schedule_decisions = &.{};
        self.generated_row_pipeline_schedule_decisions = &.{};
        errdefer self.deinit();

        var family_tuning = options.tuning.familyReader();
        const family_tuning_artifact = options.tuning.artifact(.family);
        if (family_tuning == null and family_tuning_artifact.len != 0) {
            self.decoded_family_tuning = try kernel_library.tuning.decodeFamilyTuningArtifact(
                allocator,
                family_tuning_artifact,
            );
            self.decoded_family_tuning_reader = kernel_library.tuning.FamilyTuningReader.init(
                try handle.queryCapabilities(),
                self.decoded_family_tuning.?.table(),
            );
            family_tuning = &self.decoded_family_tuning_reader;
        }

        var matrix_product_tuning: ?kernel_library.linalg.MatrixProductScheduleReader = null;
        const matrix_product_tuning_artifact = options.tuning.artifact(.matrix_product_schedule);
        if (!options.schedules.has(.matrix_product) and
            matrix_product_tuning_artifact.len != 0)
        {
            const decoded = try schedule_tuning.decodeMatrixProductFamilyScheduleTuningArtifact(
                allocator,
                matrix_product_tuning_artifact,
            );
            defer allocator.free(decoded);
            var cache = schedule_tuning.MatrixProductFamilyScheduleTuningCache.init(allocator);
            defer cache.deinit();
            try cache.importRecords(decoded);
            self.matrix_product_tuning_records = try cache.exportRecords(allocator);
            matrix_product_tuning = .{
                .device = (try handle.queryCapabilities()).identity,
                .format = target_profile.artifact_format,
                .records = self.matrix_product_tuning_records,
            };
        }

        const generated_scan_tuning_artifact = options.tuning.artifact(.generated_scan_schedule);
        if (options.schedules.get(.generated_scan)) |schedule| {
            const decisions = allocator.alloc(
                preparation.target.GeneratedScanScheduleDecision,
                1,
            ) catch return error.OutOfMemory;
            decisions[0] = .{ .schedule = schedule };
            self.generated_scan_schedule_decisions = decisions;
        } else if (generated_scan_tuning_artifact.len != 0) {
            const records = try schedule_tuning.decodeGeneratedScanScheduleTuningArtifact(
                allocator,
                generated_scan_tuning_artifact,
            );
            defer allocator.free(records);
            const caps = try handle.queryCapabilities();
            var decisions = std.ArrayListUnmanaged(
                preparation.target.GeneratedScanScheduleDecision,
            ).empty;
            errdefer decisions.deinit(allocator);
            for (records) |record| {
                if (record.key.format != target_profile.artifact_format) continue;
                if (record.key.dtype != .f32) continue;
                var candidate_buffer: [preparation.kernelization.max_scan_schedule_candidates]preparation.target.GeneratedScanSchedule = undefined;
                const candidates = preparation.kernelization.scanScheduleCandidates(
                    record.key.total,
                    record.key.dtype,
                    target_profile.artifact_format,
                    &candidate_buffer,
                );
                if (candidates.len < 2) continue;
                const key = try schedule_tuning.GeneratedScanScheduleTuningKey.init(caps, .{
                    .format = target_profile.artifact_format,
                    .total = record.key.total,
                    .dtype = record.key.dtype,
                    .schedule_version = preparation.kernelization.generated_scan_schedule_version,
                    .candidates = candidates,
                });
                if (!key.eql(record.key)) continue;
                decisions.append(allocator, .{
                    .total = record.key.total,
                    .schedule = record.selection.schedule,
                }) catch return error.OutOfMemory;
            }
            self.generated_scan_schedule_decisions = decisions.toOwnedSlice(
                allocator,
            ) catch return error.OutOfMemory;
        }

        const generated_row_pipeline_tuning_artifact = options.tuning.artifact(.generated_row_pipeline_schedule);
        if (options.schedules.get(.generated_row_pipeline)) |schedule| {
            const decisions = allocator.alloc(
                preparation.target.GeneratedRowPipelineScheduleDecision,
                1,
            ) catch return error.OutOfMemory;
            decisions[0] = .{ .schedule = schedule };
            self.generated_row_pipeline_schedule_decisions = decisions;
        } else if (generated_row_pipeline_tuning_artifact.len != 0) {
            const records = try schedule_tuning.decodeGeneratedRowPipelineScheduleTuningArtifact(
                allocator,
                generated_row_pipeline_tuning_artifact,
            );
            defer allocator.free(records);
            const caps = try handle.queryCapabilities();
            var decisions = std.ArrayListUnmanaged(
                preparation.target.GeneratedRowPipelineScheduleDecision,
            ).empty;
            errdefer decisions.deinit(allocator);
            for (records) |record| {
                if (record.key.format != target_profile.artifact_format) continue;
                if (record.key.dtype != .f32) continue;
                var candidate_buffer: [preparation.kernelization.max_row_pipeline_schedule_candidates]preparation.target.GeneratedRowPipelineSchedule = undefined;
                const candidates = preparation.kernelization.rowPipelineScheduleCandidates(
                    record.key.cols,
                    target_profile.artifact_format,
                    &candidate_buffer,
                );
                if (candidates.len < 2) continue;
                const key = try schedule_tuning.GeneratedRowPipelineScheduleTuningKey.init(caps, .{
                    .format = target_profile.artifact_format,
                    .rows = record.key.rows,
                    .cols = record.key.cols,
                    .dtype = record.key.dtype,
                    .schedule_version = preparation.kernelization.generated_row_pipeline_schedule_version,
                    .candidates = candidates,
                });
                if (!key.eql(record.key)) continue;
                decisions.append(allocator, .{
                    .shape = .{ .rows = record.key.rows, .cols = record.key.cols },
                    .schedule = record.selection.schedule,
                }) catch return error.OutOfMemory;
            }
            self.generated_row_pipeline_schedule_decisions = decisions.toOwnedSlice(
                allocator,
            ) catch return error.OutOfMemory;
        }

        const kernel_library_lowering: preparation.KernelLibraryLowering = if (options.kernel_call_registry != null)
            .enabled
        else
            .disabled;
        self.run_options = .{
            .failure = options.preparation_failure,
            .target_profile = target_profile,
            .numerical_profile = options.numerical_profile,
            .partition_fingerprint = options.partition_fingerprint,
            .generated_scan_schedules = self.generated_scan_schedule_decisions,
            .generated_row_pipeline_schedules = self.generated_row_pipeline_schedule_decisions,
            .tensor = .{
                .activation = .{ .kernel_library = kernel_library_lowering },
                .einsum = .{
                    .kernel_library = kernel_library_lowering,
                    .schedules = options.schedules.pick(&.{.matrix_product}),
                    .matrix_product_tuning = matrix_product_tuning,
                    .family_tuning = family_tuning,
                },
                .indexing = .{
                    .kernel_library = kernel_library_lowering,
                    .limits = options.indexing_limits,
                    .schedules = options.schedules.pick(&.{ .gather, .scatter, .scatter_add }),
                    .family_tuning = family_tuning,
                },
                .loss = .{
                    .kernel_library = kernel_library_lowering,
                    .schedules = options.schedules.pick(&.{.row_sparse_cross_entropy}),
                },
            },
        };
    }

    pub fn deinit(self: *FragmentPreparationPlan) void {
        if (self.generated_row_pipeline_schedule_decisions.len != 0) {
            self.allocator.free(self.generated_row_pipeline_schedule_decisions);
        }
        if (self.generated_scan_schedule_decisions.len != 0) {
            self.allocator.free(self.generated_scan_schedule_decisions);
        }
        self.allocator.free(self.matrix_product_tuning_records);
        if (self.decoded_family_tuning) |*owned| owned.deinit();
        self.* = undefined;
    }
};

pub fn prepareFragmentFromSemanticModule(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    module: *semantic.SemanticModule,
    options: FragmentCompilerOptions,
) !preparation.BackendPreparedJob {
    var module_owned = true;
    errdefer if (module_owned) module.deinit();

    var plan: FragmentPreparationPlan = undefined;
    try plan.init(allocator, handle, options);
    defer plan.deinit();

    module_owned = false;
    return try preparation.prepareBackendJobFromSemanticModule(allocator, module, plan.run_options);
}

pub fn compileFragmentFromSemanticModule(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    module: *semantic.SemanticModule,
    options: FragmentCompilerOptions,
) !*exec_product.CompiledFragment {
    var prepared = try prepareFragmentFromSemanticModule(allocator, handle, module, options);
    defer prepared.deinit();

    try recordBackendPreparationRun(options.instrumentation, prepared.run);
    return try compileFragmentFromPreparedJob(allocator, handle, &prepared, options);
}

fn nowNs() i128 {
    return choir.work.parallel.nowNanos(null);
}
