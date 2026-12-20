const std = @import("std");
const choir = @import("choir");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const artifact_product = @import("../artifact/root.zig");
const binding_mod = @import("binding.zig");
const control = @import("control.zig");
const candidate_mod = @import("candidate.zig");
const exec_product = @import("plan.zig");
const phase_mod = @import("phase.zig");
const tuning_mod = @import("tuning.zig");

const ElementCountBufferBinding = binding_mod.ElementCountBufferBinding;
const LaunchCandidateBenchmarkOptions = candidate_mod.LaunchCandidateBenchmarkOptions;
const LaunchCandidateSynchronization = candidate_mod.LaunchCandidateSynchronization;
const LaunchGraphPlan = exec_product.LaunchGraphPlan;
const LaunchOptions = exec_product.LaunchOptions;
const LaunchTuning = tuning_mod.LaunchTuning;
const LaunchCandidateMeasurement = tuning_mod.LaunchCandidateMeasurement;
const SlotBinding = binding_mod.SlotBinding;
const FragmentInstrumentation = phase_mod.FragmentInstrumentation;
const createDataflowLaunchGraphPlan = exec_product.createDataflowLaunchGraphPlan;
const launchGraphNeedsDependencyEvents = exec_product.launchGraphNeedsDependencyEvents;

pub const BodyAdmissionFailure = struct {
    launch_identity: ?artifact_product.KernelLaunchIdentity = null,
    kernel_id: ?usize = null,
    work_item_id: ?usize = null,
    refusal: gpu_abi.body.Refusal,
    measured: ?gpu_abi.body.Snapshot,
};

pub const LoadedKernel = gpu.LoadedKernel;
pub const PreparedKernelLaunch = gpu.PreparedKernelLaunch;

const KernelIdentity = struct {
    launch_identity: ?artifact_product.KernelLaunchIdentity = null,
    kernel_id: usize,
    work_item_id: usize,
};

const max_launch_arguments = gpu.prepared.max_launch_arguments;
const max_ordered_fills = gpu.prepared.max_ordered_fills;

pub const ResolvedKernelLaunch = struct {
    statistics: ?*exec_product.LaunchStatistics = null,
    kernel_index: usize,
    buffers: []const gpu.BufferBinding,
    views: []const control.View,
    scalars: []gpu_abi.ScalarArgument,
    order: ?[]const gpu.PhysicalArgument,
    runtime_scalars: []const gpu_abi.ScalarArgument,
};

pub const PreparedSequenceDispatch = struct {
    dispatch: gpu.contract.SequenceDispatch,
    fills: [max_ordered_fills]gpu.OrderedFill = undefined,
    fill_count: u8 = 0,
};

fn translateBodyFailure(
    identities: []const KernelIdentity,
    failure: ?gpu.BodyAdmissionFailure,
) ?BodyAdmissionFailure {
    const held = failure orelse return null;
    if (held.kernel_index) |index| {
        if (index < identities.len) {
            const identity = identities[index];
            return .{
                .launch_identity = identity.launch_identity,
                .kernel_id = identity.kernel_id,
                .work_item_id = identity.work_item_id,
                .refusal = held.refusal,
                .measured = held.measured,
            };
        }
    }
    return .{
        .refusal = held.refusal,
        .measured = held.measured,
    };
}

fn orderedFillForSlot(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    slot_id: usize,
    binding: gpu.BufferBinding,
    pattern: u32,
) gpu.BackendError!gpu.OrderedFill {
    const slot = artifact_plan.slotById(slot_id) orelse return error.InvalidArtifact;
    const byte_size = slot.byte_size orelse return error.UnsupportedOperation;
    if (byte_size == 0 or byte_size % @sizeOf(u32) != 0) return error.InvalidArtifact;
    return .{
        .buffer = binding.handle,
        .byte_size = byte_size,
        .pattern = pattern,
    };
}

fn orderedFillForResolved(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    slot_id: usize,
    resolved: ResolvedKernelLaunch,
    bank: usize,
    pattern: u32,
) gpu.BackendError!gpu.OrderedFill {
    const view = resolved.views[bank];
    const exclusive = view.version != null or
        (view.byte_offset == 0 and view.footprint_bytes == view.allocation_bytes);
    if (view.byte_offset != 0 or !exclusive) return error.UnsupportedOperation;
    return orderedFillForSlot(artifact_plan, slot_id, resolved.buffers[bank], pattern);
}

pub const LoadedKernels = struct {
    allocator: std.mem.Allocator,
    gpu_kernels: gpu.LoadedKernels,
    identities: []KernelIdentity,

    pub fn handle(self: LoadedKernels) gpu.BackendHandle {
        return self.gpu_kernels.handle;
    }

    pub fn kernels(self: *const LoadedKernels) []const LoadedKernel {
        return self.gpu_kernels.items();
    }

    pub fn kernelId(self: *const LoadedKernels, kernel_index: usize) gpu.BackendError!usize {
        if (kernel_index >= self.identities.len) return error.InvalidArtifact;
        return self.identities[kernel_index].kernel_id;
    }

    pub fn admitBodyGeometry(
        self: *const LoadedKernels,
        kernel_index: usize,
        geometry: gpu_abi.LaunchGeometry,
        failure: ?*?BodyAdmissionFailure,
    ) gpu.BackendError!void {
        if (failure) |report| report.* = null;
        var gpu_failure: ?gpu.BodyAdmissionFailure = null;
        self.gpu_kernels.admitBodyGeometry(kernel_index, geometry, if (failure != null) &gpu_failure else null) catch |err| {
            if (failure) |report| report.* = translateBodyFailure(self.identities, gpu_failure);
            return err;
        };
    }

    pub fn deinit(self: *LoadedKernels) void {
        self.gpu_kernels.deinit();
        if (self.identities.len != 0) self.allocator.free(self.identities);
        self.* = undefined;
    }

    pub fn kernelCount(self: LoadedKernels) usize {
        return self.gpu_kernels.count();
    }

    pub fn launchKernel(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        kernel_index: usize,
        slot_bindings: []const SlotBinding,
        element_count_buffer: ?gpu.BufferBinding,
        options: LaunchOptions,
    ) gpu.BackendError!void {
        var prepared = try self.prepareKernelLaunch(artifact_plan, kernel_index, slot_bindings, element_count_buffer, options);
        if (!prepared.runtime_bound) return error.LaunchArgumentMismatch;
        try self.launchPreparedKernel(artifact_plan, &prepared, options);
    }

    pub fn prepareKernelLaunch(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        kernel_index: usize,
        slot_bindings: []const SlotBinding,
        element_count_buffer: ?gpu.BufferBinding,
        launch_options: LaunchOptions,
    ) gpu.BackendError!PreparedKernelLaunch {
        if (kernel_index >= self.identities.len or kernel_index >= artifact_plan.kernels.items.len) {
            return error.InvalidArtifact;
        }
        const identity = self.identities[kernel_index];
        const planned = artifact_plan.kernels.items[kernel_index];
        if (identity.kernel_id != planned.kernel_id or identity.work_item_id != planned.work_item_id) {
            return error.InvalidArtifact;
        }
        try self.gpu_kernels.validateArtifact(kernel_index, &planned.artifact);

        const has_count_buffer = planned.element_count_argument == .device_buffer_u32;
        const buffer_count = 1 + planned.input_slot_ids.len + @intFromBool(has_count_buffer);
        if (buffer_count > max_launch_arguments) return error.LaunchArgumentMismatch;
        var binding_storage: [max_launch_arguments]gpu.BufferBinding = undefined;
        const bindings = binding_storage[0..buffer_count];

        var binding_index: usize = 0;
        bindings[binding_index] = try binding_mod.bindingForSlot(
            slot_bindings,
            planned.output_slot_id,
            planned.bankAccess(0),
        );
        binding_index += 1;
        for (planned.input_slot_ids, 0..) |slot_id, input_index| {
            const writable = planned.scratch_fill_pattern != null and
                input_index + 1 == planned.input_slot_ids.len;
            bindings[binding_index] = try binding_mod.bindingForSlot(
                slot_bindings,
                slot_id,
                if (writable) .read_write else .read_only,
            );
            binding_index += 1;
        }
        if (has_count_buffer) {
            bindings[binding_index] = binding_mod.countBinding(
                element_count_buffer orelse return error.LaunchArgumentMismatch,
            );
            binding_index += 1;
        }

        const runtime_scalar_count: usize = @intCast(planned.runtime_scalar_argument_count);
        var scalar_placeholders: [max_launch_arguments]gpu_abi.ScalarArgument = @splat(.{ .u32 = 0 });
        if (runtime_scalar_count > max_launch_arguments) return error.LaunchArgumentMismatch;
        const runtime_bound = runtime_scalar_count == 0 or launch_options.runtime_scalar_arguments.len != 0 or planned.runtime_scalar_defaults.len != 0;
        const runtime_scalar_arguments: []const gpu_abi.ScalarArgument = if (!runtime_bound)
            scalar_placeholders[0..runtime_scalar_count]
        else if (runtime_scalar_count ==
            0)
            &.{}
        else if (launch_options.runtime_scalar_arguments.len != 0)
            launch_options.runtime_scalar_arguments
        else
            planned.runtime_scalar_defaults;
        if (runtime_scalar_arguments.len != runtime_scalar_count) {
            return error.LaunchArgumentMismatch;
        }
        const count_scalar_count: usize = @intFromBool(
            planned.element_count_argument == .scalar_u32,
        );
        const scalar_count = count_scalar_count +
            runtime_scalar_count + planned.static_arguments.len;
        if (buffer_count + scalar_count > max_launch_arguments) {
            return error.LaunchArgumentMismatch;
        }
        var scalar_argument_storage: [max_launch_arguments]gpu_abi.ScalarArgument = undefined;
        const scalar_storage = scalar_argument_storage[0..scalar_count];

        var scalar_index: usize = 0;
        switch (planned.element_count_argument) {
            .none, .device_buffer_u32 => {},
            .scalar_u32 => {
                if (planned.element_count_argument_value > std.math.maxInt(u32)) {
                    return error.LaunchArgumentMismatch;
                }
                scalar_storage[scalar_index] = .{
                    .u32 = @intCast(planned.element_count_argument_value),
                };
                scalar_index += 1;
            },
        }
        if (runtime_scalar_count != 0) {
            @memcpy(
                scalar_storage[scalar_index..][0..runtime_scalar_count],
                runtime_scalar_arguments,
            );
            scalar_index += runtime_scalar_count;
        }
        if (planned.static_arguments.len != 0) {
            @memcpy(
                scalar_storage[scalar_index..][0..planned.static_arguments.len],
                planned.static_arguments,
            );
            scalar_index += planned.static_arguments.len;
        }

        const geometry = if (runtime_bound)
            try launchGeometryForPlanned(planned, runtime_scalar_arguments, launch_options.tuning)
        else
            planned.launch_resources.geometry;
        if (runtime_bound and planned.kernel_call_launch != null and runtime_scalar_count != 0) {
            try @import("../kernel/root.zig").call.bindHostLoopLaunchShape(
                artifact_plan.format,
                geometry,
                scalar_storage[scalar_count - planned.static_arguments.len ..],
            );
        }

        var fills: [max_ordered_fills]gpu.OrderedFill = undefined;
        var fill_count: usize = 0;
        if (planned.output_fill_pattern) |pattern| {
            fills[fill_count] = try orderedFillForSlot(artifact_plan, planned.output_slot_id, bindings[0], pattern);
            fill_count += 1;
        }
        if (planned.scratch_fill_pattern) |pattern| {
            fills[fill_count] = try orderedFillForSlot(
                artifact_plan,
                planned.input_slot_ids[planned.input_slot_ids.len - 1],
                bindings[planned.input_slot_ids.len],
                pattern,
            );
            fill_count += 1;
        }

        return self.gpu_kernels.prepareLaunch(.{
            .kernel_index = kernel_index,
            .artifact = &planned.artifact,
            .buffers = bindings[0..binding_index],
            .scalars = scalar_storage[0..scalar_index],
            .runtime_scalar_offset = count_scalar_count,
            .runtime_scalar_count = runtime_scalar_count,
            .runtime_bound = runtime_bound,
            .geometry = geometry,
            .parallel_host_loop = planned.parallelHostLoopAdmitted(),
            .fills = fills[0..fill_count],
        });
    }

    pub fn bindPreparedScalars(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        prepared: *PreparedKernelLaunch,
        values: []const gpu_abi.ScalarArgument,
        tuning: LaunchTuning,
    ) gpu.BackendError!void {
        if (prepared.kernel_index >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
        if (values.len != prepared.runtime_scalar_count) return error.LaunchArgumentMismatch;
        const planned = artifact_plan.kernels.items[prepared.kernel_index];
        const geometry = try launchGeometryForPlanned(planned, values, tuning);
        try self.gpu_kernels.bindPreparedScalars(prepared, values, geometry, null);
        if (planned.kernel_call_launch != null and values.len != 0 and artifact_plan.format.usesHostLoopLaunch()) {
            const shape_count = gpu_abi.launch_shape_argument_count;
            if (planned.static_arguments.len < shape_count or prepared.scalar_count < shape_count) {
                return error.InvalidArtifact;
            }
            var shape_scalars: [shape_count]gpu_abi.ScalarArgument = undefined;
            try @import("../kernel/root.zig").call.bindHostLoopLaunchShape(
                artifact_plan.format,
                geometry,
                &shape_scalars,
            );
            try prepared.bindScalarRange(prepared.scalar_count - shape_count, &shape_scalars);
        }
    }

    pub fn launchPreparedKernel(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        prepared: *PreparedKernelLaunch,
        options: LaunchOptions,
    ) gpu.BackendError!void {
        if (prepared.kernel_index >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
        const planned = &artifact_plan.kernels.items[prepared.kernel_index];
        try self.gpu_kernels.launchPrepared(prepared, &planned.artifact, .{
            .stream = options.stream,
            .wait_events = options.wait_events,
            .signal_event = options.signal_event,
        });
    }

    pub fn launchResolved(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        resolved: ResolvedKernelLaunch,
        options: LaunchOptions,
    ) gpu.BackendError!void {
        if (resolved.kernel_index >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
        const planned = &artifact_plan.kernels.items[resolved.kernel_index];
        try self.gpu_kernels.validateArtifact(resolved.kernel_index, &planned.artifact);
        const supplied = if (resolved.runtime_scalars.len != 0) resolved.runtime_scalars else planned.runtime_scalar_defaults;
        const geometry = try launchGeometryForPlanned(planned.*, supplied, options.tuning);
        if (planned.kernel_call_launch != null and planned.runtime_scalar_argument_count != 0) {
            try @import("../kernel/root.zig").call.bindHostLoopLaunchShape(
                artifact_plan.format,
                geometry,
                resolved.scalars[resolved.scalars.len - planned.static_arguments.len ..],
            );
        }
        var fills: [max_ordered_fills]gpu.OrderedFill = undefined;
        var fill_count: usize = 0;
        if (planned.output_fill_pattern) |pattern| {
            fills[fill_count] = try orderedFillForResolved(artifact_plan, planned.output_slot_id, resolved, 0, pattern);
            fill_count += 1;
        }
        if (planned.scratch_fill_pattern) |pattern| {
            fills[fill_count] = try orderedFillForResolved(
                artifact_plan,
                planned.input_slot_ids[planned.input_slot_ids.len - 1],
                resolved,
                planned.input_slot_ids.len,
                pattern,
            );
            fill_count += 1;
        }
        try self.gpu_kernels.launchDirect(.{
            .kernel_index = resolved.kernel_index,
            .artifact = &planned.artifact,
            .buffers = resolved.buffers,
            .scalars = resolved.scalars,
            .argument_order = resolved.order,
            .geometry = geometry,
            .parallel_host_loop = planned.parallelHostLoopAdmitted(),
            .fills = fills[0..fill_count],
            .stream = options.stream,
            .wait_events = options.wait_events,
            .signal_event = options.signal_event,
        });
        if (resolved.statistics) |statistics| statistics.record(geometry);
    }

    pub fn prepareSequenceDispatch(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        resolved: ResolvedKernelLaunch,
        tuning: LaunchTuning,
    ) gpu.BackendError!PreparedSequenceDispatch {
        if (resolved.kernel_index >= artifact_plan.kernels.items.len or
            resolved.kernel_index >= self.gpu_kernels.kernels.len) return error.InvalidArtifact;
        const planned = &artifact_plan.kernels.items[resolved.kernel_index];
        try self.gpu_kernels.validateArtifact(resolved.kernel_index, &planned.artifact);
        const supplied = if (resolved.runtime_scalars.len != 0) resolved.runtime_scalars else planned.runtime_scalar_defaults;
        const geometry = try launchGeometryForPlanned(planned.*, supplied, tuning);
        try self.gpu_kernels.admitBodyGeometry(resolved.kernel_index, geometry, null);
        if (planned.kernel_call_launch != null and planned.runtime_scalar_argument_count != 0) {
            try @import("../kernel/root.zig").call.bindHostLoopLaunchShape(
                artifact_plan.format,
                geometry,
                resolved.scalars[resolved.scalars.len - planned.static_arguments.len ..],
            );
        }
        var result: PreparedSequenceDispatch = .{
            .dispatch = .{
                .launch = .{
                    .artifact = &planned.artifact,
                    .loaded_artifact = self.gpu_kernels.kernels[resolved.kernel_index].loaded_artifact,
                    .buffers = resolved.buffers,
                    .scalar_arguments = resolved.scalars,
                    .argument_order = resolved.order,
                    .geometry = geometry,
                    .diagnostic_id = planned.artifact.diagnostic_id,
                    .parallel_host_loop = planned.parallelHostLoopAdmitted(),
                },
                .name = if (planned.artifact.entry_name.len != 0) planned.artifact.entry_name else "accy_dispatch",
            },
        };
        if (planned.output_fill_pattern) |pattern| {
            result.fills[result.fill_count] = try orderedFillForResolved(artifact_plan, planned.output_slot_id, resolved, 0, pattern);
            result.fill_count += 1;
        }
        if (planned.scratch_fill_pattern) |pattern| {
            result.fills[result.fill_count] = try orderedFillForResolved(
                artifact_plan,
                planned.input_slot_ids[planned.input_slot_ids.len - 1],
                resolved,
                planned.input_slot_ids.len,
                pattern,
            );
            result.fill_count += 1;
        }
        return result;
    }

    pub fn executeOrderedFills(
        self: *const LoadedKernels,
        fills: []const gpu.OrderedFill,
        stream: ?gpu.StreamHandle,
    ) gpu.BackendError!void {
        _ = try self.gpu_kernels.executeOrderedFills(fills, stream, &.{});
    }

    pub fn validateRuntimeScalars(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        kernel_index: usize,
        values: []const gpu_abi.ScalarArgument,
    ) gpu.BackendError!void {
        _ = self;
        const planned = artifact_plan.kernels.items[kernel_index];
        if (planned.kernel_call_launch) |launch| switch (launch) {
            .derived => |derived| _ = try derived.geometry(values),
            .fixed => {},
        };
    }

    pub fn launchKernelWithArguments(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        kernel_index: usize,
        buffers: []const gpu.BufferBinding,
        scalar_arguments: []const gpu_abi.ScalarArgument,
        launch_options: LaunchOptions,
    ) gpu.BackendError!void {
        if (kernel_index >= self.identities.len or kernel_index >= artifact_plan.kernels.items.len) {
            return error.InvalidArtifact;
        }
        const identity = self.identities[kernel_index];
        const planned = artifact_plan.kernels.items[kernel_index];
        if (identity.kernel_id != planned.kernel_id or identity.work_item_id != planned.work_item_id) {
            return error.InvalidArtifact;
        }
        if (planned.compile.source != .choir_kernel) return error.UnsupportedOperation;
        const candidate_index = try launch_options.tuning.selectedCandidateIndex(planned);
        const geometry = if (planned.launch_resources.candidate_count == 0)
            planned.launch_resources.geometry
        else if (candidate_index < planned.launch_resources.candidate_count)
            planned.launch_resources.candidates[candidate_index].geometry
        else
            return error.LaunchArgumentMismatch;

        try self.gpu_kernels.launchDirect(.{
            .kernel_index = kernel_index,
            .artifact = &planned.artifact,
            .buffers = buffers,
            .scalars = scalar_arguments,
            .geometry = geometry,
            .admit_body = false,
            .stream = launch_options.stream,
            .wait_events = launch_options.wait_events,
            .signal_event = launch_options.signal_event,
        });
    }

    pub fn measureLaunchCandidates(
        self: *const LoadedKernels,
        result_allocator: std.mem.Allocator,
        scratch: std.mem.Allocator,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        kernel_index: usize,
        slot_bindings: []const SlotBinding,
        element_count_buffer: ?gpu.BufferBinding,
        options: LaunchCandidateBenchmarkOptions,
    ) gpu.BackendError![]LaunchCandidateMeasurement {
        if (options.samples == 0) return error.LaunchArgumentMismatch;
        if (kernel_index >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
        const planned = artifact_plan.kernels.items[kernel_index];
        if (planned.launch_resources.candidate_count == 0) return error.LaunchArgumentMismatch;

        const measurements = result_allocator.alloc(
            LaunchCandidateMeasurement,
            planned.launch_resources.candidate_count,
        ) catch return error.OutOfMemory;
        errdefer result_allocator.free(measurements);

        const sample_times = scratch.alloc(u64, options.samples) catch return error.OutOfMemory;
        defer scratch.free(sample_times);

        for (measurements, 0..) |*measurement, candidate_index| {
            var warmup_index: u32 = 0;
            while (warmup_index < options.warmup) : (warmup_index += 1) {
                try self.launchKernelCandidate(
                    artifact_plan,
                    kernel_index,
                    slot_bindings,
                    element_count_buffer,
                    options.base_options,
                    planned.kernel_id,
                    candidate_index,
                );
                try self.synchronizeMeasuredLaunch(options.base_options, options.synchronize);
            }

            for (sample_times) |*sample| {
                const start = nowNs();
                try self.launchKernelCandidate(
                    artifact_plan,
                    kernel_index,
                    slot_bindings,
                    element_count_buffer,
                    options.base_options,
                    planned.kernel_id,
                    candidate_index,
                );
                try self.synchronizeMeasuredLaunch(options.base_options, options.synchronize);
                sample.* = elapsedNs(start);
            }

            std.mem.sort(u64, sample_times, {}, std.sort.asc(u64));
            measurement.* = .{
                .kernel_id = planned.kernel_id,
                .candidate_index = candidate_index,
                .median_ns = sample_times[sample_times.len / 2],
                .sample_count = options.samples,
            };
        }

        return measurements;
    }

    fn launchKernelCandidate(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        kernel_index: usize,
        slot_bindings: []const SlotBinding,
        element_count_buffer: ?gpu.BufferBinding,
        base_options: LaunchOptions,
        kernel_id: usize,
        candidate_index: usize,
    ) gpu.BackendError!void {
        const forced_measurement = [_]LaunchCandidateMeasurement{.{
            .kernel_id = kernel_id,
            .candidate_index = candidate_index,
            .median_ns = 0,
        }};
        var launch_options = base_options;
        launch_options.tuning = .{ .measurements = &forced_measurement };
        try self.launchKernel(
            artifact_plan,
            kernel_index,
            slot_bindings,
            element_count_buffer,
            launch_options,
        );
    }

    fn synchronizeMeasuredLaunch(
        self: *const LoadedKernels,
        launch_options: LaunchOptions,
        synchronization: LaunchCandidateSynchronization,
    ) gpu.BackendError!void {
        switch (synchronization) {
            .none => {},
            .device => try self.gpu_kernels.handle.synchronize(.{ .scope = .device }),
            .stream => try self.gpu_kernels.handle.synchronize(.{
                .scope = .stream,
                .stream = launch_options.stream orelse return error.LaunchArgumentMismatch,
            }),
            .event => try self.gpu_kernels.handle.synchronize(.{
                .scope = .event,
                .event = launch_options.signal_event orelse return error.LaunchArgumentMismatch,
            }),
        }
    }

    pub fn launchAll(
        self: *const LoadedKernels,
        scratch: std.mem.Allocator,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        slot_bindings: []const SlotBinding,
        element_count_buffers: []const ElementCountBufferBinding,
    ) gpu.BackendError!void {
        try self.launchAllWithOptions(
            scratch,
            artifact_plan,
            slot_bindings,
            element_count_buffers,
            .{},
        );
    }

    pub fn launchAllWithOptions(
        self: *const LoadedKernels,
        scratch: std.mem.Allocator,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        slot_bindings: []const SlotBinding,
        element_count_buffers: []const ElementCountBufferBinding,
        launch_options: LaunchOptions,
    ) gpu.BackendError!void {
        if (self.identities.len != artifact_plan.kernels.items.len) return error.InvalidArtifact;
        var graph = try createDataflowLaunchGraphPlan(scratch, artifact_plan, launch_options);
        defer graph.deinit();
        try self.launchGraph(
            scratch,
            artifact_plan,
            slot_bindings,
            element_count_buffers,
            graph.plan(),
        );
    }

    pub fn launchGraph(
        self: *const LoadedKernels,
        scratch: std.mem.Allocator,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        slot_bindings: []const SlotBinding,
        element_count_buffers: []const ElementCountBufferBinding,
        graph: LaunchGraphPlan,
    ) gpu.BackendError!void {
        if (self.identities.len != artifact_plan.kernels.items.len) return error.InvalidArtifact;
        if (launchGraphNeedsDependencyEvents(graph)) return error.UnsupportedOperation;
        try self.launchGraphHostOrder(
            scratch,
            artifact_plan,
            slot_bindings,
            element_count_buffers,
            graph,
        );
    }

    fn launchGraphHostOrder(
        self: *const LoadedKernels,
        scratch: std.mem.Allocator,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        slot_bindings: []const SlotBinding,
        element_count_buffers: []const ElementCountBufferBinding,
        graph: LaunchGraphPlan,
    ) gpu.BackendError!void {
        if (!graph.validated) {
            try exec_product.validateLaunchGraph(scratch, artifact_plan, graph, false);
        }

        for (graph.nodes) |node| {
            try self.launchGraphNodeHostOrder(artifact_plan, slot_bindings, element_count_buffers, node);
        }
    }

    fn launchGraphNodeHostOrder(
        self: *const LoadedKernels,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        slot_bindings: []const SlotBinding,
        element_count_buffers: []const ElementCountBufferBinding,
        node: exec_product.LaunchGraphNode,
    ) gpu.BackendError!void {
        const identity = self.identities[node.kernel_index];
        try self.launchKernel(
            artifact_plan,
            node.kernel_index,
            slot_bindings,
            binding_mod.elementCountBufferForKernel(element_count_buffers, identity.kernel_id),
            .{
                .stream = node.stream,
                .wait_events = node.wait_events,
                .signal_event = node.signal_event,
                .tuning = node.tuning,
                .runtime_scalar_arguments = node.runtime_scalar_arguments,
            },
        );
    }
};

pub fn loadKernels(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    artifact_plan: *const artifact_product.BackendArtifactPlan,
) !LoadedKernels {
    return try loadKernelsWithInstrumentation(allocator, handle, artifact_plan, .{}, null, .{}, null, null);
}

pub fn loadKernelsWithInstrumentation(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    instrumentation: FragmentInstrumentation,
    refusal: ?*gpu_abi.Refusal,
    compilation_policy: gpu_abi.body.CompilationPolicy,
    body_policy: ?gpu_abi.body.Policy,
    body_failure: ?*?BodyAdmissionFailure,
) !LoadedKernels {
    if (body_failure) |report| report.* = null;
    const planned_kernels = artifact_plan.kernels.items;
    for (planned_kernels) |planned| {
        if (planned.launch_identity) |identity| try identity.require(planned.kernel_id, planned.work_item_id);
    }

    const identities: []KernelIdentity = if (planned_kernels.len == 0)
        &.{}
    else
        allocator.alloc(KernelIdentity, planned_kernels.len) catch return error.OutOfMemory;
    errdefer if (identities.len != 0) allocator.free(identities);

    var stack_specs: [32]gpu.prepared.KernelLoadSpec = undefined;
    const heap_specs: ?[]gpu.prepared.KernelLoadSpec = if (planned_kernels.len > stack_specs.len)
        allocator.alloc(gpu.prepared.KernelLoadSpec, planned_kernels.len) catch return error.OutOfMemory
    else
        null;
    defer if (heap_specs) |slice| allocator.free(slice);
    const specs: []gpu.prepared.KernelLoadSpec = if (heap_specs) |slice| slice else stack_specs[0..planned_kernels.len];

    for (planned_kernels, 0..) |*planned, index| {
        identities[index] = .{
            .launch_identity = planned.launch_identity,
            .kernel_id = planned.kernel_id,
            .work_item_id = planned.work_item_id,
        };
        specs[index] = .{
            .artifact = &planned.artifact,
            .geometry = planned.launch_resources.geometry,
            .compilation_body = planned.compile.body,
        };
    }

    const load_start = nowNs();
    var gpu_failure: ?gpu.BodyAdmissionFailure = null;
    var gpu_kernels = gpu.LoadedKernels.init(allocator, handle, specs, .{
        .refusal = refusal,
        .compilation_policy = compilation_policy,
        .body_policy = body_policy,
        .body_failure = if (body_failure != null) &gpu_failure else null,
    }) catch |err| {
        if (body_failure) |report| report.* = translateBodyFailure(identities, gpu_failure);
        return err;
    };
    errdefer gpu_kernels.deinit();

    try instrumentation.record(.load_backend_artifacts, load_start);
    return .{
        .allocator = allocator,
        .gpu_kernels = gpu_kernels,
        .identities = identities,
    };
}

fn launchGeometryForPlanned(
    planned: artifact_product.PlannedKernel,
    runtime_scalar_arguments: []const gpu_abi.ScalarArgument,
    tuning: LaunchTuning,
) gpu.BackendError!gpu_abi.LaunchGeometry {
    if (planned.kernel_call_launch) |launch| {
        switch (launch) {
            .derived => |derived| return derived.geometry(runtime_scalar_arguments),
            .fixed => {},
        }
    }
    const candidate_index = try tuning.selectedCandidateIndex(planned);
    if (candidate_index >= planned.launch_resources.candidate_count) {
        return error.LaunchArgumentMismatch;
    }
    return planned.launch_resources.candidates[candidate_index].geometry;
}

fn nowNs() i128 {
    return choir.work.parallel.nowNanos(null);
}

fn elapsedNs(start: i128) u64 {
    const end = nowNs();
    if (end <= start) return 0;
    const elapsed = end - start;
    if (elapsed > std.math.maxInt(u64)) return std.math.maxInt(u64);
    return @intCast(elapsed);
}
