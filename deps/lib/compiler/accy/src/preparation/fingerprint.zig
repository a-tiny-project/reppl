const std = @import("std");
const choir = @import("choir");

const accy_choir = @import("accy_choir");
const bufferization = @import("bufferization/root.zig");
const fusion = @import("fusion/root.zig");
const kernelization = @import("kernelization/root.zig");
const layout = @import("layout.zig");
const memory_space = @import("memory.zig");
const outlining = @import("outlining/root.zig");
const schedule_planning = @import("schedule/root.zig");

const ir = choir.ir;
const outline_model = kernelization.product;
const Builder = choir.product.incremental.FingerprintBuilder;
const Numbering = choir.StableValueNumbering;

pub fn dispatch(
    allocator: std.mem.Allocator,
    module: *accy_choir.tensor.TensorJob,
    pipeline_name: []const u8,
) !u64 {
    comptime dispatchCoverage();
    var pass_ctx = module.passContext();
    defer pass_ctx.deinit();
    const root = module.choir_module;
    const fusion_plan = try fusion.getFusionPlanAnalysis(&pass_ctx, root);
    const schedule_plan = try schedule_planning.getSchedulePlanAnalysis(&pass_ctx, root);

    const limits = try Numbering.Limits.inspect(root);
    var numbering = try Numbering.init(allocator, limits);
    defer numbering.deinit(allocator);
    try numbering.activate();

    var builder = Builder{};
    builder.updateBytes(accy_choir.dispatch.product_name);
    builder.updateBytes(pipeline_name);
    const profile = @import("target.zig").readBackendTargetProfile(root);
    builder.updateBool(profile != null);
    if (profile) |value| {
        builder.updateEnumTag(value.backend_kind);
        builder.updateEnumTag(value.artifact_format);
        builder.updateEnumTag(value.math_tier);
        builder.updateU64(value.dtype_bits);
        builder.updateU64(value.feature_bits);
    }
    const numerical_profile = @import("target.zig").readNumericalProfile(root) orelse .reproducible;
    builder.updateEnumTag(numerical_profile);
    builder.updateOptionalU64(@import("target.zig").readPartitionFingerprint(root));
    updateFusionPlan(&builder, fusion_plan, &numbering);
    updateSchedulePlan(&builder, schedule_plan, &numbering);
    return builder.finish();
}

pub fn memory(
    allocator: std.mem.Allocator,
    module: *accy_choir.dispatch.DispatchJob,
    pipeline_name: []const u8,
) !u64 {
    comptime memoryCoverage();
    var pass_ctx = module.passContext();
    defer pass_ctx.deinit();
    const root = module.choir_module;
    const buffer_plan = try bufferization.getBufferPlanAnalysis(&pass_ctx, root);
    const space_plan = try memory_space.getMemorySpacePlanAnalysis(&pass_ctx, root);
    const layout_plan = try layout.getLayoutPlanAnalysis(&pass_ctx, root);

    const limits = try Numbering.Limits.inspect(root);
    var numbering = try Numbering.init(allocator, limits);
    defer numbering.deinit(allocator);
    try numbering.activate();

    var builder = Builder{};
    builder.updateBytes(accy_choir.memory.product_name);
    builder.updateBytes(pipeline_name);
    try updateBufferPlan(allocator, &builder, buffer_plan, &numbering);
    updateSpacePlan(&builder, space_plan, &numbering);
    updateLayoutPlan(&builder, layout_plan, &numbering);
    return builder.finish();
}

pub fn kernel(
    allocator: std.mem.Allocator,
    module: *accy_choir.memory.MemoryJob,
    pipeline_name: []const u8,
) !u64 {
    comptime kernelCoverage();
    var pass_ctx = module.passContext();
    defer pass_ctx.deinit();
    const root = module.choir_module;
    const outline_plan = try outlining.getKernelOutlinePlanAnalysis(&pass_ctx, root);
    const kernel_plan = try kernelization.getKernelizationAnalysis(&pass_ctx, root);

    const limits = try Numbering.Limits.inspect(root);
    var numbering = try Numbering.init(allocator, limits);
    defer numbering.deinit(allocator);
    try numbering.activate();

    var builder = Builder{};
    builder.updateBytes(accy_choir.gpu.product_name);
    builder.updateBytes(pipeline_name);
    const numerical_profile = @import("target.zig").readNumericalProfile(root) orelse .reproducible;
    builder.updateEnumTag(numerical_profile);
    builder.updateOptionalU64(@import("target.zig").readPartitionFingerprint(root));
    updateOutlinePlan(&builder, outline_plan, &numbering);
    try updateKernelPlan(allocator, &builder, kernel_plan);
    return builder.finish();
}

fn updateFusionPlan(
    builder: *Builder,
    plan: *const fusion.FusionPlanAnalysis,
    numbering: *Numbering,
) void {
    builder.updateBytes(fusion.fusion_plan_analysis_name);
    builder.updateUsize(plan.clusters.items.len);
    builder.updateUsize(plan.fused_op_count);
    builder.updateUsize(plan.max_cluster_len);
    for (plan.clusters.items) |cluster| {
        builder.updateEnumTag(cluster.kind);
        updateOperations(builder, numbering, cluster.ops);
    }
    updateOperations(builder, numbering, plan.elided.items);
}

fn updateSchedulePlan(
    builder: *Builder,
    plan: *const schedule_planning.SchedulePlanAnalysis,
    numbering: *Numbering,
) void {
    builder.updateBytes(schedule_planning.schedule_plan_analysis_name);
    builder.updateUsize(plan.work_items.items.len);
    builder.updateUsize(plan.single_work_count);
    builder.updateUsize(plan.fusion_work_count);
    builder.updateUsize(plan.kernel_call_work_count);
    builder.updateUsize(plan.scheduled_op_count);
    builder.updateU64(plan.total_static_elements);
    for (plan.work_items.items) |work| {
        builder.updateUsize(work.id);
        builder.updateEnumTag(work.kind);
        numbering.updateSubtreeFingerprint(builder, work.root);
        updateOperations(builder, numbering, work.ops);
        updateValue(builder, numbering, work.output_value);
        builder.updateU64(@backingInt(work.dtype));
        builder.updateUsize(work.rank);
        builder.updateU64(work.element_count);
        updateResources(builder, work.resources);
        builder.updateUsize(work.copies.len);
        for (work.copies) |copy| {
            builder.updateU32(copy.store);
            builder.updateUsize(copy.input_slot);
            builder.updateUsize(copy.output_slot);
            builder.updateU64(copy.elements);
            builder.updateEnumTag(copy.dtype);
        }
    }
}

fn updateResources(
    builder: *Builder,
    resources: schedule_planning.ScheduleResourceEstimate,
) void {
    builder.updateU64(resources.element_count);
    builder.updateU64(resources.element_size);
    builder.updateUsize(resources.op_count);
    builder.updateUsize(resources.external_input_value_count);
    builder.updateUsize(resources.external_operand_count);
    builder.updateUsize(resources.chain_operand_count);
    builder.updateU64(resources.static_read_bytes);
    builder.updateU64(resources.static_write_bytes);
    builder.updateU64(resources.static_total_bytes);
    builder.updateU64(resources.estimated_element_ops);
    builder.updateBool(resources.static_bytes_complete);
}

fn updateBufferPlan(
    allocator: std.mem.Allocator,
    builder: *Builder,
    plan: *const bufferization.BufferPlanAnalysis,
    numbering: *Numbering,
) !void {
    builder.updateBytes(bufferization.buffer_plan_analysis_name);
    builder.updateUsize(plan.slots.items.len);
    builder.updateUsize(plan.elisions.items.len);
    builder.updateUsize(plan.input_slot_count);
    builder.updateUsize(plan.output_slot_count);
    builder.updateUsize(plan.temporary_slot_count);
    builder.updateUsize(plan.constant_slot_count);
    builder.updateUsize(plan.dynamic_slot_count);
    builder.updateU64(plan.total_static_bytes);
    for (plan.slots.items) |slot| {
        builder.updateUsize(slot.id);
        updateValue(builder, numbering, slot.value);
        updateOptionalOperation(builder, numbering, slot.producer);
        builder.updateBool(slot.function != null);
        updateRole(builder, slot.role);
        builder.updateU64(@backingInt(slot.dtype));
        builder.updateI64Slice(slot.dims);
        builder.updateOptionalU64(slot.element_count);
        builder.updateOptionalU64Slice(slot.row_major_strides);
        builder.updateOptionalU64(slot.byte_size);
    }
    for (plan.elisions.items) |elision| {
        updateValue(builder, numbering, elision.value);
        numbering.updateSubtreeFingerprint(builder, elision.producer);
        numbering.updateSubtreeFingerprint(builder, elision.root);
        builder.updateUsize(elision.cluster_index);
    }
    try updateBindings(allocator, builder, plan, numbering);
}

const Binding = struct {
    value: u64,
    slot_id: usize,

    fn lessThan(_: void, lhs: Binding, rhs: Binding) bool {
        if (lhs.value != rhs.value) return lhs.value < rhs.value;
        return lhs.slot_id < rhs.slot_id;
    }
};

fn updateBindings(
    allocator: std.mem.Allocator,
    builder: *Builder,
    plan: *const bufferization.BufferPlanAnalysis,
    numbering: *const Numbering,
) !void {
    const bindings = try allocator.alloc(Binding, plan.value_to_slot.count());
    defer allocator.free(bindings);
    var entries = plan.value_to_slot.iterator();
    var count: usize = 0;
    while (entries.next()) |entry| : (count += 1) {
        bindings[count] = .{
            .value = numbering.valueId(entry.key_ptr.*) orelse std.math.maxInt(u64),
            .slot_id = entry.value_ptr.*,
        };
    }
    std.debug.assert(count == bindings.len);
    std.mem.sort(Binding, bindings, {}, Binding.lessThan);
    builder.updateUsize(bindings.len);
    for (bindings) |binding| {
        builder.updateU64(binding.value);
        builder.updateUsize(binding.slot_id);
    }
}

fn updateSpacePlan(
    builder: *Builder,
    plan: *const memory_space.MemorySpacePlanAnalysis,
    numbering: *Numbering,
) void {
    builder.updateBytes(memory_space.memory_space_plan_analysis_name);
    builder.updateUsize(plan.assignments.items.len);
    builder.updateUsize(plan.host_slot_count);
    builder.updateUsize(plan.device_global_slot_count);
    builder.updateUsize(plan.device_constant_slot_count);
    builder.updateUsize(plan.device_shared_slot_count);
    builder.updateUsize(plan.unified_slot_count);
    builder.updateUsize(plan.host_input_transfer_count);
    builder.updateUsize(plan.host_output_transfer_count);
    builder.updateUsize(plan.dynamic_slot_count);
    builder.updateUsize(plan.elided_value_count);
    builder.updateU64(plan.total_static_bytes);
    for (plan.assignments.items) |assignment| {
        builder.updateUsize(assignment.slot_id);
        updateValue(builder, numbering, assignment.value);
        updateOptionalOperation(builder, numbering, assignment.producer);
        updateRole(builder, assignment.role);
        builder.updateEnumTag(assignment.space);
        builder.updateEnumTag(assignment.access);
        builder.updateEnumTag(assignment.transfer);
        builder.updateOptionalU64(assignment.byte_size);
        updateOutputSource(builder, assignment.output_source);
    }
}

fn updateOutputSource(builder: *Builder, source: ?memory_space.OutputSource) void {
    if (source) |value| {
        builder.updateBool(true);
        builder.updateEnumTag(std.meta.activeTag(value));
        switch (value) {
            inline else => |index| builder.updateUsize(index),
        }
    } else {
        builder.updateBool(false);
    }
}

fn updateLayoutPlan(
    builder: *Builder,
    plan: *const layout.LayoutPlanAnalysis,
    numbering: *Numbering,
) void {
    builder.updateBytes(layout.layout_plan_analysis_name);
    builder.updateUsize(plan.assignments.items.len);
    builder.updateUsize(plan.scalar_layout_count);
    builder.updateUsize(plan.row_major_layout_count);
    builder.updateUsize(plan.dynamic_row_major_layout_count);
    builder.updateUsize(plan.host_slot_count);
    builder.updateUsize(plan.device_global_slot_count);
    builder.updateUsize(plan.device_constant_slot_count);
    builder.updateUsize(plan.device_shared_slot_count);
    builder.updateUsize(plan.unified_slot_count);
    builder.updateUsize(plan.dynamic_slot_count);
    builder.updateUsize(plan.elided_value_count);
    builder.updateU64(plan.total_static_bytes);
    for (plan.assignments.items) |assignment| {
        updateLayout(builder, assignment, numbering);
    }
}

fn updateLayout(
    builder: *Builder,
    assignment: layout.LayoutAssignment,
    numbering: *Numbering,
) void {
    builder.updateUsize(assignment.slot_id);
    updateValue(builder, numbering, assignment.value);
    updateOptionalOperation(builder, numbering, assignment.producer);
    updateRole(builder, assignment.role);
    builder.updateU64(@backingInt(assignment.dtype));
    builder.updateEnumTag(assignment.memory_space);
    builder.updateEnumTag(assignment.kind);
    builder.updateUsize(assignment.rank);
    builder.updateI64Slice(assignment.dims);
    builder.updateOptionalU64Slice(assignment.element_strides);
    builder.updateUsizeSlice(assignment.minor_to_major);
    builder.updateOptionalU64(assignment.element_count);
    builder.updateOptionalU64(assignment.byte_size);
    builder.updateU64(assignment.element_size);
    builder.updateU64(assignment.alignment);
    builder.updateBool(assignment.contiguous);
    builder.updateBool(assignment.static_layout);
}

fn updateOutlinePlan(
    builder: *Builder,
    plan: *const outline_model.KernelOutlinePlanAnalysis,
    numbering: *Numbering,
) void {
    builder.updateBytes(outline_model.kernel_outline_plan_analysis_name);
    builder.updateUsize(plan.kernels.items.len);
    builder.updateUsize(plan.total_input_slots);
    builder.updateUsize(plan.total_scheduled_ops);
    for (plan.kernels.items) |outline| {
        builder.updateUsize(outline.id);
        builder.updateBytes(outline.name);
        builder.updateEnumTag(outline.kind);
        builder.updateUsize(outline.work_item_id);
        numbering.updateSubtreeFingerprint(builder, outline.root);
        builder.updateUsizeSlice(outline.input_slot_ids);
        builder.updateUsize(outline.output_slot_id);
        builder.updateU64(outline.element_count);
        builder.updateUsize(outline.op_count);
    }
}

fn updateKernelPlan(
    allocator: std.mem.Allocator,
    builder: *Builder,
    plan: *const kernelization.KernelizationAnalysis,
) !void {
    builder.updateBytes(kernelization.kernelization_analysis_name);
    builder.updateUsize(plan.refusals.items.len);
    for (plan.refusals.items) |refusal| {
        builder.updateUsize(refusal.work_item_id);
        builder.updateEnumTag(refusal.kind);
        builder.updateBool(refusal.operation_name != null);
        if (refusal.operation_name) |name| {
            builder.updateBytes(name.slice());
            builder.updateBool(name.truncated);
        }
        builder.updateBool(refusal.location != null);
        if (refusal.location) |location| {
            const rendered = location.render();
            builder.updateBytes(rendered.slice());
            builder.updateBool(rendered.truncated);
        }
        builder.updateBytes(refusal.message.slice());
        builder.updateBool(refusal.message.truncated);
        builder.updateBool(refusal.excess != null);
        if (refusal.excess) |excess| {
            builder.updateBytes(excess.bound.slice());
            builder.updateBool(excess.bound.truncated);
            builder.updateU64(excess.limit);
            builder.updateU64(excess.in_use);
            builder.updateU64(excess.request);
        }
    }
    builder.updateUsize(plan.kernels.items.len);
    for (plan.kernels.items) |*lowered| {
        builder.updateUsize(lowered.work_item_id);
        builder.updateBytes(lowered.entry_name);
        builder.updateU64(try lowered.program.fingerprint(allocator));
        builder.updateU32(lowered.argument_count);
        builder.updateU64(lowered.body_fingerprint);
        builder.updateU64(@import("root.zig").control.abiFingerprint(
            lowered.control_arguments,
            lowered.control_offsets,
        ));
        builder.updateU64(@import("root.zig").control.storesFingerprint(lowered.control_stores));
        builder.updateU64(@import("root.zig").control.inputsFingerprint(lowered.control_inputs));
        builder.updateU32(lowered.dynamic_shared_memory_bytes);
        builder.updateEnumTag(lowered.schedule.kind);
        builder.updateU32(lowered.schedule.threads.x);
        builder.updateU32(lowered.schedule.threads.y);
        builder.updateU32(lowered.schedule.threads.z);
        if (lowered.launch) |launch| {
            builder.updateBool(true);
            for (launch.grid) |extent| builder.updateU32(extent);
            for (launch.block) |extent| builder.updateU32(extent);
        } else {
            builder.updateBool(false);
        }
        builder.updateOptionalU32(lowered.output_fill_pattern);
        builder.updateOptionalU32(lowered.scratch_fill_pattern);
        builder.updateBool(lowered.pipeline_binding != null);
        if (lowered.pipeline_binding) |binding| {
            builder.updateU64(binding.element_count);
            builder.updateEnumTag(binding.output_access);
            builder.updateUsize(binding.buffers.len);
            for (binding.buffers) |reference| {
                builder.updateEnumTag(std.meta.activeTag(reference));
                switch (reference) {
                    inline else => |index| builder.updateU32(index),
                }
            }
        }
        updateBody(builder, lowered.body);
    }
}

fn updateBody(builder: *Builder, body: kernelization.LoweredKernelBody) void {
    builder.updateEnumTag(std.meta.activeTag(body));
    switch (body) {
        .generic => {},
        inline else => |payload| updateScalars(builder, payload),
    }
}

fn updateScalars(builder: *Builder, value: anytype) void {
    const Value = @TypeOf(value);
    switch (@typeInfo(Value)) {
        .int => builder.updateU64(value),
        .@"struct" => |info| inline for (info.field_names) |name| {
            builder.updateU64(@field(value, name));
        },
        else => @compileError("unsummarized kernel body payload: " ++ @typeName(Value)),
    }
}

fn updateOperations(
    builder: *Builder,
    numbering: *Numbering,
    operations: []const *ir.Operation,
) void {
    builder.updateUsize(operations.len);
    for (operations) |operation| numbering.updateSubtreeFingerprint(builder, operation);
}

fn updateOptionalOperation(
    builder: *Builder,
    numbering: *Numbering,
    operation: ?*ir.Operation,
) void {
    if (operation) |value| {
        builder.updateBool(true);
        numbering.updateSubtreeFingerprint(builder, value);
    } else {
        builder.updateBool(false);
    }
}

fn updateValue(builder: *Builder, numbering: *const Numbering, value: *const ir.Value) void {
    if (numbering.valueId(value)) |id| {
        builder.updateBool(true);
        builder.updateU64(id);
    } else {
        builder.updateBool(false);
        builder.updateU64(std.math.maxInt(u64));
    }
}

fn updateRole(builder: *Builder, role: bufferization.BufferRole) void {
    builder.updateBool(role.input);
    builder.updateBool(role.output);
    builder.updateBool(role.temporary);
    builder.updateBool(role.constant);
}

fn dispatchCoverage() void {
    coverage(fusion.FusionCluster, &.{ "ops", "kind" }, &.{});
    coverage(fusion.FusionPlanAnalysis, &.{
        "clusters", "elided", "fused_op_count", "max_cluster_len",
    }, &.{ "allocator", "settled" });
    coverage(schedule_planning.ScheduleWorkItem, &.{
        "id",    "kind", "root",          "ops",       "output_value",
        "dtype", "rank", "element_count", "resources", "copies",
    }, &.{});
    coverage(schedule_planning.ScheduleResourceEstimate, &.{
        "element_count",              "element_size",           "op_count",
        "external_input_value_count", "external_operand_count", "chain_operand_count",
        "static_read_bytes",          "static_write_bytes",     "static_total_bytes",
        "estimated_element_ops",      "static_bytes_complete",
    }, &.{});
    coverage(schedule_planning.SchedulePlanAnalysis, &.{
        "work_items",             "single_work_count",  "fusion_work_count",
        "kernel_call_work_count", "scheduled_op_count", "total_static_elements",
    }, &.{ "allocator", "root_to_item" });
}

fn memoryCoverage() void {
    coverage(bufferization.BufferRole, &.{ "input", "output", "temporary", "constant" }, &.{});
    coverage(bufferization.BufferSlot, &.{
        "id",    "value", "producer",      "function",          "role",
        "dtype", "dims",  "element_count", "row_major_strides", "byte_size",
    }, &.{});
    coverage(bufferization.FusionElision, &.{
        "value", "producer", "root", "cluster_index",
    }, &.{});
    coverage(bufferization.BufferPlanAnalysis, &.{
        "slots",               "elisions",           "value_to_slot",
        "input_slot_count",    "output_slot_count",  "temporary_slot_count",
        "constant_slot_count", "dynamic_slot_count", "total_static_bytes",
    }, &.{ "allocator", "value_to_elision" });
    coverage(memory_space.MemorySpaceAssignment, &.{
        "slot_id", "value",    "producer",  "role",          "space",
        "access",  "transfer", "byte_size", "output_source",
    }, &.{});
    coverage(memory_space.MemorySpacePlanAnalysis, &.{
        "assignments",                "host_slot_count",            "device_global_slot_count",
        "device_constant_slot_count", "device_shared_slot_count",   "unified_slot_count",
        "host_input_transfer_count",  "host_output_transfer_count", "dynamic_slot_count",
        "elided_value_count",         "total_static_bytes",
    }, &.{ "allocator", "slot_to_assignment" });
    coverage(layout.LayoutAssignment, &.{
        "slot_id",        "value",         "producer",  "role",         "dtype",
        "memory_space",   "kind",          "rank",      "dims",         "element_strides",
        "minor_to_major", "element_count", "byte_size", "element_size", "alignment",
        "contiguous",     "static_layout",
    }, &.{});
    coverage(layout.LayoutPlanAnalysis, &.{
        "assignments",                    "scalar_layout_count",      "row_major_layout_count",
        "dynamic_row_major_layout_count", "host_slot_count",          "device_global_slot_count",
        "device_constant_slot_count",     "device_shared_slot_count", "unified_slot_count",
        "dynamic_slot_count",             "elided_value_count",       "total_static_bytes",
    }, &.{ "allocator", "slot_to_assignment" });
}

fn kernelCoverage() void {
    coverage(outline_model.KernelOutline, &.{
        "id",             "name",           "kind",          "work_item_id", "root",
        "input_slot_ids", "output_slot_id", "element_count", "op_count",
    }, &.{});
    coverage(outline_model.KernelOutlinePlanAnalysis, &.{
        "kernels", "total_input_slots", "total_scheduled_ops",
    }, &.{ "allocator", "work_to_kernel" });
    coverage(kernelization.LoweredKernel, &.{
        "work_item_id",         "entry_name",       "program",
        "argument_count",       "body_fingerprint", "dynamic_shared_memory_bytes",
        "schedule",             "launch",           "output_fill_pattern",
        "scratch_fill_pattern", "pipeline_binding", "body",
        "control_arguments",    "control_offsets",  "control_stores",
        "control_inputs",
    }, &.{});
    coverage(kernelization.GeneratedSchedule, &.{ "kind", "threads" }, &.{});
    coverage(@FieldType(kernelization.GeneratedSchedule, "threads"), &.{ "x", "y", "z" }, &.{});
    const Launch = @typeInfo(@FieldType(kernelization.LoweredKernel, "launch")).optional.child;
    coverage(Launch, &.{ "grid", "block" }, &.{});
    coverage(kernelization.KernelizationAnalysis, &.{ "kernels", "refusals" }, &.{
        "allocator", "context", "context_live", "arithmetic", "budget", "failure", "failure_cause", "decode_refusal", "work_to_kernels",
    });
}

fn coverage(
    comptime Plan: type,
    comptime summarized: []const []const u8,
    comptime administrative: []const []const u8,
) void {
    @setEvalBranchQuota(100_000);
    const names = @typeInfo(Plan).@"struct".field_names;
    if (names.len != summarized.len + administrative.len) {
        @compileError("stale plan summary field list: " ++ @typeName(Plan));
    }
    inline for (names) |name| {
        if (!listed(summarized, name) and !listed(administrative, name)) {
            @compileError("unsummarized plan field: " ++ @typeName(Plan) ++ "." ++ name);
        }
    }
}

fn listed(comptime names: []const []const u8, comptime name: []const u8) bool {
    for (names) |candidate| {
        if (std.mem.eql(u8, candidate, name)) return true;
    }
    return false;
}
