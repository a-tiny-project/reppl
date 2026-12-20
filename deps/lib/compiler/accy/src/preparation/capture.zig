const std = @import("std");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");
const preparation = @import("root.zig");
const records = @import("accy_choir").record;
const codec = records.codec;
const dispatch_record = records.dispatch;
const memory_record = records.memory;

pub fn dispatch(
    allocator: std.mem.Allocator,
    root: *choir.ir.Operation,
    fusion: *const preparation.fusion.FusionPlanAnalysis,
    schedule: *const preparation.schedule.SchedulePlanAnalysis,
    entity_limit: u32,
) ![]u8 {
    comptime {
        codec.coverage(preparation.fusion.FusionCluster, dispatch_record.Cluster, &.{});
        codec.coverage(
            preparation.fusion.FusionPlanAnalysis,
            dispatch_record.Fusion,
            &.{ "allocator", "settled" },
        );
        codec.coverage(preparation.schedule.ScheduleWorkItem, dispatch_record.WorkItem, &.{});
        codec.coverage(preparation.schedule.SchedulePlanAnalysis, dispatch_record.Schedule, &.{
            "allocator", "root_to_item",
        });
    }
    if (schedule.root_to_item.count() != schedule.work_items.items.len) {
        return error.UnencodableProduct;
    }
    for (schedule.work_items.items, 0..) |item, index| {
        if (schedule.root_to_item.get(item.root) != index) return error.UnencodableProduct;
    }
    var control = try @import("accy_choir").record.materialization.read(allocator, root);
    defer control.deinit(allocator);
    var references = try records.reference.Index.init(allocator, root, entity_limit);
    defer references.deinit();
    return codec.encode(allocator, dispatch_record.Record, .dispatch, .{
        .fusion = fusion,
        .schedule = schedule,
        .materialization = control.control,
    }, &references);
}

pub fn memory(
    allocator: std.mem.Allocator,
    root: *choir.ir.Operation,
    buffers: *const preparation.bufferization.BufferPlanAnalysis,
    spaces: *const preparation.memory.MemorySpacePlanAnalysis,
    layouts: *const preparation.layout.LayoutPlanAnalysis,
    entity_limit: u32,
) ![]u8 {
    comptime memoryCoverage();
    if (buffers.value_to_slot.count() < buffers.slots.items.len or
        buffers.value_to_elision.count() != buffers.elisions.items.len or
        spaces.slot_to_assignment.count() != spaces.assignments.items.len or
        layouts.slot_to_assignment.count() != layouts.assignments.items.len)
    {
        return error.UnencodableProduct;
    }
    for (buffers.slots.items, 0..) |slot, index| {
        if (buffers.value_to_slot.get(slot.value) != index) return error.UnencodableProduct;
    }
    for (buffers.elisions.items, 0..) |elision, index| {
        if (buffers.value_to_elision.get(elision.value) != index) return error.UnencodableProduct;
    }
    for (spaces.assignments.items, 0..) |assignment, index| {
        if (spaces.slot_to_assignment.get(assignment.slot_id) != index) {
            return error.UnencodableProduct;
        }
    }
    for (layouts.assignments.items, 0..) |assignment, index| {
        if (layouts.slot_to_assignment.get(assignment.slot_id) != index) {
            return error.UnencodableProduct;
        }
    }
    var references = try records.reference.Index.init(allocator, root, entity_limit);
    defer references.deinit();
    const bindings = try memoryBindings(allocator, buffers, &references);
    defer allocator.free(bindings);
    return codec.encode(allocator, memory_record.Record, .memory, .{
        .buffers = buffers,
        .bindings = bindings,
        .spaces = spaces,
        .layouts = layouts,
    }, &references);
}

fn memoryBindings(
    allocator: std.mem.Allocator,
    buffers: *const preparation.bufferization.BufferPlanAnalysis,
    references: *const records.reference.Index,
) ![]memory_record.Binding {
    const bindings = try allocator.alloc(memory_record.Binding, buffers.value_to_slot.count());
    errdefer allocator.free(bindings);
    var entries = buffers.value_to_slot.iterator();
    var count: usize = 0;
    while (entries.next()) |entry| {
        if (entry.value_ptr.* >= buffers.slots.items.len) return error.UnencodableProduct;
        bindings[count] = .{
            .value = try references.value(entry.key_ptr.*),
            .slot_id = entry.value_ptr.*,
        };
        count += 1;
    }
    std.debug.assert(count == bindings.len);
    std.mem.sort(memory_record.Binding, bindings, {}, memory_record.Binding.lessThan);
    return bindings;
}

fn memoryCoverage() void {
    codec.coverage(preparation.bufferization.BufferSlot, memory_record.Slot, &.{});
    codec.coverage(preparation.bufferization.FusionElision, memory_record.Elision, &.{});
    codec.coverage(preparation.bufferization.BufferPlanAnalysis, memory_record.Buffers, &.{
        "allocator", "value_to_slot", "value_to_elision",
    });
    codec.coverage(preparation.memory.MemorySpaceAssignment, memory_record.Assignment, &.{});
    codec.coverage(preparation.memory.MemorySpacePlanAnalysis, memory_record.Spaces, &.{
        "allocator", "slot_to_assignment",
    });
    codec.coverage(preparation.layout.LayoutAssignment, memory_record.Layout, &.{});
    codec.coverage(preparation.layout.LayoutPlanAnalysis, memory_record.Layouts, &.{
        "allocator", "slot_to_assignment",
    });
}

pub fn kernel(
    allocator: std.mem.Allocator,
    root: *choir.ir.Operation,
    outlines: *const preparation.kernelization.product.KernelOutlinePlanAnalysis,
    generated: *const preparation.kernelization.KernelizationAnalysis,
    comptime configuration: choir.product.operation.Configuration,
) ![]u8 {
    comptime kernelCoverage();
    try requireWorkMap(outlines);
    try requireWorkRuns(generated);
    var programs = try Generated.init(allocator, generated.kernels.items, generated.budget.bodyAllocator(), configuration);
    defer programs.deinit();
    var references = try records.reference.Index.init(
        allocator,
        root,
        configuration.image.entities,
    );
    defer references.deinit();
    return codec.encode(allocator, records.kernel.Record, .kernel, .{
        .outlines = outlines,
        .generated = .{ .kernels = programs.lowered, .refusals = generated.refusals.items },
    }, &references);
}

const Generated = struct {
    allocator: std.mem.Allocator,
    lowered: []records.kernel.Lowered,

    fn init(allocator: std.mem.Allocator, source: []const preparation.kernelization.LoweredKernel, validation_allocator: std.mem.Allocator, comptime configuration: choir.product.operation.Configuration) !Generated {
        comptime kernelCoverage();
        if (source.len > configuration.codec.fields) return error.RecordLimit;
        const lowered = try allocator.alloc(records.kernel.Lowered, source.len);
        errdefer allocator.free(lowered);
        for (source, 0..) |*kernel_value, index| {
            try records.program.validateGrowing(validation_allocator, kernel_value.program.record(), kernel_value.entry_name, kernel_value.program.features, kernel_value.program.subgroup, configuration);
            inline for (@typeInfo(records.kernel.Lowered).@"struct".field_names) |name| {
                @field(lowered[index], name) = if (comptime std.mem.eql(u8, name, "program"))
                    kernel_value.program.record()
                else if (comptime std.mem.eql(u8, name, "features"))
                    kernel_value.program.features
                else if (comptime std.mem.eql(u8, name, "subgroup"))
                    kernel_value.program.subgroup
                else
                    @field(kernel_value, name);
            }
        }
        return .{ .allocator = allocator, .lowered = lowered };
    }

    fn deinit(self: *Generated) void {
        self.allocator.free(self.lowered);
    }
};

pub fn target(
    allocator: std.mem.Allocator,
    root: *choir.ir.Operation,
    schedule: *const preparation.schedule.SchedulePlanAnalysis,
    generated: []const records.kernel.Lowered,
) ![]u8 {
    const profile = preparation.readBackendTargetProfile(root);
    const kernels = try allocator.alloc(records.target.Kernel, generated.len);
    defer allocator.free(kernels);
    var initialized: usize = 0;
    defer for (kernels[0..initialized]) |kernel_value| {
        if (kernel_value.abi) |abi| allocator.free(abi.static_arguments);
    };
    for (generated, kernels) |lowered, *kernel_value| {
        const work = for (schedule.work_items.items) |item| {
            if (item.id == lowered.work_item_id) break item;
        } else return error.UnencodableProduct;
        var stage_work = work;
        if (lowered.pipeline_binding) |binding| stage_work.element_count = binding.element_count;
        kernel_value.* = .{
            .work_dtype = stage_work.dtype,
            .element_count = stage_work.element_count,
            .abi = if (profile) |value|
                try targetAbi(allocator, lowered, stage_work, value)
            else
                null,
        };
        initialized += 1;
    }
    var references = records.reference.Index{ .allocator = allocator, .limit = 0 };
    defer references.deinit();
    const row_schedules = preparation.target.readGeneratedRowPipelineSchedules(root);
    return codec.encode(allocator, records.target.Record, .target, records.target.Record{
        .profile = profile,
        .math_tier = if (profile) |value| value.math_tier else .exact,
        .generated_scan_schedules = preparation.target.readGeneratedScanSchedules(root),
        .generated_row_pipeline_schedules = row_schedules,
        .kernels = kernels,
    }, &references);
}

fn targetAbi(
    allocator: std.mem.Allocator,
    lowered: records.kernel.Lowered,
    work: preparation.schedule.ScheduleWorkItem,
    profile: preparation.BackendTargetProfile,
) !records.target.Abi {
    const format = profile.artifact_format;
    const count = try gpu_abi.argumentCount(format, lowered.argument_count);
    const launch = try gpu_abi.launchGeometry(
        format,
        work.element_count,
        lowered.launchGeometry(),
    );
    return .{
        .argument_count = count,
        .static_arguments = try gpu_abi.staticArguments(
            allocator,
            format,
            work.element_count,
            launch,
        ),
        .launch = launch,
        .compile_options = .{ .cpu_vector_width = choir.backends.gpu.emitOptionsForFormat(format, work.element_count).cpu_vector_width },
    };
}

fn requireWorkMap(
    analysis: *const preparation.kernelization.product.KernelOutlinePlanAnalysis,
) !void {
    if (analysis.work_to_kernel.count() != analysis.kernels.items.len) {
        return error.UnencodableProduct;
    }
    for (analysis.kernels.items, 0..) |item, index| {
        if (analysis.work_to_kernel.get(item.work_item_id) != index) {
            return error.UnencodableProduct;
        }
    }
}

fn requireWorkRuns(analysis: *const preparation.kernelization.KernelizationAnalysis) !void {
    var covered: usize = 0;
    var runs = analysis.work_to_kernels.valueIterator();
    while (runs.next()) |run| covered += run.len;
    if (covered != analysis.kernels.items.len) return error.UnencodableProduct;
    for (analysis.kernels.items, 0..) |item, index| {
        const run = analysis.work_to_kernels.get(item.work_item_id) orelse
            return error.UnencodableProduct;
        if (index < run.start or index - run.start >= run.len) return error.UnencodableProduct;
    }
}

fn kernelCoverage() void {
    const product = preparation.kernelization.product;
    codec.coverage(product.KernelOutline, records.kernel.Outline, &.{});
    codec.coverage(product.KernelOutlinePlanAnalysis, records.kernel.Outlines, &.{
        "allocator", "work_to_kernel",
    });
    codec.coverage(product.LoweredKernel, records.kernel.Lowered, &.{});
    codec.coverage(product.KernelizationAnalysis, records.kernel.Generated, &.{
        "allocator", "context", "context_live", "arithmetic", "budget", "failure", "failure_cause", "decode_refusal", "work_to_kernels",
    });
}
