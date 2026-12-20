const std = @import("std");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const accy_choir = @import("accy_choir");
const kernel_library = @import("../../kernel/library/root.zig");
const dialect_mod = accy_choir.dialect;
const fusion = @import("../fusion/root.zig");
const shape_analysis = @import("../shape/root.zig");
const bufferization = @import("../bufferization/root.zig");
const control_source = @import("../root.zig").control.source;
const recompute_depth = @import("../target.zig").kernel_recompute_depth;

const semantics = accy_choir.semantics;
const ir = choir.ir;
const passes = choir.passes;
const accounting = passes.pass.work;
const reads = fusion.reads;
const witness = @import("../fusion/root.zig").witness;
const requirements = @import("../requirements.zig");

pub const schedule_plan_analysis_name = "accy-choir-schedule-plan";
pub const schedule_planning_pass_name = "accy-choir-plan-schedule";
pub const schedule_planning_pass_description =
    "Plan static Accy Choir tensor work items before kernel outlining";
const schedule_version = 8;

pub const ScheduleWorkKind = accy_choir.record.dispatch.ScheduleWorkKind;

pub const ScheduleResourceEstimate = accy_choir.record.dispatch.ScheduleResourceEstimate;
const Copy = accy_choir.record.dispatch.Copy;

pub const ScheduleWorkItem = struct {
    id: usize,
    kind: ScheduleWorkKind,
    root: *ir.Operation,
    ops: []*ir.Operation,
    output_value: *ir.Value,
    dtype: gpu_abi.DType,
    rank: usize,
    element_count: u64,
    resources: ScheduleResourceEstimate,
    copies: []const Copy = &.{},

    pub fn opCount(self: ScheduleWorkItem) usize {
        return self.ops.len;
    }

    fn deinit(self: *ScheduleWorkItem, allocator: std.mem.Allocator) void {
        allocator.free(self.ops);
        if (self.copies.len != 0) allocator.free(self.copies);
        self.* = undefined;
    }
};

pub const SchedulePlanAnalysis = struct {
    allocator: std.mem.Allocator,
    work_items: std.ArrayListUnmanaged(ScheduleWorkItem),
    root_to_item: std.AutoHashMap(*ir.Operation, usize),
    single_work_count: usize = 0,
    fusion_work_count: usize = 0,
    kernel_call_work_count: usize = 0,
    scheduled_op_count: usize = 0,
    total_static_elements: u64 = 0,

    pub fn init(allocator: std.mem.Allocator) SchedulePlanAnalysis {
        return .{
            .allocator = allocator,
            .work_items = .empty,
            .root_to_item = std.AutoHashMap(*ir.Operation, usize).init(allocator),
        };
    }

    pub fn deinit(self: *SchedulePlanAnalysis) void {
        for (self.work_items.items) |*item| {
            item.deinit(self.allocator);
        }
        self.work_items.deinit(self.allocator);
        self.root_to_item.deinit();
        self.* = undefined;
    }

    fn stackDomain(self: *SchedulePlanAnalysis, root: *ir.Operation) !void {
        const index = self.root_to_item.get(root) orelse return;
        const item = &self.work_items.items[index];
        const rows: u64 = root.getNumOperands();
        if (rows == 0 or item.rank == 0 or item.element_count % rows != 0) return error.InvalidArtifact;
        const domain = item.element_count / rows;
        self.total_static_elements -= item.element_count - domain;
        item.element_count = domain;
        item.rank -= 1;
    }

    pub fn workItemCount(self: SchedulePlanAnalysis) usize {
        return self.work_items.items.len;
    }

    pub fn getWorkForRoot(
        self: *const SchedulePlanAnalysis,
        root: *ir.Operation,
    ) ?*const ScheduleWorkItem {
        const index = self.root_to_item.get(root) orelse return null;
        return &self.work_items.items[index];
    }

    fn addWorkItem(
        self: *SchedulePlanAnalysis,
        kind: ScheduleWorkKind,
        root: *ir.Operation,
        ops: []const *ir.Operation,
        output_value: *ir.Value,
        info: shape_analysis.TensorInfo,
        shapes: *const shape_analysis.ShapeLayoutAnalysis,
    ) !void {
        if (ops.len == 0) return;
        if (self.root_to_item.contains(root)) return;
        const element_count = info.element_count orelse return;
        const total_elements = try accounting.add(self.total_static_elements, element_count);

        const owned_ops = try self.allocator.alloc(*ir.Operation, ops.len);
        errdefer self.allocator.free(owned_ops);
        @memcpy(owned_ops, ops);

        const id = self.work_items.items.len;
        const resources = try resourceEstimateForWork(
            self.allocator,
            ops,
            info,
            shapes,
        );
        try self.root_to_item.put(root, id);
        errdefer _ = self.root_to_item.remove(root);
        try self.work_items.append(self.allocator, .{
            .id = id,
            .kind = kind,
            .root = root,
            .ops = owned_ops,
            .output_value = output_value,
            .dtype = info.dtype,
            .rank = info.rank(),
            .element_count = element_count,
            .resources = resources,
        });

        switch (kind) {
            .elementwise_single => self.single_work_count += 1,
            .elementwise_fusion => self.fusion_work_count += 1,
            .shape => self.single_work_count += 1,
            .dot_general => self.single_work_count += 1,
            .reduction => self.single_work_count += 1,
            .kernel_call => self.kernel_call_work_count += 1,
            .row_pipeline => self.fusion_work_count += 1,
            .iterate => self.single_work_count += 1,
            .flash_attention => self.fusion_work_count += 1,
            .scan, .control_store => self.single_work_count += 1,
        }
        self.scheduled_op_count += ops.len;
        self.total_static_elements = total_elements;
    }
};

const ScheduleWork = struct {
    input: accounting.Census,
    catalog: u64,
    control: bool,

    fn inspect(op: *ir.Operation) !ScheduleWork {
        var calls: u64 = 0;
        _ = try op.walk(.{ .order = .pre_order }, &calls, countCatalogCalls);
        return .{
            .input = try accounting.Census.inspect(op),
            .catalog = if (calls == 0) 0 else try accounting.multiply(calls, try catalogUnits()),
            .control = try control_source.containsControlled(op),
        };
    }

    fn countCatalogCalls(count: *u64, op: *ir.Operation) !ir.Operation.WalkResult {
        if (isKernelCallOp(op)) count.* = try accounting.add(count.*, 1);
        return .advance;
    }

    fn catalogUnits() !u64 {
        var units: u64 = 1;
        for (kernel_library.catalog.descriptors) |descriptor| {
            units = try accounting.add(
                units,
                try accounting.add(1, descriptor.metadata.target.len),
            );
            const specialization = descriptor.metadata.specialization;
            for (specialization.outputs) |shape| {
                units = try accounting.add(units, try accounting.add(1, shape.axes.len));
            }
            var reuses: u64 = 1;
            for (specialization.reduction_reuse) |reuse| {
                reuses = try accounting.add(
                    reuses,
                    try accounting.add(reuse.reduction.len, reuse.shape.axes.len),
                );
            }
            for (specialization.reductions) |reduction| {
                const own = try accounting.add(reduction.name.len, reduction.shape.axes.len);
                units = try accounting.add(
                    units,
                    try accounting.add(try accounting.add(1, own), reuses),
                );
            }
        }
        return units;
    }

    fn storage(self: ScheduleWork) !u64 {
        const count = self.input.operations;
        const pairs = try accounting.multiply(count, count);
        const external = try accounting.add(self.input.values, self.input.operands);
        var bytes: u64 = @sizeOf(SchedulePlanAnalysis) + @alignOf(SchedulePlanAnalysis);
        bytes = try accounting.add(bytes, try accounting.arrayListGrowth(ScheduleWorkItem, count));
        const indexes = try accounting.hashMapGrowth(*ir.Operation, usize, count);
        bytes = try accounting.add(bytes, try accounting.multiply(2, indexes));
        bytes = try accounting.add(bytes, try accounting.hashMapGrowth(*ir.Operation, void, count));
        bytes = try accounting.add(bytes, try self.orderingStorage());
        const unique = try accounting.hashMapGrowth(*ir.Value, void, external);
        bytes = try accounting.add(bytes, try accounting.multiply(count, unique));
        bytes = try accounting.add(bytes, try accounting.multiply(pairs, @sizeOf(*ir.Operation)));
        bytes = try accounting.add(bytes, try accounting.multiply(count, @alignOf(*ir.Operation)));
        const sort_element = @sizeOf(usize) + 2 * @sizeOf(ScheduleWorkItem) + @sizeOf(bool);
        bytes = try accounting.add(bytes, try accounting.multiply(count, sort_element));
        bytes = try accounting.add(bytes, 4 * @alignOf(ScheduleWorkItem));
        bytes = try accounting.add(
            bytes,
            try accounting.arrayListGrowth(ScheduleDependency, pairs),
        );
        if (self.control) {
            bytes = try accounting.add(bytes, try control_source.storageBound(self.input));
            bytes = try accounting.add(bytes, try accounting.hashMapGrowth(
                *ir.Operation,
                std.ArrayListUnmanaged(Copy),
                count,
            ));
            bytes = try accounting.add(
                bytes,
                try accounting.multiply(2, try accounting.arrayListGrowth(Copy, external)),
            );
        }
        if (bytes > std.math.maxInt(usize)) return error.WorkOverflow;
        return bytes;
    }

    fn orderingStorage(self: ScheduleWork) !u64 {
        const count = self.input.operations;
        const values = self.input.values;
        var bytes = try accounting.hashMapGrowth(usize, usize, values);
        bytes = try accounting.add(bytes, try accounting.hashMapGrowth(*ir.Value, void, values));
        bytes = try accounting.add(bytes, try accounting.hashMapGrowth(*ir.Value, void, values));
        bytes = try accounting.add(bytes, try accounting.hashMapGrowth(*ir.Operation, void, count));
        bytes = try accounting.add(bytes, try accounting.hashMapGrowth(usize, void, values));
        bytes = try accounting.add(
            bytes,
            try accounting.hashMapGrowth(*ir.Value, reads.Mark, values),
        );
        bytes = try accounting.add(bytes, try witness.storageBound(self.input));
        return accounting.add(bytes, try accounting.arrayListGrowth(usize, values));
    }

    fn bounds(self: ScheduleWork) !accounting.Bounds {
        const count = self.input.operations;
        const pairs = try accounting.multiply(count, count);
        const storage_bytes = try self.storage();
        const bytes = try accounting.add(self.input.input_bytes, self.catalog);
        const units = try accounting.add(try accounting.add(self.input.atoms, bytes), 1);
        const entries = try accounting.add(
            count,
            try accounting.add(self.input.values, self.input.operands),
        );
        const probes = try accounting.hashMapCapacity(entries);
        const inner = try accounting.add(
            try accounting.add(pairs, count),
            try accounting.add(probes, units),
        );
        const visits = try accounting.multiply(
            try accounting.multiply(units, try accounting.add(count, 1)),
            inner,
        );
        return .{
            .work = .{
                .input_bytes = bytes,
                .structural_visits = try accounting.multiply(64, visits),
                .analysis_computations = 1,
                .allocation_capacity = storage_bytes,
            },
            .workspace = storage_bytes,
            .retained_storage = storage_bytes,
        };
    }
};

fn scheduleAnalysisWork(input: accounting.Input) !accounting.Bounds {
    return (try ScheduleWork.inspect(input.operation)).bounds();
}

fn schedulePassWork(_: accounting.Input) !accounting.Bounds {
    return .{ .work = .{ .structural_visits = 1 } };
}

pub const schedule_plan_analysis_descriptor = passes.AnalysisDescriptor{
    .id = passes.analysisId(schedule_plan_analysis_name),
    .name = schedule_plan_analysis_name,
    .work_contract = .{
        .identity = .{ .name = schedule_plan_analysis_name, .version = schedule_version },
        .estimate = scheduleAnalysisWork,
    },
};

pub fn getSchedulePlanAnalysis(
    pass_ctx: *passes.PassContext,
    op: *ir.Operation,
) !*SchedulePlanAnalysis {
    const ptr = try pass_ctx.getAnalysis(
        op,
        &schedule_plan_analysis_descriptor,
        computeSchedulePlanAnalysis,
        cleanupSchedulePlanAnalysis,
    );
    return @ptrCast(@alignCast(ptr));
}

pub fn schedulePlanningPass() passes.Pass {
    return .{
        .name = .of(schedule_planning_pass_name),
        .description = schedule_planning_pass_description,
        .run_fn = runSchedulePlanningPass,
        .work_contract = .{
            .identity = .{ .name = schedule_planning_pass_name, .version = schedule_version },
            .estimate = schedulePassWork,
        },
    };
}

fn runSchedulePlanningPass(pass_ctx: *passes.PassContext) passes.PassResult {
    _ = getSchedulePlanAnalysis(pass_ctx, pass_ctx.op) catch |err|
        return pass_ctx.fail(err, null, "planning the schedule");
    pass_ctx.preserveAllAnalyses();
    return .success;
}

fn computeSchedulePlanAnalysis(
    pass_ctx: *passes.PassContext,
    op: *ir.Operation,
) anyerror!*anyopaque {
    const shapes = try shape_analysis.getShapeLayoutAnalysis(pass_ctx, op);
    const fusion_plan = try fusion.getFusionPlanAnalysis(pass_ctx, op);

    const analysis = try pass_ctx.allocator.create(SchedulePlanAnalysis);
    analysis.* = SchedulePlanAnalysis.init(pass_ctx.allocator);
    errdefer {
        analysis.deinit();
        pass_ctx.allocator.destroy(analysis);
    }

    var claimed = std.AutoHashMap(*ir.Operation, void).init(pass_ctx.allocator);
    defer claimed.deinit();

    try addFusionWorkItems(fusion_plan, shapes, analysis, &claimed);
    try addStandaloneWorkItems(op, shapes, analysis, &claimed);
    try addBroadcastWorkItems(op, shapes, analysis, &claimed);
    const buffers = if (try control_source.containsControlled(op))
        try bufferization.getBufferPlanAnalysis(pass_ctx, op)
    else
        null;
    if (buffers) |plan| try addControlStoreWorkItems(op, shapes, plan, analysis);
    try orderWorkItemsByDependencies(
        pass_ctx.allocator,
        analysis,
        op,
        shapes,
        fusion_plan,
        buffers,
        try requirements.getIfRequired(pass_ctx, op),
    );

    return @ptrCast(analysis);
}

const ControlStoreGroups = std.AutoHashMap(*ir.Operation, std.ArrayListUnmanaged(Copy));

const ControlStoreWalk = struct {
    groups: *ControlStoreGroups,
    analysis: *SchedulePlanAnalysis,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    buffers: *const bufferization.BufferPlanAnalysis,
    fn visit(self: *@This(), op: *ir.Operation) !ir.WalkResult {
        const copies = self.groups.getPtr(op) orelse return .advance;
        const first = copies.items[0];
        var info = self.shapes.get(self.buffers.slots.items[first.input_slot].value).?;
        var elements: u64 = 0;
        for (copies.items) |copy| elements = @max(elements, copy.elements);
        info.element_count = elements;
        try self.analysis.addWorkItem(
            .control_store,
            op,
            &.{op},
            self.buffers.slots.items[first.output_slot].value,
            info,
            self.shapes,
        );
        const work = &self.analysis.work_items.items[self.analysis.work_items.items.len - 1];
        work.copies = try copies.toOwnedSlice(self.analysis.allocator);
        work.resources = .{
            .element_count = elements,
            .element_size = first.dtype.sizeOf(),
            .op_count = 1,
            .external_operand_count = work.copies.len,
        };
        for (work.copies, 0..) |copy, index| {
            const bytes = try accounting.multiply(copy.elements, copy.dtype.sizeOf());
            work.resources.static_read_bytes = try accounting.add(
                work.resources.static_read_bytes,
                bytes,
            );
            work.resources.static_write_bytes = try accounting.add(
                work.resources.static_write_bytes,
                bytes,
            );
            work.resources.estimated_element_ops = try accounting.add(
                work.resources.estimated_element_ops,
                copy.elements,
            );
            var duplicate = false;
            for (work.copies[0..index]) |previous| {
                if (previous.input_slot == copy.input_slot) duplicate = true;
            }
            if (!duplicate) work.resources.external_input_value_count += 1;
        }
        work.resources.static_total_bytes = try accounting.add(
            work.resources.static_read_bytes,
            work.resources.static_write_bytes,
        );
        return .advance;
    }
};

fn addControlStoreWorkItems(
    root: *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    buffers: *const bufferization.BufferPlanAnalysis,
    analysis: *SchedulePlanAnalysis,
) !void {
    const allocator = analysis.allocator;
    var source = try control_source.build(allocator, root, buffers, &.{});
    defer source.deinit();
    var groups = ControlStoreGroups.init(allocator);
    defer {
        var lists = groups.valueIterator();
        while (lists.next()) |list| list.deinit(allocator);
        groups.deinit();
    }
    for (source.row_stores, 0..) |store, store_index| {
        const original = store.materialization.?;
        if (original.destination.footprint_bytes == 0) continue;
        var has_writer = false;
        for (analysis.work_items.items) |work| {
            if (buffers.getSlot(work.output_value)) |slot| {
                if (!store.fusesWith(slot.id)) continue;
                has_writer = true;
                break;
            }
        }
        if (has_writer) continue;
        const owner = try control_source.frameOperation(root, store.frame);
        const block = (dialect_mod.AccyDialect.IterateOp{ .op = owner }).bodyBlock().?;
        const yield: *ir.Operation = @ptrCast(@alignCast(block.operations.tail.?));
        const entry = try groups.getOrPut(yield);
        if (!entry.found_existing) entry.value_ptr.* = .empty;
        const input = &buffers.slots.items[original.value];
        const output = switch (original.destination.source) {
            .value => |slot| slot,
            else => return error.InvalidControlStore,
        };
        try entry.value_ptr.append(allocator, .{
            .store = std.math.cast(u32, store_index) orelse return error.WorkOverflow,
            .input_slot = original.value,
            .output_slot = output,
            .elements = original.destination.logical_elements,
            .dtype = input.dtype,
        });
    }
    var state = ControlStoreWalk{
        .groups = &groups,
        .analysis = analysis,
        .shapes = shapes,
        .buffers = buffers,
    };
    _ = try root.walk(.{ .order = .pre_order }, &state, @TypeOf(state).visit);
}

fn cleanupSchedulePlanAnalysis(ptr: *anyopaque, allocator: std.mem.Allocator) void {
    const analysis: *SchedulePlanAnalysis = @ptrCast(@alignCast(ptr));
    analysis.deinit();
    allocator.destroy(analysis);
}

fn addFusionWorkItems(
    fusion_plan: *const fusion.FusionPlanAnalysis,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    analysis: *SchedulePlanAnalysis,
    claimed: *std.AutoHashMap(*ir.Operation, void),
) !void {
    for (fusion_plan.clusters.items) |cluster| {
        const root = cluster.root() orelse continue;
        const info = staticResultInfo(root, shapes) orelse continue;
        const result = root.getResult(0) orelse continue;

        try analysis.addWorkItem(
            switch (cluster.kind) {
                .elementwise => .elementwise_fusion,
                .dot_epilogue => .dot_general,
                .reduction_input => .reduction,
                .row_pipeline => .row_pipeline,
                .flash_attention => .flash_attention,
            },
            root,
            cluster.ops,
            result,
            info,
            shapes,
        );
        if (fusion.isStackOp(root)) try analysis.stackDomain(root);

        for (cluster.ops) |op| {
            try claimed.put(op, {});
        }
    }

    for (fusion_plan.elided.items) |op| {
        try claimed.put(op, {});
    }
}

fn addStandaloneWorkItems(
    op: *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    analysis: *SchedulePlanAnalysis,
    claimed: *std.AutoHashMap(*ir.Operation, void),
) !void {
    if (fusion.isStackOp(op) and !claimed.contains(op)) {
        if (staticResultInfo(op, shapes)) |info| {
            if (op.getResult(0)) |result| {
                try analysis.addWorkItem(
                    .elementwise_fusion,
                    op,
                    &.{op},
                    result,
                    info,
                    shapes,
                );
                try analysis.stackDomain(op);
                try claimed.put(op, {});
            }
        }
    }

    if (fusion.isFusableElementwiseOp(op) and !claimed.contains(op)) {
        if (staticResultInfo(op, shapes)) |info| {
            if (op.getResult(0)) |result| {
                try analysis.addWorkItem(
                    .elementwise_single,
                    op,
                    &.{op},
                    result,
                    info,
                    shapes,
                );
                try claimed.put(op, {});
            }
        }
    }

    if (isDotGeneralOp(op) and !claimed.contains(op)) {
        if (staticResultInfo(op, shapes)) |info| {
            if (op.getResult(0)) |result| {
                try analysis.addWorkItem(
                    .dot_general,
                    op,
                    &.{op},
                    result,
                    info,
                    shapes,
                );
                try claimed.put(op, {});
            }
        }
    }

    if (isShapeKernelOp(op) and !claimed.contains(op)) {
        if (staticResultInfo(op, shapes)) |info| {
            if (op.getResult(0)) |result| {
                try analysis.addWorkItem(
                    .shape,
                    op,
                    &.{op},
                    result,
                    info,
                    shapes,
                );
                try claimed.put(op, {});
            }
        }
    }

    if (isReduceOp(op) and !claimed.contains(op)) {
        if (staticResultInfo(op, shapes)) |info| {
            if (op.getResult(0)) |result| {
                try analysis.addWorkItem(
                    .reduction,
                    op,
                    &.{op},
                    result,
                    info,
                    shapes,
                );
                try claimed.put(op, {});
            }
        }
    }

    if (isCumsumOp(op) and !claimed.contains(op)) {
        if (staticResultInfo(op, shapes)) |info| {
            if (op.getResult(0)) |result| {
                try analysis.addWorkItem(
                    .scan,
                    op,
                    &.{op},
                    result,
                    info,
                    shapes,
                );
                try claimed.put(op, {});
            }
        }
    }

    if (isIterateOp(op) and fusion.regionsAreOpaque(op) and !claimed.contains(op)) {
        if (iterateDomainInfo(op, shapes)) |info| {
            if (iterateOutputResult(op)) |result| {
                try analysis.addWorkItem(
                    .iterate,
                    op,
                    &.{op},
                    result,
                    info,
                    shapes,
                );
                try claimed.put(op, {});
            }
        }
    }

    if (isKernelCallOp(op) and !claimed.contains(op)) {
        if (op.getNumResults() == 1) {
            if (staticResultInfo(op, shapes)) |info| {
                if (op.getResult(0)) |result| {
                    try analysis.addWorkItem(
                        .kernel_call,
                        op,
                        &.{op},
                        result,
                        info,
                        shapes,
                    );
                    try claimed.put(op, {});
                }
            }
        }
    }

    if (fusion.regionsAreOpaque(op)) return;

    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |current_op| {
                try addStandaloneWorkItems(
                    current_op,
                    shapes,
                    analysis,
                    claimed,
                );
                current = current_op.next_op;
            }
        }
    }
}

fn isDotGeneralOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.DotGeneralOp.operation_name);
}

fn isReduceOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ReduceOp.operation_name);
}

fn iterateOutputResult(op: *ir.Operation) ?*ir.Value {
    var result_index: usize = 0;
    while (op.getResult(result_index)) |result| : (result_index += 1) {
        if (result.first_use != null) return result;
    }
    return op.getResult(0);
}

fn isCumsumOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.CumsumOp.operation_name);
}

fn isIterateOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.IterateOp.operation_name);
}

fn isKernelCallOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.KernelCallOp.operation_name);
}

fn isShapeKernelOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.IotaOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ReshapeOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.TransposeOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.SliceOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.PadOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ConcatenateOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.GatherOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ScatterOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ScatterAddOp.operation_name);
}

fn addBroadcastWorkItems(
    op: *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    analysis: *SchedulePlanAnalysis,
    claimed: *std.AutoHashMap(*ir.Operation, void),
) !void {
    const initial_work_count = analysis.workItemCount();
    for (0..initial_work_count) |index| {
        const work = analysis.work_items.items[index];
        for (work.ops) |member| {
            for (member.getOperandValues()) |operand| {
                const input = kernelInputValueForOperand(work, operand);
                try materializeBroadcast(input, shapes, analysis, claimed);
            }
            if (fusion.regionsAreOpaque(member)) {
                var captures: RegionCaptures = .{
                    .owner = member,
                    .shapes = shapes,
                    .analysis = analysis,
                    .claimed = claimed,
                };
                _ = try member.walk(.{ .order = .pre_order }, &captures, RegionCaptures.visit);
            }
        }
    }
    var state = ReturnedBroadcastState{
        .shapes = shapes,
        .analysis = analysis,
        .claimed = claimed,
    };
    _ = try op.walk(.{ .order = .pre_order }, &state, ReturnedBroadcastState.visit);
}

const RegionCaptures = struct {
    owner: *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    analysis: *SchedulePlanAnalysis,
    claimed: *std.AutoHashMap(*ir.Operation, void),

    fn visit(self: *RegionCaptures, op: *ir.Operation) !ir.WalkResult {
        for (op.getOperandValues()) |operand| {
            const raw = operand.getDefiningOp() orelse continue;
            const defining: *ir.Operation = @ptrCast(@alignCast(raw));
            if (defining.getBlock() == self.owner.getBlock()) {
                try materializeBroadcast(operand, self.shapes, self.analysis, self.claimed);
            }
        }
        return .advance;
    }
};

const ReturnedBroadcastState = struct {
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    analysis: *SchedulePlanAnalysis,
    claimed: *std.AutoHashMap(*ir.Operation, void),

    fn visit(self: *ReturnedBroadcastState, op: *ir.Operation) !ir.WalkResult {
        if (fusion.regionsAreOpaque(op)) return .skip;
        if (std.mem.eql(u8, op.name.name, "func.return") or
            std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ReturnOp.operation_name) or
            control_source.isControlled(op) or
            (std.mem.eql(
                u8,
                op.name.name,
                dialect_mod.AccyDialect.IterateYieldOp.operation_name,
            ) and
                control_source.isControlled(op.getParentOp().?)))
        {
            for (op.getOperandValues()) |result| {
                try materializeBroadcast(result, self.shapes, self.analysis, self.claimed);
            }
        }
        return .advance;
    }
};

fn materializeBroadcast(
    value: *ir.Value,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    analysis: *SchedulePlanAnalysis,
    claimed: *std.AutoHashMap(*ir.Operation, void),
) !void {
    var current = value;
    while (current.getDefiningOp()) |defining| {
        const op: *ir.Operation = @ptrCast(@alignCast(defining));
        const broadcast_name = dialect_mod.AccyDialect.BroadcastInDimOp.operation_name;
        if (!std.mem.eql(u8, op.name.name, broadcast_name)) {
            return;
        }
        if (claimed.contains(op)) return;
        const info = staticResultInfo(op, shapes) orelse return;
        try analysis.addWorkItem(.shape, op, &.{op}, current, info, shapes);
        try claimed.put(op, {});
        current = op.getOperand(0) orelse return error.InvalidBroadcast;
    }
}

fn staticResultInfo(
    op: *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
) ?shape_analysis.TensorInfo {
    const result = op.getResult(0) orelse return null;
    const info = shapes.get(result) orelse return null;
    if (!info.hasStaticLayout()) return null;
    return info;
}

fn iterateDomainInfo(
    op: *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
) ?shape_analysis.TensorInfo {
    const iterate = dialect_mod.AccyDialect.IterateOp{ .op = op };
    var widest: ?shape_analysis.TensorInfo = null;
    for (0..iterate.carryCount()) |carry_index| {
        const result = op.getResult(carry_index) orelse return null;
        const info = shapes.get(result) orelse return null;
        if (!info.hasStaticLayout()) return null;
        if (widest) |existing| {
            if (info.element_count.? <= existing.element_count.?) continue;
        }
        widest = info;
    }
    return widest;
}

fn resourceEstimateForWork(
    allocator: std.mem.Allocator,
    ops: []const *ir.Operation,
    info: shape_analysis.TensorInfo,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
) !ScheduleResourceEstimate {
    const element_count = info.element_count orelse return error.UnsupportedOperation;
    const resource_element_count = reductionInputElementCount(ops, shapes) orelse element_count;
    const element_size: u64 = @intCast(info.dtype.sizeOf());
    var resources = ScheduleResourceEstimate{
        .element_count = resource_element_count,
        .element_size = element_size,
        .op_count = ops.len,
        .estimated_element_ops = estimatedElementOpsForWork(ops, element_count, shapes),
    };

    var unique_external_values = std.AutoHashMap(*ir.Value, void).init(allocator);
    defer unique_external_values.deinit();

    if (tensorByteSize(info)) |bytes| {
        resources.static_write_bytes = saturatedAdd(resources.static_write_bytes, bytes);
    } else {
        resources.static_bytes_complete = false;
    }

    for (ops) |op| {
        for (op.getOperandValues(), 0..) |operand, operand_index| {
            if (isConstantReduceInitOperand(op, operand, operand_index)) continue;
            if (valueProducedByWork(operand, ops)) {
                resources.chain_operand_count += 1;
                continue;
            }
            resources.external_operand_count += 1;
            try putUniqueExternalValue(&unique_external_values, operand, &resources);
            if (!operandReads(op, operand_index)) continue;
            const operand_info = shapes.get(operand) orelse {
                resources.static_bytes_complete = false;
                continue;
            };
            if (tensorByteSize(operand_info)) |bytes| {
                resources.static_read_bytes = saturatedAdd(resources.static_read_bytes, bytes);
            } else {
                resources.static_bytes_complete = false;
            }
        }
    }

    resources.static_total_bytes = saturatedAdd(
        resources.static_read_bytes,
        resources.static_write_bytes,
    );
    return resources;
}

fn operandReads(op: *ir.Operation, operand_index: usize) bool {
    if (!isKernelCallOp(op)) return true;
    const attr = op.getAttr("operand_effects") orelse return true;
    if (!std.mem.eql(
        u8,
        attr.abstract.name,
        dialect_mod.AccyDialect.KernelCallOp.operand_effects_attr_name,
    )) return true;
    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse return true;
    if (operand_index >= dialect_attr.payload.len) return true;
    const effect = semantics.KernelOperandEffect.fromByte(
        dialect_attr.payload[operand_index],
    ) orelse return true;
    return switch (effect) {
        .read, .read_write, .unknown => true,
        .none, .write => false,
    };
}

fn isReduceInitOperand(op: *ir.Operation, operand_index: usize) bool {
    return isReduceOp(op) and operand_index == 1;
}

fn isConstantReduceInitOperand(
    op: *ir.Operation,
    operand: *ir.Value,
    operand_index: usize,
) bool {
    if (!isReduceInitOperand(op, operand_index)) return false;
    const def_any = operand.getDefiningOp() orelse return false;
    const def_op: *ir.Operation = @ptrCast(@alignCast(def_any));
    return std.mem.eql(u8, def_op.name.name, dialect_mod.AccyDialect.ConstantOp.operation_name);
}

fn estimatedElementOpsForWork(
    ops: []const *ir.Operation,
    fallback_element_count: u64,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
) u64 {
    if (ops.len == 1 and isDotGeneralOp(ops[0])) {
        return dotGeneralElementOps(ops[0], shapes) orelse fallback_element_count;
    }
    if (ops.len == 1 and isReduceOp(ops[0])) {
        return reductionInputElementCount(ops, shapes) orelse fallback_element_count;
    }
    if (ops.len == 1 and isKernelCallOp(ops[0])) {
        return kernelCallElementOps(ops[0]) orelse fallback_element_count;
    }
    return saturatedMul(fallback_element_count, @intCast(ops.len));
}

fn kernelCallElementOps(op: *ir.Operation) ?u64 {
    const descriptor = kernelCallLibraryDescriptor(op) orelse return null;
    return descriptor.metadata.specialization.estimatedElementOps();
}

fn kernelCallLibraryDescriptor(op: *ir.Operation) ?kernel_library.CatalogDescriptor {
    const target = kernelCallTarget(op) orelse return null;
    const version = kernelCallVersion(op) orelse return null;
    return kernel_library.findEntry(target, version);
}

fn kernelCallTarget(op: *ir.Operation) ?[]const u8 {
    const attr = op.getAttr("target") orelse return null;
    if (!std.mem.eql(
        u8,
        attr.abstract.name,
        dialect_mod.AccyDialect.KernelCallOp.target_attr_name,
    )) return null;
    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse return null;
    return dialect_attr.payload;
}

fn kernelCallVersion(op: *ir.Operation) ?u32 {
    const attr = op.getAttrAs(ir.Attribute.IntegerAttr, "version") orelse return null;
    const value = attr.getValue();
    if (value < 0 or value > std.math.maxInt(u32)) return null;
    return @intCast(value);
}

fn reductionInputElementCount(
    ops: []const *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
) ?u64 {
    if (ops.len != 1 or !isReduceOp(ops[0])) return null;
    const operands = ops[0].getOperandValues();
    if (operands.len < 1) return null;
    const input_info = shapes.get(operands[0]) orelse return null;
    return input_info.element_count;
}

fn dotGeneralElementOps(
    op: *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
) ?u64 {
    if (op.getNumOperands() != 2) return null;
    const operands = op.getOperandValues();
    if (operands.len != 2) return null;
    const lhs = shapes.get(operands[0]) orelse return null;
    const rhs = shapes.get(operands[1]) orelse return null;
    const output = op.getResult(0) orelse return null;
    const output_info = shapes.get(output) orelse return null;
    if (lhs.dims.len != 2 or rhs.dims.len != 2 or output_info.dims.len != 2) return null;
    if (lhs.dims[0] < 0 or
        lhs.dims[1] < 0 or
        rhs.dims[0] < 0 or
        rhs.dims[1] < 0 or
        output_info.dims[0] < 0 or
        output_info.dims[1] < 0)
    {
        return null;
    }
    const m: u64 = @intCast(lhs.dims[0]);
    const k: u64 = @intCast(lhs.dims[1]);
    const n: u64 = @intCast(rhs.dims[1]);
    return saturatedMul(saturatedMul(saturatedMul(m, n), k), 2);
}

fn valueProducedByWork(
    value: *ir.Value,
    ops: []const *ir.Operation,
) bool {
    const def_any = value.getDefiningOp() orelse return false;
    const def_op: *ir.Operation = @ptrCast(@alignCast(def_any));
    for (ops) |op| {
        if (op == def_op) return true;
    }
    return false;
}

fn tensorByteSize(info: shape_analysis.TensorInfo) ?u64 {
    const element_count = info.element_count orelse return null;
    const element_size: u64 = @intCast(info.dtype.sizeOf());
    return std.math.mul(u64, element_count, element_size) catch null;
}

fn putUniqueExternalValue(
    unique_external_values: *std.AutoHashMap(*ir.Value, void),
    value: *ir.Value,
    resources: *ScheduleResourceEstimate,
) !void {
    if (unique_external_values.contains(value)) return;
    try unique_external_values.put(value, {});
    resources.external_input_value_count += 1;
}

fn saturatedAdd(lhs: u64, rhs: u64) u64 {
    return std.math.add(u64, lhs, rhs) catch std.math.maxInt(u64);
}

fn saturatedMul(lhs: u64, rhs: u64) u64 {
    return std.math.mul(u64, lhs, rhs) catch std.math.maxInt(u64);
}

const ScheduleDependency = struct {
    from: usize,
    to: usize,
};

fn orderWorkItemsByDependencies(
    allocator: std.mem.Allocator,
    analysis: *SchedulePlanAnalysis,
    root: *ir.Operation,
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    fusion_plan: *const fusion.FusionPlanAnalysis,
    buffers: ?*const bufferization.BufferPlanAnalysis,
    proofs: ?*const requirements.Analysis,
) !void {
    const work_items = analysis.work_items.items;
    if (work_items.len < 2) return;

    var writers = std.AutoHashMap(usize, usize).init(allocator);
    defer writers.deinit();
    try collectScheduleWriters(&writers, work_items, buffers);

    var elided = std.AutoHashMap(*ir.Value, void).init(allocator);
    defer elided.deinit();
    var elisions = fusion_plan.elisions();
    while (elisions.next()) |elision| {
        try elided.put(elision.producer.getResult(0) orelse continue, {});
    }
    var returned = std.AutoHashMap(*ir.Value, void).init(allocator);
    defer returned.deinit();
    try collectReturnedValues(root, &returned);
    const oracle = SlotOracle{ .shapes = shapes, .elided = &elided, .returned = &returned };

    var members = std.AutoHashMap(*ir.Operation, void).init(allocator);
    defer members.deinit();
    var seen = std.AutoHashMap(usize, void).init(allocator);
    defer seen.deinit();
    var memo = reads.Memo.init(allocator);
    defer memo.deinit();
    var required = witness.Values.init(allocator);
    defer required.deinit();
    var witness_scratch = witness.Scratch.init(allocator);
    defer witness_scratch.deinit(allocator);
    var stack: [recompute_depth + 1]reads.Frame = undefined;
    var inputs: std.ArrayListUnmanaged(usize) = .empty;
    defer inputs.deinit(allocator);

    const indegree = try allocator.alloc(usize, work_items.len);
    defer allocator.free(indegree);
    @memset(indegree, 0);

    var edges: std.ArrayListUnmanaged(ScheduleDependency) = .empty;
    defer edges.deinit(allocator);

    for (work_items, 0..) |work, consumer_index| {
        inputs.clearRetainingCapacity();
        if (work.kind == .control_store) {
            for (work.copies) |copy| {
                try inputs.append(
                    allocator,
                    @intFromPtr(buffers.?.slots.items[copy.input_slot].value),
                );
            }
        } else try reads.collect(allocator, oracle, .{
            .ops = work.ops,
            .output = work.output_value,
            .rules = reads.rules(work.kind),
            .proofs = proofs,
        }, recompute_depth, .{
            .members = &members,
            .seen = &seen,
            .memo = &memo,
            .stack = &stack,
            .inputs = &inputs,
            .required = &required,
            .witness_scratch = &witness_scratch,
        });
        for (inputs.items) |slot| {
            const producer_index = writers.get(slot) orelse continue;
            if (producer_index == consumer_index) continue;
            try appendScheduleDependency(
                allocator,
                &edges,
                indegree,
                producer_index,
                consumer_index,
            );
        }
    }

    try orderDependencyGraph(allocator, analysis, indegree, edges.items);
}

fn collectScheduleWriters(
    writers: *std.AutoHashMap(usize, usize),
    work_items: []const ScheduleWorkItem,
    buffers: ?*const bufferization.BufferPlanAnalysis,
) !void {
    for (work_items, 0..) |work, index| {
        for (work.copies) |copy| {
            try writers.put(@intFromPtr(buffers.?.slots.items[copy.output_slot].value), index);
        }
        for (work.ops) |op| {
            for (op.results.items) |*result| try writers.put(@intFromPtr(result), index);
        }
    }
}

fn orderDependencyGraph(
    allocator: std.mem.Allocator,
    analysis: *SchedulePlanAnalysis,
    indegree: []usize,
    edges: []const ScheduleDependency,
) !void {
    const work_items = analysis.work_items.items;
    std.debug.assert(work_items.len == indegree.len);
    if (edges.len == 0) return;

    const original = try allocator.alloc(ScheduleWorkItem, work_items.len);
    defer allocator.free(original);
    @memcpy(original, work_items);

    const ordered = try allocator.alloc(ScheduleWorkItem, work_items.len);
    defer allocator.free(ordered);

    const emitted = try allocator.alloc(bool, work_items.len);
    defer allocator.free(emitted);
    @memset(emitted, false);

    var ordered_count: usize = 0;
    while (ordered_count < work_items.len) {
        const next_index = nextReadyWorkItem(indegree, emitted) orelse {
            return error.CyclicScheduleDependency;
        };
        ordered[ordered_count] = original[next_index];
        ordered_count += 1;
        emitted[next_index] = true;

        for (edges) |edge| {
            if (edge.from != next_index) continue;
            std.debug.assert(indegree[edge.to] > 0);
            indegree[edge.to] -= 1;
        }
    }

    @memcpy(work_items, ordered);
    try rebuildWorkIndexMap(analysis);
}

const SlotOracle = struct {
    shapes: *const shape_analysis.ShapeLayoutAnalysis,
    elided: *const std.AutoHashMap(*ir.Value, void),
    returned: *const std.AutoHashMap(*ir.Value, void),

    pub fn slot(self: SlotOracle, value: *ir.Value) ?reads.Slot {
        if (self.shapes.get(value) == null) return null;
        if (self.elided.contains(value) and !self.returned.contains(value)) return null;
        const producer = reads.definingOp(value);
        const constant = if (producer) |def_op|
            std.mem.eql(u8, def_op.name.name, dialect_mod.AccyDialect.ConstantOp.operation_name)
        else
            false;
        return .{ .id = @intFromPtr(value), .constant = constant };
    }
};

fn collectReturnedValues(op: *ir.Operation, returned: *std.AutoHashMap(*ir.Value, void)) !void {
    if (std.mem.eql(u8, op.name.name, "func.return") or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ReturnOp.operation_name))
    {
        for (op.getOperandValues()) |value| try returned.put(value, {});
    }
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |current_op| {
                try collectReturnedValues(current_op, returned);
                current = current_op.next_op;
            }
        }
    }
}

fn kernelInputValueForOperand(
    work: ScheduleWorkItem,
    operand: *ir.Value,
) *ir.Value {
    switch (work.kind) {
        .elementwise_single,
        .elementwise_fusion,
        .dot_general,
        .reduction,
        .row_pipeline,
        .iterate,
        .flash_attention,
        => {
            const def_any = operand.getDefiningOp() orelse return operand;
            const def_op: *ir.Operation = @ptrCast(@alignCast(def_any));
            const broadcast_name = dialect_mod.AccyDialect.BroadcastInDimOp.operation_name;
            if (!std.mem.eql(u8, def_op.name.name, broadcast_name)) {
                return operand;
            }
            const operands = def_op.getOperandValues();
            if (operands.len != 1) return operand;
            return operands[0];
        },
        else => return operand,
    }
}

fn appendScheduleDependency(
    allocator: std.mem.Allocator,
    edges: *std.ArrayListUnmanaged(ScheduleDependency),
    indegree: []usize,
    from: usize,
    to: usize,
) !void {
    for (edges.items) |edge| {
        if (edge.from == from and edge.to == to) return;
    }
    try edges.append(allocator, .{
        .from = from,
        .to = to,
    });
    indegree[to] += 1;
}

fn nextReadyWorkItem(indegree: []const usize, emitted: []const bool) ?usize {
    for (indegree, 0..) |incoming, index| {
        if (!emitted[index] and incoming == 0) return index;
    }
    return null;
}

fn rebuildWorkIndexMap(analysis: *SchedulePlanAnalysis) !void {
    var rebuilt = std.AutoHashMap(*ir.Operation, usize).init(analysis.allocator);
    errdefer rebuilt.deinit();
    for (analysis.work_items.items, 0..) |work, index| {
        try rebuilt.put(work.root, index);
    }
    analysis.root_to_item.deinit();
    analysis.root_to_item = rebuilt;
}

const testing = std.testing;
const semantic = accy_choir.semantic;

fn findOpNamedInBlock(block: *ir.Block, name: []const u8) ?*ir.Operation {
    return findNthOpNamedInBlock(block, name, 0);
}

fn findNthOpNamedInBlock(block: *ir.Block, name: []const u8, needle_index: usize) ?*ir.Operation {
    var seen: usize = 0;
    var iter = block.operations.head;
    while (iter) |op_ptr| {
        const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
        if (std.mem.eql(u8, op.name.name, name)) {
            if (seen == needle_index) return op;
            seen += 1;
        }
        iter = op.next_op;
    }
    return null;
}

fn expectWorkFollowsWriters(choir_mod: *ir.Operation, ctx: *ir.Context) !usize {
    const allocator = testing.allocator;
    const ledger = try scheduleTestLedger();
    defer ledger.destroy();
    var cache = try passes.AnalysisCache.initAccounted(allocator, null, ledger, .{}, 4);
    defer cache.deinit();
    var pass_ctx = passes.PassContext.init(choir_mod, ctx, allocator, &cache);
    defer pass_ctx.deinit();
    const analysis = try getSchedulePlanAnalysis(&pass_ctx, choir_mod);
    const buffers = try bufferization.getBufferPlanAnalysis(&pass_ctx, choir_mod);
    try checkScheduleStorage(choir_mod, ctx, &cache, analysis);

    const Oracle = struct {
        plan: *const bufferization.BufferPlanAnalysis,

        pub fn slot(self: @This(), value: *ir.Value) ?reads.Slot {
            const found = self.plan.getSlot(value) orelse return null;
            return .{ .id = found.id, .constant = found.role.constant };
        }
    };
    var written = std.AutoHashMap(usize, void).init(allocator);
    defer written.deinit();
    var members = std.AutoHashMap(*ir.Operation, void).init(allocator);
    defer members.deinit();
    var seen = std.AutoHashMap(usize, void).init(allocator);
    defer seen.deinit();
    var memo = reads.Memo.init(allocator);
    defer memo.deinit();
    var stack: [recompute_depth + 1]reads.Frame = undefined;
    var inputs: std.ArrayListUnmanaged(usize) = .empty;
    defer inputs.deinit(allocator);
    var roots: std.ArrayListUnmanaged(*ir.Value) = .empty;
    defer roots.deinit(allocator);

    var writers = std.AutoHashMap(usize, void).init(allocator);
    defer writers.deinit();
    for (analysis.work_items.items) |work| {
        const output = buffers.getSlot(work.output_value) orelse return error.TestExpectedSlot;
        try writers.put(output.id, {});
    }
    var recomputed: usize = 0;
    for (analysis.work_items.items) |work| {
        inputs.clearRetainingCapacity();
        roots.clearRetainingCapacity();
        try reads.collect(allocator, Oracle{ .plan = buffers }, .{
            .ops = work.ops,
            .output = work.output_value,
            .rules = reads.rules(work.kind),
        }, recompute_depth, .{
            .members = &members,
            .seen = &seen,
            .memo = &memo,
            .stack = &stack,
            .inputs = &inputs,
            .roots = &roots,
        });
        recomputed += roots.items.len;
        for (inputs.items) |slot| {
            if (writers.contains(slot)) try testing.expect(written.contains(slot));
        }
        try written.put(buffers.getSlot(work.output_value).?.id, {});
    }
    return recomputed;
}

fn scheduleTestLedger() !*choir.work.AccountingV1 {
    return choir.work.AccountingV1.create(testing.allocator, .{
        .allowance = choir.work.WorkVector.uniform(std.math.maxInt(u64)),
        .workspace = std.math.maxInt(u64),
        .events = 8,
    }, &.{});
}

fn checkScheduleStorage(
    op: *ir.Operation,
    ctx: *ir.Context,
    cache: *passes.AnalysisCache,
    expected: *const SchedulePlanAnalysis,
) !void {
    const bounds = try scheduleAnalysisWork(.{ .operation = op });
    const bytes = try testing.allocator.alloc(u8, @intCast(bounds.workspace));
    defer testing.allocator.free(bytes);
    var storage = @import("alloc_fixed").Tracked.init(bytes);
    var pass_ctx = passes.PassContext.init(op, ctx, storage.allocator(), cache);
    defer pass_ctx.deinit();
    const ptr = try computeSchedulePlanAnalysis(&pass_ctx, op);
    defer cleanupSchedulePlanAnalysis(ptr, storage.allocator());
    const actual: *SchedulePlanAnalysis = @ptrCast(@alignCast(ptr));
    try testing.expectEqual(expected.workItemCount(), actual.workItemCount());
    try testing.expectEqual(expected.scheduled_op_count, actual.scheduled_op_count);
    try testing.expectEqual(expected.total_static_elements, actual.total_static_elements);
    for (expected.work_items.items, actual.work_items.items) |left, right| {
        try testing.expectEqual(left.id, right.id);
        try testing.expectEqual(left.kind, right.kind);
        try testing.expectEqual(left.root, right.root);
        try testing.expectEqual(left.output_value, right.output_value);
        try testing.expectEqualSlices(*ir.Operation, left.ops, right.ops);
        try testing.expectEqualDeep(left.resources, right.resources);
        try testing.expectEqual(right.id, actual.getWorkForRoot(right.root).?.id);
    }
    try testing.expect(!storage.exhausted);
    try testing.expect(storage.status().high_water_bytes <= bounds.workspace);
    try testing.expect(storage.status().high_water_bytes >= @sizeOf(SchedulePlanAnalysis));
}

fn checkScheduleChain(count: usize) !void {
    var builder = try semantic.Builder.init(
        testing.allocator,
        semantic.Builder.ContextLimits.standard,
    );
    defer builder.deinit();
    const typ = try builder.tensor(.f32, &.{ 2, 3 });
    var function = try builder.beginFunction("schedule_chain", &.{typ}, &.{typ});
    var result = function.parameter(0);
    for (0..count) |_| result = try function.reshape(result, typ, &.{ 2, 3 });
    try function.return_(&.{result});
    try function.finish();
    const module = try builder.finish();
    defer module.deinit();
    const ledger = try scheduleTestLedger();
    defer ledger.destroy();
    var cache = try passes.AnalysisCache.initAccounted(testing.allocator, null, ledger, .{}, 3);
    defer cache.deinit();
    var pass_ctx = passes.PassContext.init(
        module.choir_module,
        module.context(),
        testing.allocator,
        &cache,
    );
    defer pass_ctx.deinit();
    const analysis = try getSchedulePlanAnalysis(&pass_ctx, module.choir_module);
    try ledger.producersComplete();
    try testing.expectEqual(count, analysis.workItemCount());
    for (analysis.work_items.items, 0..) |item, index| {
        try testing.expectEqual(index, item.id);
        try testing.expectEqual(ScheduleWorkKind.shape, item.kind);
        if (index != 0) {
            const previous = analysis.work_items.items[index - 1];
            try testing.expectEqual(previous.output_value, item.root.getOperand(0).?);
        }
    }
    try checkScheduleStorage(module.choir_module, module.context(), &cache, analysis);
    try checkScheduleAdmission(module.choir_module, module.context());
}

fn checkScheduleAdmission(op: *ir.Operation, ctx: *ir.Context) !void {
    var charge: u64 = 1;
    for ([_]passes.AnalysisDescriptor{
        shape_analysis.shape_layout_analysis_descriptor,
        fusion.fusion_plan_analysis_descriptor,
        schedule_plan_analysis_descriptor,
    }) |descriptor| {
        const bounds = try descriptor.work_contract.?.estimate(.{ .operation = op });
        charge = try accounting.add(charge, bounds.work.structural_visits);
    }
    for ([_]i8{ -1, 0, 1 }) |offset| {
        var allowance = choir.work.WorkVector.uniform(std.math.maxInt(u64));
        allowance.structural_visits = @intCast(@as(i128, charge) + offset);
        const ledger = try choir.work.AccountingV1.create(testing.allocator, .{
            .allowance = allowance,
            .workspace = std.math.maxInt(u64),
            .events = 8,
        }, &.{.{ .name = schedule_planning_pass_name, .version = schedule_version }});
        defer ledger.destroy();
        var cache = try passes.AnalysisCache.initAccounted(
            testing.allocator,
            null,
            ledger,
            .{},
            3,
        );
        defer cache.deinit();
        var manager = passes.PassManager.init(testing.allocator);
        defer manager.deinit();
        try manager.addPass(schedulePlanningPass());
        const result = manager.runWithAnalysisCache(op, ctx, &cache, .{});
        if (offset < 0) {
            try testing.expect(result == .failure);
            try testing.expectEqual(choir.work.Outcome.exhausted, ledger.view().outcome);
            try testing.expectEqual(@as(usize, 1), cache.entries.count());
        } else {
            try testing.expect(result == .success);
            try ledger.producersComplete();
            try testing.expectEqual(@as(usize, 3), cache.entries.count());
        }
    }
}
