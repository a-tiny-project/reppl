const std = @import("std");
const choir = @import("choir");
const work = choir.passes.pass.work;
const ir = choir.ir;
const records = @import("accy_choir").record;
const dialect = @import("accy_choir").dialect;
const binding = @import("../kernelization/lowering/root.zig").read_binding;
const model = @import("../kernelization/model/root.zig");
const buffers_mod = @import("../bufferization/root.zig");
const schedule_mod = @import("../schedule/root.zig");
const requirements = @import("../requirements.zig");
const target_facts = @import("../target.zig");
const witness = @import("witness.zig");
const fusion = @import("pass.zig");

pub const Candidate = struct {
    producer: records.reference.Operation,
    occurrence: binding.Occurrence,
};

pub const Result = struct {
    allocator: std.mem.Allocator,
    output: records.reference.Value,
    candidates: []Candidate,
    frontiers: []binding.Certificate,
    dimensions: []u8,

    pub fn deinit(self: *Result) void {
        self.allocator.free(self.candidates);
        self.allocator.free(self.frontiers);
        self.allocator.free(self.dimensions);
        self.* = undefined;
    }

    pub fn contains(self: *const Result, occurrence: binding.Occurrence) bool {
        for (self.frontiers) |frontier| if (std.meta.eql(frontier.occurrence, occurrence)) return true;
        return false;
    }
};

pub fn bounds(counts: work.Census) !work.Bounds {
    const pending = try work.arrayListGrowth(*ir.Operation, try work.add(counts.operations, counts.operands));
    const maps = try work.multiply(2, try work.hashMapGrowth(*ir.Operation, void, counts.operations));
    var retained = try work.add(@sizeOf(Result), counts.input_bytes);
    retained = try work.add(retained, try work.arrayListGrowth(Candidate, counts.operands));
    retained = try work.add(retained, try work.arrayListGrowth(binding.Certificate, counts.operands));
    const bytes = try work.add(retained, try work.add(pending, try work.add(maps, try witness.storageBound(counts))));
    const edges = try work.add(try work.add(counts.operations, counts.operands), 1);
    const probes = try work.add(try work.hashMapCapacity(try work.add(counts.operations, counts.values)), 1);
    const recipe_values = 2 * choir.backends.gpu.requirements.numeric_proof.max_recipe_nodes + 1;
    const traversal = try work.multiply(recipe_values, try work.multiply(edges, probes));
    const sorting = try work.multiply(counts.operands, counts.operands);
    const visits = try work.multiply(32, try work.add(counts.input_bytes, try work.add(traversal, sorting)));
    return .{
        .work = .{ .input_bytes = counts.input_bytes, .output_bytes = retained, .structural_visits = visits, .analysis_computations = 1, .allocation_capacity = bytes },
        .workspace = bytes,
        .retained_storage = retained,
    };
}

pub fn collect(
    allocator: std.mem.Allocator,
    ledger: *choir.work.AccountingV1,
    snapshot: *const binding.SourceSnapshot,
    item: schedule_mod.ScheduleWorkItem,
    outline: *const model.KernelOutline,
    buffers: *const buffers_mod.BufferPlanAnalysis,
    proofs: ?*const requirements.Analysis,
) !Result {
    const declared = try bounds(try work.Census.inspect(snapshot.root));
    const token = try ledger.begin(.analysis, .{
        .identity = .{ .name = "accy-materialization-frontiers", .version = 1 },
        .work = declared.work,
        .workspace = declared.workspace,
        .retained_storage = declared.retained_storage,
    });
    errdefer ledger.finish(token, .rejected, .{}) catch {};
    var result = try discover(allocator, snapshot, item, outline, buffers, proofs);
    errdefer result.deinit();
    try ledger.finish(token, .success, .{});
    return result;
}

fn discover(
    allocator: std.mem.Allocator,
    snapshot: *const binding.SourceSnapshot,
    item: schedule_mod.ScheduleWorkItem,
    outline: *const model.KernelOutline,
    buffers: *const buffers_mod.BufferPlanAnalysis,
    proofs: ?*const requirements.Analysis,
) !Result {
    try snapshot.require();
    const output_reference = try snapshot.references.value(item.output_value);
    if (item.kind != .elementwise_single and item.kind != .elementwise_fusion) return error.UnsupportedCoordinateMap;
    if (outline.root != item.root or outline.work_item_id != item.id) return error.InvalidMaterializationCertificate;
    const output = buffers.getSlot(item.output_value) orelse return error.InvalidMaterializationCertificate;
    if (output.id != outline.output_slot_id or output.value != item.output_value or output.element_count != item.element_count) return error.UnsupportedCoordinateMap;
    if (item.element_count == 0 or item.element_count > (if (snapshot.index_bits == 32) @as(u64, std.math.maxInt(u32)) else @as(u64, std.math.maxInt(i64)))) return error.UnsupportedCoordinateMap;
    if (target_facts.supportsVector4Memory(snapshot.target_profile.artifact_format) and item.dtype == .f32 and item.element_count >= 4 and item.element_count % 4 == 0) return error.UnsupportedCoordinateMap;
    const typ = try dialect.tensorTypeView(item.output_value.type);
    const dimensions = try allocator.dupe(u8, typ.dimensions);
    errdefer allocator.free(dimensions);
    const map = binding.CoordinateMap{ .dimensions = dimensions, .elements = item.element_count };
    var candidates: std.ArrayListUnmanaged(Candidate) = .empty;
    defer candidates.deinit(allocator);
    var frontiers: std.ArrayListUnmanaged(binding.Certificate) = .empty;
    defer frontiers.deinit(allocator);
    var members = std.AutoHashMap(*ir.Operation, void).init(allocator);
    defer members.deinit();
    var seen = std.AutoHashMap(*ir.Operation, void).init(allocator);
    defer seen.deinit();
    var pending: std.ArrayListUnmanaged(*ir.Operation) = .empty;
    defer pending.deinit(allocator);
    for (item.ops) |op| {
        try members.put(op, {});
        try pending.append(allocator, op);
    }
    const Oracle = struct {
        buffers: *const buffers_mod.BufferPlanAnalysis,
        pub fn slot(self: @This(), value: *ir.Value) ?usize {
            return if (self.buffers.getSlot(value)) |found| found.id else null;
        }
    };
    var required = witness.Values.init(allocator);
    defer required.deinit();
    try witness.collect(allocator, proofs, item.ops, Oracle{ .buffers = buffers }, false, &required, null);
    while (pending.pop()) |consumer| {
        const visited = try seen.getOrPut(consumer);
        if (visited.found_existing) continue;
        if (!fusion.isFusableElementwiseOp(consumer)) return error.UnsupportedCoordinateMap;
        for (consumer.getOperandValues(), 0..) |value, operand| {
            const defining = value.getDefiningOp() orelse continue;
            const producer: *ir.Operation = @ptrCast(@alignCast(defining));
            if (!fusion.isFusableElementwiseOp(producer)) {
                if (std.mem.eql(u8, producer.name.name, dialect.AccyDialect.ConstantOp.operation_name)) continue;
                return error.UnsupportedCoordinateMap;
            }
            const checked_map = try binding.CoordinateMap.flatIdentity(value, consumer, item.output_value);
            if (!checked_map.eql(map)) return error.UnsupportedCoordinateMap;
            const occurrence = binding.Occurrence{ .consumer = try snapshot.references.operation(consumer), .operand = @intCast(operand), .value = try snapshot.references.value(value) };
            const slot = buffers.getSlot(value);
            if (!members.contains(producer) and !required.contains(value)) {
                if (slot) |input| {
                    if (input.value != value or input.producer != producer or input.role.constant) return error.UnsupportedCoordinateMap;
                    const planned = try binding.InputBinding.plan(value, outline, buffers);
                    try frontiers.append(allocator, .{ .occurrence = occurrence, .slot = planned.slot, .abi_position = planned.abi_position, .map = map });
                    continue;
                }
            }
            if (!required.contains(value) and (slot == null or members.contains(producer))) {
                try candidates.append(allocator, .{ .producer = try snapshot.references.operation(producer), .occurrence = occurrence });
            }
            try pending.append(allocator, producer);
        }
    }
    std.mem.sort(Candidate, candidates.items, {}, candidateLess);
    var count: usize = 0;
    for (candidates.items) |candidate| {
        if (count != 0 and candidates.items[count - 1].producer.ordinal == candidate.producer.ordinal) continue;
        candidates.items[count] = candidate;
        count += 1;
    }
    candidates.items.len = count;
    std.mem.sort(binding.Certificate, frontiers.items, {}, frontierLess);
    const owned_candidates = try candidates.toOwnedSlice(allocator);
    errdefer allocator.free(owned_candidates);
    const owned_frontiers = try frontiers.toOwnedSlice(allocator);
    return .{ .allocator = allocator, .output = output_reference, .candidates = owned_candidates, .frontiers = owned_frontiers, .dimensions = dimensions };
}

fn candidateLess(_: void, left: Candidate, right: Candidate) bool {
    if (left.producer.ordinal != right.producer.ordinal) return left.producer.ordinal < right.producer.ordinal;
    if (left.occurrence.consumer.ordinal != right.occurrence.consumer.ordinal) return left.occurrence.consumer.ordinal < right.occurrence.consumer.ordinal;
    return left.occurrence.operand < right.occurrence.operand;
}

fn frontierLess(_: void, left: binding.Certificate, right: binding.Certificate) bool {
    if (left.occurrence.consumer.ordinal != right.occurrence.consumer.ordinal) return left.occurrence.consumer.ordinal < right.occurrence.consumer.ordinal;
    return left.occurrence.operand < right.occurrence.operand;
}

const Check = enum { computed, materialized, required, vector, malformed, exhausted };

fn fixture(allocator: std.mem.Allocator, check: Check) !Result {
    const testing = std.testing;
    const preparation = @import("../root.zig");
    const semantic = @import("accy_choir").semantic;
    var builder = try semantic.Builder.init(testing.allocator, .testing);
    defer builder.deinit();
    const typ = try builder.tensor(if (check == .vector) .f32 else .f64, &.{4});
    const result_type = if (check == .required) try builder.tensor(.i64, &.{4}) else typ;
    var function = try builder.beginFunction("frontier_screen", &.{typ}, &.{result_type});
    const first = if (check == .required) first: {
        const values = [_]f64{ 0.5, 0.5, 0.5, 0.5 };
        break :first try function.floor(try function.constant(typ, std.mem.sliceAsBytes(&values)));
    } else try function.neg(function.parameter(0));
    const producer = if (check == .required) first else try function.mul(first, first);
    const output = if (check == .required) try function.convert(producer, result_type, .i64) else try function.add(producer, producer);
    const consumer: *ir.Operation = @ptrCast(@alignCast(output.getDefiningOp().?));
    const producer_op: *ir.Operation = @ptrCast(@alignCast(producer.getDefiningOp().?));
    try function.return_(&.{output});
    try function.finish();
    const source = try builder.finish();
    defer source.deinit();
    try preparation.target.setBackendTargetProfile(source.context(), source.choir_module, .{ .backend_kind = .cuda, .artifact_format = .cuda_ptx });
    var index = try records.reference.Index.init(testing.allocator, source.choir_module, std.math.maxInt(u32));
    defer index.deinit();
    const producer_reference = try index.operation(producer_op);
    if (check != .computed and check != .vector) try preparation.materialization.apply(testing.allocator, source.choir_module, &.{producer_reference.ordinal});
    const image = try choir.bytecode.encodeModule(testing.allocator, source.choir_module);
    defer testing.allocator.free(image);
    var cache = choir.passes.AnalysisCache.init(testing.allocator, null);
    defer cache.deinit();
    var context = choir.passes.PassContext.init(source.choir_module, source.context(), testing.allocator, &cache);
    defer context.deinit();
    const identity = try preparation.source_snapshot.getAnalysis(&context, source.choir_module);
    var snapshot = try binding.SourceSnapshot.init(testing.allocator, try binding.freshGeneration(), identity, .{ .address = "unit", .inputs = "unit", .image = image }, "unit", 64);
    defer snapshot.deinit();
    const buffers = try buffers_mod.getBufferPlanAnalysis(&context, source.choir_module);
    const outlines = try preparation.outlining.getKernelOutlinePlanAnalysis(&context, source.choir_module);
    const schedule = try schedule_mod.getSchedulePlanAnalysis(&context, source.choir_module);
    const proofs = try requirements.getIfRequired(&context, source.choir_module);
    const outline = for (outlines.kernels.items) |*item| {
        if (item.root == consumer) break item;
    } else return error.TestUnexpectedResult;
    const item = for (schedule.work_items.items) |work_item| {
        if (work_item.id == outline.work_item_id) break work_item;
    } else return error.TestUnexpectedResult;
    if (check == .malformed) {
        const slot = buffers.getSlot(producer) orelse return error.TestUnexpectedResult;
        slot.row_major_strides.?[0] = 2;
    }
    const declared = try bounds(try work.Census.inspect(source.choir_module));
    const ledger = try choir.work.AccountingV1.create(testing.allocator, .{ .allowance = choir.work.WorkVector.uniform(std.math.maxInt(u64)), .workspace = declared.workspace - @intFromBool(check == .exhausted), .events = 8 }, &.{});
    defer ledger.destroy();
    var result = try collect(allocator, ledger, &snapshot, item, outline, buffers, proofs);
    errdefer result.deinit();
    if (check == .computed) {
        try testing.expectEqual(@as(usize, 2), result.candidates.len);
        try testing.expect(result.candidates[0].producer.ordinal < result.candidates[1].producer.ordinal);
        try testing.expectEqual(producer_reference, result.candidates[1].producer);
        try testing.expectEqual(@as(usize, 0), result.frontiers.len);
    } else if (check == .required) {
        try testing.expect(proofs.?.proofFor(consumer).?.containsInterior(producer));
        try testing.expectEqual(@as(usize, 0), result.candidates.len);
        try testing.expectEqual(@as(usize, 0), result.frontiers.len);
    } else {
        try testing.expectEqual(@as(usize, 0), result.candidates.len);
        try testing.expectEqual(@as(usize, 2), result.frontiers.len);
        for (result.frontiers, 0..) |frontier, operand| {
            try testing.expectEqual(@as(u32, @intCast(operand)), frontier.occurrence.operand);
            try testing.expectEqual(producer_reference, frontier.occurrence.value.result.operation);
            try testing.expect(result.contains(frontier.occurrence));
        }
    }
    try testing.expectEqual(@as(u64, 1), ledger.view().charged.analysis_computations);
    return result;
}

fn checkAllocation(allocator: std.mem.Allocator, check: Check) !void {
    var result = try fixture(allocator, check);
    defer result.deinit();
    try std.testing.expect(result.dimensions.len != 0);
}
