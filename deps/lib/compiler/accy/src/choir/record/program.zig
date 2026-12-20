const std = @import("std");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");
const model = @import("accy_kernel_model");
const records = @import("root.zig");
const schedule = model.core.schedule;
const Configuration = choir.product.operation.Configuration;

pub const Record = struct {
    image: []const u8,
    function: u32,
    params: []const model.Param,
    schedule: schedule.Record,
    launch: schedule.Launch,
    arithmetic: choir.product.recipe.ArithmeticPolicy,
};

pub fn requireArithmetic(value: Record, expected: choir.product.recipe.ArithmeticPolicy) error{InvalidStageRecord}!void {
    if (!std.mem.eql(u8, &value.arithmetic.canonicalBytes(), &expected.canonicalBytes())) {
        return error.InvalidStageRecord;
    }
}

pub const Captured = struct {
    allocator: std.mem.Allocator,
    record: Record,
    image: []u8,
    params: []model.Param,
    snapshot: schedule.Snapshot,

    pub fn deinit(self: *Captured) void {
        self.snapshot.deinit(self.allocator);
        self.allocator.free(self.params);
        self.allocator.free(self.image);
        self.* = undefined;
    }
};

pub const CaptureRefusal = struct {
    segment: choir.ir.Context.Segment,
    reservation: usize,
    actual_allocation: usize,
    request: usize,
};

pub fn capture(allocator: std.mem.Allocator, source: *const model.Program, comptime configuration: Configuration) !Captured {
    return captureReporting(allocator, source, configuration, null);
}

pub fn captureReporting(
    allocator: std.mem.Allocator,
    source: *const model.Program,
    comptime configuration: Configuration,
    refusal: ?*?CaptureRefusal,
) !Captured {
    return captureWithAllocation(allocator, source, configuration, refusal, false);
}

pub fn captureGrowingReporting(allocator: std.mem.Allocator, source: *const model.Program, comptime configuration: Configuration, refusal: ?*?CaptureRefusal) !Captured {
    return captureWithAllocation(allocator, source, configuration, refusal, true);
}

fn captureWithAllocation(allocator: std.mem.Allocator, source: *const model.Program, comptime configuration: Configuration, refusal: ?*?CaptureRefusal, comptime growing: bool) !Captured {
    comptime coverage();
    const root = source.kernelModule();
    var context = try initContext(allocator, configuration, growing);
    defer context.deinit(allocator);
    errdefer if (refusal) |report| {
        if (context.exhaustion()) |exhausted| {
            const usage = context.capacityUsage().get(exhausted.segment);
            report.* = .{ .segment = exhausted.segment, .reservation = usage.reserved_bytes, .actual_allocation = usage.frontier_bytes, .request = exhausted.requested_bytes };
        }
    };
    context.arithmetic_policy = root.context.arithmetic_policy;
    try configuration.register(&context);
    try choir.ir.verifyOperation(root, configuration.verify);
    const image = try choir.bytecode.qualification.encode(
        allocator,
        root,
        &.{},
        &context,
        configuration.codec,
    );
    errdefer allocator.free(image);
    if (image.len > configuration.image.bytes) return error.RecordLimit;
    const entity_limit = configuration.image.entities;
    var references = try records.reference.Index.init(allocator, root, entity_limit);
    defer references.deinit();
    const function = (try references.operation(source.storage.kernel.func().op)).ordinal;
    const launch = try source.launch();
    const params = try allocator.dupe(model.Param, source.params());
    errdefer allocator.free(params);
    var snapshot = try schedule.createSnapshot(allocator, try source.storage.schedule.snapshotLimits(), &source.storage.schedule);
    errdefer snapshot.deinit(allocator);
    return .{
        .allocator = allocator,
        .record = .{
            .image = image,
            .function = function,
            .params = params,
            .schedule = try snapshot.record(),
            .launch = launch,
            .arithmetic = root.context.arithmetic_policy,
        },
        .image = image,
        .params = params,
        .snapshot = snapshot,
    };
}

pub fn validate(
    allocator: std.mem.Allocator,
    value: Record,
    entry_name: []const u8,
    features: gpu_abi.Features,
    subgroup: gpu_abi.SubgroupRequirements,
    comptime configuration: Configuration,
) !void {
    return validateWithAllocation(allocator, value, entry_name, features, subgroup, configuration, false);
}

pub fn validateGrowing(allocator: std.mem.Allocator, value: Record, entry_name: []const u8, features: gpu_abi.Features, subgroup: gpu_abi.SubgroupRequirements, comptime configuration: Configuration) !void {
    return validateWithAllocation(allocator, value, entry_name, features, subgroup, configuration, true);
}

fn validateWithAllocation(allocator: std.mem.Allocator, value: Record, entry_name: []const u8, features: gpu_abi.Features, subgroup: gpu_abi.SubgroupRequirements, comptime configuration: Configuration, comptime growing: bool) !void {
    const image = try choir.bytecode.image.Index.create(
        allocator,
        value.image,
        configuration.image,
    );
    defer image.destroy();
    if (value.function >= image.view().operations.len) return error.UnboundProductInput;
    var context = try initContext(allocator, configuration, growing);
    defer context.deinit(allocator);
    context.arithmetic_policy = value.arithmetic;
    try configuration.register(&context);
    var decoded = try choir.bytecode.decodeModule(allocator, &context, value.image);
    defer decoded.deinit();
    try choir.bytecode.qualification.compare(allocator, decoded.module, decoded.module, decoded.resources, decoded.resources, configuration.codec);
    try choir.ir.verifyOperation(decoded.module, configuration.verify);
    const gpu = choir.backends.gpu;
    if (!std.meta.eql(gpu.featureRequirementsForModule(decoded.module), features) or
        !std.meta.eql(gpu.subgroupRequirementsForModule(decoded.module), subgroup))
    {
        return error.InvalidStageRecord;
    }
    var references = try records.reference.Index.init(
        allocator,
        decoded.module,
        configuration.image.entities,
    );
    defer references.deinit();
    const function = try selectedFunction(&references, value.function);
    const name = function.getName() orelse return error.InvalidStageRecord;
    if (!std.mem.eql(u8, name, entry_name)) return error.InvalidStageRecord;
    if (!function.isKernel() or !function.hasBody()) return error.InvalidStageRecord;
    if (function.getNumArguments() != value.params.len) return error.InvalidStageRecord;
    for (value.params, function.getArguments()) |param, argument| {
        if (!argument.type.eql(try param.getType(&context))) return error.InvalidStageRecord;
    }
    var replayed = try schedule.Schedule.init(allocator, value.schedule.replay_limits);
    defer replayed.deinit(allocator);
    try replayed.replay(value.schedule);
    if (!std.meta.eql(try replayed.launch(), value.launch)) return error.InvalidStageRecord;
}

pub fn restore(
    allocator: std.mem.Allocator,
    value: Record,
    entry_name: []const u8,
    comptime configuration: Configuration,
) !model.Program {
    return restoreWithAllocation(allocator, value, entry_name, configuration, false);
}

pub fn restoreGrowing(allocator: std.mem.Allocator, value: Record, entry_name: []const u8, comptime configuration: Configuration) !model.Program {
    return restoreWithAllocation(allocator, value, entry_name, configuration, true);
}

fn initContext(allocator: std.mem.Allocator, comptime configuration: Configuration, comptime growing: bool) !choir.ir.Context {
    return if (growing) choir.ir.Context.initGrowing(allocator, configuration.context.resource_schemas) else choir.ir.Context.init(allocator, configuration.context);
}

fn restoreWithAllocation(allocator: std.mem.Allocator, value: Record, entry_name: []const u8, comptime configuration: Configuration, comptime growing: bool) !model.Program {
    const limits = try restorationLimits(value, entry_name, configuration);
    const capacity = model.program.Capacity.derive(limits) catch return error.WorkOverflow;
    var storage = if (growing) try model.core.builder.Storage.initGrowing(allocator, limits.raw()) else try model.core.builder.Storage.init(allocator, limits.raw());
    var transferred = false;
    defer if (!transferred) storage.deinit(allocator);
    const program = restoreIn(
        allocator,
        value,
        entry_name,
        &storage,
        capacity,
        configuration,
    ) catch |err| {
        return if (storage.context.exhaustedSegment() != null) error.WorkExhausted else err;
    };
    transferred = true;
    return program;
}

fn restorationLimits(
    value: Record,
    entry_name: []const u8,
    comptime configuration: Configuration,
) !model.program.Limits {
    var names: usize = 0;
    for (value.schedule.axes) |axis| {
        names = std.math.add(usize, names, axis.name.len) catch return error.WorkOverflow;
    }
    for (value.schedule.steps) |step| {
        if (step == .axis) {
            names = std.math.add(usize, names, step.axis.name.len) catch return error.WorkOverflow;
        }
    }
    return .{
        .context = configuration.context,
        .parameters = value.params.len,
        .kernel_name_bytes = entry_name.len,
        .temporary_values = 0,
        .temporary_types = 0,
        .schedule = value.schedule.replay_limits,
        .snapshot = .{
            .axes = value.schedule.axes.len,
            .steps = value.schedule.steps.len,
            .name_bytes = names,
        },
    };
}

fn restoreIn(
    allocator: std.mem.Allocator,
    value: Record,
    entry_name: []const u8,
    storage: *model.core.builder.Storage,
    capacity: model.program.Capacity,
    comptime configuration: Configuration,
) !model.Program {
    const image = try choir.bytecode.image.Index.create(
        allocator,
        value.image,
        configuration.image,
    );
    defer image.destroy();
    if (value.function >= image.view().operations.len) return error.UnboundProductInput;
    storage.context.arithmetic_policy = value.arithmetic;
    try configuration.register(storage.context);
    var decoded = try choir.bytecode.decodeModule(
        choir.ir.context.operationAllocator(storage.context),
        storage.context,
        value.image,
    );
    errdefer decoded.deinit();
    errdefer decoded.module.erase();
    try choir.ir.verifyOperation(decoded.module, configuration.verify);
    var references = try records.reference.Index.init(
        allocator,
        decoded.module,
        configuration.image.entities,
    );
    defer references.deinit();
    const function = try selectedFunction(&references, value.function);
    const name = function.getName() orelse return error.InvalidStageRecord;
    if (!std.mem.eql(u8, name, entry_name)) return error.InvalidStageRecord;
    var replayed = try schedule.Schedule.init(allocator, value.schedule.replay_limits);
    errdefer replayed.deinit(allocator);
    try replayed.replay(value.schedule);
    if (!std.meta.eql(try replayed.launch(), value.launch)) return error.InvalidStageRecord;
    const kernel = try model.Kernel.fromDecoded(
        allocator,
        storage.*,
        decoded,
        function,
        value.params,
    );
    return model.Program.init(kernel, replayed, capacity);
}

fn selectedFunction(
    references: *const records.reference.Index,
    ordinal: u32,
) !choir.dialects.FuncDialect.FuncOp {
    var selected: ?*choir.ir.Operation = null;
    var entries = references.operations.iterator();
    for (0..references.operations.count()) |_| {
        const entry = entries.next().?;
        if (entry.value_ptr.ordinal == ordinal) selected = entry.key_ptr.*;
    }
    const operation = selected orelse return error.UnboundProductInput;
    const FuncOp = choir.dialects.FuncDialect.FuncOp;
    if (!std.mem.eql(u8, operation.name.name, FuncOp.operation_name)) {
        return error.InvalidStageRecord;
    }
    return .{ .op = operation };
}

fn coverage() void {
    const require = choir.product.revision.record.requireFields;
    require(model.Program, &.{ "capacity", "storage" });
    require(@FieldType(model.Program, "storage"), &.{ "kernel", "schedule" });
    require(model.Kernel, &.{ "allocator", "capacity", "storage", "state" });
    const State = @typeInfo(@FieldType(model.Kernel, "state")).pointer.child;
    require(State, &.{ "ctx", "module", "func", "params", "decoded" });
    require(schedule.Snapshot, &.{
        "phase",
        "capacity",
        "storage",
        "version",
        "axes_storage",
        "axes_len",
        "steps_storage",
        "steps_len",
        "names_storage",
        "names_len",
        "replay_limits",
        "captured",
    });
}
