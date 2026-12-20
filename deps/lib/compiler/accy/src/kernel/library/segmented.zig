const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");

const artifact_product = @import("../../artifact/model/root.zig");
const shape = @import("accy_choir").shape;
const entry = @import("entry.zig");
const extent_mod = @import("extent.zig");
const geometry_mod = @import("geometry.zig");
const kernel = @import("../root.zig");
const tuning = @import("tuning.zig");

const DType = gpu_abi.DType;
const indexExtent = extent_mod.indexExtent;
const runtimeExtentArgument = extent_mod.runtimeExtentArgument;

pub const SegmentSumGranularity = enum {
    thread,
    warp,

    pub fn name(self: SegmentSumGranularity) []const u8 {
        return switch (self) {
            .thread => "thread",
            .warp => "warp",
        };
    }
};

pub const SegmentSum = struct {
    segments: u64,
    total: u64,
    dtype: DType = .f32,
    accumulation_dtype: DType = .f32,
    granularity: SegmentSumGranularity = .thread,
    threads: u32 = 256,
    segment_axis: []const u8 = "s",
    element_axis: []const u8 = "e",

    pub fn launchExtent(self: SegmentSum) u64 {
        return switch (self.granularity) {
            .thread => self.segments,
            .warp => self.segments * segment_sum_warp_size,
        };
    }
};

pub const segment_sum_family_version: u32 = 1;
pub const segment_sum_warp_size: u32 = 32;
const segment_sum_thread_caps = geometry_mod.ThreadCaps1D{};

pub fn segmentSumGranularityValid(granularity: SegmentSumGranularity, threads: u32) bool {
    return switch (granularity) {
        .thread => threads != 0,
        .warp => threads != 0 and threads % segment_sum_warp_size == 0,
    };
}

pub fn segmentSumDTypeSupported(dtype: DType) bool {
    return switch (dtype) {
        .f32, .f16 => true,
        else => false,
    };
}

pub fn segmentSumAccumulationDType(dtype: DType) ?DType {
    return switch (dtype) {
        .f32, .f16 => .f32,
        else => null,
    };
}

fn segmentSumAccumulationZero(inner_builder: anytype, spec: SegmentSum) !kernel.Value {
    return switch (spec.accumulation_dtype) {
        .f32 => inner_builder.constantFloat(.f32, 0.0),
        .f16 => inner_builder.constantFloat(.f16, 0.0),
        else => error.UnsupportedDType,
    };
}

fn segmentSumAccumulationValue(
    inner_builder: anytype,
    spec: SegmentSum,
    value: anytype,
) !kernel.Value {
    return switch (spec.accumulation_dtype) {
        .f32 => if (comptime @TypeOf(value).scalar_dtype ==
            .f32) value.raw() else (try value.cast(inner_builder, .f32)).raw(),
        .f16 => if (comptime @TypeOf(value).scalar_dtype ==
            .f16) value.raw() else (try value.cast(inner_builder, .f16)).raw(),
        else => error.UnsupportedDType,
    };
}

fn segmentSumOutputValue(
    inner_builder: anytype,
    spec: SegmentSum,
    value: kernel.Value,
) !kernel.Value {
    if (spec.dtype == spec.accumulation_dtype) return value;
    return switch (spec.dtype) {
        .f32 => inner_builder.cast(value, .f32),
        .f16 => inner_builder.cast(value, .f16),
        else => error.UnsupportedDType,
    };
}

fn segmentOffsetIndex(inner_builder: anytype, loaded: anytype, total: kernel.Value) !kernel.Value {
    const zero_i32 = try inner_builder.constantInt(.i32, 0);
    const max_i32_index = try inner_builder.constantIndex(std.math.maxInt(i32));
    const total_limit = try inner_builder.min(total, max_i32_index);
    const total_i32 = try inner_builder.cast(total_limit, .i32);
    const lower = try inner_builder.max(loaded.raw(), zero_i32);
    const clamped = try inner_builder.min(lower, total_i32);
    return inner_builder.castIndex(clamped);
}

fn segment_sum_value_apply(
    fold_builder: anytype,
    element: kernel.Value,
    current: kernel.Value,
    ctx: anytype,
) !kernel.Value {
    const value = try ctx.args.param(.data).load(fold_builder, element);
    const value_acc = try segmentSumAccumulationValue(fold_builder, ctx.spec, value);
    return fold_builder.add(current, value_acc);
}

fn segmentSumValue(
    inner_builder: anytype,
    spec: SegmentSum,
    args: anytype,
    segment: kernel.Value,
    total: kernel.Value,
) !kernel.Value {
    const one = try inner_builder.constantIndex(1);
    const next = try inner_builder.add(segment, one);
    const begin_loaded = try args.param(.offsets).load(inner_builder, segment);
    const end_loaded = try args.param(.offsets).load(inner_builder, next);
    const end_clamped = try segmentOffsetIndex(inner_builder, end_loaded, total);
    const begin_offset = try segmentOffsetIndex(inner_builder, begin_loaded, total);
    const begin_clamped = try inner_builder.min(begin_offset, end_clamped);

    const acc_zero = try segmentSumAccumulationZero(inner_builder, spec);
    return inner_builder.fold(begin_clamped, end_clamped, one, acc_zero, .{
        .spec = spec,
        .args = args,
    }, segment_sum_value_apply);
}

fn segment_sum_warp_value_apply(
    fold_builder: anytype,
    element: kernel.Value,
    current: kernel.Value,
    ctx: anytype,
) !kernel.Value {
    const value = try ctx.args.param(.data).load(fold_builder, element);
    const value_acc = try segmentSumAccumulationValue(fold_builder, ctx.spec, value);
    return fold_builder.add(current, value_acc);
}

fn segmentSumWarpValue(
    inner_builder: anytype,
    spec: SegmentSum,
    args: anytype,
    segment: kernel.Value,
    lane: kernel.Value,
    total: kernel.Value,
) !kernel.Value {
    const one = try inner_builder.constantIndex(1);
    const next = try inner_builder.add(segment, one);
    const begin_loaded = try args.param(.offsets).load(inner_builder, segment);
    const end_loaded = try args.param(.offsets).load(inner_builder, next);
    const end_clamped = try segmentOffsetIndex(inner_builder, end_loaded, total);
    const begin_offset = try segmentOffsetIndex(inner_builder, begin_loaded, total);
    const begin_clamped = try inner_builder.min(begin_offset, end_clamped);
    const lane_begin = try inner_builder.add(begin_clamped, lane);
    const stride = try inner_builder.constantIndex(segment_sum_warp_size);

    const acc_zero = try segmentSumAccumulationZero(inner_builder, spec);
    const partial = try inner_builder.fold(lane_begin, end_clamped, stride, acc_zero, .{
        .spec = spec,
        .args = args,
    }, segment_sum_warp_value_apply);
    return inner_builder.warpReduce(.add, partial);
}

fn segment_sum_body_each(inner_builder: anytype, index: kernel.Index1D, ctx: anytype) !void {
    const total = try inner_builder.constantIndex(try indexExtent(ctx.spec.total));
    const sum = try segmentSumValue(inner_builder, ctx.spec, ctx.args, index.index, total);
    const output = try segmentSumOutputValue(inner_builder, ctx.spec, sum);
    try ctx.args.param(.dst).store(inner_builder, output, index);
}

fn segmentSumBody(k: anytype, spec: SegmentSum, args: anytype) !void {
    if (spec.granularity != .thread) return error.UnsupportedGranularity;
    _ = try k.forEach1D(
        spec.segment_axis,
        spec.segments,
        .{ .spec = spec, .args = args },
        segment_sum_body_each,
    );
}

fn segmentSumRuntimeBody(k: anytype, spec: SegmentSum, args: anytype) !void {
    return switch (spec.granularity) {
        .thread => segmentSumThreadRuntimeBody(k, spec, args),
        .warp => segmentSumWarpRuntimeBody(k, spec, args),
    };
}

fn segment_sum_thread_runtime_body_active(inner_builder: anytype, ctx: anytype) !void {
    const sum = try segmentSumValue(inner_builder, ctx.spec, ctx.args, ctx.segment, ctx.total);
    const output = try segmentSumOutputValue(inner_builder, ctx.spec, sum);
    try ctx.args.param(.dst).store(inner_builder, output, ctx.segment);
}

fn segmentSumThreadRuntimeBody(k: anytype, spec: SegmentSum, args: anytype) !void {
    const segment = try k.globalId(.x);
    const segments_extent = try k.castIndex(args.param(.segments).raw());
    const total = try k.castIndex(args.param(.total).raw());
    const active = try k.compare(.lt, segment, segments_extent);
    try k.guardDo(active, .{
        .spec = spec,
        .args = args,
        .segment = segment,
        .total = total,
    }, segment_sum_thread_runtime_body_active);
}

fn segment_sum_warp_runtime_body_active(inner_builder: anytype, ctx: anytype) !void {
    const sum = try segmentSumWarpValue(
        inner_builder,
        ctx.spec,
        ctx.args,
        ctx.segment,
        ctx.lane,
        ctx.total,
    );
    const zero = try inner_builder.constantIndex(0);
    const writer = try inner_builder.compare(.eq, ctx.lane, zero);
    try inner_builder.guardDo(writer, .{
        .spec = ctx.spec,
        .args = ctx.args,
        .segment = ctx.segment,
        .sum = sum,
    }, segment_sum_warp_runtime_body_writer);
}

fn segment_sum_warp_runtime_body_writer(writer_builder: anytype, writer_ctx: anytype) !void {
    const output = try segmentSumOutputValue(writer_builder, writer_ctx.spec, writer_ctx.sum);
    try writer_ctx.args.param(.dst).store(writer_builder, output, writer_ctx.segment);
}

fn segmentSumWarpRuntimeBody(k: anytype, spec: SegmentSum, args: anytype) !void {
    if (!segmentSumGranularityValid(.warp, spec.threads)) return error.UnsupportedGranularity;
    const element_thread = try k.globalId(.x);
    const lane = try k.laneId();
    const warp_size = try k.constantIndex(segment_sum_warp_size);
    const segment = try k.div(element_thread, warp_size);
    const segments_extent = try k.castIndex(args.param(.segments).raw());
    const total = try k.castIndex(args.param(.total).raw());
    const active = try k.compare(.lt, segment, segments_extent);
    try k.guardDo(active, .{
        .spec = spec,
        .args = args,
        .segment = segment,
        .lane = lane,
        .total = total,
    }, segment_sum_warp_runtime_body_active);
}

fn segmentSumFamilySchedule(instance: SegmentSum) kernel.logical.schedule.ThreadBlocks {
    return kernel.logical.schedule.threadBlocks(.{ .x = instance.threads });
}

fn segmentSumFamily(comptime dtype: DType) type {
    return kernel.logical.Family(.{
        .name = std.fmt.comptimePrint("accy_kernel_segmented_segment_sum_{s}", .{dtype.name()}),
        .parameters = .{
            .dst = kernel.dynamicBuffer(dtype),
            .data = kernel.dynamicBuffer(dtype),
            .offsets = kernel.dynamicBuffer(.i32),
        },
        .Instance = SegmentSum,
        .schedule = segmentSumFamilySchedule,
        .body = segmentSumBody,
    });
}

fn segmentSumRuntimeFamily(comptime dtype: DType) type {
    return kernel.logical.Family(.{
        .name = std.fmt.comptimePrint(
            "accy_kernel_segmented_segment_sum_runtime_{s}",
            .{dtype.name()},
        ),
        .parameters = .{
            .dst = kernel.dynamicBuffer(dtype),
            .data = kernel.dynamicBuffer(dtype),
            .offsets = kernel.dynamicBuffer(.i32),
            .segments = kernel.scalar(.i32),
            .total = kernel.scalar(.i32),
        },
        .Instance = SegmentSum,
        .schedule = segmentSumFamilySchedule,
        .body = segmentSumRuntimeBody,
    });
}

pub const SegmentSumFamilyF32 = segmentSumFamily(.f32);
pub const SegmentSumFamilyF16 = segmentSumFamily(.f16);
pub const SegmentSumRuntimeFamilyF32 = segmentSumRuntimeFamily(.f32);
pub const SegmentSumRuntimeFamilyF16 = segmentSumRuntimeFamily(.f16);

pub fn segmentSumThreadsForSegments(segments: u64) u32 {
    return geometry_mod.threadsForExtent(segments, segment_sum_thread_caps);
}

pub fn segmentSumThreadCandidatesForSegments(segments: u64) geometry_mod.Thread1DCandidates {
    return geometry_mod.threadCandidatesForExtent(segments, segment_sum_thread_caps);
}

pub fn segmentSumInstanceTarget(allocator: std.mem.Allocator, instance: SegmentSum) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy.kernel.segmented.segment_sum{d}x{d}_{s}_{d}_{s}",
        .{
            instance.segments,
            instance.total,
            instance.granularity.name(),
            instance.threads,
            instance.dtype.name(),
        },
    );
}

pub fn segmentSumInstanceEntryName(allocator: std.mem.Allocator, instance: SegmentSum) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy_kernel_segmented_segment_sum{d}x{d}_{s}_{d}_{s}",
        .{
            instance.segments,
            instance.total,
            instance.granularity.name(),
            instance.threads,
            instance.dtype.name(),
        },
    );
}

pub fn segmentSumFamilyTarget(allocator: std.mem.Allocator, instance: SegmentSum) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy.kernel.segmented.segment_sum_family_{s}_{d}_{s}",
        .{ instance.granularity.name(), instance.threads, instance.dtype.name() },
    );
}

pub fn segmentSumFamilyEntryName(allocator: std.mem.Allocator, instance: SegmentSum) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy_kernel_segmented_segment_sum_family_{s}_{d}_{s}",
        .{ instance.granularity.name(), instance.threads, instance.dtype.name() },
    );
}

pub fn segmentSumTuningExtents(instance: SegmentSum) [2]u64 {
    return .{ instance.segments, instance.total };
}

pub fn segmentSumTuningOperation(instance: SegmentSum) entry.Operation {
    _ = instance;
    return .{ .segmented = .segment_sum };
}

pub fn segmentSumFamilyTuningKey(
    backing_allocator: std.mem.Allocator,
    device_fingerprint: u64,
    instance: SegmentSum,
) !tuning.FamilyTuningKey {
    const family_fingerprint = try segmentSumFamilyFingerprint(backing_allocator, instance);
    const extents = segmentSumTuningExtents(instance);
    return tuning.FamilyTuningKey.init(
        device_fingerprint,
        family_fingerprint,
        entry.operationFingerprint(segmentSumTuningOperation(instance)),
        instance.dtype,
        segment_sum_family_version,
        extents[0..],
    ) orelse unreachable;
}

pub fn segmentSumRuntimeArguments(instance: SegmentSum) ![2]gpu_abi.ScalarArgument {
    return .{
        .{ .i32 = @intCast(try runtimeExtentArgument(instance.segments)) },
        .{ .i32 = @intCast(try runtimeExtentArgument(instance.total)) },
    };
}

pub fn segmentSumShapeProfileDimensions(
    instance: SegmentSum,
) [2]artifact_product.KernelCallShapeProfileDimension {
    const bounds = segmentSumRuntimeExtentBounds();
    return .{
        .{ .name = instance.segment_axis, .runtime_scalar_argument_index = 0, .bounds = bounds },
        .{ .name = instance.element_axis, .runtime_scalar_argument_index = 1, .bounds = bounds },
    };
}

fn segmentSumRuntimeExtentBounds() shape.Bounds {
    return .{ .min = 1, .max = extent_mod.runtime_extent_max };
}

fn segmentSumDerivedLaunch(instance: SegmentSum) !artifact_product.KernelCallLaunch {
    if (instance.threads == 0) return error.KernelLibraryLaunchThreadgroupMustBeNonzero;
    if (!segmentSumGranularityValid(instance.granularity, instance.threads)) {
        return error.UnsupportedGranularity;
    }
    const divisor = switch (instance.granularity) {
        .thread => instance.threads,
        .warp => instance.threads / segment_sum_warp_size,
    };
    return .{ .derived = .{
        .grid = .{
            .{ .runtime_i32_ceil_div = .{ .argument_index = 0, .divisor = divisor } },
            .{ .fixed = 1 },
            .{ .fixed = 1 },
        },
        .threadgroup = .{ instance.threads, 1, 1 },
    } };
}

pub fn createSegmentSumFamilyArtifact(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: SegmentSum,
    options: entry.ArtifactOptions,
) !kernel.OwnedKernelCallArtifact {
    const target = try segmentSumFamilyTarget(allocator, instance);
    defer allocator.free(target);
    const entry_name = try segmentSumFamilyEntryName(allocator, instance);
    defer allocator.free(entry_name);
    const family_fingerprint = options.shape_family_fingerprint orelse
        try segmentSumFamilyFingerprint(allocator, instance);
    const shape_profile_dimensions = segmentSumShapeProfileDimensions(instance);
    const shape_profile = options.shape_profile orelse artifact_product.KernelCallShapeProfile{
        .name = "segment_sum",
        .fingerprint = family_fingerprint,
        .dimensions = shape_profile_dimensions[0..],
    };

    var graph = switch (instance.dtype) {
        .f32 => try SegmentSumRuntimeFamilyF32.buildNamed(
            allocator,
            options.limits,
            entry_name,
            instance,
        ),
        .f16 => try SegmentSumRuntimeFamilyF16.buildNamed(
            allocator,
            options.limits,
            entry_name,
            instance,
        ),
        else => return error.UnsupportedDType,
    };
    defer graph.deinit();
    return kernel.createKernelCallArtifact(allocator, handle, &graph, .{
        .target = target,
        .version = segment_sum_family_version,
        .format = options.format,
        .kernel_plan = options.kernel_plan,
        .compile_failure = options.compile_failure,
        .element_count_argument = options.element_count_argument,
        .shape_family_fingerprint = family_fingerprint,
        .shape_profile = shape_profile,
        .launch = options.launch orelse try segmentSumDerivedLaunch(instance),
        .runtime_scalar_argument_count = if (options.runtime_scalar_argument_count == 0)
            2
        else
            options.runtime_scalar_argument_count,
        .static_arguments = options.static_arguments,
    });
}

pub fn segmentSumFamilyFingerprint(
    backing_allocator: std.mem.Allocator,
    instance: SegmentSum,
) !u64 {
    var family = try segmentSumShapeFamily(backing_allocator, instance);
    defer family.deinit();
    return shape.fingerprint(family);
}

pub fn segmentSumShapeFamily(
    backing_allocator: std.mem.Allocator,
    instance: SegmentSum,
) !shape.Family {
    var builder = try shape.Builder.init(backing_allocator, "segment_sum");
    errdefer builder.deinit();

    const segments = try builder.symbol(instance.segment_axis);
    const elements = try builder.symbol(instance.element_axis);

    const segments_expr = try builder.symbolExpression(segments);
    const elements_expr = try builder.symbolExpression(elements);
    const one_expr = builder.constantExpression(1);
    const offsets_expr = try builder.addExpression(segments_expr, one_expr);

    _ = try builder.tensor("data", &.{elements_expr});
    _ = try builder.tensor("offsets", &.{offsets_expr});
    _ = try builder.tensor("out", &.{segments_expr});
    try builder.assumeBounds(segments_expr, segmentSumRuntimeExtentBounds());
    try builder.assumeBounds(elements_expr, segmentSumRuntimeExtentBounds());

    return builder.finish();
}

pub fn segmentSumFamilySpecialization(
    backing_allocator: std.mem.Allocator,
    instance: SegmentSum,
) !entry.OwnedSpecialization {
    var owned = entry.OwnedSpecialization.init(backing_allocator);
    errdefer owned.deinit();
    const lifetime_allocator = owned.allocator();

    const inputs = try lifetime_allocator.alloc(entry.Shape, 2);
    inputs[0] = try entry.runtimeShape1D(lifetime_allocator, instance.element_axis, instance.total);
    inputs[1] = try entry.runtimeShape1D(
        lifetime_allocator,
        instance.segment_axis,
        instance.segments + 1,
    );

    const outputs = try lifetime_allocator.alloc(entry.Shape, 1);
    outputs[0] = try entry.runtimeShape1D(
        lifetime_allocator,
        instance.segment_axis,
        instance.segments,
    );

    owned.value = .{
        .dtype = instance.dtype,
        .operation = .{ .segmented = .segment_sum },
        .inputs = inputs,
        .outputs = outputs,
        .schedule = try entry.runtimeThreadBlocks1D(
            lifetime_allocator,
            instance.segment_axis,
            instance.launchExtent(),
            instance.threads,
        ),
    };
    owned.value.launch = owned.value.schedule.?.launch();
    var family = try segmentSumShapeFamily(backing_allocator, instance);
    errdefer family.deinit();
    try owned.takeShapeFamily(&family);
    return owned;
}

fn segmentSumSpecialization(comptime spec: SegmentSum) entry.Specialization {
    return .{
        .dtype = spec.dtype,
        .operation = .{ .segmented = .segment_sum },
        .inputs = &.{
            entry.shape1D(spec.element_axis, spec.total),
            entry.shape1D(spec.segment_axis, spec.segments + 1),
        },
        .outputs = &.{entry.shape1D(spec.segment_axis, spec.segments)},
        .launch = entry.launch1D(ceilDivComptime(spec.segments, spec.threads), spec.threads),
        .schedule = entry.threadBlocks1D(spec.segment_axis, spec.segments, spec.threads),
    };
}

fn ceilDivComptime(comptime numerator: u64, comptime denominator: u32) u32 {
    return @intCast(numerator / denominator + @as(u64, @intFromBool(numerator % denominator != 0)));
}

fn segmentSumProgram(comptime spec: SegmentSum) type {
    const Body = struct {
        fn run(k: anytype, args: anytype) !void {
            try segmentSumBody(k, spec, args);
        }
    };

    return kernel.logical.Program(.{
        .name = std.fmt.comptimePrint(
            "accy_kernel_segmented_segment_sum{}x{}_{s}_{}_{s}",
            .{
                spec.segments,
                spec.total,
                spec.granularity.name(),
                spec.threads,
                spec.dtype.name(),
            },
        ),
        .parameters = .{
            .dst = kernel.dynamicBuffer(spec.dtype),
            .data = kernel.dynamicBuffer(spec.dtype),
            .offsets = kernel.dynamicBuffer(.i32),
        },
        .body = Body.run,
    }).withSchedule(kernel.logical.schedule.threadBlocks(.{ .x = spec.threads }));
}

pub fn segmentSumF32(comptime spec: SegmentSum) type {
    return entry.Entry(segmentSumProgram(spec), .{
        .target = std.fmt.comptimePrint(
            "accy.kernel.segmented.segment_sum{}x{}_{s}_{}_{s}",
            .{
                spec.segments,
                spec.total,
                spec.granularity.name(),
                spec.threads,
                spec.dtype.name(),
            },
        ),
        .layer = .logical,
        .category = .segmented,
        .specialization = segmentSumSpecialization(spec),
    });
}

pub const segment_sum_4_f32 = SegmentSum{ .segments = 4, .total = 16, .threads = 4 };
pub const SegmentSum4F32 = segmentSumF32(segment_sum_4_f32);

fn segmentSumCatalogWorkspaceWitness(
    comptime granularity: SegmentSumGranularity,
    handle: kernel.BackendHandle,
    check_values: bool,
) !void {
    const allocator = std.testing.allocator;
    const catalog = @import("catalog/root.zig");
    const choir = @import("accy_choir");
    const executable = @import("../../executable/root.zig");
    const instance = SegmentSum{
        .segments = 5,
        .total = 80,
        .granularity = granularity,
        .threads = if (granularity == .thread) 2 else 64,
    };
    var descriptor = (try catalog.selectOwned(allocator, .{ .segmented = .{
        .dtype = instance.dtype,
        .kind = .segment_sum,
        .segments = instance.segments,
        .total = instance.total,
        .schedule = if (granularity == .thread) .{ .thread_blocks = instance.threads } else .{ .warp_blocks = instance.threads },
    } })) orelse return error.TestExpectedSegmentSumDescriptor;
    defer descriptor.deinit();
    var call_artifact = try catalog.createOwnedKernelCallArtifact(allocator, handle, descriptor, .{
        .limits = .testing,
        .format = .cuda_ptx,
    });
    defer call_artifact.deinit();
    const registry = call_artifact.registry();
    var builder = try choir.SemanticBuilder.init(allocator, choir.SemanticBuilder.ContextLimits.standard);
    errdefer builder.deinit();
    const input_type = try builder.tensor(.f32, &.{@intCast(instance.total)});
    const offsets_type = try builder.tensor(.i32, &.{@intCast(instance.segments + 1)});
    const output_type = try builder.tensor(.f32, &.{@intCast(instance.segments)});
    var function = try builder.beginFunction("segment_sum_catalog_workspace", &.{ input_type, offsets_type }, &.{output_type});
    const call = try function.kernelCall(&.{ function.parameter(0), function.parameter(1) }, &.{output_type}, .{
        .target = descriptor.descriptor.metadata.target,
        .version = descriptor.descriptor.metadata.version,
    });
    const arguments = try segmentSumRuntimeArguments(instance);
    const defaults = @import("../../preparation/root.zig").call.catalogCallScalars(arguments.len, arguments);
    try choir.dialect.AccyDialect.setKernelCallRuntimeScalars(builder.module.?.ctx, call.op, &defaults);
    try function.return_(&.{call.getFirstResult()});
    try function.finish();
    const module = try builder.finish();
    const options = executable.FragmentCompilerOptions{ .artifact_format = .cuda_ptx, .kernel_call_registry = &registry };
    const compiled = try executable.compileFragmentFromSemanticModule(allocator, handle, module, options);
    const fragment = try executable.loadFragment(allocator, handle, compiled, options);
    defer fragment.deinit();
    var workspace = try executable.Workspace.init(fragment, allocator, .single, .copied);
    defer workspace.deinit();
    var data: [instance.total]f32 = undefined;
    for (&data, 0..) |*value, index| value.* = @as(f32, @floatFromInt(index % 13)) - 5;
    var offsets = [_]i32{ -2, 35, 35, 99, 70, 80 };
    var expected: [instance.segments]f32 = @splat(0);
    for (&expected, 0..) |*sum, segment| {
        const end: usize = @intCast(std.math.clamp(offsets[segment + 1], 0, instance.total));
        const begin: usize = @intCast(@min(std.math.clamp(offsets[segment], 0, instance.total), end));
        for (data[begin..end]) |value| sum.* += value;
    }
    const inputs = &.{ std.mem.sliceAsBytes(&data), std.mem.sliceAsBytes(&offsets) };
    var output: [instance.segments]f32 = @splat(-99);
    switch (try executable.invoke(&workspace, inputs, &.{std.mem.sliceAsBytes(&output)})) {
        .completed => {},
        .overload => return error.ExecutionOverloaded,
    }
    if (check_values) try std.testing.expectEqualSlices(f32, &expected, &output);
    const default_output = output;
    {
        const ticket = workspace.acquire().ready;
        defer ticket.deinit();
        var unsigned_segments = arguments;
        unsigned_segments[0] = .{ .u32 = instance.segments };
        try std.testing.expectError(error.LaunchArgumentMismatch, call_artifact.entry().launch.derived.geometry(&unsigned_segments));
        try std.testing.expectError(error.InvalidControl, workspace.program.kernel_abis[0].abi.validateScalars(&unsigned_segments));
        try std.testing.expectError(error.LaunchArgumentMismatch, ticket.bindScalars(0, &unsigned_segments));
        try ticket.bindScalars(0, &arguments);
        try ticket.run(inputs, &.{std.mem.sliceAsBytes(&output)});
        if (check_values) {
            try std.testing.expectEqualSlices(f32, &expected, &output);
            try std.testing.expectEqualSlices(f32, &default_output, &output);
        }
    }
    {
        const ticket = workspace.acquire().ready;
        defer ticket.deinit();
        var unsigned_total = arguments;
        unsigned_total[1] = .{ .u32 = instance.total };
        try std.testing.expectError(error.InvalidControl, workspace.program.kernel_abis[0].abi.validateScalars(&unsigned_total));
        try ticket.bindScalars(0, &unsigned_total);
        try std.testing.expectError(error.LaunchArgumentMismatch, ticket.run(inputs, &.{std.mem.sliceAsBytes(&output)}));
    }
}

fn segmentSumRecordingWorkspaceWitness(comptime granularity: SegmentSumGranularity) !void {
    var state = gpu.recording.BackendState{ .allocator = std.testing.allocator, .kind = .cuda, .format = .cuda_ptx };
    try segmentSumCatalogWorkspaceWitness(granularity, state.handle(), false);
    try std.testing.expectEqual(@as(usize, 2), state.launch_count);
    try std.testing.expectEqual([3]u32{ 3, 1, 1 }, state.last_launch_grid);
}
