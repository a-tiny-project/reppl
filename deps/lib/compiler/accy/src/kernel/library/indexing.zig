const std = @import("std");
const indexing_law = @import("../../indexing.zig");
const indexing_body = @import("../indexing.zig");
pub const add_threads_attr_name = indexing_body.add_threads_attr_name;
const gpu_abi = @import("gpu_abi");

const artifact_product = @import("../../artifact/model/root.zig");
const shape = @import("accy_choir").shape;
const entry = @import("entry.zig");
const extent_mod = @import("extent.zig");
const geometry_mod = @import("geometry.zig");
const kernel = @import("../root.zig");
const tuning = @import("tuning.zig");

const DType = gpu_abi.DType;
const runtimeExtentArgument = extent_mod.runtimeExtentArgument;

fn buildIndexingGraph(
    allocator: std.mem.Allocator,
    limits: kernel.Limits,
    name: []const u8,
    params: []const kernel.Param,
    threads: u32,
    context: anytype,
    comptime body: anytype,
) !kernel.program.Program {
    var builder = try kernel.Builder.init(allocator, limits, name, params);
    errdefer builder.deinit();
    var logical = kernel.logical.wrap(
        &builder,
        kernel.logical.schedule.threadBlocks(.{ .x = threads }),
    );
    try body(&logical, context);
    try builder.return_();
    return builder.finish();
}

fn emitRuntimeGather(k: anytype, instance: Gather) !void {
    const element = try k.globalId(.x);
    const total = try k.castIndex(k.argument(7));
    try k.guardDo(try k.compare(.ult, element, total), .{
        .element = element,
        .dtype = instance.dtype,
        .index_dtype = instance.index_dtype,
        .layout = indexing_body.Layout{
            .outer = try k.castIndex(k.argument(3)),
            .n = try k.castIndex(k.argument(4)),
            .u = try k.castIndex(k.argument(5)),
            .inner = try k.castIndex(k.argument(6)),
        },
        .dst = k.argument(0),
        .data = k.argument(1),
        .indices = k.argument(2),
    }, struct {
        fn emit(inner: anytype, ctx: anytype) !void {
            const source = try indexing_body.gatherSourceIndex(
                inner,
                ctx.element,
                ctx.indices,
                ctx.index_dtype,
                ctx.layout,
            );
            try indexing_body.copyElement(inner, ctx.data, ctx.dst, source, ctx.element);
        }
    }.emit);
}

pub const Gather = struct {
    batches: u64 = 1,
    outer: u64 = 1,
    axis_size: u64,
    gathered: u64,
    inner: u64 = 1,
    dtype: DType = .f32,
    index_dtype: DType = .i32,
    threads: u32 = 256,
    batch_axis: []const u8 = "p",
    outer_axis: []const u8 = "o",
    source_axis: []const u8 = "s",
    gathered_axis: []const u8 = "g",
    inner_axis: []const u8 = "i",

    pub fn geometry(self: Gather) !indexing_law.Geometry {
        return indexing_law.Geometry.grouped(
            self.batches,
            self.outer,
            self.axis_size,
            self.inner,
            self.gathered,
        );
    }

    pub fn total(self: Gather) u64 {
        return self.batches * self.outer * self.gathered * self.inner;
    }
};

pub const gather_family_version: u32 = 2;
pub const gather_runtime_scalar_count: u32 = 6;
const gather_thread_caps = geometry_mod.ThreadCaps1D{};

pub fn gatherDTypeSupported(_: DType) bool {
    return true;
}

fn gatherSourceIndexValue(
    k: anytype,
    indices: anytype,
    element: kernel.Value,
    outer: kernel.Value,
    n: kernel.Value,
    u: kernel.Value,
    inner: kernel.Value,
) !kernel.Value {
    return indexing_body.gatherSourceIndex(
        k,
        element,
        indices.raw(),
        @TypeOf(indices).element_dtype,
        .{ .outer = outer, .n = n, .u = u, .inner = inner },
    );
}

fn gather_body_each(k: anytype, index: kernel.Index1D, ctx: anytype) !void {
    const layout = try indexing_body.staticLayout(k, try ctx.spec.geometry());
    const source = try indexing_body.gatherSourceIndex(
        k,
        index.index,
        ctx.args.param(.indices).raw(),
        ctx.spec.index_dtype,
        layout,
    );
    try indexing_body.copyElement(k, ctx.args.param(.data).raw(), ctx.args.param(.dst).raw(), source, index.index);
}

fn gatherBody(k: anytype, spec: Gather, args: anytype) !void {
    if (spec.index_dtype != @TypeOf(args.param(.indices)).element_dtype) {
        return error.IndexDTypeUnsupported;
    }
    _ = try k.forEach1D(
        spec.gathered_axis,
        spec.total(),
        .{ .spec = spec, .args = args },
        gather_body_each,
    );
}

fn gather_runtime_body_active(k: anytype, ctx: anytype) !void {
    const source = try gatherSourceIndexValue(
        k,
        ctx.args.param(.indices),
        ctx.element,
        ctx.outer,
        ctx.axis_size,
        ctx.gathered,
        ctx.inner_extent,
    );
    try indexing_body.copyElement(k, ctx.args.param(.data).raw(), ctx.args.param(.dst).raw(), source, ctx.element);
}

fn gatherRuntimeBody(k: anytype, spec: Gather, args: anytype) !void {
    if (spec.index_dtype != @TypeOf(args.param(.indices)).element_dtype) {
        return error.IndexDTypeUnsupported;
    }
    const element = try k.globalId(.x);
    const total = try k.castIndex(args.param(.total).raw());
    try k.guardDo(try k.compare(.ult, element, total), .{
        .args = args,
        .element = element,
        .dtype = spec.dtype,
        .outer = try k.castIndex(args.param(.outer).raw()),
        .axis_size = try k.castIndex(args.param(.axis_size).raw()),
        .gathered = try k.castIndex(args.param(.gathered).raw()),
        .inner_extent = try k.castIndex(args.param(.inner).raw()),
    }, gather_runtime_body_active);
}

fn gatherFamilySchedule(instance: Gather) kernel.logical.schedule.ThreadBlocks {
    return kernel.logical.schedule.threadBlocks(.{ .x = instance.threads });
}

fn gatherFamily(comptime dtype: DType) type {
    return kernel.logical.Family(.{
        .name = std.fmt.comptimePrint("accy_kernel_indexing_gather_{s}", .{dtype.name()}),
        .parameters = .{
            .dst = kernel.dynamicBuffer(dtype),
            .data = kernel.dynamicBuffer(dtype),
            .indices = kernel.dynamicBuffer(.i32),
        },
        .Instance = Gather,
        .schedule = gatherFamilySchedule,
        .body = gatherBody,
    });
}

fn gatherRuntimeFamily(comptime dtype: DType) type {
    return kernel.logical.Family(.{
        .name = std.fmt.comptimePrint("accy_kernel_indexing_gather_runtime_{s}", .{dtype.name()}),
        .parameters = .{
            .dst = kernel.dynamicBuffer(dtype),
            .data = kernel.dynamicBuffer(dtype),
            .indices = kernel.dynamicBuffer(.i32),
            .outer = kernel.scalar(.u32),
            .axis_size = kernel.scalar(.u32),
            .gathered = kernel.scalar(.u32),
            .inner = kernel.scalar(.u32),
            .total = kernel.scalar(.u32),
            .batches = kernel.scalar(.u32),
        },
        .Instance = Gather,
        .schedule = gatherFamilySchedule,
        .body = gatherRuntimeBody,
    });
}

pub const GatherFamilyF32 = gatherFamily(.f32);
pub const GatherFamilyF16 = gatherFamily(.f16);
pub const GatherRuntimeFamilyF32 = gatherRuntimeFamily(.f32);
pub const GatherRuntimeFamilyF16 = gatherRuntimeFamily(.f16);

pub fn gatherThreadsForTotal(total: u64) u32 {
    return geometry_mod.threadsForExtent(total, gather_thread_caps);
}

pub fn gatherThreadCandidatesForTotal(total: u64) geometry_mod.Thread1DCandidates {
    return geometry_mod.threadCandidatesForExtent(total, gather_thread_caps);
}

pub fn gatherInstanceTarget(allocator: std.mem.Allocator, instance: Gather) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy.kernel.indexing.gather{d}x{d}x{d}x{d}_{d}_{s}_p{d}_{s}",
        .{
            instance.outer,
            instance.axis_size,
            instance.gathered,
            instance.inner,
            instance.threads,
            instance.dtype.name(),
            instance.batches,
            instance.index_dtype.name(),
        },
    );
}

pub fn gatherInstanceEntryName(allocator: std.mem.Allocator, instance: Gather) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy_kernel_indexing_gather{d}x{d}x{d}x{d}_{d}_{s}_p{d}_{s}",
        .{
            instance.outer,
            instance.axis_size,
            instance.gathered,
            instance.inner,
            instance.threads,
            instance.dtype.name(),
            instance.batches,
            instance.index_dtype.name(),
        },
    );
}

pub fn gatherFamilyTarget(allocator: std.mem.Allocator, instance: Gather) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy.kernel.indexing.gather_family_{d}_{s}_{s}",
        .{ instance.threads, instance.dtype.name(), instance.index_dtype.name() },
    );
}

pub fn gatherFamilyEntryName(allocator: std.mem.Allocator, instance: Gather) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy_kernel_indexing_gather_family_{d}_{s}_{s}",
        .{ instance.threads, instance.dtype.name(), instance.index_dtype.name() },
    );
}

pub fn gatherTuningExtents(instance: Gather) [5]u64 {
    return .{
        instance.batches,
        instance.outer,
        instance.axis_size,
        instance.gathered,
        instance.inner,
    };
}

pub fn gatherTuningOperation(instance: Gather) entry.Operation {
    _ = instance;
    return .{ .indexing = .gather };
}

pub fn gatherFamilyTuningKey(
    backing_allocator: std.mem.Allocator,
    device_fingerprint: u64,
    instance: Gather,
) !tuning.FamilyTuningKey {
    const family_fingerprint = try gatherFamilyFingerprint(backing_allocator, instance);
    const extents = gatherTuningExtents(instance);
    return tuning.FamilyTuningKey.init(
        device_fingerprint,
        family_fingerprint,
        entry.operationFingerprint(gatherTuningOperation(instance)),
        instance.dtype,
        gather_family_version,
        extents[0..],
    ) orelse unreachable;
}

pub fn resolveGatherSchedule(
    backing_allocator: std.mem.Allocator,
    reader: tuning.FamilyTuningReader,
    instance: Gather,
) !?u32 {
    const key = try gatherFamilyTuningKey(backing_allocator, reader.device_fingerprint, instance);
    const record = reader.table.find(key) orelse return null;
    const thread_candidates = gatherThreadCandidatesForTotal(instance.total());
    for (thread_candidates.slice()) |threads| {
        var candidate = instance;
        candidate.threads = threads;
        const target = try gatherFamilyTarget(backing_allocator, candidate);
        defer backing_allocator.free(target);
        if (std.mem.eql(u8, target, record.target)) return threads;
    }
    return null;
}

pub fn gatherRuntimeArguments(
    instance: Gather,
) ![gather_runtime_scalar_count]gpu_abi.ScalarArgument {
    const geometry = try instance.geometry();
    try geometry.requireGather();
    _ = try geometry.spans(instance.dtype, instance.index_dtype);
    return .{
        .{ .u32 = try runtimeExtentArgument(instance.outer) },
        .{ .u32 = try runtimeExtentArgument(instance.axis_size) },
        .{ .u32 = try runtimeExtentArgument(instance.gathered) },
        .{ .u32 = try runtimeExtentArgument(instance.inner) },
        .{ .u32 = try runtimeExtentArgument(geometry.gathered_count) },
        .{ .u32 = try runtimeExtentArgument(instance.batches) },
    };
}

pub fn gatherShapeProfileDimensions(
    instance: Gather,
) [gather_runtime_scalar_count]artifact_product.KernelCallShapeProfileDimension {
    const bounds = gatherRuntimeExtentBounds();
    return .{
        .{ .name = instance.outer_axis, .runtime_scalar_argument_index = 0, .bounds = bounds },
        .{ .name = instance.source_axis, .runtime_scalar_argument_index = 1, .bounds = bounds },
        .{ .name = instance.gathered_axis, .runtime_scalar_argument_index = 2, .bounds = bounds },
        .{ .name = instance.inner_axis, .runtime_scalar_argument_index = 3, .bounds = bounds },
        .{ .name = "e", .runtime_scalar_argument_index = 4, .bounds = bounds },
        .{ .name = instance.batch_axis, .runtime_scalar_argument_index = 5, .bounds = bounds },
    };
}

fn gatherRuntimeExtentBounds() shape.Bounds {
    return .{ .min = 1, .max = extent_mod.runtime_extent_max };
}

fn gatherDerivedLaunch(instance: Gather) !artifact_product.KernelCallLaunch {
    if (instance.threads == 0) return error.KernelLibraryLaunchThreadgroupMustBeNonzero;
    return .{ .derived = .{
        .grid = .{
            .{ .runtime_u32_ceil_div = .{ .argument_index = 4, .divisor = instance.threads } },
            .{ .fixed = 1 },
            .{ .fixed = 1 },
        },
        .threadgroup = .{ instance.threads, 1, 1 },
    } };
}

pub fn createGatherFamilyArtifact(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: Gather,
    options: entry.ArtifactOptions,
) !kernel.OwnedKernelCallArtifact {
    const caps = try handle.queryCapabilities();
    const format = options.format orelse caps.defaultArtifactFormat(
        handle.backendKind() orelse caps.identity.backend,
    ) orelse return error.UnsupportedOperation;
    try indexing_law.requireIndexTarget(
        instance.index_dtype,
        caps.supportsDType(instance.index_dtype),
        format,
    );
    const target = try gatherFamilyTarget(allocator, instance);
    defer allocator.free(target);
    const entry_name = try gatherFamilyEntryName(allocator, instance);
    defer allocator.free(entry_name);
    const family_fingerprint = options.shape_family_fingerprint orelse
        try gatherFamilyFingerprint(allocator, instance);
    const shape_profile_dimensions = gatherShapeProfileDimensions(instance);
    const shape_profile = options.shape_profile orelse artifact_product.KernelCallShapeProfile{
        .name = "gather",
        .fingerprint = family_fingerprint,
        .dimensions = shape_profile_dimensions[0..],
    };

    const geometry = try instance.geometry();
    try geometry.requireGather();
    _ = try geometry.spans(instance.dtype, instance.index_dtype);
    const params = [_]kernel.Param{
        kernel.dynamicBuffer(instance.dtype), kernel.dynamicBuffer(instance.dtype),
        kernel.dynamicBuffer(
            instance.index_dtype,
        ),
        kernel.scalar(
            .u32,
        ),
        kernel.scalar(.u32),                  kernel.scalar(.u32),
        kernel.scalar(
            .u32,
        ),
        kernel.scalar(.u32),                  kernel.scalar(.u32),
    };
    var graph = try buildIndexingGraph(
        allocator,
        options.limits,
        entry_name,
        &params,
        instance.threads,
        instance,
        emitRuntimeGather,
    );
    defer graph.deinit();
    return kernel.createKernelCallArtifact(allocator, handle, &graph, .{
        .target = target,
        .version = gather_family_version,
        .format = options.format,
        .kernel_plan = options.kernel_plan,
        .compile_failure = options.compile_failure,
        .element_count_argument = options.element_count_argument,
        .shape_family_fingerprint = family_fingerprint,
        .shape_profile = shape_profile,
        .launch = options.launch orelse try gatherDerivedLaunch(instance),
        .runtime_scalar_argument_count = if (options.runtime_scalar_argument_count == 0)
            gather_runtime_scalar_count
        else
            options.runtime_scalar_argument_count,
        .static_arguments = options.static_arguments,
    });
}

pub fn gatherFamilyFingerprint(backing_allocator: std.mem.Allocator, instance: Gather) !u64 {
    var family = try gatherShapeFamily(backing_allocator, instance);
    defer family.deinit();
    return shape.fingerprint(family);
}

pub fn gatherShapeFamily(backing_allocator: std.mem.Allocator, instance: Gather) !shape.Family {
    const family_name = try std.fmt.allocPrint(
        backing_allocator,
        "gather_{s}",
        .{instance.index_dtype.name()},
    );
    defer backing_allocator.free(family_name);
    var builder = try shape.Builder.init(backing_allocator, family_name);
    errdefer builder.deinit();

    const batch = try builder.symbol(instance.batch_axis);
    const batch_expr = try builder.symbolExpression(batch);
    const outer = try builder.symbol(instance.outer_axis);
    const source = try builder.symbol(instance.source_axis);
    const gathered = try builder.symbol(instance.gathered_axis);
    const inner = try builder.symbol(instance.inner_axis);

    const outer_expr = try builder.symbolExpression(outer);
    const source_expr = try builder.symbolExpression(source);
    const gathered_expr = try builder.symbolExpression(gathered);
    const inner_expr = try builder.symbolExpression(inner);

    _ = try builder.tensor("data", &.{ batch_expr, outer_expr, source_expr, inner_expr });
    _ = try builder.tensor("indices", &.{ batch_expr, gathered_expr });
    _ = try builder.tensor("out", &.{ batch_expr, outer_expr, gathered_expr, inner_expr });
    try builder.assumeBounds(batch_expr, gatherRuntimeExtentBounds());
    try builder.assumeBounds(outer_expr, gatherRuntimeExtentBounds());
    try builder.assumeBounds(source_expr, gatherRuntimeExtentBounds());
    try builder.assumeBounds(gathered_expr, gatherRuntimeExtentBounds());
    try builder.assumeBounds(inner_expr, gatherRuntimeExtentBounds());

    return builder.finish();
}

pub fn gatherFamilySpecialization(
    backing_allocator: std.mem.Allocator,
    instance: Gather,
) !entry.OwnedSpecialization {
    const geometry = try instance.geometry();
    try geometry.requireGather();
    _ = try geometry.spans(instance.dtype, instance.index_dtype);
    var owned = entry.OwnedSpecialization.init(backing_allocator);
    errdefer owned.deinit();
    const arena = owned.allocator();
    const inputs = try arena.alloc(entry.Shape, 2);
    inputs[0] = try entry.runtimeShape(arena, &.{
        .{ .name = instance.batch_axis, .extent = instance.batches },
        .{ .name = instance.outer_axis, .extent = instance.outer },
        .{ .name = instance.source_axis, .extent = instance.axis_size },
        .{ .name = instance.inner_axis, .extent = instance.inner },
    });
    inputs[1] = try entry.runtimeShape2D(
        arena,
        instance.batch_axis,
        instance.batches,
        instance.gathered_axis,
        instance.gathered,
    );
    const outputs = try arena.alloc(entry.Shape, 1);
    outputs[0] = try entry.runtimeShape(arena, &.{
        .{ .name = instance.batch_axis, .extent = instance.batches },
        .{ .name = instance.outer_axis, .extent = instance.outer },
        .{ .name = instance.gathered_axis, .extent = instance.gathered },
        .{ .name = instance.inner_axis, .extent = instance.inner },
    });
    const parameters = try arena.alloc(entry.StaticParameter, 1);
    parameters[0] = .{ .name = "index_dtype", .value = @backingInt(instance.index_dtype) };
    owned.value = .{
        .dtype = instance.dtype,
        .operation = .{ .indexing = .gather },
        .inputs = inputs,
        .outputs = outputs,
        .static_parameters = parameters,
        .schedule = try entry.runtimeThreadBlocks1D(
            arena,
            "e",
            geometry.gathered_count,
            instance.threads,
        ),
    };
    owned.value.launch = owned.value.schedule.?.launch();
    var family = try gatherShapeFamily(backing_allocator, instance);
    errdefer family.deinit();
    try owned.takeShapeFamily(&family);
    return owned;
}

fn gatherSpecialization(comptime spec: Gather) entry.Specialization {
    return .{
        .dtype = spec.dtype,
        .operation = .{ .indexing = .gather },
        .inputs = &.{
            .{ .axes = &.{
                .{
                    .name = spec.batch_axis,
                    .extent = spec.batches,
                },
                .{ .name = spec.outer_axis, .extent = spec.outer },
                .{
                    .name = spec.source_axis,
                    .extent = spec.axis_size,
                },
                .{ .name = spec.inner_axis, .extent = spec.inner },
            } },
            entry.shape2D(spec.batch_axis, spec.batches, spec.gathered_axis, spec.gathered),
        },
        .outputs = &.{.{ .axes = &.{
            .{
                .name = spec.batch_axis,
                .extent = spec.batches,
            },
            .{ .name = spec.outer_axis, .extent = spec.outer },
            .{
                .name = spec.gathered_axis,
                .extent = spec.gathered,
            },
            .{ .name = spec.inner_axis, .extent = spec.inner },
        } }},
        .static_parameters = &.{.{ .name = "index_dtype", .value = @backingInt(spec.index_dtype) }},
        .launch = entry.launch1D(ceilDivComptime(spec.total(), spec.threads), spec.threads),
        .schedule = entry.threadBlocks1D("e", spec.total(), spec.threads),
    };
}

fn ceilDivComptime(comptime numerator: u64, comptime denominator: u32) u32 {
    return @intCast(numerator / denominator + @as(u64, @intFromBool(numerator % denominator != 0)));
}

fn gatherProgram(comptime spec: Gather) type {
    const Body = struct {
        fn run(k: anytype, args: anytype) !void {
            try gatherBody(k, spec, args);
        }
    };

    return kernel.logical.Program(.{
        .name = std.fmt.comptimePrint(
            "accy_kernel_indexing_gather{}x{}x{}x{}_{}_{s}_p{d}_{s}",
            .{
                spec.outer,
                spec.axis_size,
                spec.gathered,
                spec.inner,
                spec.threads,
                spec.dtype.name(),
                spec.batches,
                spec.index_dtype.name(),
            },
        ),
        .parameters = .{
            .dst = kernel.dynamicBuffer(spec.dtype),
            .data = kernel.dynamicBuffer(spec.dtype),
            .indices = kernel.dynamicBuffer(spec.index_dtype),
        },
        .body = Body.run,
    }).withSchedule(kernel.logical.schedule.threadBlocks(.{ .x = spec.threads }));
}

pub fn gatherF32(comptime spec: Gather) type {
    return entry.Entry(gatherProgram(spec), .{
        .target = std.fmt.comptimePrint(
            "accy.kernel.indexing.gather{}x{}x{}x{}_{}_{s}_p{d}_{s}",
            .{
                spec.outer,
                spec.axis_size,
                spec.gathered,
                spec.inner,
                spec.threads,
                spec.dtype.name(),
                spec.batches,
                spec.index_dtype.name(),
            },
        ),
        .version = gather_family_version,
        .layer = .logical,
        .category = .indexing,
        .specialization = gatherSpecialization(spec),
    });
}

pub const gather_8_f32 = Gather{ .axis_size = 8, .gathered = 8, .threads = 8 };
pub const Gather8F32 = gatherF32(gather_8_f32);

pub const Scatter = struct {
    batches: u64 = 1,
    outer: u64 = 1,
    axis_size: u64,
    updates: u64,
    inner: u64 = 1,
    dtype: DType = .f32,
    index_dtype: DType = .i32,
    threads: u32 = 256,
    batch_axis: []const u8 = "p",
    outer_axis: []const u8 = "o",
    source_axis: []const u8 = "s",
    update_axis: []const u8 = "u",
    inner_axis: []const u8 = "i",

    fn form(self: Scatter) ScatterAdd {
        return .{
            .batches = self.batches,
            .outer = self.outer,
            .axis_size = self.axis_size,
            .updates = self.updates,
            .inner = self.inner,
            .dtype = self.dtype,
            .index_dtype = self.index_dtype,
            .threads = self.threads,
            .batch_axis = self.batch_axis,
            .outer_axis = self.outer_axis,
            .source_axis = self.source_axis,
            .update_axis = self.update_axis,
            .inner_axis = self.inner_axis,
        };
    }

    pub fn geometry(self: Scatter) !indexing_law.Geometry {
        return self.form().geometry();
    }

    pub fn total(self: Scatter) u64 {
        return self.form().total();
    }
};

pub const scatter_family_version: u32 = 2;
pub const scatter_runtime_scalar_count: u32 = 9;
const scatter_thread_caps = geometry_mod.ThreadCaps1D{};

pub fn scatterInstanceValid(instance: Scatter) bool {
    if (instance.threads == 0) return false;
    const geometry = instance.geometry() catch return false;
    _ = geometry.spans(instance.dtype, instance.index_dtype) catch return false;
    indexing_law.requireWinnerEncoding(geometry.u) catch return false;
    return geometry.data_count != 0;
}

pub fn scatterThreadsForTotal(total: u64) u32 {
    return geometry_mod.threadsForExtent(total, scatter_thread_caps);
}

pub fn scatterThreadCandidatesForTotal(total: u64) geometry_mod.Thread1DCandidates {
    return geometry_mod.threadCandidatesForExtent(total, scatter_thread_caps);
}

pub fn scatterFamilyTarget(allocator: std.mem.Allocator, instance: Scatter) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy.kernel.indexing.scatter_family_{d}_{s}_{s}",
        .{ instance.threads, instance.dtype.name(), instance.index_dtype.name() },
    );
}

pub fn scatterPipelineTarget(allocator: std.mem.Allocator, instance: Scatter) ![]u8 {
    const family = try scatterFamilyTarget(allocator, instance);
    defer allocator.free(family);
    return std.fmt.allocPrint(allocator, "{s}_p{d}_o{d}_n{d}_u{d}_i{d}", .{
        family, instance.batches, instance.outer, instance.axis_size, instance.updates, instance.inner,
    });
}

pub fn scatterFamilyEntryName(allocator: std.mem.Allocator, instance: Scatter) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy_kernel_indexing_scatter_family_{d}_{s}_{s}",
        .{ instance.threads, instance.dtype.name(), instance.index_dtype.name() },
    );
}

pub fn scatterFamilyTuningKey(
    allocator: std.mem.Allocator,
    device: u64,
    instance: Scatter,
) !tuning.FamilyTuningKey {
    const fingerprint = try scatterFamilyFingerprint(allocator, instance);
    const extents = scatterAddTuningExtents(instance.form());
    return tuning.FamilyTuningKey.init(
        device,
        fingerprint,
        entry.operationFingerprint(.{ .indexing = .scatter }),
        instance.dtype,
        scatter_family_version,
        &extents,
    ) orelse unreachable;
}

pub fn resolveScatterSchedule(
    allocator: std.mem.Allocator,
    reader: tuning.FamilyTuningReader,
    instance: Scatter,
) !?u32 {
    const key = try scatterFamilyTuningKey(allocator, reader.device_fingerprint, instance);
    const record = reader.table.find(key) orelse return null;
    const candidates = scatterThreadCandidatesForTotal(instance.total());
    for (candidates.slice()) |threads| {
        var candidate = instance;
        candidate.threads = threads;
        const target = try scatterPipelineTarget(allocator, candidate);
        defer allocator.free(target);
        if (std.mem.eql(u8, target, record.target)) return threads;
    }
    return null;
}

pub fn scatterRuntimeArguments(
    instance: Scatter,
) ![scatter_runtime_scalar_count]gpu_abi.ScalarArgument {
    const geometry = try instance.geometry();
    const shared = try scatterAddRuntimeArguments(instance.form());
    return shared ++ [_]gpu_abi.ScalarArgument{
        .{ .u32 = @intCast(geometry.winnerCount()) },
        .{ .u32 = @intCast(geometry.electionCount()) },
    };
}

pub fn scatterShapeProfileDimensions(
    instance: Scatter,
) [scatter_runtime_scalar_count]artifact_product.KernelCallShapeProfileDimension {
    const bounds = shape.Bounds{ .min = 0, .max = indexing_law.address_element_limit };
    return scatterAddShapeProfileDimensions(instance.form()) ++
        [_]artifact_product.KernelCallShapeProfileDimension{
            .{ .name = "w", .runtime_scalar_argument_index = 7, .bounds = bounds },
            .{ .name = "v", .runtime_scalar_argument_index = 8, .bounds = bounds },
        };
}

pub fn scatterShapeFamily(allocator: std.mem.Allocator, instance: Scatter) !shape.Family {
    return scatterFormShapeFamily(allocator, "scatter", instance.form());
}

pub fn scatterFamilyFingerprint(allocator: std.mem.Allocator, instance: Scatter) !u64 {
    var family = try scatterShapeFamily(allocator, instance);
    defer family.deinit();
    return shape.fingerprint(family);
}

pub fn scatterFamilySpecialization(
    backing_allocator: std.mem.Allocator,
    instance: Scatter,
) !entry.OwnedSpecialization {
    if (!scatterInstanceValid(instance)) return error.InvalidKernelLibraryEntry;
    return scatterFormSpecialization(
        backing_allocator,
        .{ .indexing = .scatter },
        "scatter",
        instance.form(),
    );
}

pub fn createScatterStageArtifact(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: Scatter,
    stage: indexing_body.Stage,
    options: entry.ArtifactOptions,
) !kernel.OwnedKernelCallArtifact {
    if (!scatterInstanceValid(instance)) return error.InvalidKernelLibraryEntry;
    const caps = try handle.queryCapabilities();
    const format = options.format orelse caps.defaultArtifactFormat(
        handle.backendKind() orelse caps.identity.backend,
    ) orelse return error.UnsupportedOperation;
    try indexing_law.requireWinnerElection(format, caps.features.atomic_u32);
    if (std.mem.indexOfScalar(
        indexing_body.Stage,
        indexing_body.setStages(try instance.geometry()),
        stage,
    ) == null) return error.InvalidKernelLibraryEntry;
    const prefix = try scatterFamilyTarget(allocator, instance);
    defer allocator.free(prefix);
    const target = try std.fmt.allocPrint(allocator, "{s}_{s}", .{ prefix, @tagName(stage) });
    defer allocator.free(target);
    const entry_prefix = try scatterFamilyEntryName(allocator, instance);
    defer allocator.free(entry_prefix);
    const name = try std.fmt.allocPrint(allocator, "{s}_{s}", .{ entry_prefix, @tagName(stage) });
    defer allocator.free(name);
    const arguments = try scatterRuntimeArguments(instance);
    const dimensions = scatterShapeProfileDimensions(instance);
    return createStageKernel(allocator, handle, instance.form(), stage, format, options, .{
        .target = target,
        .name = name,
        .version = scatter_family_version,
        .profile_name = "scatter",
        .fingerprint = try scatterFamilyFingerprint(allocator, instance),
        .arguments = &arguments,
        .dimensions = &dimensions,
    });
}

pub fn scatterPipeline(
    backing_allocator: std.mem.Allocator,
    instance: Scatter,
) !artifact_product.OwnedKernelCallPipeline {
    if (!scatterInstanceValid(instance)) return error.InvalidKernelLibraryEntry;
    var owned = artifact_product.OwnedKernelCallPipeline.init(backing_allocator);
    errdefer owned.deinit();
    const arena = owned.allocator();
    const geometry = try instance.geometry();
    const stages = indexing_body.setStages(geometry);
    const prefix = try scatterFamilyTarget(arena, instance);
    const arguments = try scatterRuntimeArguments(instance);
    const intermediates: []const artifact_product.PipelineIntermediate =
        if (geometry.u == 0) &.{} else try arena.dupe(artifact_product.PipelineIntermediate, &.{
            .{ .dtype = .u32, .extent = .{ .forward = 7 } },
        });
    owned.value = try stagePipeline(
        arena,
        try scatterPipelineTarget(arena, instance),
        scatter_family_version,
        prefix,
        stages,
        geometry,
        &arguments,
        intermediates,
    );
    return owned;
}

pub fn scatterAddThreadsForTotal(total: u64) u32 {
    return geometry_mod.threadsForExtent(total, scatter_thread_caps);
}

pub fn scatterAddThreadCandidatesForTotal(total: u64) geometry_mod.Thread1DCandidates {
    return geometry_mod.threadCandidatesForExtent(total, scatter_thread_caps);
}

pub const ScatterAdd = struct {
    batches: u64 = 1,
    outer: u64 = 1,
    axis_size: u64,
    updates: u64,
    inner: u64 = 1,
    dtype: DType = .i32,
    index_dtype: DType = .i32,
    threads: u32 = 256,
    batch_axis: []const u8 = "p",
    outer_axis: []const u8 = "o",
    source_axis: []const u8 = "s",
    update_axis: []const u8 = "u",
    inner_axis: []const u8 = "i",

    pub fn geometry(self: ScatterAdd) !indexing_law.Geometry {
        return indexing_law.Geometry.grouped(
            self.batches,
            self.outer,
            self.axis_size,
            self.inner,
            self.updates,
        );
    }

    pub fn total(self: ScatterAdd) u64 {
        const checked = self.geometry() catch return 0;
        return @max(checked.data_count, checked.gathered_count);
    }
};

pub const scatter_add_family_version: u32 = 4;
pub const scatter_add_runtime_scalar_count: u32 = 7;
pub const ScatterAddResolvedSchedule = struct { threads: u32 };

pub fn scatterAddDTypeSupported(dtype: DType) bool {
    return dtype != .i1;
}

pub fn scatterAddInstanceValid(instance: ScatterAdd) bool {
    if (!scatterAddDTypeSupported(instance.dtype) or instance.threads == 0) return false;
    const geometry = instance.geometry() catch return false;
    _ = geometry.spans(instance.dtype, instance.index_dtype) catch return false;
    return geometry.data_count != 0;
}

pub fn scatterAddFamilyTarget(allocator: std.mem.Allocator, instance: ScatterAdd) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy.kernel.indexing.scatter_add_family_{d}_{s}_{s}",
        .{ instance.threads, instance.dtype.name(), instance.index_dtype.name() },
    );
}

pub fn scatterAddPipelineTarget(allocator: std.mem.Allocator, instance: ScatterAdd) ![]u8 {
    const family = try scatterAddFamilyTarget(allocator, instance);
    defer allocator.free(family);
    return std.fmt.allocPrint(allocator, "{s}_p{d}_o{d}_n{d}_u{d}_i{d}", .{
        family, instance.batches, instance.outer, instance.axis_size, instance.updates, instance.inner,
    });
}

pub fn scatterAddFamilyEntryName(allocator: std.mem.Allocator, instance: ScatterAdd) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy_kernel_indexing_scatter_add_family_{d}_{s}_{s}",
        .{ instance.threads, instance.dtype.name(), instance.index_dtype.name() },
    );
}

fn scatterAddStageTarget(
    allocator: std.mem.Allocator,
    instance: ScatterAdd,
    stage: indexing_body.Stage,
) ![]u8 {
    const prefix = try scatterAddFamilyTarget(allocator, instance);
    defer allocator.free(prefix);
    return std.fmt.allocPrint(allocator, "{s}_{s}", .{ prefix, @tagName(stage) });
}

pub fn scatterAddTuningExtents(instance: ScatterAdd) [5]u64 {
    return .{
        instance.outer,
        instance.axis_size,
        instance.updates,
        instance.inner,
        instance.batches,
    };
}

pub fn scatterAddTuningOperation(instance: ScatterAdd) entry.Operation {
    _ = instance;
    return .{ .indexing = .scatter_add };
}

pub fn scatterAddFamilyTuningKey(
    allocator: std.mem.Allocator,
    device: u64,
    instance: ScatterAdd,
) !tuning.FamilyTuningKey {
    const fingerprint = try scatterAddFamilyFingerprint(allocator, instance);
    const extents = scatterAddTuningExtents(instance);
    return tuning.FamilyTuningKey.init(
        device,
        fingerprint,
        entry.operationFingerprint(scatterAddTuningOperation(instance)),
        instance.dtype,
        scatter_add_family_version,
        &extents,
    ) orelse unreachable;
}

pub fn resolveScatterAddSchedule(
    allocator: std.mem.Allocator,
    reader: tuning.FamilyTuningReader,
    instance: ScatterAdd,
) !?ScatterAddResolvedSchedule {
    const key = try scatterAddFamilyTuningKey(allocator, reader.device_fingerprint, instance);
    const record = reader.table.find(key) orelse return null;
    const candidates = scatterAddThreadCandidatesForTotal(instance.total());
    for (candidates.slice()) |threads| {
        var candidate = instance;
        candidate.threads = threads;
        const target = try scatterAddPipelineTarget(allocator, candidate);
        defer allocator.free(target);
        if (std.mem.eql(u8, target, record.target)) return .{ .threads = threads };
    }
    return null;
}

pub fn scatterAddRuntimeArguments(
    instance: ScatterAdd,
) ![scatter_add_runtime_scalar_count]gpu_abi.ScalarArgument {
    const geometry = try instance.geometry();
    return .{
        .{ .u32 = @intCast(geometry.o) },          .{ .u32 = @intCast(geometry.n) },
        .{ .u32 = @intCast(geometry.u) },          .{ .u32 = @intCast(geometry.i) },
        .{ .u32 = @intCast(geometry.data_count) }, .{ .u32 = @intCast(geometry.gathered_count) },
        .{ .u32 = @intCast(geometry.p) },
    };
}

pub fn scatterAddShapeProfileDimensions(
    instance: ScatterAdd,
) [scatter_add_runtime_scalar_count]artifact_product.KernelCallShapeProfileDimension {
    const bounds = shape.Bounds{ .min = 0, .max = indexing_law.address_element_limit };
    return .{
        .{ .name = instance.outer_axis, .runtime_scalar_argument_index = 0, .bounds = bounds },
        .{ .name = instance.source_axis, .runtime_scalar_argument_index = 1, .bounds = bounds },
        .{ .name = instance.update_axis, .runtime_scalar_argument_index = 2, .bounds = bounds },
        .{ .name = instance.inner_axis, .runtime_scalar_argument_index = 3, .bounds = bounds },
        .{ .name = "d", .runtime_scalar_argument_index = 4, .bounds = bounds },
        .{ .name = "e", .runtime_scalar_argument_index = 5, .bounds = bounds },
        .{ .name = instance.batch_axis, .runtime_scalar_argument_index = 6, .bounds = bounds },
    };
}

pub fn scatterAddShapeFamily(allocator: std.mem.Allocator, instance: ScatterAdd) !shape.Family {
    return scatterFormShapeFamily(allocator, "scatter_add", instance);
}

fn scatterFormShapeFamily(
    allocator: std.mem.Allocator,
    form: []const u8,
    instance: ScatterAdd,
) !shape.Family {
    const name = try std.fmt.allocPrint(
        allocator,
        "{s}_{s}",
        .{ form, instance.index_dtype.name() },
    );
    defer allocator.free(name);
    var builder = try shape.Builder.init(allocator, name);
    errdefer builder.deinit();
    const p = try builder.symbolExpression(try builder.symbol(instance.batch_axis));
    const o = try builder.symbolExpression(try builder.symbol(instance.outer_axis));
    const n = try builder.symbolExpression(try builder.symbol(instance.source_axis));
    const u = try builder.symbolExpression(try builder.symbol(instance.update_axis));
    const i = try builder.symbolExpression(try builder.symbol(instance.inner_axis));
    _ = try builder.tensor("data", &.{ p, o, n, i });
    _ = try builder.tensor("indices", &.{ p, u });
    _ = try builder.tensor("updates", &.{ p, o, u, i });
    _ = try builder.tensor("out", &.{ p, o, n, i });
    for ([_]shape.Expression{ p, o, n, u, i }) |expression| try builder.assumeBounds(
        expression,
        .{ .min = 0, .max = indexing_law.address_element_limit },
    );
    return builder.finish();
}

pub fn scatterAddFamilyFingerprint(allocator: std.mem.Allocator, instance: ScatterAdd) !u64 {
    var family = try scatterAddShapeFamily(allocator, instance);
    defer family.deinit();
    return shape.fingerprint(family);
}

pub fn scatterAddFamilySpecialization(
    backing_allocator: std.mem.Allocator,
    instance: ScatterAdd,
) !entry.OwnedSpecialization {
    if (!scatterAddInstanceValid(instance)) return error.InvalidKernelLibraryEntry;
    return scatterFormSpecialization(
        backing_allocator,
        .{ .indexing = .scatter_add },
        "scatter_add",
        instance,
    );
}

fn scatterFormSpecialization(
    backing_allocator: std.mem.Allocator,
    operation: entry.Operation,
    form: []const u8,
    instance: ScatterAdd,
) !entry.OwnedSpecialization {
    var owned = entry.OwnedSpecialization.init(backing_allocator);
    errdefer owned.deinit();
    const arena = owned.allocator();
    const data = try entry.runtimeShape(arena, &.{
        .{
            .name = instance.batch_axis,
            .extent = instance.batches,
        },
        .{ .name = instance.outer_axis, .extent = instance.outer },
        .{
            .name = instance.source_axis,
            .extent = instance.axis_size,
        },
        .{ .name = instance.inner_axis, .extent = instance.inner },
    });
    const rows = try entry.runtimeShape(arena, &.{
        .{
            .name = instance.batch_axis,
            .extent = instance.batches,
        },
        .{ .name = instance.outer_axis, .extent = instance.outer },
        .{
            .name = instance.update_axis,
            .extent = instance.updates,
        },
        .{ .name = instance.inner_axis, .extent = instance.inner },
    });
    const inputs = try arena.alloc(entry.Shape, 3);
    inputs[0] = data;
    inputs[1] = try entry.runtimeShape(arena, &.{
        .{ .name = instance.batch_axis, .extent = instance.batches },
        .{ .name = instance.update_axis, .extent = instance.updates },
    });
    inputs[2] = rows;
    const outputs = try arena.alloc(entry.Shape, 1);
    outputs[0] = data;
    const parameters = try arena.alloc(entry.StaticParameter, 1);
    parameters[0] = .{ .name = "index_dtype", .value = @backingInt(instance.index_dtype) };
    owned.value = .{
        .dtype = instance.dtype,
        .operation = operation,
        .inputs = inputs,
        .outputs = outputs,
        .static_parameters = parameters,
        .schedule = try entry.runtimeThreadBlocks1D(arena, "e", instance.total(), instance.threads),
    };
    owned.value.launch = owned.value.schedule.?.launch();
    var family = try scatterFormShapeFamily(backing_allocator, form, instance);
    errdefer family.deinit();
    try owned.takeShapeFamily(&family);
    return owned;
}

const RuntimeStageLayout = struct {
    base: usize,

    pub fn layout(self: RuntimeStageLayout, k: anytype) !indexing_body.Layout {
        return .{
            .outer = try k.castIndex(k.argument(self.base)),
            .n = try k.castIndex(k.argument(self.base + 1)),
            .u = try k.castIndex(k.argument(self.base + 2)),
            .inner = try k.castIndex(k.argument(self.base + 3)),
        };
    }
};

fn stageWorkArgument(stage: indexing_body.Stage) u32 {
    return switch (stage) {
        .copy, .unique, .fold => 4,
        .updates, .write => 5,
        .clear => 7,
        .elect => 8,
    };
}

fn emitRuntimeStage(k: anytype, context: anytype) !void {
    const buffer_count = indexing_body.stageBuffers(
        context.stage,
        context.instance.dtype,
        context.instance.index_dtype,
    ).count;
    const element = try k.globalId(.x);
    const total = try k.castIndex(k.argument(buffer_count + stageWorkArgument(context.stage)));
    try k.guardDo(try k.compare(.ult, element, total), .{
        .stage = context.stage,
        .instance = context.instance,
        .element = element,
        .buffer_count = buffer_count,
        .access = context.access,
    }, struct {
        fn emit(inner: anytype, ctx: anytype) !void {
            var inputs: [indexing_body.max_stage_buffer_count - 1]kernel.Value = undefined;
            for (inputs[0 .. ctx.buffer_count - 1], 1..) |*input, ordinal| {
                input.* = inner.argument(ordinal);
            }
            try indexing_body.emitStageElement(
                inner,
                ctx.stage,
                ctx.element,
                inner.argument(0),
                inputs,
                RuntimeStageLayout{ .base = ctx.buffer_count },
                ctx.instance.dtype,
                ctx.instance.index_dtype,
                ctx.access,
            );
        }
    }.emit);
}

const StageIdentity = struct {
    target: []const u8,
    name: []const u8,
    version: u32,
    profile_name: []const u8,
    fingerprint: u64,
    arguments: []const gpu_abi.ScalarArgument,
    dimensions: []const artifact_product.KernelCallShapeProfileDimension,
};

fn createStageKernel(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: ScatterAdd,
    stage: indexing_body.Stage,
    format: gpu_abi.ArtifactFormat,
    options: entry.ArtifactOptions,
    identity: StageIdentity,
) !kernel.OwnedKernelCallArtifact {
    const caps = try handle.queryCapabilities();
    try indexing_law.requireIndexTarget(
        instance.index_dtype,
        caps.supportsDType(instance.index_dtype),
        format,
    );
    if (!caps.supportsDType(instance.dtype)) return error.CapabilityMismatch;
    const buffers = indexing_body.stageBuffers(stage, instance.dtype, instance.index_dtype);
    var parameters: [indexing_body.max_stage_buffer_count + scatter_runtime_scalar_count]kernel.Param =
        undefined;
    for (buffers.slice(), parameters[0..buffers.count]) |dtype, *parameter| {
        parameter.* = kernel.dynamicBuffer(dtype);
    }
    const parameter_count = buffers.count + identity.arguments.len;
    for (parameters[buffers.count..parameter_count]) |*parameter| {
        parameter.* = kernel.scalar(.u32);
    }
    const launch: artifact_product.KernelCallLaunch = .{ .derived = .{
        .grid = .{ .{ .runtime_u32_ceil_div = .{
            .argument_index = stageWorkArgument(stage),
            .divisor = instance.threads,
        } }, .{ .fixed = 1 }, .{ .fixed = 1 } },
        .threadgroup = .{ instance.threads, 1, 1 },
    } };
    try caps.validateLaunchGeometry(try launch.derived.geometry(identity.arguments));
    var graph = try buildIndexingGraph(
        allocator,
        options.limits,
        identity.name,
        parameters[0..parameter_count],
        instance.threads,
        .{ .stage = stage, .instance = instance, .access = if (format.usesHostLoopLaunch())
            indexing_body.UpdateAccess.sequential
        else
            indexing_body.UpdateAccess.atomic },
        emitRuntimeStage,
    );
    defer graph.deinit();
    return kernel.createKernelCallArtifact(allocator, handle, &graph, .{
        .target = identity.target,
        .version = identity.version,
        .format = format,
        .kernel_plan = options.kernel_plan,
        .compile_failure = options.compile_failure,
        .element_count_argument = .none,
        .runtime_scalar_argument_count = @intCast(identity.arguments.len),
        .shape_family_fingerprint = identity.fingerprint,
        .shape_profile = .{
            .name = identity.profile_name,
            .fingerprint = identity.fingerprint,
            .dimensions = identity.dimensions,
        },
        .launch = launch,
    });
}

pub fn createScatterAddStageArtifact(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: ScatterAdd,
    stage: indexing_body.Stage,
    options: entry.ArtifactOptions,
) !kernel.OwnedKernelCallArtifact {
    if (!scatterAddInstanceValid(instance)) return error.InvalidKernelLibraryEntry;
    const caps = try handle.queryCapabilities();
    const format = options.format orelse caps.defaultArtifactFormat(
        handle.backendKind() orelse caps.identity.backend,
    ) orelse return error.UnsupportedOperation;
    const stages = indexing_body.addStages(try instance.geometry(), instance.dtype, format);
    if (std.mem.indexOfScalar(indexing_body.Stage, stages, stage) == null) {
        return error.InvalidKernelLibraryEntry;
    }
    if (stage == .fold) _ = try (try instance.geometry()).foldWork(options.indexing_limits);
    const target = try scatterAddStageTarget(allocator, instance, stage);
    defer allocator.free(target);
    const prefix = try scatterAddFamilyEntryName(allocator, instance);
    defer allocator.free(prefix);
    const name = try std.fmt.allocPrint(allocator, "{s}_{s}", .{ prefix, @tagName(stage) });
    defer allocator.free(name);
    const arguments = try scatterAddRuntimeArguments(instance);
    const dimensions = scatterAddShapeProfileDimensions(instance);
    return createStageKernel(allocator, handle, instance, stage, format, options, .{
        .target = target,
        .name = name,
        .version = scatter_add_family_version,
        .profile_name = "scatter_add",
        .fingerprint = try scatterAddFamilyFingerprint(allocator, instance),
        .arguments = &arguments,
        .dimensions = &dimensions,
    });
}

fn stagePipeline(
    arena: std.mem.Allocator,
    target: []const u8,
    version: u32,
    stage_prefix: []const u8,
    stages: []const indexing_body.Stage,
    geometry: indexing_law.Geometry,
    arguments: []const gpu_abi.ScalarArgument,
    intermediates: []const artifact_product.PipelineIntermediate,
) !artifact_product.KernelCallPipeline {
    const pipeline_stages = try arena.alloc(artifact_product.PipelineStage, stages.len);
    for (stages, pipeline_stages) |stage, *item| {
        const binding = indexing_body.stageBinding(geometry, stage);
        const scalars = try arena.alloc(
            artifact_product.PipelineScalarDerivation,
            arguments.len,
        );
        for (scalars, 0..) |*scalar, ordinal| scalar.* = .{ .forward = @intCast(ordinal) };
        item.* = .{
            .target = try std.fmt.allocPrint(arena, "{s}_{s}", .{ stage_prefix, @tagName(stage) }),
            .version = version,
            .buffers = try arena.dupe(artifact_product.PipelineValueRef, binding.buffers),
            .scalars = scalars,
        };
    }
    const bounds = try arena.alloc(artifact_product.PipelineRuntimeScalarBound, arguments.len);
    for (bounds, arguments, 0..) |*bound, argument, ordinal| bound.* = .{
        .argument_index = @intCast(ordinal),
        .min_u32 = argument.u32,
        .max_u32 = argument.u32,
    };
    return .{
        .target = target,
        .version = version,
        .operand_count = 3,
        .result_count = 1,
        .fresh_results = true,
        .runtime_scalar_argument_count = @intCast(arguments.len),
        .runtime_scalar_bounds = bounds,
        .intermediates = intermediates,
        .stages = pipeline_stages,
    };
}

pub fn scatterAddPipeline(
    backing_allocator: std.mem.Allocator,
    instance: ScatterAdd,
    format: gpu_abi.ArtifactFormat,
    limits: indexing_law.Limits,
) !artifact_product.OwnedKernelCallPipeline {
    if (!scatterAddInstanceValid(instance)) return error.InvalidKernelLibraryEntry;
    var owned = artifact_product.OwnedKernelCallPipeline.init(backing_allocator);
    errdefer owned.deinit();
    const arena = owned.allocator();
    const geometry = try instance.geometry();
    const stages = indexing_body.addStages(geometry, instance.dtype, format);
    for (stages) |stage| if (stage == .fold) {
        _ = try geometry.foldWork(limits);
    };
    const prefix = try scatterAddFamilyTarget(arena, instance);
    const arguments = try scatterAddRuntimeArguments(instance);
    owned.value = try stagePipeline(
        arena,
        try scatterAddPipelineTarget(arena, instance),
        scatter_add_family_version,
        prefix,
        stages,
        geometry,
        &arguments,
        &.{},
    );
    return owned;
}
