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

pub const Window = struct {
    rows: u64,
    cols: u64,
    radius: u32 = 1,
    dtype: DType = .f32,
    accumulation_dtype: DType = .f32,
    threads: entry.Threads2D = .{},
    row_axis: []const u8 = "r",
    col_axis: []const u8 = "c",
    window_axis: []const u8 = "w",

    pub fn side(self: Window) u64 {
        return 2 * @as(u64, self.radius) + 1;
    }

    pub fn taps(self: Window) u64 {
        return self.side() * self.side();
    }

    pub fn paddedRows(self: Window) u64 {
        return self.rows + 2 * @as(u64, self.radius);
    }

    pub fn paddedCols(self: Window) u64 {
        return self.cols + 2 * @as(u64, self.radius);
    }
};

pub const window_family_version: u32 = 1;
pub const window_radius_max: u32 = 3;
const window_thread_caps = geometry_mod.ThreadCaps{
    .budget = 256,
    .x_max = 64,
    .y_max = 16,
};

pub fn windowAccumulationDType(dtype: DType) ?DType {
    return switch (dtype) {
        .f32, .f16 => .f32,
        else => null,
    };
}

pub fn windowRadiusValid(radius: u32) bool {
    return radius >= 1 and radius <= window_radius_max;
}

fn windowAccumulationZero(inner: anytype, spec: Window) !kernel.Value {
    return switch (spec.accumulation_dtype) {
        .f32 => inner.constantFloat(.f32, 0.0),
        .f16 => inner.constantFloat(.f16, 0.0),
        else => error.UnsupportedDType,
    };
}

fn windowAccumulationValue(inner: anytype, spec: Window, value: anytype) !kernel.Value {
    return switch (spec.accumulation_dtype) {
        .f32 => if (comptime @TypeOf(value).scalar_dtype ==
            .f32) value.raw() else (try value.cast(inner, .f32)).raw(),
        .f16 => if (comptime @TypeOf(value).scalar_dtype ==
            .f16) value.raw() else (try value.cast(inner, .f16)).raw(),
        else => error.UnsupportedDType,
    };
}

fn windowOutputValue(inner: anytype, spec: Window, value: kernel.Value) !kernel.Value {
    if (spec.dtype == spec.accumulation_dtype) return value;
    return switch (spec.dtype) {
        .f32 => inner.cast(value, .f32),
        .f16 => inner.cast(value, .f16),
        else => error.UnsupportedDType,
    };
}

pub fn windowCellSum(
    inner: anytype,
    spec: Window,
    src: anytype,
    weights: anytype,
    row: kernel.Value,
    col: kernel.Value,
    padded_cols: kernel.Value,
) !kernel.Value {
    var acc = try windowAccumulationZero(inner, spec);
    const side_extent = spec.side();
    var dr: u64 = 0;
    while (dr < side_extent) : (dr += 1) {
        var dc: u64 = 0;
        while (dc < side_extent) : (dc += 1) {
            const dr_value = try inner.constantIndex(try indexExtent(dr));
            const dc_value = try inner.constantIndex(try indexExtent(dc));
            const tap_value = try inner.constantIndex(try indexExtent(dr * side_extent + dc));
            const src_row = try inner.add(row, dr_value);
            const src_col = try inner.add(col, dc_value);
            const src_row_offset = try inner.mul(src_row, padded_cols);
            const src_index = try inner.add(src_row_offset, src_col);
            const src_value = try src.load(inner, src_index);
            const weight_value = try weights.load(inner, tap_value);
            const src_acc = try windowAccumulationValue(inner, spec, src_value);
            const weight_acc = try windowAccumulationValue(inner, spec, weight_value);
            const product = try inner.mul(src_acc, weight_acc);
            acc = try inner.add(acc, product);
        }
    }
    return acc;
}

fn window_body_each(inner: anytype, index: kernel.Index2D, ctx: anytype) !void {
    const padded_cols = try inner.constantIndex(try indexExtent(ctx.spec.paddedCols()));
    const cols_stride = try inner.constantIndex(try indexExtent(ctx.spec.cols));
    const sum = try windowCellSum(
        inner,
        ctx.spec,
        ctx.args.param(.src),
        ctx.args.param(.weights),
        index.y.index,
        index.x.index,
        padded_cols,
    );
    const out_row_offset = try inner.mul(index.y.index, cols_stride);
    const out_index = try inner.add(out_row_offset, index.x.index);
    try ctx.args.param(.dst).store(inner, try windowOutputValue(inner, ctx.spec, sum), out_index);
}

fn windowBody(k: anytype, spec: Window, args: anytype) !void {
    _ = try k.forEach2D(.{
        .x = kernel.logical.axis(spec.col_axis, spec.cols),
        .y = kernel.logical.axis(spec.row_axis, spec.rows),
    }, .{ .spec = spec, .args = args }, window_body_each);
}

fn window_runtime_body_row_active(inner: anytype, ctx: anytype) !void {
    const col_active = try inner.compare(.lt, ctx.col, ctx.cols_extent);
    try inner.guardDo(col_active, ctx, window_runtime_body_col_active);
}

fn window_runtime_body_col_active(active_inner: anytype, active_ctx: anytype) !void {
    const sum = try windowCellSum(
        active_inner,
        active_ctx.spec,
        active_ctx.args.param(.src),
        active_ctx.args.param(.weights),
        active_ctx.row,
        active_ctx.col,
        active_ctx.padded_cols,
    );
    const out_row_offset = try active_inner.mul(active_ctx.row, active_ctx.cols_extent);
    const out_index = try active_inner.add(out_row_offset, active_ctx.col);
    try active_ctx.args.param(.dst).store(
        active_inner,
        try windowOutputValue(active_inner, active_ctx.spec, sum),
        out_index,
    );
}

fn windowRuntimeBody(k: anytype, spec: Window, args: anytype) !void {
    const row = try k.globalId(.y);
    const col = try k.globalId(.x);
    const rows_extent = try k.castIndex(args.param(.rows).raw());
    const cols_extent = try k.castIndex(args.param(.cols).raw());
    const halo = try k.constantIndex(try indexExtent(2 * @as(u64, spec.radius)));
    const padded_cols = try k.add(cols_extent, halo);
    const row_active = try k.compare(.lt, row, rows_extent);
    try k.guardDo(row_active, .{
        .args = args,
        .spec = spec,
        .row = row,
        .col = col,
        .cols_extent = cols_extent,
        .padded_cols = padded_cols,
    }, window_runtime_body_row_active);
}

fn windowFamilySchedule(instance: Window) kernel.logical.schedule.ThreadBlocks {
    return kernel.logical.schedule.threadBlocks(.{
        .x = instance.threads.x,
        .y = instance.threads.y,
    });
}

fn windowFamily(comptime dtype: DType) type {
    return kernel.logical.Family(.{
        .name = std.fmt.comptimePrint("accy_kernel_stencil_window_{s}", .{dtype.name()}),
        .parameters = .{
            .dst = kernel.dynamicBuffer(dtype),
            .src = kernel.dynamicBuffer(dtype),
            .weights = kernel.dynamicBuffer(dtype),
        },
        .Instance = Window,
        .schedule = windowFamilySchedule,
        .body = windowBody,
    });
}

fn windowRuntimeFamily(comptime dtype: DType) type {
    return kernel.logical.Family(.{
        .name = std.fmt.comptimePrint("accy_kernel_stencil_window_runtime_{s}", .{dtype.name()}),
        .parameters = .{
            .dst = kernel.dynamicBuffer(dtype),
            .src = kernel.dynamicBuffer(dtype),
            .weights = kernel.dynamicBuffer(dtype),
            .rows = kernel.scalar(.i32),
            .cols = kernel.scalar(.i32),
        },
        .Instance = Window,
        .schedule = windowFamilySchedule,
        .body = windowRuntimeBody,
    });
}

pub const WindowFamilyF32 = windowFamily(.f32);
pub const WindowFamilyF16 = windowFamily(.f16);
pub const WindowRuntimeFamilyF32 = windowRuntimeFamily(.f32);
pub const WindowRuntimeFamilyF16 = windowRuntimeFamily(.f16);

pub fn windowThreadsForExtents(rows: u64, cols: u64) entry.Threads2D {
    return geometry_mod.threadsForGrid(.{ .rows = rows, .cols = cols }, window_thread_caps);
}

pub fn windowThreadCandidatesForExtents(rows: u64, cols: u64) geometry_mod.ThreadCandidates {
    return geometry_mod.threadCandidatesForGrid(
        .{ .rows = rows, .cols = cols },
        window_thread_caps,
    );
}

pub fn windowInstanceTarget(allocator: std.mem.Allocator, instance: Window) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy.kernel.stencil.window{d}x{d}_r{d}_{d}x{d}_{s}",
        .{
            instance.rows,
            instance.cols,
            instance.radius,
            instance.threads.x,
            instance.threads.y,
            instance.dtype.name(),
        },
    );
}

pub fn windowInstanceEntryName(allocator: std.mem.Allocator, instance: Window) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy_kernel_stencil_window{d}x{d}_r{d}_{d}x{d}_{s}",
        .{
            instance.rows,
            instance.cols,
            instance.radius,
            instance.threads.x,
            instance.threads.y,
            instance.dtype.name(),
        },
    );
}

pub fn windowFamilyTarget(allocator: std.mem.Allocator, instance: Window) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy.kernel.stencil.window_family_r{d}_{d}x{d}_{s}",
        .{ instance.radius, instance.threads.x, instance.threads.y, instance.dtype.name() },
    );
}

pub fn windowFamilyEntryName(allocator: std.mem.Allocator, instance: Window) ![]u8 {
    return std.fmt.allocPrint(
        allocator,
        "accy_kernel_stencil_window_family_r{d}_{d}x{d}_{s}",
        .{ instance.radius, instance.threads.x, instance.threads.y, instance.dtype.name() },
    );
}

pub fn windowTuningExtents(instance: Window) [3]u64 {
    return .{ instance.rows, instance.cols, instance.radius };
}

pub fn windowTuningOperation(instance: Window) entry.Operation {
    _ = instance;
    return .{ .stencil = .window };
}

pub fn windowFamilyTuningKey(
    backing_allocator: std.mem.Allocator,
    device_fingerprint: u64,
    instance: Window,
) !tuning.FamilyTuningKey {
    const family_fingerprint = try windowFamilyFingerprint(backing_allocator, instance);
    const extents = windowTuningExtents(instance);
    return tuning.FamilyTuningKey.init(
        device_fingerprint,
        family_fingerprint,
        entry.operationFingerprint(windowTuningOperation(instance)),
        instance.dtype,
        window_family_version,
        extents[0..],
    ) orelse unreachable;
}

pub fn windowRuntimeArguments(instance: Window) ![2]gpu_abi.ScalarArgument {
    return .{
        .{ .i32 = @intCast(try runtimeExtentArgument(instance.rows)) },
        .{ .i32 = @intCast(try runtimeExtentArgument(instance.cols)) },
    };
}

pub fn windowShapeProfileDimensions(
    instance: Window,
) [2]artifact_product.KernelCallShapeProfileDimension {
    const bounds = windowRuntimeExtentBounds();
    return .{
        .{
            .name = instance.row_axis,
            .runtime_scalar_argument_index = 0,
            .bounds = bounds,
        },
        .{
            .name = instance.col_axis,
            .runtime_scalar_argument_index = 1,
            .bounds = bounds,
        },
    };
}

fn windowRuntimeExtentBounds() shape.Bounds {
    return .{ .min = 1, .max = extent_mod.runtime_extent_max };
}

fn windowDerivedLaunch(instance: Window) !artifact_product.KernelCallLaunch {
    if (instance.threads.x == 0 or instance.threads.y == 0) {
        return error.KernelLibraryLaunchThreadgroupMustBeNonzero;
    }
    return .{ .derived = .{
        .grid = .{
            .{ .runtime_i32_ceil_div = .{ .argument_index = 1, .divisor = instance.threads.x } },
            .{ .runtime_i32_ceil_div = .{ .argument_index = 0, .divisor = instance.threads.y } },
            .{ .fixed = 1 },
        },
        .threadgroup = .{ instance.threads.x, instance.threads.y, 1 },
    } };
}

pub fn createWindowFamilyArtifact(
    allocator: std.mem.Allocator,
    handle: kernel.BackendHandle,
    instance: Window,
    options: entry.ArtifactOptions,
) !kernel.OwnedKernelCallArtifact {
    if (!windowRadiusValid(instance.radius)) return error.StencilRadiusOutOfRange;
    const target = try windowFamilyTarget(allocator, instance);
    defer allocator.free(target);
    const entry_name = try windowFamilyEntryName(allocator, instance);
    defer allocator.free(entry_name);
    const family_fingerprint = options.shape_family_fingerprint orelse
        try windowFamilyFingerprint(allocator, instance);
    const shape_profile_dimensions = windowShapeProfileDimensions(instance);
    const shape_profile = options.shape_profile orelse artifact_product.KernelCallShapeProfile{
        .name = "stencil_window",
        .fingerprint = family_fingerprint,
        .dimensions = shape_profile_dimensions[0..],
    };

    var graph = switch (instance.dtype) {
        .f32 => try WindowRuntimeFamilyF32.buildNamed(
            allocator,
            options.limits,
            entry_name,
            instance,
        ),
        .f16 => try WindowRuntimeFamilyF16.buildNamed(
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
        .version = window_family_version,
        .format = options.format,
        .kernel_plan = options.kernel_plan,
        .compile_failure = options.compile_failure,
        .element_count_argument = options.element_count_argument,
        .shape_family_fingerprint = family_fingerprint,
        .shape_profile = shape_profile,
        .launch = options.launch orelse try windowDerivedLaunch(instance),
        .runtime_scalar_argument_count = if (options.runtime_scalar_argument_count == 0)
            2
        else
            options.runtime_scalar_argument_count,
        .static_arguments = options.static_arguments,
    });
}

pub fn windowFamilyFingerprint(backing_allocator: std.mem.Allocator, instance: Window) !u64 {
    var family = try windowShapeFamily(backing_allocator, instance);
    defer family.deinit();
    return shape.fingerprint(family);
}

pub fn windowShapeFamily(backing_allocator: std.mem.Allocator, instance: Window) !shape.Family {
    if (!windowRadiusValid(instance.radius)) return error.StencilRadiusOutOfRange;
    var builder = try shape.Builder.init(backing_allocator, "stencil_window");
    errdefer builder.deinit();

    const rows = try builder.symbol(instance.row_axis);
    const cols = try builder.symbol(instance.col_axis);

    const rows_expr = try builder.symbolExpression(rows);
    const cols_expr = try builder.symbolExpression(cols);
    const halo_expr = builder.constantExpression(@intCast(2 * @as(u64, instance.radius)));
    const padded_rows_expr = try builder.addExpression(rows_expr, halo_expr);
    const padded_cols_expr = try builder.addExpression(cols_expr, halo_expr);
    const taps_expr = builder.constantExpression(try indexExtent(instance.taps()));

    _ = try builder.tensor("src", &.{ padded_rows_expr, padded_cols_expr });
    _ = try builder.tensor("weights", &.{taps_expr});
    _ = try builder.tensor("out", &.{ rows_expr, cols_expr });
    try builder.assumeBounds(rows_expr, windowRuntimeExtentBounds());
    try builder.assumeBounds(cols_expr, windowRuntimeExtentBounds());

    return builder.finish();
}

pub fn windowFamilySpecialization(
    backing_allocator: std.mem.Allocator,
    instance: Window,
) !entry.OwnedSpecialization {
    if (!windowRadiusValid(instance.radius)) return error.StencilRadiusOutOfRange;
    var owned = entry.OwnedSpecialization.init(backing_allocator);
    errdefer owned.deinit();
    const lifetime_allocator = owned.allocator();

    const inputs = try lifetime_allocator.alloc(entry.Shape, 2);
    inputs[0] = try entry.runtimeShape2D(
        lifetime_allocator,
        instance.row_axis,
        instance.paddedRows(),
        instance.col_axis,
        instance.paddedCols(),
    );
    inputs[1] = try entry.runtimeShape1D(lifetime_allocator, instance.window_axis, instance.taps());

    const outputs = try lifetime_allocator.alloc(entry.Shape, 1);
    outputs[0] = try entry.runtimeShape2D(
        lifetime_allocator,
        instance.row_axis,
        instance.rows,
        instance.col_axis,
        instance.cols,
    );

    const reductions = try lifetime_allocator.alloc(entry.Reduction, 1);
    reductions[0] = try entry.runtimeReduction(
        lifetime_allocator,
        "window",
        .weighted_sum,
        try entry.runtimeShape1D(lifetime_allocator, instance.window_axis, instance.taps()),
    );

    owned.value = .{
        .dtype = instance.dtype,
        .accumulation_dtype = instance.accumulation_dtype,
        .operation = .{ .stencil = .window },
        .inputs = inputs,
        .outputs = outputs,
        .reductions = reductions,
        .schedule = try entry.runtimeThreadBlocks2D(
            lifetime_allocator,
            instance.col_axis,
            instance.cols,
            instance.row_axis,
            instance.rows,
            instance.threads.x,
            instance.threads.y,
        ),
    };
    owned.value.launch = owned.value.schedule.?.launch();
    var family = try windowShapeFamily(backing_allocator, instance);
    errdefer family.deinit();
    try owned.takeShapeFamily(&family);
    return owned;
}

fn windowSpecialization(comptime spec: Window) entry.Specialization {
    return .{
        .dtype = spec.dtype,
        .accumulation_dtype = spec.accumulation_dtype,
        .operation = .{ .stencil = .window },
        .inputs = &.{
            entry.shape2D(spec.row_axis, spec.paddedRows(), spec.col_axis, spec.paddedCols()),
            entry.shape1D(spec.window_axis, spec.taps()),
        },
        .outputs = &.{entry.shape2D(spec.row_axis, spec.rows, spec.col_axis, spec.cols)},
        .reductions = &.{
            entry.reduction("window", .weighted_sum, entry.shape1D(spec.window_axis, spec.taps())),
        },
        .launch = entry.launch2D(spec.cols, spec.rows, spec.threads.x, spec.threads.y),
        .schedule = entry.threadBlocks2D(
            spec.col_axis,
            spec.cols,
            spec.row_axis,
            spec.rows,
            spec.threads.x,
            spec.threads.y,
        ),
    };
}

fn windowProgram(comptime spec: Window) type {
    const Body = struct {
        fn run(k: anytype, args: anytype) !void {
            try windowBody(k, spec, args);
        }
    };

    return kernel.logical.Program(.{
        .name = std.fmt.comptimePrint(
            "accy_kernel_stencil_window{}x{}_r{}_{}x{}_{s}",
            .{
                spec.rows,
                spec.cols,
                spec.radius,
                spec.threads.x,
                spec.threads.y,
                spec.dtype.name(),
            },
        ),
        .parameters = .{
            .dst = kernel.dynamicBuffer(spec.dtype),
            .src = kernel.dynamicBuffer(spec.dtype),
            .weights = kernel.dynamicBuffer(spec.dtype),
        },
        .body = Body.run,
    }).withSchedule(kernel.logical.schedule.threadBlocks(.{
        .x = spec.threads.x,
        .y = spec.threads.y,
    }));
}

pub fn windowF32(comptime spec: Window) type {
    if (!windowRadiusValid(spec.radius)) {
        @compileError("kernel library stencil window radius out of range");
    }
    return entry.Entry(windowProgram(spec), .{
        .target = std.fmt.comptimePrint(
            "accy.kernel.stencil.window{}x{}_r{}_{}x{}_{s}",
            .{
                spec.rows,
                spec.cols,
                spec.radius,
                spec.threads.x,
                spec.threads.y,
                spec.dtype.name(),
            },
        ),
        .layer = .logical,
        .category = .stencil,
        .specialization = windowSpecialization(spec),
    });
}

pub const window_2x3_r1_f32 = Window{ .rows = 2, .cols = 3, .radius = 1, .threads = .{ .x = 3, .y = 2 } };
pub const Window2x3R1F32 = windowF32(window_2x3_r1_f32);

fn stencilFamilyTuningTestCapabilities(device_id: u32) gpu.BackendCapabilities {
    return .{ .identity = .{
        .backend = .cuda,
        .family = .nvidia_cuda,
        .name = "stencil-family-tuning-test-device",
        .vendor_id = 0x10de,
        .device_id = device_id,
    } };
}

fn testPaddedInput(comptime count: usize) [count]f32 {
    var values: [count]f32 = undefined;
    for (&values, 0..) |*value, index| value.* = @floatFromInt(index);
    return values;
}

fn stencilCatalogWorkspaceWitness(handle: gpu.BackendHandle, check_values: bool) !void {
    const allocator = std.testing.allocator;
    const catalog = @import("catalog/root.zig");
    const choir = @import("accy_choir");
    const executable = @import("../../executable/root.zig");
    const instance = Window{ .rows = 3, .cols = 5, .threads = .{ .x = 2, .y = 2 } };
    var descriptor = (try catalog.selectOwned(allocator, .{ .stencil = .{
        .dtype = instance.dtype,
        .kind = .window,
        .rows = instance.rows,
        .cols = instance.cols,
        .radius = instance.radius,
        .schedule = .{ .thread_blocks = instance.threads },
    } })) orelse return error.TestExpectedStencilDescriptor;
    defer descriptor.deinit();
    var call_artifact = try catalog.createOwnedKernelCallArtifact(allocator, handle, descriptor, .{
        .limits = .testing,
        .format = .cuda_ptx,
    });
    defer call_artifact.deinit();
    const registry = call_artifact.registry();
    var builder = try choir.SemanticBuilder.init(allocator, choir.SemanticBuilder.ContextLimits.standard);
    errdefer builder.deinit();
    const src_type = try builder.tensor(.f32, &.{ 5, 7 });
    const weights_type = try builder.tensor(.f32, &.{9});
    const output_type = try builder.tensor(.f32, &.{ 3, 5 });
    var function = try builder.beginFunction("stencil_catalog_workspace", &.{ src_type, weights_type }, &.{output_type});
    const call = try function.kernelCall(&.{ function.parameter(0), function.parameter(1) }, &.{output_type}, .{
        .target = descriptor.descriptor.metadata.target,
        .version = descriptor.descriptor.metadata.version,
    });
    const arguments = try windowRuntimeArguments(instance);
    const defaults = @import("../../preparation/root.zig").call.catalogCallScalars(2, arguments);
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
    const src = testPaddedInput(35);
    const weights = [_]f32{ 1, 0, 0, 0, 2, 0, 0, 0, 3 };
    const inputs = &.{ std.mem.sliceAsBytes(&src), std.mem.sliceAsBytes(&weights) };
    var output: [15]f32 = @splat(-99);
    switch (try executable.invoke(&workspace, inputs, &.{std.mem.sliceAsBytes(&output)})) {
        .completed => {},
        .overload => return error.ExecutionOverloaded,
    }
    const default_output = output;
    const ticket = workspace.acquire().ready;
    defer ticket.deinit();
    var unsigned = arguments;
    for (&unsigned) |*argument| {
        const value = argument.i32;
        argument.* = .{ .u32 = @intCast(value) };
    }
    try std.testing.expectError(error.LaunchArgumentMismatch, call_artifact.entry().launch.derived.geometry(&unsigned));
    try std.testing.expectError(error.InvalidControl, workspace.program.kernel_abis[0].abi.validateScalars(&unsigned));
    try std.testing.expectError(error.LaunchArgumentMismatch, ticket.bindScalars(0, &unsigned));
    try ticket.bindScalars(0, &arguments);
    try ticket.run(inputs, &.{std.mem.sliceAsBytes(&output)});
    try std.testing.expectEqualSlices(f32, &default_output, &output);
    if (check_values) try std.testing.expectEqualSlices(f32, &.{
        64,  70,  76,  82,  88,
        106, 112, 118, 124, 130,
        148, 154, 160, 166, 172,
    }, &output);
}
