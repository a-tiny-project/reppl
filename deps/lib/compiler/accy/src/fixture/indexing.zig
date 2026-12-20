const std = @import("std");
const gpu = @import("gpu");
const semantic = @import("accy_choir").semantic;
const executable = @import("../executable/root.zig");

pub fn batchedIntegerAdd(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
    mode: executable.binding.BindingMode,
) !void {
    const original = [_]i32{ std.math.maxInt(i32), 100, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100 };
    const expected = [_]i32{ -2147483645, 106, 10, 20, 30, 40, 50, 60, 92, 104, 101, 112 };
    inline for (.{ .i32, .u32 }) |tag| {
        const dtype: @import("gpu_abi").DType = tag;
        const T = dtype.ZigType();
        var builder = try semantic.Builder.init(allocator, .standard);
        defer builder.deinit();
        const data_ty = try builder.tensor(dtype, &.{ 2, 3, 2 });
        const indices_ty = try builder.tensor(.u64, &.{ 2, 4 });
        const updates_ty = try builder.tensor(dtype, &.{ 2, 4, 2 });
        var fb = try builder.beginFunction(
            "batched_atomic_add",
            &.{ data_ty, indices_ty, updates_ty },
            &.{data_ty},
        );
        const added = try fb.scatterAdd(
            fb.parameter(0),
            fb.parameter(1),
            fb.parameter(2),
            data_ty,
            .{ .axis = 1, .batch_dims = 1 },
        );
        try fb.return_(&.{added});
        try fb.finish();
        const compiled = try executable.compileFragmentFromSemanticModule(
            allocator,
            handle,
            try builder.finish(),
            .{ .artifact_format = format },
        );
        const fragment = try executable.loadFragment(
            allocator,
            handle,
            compiled,
            .{ .artifact_format = format },
        );
        defer fragment.deinit();
        try std.testing.expectEqual(@as(usize, 2), fragment.kernelCount());
        const graph = compiled.launchPlan();
        try std.testing.expectEqual(@as(usize, 1), graph.dependencies.len);
        const reversed = [_]executable.LaunchGraphNode{
            .{ .kernel_index = 1 },
            .{ .kernel_index = 0 },
        };
        try std.testing.expectError(error.InvalidArtifact, executable.validateLaunchGraph(
            allocator,
            compiled.artifactPlan(),
            .{ .nodes = &reversed },
            false,
        ));
        var parallel = [_]executable.LaunchGraphNode{ graph.nodes[0], graph.nodes[1] };
        parallel[0].stream = .{ .backend = handle.backendKind().?, .id = 7001 };
        parallel[1].stream = .{ .backend = handle.backendKind().?, .id = 7002 };
        const parallel_graph = executable.LaunchGraphPlan{
            .nodes = &parallel,
            .dependencies = graph.dependencies,
        };
        try executable.validateLaunchGraph(
            allocator,
            compiled.artifactPlan(),
            parallel_graph,
            true,
        );
        try std.testing.expect(executable.plan.launchGraphNeedsDependencyEvents(parallel_graph));
        const data = try allocator.alignedAlloc(T, .@"64", original.len);
        defer allocator.free(data);
        const indices = try allocator.alignedAlloc(u64, .@"64", 8);
        defer allocator.free(indices);
        const updates = try allocator.alignedAlloc(T, .@"64", 16);
        defer allocator.free(updates);
        const output = try allocator.alignedAlloc(T, .@"64", expected.len);
        defer allocator.free(output);
        for (data, original) |*value, source| value.* = @bitCast(source);
        @memcpy(
            indices,
            &[_]u64{ 0, 0, std.math.maxInt(u64), @as(u64, 1) << 32, 1, 2, 1, std.math.maxInt(u64) },
        );
        for (updates, 1..) |*value, index| value.* = @intCast(index);
        const inputs = [_][]const u8{
            std.mem.sliceAsBytes(data),
            std.mem.sliceAsBytes(indices),
            std.mem.sliceAsBytes(updates),
        };
        const outputs = [_][]u8{std.mem.sliceAsBytes(output)};
        var workspace = try executable.Workspace.init(fragment, allocator, .single, mode);
        defer workspace.deinit();
        const ticket = workspace.acquire().ready;
        defer ticket.deinit();
        for (0..2) |_| {
            @memset(output, 0);
            try ticket.run(&inputs, &outputs);
            for (output, expected) |actual, want| {
                try std.testing.expectEqual(@as(T, @bitCast(want)), actual);
            }
            for (data, original) |actual, want| {
                try std.testing.expectEqual(@as(T, @bitCast(want)), actual);
            }
            const input_slot = fragment.artifactPlan().input_slot_ids[0];
            const binding = try executable.binding.bindingForSlot(
                executable.binding.slotBindings((try ticket.slot()).bindings),
                input_slot,
                .read_only,
            );
            var retained: [original.len]T = undefined;
            try handle.readBuffer(
                .{ .handle = binding.handle, .bytes = std.mem.sliceAsBytes(&retained) },
            );
            for (retained, original) |actual, want| {
                try std.testing.expectEqual(@as(T, @bitCast(want)), actual);
            }
        }
    }
}

pub fn largeCudaPanel(allocator: std.mem.Allocator, handle: gpu.BackendHandle, k: u32) !void {
    const n: u32 = 1000000;
    const count: u32 = n * k;
    const data = try panelBuffer(handle, .f64, count);
    const indices = try panelBuffer(handle, .u64, n);
    const updates = try panelBuffer(handle, .f64, n);
    const gathered = try panelBuffer(handle, .f64, n);
    const added = try panelBuffer(handle, .f64, count);
    const bad = try panelBuffer(handle, .u32, 1);
    try panelKernel(
        allocator,
        handle,
        panel_seed_ptx,
        "seed",
        &.{ data, indices, updates },
        &.{ .{ .u32 = count }, .{ .u32 = k } },
        count,
    );
    try handle.synchronize(.{ .scope = .device });
    for ([_]bool{ false, true }) |add| {
        var builder = try semantic.Builder.init(allocator, .standard);
        defer builder.deinit();
        const data_ty = try builder.tensor(.f64, &.{ n, k });
        const indices_ty = try builder.tensor(.u64, &.{ n, 1 });
        const rows_ty = try builder.tensor(.f64, &.{ n, 1 });
        const output_ty = if (add) data_ty else rows_ty;
        const params: []const @import("accy_choir").ir.Type = if (add)
            &.{ data_ty, indices_ty, rows_ty }
        else
            &.{ data_ty, indices_ty };
        var fb = try builder.beginFunction("panel_indexing", params, &.{output_ty});
        const result = if (add)
            try fb.scatterAdd(
                fb.parameter(0),
                fb.parameter(1),
                fb.parameter(2),
                output_ty,
                .{ .axis = 1, .batch_dims = 1 },
            )
        else
            try fb.gather(
                fb.parameter(0),
                fb.parameter(1),
                output_ty,
                .{ .axis = 1, .batch_dims = 1 },
            );
        try fb.return_(&.{result});
        try fb.finish();
        const options = executable.FragmentCompilerOptions{ .artifact_format = .cuda_ptx };
        const fragment = try executable.loadFragment(
            allocator,
            handle,
            try executable.compileFragmentFromSemanticModule(
                allocator,
                handle,
                try builder.finish(),
                options,
            ),
            options,
        );
        defer fragment.deinit();
        const plan = fragment.artifactPlan();
        try std.testing.expectEqual(@as(usize, 1), fragment.kernelCount());
        const destination = if (add) added else gathered;
        try std.testing.expect(destination.handle.id != data.handle.id);
        const supplied = [_]gpu.BufferBinding{ data, indices, updates };
        var slots: [4]executable.binding.SlotBinding = undefined;
        for (plan.input_slot_ids, 0..) |slot_id, ordinal| {
            slots[ordinal] = .{ .slot_id = slot_id, .binding = supplied[ordinal] };
        }
        slots[plan.input_slot_ids.len] = .{
            .slot_id = plan.output_slot_ids[0],
            .binding = destination,
        };
        const planned = plan.kernels.items[0];
        const counter = try panelBuffer(handle, .u32, 1);
        var value = [_]u32{@intCast(planned.element_count)};
        try handle.writeBuffer(
            .{ .handle = counter.handle, .bytes = std.mem.sliceAsBytes(&value) },
        );
        const counts = [_]executable.binding.ElementCountBufferBinding{
            .{ .kernel_id = planned.kernel_id, .binding = counter },
        };
        var prepared = try fragment.prepareKernelLaunch(
            0,
            slots[0 .. plan.input_slot_ids.len + 1],
            &counts,
            .{},
        );
        for (0..2) |_| {
            try fragment.launchPreparedKernel(&prepared, .{});
            try handle.synchronize(.{ .scope = .device });
            try panelCheck(allocator, handle, destination, bad, if (add)
                count
            else
                n, k, if (add) 2 else 1);
            try panelCheck(allocator, handle, data, bad, count, k, 0);
        }
    }
    const library = @import("../kernel/library/root.zig");
    const gather_instance = library.indexing.Gather{
        .batches = n,
        .axis_size = k,
        .gathered = 1,
        .dtype = .f64,
        .index_dtype = .u64,
        .threads = 7,
    };
    const add_instance = library.indexing.ScatterAdd{
        .batches = n,
        .axis_size = k,
        .updates = 1,
        .dtype = .f64,
        .index_dtype = .u64,
        .threads = 7,
    };
    var selected = (try library.selectOwned(allocator, .{ .scatter_add = .{
        .batches = n,
        .axis_size = k,
        .updates = 1,
        .dtype = .f64,
        .index_dtype = .u64,
        .schedule = .{ .thread_blocks = 7 },
    } })) orelse return error.TestExpectedScatterAdd;
    defer selected.deinit();
    var package = (try library.createOwnedKernelCallPipelinePackage(allocator, handle, selected, .{
        .limits = .testing,
        .format = .cuda_ptx,
    })) orelse return error.TestExpectedScatterAddPipeline;
    defer package.deinit();
    try std.testing.expectEqual(@as(usize, 1), package.pipeline.value.stages.len);
    var pool = try executable.loadPipelineArtifacts(
        allocator,
        handle,
        package.pipeline.value,
        package.registry(),
        .cuda_ptx,
    );
    defer pool.deinit();
    const arguments = try library.indexing.scatterAddRuntimeArguments(add_instance);
    for (0..2) |_| {
        try libraryCudaGather(allocator, handle, gather_instance, &.{ gathered, data, indices });
        try executable.launchPipeline(allocator, handle, .{
            .pipeline = package.pipeline.value,
            .registry = package.registry(),
            .format = .cuda_ptx,
            .operands = &.{ data, indices, updates },
            .results = &.{added},
            .runtime_scalar_arguments = &arguments,
            .artifacts = &pool,
        });
        try handle.synchronize(.{ .scope = .device });
        try panelCheck(allocator, handle, gathered, bad, n, k, 1);
        try panelCheck(allocator, handle, added, bad, count, k, 2);
        try panelCheck(allocator, handle, data, bad, count, k, 0);
    }
}

fn libraryCudaGather(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    instance: @import("../kernel/library/root.zig").indexing.Gather,
    buffers: []const gpu.BufferBinding,
) !void {
    const kernel = @import("../kernel/root.zig");
    const library = kernel.library;
    var selected = (try library.selectOwned(allocator, .{ .gather = .{
        .batches = instance.batches,
        .outer = instance.outer,
        .axis_size = instance.axis_size,
        .gathered = instance.gathered,
        .inner = instance.inner,
        .dtype = instance.dtype,
        .index_dtype = instance.index_dtype,
        .schedule = .{ .thread_blocks = instance.threads },
    } })) orelse return error.TestExpectedGather;
    defer selected.deinit();
    var owned = try library.createOwnedKernelCallArtifact(allocator, handle, selected, .{
        .limits = .testing,
        .format = .cuda_ptx,
    });
    defer owned.deinit();
    const entry = owned.entry();
    var artifact = try kernel.createBackendArtifactFromKernelCallEntry(
        allocator,
        handle,
        entry,
        null,
    );
    defer artifact.deinit();
    const arguments = try library.indexing.gatherRuntimeArguments(instance);
    const loaded = try handle.loadArtifact(&artifact);
    try handle.launch(.{
        .artifact = &artifact,
        .loaded_artifact = loaded,
        .buffers = buffers,
        .scalar_arguments = &arguments,
        .geometry = try entry.launch.derived.geometry(&arguments),
    });
    try handle.synchronize(.{ .scope = .device });
}

fn panelBuffer(
    handle: gpu.BackendHandle,
    dtype: @import("gpu_abi").DType,
    count: u64,
) !gpu.BufferBinding {
    const buffer = try handle.allocateBuffer(.{
        .byte_size = @intCast(count * dtype.sizeOf()),
        .alignment = 256,
        .dtype = dtype,
        .element_count = count,
    });
    return .{
        .handle = buffer,
        .access = .read_write,
        .ownership = buffer.ownership,
        .byte_size = buffer.byte_size,
    };
}

fn panelKernel(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    text: []const u8,
    name: []const u8,
    buffers: []const gpu.BufferBinding,
    scalars: []const @import("gpu_abi").ScalarArgument,
    count: u32,
) !void {
    var artifact = try gpu.KernelArtifact.init(allocator, .{
        .backend = .cuda,
        .format = .cuda_ptx,
        .entry_name = name,
        .argument_count = @intCast(buffers.len + scalars.len),
        .scalar_argument_count = @intCast(scalars.len),
    });
    defer artifact.deinit();
    artifact.setBorrowedText(text);
    const loaded = try handle.loadArtifact(&artifact);
    try handle.launch(.{
        .artifact = &artifact,
        .loaded_artifact = loaded,
        .buffers = buffers,
        .scalar_arguments = scalars,
        .geometry = .{ .grid = .{ (count + 255) / 256, 1, 1 }, .threadgroup = .{ 256, 1, 1 } },
    });
}

fn panelCheck(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    values: gpu.BufferBinding,
    bad: gpu.BufferBinding,
    count: u32,
    k: u32,
    mode: u32,
) !void {
    var result = [_]u32{0};
    try handle.writeBuffer(.{ .handle = bad.handle, .bytes = std.mem.sliceAsBytes(&result) });
    try panelKernel(allocator, handle, panel_check_ptx, "check", &.{ values, bad }, &.{
        .{ .u32 = count },
        .{ .u32 = k },
        .{ .u32 = mode },
    }, count);
    try handle.synchronize(.{ .scope = .device });
    try handle.readBuffer(.{ .handle = bad.handle, .bytes = std.mem.sliceAsBytes(&result) });
    try std.testing.expectEqual(@as(u32, 0), result[0]);
}

const panel_seed_ptx =
    \\.version 6.2
    \\.target sm_52
    \\.address_size 64
    \\.visible .entry seed(.param .u64 data,.param .u64 indices,.param .u64 updates,
    \\.param .u32 count,.param .u32 width) {
    \\.reg .pred p<4>;
    \\.reg .b32 r<12>;
    \\.reg .b64 d<12>;
    \\.reg .f64 f<2>;
    \\ld.param.u64 d0,[data]; ld.param.u64 d1,[indices]; ld.param.u64 d2,[updates];
    \\ld.param.u32 r0,[count]; ld.param.u32 r1,[width];
    \\mov.u32 r2,%ctaid.x; mov.u32 r3,%ntid.x; mov.u32 r4,%tid.x;
    \\mad.lo.u32 r5,r2,r3,r4; setp.ge.u32 p0,r5,r0; @p0 ret;
    \\rem.u32 r6,r5,17; cvt.rn.f64.u32 f0,r6;
    \\mul.wide.u32 d3,r5,8; add.u64 d4,d0,d3; st.global.f64 [d4],f0;
    \\div.u32 r7,r0,r1; setp.ge.u32 p1,r5,r7; @p1 ret;
    \\rem.u32 r8,r5,4; sub.u32 r9,r1,1; cvt.u64.u32 d5,r9;
    \\setp.eq.u32 p2,r8,0; selp.u64 d6,0,d5,p2;
    \\setp.eq.u32 p2,r8,2; selp.u64 d7,0xffffffffffffffff,d6,p2;
    \\setp.eq.u32 p2,r8,3; selp.u64 d8,0x100000000,d7,p2;
    \\add.u64 d9,d1,d3; st.global.u64 [d9],d8;
    \\mov.f64 f1,0d3ff0000000000000; add.u64 d10,d2,d3; st.global.f64 [d10],f1;
    \\ret;
    \\}
;

const panel_check_ptx =
    \\.version 6.2
    \\.target sm_52
    \\.address_size 64
    \\.visible .entry check(.param .u64 values,.param .u64 bad,.param .u32 count,
    \\.param .u32 width,.param .u32 mode) {
    \\.reg .pred p<6>;
    \\.reg .b32 r<18>;
    \\.reg .b64 d<6>;
    \\.reg .f64 f<3>;
    \\ld.param.u64 d0,[values]; ld.param.u64 d1,[bad]; ld.param.u32 r0,[count];
    \\ld.param.u32 r1,[width]; ld.param.u32 r2,[mode];
    \\mov.u32 r3,%ctaid.x; mov.u32 r4,%ntid.x; mov.u32 r5,%tid.x;
    \\mad.lo.u32 r6,r3,r4,r5; setp.ge.u32 p0,r6,r0; @p0 ret;
    \\setp.eq.u32 p1,r2,1; @p1 bra GATHER;
    \\rem.u32 r7,r6,17; setp.eq.u32 p1,r2,0; @p1 bra EXPECT;
    \\div.u32 r8,r6,r1; rem.u32 r9,r6,r1; rem.u32 r10,r8,4;
    \\sub.u32 r11,r1,1; setp.eq.u32 p2,r10,0; selp.u32 r12,0,r11,p2;
    \\setp.lt.u32 p3,r10,2; setp.eq.u32 p4,r9,r12; and.pred p5,p3,p4;
    \\selp.u32 r13,1,0,p5; add.u32 r7,r7,r13; bra EXPECT;
    \\GATHER:
    \\rem.u32 r10,r6,4; sub.u32 r11,r1,1; setp.eq.u32 p2,r10,0; selp.u32 r12,0,r11,p2;
    \\mad.lo.u32 r14,r6,r1,r12; rem.u32 r7,r14,17;
    \\EXPECT:
    \\cvt.rn.f64.u32 f0,r7; mul.wide.u32 d2,r6,8; add.u64 d3,d0,d2; ld.global.f64 f1,[d3];
    \\setp.neu.f64 p2,f0,f1; @!p2 ret;
    \\atom.global.or.b32 r15,[d1],1;
    \\ret;
    \\}
;

pub fn largeCudaSpan(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const extent: u64 = (@as(u64, 1) << 29) + 1;
    const data = try panelBuffer(handle, .f64, extent);
    const indices = try panelBuffer(handle, .u64, 1);
    const destination = try panelBuffer(handle, .f64, 1);
    try panelKernel(allocator, handle, span_seed_ptx, "tail", &.{ data, indices }, &.{}, 1);
    try handle.synchronize(.{ .scope = .device });
    var builder = try semantic.Builder.init(allocator, .standard);
    defer builder.deinit();
    const data_ty = try builder.tensor(.f64, &.{@intCast(extent)});
    const index_ty = try builder.tensor(.u64, &.{1});
    const out_ty = try builder.tensor(.f64, &.{1});
    var fb = try builder.beginFunction("span_indexing", &.{ data_ty, index_ty }, &.{out_ty});
    const result = try fb.gather(fb.parameter(0), fb.parameter(1), out_ty, .{ .axis = 0 });
    try fb.return_(&.{result});
    try fb.finish();
    const options = executable.FragmentCompilerOptions{ .artifact_format = .cuda_ptx };
    const fragment = try executable.loadFragment(
        allocator,
        handle,
        try executable.compileFragmentFromSemanticModule(
            allocator,
            handle,
            try builder.finish(),
            options,
        ),
        options,
    );
    defer fragment.deinit();
    try std.testing.expectEqual(@as(usize, 1), fragment.kernelCount());
    const plan = fragment.artifactPlan();
    const slots = [_]executable.binding.SlotBinding{
        .{ .slot_id = plan.input_slot_ids[0], .binding = data },
        .{ .slot_id = plan.input_slot_ids[1], .binding = indices },
        .{ .slot_id = plan.output_slot_ids[0], .binding = destination },
    };
    const planned = plan.kernels.items[0];
    const counter = try panelBuffer(handle, .u32, 1);
    var count = [_]u32{1};
    try handle.writeBuffer(.{ .handle = counter.handle, .bytes = std.mem.sliceAsBytes(&count) });
    const counts = [_]executable.binding.ElementCountBufferBinding{
        .{ .kernel_id = planned.kernel_id, .binding = counter },
    };
    var prepared = try fragment.prepareKernelLaunch(0, &slots, &counts, .{});
    try fragment.launchPreparedKernel(&prepared, .{});
    try handle.synchronize(.{ .scope = .device });
    var actual = [_]f64{0};
    try handle.readBuffer(
        .{ .handle = destination.handle, .bytes = std.mem.sliceAsBytes(&actual) },
    );
    try std.testing.expectEqual(@as(f64, 42.25), actual[0]);
    try libraryCudaGather(
        allocator,
        handle,
        .{ .axis_size = extent, .gathered = 1, .dtype = .f64, .index_dtype = .u64, .threads = 1 },
        &.{ destination, data, indices },
    );
    actual[0] = 0;
    try handle.readBuffer(
        .{ .handle = destination.handle, .bytes = std.mem.sliceAsBytes(&actual) },
    );
    try std.testing.expectEqual(@as(f64, 42.25), actual[0]);
}

const span_seed_ptx =
    \\.version 6.2
    \\.target sm_52
    \\.address_size 64
    \\.visible .entry tail(.param .u64 data,.param .u64 indices) {
    \\.reg .pred p;
    \\.reg .b32 r;
    \\.reg .b64 d<4>;
    \\.reg .f64 f;
    \\mov.u32 r,%tid.x; setp.ne.u32 p,r,0; @p ret;
    \\ld.param.u64 d0,[data]; ld.param.u64 d1,[indices];
    \\add.u64 d2,d0,0x100000000; mov.f64 f,0d4045200000000000; st.global.f64 [d2],f;
    \\mov.u64 d3,0xffffffffffffffff; st.global.u64 [d1],d3;
    \\ret;
    \\}
;

pub fn indexWidthExtrema(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
) !void {
    return indexWidthExtremaRoute(allocator, handle, format, false);
}

pub fn libraryIndexWidths(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
) !void {
    return indexWidthExtremaRoute(allocator, handle, format, true);
}

fn indexWidthExtremaRoute(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
    use_library: bool,
) !void {
    const caps = try handle.queryCapabilities();
    var data: [300]f32 align(64) = undefined;
    for (&data, 0..) |*value, ordinal| value.* = @floatFromInt(ordinal);
    var encoded: [6 * @sizeOf(u64)]u8 align(64) = undefined;
    var updates: [6]f32 align(64) = @splat(1);
    var output: [300]f32 align(64) = undefined;
    const dtypes = [_]@import("gpu_abi").DType{ .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64 };
    for (dtypes) |dtype| {
        const bytes = dtype.sizeOf();
        const bits: u7 = @intCast(bytes * 8);
        const maximum: i128 = if (dtype.isSignedInt())
            (@as(i128, 1) << (bits - 1)) - 1
        else
            (@as(i128, 1) << bits) - 1;
        const minimum: i128 = if (dtype.isSignedInt()) -(@as(i128, 1) << (bits - 1)) else 0;
        const cases = [_]i128{ minimum, if (dtype.isSignedInt())
            -1
        else
            maximum, 0, maximum, if (bytes == 8) @as(i128, 1) << 32 else 1, 2 };
        for (cases, 0..) |value, ordinal| {
            const raw: u128 = @bitCast(value);
            for (0..bytes) |byte| {
                encoded[ordinal * bytes + byte] = @truncate(raw >> @intCast(byte * 8));
            }
        }
        for ([_]usize{ 3, 300 }) |n| {
            for ([_]bool{ false, true }) |add| {
                if (use_library and add and caps.supportsDType(dtype)) {
                    var expected: [300]f32 = undefined;
                    @memcpy(expected[0..n], data[0..n]);
                    for (cases) |value| if (value >= 0 and value < n) {
                        expected[@intCast(value)] += 1;
                    };
                    try libraryAddCase(
                        allocator,
                        handle,
                        format,
                        .{
                            .axis_size = n,
                            .updates = cases.len,
                            .dtype = .f32,
                            .index_dtype = dtype,
                            .threads = 1,
                        },
                        std.mem.sliceAsBytes(data[0..n]),
                        encoded[0 .. cases.len * bytes],
                        std.mem.sliceAsBytes(&updates),
                        std.mem.sliceAsBytes(expected[0..n]),
                        1,
                    );
                    continue;
                }
                var builder = try semantic.Builder.init(allocator, .standard);
                defer builder.deinit();
                const data_ty = try builder.tensor(.f32, &.{@intCast(n)});
                const index_ty = try builder.tensor(dtype, &.{cases.len});
                const rows_ty = try builder.tensor(.f32, &.{cases.len});
                const out_ty = if (add) data_ty else rows_ty;
                const types: []const @import("accy_choir").ir.Type = if (add)
                    &.{ data_ty, index_ty, rows_ty }
                else
                    &.{ data_ty, index_ty };
                var fb = try builder.beginFunction("index_width_extrema", types, &.{out_ty});
                const result = if (add)
                    try fb.scatterAdd(
                        fb.parameter(0),
                        fb.parameter(1),
                        fb.parameter(2),
                        out_ty,
                        .{ .axis = 0 },
                    )
                else
                    try fb.gather(fb.parameter(0), fb.parameter(1), out_ty, .{ .axis = 0 });
                try fb.return_(&.{result});
                try fb.finish();
                var family: ?@import("../kernel/root.zig").OwnedKernelCallArtifact = null;
                defer if (family) |*value| value.deinit();
                var registry: @import("../artifact/root.zig").KernelCallRegistry = .{};
                if (use_library and !add and caps.supportsDType(dtype)) {
                    family = try @import(
                        "../kernel/library/root.zig",
                    ).indexing.createGatherFamilyArtifact(
                        allocator,
                        handle,
                        .{
                            .axis_size = n,
                            .gathered = cases.len,
                            .dtype = .f32,
                            .index_dtype = dtype,
                            .threads = 1,
                        },
                        .{ .limits = .testing, .format = format },
                    );
                    registry = family.?.registry();
                }
                const options = executable.FragmentCompilerOptions{
                    .artifact_format = format,
                    .kernel_call_registry = if (family != null) &registry else null,
                    .schedules = if (family != null) .of(.{ .gather = .{ .thread_blocks = 1 } }) else .{},
                };
                const module = try builder.finish();
                if (!caps.dtypes.contains(dtype)) {
                    try std.testing.expectError(
                        error.IndexDTypeUnsupported,
                        executable.compileFragmentFromSemanticModule(
                            allocator,
                            handle,
                            module,
                            options,
                        ),
                    );
                    continue;
                }
                const fragment = try executable.loadFragment(
                    allocator,
                    handle,
                    try executable.compileFragmentFromSemanticModule(
                        allocator,
                        handle,
                        module,
                        options,
                    ),
                    options,
                );
                defer fragment.deinit();
                var workspace = try executable.Workspace.init(
                    fragment,
                    allocator,
                    .single,
                    if (format.isNativeCpu()) .borrowed else .copied,
                );
                defer workspace.deinit();
                const ticket = workspace.acquire().ready;
                defer ticket.deinit();
                const inputs = [_][]const u8{
                    std.mem.sliceAsBytes(data[0..n]),
                    encoded[0 .. cases.len * bytes],
                    std.mem.sliceAsBytes(&updates),
                };
                const length = if (add) n else cases.len;
                try ticket.run(
                    inputs[0..if (add) 3 else 2],
                    &.{std.mem.sliceAsBytes(output[0..length])},
                );
                if (add) {
                    var expected: [300]f32 = undefined;
                    @memcpy(expected[0..n], data[0..n]);
                    for (cases) |value| {
                        if (value >= 0 and value < n) expected[@intCast(value)] += 1;
                    }
                    try std.testing.expectEqualSlices(f32, expected[0..n], output[0..n]);
                } else {
                    for (cases, output[0..length]) |value, actual| {
                        const selected: usize = @intCast(@min(@max(value, 0), n - 1));
                        try std.testing.expectEqual(data[selected], actual);
                    }
                }
            }
        }
    }
}

pub fn widenedHalfAdd(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
) !void {
    const caps = try handle.queryCapabilities();
    for ([_]@import("gpu_abi").DType{ .f16, .bf16 }) |dtype| {
        var builder = try semantic.Builder.init(allocator, .standard);
        defer builder.deinit();
        const data_ty = try builder.tensor(dtype, &.{1});
        const index_ty = try builder.tensor(.u64, &.{2});
        const updates_ty = try builder.tensor(dtype, &.{2});
        var fb = try builder.beginFunction(
            "widened_half_add",
            &.{ data_ty, index_ty, updates_ty },
            &.{data_ty},
        );
        const result = try fb.scatterAdd(
            fb.parameter(0),
            fb.parameter(1),
            fb.parameter(2),
            data_ty,
            .{ .axis = 0 },
        );
        try fb.return_(&.{result});
        try fb.finish();
        const options = executable.FragmentCompilerOptions{ .artifact_format = format };
        const module = try builder.finish();
        if (!caps.dtypes.contains(dtype)) {
            try std.testing.expectError(
                error.CapabilityMismatch,
                executable.compileFragmentFromSemanticModule(allocator, handle, module, options),
            );
            continue;
        }
        const fragment = try executable.loadFragment(
            allocator,
            handle,
            try executable.compileFragmentFromSemanticModule(allocator, handle, module, options),
            options,
        );
        defer fragment.deinit();
        var workspace = try executable.Workspace.init(
            fragment,
            allocator,
            .single,
            if (format.isNativeCpu()) .borrowed else .copied,
        );
        defer workspace.deinit();
        const ticket = workspace.acquire().ready;
        defer ticket.deinit();
        var base align(64) = [_]u16{if (dtype == .f16) 0x3c00 else 0x3f80};
        const half_ulp: u16 = if (dtype == .f16) 0x1000 else 0x3b80;
        var updates align(64) = [_]u16{ half_ulp, half_ulp };
        var indices align(64) = [_]u64{ 0, 0 };
        var actual align(64) = [_]u16{0};
        try ticket.run(&.{
            std.mem.sliceAsBytes(&base),
            std.mem.sliceAsBytes(&indices),
            std.mem.sliceAsBytes(&updates),
        }, &.{std.mem.sliceAsBytes(&actual)});
        try std.testing.expectEqual(@as(u16, if (dtype == .f16) 0x3c01 else 0x3f81), actual[0]);
    }
}

pub fn libraryAdd(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
) !void {
    const library = @import("../kernel/library/root.zig");
    const caps = try handle.queryCapabilities();
    const indices = [_]u64{ 0, 0, 0 };
    for ([_]@import("gpu_abi").DType{ .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64 }) |dtype| {
        if (!caps.supportsDType(dtype)) continue;
        const width = dtype.sizeOf();
        const bits: u7 = @intCast(width * 8);
        const maximum: u128 =
            (@as(u128, 1) << (bits - @as(u7, @intFromBool(dtype.isSignedInt())))) - 1;
        var base: [8]u8 = undefined;
        var updates: [16]u8 = undefined;
        var expected: [8]u8 = undefined;
        for (0..width) |byte| {
            const shift: u7 = @intCast(byte * 8);
            base[byte] = @truncate((maximum - 1) >> shift);
            updates[byte] = @truncate(@as(u128, 5) >> shift);
            updates[width + byte] = @truncate(@as(u128, 2) >> shift);
            expected[byte] = @truncate((maximum + 6) >> shift);
        }
        try libraryAddCase(
            allocator,
            handle,
            format,
            .{ .axis_size = 1, .updates = 2, .dtype = dtype, .index_dtype = .u64, .threads = 1 },
            base[0..width],
            std.mem.sliceAsBytes(indices[0..2]),
            updates[0 .. 2 * width],
            expected[0..width],
            if (dtype == .i32 or dtype == .u32) 2 else 1,
        );
    }
    {
        const base = [_]f32{1e20};
        const updates = [_]f32{ -1e20, 1, 2 };
        const expected = [_]f32{3};
        try libraryAddCase(
            allocator,
            handle,
            format,
            .{ .axis_size = 1, .updates = 3, .dtype = .f32, .index_dtype = .u64, .threads = 1 },
            std.mem.sliceAsBytes(&base),
            std.mem.sliceAsBytes(&indices),
            std.mem.sliceAsBytes(&updates),
            std.mem.sliceAsBytes(&expected),
            1,
        );
    }
    if (caps.supportsDType(.f64)) {
        const base = [_]f64{1e200};
        const updates = [_]f64{ -1e200, 1, 2 };
        const expected = [_]f64{3};
        try libraryAddCase(
            allocator,
            handle,
            format,
            .{ .axis_size = 1, .updates = 3, .dtype = .f64, .index_dtype = .u64, .threads = 1 },
            std.mem.sliceAsBytes(&base),
            std.mem.sliceAsBytes(&indices),
            std.mem.sliceAsBytes(&updates),
            std.mem.sliceAsBytes(&expected),
            1,
        );
    }
    for ([_]@import("gpu_abi").DType{ .f16, .bf16 }) |dtype| {
        if (!caps.supportsDType(dtype)) continue;
        const base = [_]u16{if (dtype == .f16) 0x3c00 else 0x3f80};
        const half: u16 = if (dtype == .f16) 0x1000 else 0x3b80;
        const updates = [_]u16{ half, half };
        const expected = [_]u16{if (dtype == .f16) 0x3c01 else 0x3f81};
        try libraryAddCase(
            allocator,
            handle,
            format,
            .{ .axis_size = 1, .updates = 2, .dtype = dtype, .index_dtype = .u64, .threads = 1 },
            std.mem.sliceAsBytes(&base),
            std.mem.sliceAsBytes(indices[0..2]),
            std.mem.sliceAsBytes(&updates),
            std.mem.sliceAsBytes(&expected),
            1,
        );
    }
    {
        const base = [_]u32{ 0x80000000, 0x7fc12345 };
        try libraryAddCase(allocator, handle, format, .{
            .axis_size = 2,
            .updates = 0,
            .dtype = .f32,
            .index_dtype = .u64,
            .threads = 1,
        }, std.mem.sliceAsBytes(&base), &.{}, &.{}, std.mem.sliceAsBytes(&base), 1);
    }
    {
        const base = [_]f32{1};
        const updates = [_]f32{2};
        const expected = [_]f32{3};
        try libraryAddCase(
            allocator,
            handle,
            format,
            .{ .axis_size = 1, .updates = 1, .dtype = .f32, .index_dtype = .u64, .threads = 1 },
            std.mem.sliceAsBytes(&base),
            std.mem.sliceAsBytes(indices[0..1]),
            std.mem.sliceAsBytes(&updates),
            std.mem.sliceAsBytes(&expected),
            1,
        );
    }
    {
        const base = [_]i32{ std.math.maxInt(i32), 100, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100 };
        const expected = [_]i32{ -2147483645, 106, 10, 20, 30, 40, 50, 60, 92, 104, 101, 112 };
        const ids = [_]u64{
            0,
            0,
            std.math.maxInt(u64),
            @as(u64, 1) << 32,
            1,
            2,
            1,
            std.math.maxInt(u64),
        };
        const values = [_]i32{ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };
        for ([_]@import("gpu_abi").DType{ .i32, .u32 }) |dtype| try libraryAddCase(
            allocator,
            handle,
            format,
            .{
                .batches = 2,
                .axis_size = 3,
                .inner = 2,
                .updates = 4,
                .dtype = dtype,
                .index_dtype = .u64,
                .threads = 4,
            },
            std.mem.sliceAsBytes(&base),
            std.mem.sliceAsBytes(&ids),
            std.mem.sliceAsBytes(&values),
            std.mem.sliceAsBytes(&expected),
            2,
        );
    }
    var selected = (try library.selectOwned(allocator, .{ .scatter_add = .{
        .dtype = .f32,
        .axis_size = 1,
        .updates = 3,
        .schedule = .{ .thread_blocks = 1 },
    } })) orelse return error.TestExpectedScatterAdd;
    defer selected.deinit();
    try std.testing.expect(
        std.mem.indexOf(u8, selected.descriptor.metadata.target, "_fold") == null,
    );
}

const DType = @import("gpu_abi").DType;
const Options = @import("../indexing.zig").Options;
const Geometry = @import("../indexing.zig").Geometry;

fn readIndex(bytes: []const u8, dtype: DType, ordinal: u64) i128 {
    const width = dtype.sizeOf();
    const start: usize = @intCast(ordinal * width);
    var raw: u64 = 0;
    for (bytes[start..][0..width], 0..) |byte, position| {
        raw |= @as(u64, byte) << @intCast(position * 8);
    }
    if (!dtype.isSignedInt()) return raw;
    const bits: u7 = @intCast(width * 8);
    const value: i128 = raw;
    return if (value >= @as(i128, 1) << (bits - 1)) value - (@as(i128, 1) << bits) else value;
}

fn writeIndex(bytes: []u8, dtype: DType, ordinal: usize, value: i128) void {
    const width = dtype.sizeOf();
    const raw: u128 = @bitCast(value);
    for (bytes[ordinal * width ..][0..width], 0..) |*byte, position| {
        byte.* = @truncate(raw >> @intCast(position * 8));
    }
}

fn setOracle(
    geometry: Geometry,
    data: []const u8,
    indices: []const u8,
    updates: []const u8,
    dtype: DType,
    index_dtype: DType,
    output: []u8,
) void {
    @memcpy(output, data);
    const width = dtype.sizeOf();
    for (0..geometry.p) |p| for (0..geometry.o) |o| for (0..geometry.u) |u| {
        const value = readIndex(indices, index_dtype, p * geometry.u + u);
        if (value < 0 or value >= geometry.n) continue;
        const row = p * geometry.o + o;
        const selected: u64 = @intCast(value);
        for (0..geometry.i) |inner| {
            const target = ((row * geometry.n + selected) * geometry.i + inner) * width;
            const source = ((row * geometry.u + u) * geometry.i + inner) * width;
            @memcpy(
                output[@intCast(target)..][0..width],
                updates[@intCast(source)..][0..width],
            );
        }
    };
}

const SetRun = struct { indices: []const u8, updates: []const u8 };

fn generatedSetCase(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
    mode: executable.binding.BindingMode,
    dtype: DType,
    index_dtype: DType,
    data_dims: []const i64,
    index_dims: []const i64,
    options: Options,
    data: []const u8,
    runs: []const SetRun,
) !void {
    const geometry = try Geometry.init(data_dims, index_dims, options);
    var builder = try semantic.Builder.init(allocator, .standard);
    defer builder.deinit();
    const data_ty = try builder.tensor(dtype, data_dims);
    const indices_ty = try builder.tensor(index_dtype, index_dims);
    const update_dims = try allocator.alloc(i64, data_dims.len - 1 + index_dims.len - options.batch_dims);
    defer allocator.free(update_dims);
    const axis: usize = @intCast(options.axis);
    @memcpy(update_dims[0..axis], data_dims[0..axis]);
    @memcpy(update_dims[axis..][0 .. index_dims.len - options.batch_dims], index_dims[options.batch_dims..]);
    @memcpy(
        update_dims[axis + index_dims.len - options.batch_dims ..],
        data_dims[axis + 1 ..],
    );
    const updates_ty = try builder.tensor(dtype, update_dims);
    var fb = try builder.beginFunction(
        "scatter_set_case",
        &.{ data_ty, indices_ty, updates_ty },
        &.{data_ty},
    );
    const out = try fb.scatter(fb.parameter(0), fb.parameter(1), fb.parameter(2), data_ty, options);
    try fb.return_(&.{out});
    try fb.finish();
    const compiled = try executable.compileFragmentFromSemanticModule(
        allocator,
        handle,
        try builder.finish(),
        .{ .artifact_format = format },
    );
    const fragment = try executable.loadFragment(
        allocator,
        handle,
        compiled,
        .{ .artifact_format = format },
    );
    defer fragment.deinit();
    const stages: usize = if (geometry.data_count == 0) 0 else if (geometry.u == 0) 1 else 4;
    try std.testing.expectEqual(stages, fragment.kernelCount());
    if (stages == 4) {
        const graph = compiled.launchPlan();
        try std.testing.expectEqual(@as(usize, 3), graph.dependencies.len);
        const reversed = [_]executable.LaunchGraphNode{
            .{ .kernel_index = 3 },
            .{ .kernel_index = 2 },
            .{ .kernel_index = 1 },
            .{ .kernel_index = 0 },
        };
        try std.testing.expectError(error.InvalidArtifact, executable.validateLaunchGraph(
            allocator,
            compiled.artifactPlan(),
            .{ .nodes = &reversed },
            false,
        ));
    }
    var workspace = try executable.Workspace.init(fragment, allocator, .single, mode);
    defer workspace.deinit();
    const ticket = workspace.acquire().ready;
    defer ticket.deinit();
    const width = dtype.sizeOf();
    const data_copy = try allocator.alignedAlloc(u8, .@"64", @max(data.len, 1));
    defer allocator.free(data_copy);
    @memcpy(data_copy[0..data.len], data);
    const output = try allocator.alignedAlloc(u8, .@"64", @max(data.len, 1));
    defer allocator.free(output);
    const expected = try allocator.alloc(u8, data.len);
    defer allocator.free(expected);
    for (runs) |run| {
        try std.testing.expectEqual(geometry.index_count * index_dtype.sizeOf(), run.indices.len);
        try std.testing.expectEqual(geometry.gathered_count * width, run.updates.len);
        const indices = try allocator.alignedAlloc(u8, .@"64", @max(run.indices.len, 1));
        defer allocator.free(indices);
        @memcpy(indices[0..run.indices.len], run.indices);
        const updates = try allocator.alignedAlloc(u8, .@"64", @max(run.updates.len, 1));
        defer allocator.free(updates);
        @memcpy(updates[0..run.updates.len], run.updates);
        setOracle(geometry, data, run.indices, run.updates, dtype, index_dtype, expected);
        const inputs = [_][]const u8{
            data_copy[0..data.len],
            indices[0..run.indices.len],
            updates[0..run.updates.len],
        };
        const outputs = [_][]u8{output[0..data.len]};
        @memset(output, 0xa5);
        try ticket.run(&inputs, &outputs);
        try std.testing.expectEqualSlices(u8, expected, output[0..data.len]);
        try std.testing.expectEqualSlices(u8, data, data_copy[0..data.len]);
    }
}

pub fn generatedSet(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
    mode: executable.binding.BindingMode,
) !void {
    const caps = try handle.queryCapabilities();
    const data8 = [_]f32{ 10, 11, 12, 13, 14, 15, 16, 17 };
    const upd4 = [_]f32{ 100, 200, 300, 400 };
    const i32s = struct {
        fn bytes(comptime values: [4]i32) *const [16]u8 {
            return std.mem.asBytes(&values);
        }
    }.bytes;
    try generatedSetCase(allocator, handle, format, mode, .f32, .i32, &.{8}, &.{4}, .{ .axis = 0 }, std.mem.sliceAsBytes(&data8), &.{
        .{ .indices = i32s(.{ 3, 0, 3, 9 }), .updates = std.mem.sliceAsBytes(&upd4) },
        .{ .indices = i32s(.{ 3, -1, 8, -1 }), .updates = std.mem.sliceAsBytes(&upd4) },
        .{ .indices = i32s(.{ -1, 8, 100, std.math.minInt(i32) }), .updates = std.mem.sliceAsBytes(&upd4) },
        .{ .indices = i32s(.{ 3, 0, 3, 9 }), .updates = std.mem.sliceAsBytes(&upd4) },
    });

    var data300: [300]f32 = undefined;
    for (&data300, 0..) |*value, ordinal| value.* = @floatFromInt(ordinal);
    const upd6 = [_]f32{ -1, -2, -3, -4, -5, -6 };
    for ([_]DType{ .i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64 }) |index_dtype| {
        const bytes = index_dtype.sizeOf();
        const bits: u7 = @intCast(bytes * 8);
        const maximum: i128 = if (index_dtype.isSignedInt())
            (@as(i128, 1) << (bits - 1)) - 1
        else
            (@as(i128, 1) << bits) - 1;
        const minimum: i128 = if (index_dtype.isSignedInt()) -(@as(i128, 1) << (bits - 1)) else 0;
        const cases = [_]i128{ minimum, maximum, 2, if (bytes == 8) (@as(i128, 1) << 32) + 1 else 1, 2, 1 };
        var encoded: [6 * 8]u8 = undefined;
        for (cases, 0..) |value, ordinal| writeIndex(&encoded, index_dtype, ordinal, value);
        const indices_bytes = encoded[0 .. 6 * bytes];
        for ([_]i64{ 3, 300 }) |n| {
            const data_bytes = std.mem.sliceAsBytes(data300[0..@intCast(n)]);
            if (!caps.supportsDType(index_dtype)) {
                try std.testing.expectError(error.IndexDTypeUnsupported, generatedSetCase(
                    allocator,
                    handle,
                    format,
                    mode,
                    .f32,
                    index_dtype,
                    &.{n},
                    &.{6},
                    .{ .axis = 0 },
                    data_bytes,
                    &.{.{ .indices = indices_bytes, .updates = std.mem.sliceAsBytes(&upd6) }},
                ));
                continue;
            }
            try generatedSetCase(allocator, handle, format, mode, .f32, index_dtype, &.{n}, &.{6}, .{ .axis = 0 }, data_bytes, &.{
                .{ .indices = indices_bytes, .updates = std.mem.sliceAsBytes(&upd6) },
            });
        }
    }

    const shapes = [_][5]u8{
        .{ 1, 1, 1, 1, 1 }, .{ 1, 1, 5, 7, 1 }, .{ 1, 3, 5, 7, 1 }, .{ 1, 1, 5, 7, 3 },
        .{ 2, 1, 5, 3, 1 }, .{ 2, 3, 2, 7, 2 }, .{ 3, 2, 1, 2, 2 }, .{ 1, 4, 8, 1, 2 },
    };
    var random = std.Random.DefaultPrng.init(0x5ca77e4);
    for (shapes) |shape| {
        const p: i64 = shape[0];
        const o: i64 = shape[1];
        const n: i64 = shape[2];
        const u: i64 = shape[3];
        const inner: i64 = shape[4];
        const data_values = try allocator.alloc(f32, @intCast(p * o * n * inner));
        defer allocator.free(data_values);
        for (data_values, 0..) |*value, ordinal| value.* = @floatFromInt(ordinal);
        const update_values = try allocator.alloc(f32, @intCast(p * o * u * inner));
        defer allocator.free(update_values);
        for (update_values, 0..) |*value, ordinal| value.* = -@as(f32, @floatFromInt(ordinal + 1));
        const index_values = try allocator.alloc(i32, @intCast(p * u));
        defer allocator.free(index_values);
        for (index_values) |*value| value.* = random.random().intRangeAtMost(i32, -1, @intCast(n));
        try generatedSetCase(allocator, handle, format, mode, .f32, .i32, &.{ p, o, n, inner }, &.{ p, u }, .{ .axis = 2, .batch_dims = 1 }, std.mem.sliceAsBytes(data_values), &.{.{
            .indices = std.mem.sliceAsBytes(index_values),
            .updates = std.mem.sliceAsBytes(update_values),
        }});
    }

    const data42 = [_]f32{ 0, 1, 2, 3, 4, 5, 6, 7 };
    const upd222 = [_]f32{ 10, 11, 12, 13, 14, 15, 16, 17 };
    try generatedSetCase(allocator, handle, format, mode, .f32, .i32, &.{ 4, 2 }, &.{ 2, 2 }, .{ .axis = 0 }, std.mem.sliceAsBytes(&data42), &.{.{
        .indices = i32s(.{ 1, 1, -1, 3 }),
        .updates = std.mem.sliceAsBytes(&upd222),
    }});

    const bits_data = [_]u32{ 0x80000000, 0x7fa12345, 0x00000001 };
    const bits_updates = [_]u32{ 0x7f812345, 0x80000000 };
    const bit_indices = [_]u64{ 1, 0 };
    try generatedSetCase(allocator, handle, format, mode, .f32, .u64, &.{3}, &.{2}, .{ .axis = 0 }, std.mem.sliceAsBytes(&bits_data), &.{.{
        .indices = std.mem.sliceAsBytes(&bit_indices),
        .updates = std.mem.sliceAsBytes(&bits_updates),
    }});
    for ([_]DType{ .f16, .bf16 }) |half| {
        if (!caps.supportsDType(half)) continue;
        const half_data = [_]u16{ 0x7c01, 0xffff, 0x8000 };
        const half_updates = [_]u16{ 0x7d55, 0xfe01 };
        const half_indices = [_]i32{ 2, 0 };
        try generatedSetCase(allocator, handle, format, mode, half, .i32, &.{3}, &.{2}, .{ .axis = 0 }, std.mem.sliceAsBytes(&half_data), &.{.{
            .indices = std.mem.sliceAsBytes(&half_indices),
            .updates = std.mem.sliceAsBytes(&half_updates),
        }});
    }

    for ([_]bool{ false, true }) |add| try aliasedScatter(allocator, handle, format, add);

    try generatedSetCase(allocator, handle, format, mode, .f32, .i32, &.{3}, &.{0}, .{ .axis = 0 }, std.mem.sliceAsBytes(&bits_data), &.{.{
        .indices = &.{},
        .updates = &.{},
    }});
    try generatedSetCase(allocator, handle, format, mode, .f32, .i32, &.{0}, &.{2}, .{ .axis = 0 }, &.{}, &.{.{
        .indices = std.mem.asBytes(&[_]i32{ 0, 1 }),
        .updates = std.mem.asBytes(&[_]f32{ 1, 2 }),
    }});
}

fn aliasedScatter(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
    add: bool,
) !void {
    var builder = try semantic.Builder.init(allocator, .standard);
    defer builder.deinit();
    const data_ty = try builder.tensor(.f32, &.{4});
    const indices_ty = try builder.tensor(.i32, &.{4});
    var fb = try builder.beginFunction(
        "aliased_scatter",
        &.{ data_ty, indices_ty },
        &.{data_ty},
    );
    const out = if (add)
        try fb.scatterAdd(fb.parameter(0), fb.parameter(1), fb.parameter(0), data_ty, .{ .axis = 0 })
    else
        try fb.scatter(fb.parameter(0), fb.parameter(1), fb.parameter(0), data_ty, .{ .axis = 0 });
    try fb.return_(&.{out});
    try fb.finish();
    const compiled = try executable.compileFragmentFromSemanticModule(
        allocator,
        handle,
        try builder.finish(),
        .{ .artifact_format = format },
    );
    const fragment = try executable.loadFragment(
        allocator,
        handle,
        compiled,
        .{ .artifact_format = format },
    );
    defer fragment.deinit();
    var data: [4]f32 align(64) = .{ 1, 2, 4, 8 };
    var indices: [4]i32 align(64) = .{ 3, 3, 0, -1 };
    var output: [4]f32 align(64) = undefined;
    const expected: [4]f32 = if (add) .{ 5, 2, 4, 11 } else .{ 4, 2, 4, 2 };
    var workspace = try executable.Workspace.init(fragment, allocator, .single, .copied);
    defer workspace.deinit();
    const ticket = workspace.acquire().ready;
    defer ticket.deinit();
    const inputs = [_][]const u8{ std.mem.sliceAsBytes(&data), std.mem.sliceAsBytes(&indices) };
    const outputs = [_][]u8{std.mem.sliceAsBytes(&output)};
    try ticket.run(&inputs, &outputs);
    try std.testing.expectEqualSlices(f32, &expected, &output);
}

pub fn contendedSet(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
) !void {
    const n = 1024;
    const u = 1000000;
    const data = try allocator.alloc(f32, n);
    defer allocator.free(data);
    for (data, 0..) |*value, ordinal| value.* = @floatFromInt(ordinal);
    const indices = try allocator.alloc(i32, u);
    defer allocator.free(indices);
    const updates = try allocator.alloc(f32, u);
    defer allocator.free(updates);
    var random = std.Random.DefaultPrng.init(0x1d2e3f);
    for (indices, updates, 0..) |*index, *update, ordinal| {
        index.* = random.random().intRangeAtMost(i32, -1, n);
        update.* = @floatFromInt(ordinal);
    }
    try generatedSetCase(allocator, handle, format, .copied, .f32, .i32, &.{n}, &.{u}, .{ .axis = 0 }, std.mem.sliceAsBytes(data), &.{
        .{ .indices = std.mem.sliceAsBytes(indices), .updates = std.mem.sliceAsBytes(updates) },
        .{ .indices = std.mem.sliceAsBytes(indices), .updates = std.mem.sliceAsBytes(updates) },
    });
}

pub fn contendedAdd(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
) !void {
    const n = 16;
    const u = 100000;
    var builder = try semantic.Builder.init(allocator, .standard);
    defer builder.deinit();
    const data_ty = try builder.tensor(.i32, &.{n});
    const indices_ty = try builder.tensor(.i32, &.{u});
    const updates_ty = try builder.tensor(.i32, &.{u});
    var fb = try builder.beginFunction(
        "contended_add",
        &.{ data_ty, indices_ty, updates_ty },
        &.{data_ty},
    );
    const added = try fb.scatterAdd(
        fb.parameter(0),
        fb.parameter(1),
        fb.parameter(2),
        data_ty,
        .{ .axis = 0 },
    );
    try fb.return_(&.{added});
    try fb.finish();
    const compiled = try executable.compileFragmentFromSemanticModule(
        allocator,
        handle,
        try builder.finish(),
        .{ .artifact_format = format },
    );
    const fragment = try executable.loadFragment(
        allocator,
        handle,
        compiled,
        .{ .artifact_format = format },
    );
    defer fragment.deinit();
    var data: [n]i32 align(64) = @splat(0);
    var output: [n]i32 align(64) = undefined;
    var expected: [n]i32 = @splat(0);
    const indices = try allocator.alignedAlloc(i32, .@"64", u);
    defer allocator.free(indices);
    const updates = try allocator.alignedAlloc(i32, .@"64", u);
    defer allocator.free(updates);
    for (indices, updates, 0..) |*index, *update, ordinal| {
        const selected: i32 = @intCast(ordinal * 7 % n);
        index.* = selected;
        update.* = 1;
        expected[@intCast(selected)] += 1;
    }
    var workspace = try executable.Workspace.init(fragment, allocator, .single, .copied);
    defer workspace.deinit();
    const ticket = workspace.acquire().ready;
    defer ticket.deinit();
    const inputs = [_][]const u8{
        std.mem.sliceAsBytes(&data),
        std.mem.sliceAsBytes(indices),
        std.mem.sliceAsBytes(updates),
    };
    const outputs = [_][]u8{std.mem.sliceAsBytes(&output)};
    try ticket.run(&inputs, &outputs);
    try std.testing.expectEqualSlices(i32, &expected, &output);
}

fn librarySetCase(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
    instance: @import("../kernel/library/root.zig").indexing.Scatter,
    data: []const u8,
    indices: []const u8,
    updates: []const u8,
) !void {
    const library = @import("../kernel/library/root.zig");
    const geometry = try instance.geometry();
    var selected = (try library.selectOwned(allocator, .{ .scatter = .{
        .dtype = instance.dtype,
        .index_dtype = instance.index_dtype,
        .batches = instance.batches,
        .outer = instance.outer,
        .axis_size = instance.axis_size,
        .updates = instance.updates,
        .inner = instance.inner,
        .schedule = .{ .thread_blocks = instance.threads },
    } })) orelse return error.TestExpectedScatter;
    defer selected.deinit();
    var package = (try library.createOwnedKernelCallPipelinePackage(
        allocator,
        handle,
        selected,
        .{ .limits = .testing, .format = format },
    )) orelse return error.TestExpectedScatterPipeline;
    defer package.deinit();
    var pool = try executable.loadPipelineArtifacts(
        allocator,
        handle,
        package.pipeline.value,
        package.registry(),
        format,
    );
    defer pool.deinit();
    const views = [_][]const u8{ data, indices, updates, data };
    const types = [_]DType{ instance.dtype, instance.index_dtype, instance.dtype, instance.dtype };
    const counts = [_]u64{
        geometry.data_count,
        geometry.index_count,
        geometry.gathered_count,
        geometry.data_count,
    };
    var buffers: [4]gpu.BufferBinding = undefined;
    var initialized: usize = 0;
    defer for (buffers[0..initialized]) |buffer| handle.destroyObject(buffer.handle.id);
    for (views, types, counts, 0..) |bytes, dtype, count, ordinal| {
        const buffer = try handle.allocateBuffer(.{
            .byte_size = @max(bytes.len, 1),
            .alignment = 256,
            .dtype = dtype,
            .element_count = count,
        });
        buffers[ordinal] = .{ .handle = buffer, .access = if (ordinal == 3)
            .read_write
        else
            .read_only, .ownership = buffer.ownership, .byte_size = buffer.byte_size };
        initialized += 1;
        if (ordinal != 3 and bytes.len != 0) {
            try handle.writeBuffer(.{ .handle = buffer, .bytes = bytes });
        }
    }
    const expected = try allocator.alloc(u8, data.len);
    defer allocator.free(expected);
    setOracle(geometry, data, indices, updates, instance.dtype, instance.index_dtype, expected);
    const observed = try allocator.alloc(u8, data.len);
    defer allocator.free(observed);
    const arguments = try library.indexing.scatterRuntimeArguments(instance);

    const words = geometry.winnerCount();
    const winner = try handle.allocateBuffer(.{
        .byte_size = @max(words, 1) * 4,
        .alignment = 256,
        .dtype = .u32,
        .element_count = words,
    });
    defer handle.destroyObject(winner.id);
    const stale = try allocator.alloc(u32, @intCast(@max(words, 1)));
    defer allocator.free(stale);
    @memset(stale, 100);
    const provided = [_]gpu.BufferBinding{.{
        .handle = winner,
        .access = .read_write,
        .ownership = winner.ownership,
        .byte_size = winner.byte_size,
    }};
    for ([_]bool{ true, true, false }) |caller_scratch| {
        if (caller_scratch) {
            try handle.writeBuffer(.{ .handle = winner, .bytes = std.mem.sliceAsBytes(stale) });
        }
        try executable.launchPipeline(allocator, handle, .{
            .pipeline = package.pipeline.value,
            .registry = package.registry(),
            .format = format,
            .operands = buffers[0..3],
            .results = buffers[3..4],
            .runtime_scalar_arguments = &arguments,
            .intermediates = if (caller_scratch and geometry.u != 0) &provided else null,
            .artifacts = &pool,
        });
        try handle.synchronize(.{ .scope = .device });
        try handle.readBuffer(.{ .handle = buffers[3].handle, .bytes = observed });
        try std.testing.expectEqualSlices(u8, expected, observed);
        try handle.readBuffer(.{ .handle = buffers[0].handle, .bytes = observed });
        try std.testing.expectEqualSlices(u8, data, observed);
    }
}

pub fn librarySet(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
) !void {
    const caps = try handle.queryCapabilities();
    const data = [_]f32{ 10, 11, 12, 13, 14, 15 };
    const updates = [_]f32{ 100, 200, 300, 400 };
    const narrow = [_]i32{ 2, -1, 2, 6 };
    try librarySetCase(allocator, handle, format, .{
        .axis_size = 6,
        .updates = 4,
        .threads = 1,
    }, std.mem.sliceAsBytes(&data), std.mem.sliceAsBytes(&narrow), std.mem.sliceAsBytes(&updates));
    const wide = [_]u64{ std.math.maxInt(u64), (@as(u64, 1) << 32) + 1, 4, 4 };
    if (caps.supportsDType(.u64)) try librarySetCase(allocator, handle, format, .{
        .axis_size = 6,
        .updates = 4,
        .index_dtype = .u64,
        .threads = 2,
    }, std.mem.sliceAsBytes(&data), std.mem.sliceAsBytes(&wide), std.mem.sliceAsBytes(&updates));
    const batched = [_]i32{ 0, 0, 2, 9 };
    try librarySetCase(allocator, handle, format, .{
        .batches = 2,
        .axis_size = 3,
        .updates = 2,
        .threads = 1,
    }, std.mem.sliceAsBytes(&data), std.mem.sliceAsBytes(&batched), std.mem.sliceAsBytes(&updates));
    var slices_data: [30]f32 = undefined;
    for (&slices_data, 0..) |*value, element| value.* = @floatFromInt(element + 10);
    var slices_updates: [36]f32 = undefined;
    for (&slices_updates, 0..) |*value, element| value.* = @floatFromInt(element + 100);
    const slices_indices = [_]i32{ 4, 1, -2, 1, 6, 0 };
    try librarySetCase(allocator, handle, format, .{
        .outer = 2,
        .axis_size = 5,
        .updates = 6,
        .inner = 3,
        .threads = 32,
    }, std.mem.sliceAsBytes(&slices_data), std.mem.sliceAsBytes(&slices_indices), std.mem.sliceAsBytes(&slices_updates));
    try librarySetCase(allocator, handle, format, .{
        .axis_size = 6,
        .updates = 0,
        .threads = 1,
    }, std.mem.sliceAsBytes(&data), &.{}, &.{});
}

fn libraryAddCase(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    format: @import("gpu_abi").ArtifactFormat,
    instance: @import("../kernel/library/root.zig").indexing.ScatterAdd,
    base: []const u8,
    indices: []const u8,
    updates: []const u8,
    expected: []const u8,
    stage_count: usize,
) !void {
    const library = @import("../kernel/library/root.zig");
    var selected = (try library.selectOwned(allocator, .{ .scatter_add = .{
        .dtype = instance.dtype,
        .index_dtype = instance.index_dtype,
        .batches = instance.batches,
        .outer = instance.outer,
        .axis_size = instance.axis_size,
        .updates = instance.updates,
        .inner = instance.inner,
        .schedule = .{ .thread_blocks = instance.threads },
    } })) orelse return error.TestExpectedScatterAdd;
    defer selected.deinit();
    var package = (try library.createOwnedKernelCallPipelinePackage(
        allocator,
        handle,
        selected,
        .{ .limits = .testing, .format = format },
    )) orelse return error.TestExpectedScatterAddPipeline;
    defer package.deinit();
    try std.testing.expectEqual(stage_count, package.pipeline.value.stages.len);
    var pool = try executable.loadPipelineArtifacts(
        allocator,
        handle,
        package.pipeline.value,
        package.registry(),
        format,
    );
    defer pool.deinit();
    const geometry = try instance.geometry();
    const sizes = try geometry.spans(instance.dtype, instance.index_dtype);
    try std.testing.expectEqual(sizes.data, base.len);
    try std.testing.expectEqual(sizes.indices, indices.len);
    try std.testing.expectEqual(sizes.gathered, updates.len);
    try std.testing.expectEqual(base.len, expected.len);
    const views = [_][]const u8{ base, indices, updates, expected };
    const types = [_]@import("gpu_abi").DType{
        instance.dtype,
        instance.index_dtype,
        instance.dtype,
        instance.dtype,
    };
    const counts = [_]u64{
        geometry.data_count,
        geometry.index_count,
        geometry.gathered_count,
        geometry.data_count,
    };
    var buffers: [4]gpu.BufferBinding = undefined;
    var initialized: usize = 0;
    defer for (buffers[0..initialized]) |buffer| handle.destroyObject(buffer.handle.id);
    for (views, types, counts, 0..) |bytes, dtype, count, ordinal| {
        const buffer = try handle.allocateBuffer(.{
            .byte_size = @max(bytes.len, 1),
            .alignment = 256,
            .dtype = dtype,
            .element_count = count,
        });
        buffers[ordinal] = .{ .handle = buffer, .access = if (ordinal == 3)
            .read_write
        else
            .read_only, .ownership = buffer.ownership, .byte_size = buffer.byte_size };
        initialized += 1;
        if (ordinal != 3 and bytes.len != 0) {
            try handle.writeBuffer(.{ .handle = buffer, .bytes = bytes });
        }
    }
    try std.testing.expect(buffers[0].handle.id != buffers[3].handle.id);
    const arguments = try library.indexing.scatterAddRuntimeArguments(instance);
    const observed = try allocator.alloc(u8, expected.len);
    defer allocator.free(observed);
    for (0..2) |_| {
        try executable.launchPipeline(allocator, handle, .{
            .pipeline = package.pipeline.value,
            .registry = package.registry(),
            .format = format,
            .operands = buffers[0..3],
            .results = buffers[3..4],
            .runtime_scalar_arguments = &arguments,
            .artifacts = &pool,
        });
        try handle.synchronize(.{ .scope = .device });
        try handle.readBuffer(.{ .handle = buffers[3].handle, .bytes = observed });
        try std.testing.expectEqualSlices(u8, expected, observed);
        try handle.readBuffer(.{ .handle = buffers[0].handle, .bytes = observed });
        try std.testing.expectEqualSlices(u8, base, observed);
    }
}

pub fn halfCopyBits(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const values = try allocator.alloc(u16, 65536);
    defer allocator.free(values);
    for (values, 0..) |*value, index| value.* = @intCast(index);
    const bytes = std.mem.sliceAsBytes(values);
    for ([_]@import("gpu_abi").DType{ .f16, .bf16 }) |dtype| {
        try generatedAddBits(allocator, handle, dtype, 65536, 0, bytes, &.{}, &.{}, bytes);
        try libraryAddCase(allocator, handle, .cuda_ptx, .{
            .dtype = dtype,
            .axis_size = 65536,
            .updates = 0,
            .threads = 64,
        }, bytes, &.{}, &.{}, bytes, 1);
    }
}

pub fn bfloatMidpoint(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const base = [_]u16{0x3f81};
    const updates = [_]u16{0x3b80};
    const indices = [_]i32{0};
    const expected = [_]u16{0x3f82};
    try generatedAddBits(
        allocator,
        handle,
        .bf16,
        1,
        1,
        std.mem.sliceAsBytes(&base),
        std.mem.sliceAsBytes(&indices),
        std.mem.sliceAsBytes(&updates),
        std.mem.sliceAsBytes(&expected),
    );
    try libraryAddCase(
        allocator,
        handle,
        .cuda_ptx,
        .{ .dtype = .bf16, .axis_size = 1, .updates = 1, .threads = 1 },
        std.mem.sliceAsBytes(&base),
        std.mem.sliceAsBytes(&indices),
        std.mem.sliceAsBytes(&updates),
        std.mem.sliceAsBytes(&expected),
        1,
    );
}

fn generatedAddBits(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    dtype: @import("gpu_abi").DType,
    n: i64,
    u: i64,
    base: []const u8,
    indices: []const u8,
    updates: []const u8,
    expected: []const u8,
) !void {
    var builder = try semantic.Builder.init(allocator, .standard);
    defer builder.deinit();
    const data_ty = try builder.tensor(dtype, &.{n});
    const index_ty = try builder.tensor(.i32, &.{u});
    const update_ty = try builder.tensor(dtype, &.{u});
    var fb = try builder.beginFunction(
        "indexing_storage_bits",
        &.{ data_ty, index_ty, update_ty },
        &.{data_ty},
    );
    const result = try fb.scatterAdd(
        fb.parameter(0),
        fb.parameter(1),
        fb.parameter(2),
        data_ty,
        .{ .axis = 0 },
    );
    try fb.return_(&.{result});
    try fb.finish();
    const options = executable.FragmentCompilerOptions{ .artifact_format = .cuda_ptx };
    const fragment = try executable.loadFragment(
        allocator,
        handle,
        try executable.compileFragmentFromSemanticModule(
            allocator,
            handle,
            try builder.finish(),
            options,
        ),
        options,
    );
    defer fragment.deinit();
    const observed = try allocator.alloc(u8, expected.len);
    defer allocator.free(observed);
    var workspace = try executable.Workspace.init(fragment, allocator, .single, .copied);
    defer workspace.deinit();
    const ticket = workspace.acquire().ready;
    defer ticket.deinit();
    const inputs = [_][]const u8{ base, indices, updates };
    const outputs = [_][]u8{observed};
    for (0..2) |_| {
        try ticket.run(&inputs, &outputs);
        try std.testing.expectEqualSlices(u8, expected, observed);
    }
}

pub fn indexProducerParity(
    comptime dtype: @import("gpu_abi").DType,
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
) !void {
    const T = dtype.ZigType();
    const a = [_]T{if (dtype == .u8) 255 else 127};
    const b = [_]T{if (dtype == .u8) 2 else 1};
    const wrapped: T = a[0] +% b[0];
    const expected: f32 = if (dtype == .u8) 40 else 20;
    const data = [_]f32{ 10, 20, 30 };
    var materialized = [_]T{0};
    var gathered = [_]f32{0};
    const Phase = enum { producer, materialized, fused };
    for ([_]Phase{ .producer, .materialized, .fused }) |phase| {
        var builder = try semantic.Builder.init(allocator, .standard);
        defer builder.deinit();
        const data_ty = try builder.tensor(.f32, &.{3});
        const index_ty = try builder.tensor(dtype, &.{1});
        const result_ty = if (phase == .producer) index_ty else try builder.tensor(.f32, &.{1});
        const types: []const @import("accy_choir").ir.Type = switch (phase) {
            .producer => &.{ index_ty, index_ty },
            .materialized => &.{ data_ty, index_ty },
            .fused => &.{ data_ty, index_ty, index_ty },
        };
        var fb = try builder.beginFunction("index_producer_boundary", types, &.{result_ty});
        const result = if (phase == .producer)
            try fb.add(fb.parameter(0), fb.parameter(1))
        else
            try fb.gather(fb.parameter(0), if (phase == .fused)
                try fb.add(fb.parameter(1), fb.parameter(2))
            else
                fb.parameter(1), result_ty, .{ .axis = 0 });
        const output = if (phase == .producer) result else try fb.add(result, result);
        try fb.return_(&.{output});
        try fb.finish();
        const options = executable.FragmentCompilerOptions{ .artifact_format = .cuda_ptx };
        const fragment = try executable.loadFragment(
            allocator,
            handle,
            executable.compileFragmentFromSemanticModule(
                allocator,
                handle,
                try builder.finish(),
                options,
            ) catch |err| switch (phase) {
                .producer => return err,
                .materialized => return err,
                .fused => return err,
            },
            options,
        );
        defer fragment.deinit();
        if (phase == .fused) try std.testing.expectEqual(@as(usize, 1), fragment.kernelCount());
        var workspace = try executable.Workspace.init(fragment, allocator, .single, .copied);
        defer workspace.deinit();
        const ticket = workspace.acquire().ready;
        defer ticket.deinit();
        const inputs: []const []const u8 = switch (phase) {
            .producer => &.{ std.mem.sliceAsBytes(&a), std.mem.sliceAsBytes(&b) },
            .materialized => &.{ std.mem.sliceAsBytes(&data), std.mem.sliceAsBytes(&materialized) },
            .fused => &.{
                std.mem.sliceAsBytes(&data),
                std.mem.sliceAsBytes(&a),
                std.mem.sliceAsBytes(&b),
            },
        };
        const outputs = [_][]u8{if (phase ==
            .producer) std.mem.sliceAsBytes(&materialized) else std.mem.sliceAsBytes(&gathered)};
        try ticket.run(inputs, &outputs);
        if (phase == .producer) try std.testing.expectEqual(
            wrapped,
            materialized[0],
        ) else try std.testing.expectEqual(expected, gathered[0]);
    }
}
