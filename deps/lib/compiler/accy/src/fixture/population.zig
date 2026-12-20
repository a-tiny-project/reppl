const std = @import("std");
const choir = @import("choir");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const choir_root = @import("accy_choir");
const executable = @import("../executable/root.zig");

pub fn getenvPosix(name: []const u8) ?[:0]const u8 {
    if (comptime !@hasDecl(std.process.Environ.Block, "view")) return null;
    const threaded = std.Options.debug_threaded_io orelse return null;
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    return threaded.environ.process_environ.getPosix(name);
}

const semantic = choir_root.semantic;
const population = choir_root.population;
const testing = std.testing;

pub fn formatOf(handle: gpu.BackendHandle) gpu_abi.ArtifactFormat {
    return if (handle.kind == .cuda) .cuda_ptx else .cpu_object;
}

pub fn load(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    builder: *semantic.Builder,
) !*executable.LoadedFragment {
    var failure: @import("../preparation/root.zig").BackendPreparationFailure = .{};
    const options = executable.FragmentCompilerOptions{
        .artifact_format = formatOf(handle),
        .preparation_failure = &failure,
    };
    const compiled = executable.compileFragmentFromSemanticModule(
        allocator,
        handle,
        try builder.finish(),
        options,
    ) catch |err| {
        std.debug.print("u11 prepare: {s} pass={s} op={s} verifier={s} cause={s} at={s}: {s}\n", .{
            @errorName(err),
            failure.passName() orelse "-",
            failure.targetOpName() orelse "-",
            failure.verifierErrorName() orelse "-",
            failure.causeErrorName() orelse "-",
            failure.causeOperationName() orelse "-",
            failure.causeMessage() orelse "-",
        });
        return err;
    };
    return executable.loadFragment(allocator, handle, compiled, options);
}

pub fn run(
    allocator: std.mem.Allocator,
    fragment: *executable.LoadedFragment,
    inputs: []const []const u8,
    outputs: [][]u8,
) !void {
    var workspace = try executable.Workspace.init(fragment, allocator, .single, .copied);
    defer workspace.deinit();
    switch (try executable.invoke(&workspace, inputs, outputs)) {
        .completed => {},
        .overload => return error.ExecutionOverloaded,
    }
}

pub fn scalarQuantize(weights: []const f64, live: u64, out_prefix: []u64) ?u64 {
    var largest: ?i64 = null;
    for (weights[0..live]) |weight| {
        if (weight > 0) {
            const e = exponentOf(weight);
            largest = if (largest) |seen| @max(seen, e) else e;
        }
    }
    const top = largest orelse {
        @memset(out_prefix, 0);
        return null;
    };
    const span: u7 = 64 - @clz(live - 1);
    const coarse: i64 = @as(i64, 62) - span;
    var rough: u64 = 0;
    for (weights[0..live]) |weight| {
        if (weight > 0) rough += scaledTerm(weight, top, coarse);
    }
    const fine: i64 = coarse + 62 - @as(i64, 64 - @clz(rough));
    var running: u64 = 0;
    for (weights, 0..) |weight, entry| {
        if (entry < live and weight > 0) running += @max(scaledTerm(weight, top, fine), 1);
        out_prefix[entry] = running;
    }
    return running;
}

fn exponentOf(weight: f64) i64 {
    const parts = std.math.frexp(weight);
    return @as(i64, parts.exponent) - 1;
}

fn significandOf(weight: f64) u64 {
    const parts = std.math.frexp(weight);
    return @intFromFloat(parts.significand * 0x1p53);
}

fn scaledTerm(weight: f64, top: i64, k: i64) u64 {
    const gap = @min(top - exponentOf(weight), 127);
    const sigma = gap + 52 - k;
    if (sigma >= 64) return 0;
    const m = significandOf(weight);
    if (sigma <= 0) return m << @intCast(-sigma);
    return m >> @intCast(sigma);
}

pub fn scalarDraw(prefix: []const u64, total: ?u64, word: u64, live: u64) u64 {
    const held = total orelse return mulhi(word, live);
    const target = mulhi(word, held);
    for (prefix, 0..) |bound, entry| {
        if (target < bound) return entry;
    }
    unreachable;
}

fn mulhi(lhs: u64, rhs: u64) u64 {
    return @intCast((@as(u128, lhs) * rhs) >> 64);
}

const lanes_small = 8;
const width_small = 5;

pub fn categoricalRows(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const tiny = 0x1p-100;
    const weights = [lanes_small][width_small]f64{
        .{ 1, 1, 7, 7, 7 },
        .{ 1, tiny, tiny, 0, 0 },
        .{ 0, 2, 0, 3, 0 },
        .{ 1.5, 9, 9, 9, 9 },
        .{ 0, 0, 0, 5, 5 },
        .{ 3.5, 1.5, 0.5, 0.5, 2.25 },
        .{ 0x1p40, 0x1p-40, 1, 0x1p-20, 0x1p20 },
        .{ 0x1p-140, 0x1p-145, 0, 0, 0 },
    };
    const live = [lanes_small]u64{ 2, 3, 5, 1, 3, 5, 5, 2 };
    const words = [lanes_small]u64{
        0x8000000000000000,
        0xFFFFFFFFFFFFFFFF,
        0x6000000000000000,
        0x1234567812345678,
        0xAAAAAAAAAAAAAAAA,
        0x3333333333333333,
        0x00000000FFFFFFFF,
        0xE000000000000000,
    };
    inline for (.{ f32, f64 }) |F| {
        var builder = try semantic.Builder.init(allocator, .standard);
        errdefer builder.deinit();
        const dtype: gpu_abi.DType = if (F == f32) .f32 else .f64;
        const weights_type = try builder.tensor(dtype, &.{ lanes_small, width_small });
        const lane_type = try builder.tensor(.u64, &.{lanes_small});
        const flag_type = try builder.tensor(.u32, &.{lanes_small});
        var function = try builder.beginFunction(
            "u11_categorical",
            &.{ weights_type, lane_type, lane_type },
            &.{ lane_type, lane_type, flag_type },
        );
        const rows: population.Rows = .{
            .builder = &builder,
            .function = &function,
            .batch = &.{lanes_small},
            .width = width_small,
        };
        const quantized = try rows.quantize(
            .{ .weights = .{ .values = function.parameter(0), .dtype = dtype } },
            function.parameter(1),
        );
        const chosen = try quantized.draw(function.parameter(2), function.parameter(1));
        try function.return_(&.{ chosen, quantized.total, try quantized.failedLane() });
        try function.finish();
        const fragment = try load(allocator, handle, &builder);
        defer fragment.deinit();

        var input: [lanes_small * width_small]F = undefined;
        for (weights, 0..) |row, lane| {
            for (row, 0..) |weight, entry| input[lane * width_small + entry] = @floatCast(weight);
        }
        var actual: [lanes_small]u64 = undefined;
        var actual_total: [lanes_small]u64 = undefined;
        var actual_failed: [lanes_small]u32 = undefined;
        var outputs = [_][]u8{
            std.mem.sliceAsBytes(&actual),
            std.mem.sliceAsBytes(&actual_total),
            std.mem.sliceAsBytes(&actual_failed),
        };
        try run(
            allocator,
            fragment,
            &.{
                std.mem.sliceAsBytes(&input),
                std.mem.sliceAsBytes(&live),
                std.mem.sliceAsBytes(&words),
            },
            &outputs,
        );
        for (weights, live, words, 0..) |row, length, word, lane| {
            var widened: [width_small]f64 = undefined;
            for (row, &widened) |weight, *slot| slot.* = @as(F, @floatCast(weight));
            var expected_prefix: [width_small]u64 = undefined;
            const total = scalarQuantize(&widened, length, &expected_prefix);
            try testing.expectEqual(total orelse 0, actual_total[lane]);
            try testing.expectEqual(
                scalarDraw(&expected_prefix, total, word, length),
                actual[lane],
            );
            try testing.expectEqual(@as(u32, 0), actual_failed[lane]);
        }
        if (F == f64) try testing.expectEqual((@as(u64, 1) << 61) + 2, actual_total[1]);
    }
}

pub fn categoricalFailure(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const nan = std.math.nan(f32);
    const inf = std.math.inf(f32);
    const weights = [4][3]f32{
        .{ 1, nan, 1 },
        .{ inf, 1, 1 },
        .{ 1, -2, 1 },
        .{ 1, 1, nan },
    };
    const live = [4]u64{ 3, 3, 3, 2 };
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const weights_type = try builder.tensor(.f32, &.{ 4, 3 });
    const lane_type = try builder.tensor(.u64, &.{4});
    const flag_type = try builder.tensor(.u32, &.{4});
    var function = try builder.beginFunction(
        "u11_categorical_failure",
        &.{ weights_type, lane_type },
        &.{flag_type},
    );
    const rows: population.Rows = .{
        .builder = &builder,
        .function = &function,
        .batch = &.{4},
        .width = 3,
    };
    const quantized = try rows.quantize(
        .{ .weights = .{ .values = function.parameter(0), .dtype = .f32 } },
        function.parameter(1),
    );
    try function.return_(&.{try quantized.failedLane()});
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();
    var actual: [4]u32 = undefined;
    var outputs = [_][]u8{std.mem.sliceAsBytes(&actual)};
    try run(
        allocator,
        fragment,
        &.{ std.mem.sliceAsBytes(&weights), std.mem.sliceAsBytes(&live) },
        &outputs,
    );
    try testing.expectEqualSlices(u32, &.{ 1, 1, 1, 0 }, &actual);
}

pub fn rowUpdate(allocator: std.mem.Allocator, handle: gpu.BackendHandle, lanes: i64, width: i64) !void {
    const lane_count: usize = @intCast(lanes);
    const entry_count: usize = lane_count * @as(usize, @intCast(width));
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const rows_type = try builder.tensor(.f32, &.{ lanes, width });
    const counts_type = try builder.tensor(.u32, &.{ lanes, width });
    const index_type = try builder.tensor(.u64, &.{lanes});
    const count_lane_type = try builder.tensor(.u32, &.{lanes});
    const value_type = try builder.tensor(.f32, &.{lanes});
    var function = try builder.beginFunction(
        "u11_row_update",
        &.{ rows_type, counts_type, index_type, index_type, value_type },
        &.{ rows_type, counts_type, rows_type },
    );
    const sums = try population.gatherRows(&function, function.parameter(0), function.parameter(2), rows_type);
    const counts = try population.gatherRows(&function, function.parameter(1), function.parameter(2), counts_type);
    const batch = [_]i64{lanes};
    const rows: population.Rows = .{
        .builder = &builder,
        .function = &function,
        .batch = &batch,
        .width = width,
    };
    const joined_sums = try population.addOnePerLane(&rows, sums, function.parameter(3), function.parameter(4), .f32);
    const ones = try function.broadcast(
        try function.constant(try builder.tensor(.u32, &.{}), &@as([4]u8, @bitCast(@as(u32, 1)))),
        count_lane_type,
        &.{lanes},
    );
    const joined_counts = try population.addOnePerLane(&rows, counts, function.parameter(3), ones, .u32);
    const set_sums = try population.setOnePerLane(&rows, sums, function.parameter(3), function.parameter(4), .f32);
    try function.return_(&.{ joined_sums, joined_counts, set_sums });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();

    const sums_in = try allocator.alloc(f32, entry_count);
    defer allocator.free(sums_in);
    const counts_in = try allocator.alloc(u32, entry_count);
    defer allocator.free(counts_in);
    const ancestors = try allocator.alloc(u64, lane_count);
    defer allocator.free(ancestors);
    const seats = try allocator.alloc(u64, lane_count);
    defer allocator.free(seats);
    const values = try allocator.alloc(f32, lane_count);
    defer allocator.free(values);
    const sums_out = try allocator.alloc(f32, entry_count);
    defer allocator.free(sums_out);
    const counts_out = try allocator.alloc(u32, entry_count);
    defer allocator.free(counts_out);
    const set_out = try allocator.alloc(f32, entry_count);
    defer allocator.free(set_out);
    var prng = std.Random.DefaultPrng.init(0x5eed);
    const random = prng.random();
    for (sums_in, counts_in) |*sum, *count| {
        sum.* = random.float(f32);
        count.* = random.int(u16);
    }
    for (ancestors, seats, values) |*ancestor, *seat, *value| {
        ancestor.* = random.uintLessThan(u64, @intCast(lanes));
        seat.* = if (random.uintLessThan(u32, 16) == 0) @intCast(width) else random.uintLessThan(u64, @intCast(width));
        value.* = random.float(f32);
    }
    var outputs = [_][]u8{
        std.mem.sliceAsBytes(sums_out),
        std.mem.sliceAsBytes(counts_out),
        std.mem.sliceAsBytes(set_out),
    };
    try run(
        allocator,
        fragment,
        &.{
            std.mem.sliceAsBytes(sums_in),
            std.mem.sliceAsBytes(counts_in),
            std.mem.sliceAsBytes(ancestors),
            std.mem.sliceAsBytes(seats),
            std.mem.sliceAsBytes(values),
        },
        &outputs,
    );
    const row: usize = @intCast(width);
    for (ancestors, seats, values, 0..) |ancestor, seat, value, lane| {
        for (0..row) |entry| {
            const from = @as(usize, @intCast(ancestor)) * row + entry;
            const to = lane * row + entry;
            const seated = entry == seat;
            try testing.expectEqual(sums_in[from] + (if (seated) value else 0), sums_out[to]);
            try testing.expectEqual(counts_in[from] + @intFromBool(seated), counts_out[to]);
            try testing.expectEqual(if (seated) value else sums_in[from], set_out[to]);
        }
    }
}

pub fn prefixSearch(allocator: std.mem.Allocator, handle: gpu.BackendHandle, lanes: i64) !void {
    const lane_count: usize = @intCast(lanes);
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const lane_type = try builder.tensor(.u64, &.{lanes});
    const dims = [_]i64{lanes};
    var function = try builder.beginFunction(
        "u11_prefix_search",
        &.{ lane_type, lane_type },
        &.{lane_type},
    );
    const chosen = try population.searchPrefix(
        &builder,
        &function,
        function.parameter(0),
        lanes,
        function.parameter(1),
        &dims,
    );
    try function.return_(&.{chosen});
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();

    const prefix = try allocator.alloc(u64, lane_count);
    defer allocator.free(prefix);
    const targets = try allocator.alloc(u64, lane_count);
    defer allocator.free(targets);
    const actual = try allocator.alloc(u64, lane_count);
    defer allocator.free(actual);
    var prng = std.Random.DefaultPrng.init(0xa2ce57);
    const random = prng.random();
    var running: u64 = 0;
    for (prefix) |*bound| {
        if (random.uintLessThan(u32, 10) != 0) running += random.intRangeAtMost(u64, 1, 1 << 40);
        bound.* = running;
    }
    for (targets) |*target| target.* = random.uintLessThan(u64, running);
    var outputs = [_][]u8{std.mem.sliceAsBytes(actual)};
    try run(
        allocator,
        fragment,
        &.{ std.mem.sliceAsBytes(prefix), std.mem.sliceAsBytes(targets) },
        &outputs,
    );
    for (targets, actual) |target, lane| {
        var expected: u64 = 0;
        while (!(target < prefix[@intCast(expected)])) expected += 1;
        try testing.expectEqual(expected, lane);
    }
}

pub fn categoricalPanel(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    lanes: i64,
    width: i64,
    occupied: u64,
) !void {
    const lane_count: usize = @intCast(lanes);
    const row: usize = @intCast(width);
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const weights_type = try builder.tensor(.f32, &.{ lanes, width });
    const lane_type = try builder.tensor(.u64, &.{lanes});
    const batch = [_]i64{lanes};
    var function = try builder.beginFunction(
        "u11_categorical_panel",
        &.{ weights_type, lane_type, lane_type },
        &.{ lane_type, lane_type },
    );
    const rows: population.Rows = .{
        .builder = &builder,
        .function = &function,
        .batch = &batch,
        .width = width,
    };
    const quantized = try rows.quantize(
        .{ .weights = .{ .values = function.parameter(0), .dtype = .f32 } },
        function.parameter(1),
    );
    const chosen = try quantized.draw(function.parameter(2), function.parameter(1));
    try function.return_(&.{ chosen, quantized.total });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();

    const weights = try allocator.alloc(f32, lane_count * row);
    defer allocator.free(weights);
    const live = try allocator.alloc(u64, lane_count);
    defer allocator.free(live);
    const words = try allocator.alloc(u64, lane_count);
    defer allocator.free(words);
    const actual = try allocator.alloc(u64, lane_count);
    defer allocator.free(actual);
    const totals = try allocator.alloc(u64, lane_count);
    defer allocator.free(totals);
    @memset(weights, 0);
    var prng = std.Random.DefaultPrng.init(0x9a3e1);
    const random = prng.random();
    for (live, words, 0..) |*length, *word, lane| {
        length.* = random.intRangeAtMost(u64, 1, occupied);
        word.* = random.int(u64);
        for (weights[lane * row ..][0..@intCast(length.*)]) |*weight| {
            weight.* = @as(f32, @floatFromInt(random.intRangeAtMost(u32, 1, 500))) - 0.25;
        }
    }
    var outputs = [_][]u8{ std.mem.sliceAsBytes(actual), std.mem.sliceAsBytes(totals) };
    const started = choir.work.parallel.nowNanos(null);
    try run(
        allocator,
        fragment,
        &.{
            std.mem.sliceAsBytes(weights),
            std.mem.sliceAsBytes(live),
            std.mem.sliceAsBytes(words),
        },
        &outputs,
    );
    const ended = choir.work.parallel.nowNanos(null);
    std.debug.print("u11 panel {d}x{d} occupied<={d}: {d} ms with host copies\n", .{
        lanes,
        width,
        occupied,
        @divTrunc(ended - started, 1_000_000),
    });
    const wide = try allocator.alloc(f64, row);
    defer allocator.free(wide);
    const prefix_row = try allocator.alloc(u64, row);
    defer allocator.free(prefix_row);
    for (live, words, actual, totals, 0..) |length, word, lane_chosen, total, lane| {
        for (wide, weights[lane * row ..][0..row]) |*slot, weight| slot.* = weight;
        const expected = scalarQuantize(wide, length, prefix_row).?;
        try testing.expectEqual(expected, total);
        try testing.expectEqual(scalarDraw(prefix_row, expected, word, length), lane_chosen);
    }
}

pub fn sharedDraw(allocator: std.mem.Allocator, handle: gpu.BackendHandle, lanes: i64) !void {
    const lane_count: usize = @intCast(lanes);
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const weights_type = try builder.tensor(.f32, &.{lanes});
    const lane_type = try builder.tensor(.u64, &.{lanes});
    const flag_type = try builder.tensor(.u32, &.{});
    const dims = [_]i64{lanes};
    var function = try builder.beginFunction(
        "u11_shared_draw",
        &.{ weights_type, lane_type },
        &.{ lane_type, lane_type, flag_type, flag_type },
    );
    const shared = try population.quantizeLog2(&builder, &function, function.parameter(0), lanes);
    const chosen = try shared.draw(&builder, &function, function.parameter(1), &dims);
    const one = try function.constant(flag_type, &@as([4]u8, @bitCast(@as(u32, 1))));
    const none = try function.constant(flag_type, &@as([4]u8, @bitCast(@as(u32, 0))));
    try function.return_(&.{
        chosen,
        shared.prefix,
        try function.select(shared.zero, one, none),
        try function.select(shared.failed, one, none),
    });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();

    const weights = try allocator.alloc(f32, lane_count);
    defer allocator.free(weights);
    const words = try allocator.alloc(u64, lane_count);
    defer allocator.free(words);
    const actual = try allocator.alloc(u64, lane_count);
    defer allocator.free(actual);
    const prefix = try allocator.alloc(u64, lane_count);
    defer allocator.free(prefix);
    var prng = std.Random.DefaultPrng.init(0x51ace);
    const random = prng.random();
    for (weights, words, 0..) |*weight, *word, lane| {
        weight.* = if (lane == 3) -0x1p-30 else if (random.uintLessThan(u32, 32) == 0)
            -std.math.inf(f32)
        else
            -20 * random.float(f32);
        word.* = random.int(u64);
    }
    var zero: u32 = 9;
    var failed: u32 = 9;
    var outputs = [_][]u8{
        std.mem.sliceAsBytes(actual),
        std.mem.sliceAsBytes(prefix),
        std.mem.asBytes(&zero),
        std.mem.asBytes(&failed),
    };
    try run(
        allocator,
        fragment,
        &.{ std.mem.sliceAsBytes(weights), std.mem.sliceAsBytes(words) },
        &outputs,
    );
    try testing.expectEqual(@as(u32, 0), zero);
    try testing.expectEqual(@as(u32, 0), failed);

    var largest: f32 = -std.math.inf(f32);
    for (weights) |weight| largest = @max(largest, weight);
    const top = @floor(largest);
    const total = prefix[lane_count - 1];
    var previous: u64 = 0;
    var mass_seen: f64 = 0;
    var mass_exact: f64 = 0;
    for (weights, prefix) |weight, bound| {
        try testing.expect(bound >= previous);
        const q = bound - previous;
        previous = bound;
        if (std.math.isInf(weight)) {
            try testing.expectEqual(@as(u64, 0), q);
        } else {
            try testing.expect(q >= 1);
            mass_seen += @as(f64, @floatFromInt(q));
            mass_exact += std.math.pow(f64, 2.0, @as(f64, weight) - top);
        }
    }
    previous = 0;
    for (weights, prefix) |weight, bound| {
        const q = bound - previous;
        previous = bound;
        if (std.math.isInf(weight)) continue;
        const share = @as(f64, @floatFromInt(q)) / mass_seen;
        const exact = std.math.pow(f64, 2.0, @as(f64, weight) - top) / mass_exact;
        try testing.expectApproxEqRel(exact, share, 0x1p-18);
    }
    for (words, actual) |word, lane| {
        const target = mulhi(word, total);
        var expected: u64 = 0;
        while (!(target < prefix[@intCast(expected)])) expected += 1;
        try testing.expectEqual(expected, lane);
        try testing.expect(!std.math.isInf(weights[@intCast(lane)]));
    }
}

pub fn sharedOutcomes(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const cases = [_]struct { weights: [4]f32, zero: u32, failed: u32 }{
        .{ .weights = @splat(-std.math.inf(f32)), .zero = 1, .failed = 0 },
        .{ .weights = .{ 0, 1, std.math.nan(f32), 2 }, .zero = 0, .failed = 1 },
        .{ .weights = .{ 0, 1, std.math.inf(f32), 2 }, .zero = 0, .failed = 1 },
        .{ .weights = .{ 0, 1, 0x1p62, 2 }, .zero = 0, .failed = 1 },
        .{ .weights = .{ 0, -0x1p62, 1, 2 }, .zero = 0, .failed = 0 },
    };
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const flag_type = try builder.tensor(.u32, &.{});
    var function = try builder.beginFunction(
        "u11_shared_outcomes",
        &.{try builder.tensor(.f32, &.{4})},
        &.{ flag_type, flag_type },
    );
    const shared = try population.quantizeLog2(&builder, &function, function.parameter(0), 4);
    const one = try function.constant(flag_type, &@as([4]u8, @bitCast(@as(u32, 1))));
    const none = try function.constant(flag_type, &@as([4]u8, @bitCast(@as(u32, 0))));
    try function.return_(&.{
        try function.select(shared.zero, one, none),
        try function.select(shared.failed, one, none),
    });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();
    for (cases) |case| {
        var zero: u32 = 9;
        var failed: u32 = 9;
        var outputs = [_][]u8{ std.mem.asBytes(&zero), std.mem.asBytes(&failed) };
        try run(allocator, fragment, &.{std.mem.sliceAsBytes(&case.weights)}, &outputs);
        try testing.expectEqual(case.zero, zero);
        try testing.expectEqual(case.failed, failed);
    }
}

pub fn sharedWide(allocator: std.mem.Allocator, handle: gpu.BackendHandle, lanes: i64) !void {
    const lane_count: usize = @intCast(lanes);
    const offsets = [_]i64{ 0, (1 << 32) - 5, -(1 << 40) };
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const significand_type = try builder.tensor(.u64, &.{lanes});
    const exponent_type = try builder.tensor(.i64, &.{lanes});
    const flag_type = try builder.tensor(.u32, &.{lanes});
    const scalar_u64 = try builder.tensor(.u64, &.{});
    const dims = [_]i64{lanes};
    var function = try builder.beginFunction(
        "u11_shared_wide",
        &.{ significand_type, exponent_type, flag_type, flag_type, scalar_u64, significand_type },
        &.{ significand_type, significand_type },
    );
    const zero = try function.broadcast(
        try function.constant(try builder.tensor(.u32, &.{}), &@as([4]u8, @bitCast(@as(u32, 0)))),
        flag_type,
        &dims,
    );
    const flag_lanes = try builder.tensor(.i1, &dims);
    const shared = try population.quantizeShared(&builder, &function, .{
        .significand = function.parameter(0),
        .exponent = function.parameter(1),
        .positive = try function.compare(function.parameter(2), zero, flag_lanes, .ne),
        .failed = try function.compare(function.parameter(3), zero, flag_lanes, .ne),
    }, function.parameter(4), lanes);
    try function.return_(&.{
        shared.prefix,
        try shared.draw(&builder, &function, function.parameter(5), &dims),
    });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();

    const weights = try allocator.alloc(f64, lane_count);
    defer allocator.free(weights);
    const significands = try allocator.alloc(u64, lane_count);
    defer allocator.free(significands);
    const exponents = try allocator.alloc(i64, lane_count);
    defer allocator.free(exponents);
    const positive = try allocator.alloc(u32, lane_count);
    defer allocator.free(positive);
    const failed = try allocator.alloc(u32, lane_count);
    defer allocator.free(failed);
    const words = try allocator.alloc(u64, lane_count);
    defer allocator.free(words);
    const expected = try allocator.alloc(u64, lane_count);
    defer allocator.free(expected);
    const prefix = try allocator.alloc(u64, lane_count);
    defer allocator.free(prefix);
    const chosen = try allocator.alloc(u64, lane_count);
    defer allocator.free(chosen);
    var prng = std.Random.DefaultPrng.init(0x3ed);
    const random = prng.random();
    const live: u64 = @intCast(lane_count - lane_count / 8);
    for (weights, words, failed) |*weight, *word, *flag| {
        weight.* = if (random.uintLessThan(u32, 16) == 0)
            0
        else
            std.math.ldexp(random.float(f64) + 1, -random.intRangeAtMost(i32, 0, 40));
        word.* = random.int(u64);
        flag.* = 0;
    }
    const total = scalarQuantize(weights, live, expected).?;
    for (offsets) |offset| {
        for (weights, significands, exponents, positive) |weight, *m, *e, *flag| {
            flag.* = @intFromBool(weight > 0);
            m.* = if (weight > 0) significandOf(weight) else 0;
            e.* = if (weight > 0) exponentOf(weight) + offset else 0;
        }
        var outputs = [_][]u8{ std.mem.sliceAsBytes(prefix), std.mem.sliceAsBytes(chosen) };
        try run(
            allocator,
            fragment,
            &.{
                std.mem.sliceAsBytes(significands),
                std.mem.sliceAsBytes(exponents),
                std.mem.sliceAsBytes(positive),
                std.mem.sliceAsBytes(failed),
                std.mem.asBytes(&live),
                std.mem.sliceAsBytes(words),
            },
            &outputs,
        );
        try testing.expectEqualSlices(u64, expected, prefix);
        for (words, chosen) |word, lane| {
            const target = mulhi(word, total);
            var low: usize = 0;
            var high: usize = lane_count - 1;
            while (low < high) {
                const middle = (low + high) / 2;
                if (target < expected[middle]) high = middle else low = middle + 1;
            }
            try testing.expectEqual(@as(u64, low), lane);
        }
    }
}

const law = @import("law_vectors.zig");
const law_width = 8;

const LawRow = struct {
    significand: [law_width]u64 = @splat(0),
    exponent: [law_width]i64 = @splat(0),
    positive: [law_width]u32 = @splat(0),
    failed: [law_width]u32 = @splat(0),

    fn of(vector: law.Vector) LawRow {
        var row: LawRow = .{};
        for (vector.lanes, 0..) |lane, entry| switch (lane.class) {
            .zero => {},
            .not_a_number, .infinite => row.failed[entry] = 1,
            .positive => {
                row.significand[entry] = lane.m << (52 - vector.precision);
                row.exponent[entry] = lane.e;
                row.positive[entry] = 1;
            },
        };
        return row;
    }
};

fn drawOf(vector: law.Vector, round: usize) u64 {
    return switch (vector.outcome) {
        .drawn => |expected| expected.draws[round % expected.draws.len].word,
        else => 0xC000000000000000,
    };
}

pub fn lawRows(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const cases: i64 = law.vectors.len;
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const significand_type = try builder.tensor(.u64, &.{ cases, law_width });
    const exponent_type = try builder.tensor(.i64, &.{ cases, law_width });
    const entry_flag_type = try builder.tensor(.u32, &.{ cases, law_width });
    const entry_bit_type = try builder.tensor(.i1, &.{ cases, law_width });
    const lane_type = try builder.tensor(.u64, &.{cases});
    const signed_type = try builder.tensor(.i64, &.{cases});
    const flag_type = try builder.tensor(.u32, &.{cases});
    var function = try builder.beginFunction(
        "u11_law_rows",
        &.{ significand_type, exponent_type, entry_flag_type, entry_flag_type, lane_type, lane_type },
        &.{ lane_type, lane_type, signed_type, signed_type, flag_type, flag_type },
    );
    const rows: population.Rows = .{
        .builder = &builder,
        .function = &function,
        .batch = &.{cases},
        .width = law_width,
    };
    const none = try function.broadcast(
        try function.constant(try builder.tensor(.u32, &.{}), &@as([4]u8, @bitCast(@as(u32, 0)))),
        entry_flag_type,
        &.{ cases, law_width },
    );
    const quantized = try rows.quantize(.{ .wide = .{
        .significand = function.parameter(0),
        .exponent = function.parameter(1),
        .positive = try function.compare(function.parameter(2), none, entry_bit_type, .ne),
        .failed = try function.compare(function.parameter(3), none, entry_bit_type, .ne),
    } }, function.parameter(4));
    try function.return_(&.{
        try quantized.draw(function.parameter(5), function.parameter(4)),
        quantized.total,
        quantized.fine,
        quantized.largest,
        try quantized.failedLane(),
        try function.select(
            quantized.zero,
            try rows.laneConstant(u32, .u32, 1),
            try rows.laneConstant(u32, .u32, 0),
        ),
    });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();

    var significand: [law.vectors.len * law_width]u64 = undefined;
    var exponent: [law.vectors.len * law_width]i64 = undefined;
    var positive: [law.vectors.len * law_width]u32 = undefined;
    var failed: [law.vectors.len * law_width]u32 = undefined;
    var live: [law.vectors.len]u64 = undefined;
    for (law.vectors, 0..) |vector, case| {
        const row = LawRow.of(vector);
        @memcpy(significand[case * law_width ..][0..law_width], &row.significand);
        @memcpy(exponent[case * law_width ..][0..law_width], &row.exponent);
        @memcpy(positive[case * law_width ..][0..law_width], &row.positive);
        @memcpy(failed[case * law_width ..][0..law_width], &row.failed);
        live[case] = vector.lanes.len;
    }
    for (0..6) |round| {
        var words: [law.vectors.len]u64 = undefined;
        for (law.vectors, &words) |vector, *word| word.* = drawOf(vector, round);
        var chosen: [law.vectors.len]u64 = undefined;
        var total: [law.vectors.len]u64 = undefined;
        var fine: [law.vectors.len]i64 = undefined;
        var largest: [law.vectors.len]i64 = undefined;
        var bad: [law.vectors.len]u32 = undefined;
        var zero: [law.vectors.len]u32 = undefined;
        var outputs = [_][]u8{
            std.mem.asBytes(&chosen),
            std.mem.asBytes(&total),
            std.mem.asBytes(&fine),
            std.mem.asBytes(&largest),
            std.mem.asBytes(&bad),
            std.mem.asBytes(&zero),
        };
        try run(allocator, fragment, &.{
            std.mem.asBytes(&significand),
            std.mem.asBytes(&exponent),
            std.mem.asBytes(&positive),
            std.mem.asBytes(&failed),
            std.mem.asBytes(&live),
            std.mem.asBytes(&words),
        }, &outputs);
        for (law.vectors, 0..) |vector, case| {
            errdefer std.debug.print("u11 law rows: {s}, round {d}\n", .{ vector.name, round });
            switch (vector.outcome) {
                .failure => try testing.expectEqual(@as(u32, 1), bad[case]),
                .zero_total => {
                    try testing.expectEqual(@as(u32, 0), bad[case]);
                    try testing.expectEqual(@as(u32, 1), zero[case]);
                    try testing.expectEqual(mulhi(words[case], live[case]), chosen[case]);
                },
                .drawn => |expected| {
                    try testing.expectEqual(@as(u32, 0), bad[case]);
                    try testing.expectEqual(@as(u32, 0), zero[case]);
                    try testing.expectEqual(expected.prefix[expected.prefix.len - 1], total[case]);
                    try testing.expectEqual(@as(i64, @intCast(expected.fine)), fine[case]);
                    try testing.expectEqual(expected.largest, largest[case]);
                    const draw = expected.draws[round % expected.draws.len];
                    try testing.expectEqual(draw.target, mulhi(draw.word, total[case]));
                    try testing.expectEqual(draw.lane, chosen[case]);
                },
            }
        }
    }
}

pub fn lawShared(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const significand_type = try builder.tensor(.u64, &.{law_width});
    const exponent_type = try builder.tensor(.i64, &.{law_width});
    const flag_type = try builder.tensor(.u32, &.{law_width});
    const bit_type = try builder.tensor(.i1, &.{law_width});
    const scalar_u64 = try builder.tensor(.u64, &.{});
    const scalar_flag = try builder.tensor(.u32, &.{});
    const dims = [_]i64{law_width};
    var function = try builder.beginFunction(
        "u11_law_shared",
        &.{ significand_type, exponent_type, flag_type, flag_type, scalar_u64, significand_type },
        &.{ significand_type, significand_type, scalar_flag, scalar_flag },
    );
    const clear = try function.constant(scalar_flag, &@as([4]u8, @bitCast(@as(u32, 0))));
    const set = try function.constant(scalar_flag, &@as([4]u8, @bitCast(@as(u32, 1))));
    const none = try function.broadcast(clear, flag_type, &dims);
    const shared = try population.quantizeShared(&builder, &function, .{
        .significand = function.parameter(0),
        .exponent = function.parameter(1),
        .positive = try function.compare(function.parameter(2), none, bit_type, .ne),
        .failed = try function.compare(function.parameter(3), none, bit_type, .ne),
    }, function.parameter(4), law_width);
    try function.return_(&.{
        shared.prefix,
        try shared.draw(&builder, &function, function.parameter(5), &dims),
        try function.select(shared.zero, set, clear),
        try function.select(shared.failed, set, clear),
    });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();

    for (law.vectors) |vector| {
        errdefer std.debug.print("u11 law shared: {s}\n", .{vector.name});
        var row = LawRow.of(vector);
        var live: u64 = vector.lanes.len;
        var words: [law_width]u64 = undefined;
        for (&words, 0..) |*word, round| word.* = drawOf(vector, round);
        var prefix: [law_width]u64 = undefined;
        var chosen: [law_width]u64 = undefined;
        var zero: u32 = 9;
        var bad: u32 = 9;
        var outputs = [_][]u8{
            std.mem.asBytes(&prefix),
            std.mem.asBytes(&chosen),
            std.mem.asBytes(&zero),
            std.mem.asBytes(&bad),
        };
        try run(allocator, fragment, &.{
            std.mem.asBytes(&row.significand),
            std.mem.asBytes(&row.exponent),
            std.mem.asBytes(&row.positive),
            std.mem.asBytes(&row.failed),
            std.mem.asBytes(&live),
            std.mem.asBytes(&words),
        }, &outputs);
        switch (vector.outcome) {
            .failure => try testing.expectEqual(@as(u32, 1), bad),
            .zero_total => {
                try testing.expectEqual(@as(u32, 0), bad);
                try testing.expectEqual(@as(u32, 1), zero);
                for (words, chosen) |word, lane| try testing.expectEqual(mulhi(word, live), lane);
            },
            .drawn => |expected| {
                try testing.expectEqual(@as(u32, 0), bad);
                try testing.expectEqual(@as(u32, 0), zero);
                try testing.expectEqualSlices(u64, expected.prefix, prefix[0..expected.prefix.len]);
                for (0..law_width) |round| {
                    const draw = expected.draws[round % expected.draws.len];
                    try testing.expectEqual(draw.lane, chosen[round]);
                }
            },
        }
    }
}

fn lawLog2Case(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    log2_weights: []const f32,
    words: []const u64,
    prefix: []u64,
    chosen: []u64,
) !void {
    const lanes: i64 = @intCast(log2_weights.len);
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const weights_type = try builder.tensor(.f32, &.{lanes});
    const lane_type = try builder.tensor(.u64, &.{lanes});
    const flag_type = try builder.tensor(.u32, &.{});
    const dims = [_]i64{lanes};
    var function = try builder.beginFunction(
        "u11_law_log2",
        &.{ weights_type, lane_type },
        &.{ lane_type, lane_type, flag_type },
    );
    const shared = try population.quantizeLog2(&builder, &function, function.parameter(0), lanes);
    try function.return_(&.{
        shared.prefix,
        try shared.draw(&builder, &function, function.parameter(1), &dims),
        try function.select(
            shared.failed,
            try function.constant(flag_type, &@as([4]u8, @bitCast(@as(u32, 1)))),
            try function.constant(flag_type, &@as([4]u8, @bitCast(@as(u32, 0)))),
        ),
    });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();
    var bad: u32 = 9;
    var outputs = [_][]u8{
        std.mem.sliceAsBytes(prefix),
        std.mem.sliceAsBytes(chosen),
        std.mem.asBytes(&bad),
    };
    try run(
        allocator,
        fragment,
        &.{ std.mem.sliceAsBytes(log2_weights), std.mem.sliceAsBytes(words) },
        &outputs,
    );
    try testing.expectEqual(@as(u32, 0), bad);
}

fn lawVectorNamed(name: []const u8) law.Vector {
    for (law.vectors) |vector| {
        if (std.mem.eql(u8, vector.name, name)) return vector;
    }
    unreachable;
}

pub fn lawLog2(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const cases = [_]struct { name: []const u8, log2_weights: []const f32 }{
        .{ .name = "gpu fraction carry", .log2_weights = &.{ -0x1p-30, -1 } },
        .{ .name = "gpu shape of finding 1", .log2_weights = &.{ 0, -15, -15, -15, -15, -15, -15, -15 } },
    };
    for (cases) |case| {
        errdefer std.debug.print("u11 law log2: {s}\n", .{case.name});
        const expected = lawVectorNamed(case.name).outcome.drawn;
        var words: [8]u64 = undefined;
        for (words[0..case.log2_weights.len], 0..) |*word, round| {
            word.* = expected.draws[round % expected.draws.len].word;
        }
        var prefix: [8]u64 = undefined;
        var chosen: [8]u64 = undefined;
        const lanes = case.log2_weights.len;
        try lawLog2Case(allocator, handle, case.log2_weights, words[0..lanes], prefix[0..lanes], chosen[0..lanes]);
        try testing.expectEqualSlices(u64, expected.prefix, prefix[0..lanes]);
        for (chosen[0..lanes], 0..) |lane, round| {
            try testing.expectEqual(expected.draws[round % expected.draws.len].lane, lane);
        }
    }
}

pub fn lawOverflow(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const lanes: usize = law.overflow.lanes;
    const log2_weights = try allocator.alloc(f32, lanes);
    defer allocator.free(log2_weights);
    const words = try allocator.alloc(u64, lanes);
    defer allocator.free(words);
    const prefix = try allocator.alloc(u64, lanes);
    defer allocator.free(prefix);
    const chosen = try allocator.alloc(u64, lanes);
    defer allocator.free(chosen);
    @memset(log2_weights, -15);
    log2_weights[0] = 0;
    var prng = std.Random.DefaultPrng.init(0x20);
    for (words) |*word| word.* = prng.random().int(u64);
    try lawLog2Case(allocator, handle, log2_weights, words, prefix, chosen);
    try testing.expectEqual(@as(u64, law.overflow.total), prefix[lanes - 1]);
    var running: u64 = law.overflow.first;
    for (prefix, 0..) |bound, lane| {
        if (lane != 0) running += law.overflow.rest;
        try testing.expectEqual(running, bound);
    }
    for (words, chosen) |word, lane| {
        const target = mulhi(word, law.overflow.total);
        const expected: u64 = if (target < law.overflow.first)
            0
        else
            (target - law.overflow.first) / law.overflow.rest + 1;
        try testing.expectEqual(expected, lane);
    }
}

pub const Exp2Sweep = struct {
    inputs: u64 = 0,
    flushed: u64 = 0,
    worst_relative: f64 = 0,
    worst_input: f32 = 0,
    worst_observed: f32 = 0,
    worst_ulp_input: f32 = 0,
    worst_ulps: u32 = 0,
};

fn ulpsFrom(rounded: f32, observed: f32) u32 {
    const low: u32 = @bitCast(rounded);
    const high: u32 = @bitCast(observed);
    return if (low > high) low - high else high - low;
}

pub fn exp2Sweep(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !Exp2Sweep {
    const batch = 1 << 22;
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const lane = try builder.tensor(.f32, &.{batch});
    var function = try builder.beginFunction("u11_exp2_sweep", &.{lane}, &.{lane});
    try function.return_(&.{try function.exp2(function.parameter(0))});
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();
    const inputs = try allocator.alloc(f32, batch);
    defer allocator.free(inputs);
    const outputs = try allocator.alloc(f32, batch);
    defer allocator.free(outputs);
    const last: u32 = @bitCast(@as(f32, -126));
    var sweep: Exp2Sweep = .{};
    var next: u64 = 0x80000000;
    while (next <= last) {
        var filled: usize = 0;
        while (filled < batch) : (filled += 1) {
            inputs[filled] = @bitCast(@as(u32, @intCast(@min(next, last))));
            next += 1;
        }
        var out = [_][]u8{std.mem.sliceAsBytes(outputs)};
        try run(allocator, fragment, &.{std.mem.sliceAsBytes(inputs)}, &out);
        for (inputs, outputs, 0..) |input, observed, at| {
            const word: u64 = @as(u32, @bitCast(input));
            if (next > last + 1 and word == last and at + 1 < batch and @as(u32, @bitCast(inputs[at + 1])) == last) continue;
            sweep.inputs += 1;
            const exact = @exp2(@as(f64, input));
            if (observed == 0) {
                sweep.flushed += 1;
                continue;
            }
            const relative = @abs(@as(f64, observed) - exact) / exact;
            if (relative > sweep.worst_relative) {
                sweep.worst_relative = relative;
                sweep.worst_input = input;
                sweep.worst_observed = observed;
            }
            const ulps = ulpsFrom(@floatCast(exact), observed);
            if (ulps > sweep.worst_ulps) {
                sweep.worst_ulps = ulps;
                sweep.worst_ulp_input = input;
            }
        }
    }
    return sweep;
}

pub const ExpLogRoute = struct {
    worst_ulps: f64 = 0,
    worst_input: u32 = 0,
    worst_observed: u32 = 0,
    unfaithful: u64 = 0,

    fn score(self: *ExpLogRoute, input: u32, observed: f32, exact: f64) void {
        const inf = std.math.inf(f32);
        const near: f32 = @floatCast(exact);
        const below = if (@as(f64, near) > exact) std.math.nextAfter(f32, near, -inf) else near;
        const above = if (@as(f64, near) < exact) std.math.nextAfter(f32, near, inf) else near;
        const bracketed = if (std.math.isNan(exact))
            std.math.isNan(observed)
        else if (std.math.isInf(near) and !std.math.isInf(exact))
            observed == inf or observed == std.math.floatMax(f32)
        else
            observed == below or observed == above;
        if (!bracketed) self.unfaithful += 1;
        const ulps: f64 = if (std.math.isNan(exact) or std.math.isInf(exact))
            (if (bracketed) 0 else std.math.inf(f64))
        else if (std.math.isInf(observed))
            (if (std.math.isInf(near)) 0 else std.math.inf(f64))
        else
            @abs(@as(f64, observed) - exact) / ulpOf(exact);
        if (ulps > self.worst_ulps or std.math.isNan(ulps)) {
            self.worst_ulps = ulps;
            self.worst_input = input;
            self.worst_observed = @bitCast(observed);
        }
    }

    fn ulpOf(exact: f64) f64 {
        const magnitude = @abs(exact);
        if (magnitude < 0x1p-126) return 0x1p-149;
        return std.math.ldexp(@as(f64, 1), std.math.frexp(magnitude).exponent - 24);
    }
};

pub const ExpLogSweep = struct {
    inputs: u64 = 0,
    exp: ExpLogRoute = .{},
    exp_through_exp2: ExpLogRoute = .{},
    log: ExpLogRoute = .{},
    log_through_log2: ExpLogRoute = .{},
};

fn exactLog(input: f64) f64 {
    if (input < 0) return std.math.nan(f64);
    if (input == 0) return -std.math.inf(f64);
    return @log(input);
}

pub fn expLogSweep(allocator: std.mem.Allocator, handle: gpu.BackendHandle, stride: u64) !ExpLogSweep {
    const batch = 1 << 22;
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const lane = try builder.tensor(.f32, &.{batch});
    const scalar = try builder.tensor(.f32, &.{});
    var function = try builder.beginFunction("ptx_exp_log_sweep", &.{lane}, &.{ lane, lane, lane, lane });
    const input = function.parameter(0);
    const inverse_ln2 = try function.broadcast(try function.constant(scalar, &@as([4]u8, @bitCast(@as(f32, 0x1.715476p0)))), lane, &.{batch});
    const ln2 = try function.broadcast(try function.constant(scalar, &@as([4]u8, @bitCast(@as(f32, 0x1.62e430p-1)))), lane, &.{batch});
    try function.return_(&.{
        try function.exp(input),
        try function.exp2(try function.mul(input, inverse_ln2)),
        try function.log(input),
        try function.mul(try function.log2(input), ln2),
    });
    try function.finish();
    const fragment = try load(allocator, handle, &builder);
    defer fragment.deinit();
    const words = try allocator.alloc(f32, batch * 5);
    defer allocator.free(words);
    const inputs = words[0..batch];
    const outs = [_][]f32{ words[batch..][0..batch], words[2 * batch ..][0..batch], words[3 * batch ..][0..batch], words[4 * batch ..][0..batch] };
    var sweep: ExpLogSweep = .{};
    var next: u64 = 0;
    while (next < 1 << 32) {
        const first = next;
        for (inputs, 0..) |*slot, at| slot.* = @bitCast(@as(u32, @truncate(first + at * stride)));
        next += batch * stride;
        var out = [_][]u8{ std.mem.sliceAsBytes(outs[0]), std.mem.sliceAsBytes(outs[1]), std.mem.sliceAsBytes(outs[2]), std.mem.sliceAsBytes(outs[3]) };
        try run(allocator, fragment, &.{std.mem.sliceAsBytes(inputs)}, &out);
        for (inputs, 0..) |value, at| {
            if (first + at * stride >= 1 << 32) break;
            sweep.inputs += 1;
            const word: u32 = @bitCast(value);
            const exact_exp = @exp(@as(f64, value));
            const exact_log = exactLog(value);
            sweep.exp.score(word, outs[0][at], exact_exp);
            sweep.exp_through_exp2.score(word, outs[1][at], exact_exp);
            sweep.log.score(word, outs[2][at], exact_log);
            sweep.log_through_log2.score(word, outs[3][at], exact_log);
        }
    }
    return sweep;
}

pub fn expLogFaithful(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const stride: u64 = if (getenvPosix("PTX_EXP_LOG_SWEEP") != null) 1 else 4096;
    const sweep = try expLogSweep(allocator, handle, stride);
    inline for (.{ "exp", "exp_through_exp2", "log", "log_through_log2" }) |name| {
        const route = @field(sweep, name);
        std.debug.print("ptx exp log sweep: {s}: {d} inputs, worst {d:.4} ulps at 0x{x:0>8} observed 0x{x:0>8}, {d} unfaithful\n", .{
            name, sweep.inputs, route.worst_ulps, route.worst_input, route.worst_observed, route.unfaithful,
        });
    }
    try testing.expectEqual(@as(u64, 1 << 32) / stride, sweep.inputs);
    try testing.expectEqual(@as(u64, 0), sweep.exp.unfaithful);
    try testing.expectEqual(@as(u64, 0), sweep.log.unfaithful);
}

pub fn exp2SweepWitness(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    if (getenvPosix("U11_EXP2_SWEEP") == null) return error.SkipZigTest;
    const sweep = try exp2Sweep(allocator, handle);
    std.debug.print(
        "u11 exp2 sweep: {d} inputs, {d} flushed, worst relative {e} at {x} observed {x}, worst {d} ulps at {x}\n",
        .{
            sweep.inputs,
            sweep.flushed,
            sweep.worst_relative,
            sweep.worst_input,
            sweep.worst_observed,
            sweep.worst_ulps,
            sweep.worst_ulp_input,
        },
    );
    try testing.expectEqual(@as(u64, @as(u32, @bitCast(@as(f32, -126)))) - 0x80000000 + 1, sweep.inputs);
}

pub fn lawLog2Extremes(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const inf = std.math.inf(f32);
    const cases = [_]struct { log2_weights: []const f32, prefix: []const u64 }{
        .{ .log2_weights = &.{ 0, -200 }, .prefix = &.{ 1 << 61, (1 << 61) + 1 } },
        .{ .log2_weights = &.{ 0, -126 }, .prefix = &.{ 1 << 61, (1 << 61) + 1 } },
        .{ .log2_weights = &.{ 0, -0x1p40 }, .prefix = &.{ 1 << 61, (1 << 61) + 1 } },
        .{ .log2_weights = &.{ 0x1p40, -0x1p40 }, .prefix = &.{ 1 << 61, (1 << 61) + 1 } },
        .{ .log2_weights = &.{ -0x1p40, -0x1p40 }, .prefix = &.{ 1 << 60, 1 << 61 } },
        .{ .log2_weights = &.{ 0x1p61, 0 }, .prefix = &.{ 1 << 61, (1 << 61) + 1 } },
        .{ .log2_weights = &.{ -inf, -0x1p63, 0, -inf }, .prefix = &.{ 0, 0, 1 << 61, 1 << 61 } },
    };
    for (cases, 0..) |case, index| {
        errdefer std.debug.print("u11 law extremes: case {d}\n", .{index});
        const lanes = case.log2_weights.len;
        const total = case.prefix[lanes - 1];
        const boundary: u64 = @intCast(((@as(u128, case.prefix[0]) << 64) + total - 1) / total);
        const candidates = [4]u64{ 0, std.math.maxInt(u64), boundary, boundary -% 1 };
        var words: [4]u64 = undefined;
        var prefix: [4]u64 = undefined;
        var chosen: [4]u64 = undefined;
        for (words[0..lanes], 0..) |*word, at| word.* = candidates[at % candidates.len];
        try lawLog2Case(allocator, handle, case.log2_weights, words[0..lanes], prefix[0..lanes], chosen[0..lanes]);
        try testing.expectEqualSlices(u64, case.prefix, prefix[0..lanes]);
        for (words[0..lanes], chosen[0..lanes]) |word, lane| {
            const target = mulhi(word, total);
            const expected = for (case.prefix, 0..) |bound, at| {
                if (target < bound) break @as(u64, at);
            } else unreachable;
            try testing.expectEqual(expected, lane);
        }
    }
}
