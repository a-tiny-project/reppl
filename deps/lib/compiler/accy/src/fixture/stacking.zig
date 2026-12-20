const std = @import("std");
const gpu = @import("gpu");
const choir_root = @import("accy_choir");
const population = @import("population.zig");
const executable = @import("../executable/root.zig");

const ir = @import("choir").ir;
const semantic = choir_root.semantic;
const testing = std.testing;

const lanes = 4;

const StackCheck = struct {
    count: usize = 0,
    mixed: bool = false,

    fn visit(self: *StackCheck, op: *ir.Operation) !ir.Operation.WalkResult {
        if (!std.mem.eql(u8, op.name.name, choir_root.dialect.AccyDialect.StackOp.operation_name))
            return .advance;
        self.count += 1;
        var mask: u8 = 0;
        for (op.getOperandValues()) |operand| mask |= switch (try choir_root.dialect.tensorDType(operand.type)) {
            .i1 => @as(u8, 1),
            .i64 => @as(u8, 2),
            .u64 => @as(u8, 4),
            .f64 => @as(u8, 8),
            else => @as(u8, 0),
        };
        self.mixed = self.mixed or mask == 15;
        return .advance;
    }
};

fn loadStacked(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    builder: *semantic.Builder,
    mixed: bool,
) !*executable.LoadedFragment {
    const options = executable.FragmentCompilerOptions{ .artifact_format = population.formatOf(handle) };
    var prepared = try executable.prepareFragmentFromSemanticModule(allocator, handle, try builder.finish(), options);
    defer prepared.deinit();
    var check: StackCheck = .{};
    _ = try prepared.choir_module.walk(.{ .order = .pre_order }, &check, StackCheck.visit);
    try testing.expect(check.count > 0);
    if (mixed) try testing.expect(check.mixed);
    const compiled = try executable.compileFragmentFromPreparedJob(allocator, handle, &prepared, options);
    return executable.loadFragment(allocator, handle, compiled, options);
}

fn source(step: usize, at: usize) [3]usize {
    return .{
        at - 1,
        at - 1 - (step * 7) % (at - 1),
        at - 1 - (step * 3) % @min(at - 1, 5),
    };
}

fn literalOf(step: usize) f64 {
    return @as(f64, @floatFromInt(step % 17)) / 16.0 - 0.5;
}

pub fn sharedDag(allocator: std.mem.Allocator, handle: gpu.BackendHandle, steps: usize) !void {
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const typ = try builder.tensor(.f64, &.{lanes});
    const flag = try builder.tensor(.i1, &.{lanes});
    var halves: [lanes]f64 = @splat(0.5);
    var quarters: [lanes]f64 = @splat(0.25);
    var function = try builder.beginFunction("stacked_shared_dag", &.{ typ, typ, typ }, &.{ typ, typ });
    const half = try function.constant(typ, std.mem.sliceAsBytes(&halves));
    const quarter = try function.constant(typ, std.mem.sliceAsBytes(&quarters));
    const values = try allocator.alloc(*ir.Value, steps + 3);
    defer allocator.free(values);
    for (0..3) |index| values[index] = function.parameter(index);
    for (0..steps) |step| {
        const at = step + 3;
        const from = source(step, at);
        var bytes: [lanes]f64 = @splat(literalOf(step));
        const literal = try function.constant(typ, std.mem.sliceAsBytes(&bytes));
        const condition = try function.compare(values[from[0]], literal, flag, .lt);
        values[at] = try function.select(
            condition,
            try function.mul(try function.add(values[from[1]], literal), half),
            try function.mul(try function.add(values[from[2]], values[from[0]]), quarter),
        );
    }
    try function.return_(&.{ values[steps + 2], values[steps + 1] });
    try function.finish();
    const fragment = try loadStacked(allocator, handle, &builder, false);
    defer fragment.deinit();

    const inputs = [3][lanes]f64{
        .{ 0.75, -1.25, 3.5, 1e-3 },
        .{ 1.0625, 0.5, -0.25, 7.0 },
        .{ -2.0, 1.5, 0.875, 1.75 },
    };
    const expected = try allocator.alloc([lanes]f64, steps + 3);
    defer allocator.free(expected);
    for (0..3) |index| expected[index] = inputs[index];
    for (0..steps) |step| {
        const at = step + 3;
        const from = source(step, at);
        const literal = literalOf(step);
        for (0..lanes) |lane| {
            const a = expected[from[0]][lane];
            expected[at][lane] = if (a < literal)
                (expected[from[1]][lane] + literal) * 0.5
            else
                (expected[from[2]][lane] + a) * 0.25;
        }
    }

    var last: [lanes]f64 = @splat(0);
    var previous: [lanes]f64 = @splat(0);
    var outputs = [_][]u8{ std.mem.sliceAsBytes(&last), std.mem.sliceAsBytes(&previous) };
    try population.run(allocator, fragment, &.{
        std.mem.sliceAsBytes(&inputs[0]),
        std.mem.sliceAsBytes(&inputs[1]),
        std.mem.sliceAsBytes(&inputs[2]),
    }, &outputs);
    const want_last: [lanes]u64 = @bitCast(expected[steps + 2]);
    const want_previous: [lanes]u64 = @bitCast(expected[steps + 1]);
    const got_last: [lanes]u64 = @bitCast(last);
    const got_previous: [lanes]u64 = @bitCast(previous);
    for (last) |value| try testing.expect(std.math.isFinite(value));
    for (previous) |value| try testing.expect(std.math.isFinite(value));
    for (0..lanes) |lane| {
        try testing.expect(last[lane] != previous[lane]);
        for (0..lane) |earlier| {
            try testing.expect(last[lane] != last[earlier]);
            try testing.expect(previous[lane] != previous[earlier]);
        }
    }
    try testing.expectEqualSlices(u64, &want_last, &got_last);
    try testing.expectEqualSlices(u64, &want_previous, &got_previous);
}

pub fn mixedDag(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const real = try builder.tensor(.f64, &.{lanes});
    const signed = try builder.tensor(.i64, &.{lanes});
    const unsigned = try builder.tensor(.u64, &.{lanes});
    const flag = try builder.tensor(.i1, &.{lanes});
    const types = [_]ir.Type{ real, signed, unsigned, flag };
    var result_types: [10]ir.Type = undefined;
    result_types[0] = real;
    for (0..3) |checkpoint| @memcpy(result_types[1 + checkpoint * 3 ..][0..3], types[1..]);
    var function = try builder.beginFunction("mixed_stacked_exports", &types, &result_types);
    const mask: u64 = 0x8000_0000_0000_0001;
    var masks: [lanes]u64 = @splat(mask);
    var zeros: [lanes]f64 = @splat(0);
    const zero = try function.constant(real, std.mem.sliceAsBytes(&zeros));
    const x = try function.neg(function.parameter(0));
    const n = try function.neg(function.parameter(1));
    const u = try function.xor(function.parameter(2), try function.constant(unsigned, std.mem.sliceAsBytes(&masks)));
    const b = try function.not(function.parameter(3));
    var results: [10]*ir.Value = undefined;
    var chain = x;
    const width = @import("../preparation/root.zig").target.kernel_recompute_depth;
    for (0..3 * width) |step| {
        chain = try function.add(chain, x);
        if ((step + 1) % width != 0) continue;
        const checkpoint = (step + 1) / width - 1;
        const q = try function.compare(chain, zero, flag, .lt);
        results[1 + checkpoint * 3] = try function.select(q, n, function.parameter(1));
        results[2 + checkpoint * 3] = try function.select(q, u, function.parameter(2));
        results[3 + checkpoint * 3] = try function.xor(b, q);
    }
    results[0] = chain;
    try function.return_(&results);
    try function.finish();
    const fragment = try loadStacked(allocator, handle, &builder, true);
    defer fragment.deinit();
    const reals = [lanes]f64{ 0.125, -0.5, 2, -3 };
    const integers = [lanes]i64{ -7, 13, -101, 1 << 40 };
    const words = [lanes]u64{ 0, 17, std.math.maxInt(u64), 0x7000_0000_0000_0042 };
    const flags = [lanes]u8{ 0, 1, 1, 0 };
    var out_real: [lanes]f64 = @splat(0);
    var out_signed: [3][lanes]i64 = @splat(@splat(0));
    var out_unsigned: [3][lanes]u64 = @splat(@splat(0));
    var out_flag: [3][lanes]u8 = @splat(@splat(0));
    var outputs: [10][]u8 = undefined;
    outputs[0] = std.mem.sliceAsBytes(&out_real);
    for (0..3) |checkpoint| {
        outputs[1 + checkpoint * 3] = std.mem.sliceAsBytes(&out_signed[checkpoint]);
        outputs[2 + checkpoint * 3] = std.mem.sliceAsBytes(&out_unsigned[checkpoint]);
        outputs[3 + checkpoint * 3] = &out_flag[checkpoint];
    }
    try population.run(allocator, fragment, &.{
        std.mem.sliceAsBytes(&reals),
        std.mem.sliceAsBytes(&integers),
        std.mem.sliceAsBytes(&words),
        &flags,
    }, &outputs);
    for (0..lanes) |lane| {
        var expected = -reals[lane];
        for (0..3 * width) |_| expected += -reals[lane];
        try testing.expectEqual(@as(u64, @bitCast(expected)), @as(u64, @bitCast(out_real[lane])));
        const q = expected < 0;
        for (0..3) |checkpoint| {
            try testing.expectEqual(if (q) -integers[lane] else integers[lane], out_signed[checkpoint][lane]);
            try testing.expectEqual(if (q) words[lane] ^ mask else words[lane], out_unsigned[checkpoint][lane]);
            try testing.expectEqual(flags[lane] ^ 1 ^ @as(u8, @intFromBool(q)), out_flag[checkpoint][lane]);
        }
    }
}

pub fn packedBroadcast(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    var builder = try semantic.Builder.init(allocator, .standard);
    errdefer builder.deinit();
    const packed_type = try builder.tensor(.u64, &.{ 2, 1 });
    const row = try builder.tensor(.f64, &.{1});
    const vector = try builder.tensor(.f64, &.{lanes});
    var function = try builder.beginFunction("packed_broadcast", &.{packed_type}, &.{vector});
    const unstack = try choir_root.dialect.AccyDialect.UnstackOp.create(function.ctx, function.location, function.parameter(0), 1, row);
    try function.entry.addOperation(unstack.op);
    const result = try function.broadcastInDim(unstack.getResult(), vector, &.{lanes}, &.{0});
    try function.return_(&.{result});
    try function.finish();
    const fragment = try population.load(allocator, handle, &builder);
    defer fragment.deinit();
    const words = [2]u64{ @bitCast(@as(f64, 1.25)), @bitCast(@as(f64, -7.25)) };
    var actual: [lanes]f64 = @splat(0);
    var outputs = [_][]u8{std.mem.sliceAsBytes(&actual)};
    try population.run(allocator, fragment, &.{std.mem.sliceAsBytes(&words)}, &outputs);
    const expected: [lanes]f64 = @splat(-7.25);
    try testing.expectEqualSlices(u64, &@as([lanes]u64, @bitCast(expected)), &@as([lanes]u64, @bitCast(actual)));
}

pub fn unitShapes(allocator: std.mem.Allocator, handle: gpu.BackendHandle) !void {
    const unit: [33]i64 = @splat(1);
    for ([_]usize{ 32, 33 }) |rank| {
        var builder = try semantic.Builder.init(allocator, .standard);
        errdefer builder.deinit();
        const typ = try builder.tensor(.f64, unit[0..rank]);
        var function = try builder.beginFunction("stacked_unit_shape", &.{typ}, &.{typ});
        var older = function.parameter(0);
        var newer = try function.neg(older);
        var want_older: f64 = 0.5;
        var want_newer: f64 = -0.5;
        for (0..@import("../preparation/root.zig").target.kernel_recompute_depth + 4) |_| {
            const next = try function.add(newer, older);
            older = newer;
            newer = next;
            const want_next = want_newer + want_older;
            want_older = want_newer;
            want_newer = want_next;
        }
        try function.return_(&.{newer});
        try function.finish();
        const fragment = try loadStacked(allocator, handle, &builder, false);
        defer fragment.deinit();
        const input = [1]f64{0.5};
        var actual: [1]f64 = @splat(0);
        var outputs = [_][]u8{std.mem.sliceAsBytes(&actual)};
        try population.run(allocator, fragment, &.{std.mem.sliceAsBytes(&input)}, &outputs);
        try testing.expect(std.math.isFinite(actual[0]));
        try testing.expectEqual(@as(u64, @bitCast(want_newer)), @as(u64, @bitCast(actual[0])));
    }
}
