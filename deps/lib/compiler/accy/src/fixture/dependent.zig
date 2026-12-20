const std = @import("std");
const choir_root = @import("accy_choir");

const ir = @import("choir").ir;

pub const lanes = 4;
pub const trips = 16;
pub const width = 3;

pub const Loop = struct {
    adds: usize = 1,
    scalar_predicate: bool = false,
    scalar_carry: bool = false,
    row_carry: bool = false,
};

pub fn build(allocator: std.mem.Allocator, loop: Loop) !*choir_root.semantic.SemanticModule {
    var builder = try choir_root.SemanticBuilder.init(allocator, .testing);
    errdefer builder.deinit();
    const values = try builder.tensor(.f32, &.{lanes});
    const counts = try builder.tensor(.i32, &.{lanes});
    const real = try builder.tensor(.f32, &.{});
    const count = try builder.tensor(.i32, &.{});
    const bits = try builder.tensor(.i1, &.{lanes});
    const bit = try builder.tensor(.i1, &.{});
    const rows = try builder.tensor(.f32, &.{ lanes, width });
    var function = try builder.beginFunction("dependent", &.{ values, counts, real }, &.{values});
    const zeros: [lanes]i32 = @splat(0);
    const start = try function.constant(counts, std.mem.sliceAsBytes(&zeros));
    var carries: [4]*ir.Value = .{ function.parameter(0), start, undefined, undefined };
    var carried: usize = 2;
    if (loop.scalar_carry) {
        carries[carried] = function.parameter(2);
        carried += 1;
    }
    const row_at = carried;
    if (loop.row_carry) {
        carries[carried] = try function.broadcastInDim(function.parameter(0), rows, &.{ lanes, width }, &.{0});
        carried += 1;
    }
    var iterate = try function.beginIterate(carries[0..carried], .carries_only, trips);
    const body = iterate.inner();
    var value = iterate.carry(0);
    for (0..loop.adds) |_| {
        value = try body.add(value, try body.broadcastInDim(function.parameter(2), values, &.{lanes}, &.{}));
    }
    var row = if (loop.row_carry) iterate.carry(row_at) else undefined;
    if (loop.row_carry) for (0..loop.adds) |_| {
        row = try body.add(row, try body.broadcastInDim(function.parameter(2), rows, &.{ lanes, width }, &.{}));
    };
    const ones: [lanes]i32 = @splat(1);
    const counted = try body.add(iterate.carry(1), try body.constant(counts, std.mem.sliceAsBytes(&ones)));
    const predicate = if (loop.scalar_predicate) blk: {
        const most: i32 = std.math.maxInt(i32);
        const zero: i32 = 0;
        const least = try body.reduce(
            try body.sub(function.parameter(1), counted),
            try body.constant(count, std.mem.asBytes(&most)),
            count,
            "min",
            &.{0},
        );
        break :blk try body.compare(least, try body.constant(count, std.mem.asBytes(&zero)), bit, .gt);
    } else try body.compare(counted, function.parameter(1), bits, .lt);
    var yields = [_]*ir.Value{ value, counted, undefined, undefined };
    if (loop.scalar_carry) yields[2] = try body.add(iterate.carry(2), iterate.carry(2));
    if (loop.row_carry) yields[row_at] = row;
    try iterate.yield_(predicate, yields[0..carried], &.{});
    const answer = if (loop.row_carry) largest: {
        const least: f32 = -std.math.inf(f32);
        break :largest try function.reduce(iterate.result(row_at), try function.constant(real, std.mem.asBytes(&least)), values, "max", &.{1});
    } else iterate.result(0);
    try function.return_(&.{answer});
    try function.finish();
    return builder.finish();
}

pub fn expected(loop: Loop, start: [lanes]f32, limits: [lanes]i32, step: f32) [lanes]f32 {
    var steps: [lanes]usize = undefined;
    for (&steps, limits) |*taken, limit| taken.* = @intCast(std.math.clamp(limit, 1, trips));
    if (loop.scalar_predicate) {
        const least = std.mem.min(usize, &steps);
        @memset(&steps, least);
    }
    var result = start;
    for (&result, steps) |*value, taken| {
        for (0..taken * loop.adds) |_| value.* += step;
    }
    return result;
}
