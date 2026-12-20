const std = @import("std");
const ArtifactFormat = @import("format.zig").ArtifactFormat;
const Error = @import("errors.zig").Error;

pub const ScalarArgument = union(enum) {
    i32: i32,
    u32: u32,
    i64: i64,
    u64: u64,
    f32: f32,
    f64: f64,

    pub fn byteSize(self: ScalarArgument) u32 {
        return switch (self) {
            .i32, .u32, .f32 => 4,
            .i64, .u64, .f64 => 8,
        };
    }
};

pub const LaunchGeometry = struct {
    grid: [3]u32 = .{ 1, 1, 1 },
    threadgroup: [3]u32 = .{ 1, 1, 1 },
    dynamic_shared_memory_bytes: u32 = 0,

    pub fn threadCount(self: LaunchGeometry) Error!u64 {
        var count: u64 = 1;
        for (self.grid ++ self.threadgroup) |value| {
            count = std.math.mul(u64, count, value) catch return error.CapabilityMismatch;
        }
        return count;
    }
};

pub const launch_shape_argument_count: u32 = 8;

pub const LaunchShape = struct {
    first: u32,
    upper: u32,
    grid: [3]u32,
    threadgroup: [3]u32,

    pub fn range(self: LaunchShape, first: u32, upper: u32) LaunchShape {
        std.debug.assert(self.first <= first);
        std.debug.assert(first <= upper);
        std.debug.assert(upper <= self.upper);
        var restricted = self;
        restricted.first = first;
        restricted.upper = upper;
        return restricted;
    }

    pub fn scalarArguments(self: LaunchShape, out: []ScalarArgument) Error!void {
        if (out.len < launch_shape_argument_count) return error.InvalidArtifact;
        out[0] = .{ .u32 = self.first };
        out[1] = .{ .u32 = self.upper };
        out[2] = .{ .u32 = self.grid[0] };
        out[3] = .{ .u32 = self.grid[1] };
        out[4] = .{ .u32 = self.grid[2] };
        out[5] = .{ .u32 = self.threadgroup[0] };
        out[6] = .{ .u32 = self.threadgroup[1] };
        out[7] = .{ .u32 = self.threadgroup[2] };
    }
};

pub fn kernelArgumentCount(argument_count: u32) Error!u32 {
    return std.math.add(u32, argument_count, launch_shape_argument_count) catch
        return error.InvalidArtifact;
}

pub fn launchShape(total_count: u64, geometry: LaunchGeometry) Error!LaunchShape {
    const thread_count = geometry.threadCount() catch return error.InvalidArtifact;
    if (total_count > thread_count) return error.InvalidArtifact;
    const shape = LaunchShape{
        .first = 0,
        .upper = std.math.cast(u32, total_count) orelse return error.InvalidArtifact,
        .grid = try launchAxisExtents(geometry.grid),
        .threadgroup = try launchAxisExtents(geometry.threadgroup),
    };
    std.debug.assert(shape.upper <= thread_count);
    return shape;
}

pub fn launchShapeArguments(
    allocator: std.mem.Allocator,
    total_count: u64,
    geometry: LaunchGeometry,
) Error![]ScalarArgument {
    const shape = try launchShape(total_count, geometry);
    const arguments = allocator.alloc(ScalarArgument, launch_shape_argument_count) catch
        return error.OutOfMemory;
    errdefer allocator.free(arguments);
    try shape.scalarArguments(arguments);
    return arguments;
}

pub const ThreadgroupFacts = struct {
    max_threads: u32 = 1,
    max_blocks: [3]u32 = .{ 1, 1, 1 },
    max_threads_per_dim: [3]u32 = .{ 1, 1, 1 },
    max_grid_per_dim: [3]u32 = .{ 1, 1, 1 },
    shared_memory_bytes: u32 = 0,
};

pub const LaunchError = Error || error{LaunchArgumentMismatch};

pub fn launchArgumentCount(format: ArtifactFormat) u32 {
    return if (format.usesHostLoopLaunch()) launch_shape_argument_count else 0;
}

pub fn argumentCount(format: ArtifactFormat, entry_count: u32) Error!u32 {
    if (!format.usesHostLoopLaunch()) return entry_count;
    const count = try kernelArgumentCount(entry_count);
    std.debug.assert(count == entry_count + launchArgumentCount(format));
    return count;
}

pub fn launchGeometry(
    format: ArtifactFormat,
    total_count: u64,
    geometry: ?LaunchGeometry,
) LaunchError!?LaunchGeometry {
    if (!format.usesHostLoopLaunch()) return geometry;
    if (geometry) |value| return value;
    const count = std.math.cast(u32, @max(total_count, 1)) orelse
        return error.LaunchArgumentMismatch;
    return .{ .grid = .{ count, 1, 1 }, .threadgroup = .{ 1, 1, 1 } };
}

pub fn staticArguments(
    allocator: std.mem.Allocator,
    format: ArtifactFormat,
    total_count: u64,
    geometry: ?LaunchGeometry,
) LaunchError![]ScalarArgument {
    if (!format.usesHostLoopLaunch()) return &.{};
    const arguments = try launchShapeArguments(
        allocator,
        total_count,
        (try launchGeometry(format, total_count, geometry)).?,
    );
    std.debug.assert(arguments.len == launchArgumentCount(format));
    return arguments;
}

fn launchAxisExtents(values: [3]u32) Error![3]u32 {
    for (values) |value| {
        if (value == 0) return error.InvalidArtifact;
    }
    return values;
}
