const std = @import("std");
const gpu_abi = @import("gpu_abi");
const semantics = @import("accy_choir").semantics;

pub const Options = semantics.Indexing;
pub const address_element_limit: u64 = std.math.maxInt(i32);
pub const default_scan_step_limit: u64 = 1 << 30;

pub const Error = semantics.ShapeError || error{
    AddressWidthUnsupported,
    AddressSpanOverflow,
    GatherFromEmptyAxis,
    ScatterFoldWorkExceeded,
    ScatterUpdateCountExceedsWinner,
    ScatterAtomicUnsupported,
    IndexDTypeUnsupported,
};

pub const Limits = struct {
    max_scan_steps: u64 = default_scan_step_limit,
};

pub const Geometry = struct {
    p: u64,
    o: u64,
    n: u64,
    i: u64,
    u: u64,
    data_count: u64,
    index_count: u64,
    gathered_count: u64,

    pub fn grouped(p: u64, o: u64, n: u64, i: u64, u: u64) Error!Geometry {
        const data = [_]i64{
            std.math.cast(i64, p) orelse return error.AddressWidthUnsupported,
            std.math.cast(i64, o) orelse return error.AddressWidthUnsupported,
            std.math.cast(i64, n) orelse return error.AddressWidthUnsupported,
            std.math.cast(i64, i) orelse return error.AddressWidthUnsupported,
        };
        const indices = [_]i64{
            data[0],
            std.math.cast(i64, u) orelse return error.AddressWidthUnsupported,
        };
        return init(&data, &indices, .{ .axis = 2, .batch_dims = 1 });
    }

    pub fn init(data: []const i64, indices: []const i64, options: Options) Error!Geometry {
        const axis = try semantics.indexingPosition(data, indices, options);
        const batch: usize = options.batch_dims;
        const data_count = try count(&.{data});
        const index_count = try count(&.{indices});
        const gathered_count = try count(&.{ data[0..axis], indices[batch..], data[axis + 1 ..] });
        for ([_]u64{ data_count, index_count, gathered_count }) |elements| {
            if (elements > address_element_limit) return error.AddressWidthUnsupported;
        }
        if (data_count == 0 and gathered_count == 0) return .{
            .p = 0,
            .o = 0,
            .n = @intCast(data[axis]),
            .i = 0,
            .u = 0,
            .data_count = 0,
            .index_count = index_count,
            .gathered_count = 0,
        };
        return .{
            .p = try count(&.{data[0..batch]}),
            .o = try count(&.{data[batch..axis]}),
            .n = @intCast(data[axis]),
            .i = try count(&.{data[axis + 1 ..]}),
            .u = try count(&.{indices[batch..]}),
            .data_count = data_count,
            .index_count = index_count,
            .gathered_count = gathered_count,
        };
    }

    pub fn requireGather(self: Geometry) Error!void {
        if (self.gathered_count != 0 and self.n == 0) return error.GatherFromEmptyAxis;
    }

    pub fn foldWork(self: Geometry, limits: Limits) Error!u64 {
        const steps = std.math.mul(u64, self.data_count, self.u) catch
            return error.ScatterFoldWorkExceeded;
        if (steps > limits.max_scan_steps) return error.ScatterFoldWorkExceeded;
        return steps;
    }

    pub fn winnerCount(self: Geometry) u64 {
        return self.p * self.o * self.n;
    }

    pub fn electionCount(self: Geometry) u64 {
        return self.p * self.o * self.u;
    }

    pub fn spans(self: Geometry, dtype: gpu_abi.DType, index_dtype: gpu_abi.DType) Error!Spans {
        _ = try indexMaximum(index_dtype);
        return .{
            .data = try byteSpan(self.data_count, dtype),
            .indices = try byteSpan(self.index_count, index_dtype),
            .gathered = try byteSpan(self.gathered_count, dtype),
        };
    }
};

pub fn requireIndexTarget(
    dtype: gpu_abi.DType,
    supported: bool,
    format: gpu_abi.ArtifactFormat,
) Error!void {
    _ = try indexMaximum(dtype);
    if (!supported or (format == .webgpu_wgsl and (dtype == .i64 or dtype == .u64))) {
        return error.IndexDTypeUnsupported;
    }
}

pub fn requireWinnerEncoding(updates: u64) Error!void {
    if (updates > std.math.maxInt(u32)) return error.ScatterUpdateCountExceedsWinner;
}

pub fn requireWinnerElection(format: gpu_abi.ArtifactFormat, atomic_u32: bool) Error!void {
    if (!format.usesHostLoopLaunch() and !atomic_u32) return error.ScatterAtomicUnsupported;
}

pub const Spans = struct {
    data: u64,
    indices: u64,
    gathered: u64,
};

pub fn byteSpan(elements: u64, dtype: gpu_abi.DType) Error!u64 {
    return std.math.mul(u64, elements, dtype.sizeOf()) catch error.AddressSpanOverflow;
}

pub fn indexMaximum(dtype: gpu_abi.DType) Error!u64 {
    return switch (dtype) {
        .i8 => std.math.maxInt(i8),
        .u8 => std.math.maxInt(u8),
        .i16 => std.math.maxInt(i16),
        .u16 => std.math.maxInt(u16),
        .i32 => std.math.maxInt(i32),
        .u32 => std.math.maxInt(u32),
        .i64 => std.math.maxInt(i64),
        .u64 => std.math.maxInt(u64),
        else => error.IndexDTypeUnsupported,
    };
}

fn count(parts: []const []const i64) Error!u64 {
    for (parts) |dims| for (dims) |extent| {
        std.debug.assert(extent >= 0);
        if (extent == 0) return 0;
    };
    var result: u64 = 1;
    for (parts) |dims| {
        const part = semantics.elementCount(dims) catch return error.AddressSpanOverflow;
        result = std.math.mul(u64, result, part) catch return error.AddressSpanOverflow;
    }
    return result;
}
