const std = @import("std");
const gpu_abi = @import("gpu_abi");
const schema = @import("schema");
const source = @import("root.zig");

const Allocator = std.mem.Allocator;

pub const max_rank: usize = 16;

pub const View = struct {
    dtype: gpu_abi.DType,
    dimensions: []const u64,
    byte_strides: ?[]const u64 = null,
    byte_size: u64,

    pub fn eql(self: View, other: View) bool {
        if (self.dtype != other.dtype or self.byte_size != other.byte_size) return false;
        if (!std.mem.eql(u64, self.dimensions, other.dimensions)) return false;
        if (self.byte_strides == null and other.byte_strides == null) return true;
        if (std.mem.indexOfScalar(u64, self.dimensions, 0) != null) return true;
        if (self.dimensions.len > max_rank) return false;
        var self_dense: [max_rank]u64 = undefined;
        var other_dense: [max_rank]u64 = undefined;
        const self_strides = self.byte_strides orelse denseStrides(self.dtype, self.dimensions, &self_dense) orelse return false;
        const other_strides = other.byte_strides orelse denseStrides(other.dtype, other.dimensions, &other_dense) orelse return false;
        if (self_strides.len != self.dimensions.len or other_strides.len != other.dimensions.len) return false;
        for (self.dimensions, self_strides, other_strides) |extent, left, right| {
            if (extent > 1 and left != right) return false;
        }
        return true;
    }

    pub fn isDense(self: View) bool {
        const strides = self.byte_strides orelse return true;
        if (self.dimensions.len > max_rank or strides.len != self.dimensions.len) return false;
        if (std.mem.indexOfScalar(u64, self.dimensions, 0) != null) return true;
        var dense: [max_rank]u64 = undefined;
        const expected = denseStrides(self.dtype, self.dimensions, &dense) orelse return false;
        for (self.dimensions, strides, expected) |extent, actual, wanted| {
            if (extent > 1 and actual != wanted) return false;
        }
        return true;
    }
};

pub const Value = union(enum(u8)) {
    tensor: View,
    handle: schema.Identity,

    pub fn eql(self: Value, other: Value) bool {
        return switch (self) {
            .tensor => |view| other == .tensor and view.eql(other.tensor),
            .handle => |identity| other == .handle and identity.eql(other.handle),
        };
    }
};

pub const BoundarySpec = struct {
    id: source.BoundaryId,
    name: []const u8,
    value: Value,
    alias: Alias,
    provenance: source.ProvenanceSpec,
};

pub const Alias = union(enum(u8)) {
    disjoint,
    region: Region,

    pub const Region = struct {
        boundary: source.BoundaryId,
        byte_offset: u64,
    };

    pub fn eql(self: Alias, other: Alias) bool {
        return switch (self) {
            .disjoint => other == .disjoint,
            .region => |region| other == .region and
                region.boundary.value == other.region.boundary.value and
                region.byte_offset == other.region.byte_offset,
        };
    }
};

pub const Boundary = struct {
    id: source.BoundaryId,
    name: []const u8,
    value: Value,
    alias: Alias,
    provenance: source.Provenance,

    pub fn init(allocator: Allocator, spec: BoundarySpec) Allocator.Error!Boundary {
        const name = try allocator.dupe(u8, spec.name);
        errdefer allocator.free(name);
        const value = try ownValue(allocator, spec.value);
        errdefer freeValue(allocator, value);
        return .{
            .id = spec.id,
            .name = name,
            .value = value,
            .alias = spec.alias,
            .provenance = try source.Provenance.init(allocator, spec.provenance),
        };
    }

    pub fn clone(self: Boundary, allocator: Allocator) Allocator.Error!Boundary {
        return try init(allocator, .{
            .id = self.id,
            .name = self.name,
            .value = self.value,
            .alias = self.alias,
            .provenance = .{
                .path = self.provenance.path,
                .symbol = self.provenance.symbol,
                .line = self.provenance.line,
                .column = self.provenance.column,
            },
        });
    }

    pub fn deinit(self: *Boundary, allocator: Allocator) void {
        self.provenance.deinit(allocator);
        freeValue(allocator, self.value);
        allocator.free(self.name);
        self.* = undefined;
    }

    pub fn tensor(self: *const Boundary) ?View {
        return switch (self.value) {
            .tensor => |view| view,
            .handle => null,
        };
    }
};

fn ownValue(allocator: Allocator, value: Value) Allocator.Error!Value {
    return switch (value) {
        .tensor => |view| .{ .tensor = try ownView(allocator, view) },
        .handle => |identity| .{ .handle = .{
            .name = try allocator.dupe(u8, identity.name),
            .version = identity.version,
        } },
    };
}

fn ownView(allocator: Allocator, view: View) Allocator.Error!View {
    const dimensions = try source.slice.dupeOrEmpty(u64, allocator, view.dimensions);
    errdefer source.slice.freeOrEmpty(u64, allocator, dimensions);
    const byte_strides: ?[]const u64 = if (view.isDense())
        null
    else
        try source.slice.dupeOrEmpty(u64, allocator, view.byte_strides.?);
    return .{
        .dtype = view.dtype,
        .dimensions = dimensions,
        .byte_strides = byte_strides,
        .byte_size = view.byte_size,
    };
}

fn freeValue(allocator: Allocator, value: Value) void {
    switch (value) {
        .tensor => |view| {
            if (view.byte_strides) |strides| source.slice.freeOrEmpty(u64, allocator, strides);
            source.slice.freeOrEmpty(u64, allocator, view.dimensions);
        },
        .handle => |identity| allocator.free(identity.name),
    }
}

pub fn denseStrides(dtype: gpu_abi.DType, dimensions: []const u64, out: []u64) ?[]const u64 {
    var stride: u64 = dtype.sizeOf();
    var index = dimensions.len;
    while (index != 0) {
        index -= 1;
        out[index] = stride;
        stride = std.math.mul(u64, stride, dimensions[index]) catch return null;
    }
    return out[0..dimensions.len];
}

pub const FootprintError = error{ InvalidBoundaryShape, UnsupportedStrideLayout };

pub fn footprint(view: View) FootprintError!u64 {
    if (view.dimensions.len > max_rank) return error.InvalidBoundaryShape;
    const element: u64 = view.dtype.sizeOf();
    if (view.byte_strides) |strides| {
        if (strides.len != view.dimensions.len) return error.InvalidBoundaryShape;
    }
    if (std.mem.indexOfScalar(u64, view.dimensions, 0) != null) return 0;
    const strides = view.byte_strides orelse {
        var bytes = element;
        for (view.dimensions) |extent| bytes = std.math.mul(u64, bytes, extent) catch return error.InvalidBoundaryShape;
        return bytes;
    };
    if (strides.len != view.dimensions.len) return error.InvalidBoundaryShape;

    const Axis = struct { stride: u64, extent: u64 };
    var axes: [max_rank]Axis = undefined;
    var axis_count: usize = 0;
    var bytes = element;
    for (view.dimensions, strides) |extent, stride| {
        if (stride % view.dtype.alignOf() != 0) return error.InvalidBoundaryShape;
        if (extent == 1) continue;
        const span = std.math.mul(u64, extent - 1, stride) catch return error.InvalidBoundaryShape;
        bytes = std.math.add(u64, bytes, span) catch return error.InvalidBoundaryShape;
        var position = axis_count;
        while (position != 0 and axes[position - 1].stride > stride) : (position -= 1) {
            axes[position] = axes[position - 1];
        }
        axes[position] = .{ .stride = stride, .extent = extent };
        axis_count += 1;
    }
    var reach = element;
    for (axes[0..axis_count]) |axis| {
        if (axis.stride < reach) return error.UnsupportedStrideLayout;
        reach = std.math.mul(u64, axis.stride, axis.extent) catch return error.InvalidBoundaryShape;
    }
    return bytes;
}
