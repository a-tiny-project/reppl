const std = @import("std");
const gpu_abi = @import("gpu_abi");
const source = @import("../../source/root.zig");
const format = @import("../serialization/root.zig").format;

pub const Kind = enum(u8) { scalar = 1, value = 2, reference = 3 };
pub const Port = struct { kind: Kind, view: source.View };
pub const reference_view = source.View{ .dtype = .u8, .dimensions = &.{}, .byte_size = 1 };
const domain = "choir.signature.v1";
pub const Error = format.Error || source.VerificationError || error{InvalidSignature};
pub const Section = enum { parameters, results };
pub const Storage = struct {
    dimensions: [source.boundary.max_rank]u64,
    strides: [source.boundary.max_rank]u64,
};
pub const Inspection = struct { count: usize, port: ?Port = null };

pub fn inspect(
    bytes: []const u8,
    section: Section,
    position: ?usize,
    storage: *Storage,
) Error!Inspection {
    try verify(bytes);
    var reader = try format.Reader.init(bytes);
    _ = try reader.readRaw(domain.len);
    for (0..2) |group| {
        const count = try reader.readCount();
        for (0..count) |i| {
            const kind = try reader.readTag(Kind);
            const blob = try reader.readBlob();
            if (group != @backingInt(section) or position == null or position.? != i) continue;
            var view_reader = try format.Reader.init(blob);
            const dtype = try view_reader.readTag(gpu_abi.DType);
            const rank = try view_reader.readCount();
            for (storage.dimensions[0..rank]) |*extent| extent.* = try view_reader.readInt(u64);
            const explicit = try view_reader.readBool();
            if (explicit) for (storage.strides[0..rank]) |*stride| {
                stride.* = try view_reader.readInt(u64);
            };
            return .{ .count = count, .port = .{ .kind = kind, .view = .{
                .dtype = dtype,
                .dimensions = storage.dimensions[0..rank],
                .byte_strides = if (explicit) storage.strides[0..rank] else null,
                .byte_size = try view_reader.readInt(u64),
            } } };
        }
        if (group == @backingInt(section)) return .{ .count = count };
    }
    unreachable;
}

pub fn encode(allocator: std.mem.Allocator, parameters: []const Port, results: []const Port) ![]u8 {
    var writer = format.Writer.init(allocator);
    defer writer.deinit();
    try writer.writeRaw(domain);
    for ([_][]const Port{ parameters, results }) |ports| {
        try writer.writeCount(ports.len);
        for (ports) |port| {
            if (port.view.byte_strides) |values| {
                if (values.len != port.view.dimensions.len) return error.InvalidSignature;
            }
            try writer.writeTag(port.kind);
            var view = format.Writer.init(allocator);
            defer view.deinit();
            try view.writeTag(port.view.dtype);
            try view.writeCount(port.view.dimensions.len);
            for (port.view.dimensions) |extent| try view.writeInt(u64, extent);
            const strides = if (port.view.isDense()) null else port.view.byte_strides;
            try view.writeBool(strides != null);
            if (strides) |values| for (values, port.view.dimensions) |stride, extent| {
                try view.writeInt(u64, if (extent == 1) 0 else stride);
            };
            try view.writeInt(u64, port.view.byte_size);
            try writer.writeBlob(view.bytes.items);
        }
    }
    try verify(writer.bytes.items);
    return try writer.finish();
}

pub fn fingerprint(bytes: []const u8) u64 {
    return std.hash.Wyhash.hash(0, bytes);
}

pub fn verify(bytes: []const u8) Error!void {
    var reader = try format.Reader.init(bytes);
    if (!std.mem.eql(u8, domain, try reader.readRaw(domain.len))) return error.InvalidSignature;
    for (0..2) |_| {
        const count = try reader.readCount();
        for (0..count) |_| {
            const kind = try reader.readTag(Kind);
            var view_reader = try format.Reader.init(try reader.readBlob());
            const dtype = try view_reader.readTag(gpu_abi.DType);
            const rank = try view_reader.readCount();
            if (rank > source.boundary.max_rank) return error.InvalidSignature;
            var dimensions: [source.boundary.max_rank]u64 = undefined;
            var strides: [source.boundary.max_rank]u64 = undefined;
            for (dimensions[0..rank]) |*extent| extent.* = try view_reader.readInt(u64);
            const explicit = try view_reader.readBool();
            if (explicit) for (strides[0..rank]) |*stride| {
                stride.* = try view_reader.readInt(u64);
            };
            const view = source.View{
                .dtype = dtype,
                .dimensions = dimensions[0..rank],
                .byte_strides = if (explicit) strides[0..rank] else null,
                .byte_size = try view_reader.readInt(u64),
            };
            if (!view_reader.atEnd() or (explicit and view.isDense())) {
                return error.InvalidSignature;
            }
            if (explicit) for (view.dimensions, strides[0..rank]) |extent, stride| {
                if (extent == 1 and stride != 0) return error.InvalidSignature;
            };
            try source.verification.verifyBoundarySpec(.{
                .id = .{ .value = 1 },
                .name = "signature",
                .value = .{ .tensor = view },
                .alias = .disjoint,
                .provenance = .{ .path = "signature", .symbol = "signature" },
            });
            if (kind == .scalar and (rank != 0 or view.byte_size > 8)) {
                return error.InvalidSignature;
            }
            if (kind == .reference and !view.eql(reference_view)) return error.InvalidSignature;
        }
    }
    if (!reader.atEnd()) return error.InvalidSignature;
}
