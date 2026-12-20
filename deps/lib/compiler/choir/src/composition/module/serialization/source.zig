const std = @import("std");
const gpu_abi = @import("gpu_abi");
const composition = @import("../../root.zig");
const serialization = @import("root.zig");

const source = composition.source;
const Reader = serialization.format.Reader;
const Writer = serialization.format.Writer;

pub fn write(
    writer: *Writer,
    module: *const source.PartitionedModule,
    pipelines: *const serialization.pipeline.Pipelines,
) serialization.SerializeError!void {
    try writer.writeString(module.name);
    try serialization.pipeline.write(writer, pipelines);
    try writer.writeCount(module.boundaries.items.len);
    for (module.boundaries.items) |boundary_value| try writeBoundary(writer, boundary_value);
    try writer.writeCount(module.partitions.items.len);
    for (module.partitions.items) |partition_value| try writePartition(writer, partition_value, pipelines);
    try writer.writeCount(module.call_sites.items.len);
    for (module.call_sites.items) |call_site| try writeCall(writer, call_site);
}

pub fn read(
    allocator: std.mem.Allocator,
    reader: *Reader,
    pipelines: *serialization.pipeline.Pipelines,
) serialization.DeserializeError!source.PartitionedModule {
    var module = try source.PartitionedModule.init(allocator, try reader.readString());
    errdefer module.deinit();

    pipelines.* = try serialization.pipeline.read(reader);
    const boundary_count = try reader.readCount();
    for (0..boundary_count) |_| try readBoundary(allocator, reader, &module);
    const partition_count = try reader.readCount();
    for (0..partition_count) |_| try readPartition(allocator, reader, &module, pipelines);
    const call_count = try reader.readCount();
    for (0..call_count) |_| try readCall(allocator, reader, &module);
    return module;
}

fn writeBoundary(writer: *Writer, value: source.Boundary) serialization.SerializeError!void {
    try writer.writeInt(u64, value.id.value);
    try writer.writeString(value.name);
    try writer.writeTag(std.meta.activeTag(value.value));
    switch (value.value) {
        .tensor => |view| {
            try writer.writeTag(view.dtype);
            try writeU64s(writer, view.dimensions);
            try writer.writeBool(view.byte_strides != null);
            if (view.byte_strides) |strides| try writeU64s(writer, strides);
            try writer.writeInt(u64, view.byte_size);
        },
        .handle => |identity| {
            try writer.writeString(identity.name);
            try writer.writeInt(u32, identity.version);
        },
    }
    try writeAlias(writer, value.alias);
    try serialization.provenance.write(writer, value.provenance);
}

fn readBoundary(
    allocator: std.mem.Allocator,
    reader: *Reader,
    module: *source.PartitionedModule,
) serialization.DeserializeError!void {
    const id = source.BoundaryId{ .value = try reader.readInt(u64) };
    const name = try reader.readString();
    var dimensions: []u64 = &.{};
    defer if (dimensions.len != 0) allocator.free(dimensions);
    var strides: ?[]u64 = null;
    defer if (strides) |values| if (values.len != 0) allocator.free(values);
    const value: source.Value = switch (try reader.readTag(std.meta.Tag(source.Value))) {
        .tensor => tensor: {
            const dtype = try reader.readTag(gpu_abi.DType);
            dimensions = try readU64s(allocator, reader);
            if (try reader.readBool()) strides = try readU64s(allocator, reader);
            const view = source.View{
                .dtype = dtype,
                .dimensions = dimensions,
                .byte_strides = strides,
                .byte_size = try reader.readInt(u64),
            };
            if (view.byte_strides != null and view.isDense()) return error.NonCanonicalBoundaryLayout;
            break :tensor .{ .tensor = view };
        },
        .handle => .{ .handle = .{
            .name = try reader.readString(),
            .version = try reader.readInt(u32),
        } },
    };
    const alias = try readAlias(reader);
    const provenance = try serialization.provenance.read(reader);
    try module.addBoundary(.{
        .id = id,
        .name = name,
        .value = value,
        .alias = alias,
        .provenance = provenance,
    });
}

fn writeAlias(writer: *Writer, alias: source.Alias) serialization.SerializeError!void {
    try writer.writeTag(std.meta.activeTag(alias));
    switch (alias) {
        .disjoint => {},
        .region => |region| {
            try writer.writeInt(u64, region.boundary.value);
            try writer.writeInt(u64, region.byte_offset);
        },
    }
}

fn readAlias(reader: *Reader) serialization.DeserializeError!source.Alias {
    return switch (try reader.readTag(std.meta.Tag(source.Alias))) {
        .disjoint => .disjoint,
        .region => .{ .region = .{
            .boundary = .{ .value = try reader.readInt(u64) },
            .byte_offset = try reader.readInt(u64),
        } },
    };
}

fn writePartition(
    writer: *Writer,
    value: source.Partition,
    pipelines: *const serialization.pipeline.Pipelines,
) serialization.SerializeError!void {
    try writer.writeInt(u64, value.id.value);
    try writer.writeString(value.name);
    try serialization.pipeline.writeIndex(writer, pipelines, value.pipeline);
    try writePorts(writer, value.inputs);
    try writePorts(writer, value.outputs);
    try serialization.reference.writeAddress(writer, value.product);
    try writer.writeTag(value.effect);
    try serialization.provenance.write(writer, value.provenance);
}

fn readPartition(
    allocator: std.mem.Allocator,
    reader: *Reader,
    module: *source.PartitionedModule,
    pipelines: *const serialization.pipeline.Pipelines,
) serialization.DeserializeError!void {
    const id = source.PartitionId{ .value = try reader.readInt(u64) };
    const name = try reader.readString();
    const pipeline = try serialization.pipeline.readIndex(reader, pipelines);
    const inputs = try readPorts(allocator, reader);
    defer allocator.free(inputs);
    const outputs = try readPorts(allocator, reader);
    defer allocator.free(outputs);
    const address = try serialization.reference.readAddress(reader);
    const effect = try reader.readTag(source.Effect);
    const provenance = try serialization.provenance.read(reader);
    try module.addPartition(.{
        .id = id,
        .name = name,
        .pipeline = pipeline,
        .inputs = inputs,
        .outputs = outputs,
        .product = address,
        .effect = effect,
        .provenance = provenance,
    });
}

fn writeCall(writer: *Writer, value: source.SemanticCallSite) serialization.SerializeError!void {
    try writer.writeInt(u64, value.id.value);
    try writer.writeString(value.name);
    try writer.writeInt(u64, value.caller.value);
    try writer.writeInt(u64, value.callee.value);
    try writePorts(writer, value.inputs);
    try writePorts(writer, value.outputs);
    try serialization.provenance.write(writer, value.provenance);
}

fn readCall(
    allocator: std.mem.Allocator,
    reader: *Reader,
    module: *source.PartitionedModule,
) serialization.DeserializeError!void {
    const id = source.CallSiteId{ .value = try reader.readInt(u64) };
    const name = try reader.readString();
    const caller = source.PartitionId{ .value = try reader.readInt(u64) };
    const callee = source.PartitionId{ .value = try reader.readInt(u64) };
    const inputs = try readPorts(allocator, reader);
    defer allocator.free(inputs);
    const outputs = try readPorts(allocator, reader);
    defer allocator.free(outputs);
    const provenance = try serialization.provenance.read(reader);
    try module.addCallSite(.{
        .id = id,
        .name = name,
        .caller = caller,
        .callee = callee,
        .inputs = inputs,
        .outputs = outputs,
        .provenance = provenance,
    });
}

pub fn writePorts(writer: *Writer, ports: []const source.Port) serialization.SerializeError!void {
    try writer.writeCount(ports.len);
    for (ports) |port| {
        try writer.writeInt(u64, port.boundary.value);
        try writer.writeTag(port.access);
        try writer.writeTag(port.ownership);
    }
}

pub fn readPorts(allocator: std.mem.Allocator, reader: *Reader) serialization.DeserializeError![]source.Port {
    const count = try reader.readCount();
    const ports = try allocator.alloc(source.Port, count);
    errdefer allocator.free(ports);
    for (ports) |*port| port.* = .{
        .boundary = .{ .value = try reader.readInt(u64) },
        .access = try reader.readTag(source.Access),
        .ownership = try reader.readTag(source.Ownership),
    };
    return ports;
}

fn writeU64s(writer: *Writer, values: []const u64) serialization.SerializeError!void {
    try writer.writeCount(values.len);
    for (values) |value| try writer.writeInt(u64, value);
}

fn readU64s(allocator: std.mem.Allocator, reader: *Reader) serialization.DeserializeError![]u64 {
    const count = try reader.readCount();
    if (count == 0) return &.{};
    const values = try allocator.alloc(u64, count);
    errdefer allocator.free(values);
    for (values) |*value| value.* = try reader.readInt(u64);
    return values;
}
