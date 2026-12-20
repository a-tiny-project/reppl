const alloc_arena = @import("alloc_arena");
const std = @import("std");
const model = @import("../root.zig");
const product = @import("product");
const serialization = @import("root.zig");
const reference = serialization.reference;
const format = serialization.format;

pub fn write(
    writer: *format.Writer,
    value: ?model.Linkage,
    manifests: *const reference.Manifests,
) serialization.SerializeError!void {
    try writer.writeBool(value != null);
    if (value) |linkage| try writeValue(writer, linkage.data, manifests);
}

pub fn read(
    allocator: std.mem.Allocator,
    reader: *format.Reader,
    module: *model.CompositionModule,
    manifests: *const reference.Manifests,
) serialization.DeserializeError!void {
    if (!try reader.readBool()) return;
    var arena = alloc_arena.Arena.init(allocator);
    defer arena.deinit();
    const records = try reference.createStore(allocator, module.source_module.partitions.items.len);
    defer records.release();
    const spec = try readValue(model.linkage.Spec, arena.allocator(), reader, records, manifests);
    try module.setLinkage(spec);
}

fn writeValue(
    writer: *format.Writer,
    value: anytype,
    manifests: *const reference.Manifests,
) serialization.SerializeError!void {
    const T = @TypeOf(value);
    if (T == product.ProductKey) {
        try writer.writeBlob(value.record.bytes());
        for (manifests.values[0..manifests.count], 0..) |manifest, i| {
            if (std.mem.eql(u8, manifest, value.record.compilerManifest())) {
                return writer.writeInt(u32, @intCast(i));
            }
        }
        return error.InvalidLinkageProduct;
    }
    switch (@typeInfo(T)) {
        .int => try writer.writeInt(T, value),
        .bool => try writer.writeBool(value),
        .void => {},
        .@"enum" => try writer.writeTag(value),
        .@"struct" => |info| inline for (info.field_names) |name| {
            try writeValue(writer, @field(value, name), manifests);
        },
        .@"union" => {
            try writer.writeTag(std.meta.activeTag(value));
            switch (value) {
                inline else => |payload| try writeValue(writer, payload, manifests),
            }
        },
        .pointer => |info| {
            if (info.child == u8) return writer.writeString(value);
            try writer.writeCount(value.len);
            for (value) |element| try writeValue(writer, element, manifests);
        },
        else => @compileError("unsupported Linkage wire field"),
    }
}

fn readValue(
    comptime T: type,
    allocator: std.mem.Allocator,
    reader: *format.Reader,
    records: *product.revision.Store,
    manifests: *const reference.Manifests,
) serialization.DeserializeError!T {
    if (T == product.ProductKey) return reference.readRecord(records, reader, manifests);
    return switch (@typeInfo(T)) {
        .int => try reader.readInt(T),
        .bool => try reader.readBool(),
        .void => {},
        .@"enum" => try reader.readTag(T),
        .@"struct" => |info| blk: {
            var value: T = undefined;
            inline for (info.field_names) |name| @field(value, name) = try readValue(
                @FieldType(T, name),
                allocator,
                reader,
                records,
                manifests,
            );
            break :blk value;
        },
        .@"union" => switch (try reader.readTag(std.meta.Tag(T))) {
            inline else => |tag| @unionInit(
                T,
                @tagName(tag),
                try readValue(@FieldType(T, @tagName(tag)), allocator, reader, records, manifests),
            ),
        },
        .pointer => |info| blk: {
            if (info.child == u8) break :blk try reader.readString();
            const values = try allocator.alloc(info.child, try reader.readCount());
            for (values) |*element| {
                element.* = try readValue(info.child, allocator, reader, records, manifests);
            }
            break :blk values;
        },
        else => @compileError("unsupported Linkage wire field"),
    };
}
