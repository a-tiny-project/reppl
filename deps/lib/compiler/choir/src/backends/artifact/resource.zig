const std = @import("std");
const schema = @import("schema");
const artifact_root = @import("choir_load").artifact;
const bytecode = @import("bytecode");

pub fn count(artifact: artifact_root.Artifact) usize {
    return artifact.payload.buffers.items.len + artifact.payload.text_dumps.items.len + artifact.payload.debug_records.items.len;
}

pub const Error = error{NoSpaceLeft};

pub fn write(
    artifact: artifact_root.Artifact,
    out: []bytecode.Resource,
) Error![]const bytecode.Resource {
    const required = count(artifact);
    if (out.len < required) return error.NoSpaceLeft;

    var index: usize = 0;
    for (artifact.payload.buffers.items) |buffer| {
        out[index] = .{
            .namespace = "choir.artifact.buffer",
            .name = buffer.name,
            .schema = identityForBufferFormat(buffer.format),
            .data = buffer.bytes,
        };
        index += 1;
    }
    for (artifact.payload.text_dumps.items) |dump| {
        out[index] = .{
            .namespace = "choir.artifact.text-dump",
            .name = dump.name,
            .schema = text_identity,
            .data = dump.contents,
        };
        index += 1;
    }
    for (artifact.payload.debug_records.items) |record| {
        out[index] = .{
            .namespace = "choir.artifact.debug",
            .name = record.name,
            .schema = identityForDebugRecord(record.kind),
            .data = record.bytes,
        };
        index += 1;
    }
    return out[0..index];
}

pub const text_identity = schema.Identity{ .name = "choir.artifact.text_dump", .version = 1 };

pub fn identityForBufferFormat(format: artifact_root.BufferFormat) schema.Identity {
    return switch (format) {
        inline else => |tag| .{ .name = "choir.artifact.buffer." ++ @tagName(tag), .version = 1 },
    };
}

pub fn identityForDebugRecord(kind: artifact_root.DebugRecordKind) schema.Identity {
    return switch (kind) {
        inline else => |tag| .{ .name = "choir.artifact.debug." ++ @tagName(tag), .version = 1 },
    };
}

pub const max_resource_bytes = artifact_root.serialization.format.max_blob_bytes;

fn validate(bytes: []const u8) schema.resource.ValidateError!void {
    if (bytes.len > max_resource_bytes) return error.MalformedResource;
}

fn print(bytes: []const u8, writer: *std.Io.Writer) std.Io.Writer.Error!void {
    try writer.print("{d} bytes", .{bytes.len});
}

pub const schemas = blk: {
    const formats = std.enums.values(artifact_root.BufferFormat);
    const kinds = std.enums.values(artifact_root.DebugRecordKind);
    var values: [formats.len + kinds.len + 1]schema.ResourceSchema = undefined;
    for (formats, 0..) |format, index| values[index] = .{
        .identity = identityForBufferFormat(format),
        .validate = validate,
        .print = print,
    };
    values[formats.len] = .{ .identity = text_identity, .validate = validate, .print = print };
    for (kinds, 0..) |kind, index| values[formats.len + 1 + index] = .{
        .identity = identityForDebugRecord(kind),
        .validate = validate,
        .print = print,
    };
    break :blk values;
};
