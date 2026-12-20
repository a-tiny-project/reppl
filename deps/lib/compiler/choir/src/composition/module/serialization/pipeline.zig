const std = @import("std");
const schema = @import("schema");
const serialization = @import("root.zig");
const format = serialization.format;

pub const Pipelines = struct {
    values: [format.max_pipelines]schema.Identity = undefined,
    count: usize = 0,

    pub fn intern(self: *Pipelines, identity: schema.Identity) format.WriteError!u16 {
        std.debug.assert(self.count <= self.values.len);
        if (self.find(identity)) |index| return index;
        if (self.count == self.values.len) return error.LimitExceeded;
        self.values[self.count] = identity;
        self.count += 1;
        return @intCast(self.count - 1);
    }

    pub fn find(self: *const Pipelines, identity: schema.Identity) ?u16 {
        for (self.values[0..self.count], 0..) |value, index| {
            if (value.eql(identity)) return @intCast(index);
        }
        return null;
    }

    pub fn at(self: *const Pipelines, index: u16) serialization.DeserializeError!schema.Identity {
        if (index >= self.count) return error.InvalidPipelineIndex;
        return self.values[index];
    }
};

pub fn write(writer: *format.Writer, pipelines: *const Pipelines) serialization.SerializeError!void {
    try writer.writeCount(pipelines.count);
    for (pipelines.values[0..pipelines.count]) |identity| {
        try writer.writeString(identity.name);
        try writer.writeInt(u32, identity.version);
    }
}

pub fn read(reader: *format.Reader) serialization.DeserializeError!Pipelines {
    var pipelines = Pipelines{};
    const count = try reader.readCount();
    if (count > format.max_pipelines) return error.LimitExceeded;
    for (0..count) |_| {
        const identity = schema.Identity{
            .name = try reader.readString(),
            .version = try reader.readInt(u32),
        };
        schema.validate(identity) catch return error.MalformedIdentity;
        if (pipelines.find(identity) != null) return error.DuplicatePipeline;
        pipelines.values[pipelines.count] = identity;
        pipelines.count += 1;
    }
    return pipelines;
}

pub fn writeIndex(writer: *format.Writer, pipelines: *const Pipelines, identity: schema.Identity) serialization.SerializeError!void {
    try writer.writeInt(u16, pipelines.find(identity).?);
}

pub fn readIndex(reader: *format.Reader, pipelines: *const Pipelines) serialization.DeserializeError!schema.Identity {
    return try pipelines.at(try reader.readInt(u16));
}

fn readTable(entries: []const schema.Identity) serialization.DeserializeError!Pipelines {
    var writer = format.Writer.init(std.testing.allocator);
    defer writer.deinit();
    writer.writeCount(entries.len) catch unreachable;
    for (entries) |identity| {
        writer.writeString(identity.name) catch unreachable;
        writer.writeInt(u32, identity.version) catch unreachable;
    }
    var reader = try format.Reader.init(writer.bytes.items);
    return try read(&reader);
}
