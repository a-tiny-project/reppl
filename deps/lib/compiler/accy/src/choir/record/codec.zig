const std = @import("std");
const choir = @import("choir");
const choir_load = @import("choir_load");
const reference = @import("root.zig").reference;
const Stage = @import("../root.zig").publication.Stage;
const binary = choir_load.binary;

pub const limits = binary.Limits{
    .serialized_bytes = 64 * 1024 * 1024,
    .string_bytes = 64 * 1024 * 1024,
    .blob_bytes = 64 * 1024 * 1024,
    .collection_entries = 1024 * 1024,
    .total_entries = 4 * 1024 * 1024,
};
const Writer = binary.Writer(limits);
const Reader = binary.Reader(limits);

pub const version: u32 = 2;

pub fn Decoded(comptime T: type) type {
    return struct {
        arena: std.heap.ArenaAllocator,
        value: T,

        pub fn deinit(self: *@This()) void {
            self.arena.deinit();
            self.* = undefined;
        }
    };
}

pub fn encode(
    allocator: std.mem.Allocator,
    comptime T: type,
    stage: Stage,
    source: anytype,
    references: *const reference.Index,
) ![]u8 {
    var writer = Writer.init(allocator);
    defer writer.deinit();
    try writer.writeInt(u32, version);
    try writer.writeTag(stage);
    try write(&writer, references, T, source, 0);
    return writer.finish();
}

pub fn decode(
    allocator: std.mem.Allocator,
    comptime T: type,
    stage: Stage,
    bytes: []const u8,
) !Decoded(
    T,
) {
    return decodeAs(.owned, allocator, T, stage, bytes);
}

pub fn view(
    allocator: std.mem.Allocator,
    comptime T: type,
    stage: Stage,
    bytes: []const u8,
) !Decoded(T) {
    return decodeAs(.borrowed, allocator, T, stage, bytes);
}

const Payload = enum { owned, borrowed };

fn decodeAs(
    comptime payload: Payload,
    allocator: std.mem.Allocator,
    comptime T: type,
    stage: Stage,
    bytes: []const u8,
) !Decoded(T) {
    var arena = std.heap.ArenaAllocator.init(allocator);
    errdefer arena.deinit();
    var reader = try Reader.init(bytes);
    if (try reader.readInt(u32) != version) return error.UnknownSchema;
    if (try reader.readTag(Stage) != stage) return error.WrongStage;
    const value = try read(&reader, arena.allocator(), payload, T, 0);
    if (!reader.atEnd()) return error.InvalidStageRecord;
    return .{ .arena = arena, .value = value };
}

fn write(
    writer: *Writer,
    refs: *const reference.Index,
    comptime T: type,
    source: anytype,
    comptime depth: u8,
) anyerror!void {
    if (depth == 32) @compileError("stage record type exceeds codec depth");
    if (T == reference.Operation and @TypeOf(source) != T) {
        return write(writer, refs, T, try refs.operation(source), depth + 1);
    }
    if (T == reference.Value and @TypeOf(source) != T) {
        return write(writer, refs, T, try refs.value(source), depth + 1);
    }
    const value = indirect(source);
    if (T == choir.product.recipe.ArithmeticPolicy) return writer.writeRaw(&value.canonicalBytes());
    if (T == choir.passes.CauseName or T == choir.passes.CauseText) {
        try writer.writeBool(value.truncated);
        try writer.writeCount(value.len);
        return writer.writeRaw(value.slice());
    }
    if (T == choir.passes.CauseLocation) {
        try writer.writeBool(value.truncated);
        try writer.writeCount(value.count);
        for (value.frames[0..value.count]) |frame| try write(writer, refs, T.Frame, frame, depth + 1);
        return;
    }
    switch (@typeInfo(T)) {
        .int => try writer.writeInt(if (T == usize) u64 else T, std.math.cast(T, value) orelse
            return error.InvalidStageRecord),
        .float => |info| try writer.writeInt(@Int(.unsigned, info.bits), @bitCast(@as(T, value))),
        .bool => try writer.writeBool(value),
        .@"enum" => |info| if (info.mode == .nonexhaustive)
            try writer.writeInt(info.tag_type, @backingInt(@as(T, value)))
        else
            try writer.writeTag(@as(T, value)),
        .optional => |info| {
            try writer.writeBool(value != null);
            if (value) |present| try write(writer, refs, info.child, present, depth + 1);
        },
        .pointer => |info| {
            if (info.size != .slice) @compileError("retained stage pointers must be slices");
            const items = slice(value);
            try writer.writeCount(items.len);
            if (info.child == u8) return writer.writeRaw(items);
            for (items) |item| try write(writer, refs, info.child, item, depth + 1);
        },
        .array => |info| for (value) |item| try write(writer, refs, info.child, item, depth + 1),
        .@"struct" => |info| inline for (info.field_names, info.field_types) |name, Field| {
            try write(writer, refs, Field, @field(value, name), depth + 1);
        },
        .@"union" => |info| {
            const tag = std.meta.activeTag(value);
            try writer.writeTag(tag);
            inline for (info.field_names, info.field_types) |name, Field| {
                if (std.mem.eql(u8, @tagName(tag), name)) {
                    try write(writer, refs, Field, @field(value, name), depth + 1);
                    return;
                }
            }
            unreachable;
        },
        .void => {},
        else => @compileError("unsupported stage record field"),
    }
}

fn read(
    reader: *Reader,
    allocator: std.mem.Allocator,
    comptime payload: Payload,
    comptime T: type,
    comptime depth: u8,
) anyerror!T {
    if (depth == 32) @compileError("stage record type exceeds codec depth");
    if (T == choir.product.recipe.ArithmeticPolicy) {
        return T.fromCanonicalBytes((try reader.readRaw(T.canonical_len))[0..T.canonical_len]);
    }
    if (T == choir.passes.CauseName or T == choir.passes.CauseText) {
        const truncated = try reader.readBool();
        const count = try reader.readCount();
        if (count > T.room) return error.InvalidStageRecord;
        var value: T = .of(try reader.readRaw(count));
        value.truncated = truncated;
        return value;
    }
    if (T == choir.passes.CauseLocation) {
        const truncated = try reader.readBool();
        const count = try reader.readCount();
        if (count > T.frame_capacity) return error.InvalidStageRecord;
        var value: T = .{ .truncated = truncated, .count = @intCast(count) };
        for (value.frames[0..count]) |*frame| frame.* = try read(reader, allocator, payload, T.Frame, depth + 1);
        return value;
    }
    return switch (@typeInfo(T)) {
        .int => std.math.cast(T, try reader.readInt(if (T == usize) u64 else T)) orelse
            error.InvalidStageRecord,
        .float => |info| @bitCast(try reader.readInt(@Int(.unsigned, info.bits))),
        .bool => reader.readBool(),
        .@"enum" => |info| if (info.mode == .nonexhaustive)
            @fromBackingInt(try reader.readInt(info.tag_type))
        else
            reader.readTag(T),
        .optional => |info| if (try reader.readBool())
            try read(reader, allocator, payload, info.child, depth + 1)
        else
            null,
        .pointer => |info| result: {
            if (info.size != .slice) @compileError("retained stage pointers must be slices");
            const count = try reader.readCount();
            if (info.child == u8) {
                const bytes = try reader.readRaw(count);
                if (payload == .borrowed and info.attrs.@"const") break :result bytes;
                break :result try allocator.dupe(u8, bytes);
            }
            const items = try allocator.alloc(info.child, count);
            for (items) |*item| {
                item.* = try read(reader, allocator, payload, info.child, depth + 1);
            }
            break :result items;
        },
        .array => |info| result: {
            var items: T = undefined;
            for (&items) |*item| {
                item.* = try read(reader, allocator, payload, info.child, depth + 1);
            }
            break :result items;
        },
        .@"struct" => |info| result: {
            var value: T = undefined;
            inline for (info.field_names, info.field_types) |name, Field| {
                @field(value, name) = try read(reader, allocator, payload, Field, depth + 1);
            }
            break :result value;
        },
        .@"union" => |info| result: {
            const tag = try reader.readTag(info.tag_type.?);
            inline for (info.field_names, info.field_types) |name, Field| {
                if (std.mem.eql(u8, @tagName(tag), name)) {
                    const item = try read(reader, allocator, payload, Field, depth + 1);
                    break :result @unionInit(T, name, item);
                }
            }
            unreachable;
        },
        .void => {},
        else => @compileError("unsupported stage record field"),
    };
}

pub fn validateReferences(value: anytype, image: choir.bytecode.image.View) !void {
    return validate(value, image, 0);
}

fn validate(value: anytype, image: choir.bytecode.image.View, comptime depth: u8) anyerror!void {
    if (depth == 32) @compileError("stage record type exceeds codec depth");
    const T = @TypeOf(value);
    if (T == reference.Operation) return value.validate(image);
    if (T == reference.Value) {
        _ = try value.ordinal(image);
        return;
    }
    switch (@typeInfo(T)) {
        .optional => if (value) |present| try validate(present, image, depth + 1),
        .pointer, .array => for (value) |item| try validate(item, image, depth + 1),
        .@"struct" => |info| inline for (info.field_names) |name| {
            try validate(@field(value, name), image, depth + 1);
        },
        .@"union" => switch (value) {
            inline else => |payload| try validate(payload, image, depth + 1),
        },
        else => {},
    }
}

pub fn coverage(
    comptime Source: type,
    comptime Record: type,
    comptime administrative: []const []const u8,
) void {
    inline for (@typeInfo(Source).@"struct".field_names) |name| {
        if (!@hasField(Record, name)) {
            const ignored = comptime for (administrative) |candidate| {
                if (std.mem.eql(u8, candidate, name)) break true;
            } else false;
            if (!ignored) {
                @compileError("uncaptured stage field: " ++ @typeName(Source) ++ "." ++ name);
            }
        }
    }
    inline for (administrative) |name| {
        if (!@hasField(Source, name) or @hasField(Record, name)) {
            @compileError("invalid administrative stage field: " ++ name);
        }
    }
}

fn indirect(value: anytype) Indirect(@TypeOf(value)) {
    return if (comptime @typeInfo(@TypeOf(value)) == .pointer and
        @typeInfo(@TypeOf(value)).pointer.size == .one) value.* else value;
}

fn Indirect(comptime T: type) type {
    return if (@typeInfo(T) == .pointer and @typeInfo(T).pointer.size == .one)
        @typeInfo(T).pointer.child
    else
        T;
}

fn slice(value: anytype) Slice(@TypeOf(value)) {
    return if (comptime @typeInfo(@TypeOf(value)) == .@"struct") value.items else value;
}

fn Slice(comptime T: type) type {
    return if (@typeInfo(T) == .@"struct") @FieldType(T, "items") else T;
}

pub fn compare(value: anytype, source: anytype, refs: *const reference.Index) !void {
    return compareField(value, source, refs, 0);
}

fn compareField(
    value: anytype,
    source: anytype,
    refs: *const reference.Index,
    comptime depth: u8,
) anyerror!void {
    if (depth == 32) @compileError("stage record type exceeds codec depth");
    const T = @TypeOf(value);
    if (T == reference.Operation and @TypeOf(source) != T) {
        return compareField(value, try refs.operation(source), refs, depth + 1);
    }
    if (T == reference.Value and @TypeOf(source) != T) {
        return compareField(value, try refs.value(source), refs, depth + 1);
    }
    const expected = indirect(source);
    if (T == choir.passes.CauseName or T == choir.passes.CauseText) {
        if (value.truncated != expected.truncated or !std.mem.eql(u8, value.slice(), expected.slice())) return error.UnencodableProduct;
        return;
    }
    if (T == choir.passes.CauseLocation) {
        if (value.truncated != expected.truncated or value.count != expected.count) return error.UnencodableProduct;
        for (value.frames[0..value.count], expected.frames[0..expected.count]) |frame, original| try compareField(frame, original, refs, depth + 1);
        return;
    }
    switch (@typeInfo(T)) {
        .int => if (value != (std.math.cast(T, expected) orelse return error.UnencodableProduct)) {
            return error.UnencodableProduct;
        },
        .float => |info| {
            const Bits = @Int(.unsigned, info.bits);
            if (@as(Bits, @bitCast(value)) != @as(Bits, @bitCast(@as(T, expected)))) {
                return error.UnencodableProduct;
            }
        },
        .bool, .@"enum" => if (value != expected) return error.UnencodableProduct,
        .optional => {
            if ((value == null) != (expected == null)) return error.UnencodableProduct;
            if (value) |present| try compareField(present, expected.?, refs, depth + 1);
        },
        .pointer, .array => {
            const items = slice(expected);
            if (value.len != items.len) return error.UnencodableProduct;
            for (value, items) |item, original| try compareField(item, original, refs, depth + 1);
        },
        .@"struct" => |info| inline for (info.field_names) |name| {
            try compareField(@field(value, name), @field(expected, name), refs, depth + 1);
        },
        .@"union" => {
            if (std.meta.activeTag(value) != std.meta.activeTag(expected)) {
                return error.UnencodableProduct;
            }
            switch (value) {
                inline else => |payload, tag| {
                    try compareField(payload, @field(expected, @tagName(tag)), refs, depth + 1);
                },
            }
        },
        .void => {},
        else => @compileError("unsupported stage record field"),
    }
}
