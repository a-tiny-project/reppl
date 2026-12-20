const std = @import("std");
const primitives = @import("primitives.zig");
const Reader = primitives.Reader;

pub const minimum = struct {
    pub const string = 1;
    pub const dialect = 3;
    pub const typ = 3;
    pub const attribute = 2;
    pub const location = 1;
    pub const resource = 9;
    pub const operation = 8;
    pub const region = 1;
    pub const block = 2;
    pub const argument = 2;
};

pub const Bounds = struct {
    strings: []const []const u8,
    dialects: []const primitives.DialectEntry = &.{},
    declarations: Declarations = .{},
    types: usize = 0,
    attributes: usize = 0,
    locations: usize = 0,
    values: usize = 0,
    value_base: usize = 0,
    blocks: usize = 0,
    sequence_limit: u32 = std.math.maxInt(u32),
};

pub const Ids = struct {
    bytes: []const u8,
    count: u32,

    pub fn at(self: Ids, index: u32) ?u32 {
        if (index >= self.count) return null;
        var reader = Reader.init(self.bytes);
        for (0..index) |_| _ = reader.readULEBToU32() catch return null;
        return reader.readULEBToU32() catch null;
    }
};

pub fn readCount(reader: *Reader, comptime min_bytes: usize, sequence_limit: u32) !u32 {
    const count = try reader.readCount(min_bytes);
    if (count > sequence_limit) return error.ImageLimit;
    return count;
}

pub fn reference(reader: *Reader, bound: usize) !u32 {
    const id = try reader.readULEBToU32();
    if (id >= bound) return error.InvalidTable;
    return id;
}

pub fn ids(reader: *Reader, bound: usize, bounds: Bounds) !Ids {
    const count = try readCount(reader, 1, bounds.sequence_limit);
    const start = reader.offset;
    for (0..count) |_| _ = try reference(reader, bound);
    return .{ .count = count, .bytes = reader.bytes[start..reader.offset] };
}

pub fn strings(reader: *Reader, bounds: Bounds) !Ids {
    const count = try readCount(reader, minimum.string, bounds.sequence_limit);
    const start = reader.offset;
    for (0..count) |_| _ = try reader.readBytesWithLen();
    return .{ .count = count, .bytes = reader.bytes[start..reader.offset] };
}

pub fn dialect(reader: *Reader, bounds: Bounds) !primitives.DialectEntry {
    const name = bounds.strings[try reference(reader, bounds.strings.len)];
    return .{
        .name = name,
        .version = try reader.readULEBToU32(),
        .flags = try reader.readULEBToU32(),
    };
}

pub fn validateDialectName(name: []const u8) !void {
    if (name.len == 0 or std.mem.indexOfScalar(u8, name, '.') != null)
        return error.InvalidTable;
}

pub const Declarations = struct {
    names: std.array_hash_map.String(void) = .empty,

    pub fn init(
        allocator: std.mem.Allocator,
        entries: []const primitives.DialectEntry,
    ) !Declarations {
        var self = Declarations{};
        errdefer self.deinit(allocator);
        try self.names.ensureTotalCapacity(allocator, entries.len);
        for (entries) |entry| {
            try validateDialectName(entry.name);
            const slot = self.names.getOrPutAssumeCapacity(entry.name);
            if (slot.found_existing) return error.DuplicateDialect;
            slot.value_ptr.* = {};
            if (entry.flags != 0) return error.UnsupportedDialectVersion;
        }
        return self;
    }

    pub fn deinit(self: *Declarations, allocator: std.mem.Allocator) void {
        self.names.deinit(allocator);
    }

    pub fn require(self: Declarations, namespace: []const u8) !void {
        if (!self.names.contains(namespace)) return error.UnknownDialect;
    }
};

pub const Footprint = struct {
    arith: bool = false,
    builtin: bool = false,

    pub fn includeType(self: *Footprint, record: Type) void {
        if (record == .scalar) self.arith = true;
    }

    pub fn includeAttribute(self: *Footprint, record: Attribute) void {
        if (record != .dialect) self.builtin = true;
    }

    pub fn validate(self: Footprint, declarations: Declarations) !void {
        if (self.arith) try declarations.require("arith");
        if (self.builtin) try declarations.require("builtin");
    }
};

const Named = struct { dialect: u32, name: ?u32, key: ?u32 };
pub const Type = union(enum) {
    scalar: struct { kind: primitives.BuiltinScalarKind, width: u8 },
    named: Named,
};

pub fn typ(reader: *Reader, bounds: Bounds) !Type {
    const kind = std.enums.fromInt(
        primitives.TypeKind,
        try reader.readByte(),
    ) orelse return error.UnsupportedType;
    switch (kind) {
        .builtin_scalar => {
            const scalar = std.enums.fromInt(
                primitives.BuiltinScalarKind,
                try reader.readByte(),
            ) orelse return error.UnsupportedType;
            const width = try reader.readByte();
            _ = primitives.builtinScalarName(scalar, width) orelse return error.UnsupportedType;
            return .{ .scalar = .{ .kind = scalar, .width = width } };
        },
        .dialect, .dialect_only => return .{ .named = .{
            .dialect = try reference(reader, bounds.dialects.len),
            .name = if (kind == .dialect) try reference(reader, bounds.strings.len) else null,
            .key = if (try reader.readBool()) try reference(reader, bounds.strings.len) else null,
        } },
    }
}

pub const Attribute = union(primitives.AttrKind) {
    dialect: struct { dialect: u32, name: u32, payload: []const u8 },
    integer: struct { value: i64, width: u8, signed: bool },
    float_: struct { bits: u64, width: u8 },
    bool_: bool,
    string: []const u8,
    type_list: Ids,
    string_list: Ids,
    symbol_ref: struct { root: []const u8, nested: Ids },
    array: Ids,
};

pub fn attribute(reader: *Reader, bounds: Bounds) !Attribute {
    const kind = std.enums.fromInt(
        primitives.AttrKind,
        try reader.readByte(),
    ) orelse return error.UnsupportedAttribute;
    return switch (kind) {
        .integer => .{ .integer = .{
            .value = try reader.readSLEB(),
            .width = try reader.readByte(),
            .signed = try reader.readBool(),
        } },
        .float_ => .{ .float_ = .{ .bits = try reader.readU64(), .width = try reader.readByte() } },
        .bool_ => .{ .bool_ = try reader.readBool() },
        .string => .{ .string = try reader.readBytesWithLen() },
        .symbol_ref => .{ .symbol_ref = .{
            .root = try reader.readBytesWithLen(),
            .nested = try strings(reader, bounds),
        } },
        .string_list => .{ .string_list = try strings(reader, bounds) },
        .type_list => .{ .type_list = try ids(reader, bounds.types, bounds) },
        .array => .{ .array = try ids(reader, bounds.attributes, bounds) },
        .dialect => .{ .dialect = .{
            .dialect = try reference(reader, bounds.dialects.len),
            .name = try reference(reader, bounds.strings.len),
            .payload = try reader.readBytesWithLen(),
        } },
    };
}

pub const Position = struct { byte: u64, line: u32, column: u32 };
pub const Location = union(primitives.LocationKind) {
    unknown,
    file: struct { name: u32, line: u32, column: u32 },
    name: struct { name: u32, child: ?u32 },
    fused: Ids,
    call_site: struct { callee: u32, caller: u32 },
    file_range: struct { name: u32, start: Position, end: Position },
};

pub fn location(reader: *Reader, bounds: Bounds) !Location {
    const kind = std.enums.fromInt(
        primitives.LocationKind,
        try reader.readByte(),
    ) orelse return error.UnsupportedLocation;
    return switch (kind) {
        .unknown => .unknown,
        .file => .{ .file = .{
            .name = try reference(
                reader,
                bounds.strings.len,
            ),
            .line = try reader.readULEBToU32(),
            .column = try reader.readULEBToU32(),
        } },
        .file_range => blk: {
            const name = try reference(reader, bounds.strings.len);
            const start = try position(reader);
            const end = try position(reader);
            if (start.byte > end.byte) return error.InvalidTable;
            break :blk .{ .file_range = .{ .name = name, .start = start, .end = end } };
        },
        .name => .{ .name = .{
            .name = try reference(
                reader,
                bounds.strings.len,
            ),
            .child = if (try reader.readBool()) try reference(
                reader,
                bounds.locations,
            ) else null,
        } },
        .fused => .{ .fused = try ids(reader, bounds.locations, bounds) },
        .call_site => .{ .call_site = .{
            .callee = try reference(
                reader,
                bounds.locations,
            ),
            .caller = try reference(
                reader,
                bounds.locations,
            ),
        } },
    };
}

fn position(reader: *Reader) !Position {
    return .{
        .byte = try reader.readULEB(),
        .line = try reader.readULEBToU32(),
        .column = try reader.readULEBToU32(),
    };
}

pub const Operation = struct {
    name: u32,
    location: u32,
    results: Ids,
    operands: Ids,
    attributes: Ids,
    properties: ?u32,
    successors: Ids,
    regions: u32,
};

pub fn operation(reader: *Reader, bounds: Bounds) !Operation {
    const name = try reference(reader, bounds.strings.len);
    const operation_name = bounds.strings[name];
    const dot = std.mem.indexOfScalar(u8, operation_name, '.') orelse return error.UnknownDialect;
    try bounds.declarations.require(operation_name[0..dot]);
    const loc = try reference(reader, bounds.locations);
    const results = try ids(reader, bounds.types, bounds);
    const operands = try ids(reader, bounds.values, bounds);
    var operand_reader = Reader.init(operands.bytes);
    for (0..operands.count) |_| {
        if (try operand_reader.readULEBToU32() < bounds.value_base) return error.InvalidModule;
    }
    const attrs = try namedAttributes(reader, bounds);
    const properties = if (try reader.readBool()) try reference(
        reader,
        bounds.attributes,
    ) else null;
    const successors = try ids(reader, bounds.blocks, bounds);
    const regions = try readCount(reader, minimum.region, bounds.sequence_limit);
    return .{
        .name = name,
        .location = loc,
        .results = results,
        .operands = operands,
        .attributes = attrs,
        .properties = properties,
        .successors = successors,
        .regions = regions,
    };
}

fn namedAttributes(reader: *Reader, bounds: Bounds) !Ids {
    const count = try readCount(reader, 2, bounds.sequence_limit);
    const start = reader.offset;
    var previous: ?[]const u8 = null;
    for (0..count) |_| {
        const name = bounds.strings[try reference(reader, bounds.strings.len)];
        if (previous) |prior| {
            if (!std.mem.lessThan(u8, prior, name)) return error.InvalidTable;
        }
        previous = name;
        _ = try reference(reader, bounds.attributes);
    }
    return .{ .count = count, .bytes = reader.bytes[start..reader.offset] };
}

pub fn region(reader: *Reader, bounds: Bounds) !u32 {
    return readCount(reader, minimum.block, bounds.sequence_limit);
}

pub const Block = struct { arguments: Ids, operations: u32 };

pub fn block(reader: *Reader, bounds: Bounds) !Block {
    const count = try readCount(reader, minimum.argument, bounds.sequence_limit);
    const start = reader.offset;
    for (0..count) |_| {
        _ = try reference(reader, bounds.types);
        _ = try reference(reader, bounds.locations);
    }
    const end = reader.offset;
    const operations = try readCount(reader, minimum.operation, bounds.sequence_limit);
    return .{
        .arguments = .{
            .count = count,
            .bytes = reader.bytes[start..end],
        },
        .operations = operations,
    };
}
