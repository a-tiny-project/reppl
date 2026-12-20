const std = @import("std");
const bytecode = @import("root.zig");
const Reader = bytecode.Reader;
const wire = bytecode.records;

pub const Limits = struct { bytes: u32, entities: u32, depth: u16 };
pub const Range = struct { start: u32, count: u32 };

pub const Ids = wire.Ids;

pub const Operation = struct {
    name: []const u8,
    location: u32,
    parent_block: ?u32,
    results: Range,
    operands: Ids,
    attributes: []const u8,
    attribute_count: u32,
    properties: ?u32,
    successors: Ids,
    region_count: u32,
    encoded: []const u8,
};

pub const Region = struct { operation: u32, position: u32, block_count: u32 };
pub const Block = struct { region: u32, position: u32, arguments: Range, operation_count: u32 };
pub const Value = struct {
    owner: union(enum) { operation: u32, block: u32 },
    position: u32,
    type: u32,
    location: u32,
};

pub const View = struct {
    bytes: []const u8,
    operations: []const Operation,
    regions: []const Region,
    blocks: []const Block,
    values: []const Value,
    strings: []const []const u8,
    dialects: []const bytecode.DialectEntry,
    types: []const []const u8,
    attributes: []const []const u8,
    locations: []const []const u8,
    resources: []const bytecode.Resource,

    pub fn region(self: View, operation: u32, position: u32) ?u32 {
        for (self.regions, 0..) |item, ordinal| {
            if (item.operation == operation and item.position == position) return @intCast(ordinal);
        }
        return null;
    }

    pub fn block(self: View, region_ordinal: u32, position: u32) ?u32 {
        for (self.blocks, 0..) |item, ordinal| {
            if (item.region == region_ordinal and item.position == position) {
                return @intCast(ordinal);
            }
        }
        return null;
    }

    pub fn successor(self: View, operation: u32, position: u32) ?u32 {
        if (operation >= self.operations.len) return null;
        const op = self.operations[operation];
        const parent = op.parent_block orelse return null;
        const local = op.successors.at(position) orelse return null;
        return self.block(self.blocks[parent].region, local);
    }
};

pub const Index = opaque {
    pub fn create(allocator: std.mem.Allocator, bytes: []const u8, limits: Limits) !*Index {
        if (bytes.len > limits.bytes) return error.ImageLimit;
        const state = try allocator.create(Data);
        state.* = .{ .allocator = allocator, .bytes = bytes, .limits = limits };
        errdefer state.destroy();
        try state.read();
        return @ptrCast(state);
    }

    pub fn destroy(self: *Index) void {
        data(self).destroy();
    }

    pub fn view(self: *const Index) View {
        const state: *const Data = @ptrCast(@alignCast(self));
        return .{
            .bytes = state.bytes,
            .operations = state.operations.items,
            .regions = state.regions.items,
            .blocks = state.blocks.items,
            .values = state.values.items,
            .strings = state.strings.items,
            .dialects = state.dialects.items,
            .types = state.types.items,
            .attributes = state.attributes.items,
            .locations = state.locations.items,
            .resources = state.resources.items,
        };
    }
};

const Data = struct {
    allocator: std.mem.Allocator,
    bytes: []const u8,
    limits: Limits,
    entities: u32 = 0,
    footprint: wire.Footprint = .{},
    declarations: wire.Declarations = .{},
    operations: std.ArrayList(Operation) = .empty,
    regions: std.ArrayList(Region) = .empty,
    blocks: std.ArrayList(Block) = .empty,
    values: std.ArrayList(Value) = .empty,
    strings: std.ArrayList([]const u8) = .empty,
    dialects: std.ArrayList(bytecode.DialectEntry) = .empty,
    types: std.ArrayList([]const u8) = .empty,
    attributes: std.ArrayList([]const u8) = .empty,
    locations: std.ArrayList([]const u8) = .empty,
    resources: std.ArrayList(bytecode.Resource) = .empty,

    fn destroy(self: *Data) void {
        inline for (.{
            "operations", "regions",    "blocks",    "values",    "strings", "dialects",
            "types",      "attributes", "locations", "resources",
        }) |field| @field(self, field).deinit(self.allocator);
        self.declarations.deinit(self.allocator);
        self.allocator.destroy(self);
    }

    fn append(self: *Data, comptime field: []const u8, value: anytype) !u32 {
        if (self.entities == self.limits.entities) return error.ImageLimit;
        const list = &@field(self, field);
        const ordinal: u32 = @intCast(list.items.len);
        try list.append(self.allocator, value);
        self.entities += 1;
        return ordinal;
    }

    fn count(self: *const Data, reader: *Reader, comptime min_bytes: usize) !u32 {
        return wire.readCount(reader, min_bytes, self.limits.entities);
    }

    fn bounds(self: *const Data) wire.Bounds {
        return .{
            .strings = self.strings.items,
            .dialects = self.dialects.items,
            .declarations = self.declarations,
            .types = self.types.items.len,
            .attributes = self.attributes.items.len,
            .locations = self.locations.items.len,
            .values = self.values.items.len,
            .sequence_limit = self.limits.entities,
        };
    }

    fn read(self: *Data) !void {
        const sections = try bytecode.inspectSections(self.bytes);
        try self.readStrings(sections.strings orelse return error.MissingStrings);
        if (sections.dialects) |bytes| try self.readDialects(bytes);
        self.declarations = try wire.Declarations.init(self.allocator, self.dialects.items);
        if (sections.types) |bytes| try self.readTable(bytes, "types", wire.minimum.typ, wire.typ);
        if (sections.attrs) |bytes| try self.readTable(
            bytes,
            "attributes",
            wire.minimum.attribute,
            wire.attribute,
        );
        try self.footprint.validate(self.declarations);
        if (sections.locs) |bytes| try self.readTable(
            bytes,
            "locations",
            wire.minimum.location,
            wire.location,
        );
        if (sections.resources) |bytes| try self.readResources(bytes);
        var reader = Reader.init(sections.module orelse return error.MissingModule);
        try self.readOperation(&reader, null, 0, 0);
        try reader.finish();
    }

    fn readStrings(self: *Data, bytes: []const u8) !void {
        var reader = Reader.init(bytes);
        const length = try self.count(&reader, wire.minimum.string);
        for (0..length) |_| _ = try self.append("strings", try reader.readBytesWithLen());
        try reader.finish();
    }

    fn readDialects(self: *Data, bytes: []const u8) !void {
        var reader = Reader.init(bytes);
        const length = try self.count(&reader, wire.minimum.dialect);
        for (0..length) |_| _ = try self.append(
            "dialects",
            try wire.dialect(
                &reader,
                self.bounds(),
            ),
        );
        try reader.finish();
    }

    fn readTable(
        self: *Data,
        bytes: []const u8,
        comptime field: []const u8,
        comptime min_bytes: usize,
        comptime parse: anytype,
    ) !void {
        var reader = Reader.init(bytes);
        const length = try self.count(&reader, min_bytes);
        for (0..length) |_| {
            const start = reader.offset;
            const record = try parse(&reader, self.bounds());
            if (comptime std.mem.eql(u8, field, "types")) self.footprint.includeType(record);
            if (comptime std.mem.eql(
                u8,
                field,
                "attributes",
            )) self.footprint.includeAttribute(record);
            _ = try self.append(field, bytes[start..reader.offset]);
        }
        try reader.finish();
    }

    fn readResources(self: *Data, bytes: []const u8) !void {
        var reader = Reader.init(bytes);
        const length = try self.count(&reader, wire.minimum.resource);
        for (0..length) |_| _ = try self.append("resources", try bytecode.readResource(&reader));
        try reader.finish();
        try bytecode.validateResourceKeys(self.allocator, self.resources.items);
    }

    fn readOperation(
        self: *Data,
        reader: *Reader,
        parent: ?u32,
        blocks: u32,
        depth: u16,
    ) anyerror!void {
        if (depth > self.limits.depth) return error.ImageLimit;
        const start = reader.offset;
        const ordinal = try self.append("operations", @as(Operation, undefined));
        var bounds_ = self.bounds();
        bounds_.blocks = blocks;
        const record = try wire.operation(reader, bounds_);
        const name = self.strings.items[record.name];
        const location = record.location;
        const types = record.results;
        const operands = record.operands;
        const attributes = record.attributes;
        const properties = record.properties;
        const successors = record.successors;
        const regions = record.regions;
        const results = try self.defineResults(types, ordinal, location);
        for (0..regions) |position| try self.readRegion(reader, ordinal, @intCast(position), depth);
        self.operations.items[ordinal] = .{
            .name = name,
            .location = location,
            .parent_block = parent,
            .results = results,
            .operands = operands,
            .attributes = attributes.bytes,
            .attribute_count = attributes.count,
            .properties = properties,
            .successors = successors,
            .region_count = regions,
            .encoded = reader.bytes[start..reader.offset],
        };
    }

    fn defineResults(self: *Data, types: Ids, operation: u32, location: u32) !Range {
        const range = Range{ .start = @intCast(self.values.items.len), .count = types.count };
        var reader = Reader.init(types.bytes);
        for (0..types.count) |position| {
            _ = try self.append("values", Value{
                .owner = .{ .operation = operation },
                .position = @intCast(position),
                .type = try reader.readULEBToU32(),
                .location = location,
            });
        }
        return range;
    }

    fn readRegion(self: *Data, reader: *Reader, operation: u32, position: u32, depth: u16) !void {
        const length = try wire.region(reader, self.bounds());
        const ordinal = try self.append("regions", Region{
            .operation = operation,
            .position = position,
            .block_count = length,
        });
        for (0..length) |index| try self.readBlock(reader, ordinal, @intCast(index), length, depth);
    }

    fn readBlock(
        self: *Data,
        reader: *Reader,
        region: u32,
        position: u32,
        blocks: u32,
        depth: u16,
    ) !void {
        const ordinal = try self.append("blocks", @as(Block, undefined));
        const record = try wire.block(reader, self.bounds());
        const length = record.arguments.count;
        const range = Range{ .start = @intCast(self.values.items.len), .count = length };
        var arguments = Reader.init(record.arguments.bytes);
        for (0..length) |index| {
            _ = try self.append("values", Value{
                .owner = .{ .block = ordinal },
                .position = @intCast(index),
                .type = try arguments.readULEBToU32(),
                .location = try arguments.readULEBToU32(),
            });
        }
        const operations = record.operations;
        self.blocks.items[ordinal] = .{
            .region = region,
            .position = position,
            .arguments = range,
            .operation_count = operations,
        };
        if (operations > 0 and depth == std.math.maxInt(u16)) return error.ImageLimit;
        for (0..operations) |_| try self.readOperation(reader, ordinal, blocks, depth + 1);
    }
};

fn data(index: *Index) *Data {
    return @ptrCast(@alignCast(index));
}

fn testBytes(allocator: std.mem.Allocator, operand_count: usize) ![]u8 {
    const ir = @import("core");
    var context = try ir.Context.init(allocator, ir.Context.Limits.testing);
    defer context.deinit(allocator);
    try context.allowUnregistered();
    try @import("dialects").registerChoirDialect(&context);
    try @import("dialects_fixture").registerTestDialect(&context);
    var state = ir.Operation.State.init("test.function", .getFile("test", 1, 1));
    state.addRegion();
    const root = try context.createOperation(state);
    const block = try root.getRegion(0).?.addBlock();
    const typ = try context.getDialectTypeFromNameWithKey("test.word", "32");
    const argument = try block.addArgument(typ, .getFile("argument", 2, 3));
    var child_state = ir.Operation.State.init("test.add", .getFile("operation", 4, 5));
    const operands = try allocator.alloc(*ir.Value, operand_count);
    defer allocator.free(operands);
    @memset(operands, argument);
    child_state.addOperands(operands);
    child_state.addTypes(&.{typ});
    child_state.addAttributes(&.{.{ .name = "answer", .value = try context.getI64Attr(42) }});
    const child = try context.createOperation(child_state);
    try block.addOperation(child);
    const resources = [_]bytecode.Resource{.{
        .namespace = "test",
        .name = "data",
        .schema = .{ .name = "fixture.bytes", .version = 1 },
        .data = "resource",
    }};
    return bytecode.encodeModuleWithResources(allocator, root, &resources);
}

const test_limits = Limits{ .bytes = 65536, .entities = 1024, .depth = 32 };

fn allocationScenario(allocator: std.mem.Allocator, bytes: []const u8) !void {
    const index = try Index.create(allocator, bytes, test_limits);
    defer index.destroy();
    try std.testing.expectEqual(2, index.view().operations.len);
}
