const std = @import("std");
const schema = @import("schema");
const ir = @import("core");
const wire = @import("records.zig");
const primitives = @import("primitives.zig");
const Reader = primitives.Reader;
const DialectEntry = primitives.DialectEntry;
const TypeKind = primitives.TypeKind;
const BuiltinScalarKind = primitives.BuiltinScalarKind;
const AttrKind = primitives.AttrKind;
const LocationKind = primitives.LocationKind;
const builtinScalarName = primitives.builtinScalarName;

const magic = "SLIRBC1\x00";
pub const format_version: u32 = 13;
pub const minimum_readable_version: u32 = format_version;
pub const maximum_readable_version: u32 = format_version;
pub const default_dialect_version = ir.dialects.DialectSpec.default_version;
pub const default_dialect_flags: u32 = 0;
const current_endianness: u8 = 1;

pub const FormatVersionStatus = enum {
    readable,
    unsupported_older,
    unsupported_newer,
};

pub const FormatCompatibility = struct {
    version: u32,
    minimum_readable: u32 = minimum_readable_version,
    maximum_readable: u32 = maximum_readable_version,
    status: FormatVersionStatus,

    pub fn readable(self: FormatCompatibility) bool {
        return self.status == .readable;
    }
};

pub const ContainerHeader = struct {
    version: u32,
    endianness: u8,
    ptr_size: u8,
    flags: u16,
    section_table_offset: u64,
    section_count: u64,
    file_hash: u64,

    pub fn compatibility(self: ContainerHeader) FormatCompatibility {
        return classifyFormatVersion(self.version);
    }
};

pub fn classifyFormatVersion(version: u32) FormatCompatibility {
    return .{
        .version = version,
        .status = if (version < minimum_readable_version)
            .unsupported_older
        else if (version > maximum_readable_version)
            .unsupported_newer
        else
            .readable,
    };
}

pub const SectionKind = enum(u32) {
    strings = 1,
    dialects = 2,
    types = 3,
    attributes = 4,
    locations = 5,
    module = 6,
    resources = 7,
};

const SectionMeta = struct {
    kind: u32,
    flags: u32,
    offset: u64,
    size: u64,
};

const SectionData = struct {
    kind: u32,
    flags: u32,
    data: []const u8,
};

pub const Resource = struct {
    namespace: []const u8,
    name: []const u8,
    schema: schema.Identity,
    required: bool = false,
    data: []const u8,

    pub fn isOpaque(self: Resource, ctx: *const ir.Context) bool {
        return ctx.resourceSchema(self.schema) == null;
    }

    pub fn eql(self: Resource, other: Resource) bool {
        return std.mem.eql(u8, self.namespace, other.namespace) and
            std.mem.eql(u8, self.name, other.name) and self.schema.eql(other.schema) and
            self.required == other.required and std.mem.eql(u8, self.data, other.data);
    }
};

pub const DecodedTables = struct {
    allocator: std.mem.Allocator,
    format: FormatCompatibility,
    strings: []const []const u8,
    dialects: []const DialectEntry,
    declarations: wire.Declarations,
    types: []const ir.Type,
    attrs: []const ir.Attribute,
    locs: []const ir.Location,
    loc_slices: std.ArrayList([]const ir.Location),

    pub fn deinit(self: *DecodedTables) void {
        for (self.loc_slices.items) |slice| {
            self.allocator.free(@constCast(slice));
        }
        self.loc_slices.deinit(self.allocator);

        self.declarations.deinit(self.allocator);
        for (self.strings) |str| {
            self.allocator.free(@constCast(str));
        }
        self.allocator.free(self.strings);
        self.allocator.free(self.dialects);
        self.allocator.free(self.types);
        self.allocator.free(self.attrs);
        self.allocator.free(self.locs);
    }
};

pub const DecodedModule = struct {
    module: *ir.Operation,
    tables: DecodedTables,
    resources: []const Resource = &.{},

    pub fn format(self: *const DecodedModule) FormatCompatibility {
        return self.tables.format;
    }

    pub fn deinit(self: *DecodedModule) void {
        freeResources(self.tables.allocator, self.resources);
        self.tables.deinit();
    }
};

pub const FlatModuleDecoder = struct {
    allocator: std.mem.Allocator,
    tables: DecodedTables,
    resources: []const Resource,
    decoder: ModuleDecoder,
    reader: Reader,
    module_name: []const u8,
    module_location: ir.Location,
    operations_remaining: usize,
    value_base: usize = 0,
    current: ?*ir.Operation = null,

    pub fn init(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        bytes: []const u8,
    ) !FlatModuleDecoder {
        return initTraced(allocator, ctx, bytes, null);
    }

    fn initTraced(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        bytes: []const u8,
        trace: ?*ConstructionTrace,
    ) !FlatModuleDecoder {
        const sections = try parseSections(bytes);
        const module_bytes = sections.module orelse return error.MissingModule;

        const resources = try decodeResourcesSection(allocator, sections.resources);
        errdefer freeResources(allocator, resources);
        try validateResources(ctx, resources);

        var tables = try decodeTablesFromSections(allocator, ctx, sections, trace);
        errdefer tables.deinit();

        var decoder = ModuleDecoder.init(allocator, ctx, &tables);
        decoder.trace = trace;
        errdefer decoder.deinit();

        var reader = Reader.init(module_bytes);
        const envelope = try decodeFlatModuleEnvelope(&decoder, &reader);
        return .{
            .allocator = allocator,
            .tables = tables,
            .resources = resources,
            .decoder = decoder,
            .reader = reader,
            .module_name = envelope.name,
            .module_location = envelope.location,
            .operations_remaining = envelope.operation_count,
        };
    }

    pub fn deinit(self: *FlatModuleDecoder) void {
        self.releaseCurrent();
        self.decoder.deinit();
        freeResources(self.allocator, self.resources);
        self.tables.deinit();
        self.* = undefined;
    }

    pub fn format(self: *const FlatModuleDecoder) FormatCompatibility {
        return self.tables.format;
    }

    pub fn name(self: *const FlatModuleDecoder) []const u8 {
        return self.module_name;
    }

    pub fn location(self: *const FlatModuleDecoder) ir.Location {
        return self.module_location;
    }

    pub fn next(self: *FlatModuleDecoder) !?*ir.Operation {
        self.releaseCurrent();
        if (self.operations_remaining == 0) {
            if (self.reader.offset != self.reader.bytes.len) {
                return error.InvalidModule;
            }
            return null;
        }
        self.decoder.value_base = self.value_base;
        const op = try decodeOperation(
            &self.decoder,
            &self.reader,
            null,
            null,
        );
        self.current = op;
        self.operations_remaining -= 1;
        return op;
    }

    fn releaseCurrent(self: *FlatModuleDecoder) void {
        const op = self.current orelse return;
        op.erase();
        self.value_base = std.math.add(
            usize,
            self.value_base,
            self.decoder.values.items.len,
        ) catch unreachable;
        self.decoder.values.clearRetainingCapacity();
        self.current = null;
    }
};

const StringTable = struct {
    allocator: std.mem.Allocator,
    items: std.ArrayList([]const u8),
    map: std.StringHashMap(u32),

    pub fn init(allocator: std.mem.Allocator) StringTable {
        return .{
            .allocator = allocator,
            .items = .empty,
            .map = std.StringHashMap(u32).init(allocator),
        };
    }

    pub fn deinit(self: *StringTable) void {
        for (self.items.items) |value| {
            self.allocator.free(@constCast(value));
        }
        self.items.deinit(self.allocator);
        self.map.deinit();
    }

    pub fn intern(self: *StringTable, value: []const u8) !u32 {
        if (self.map.get(value)) |id| return id;
        const id = std.math.cast(u32, self.items.items.len) orelse return error.TableLimit;
        try self.items.ensureUnusedCapacity(self.allocator, 1);
        try self.map.ensureUnusedCapacity(1);
        const owned = try self.allocator.dupe(u8, value);
        self.items.appendAssumeCapacity(owned);
        self.map.putAssumeCapacity(owned, id);
        return id;
    }
};

fn stringAllocationScenario(allocator: std.mem.Allocator) !void {
    var table = StringTable.init(allocator);
    defer table.deinit();
    errdefer std.debug.assert(table.items.items.len == table.map.count());
    for ([_][]const u8{ "a", "b", "c", "d", "e", "f", "g", "h", "i" }, 0..) |value, ordinal| {
        try std.testing.expectEqual(ordinal, try table.intern(value));
    }
    try std.testing.expectEqual(0, try table.intern("a"));
}

const DialectRecord = struct {
    name_id: u32,
    version: u32,
    flags: u32,
};

const DialectTable = struct {
    items: std.ArrayList(DialectRecord),
    map: std.AutoHashMap(u32, u32),

    pub fn init(allocator: std.mem.Allocator) DialectTable {
        return .{
            .items = .empty,
            .map = std.AutoHashMap(u32, u32).init(allocator),
        };
    }

    pub fn deinit(self: *DialectTable, allocator: std.mem.Allocator) void {
        self.items.deinit(allocator);
        self.map.deinit();
    }

    pub fn intern(
        self: *DialectTable,
        allocator: std.mem.Allocator,
        name_id: u32,
        version: u32,
    ) !u32 {
        if (self.map.get(name_id)) |id| {
            if (self.items.items[id].version != version) return error.ConflictingDialectVersion;
            return id;
        }
        try self.items.append(allocator, .{
            .name_id = name_id,
            .version = version,
            .flags = default_dialect_flags,
        });
        const id: u32 = @intCast(self.items.items.len - 1);
        try self.map.put(name_id, id);
        return id;
    }
};

pub const TableBuilder = struct {
    allocator: std.mem.Allocator,
    context: *ir.Context,
    strings: StringTable,
    dialects: DialectTable,
    types: std.ArrayList(ir.Type),
    attrs: std.ArrayList(ir.Attribute),
    locs: std.ArrayList(ir.Location),

    pub fn init(allocator: std.mem.Allocator, context: *ir.Context) TableBuilder {
        return .{
            .allocator = allocator,
            .context = context,
            .strings = StringTable.init(allocator),
            .dialects = DialectTable.init(allocator),
            .types = .empty,
            .attrs = .empty,
            .locs = .empty,
        };
    }

    pub fn deinit(self: *TableBuilder) void {
        self.locs.deinit(self.allocator);
        self.attrs.deinit(self.allocator);
        self.types.deinit(self.allocator);
        self.dialects.deinit(self.allocator);
        self.strings.deinit();
    }

    pub fn internString(self: *TableBuilder, value: []const u8) !u32 {
        return self.strings.intern(value);
    }

    pub fn internDialect(self: *TableBuilder, name: []const u8) !u32 {
        try wire.validateDialectName(name);
        const name_id = try self.internString(name);
        const dialect = try self.context.getOrLoadDialect(name);
        const declaration = dialect.loaded_spec orelse return error.UnknownDialect;
        return self.dialects.intern(self.allocator, name_id, declaration.version);
    }

    pub fn internType(self: *TableBuilder, typ: ir.Type) !u32 {
        if (findTypeIndex(self.types.items, typ)) |id| return id;
        const storage = typ.getDialectStorage() orelse return error.UnsupportedType;
        const dialect = dialectNamespace(storage.name);
        if (dialect.len > 0) {
            _ = try self.internDialect(dialect);
            const type_name = dialectTypeName(storage.name);
            _ = try self.internString(type_name);
        } else {
            _ = try self.internDialect(storage.name);
        }
        if (storage.param_key.len > 0) {
            _ = try self.internString(storage.param_key);
        }

        try self.types.append(self.allocator, typ);
        return @intCast(self.types.items.len - 1);
    }

    pub fn internAttribute(self: *TableBuilder, attr: ir.Attribute) !u32 {
        if (findAttrIndex(self.attrs.items, attr)) |id| return id;
        if (attr.abstract.name.len == 0) return error.UnsupportedAttribute;

        const dialect = dialectNamespace(attr.abstract.name);
        if (dialect.len > 0) {
            _ = try self.internDialect(dialect);
        }
        const attr_name = dialectTypeName(attr.abstract.name);
        _ = try self.internString(attr_name);

        const is_typed = std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.integer) or
            std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.float_) or
            std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.bool_) or
            std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.string) or
            std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.symbol_ref) or
            std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.string_list) or
            std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.type_list) or
            std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.array);
        if (!is_typed) {
            _ = attr.cast(ir.Attribute.DialectAttr) orelse return error.UnsupportedAttribute;
        }
        if (std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.type_list)) {
            const type_list_attr = attr.cast(ir.Attribute.TypeListAttr) orelse return error.UnsupportedAttribute;
            for (type_list_attr.values) |typ| {
                _ = try self.internType(typ);
            }
        }
        if (std.mem.eql(u8, attr.abstract.name, ir.builtin_attr_names.array)) {
            const array_attr = attr.cast(ir.Attribute.ArrayAttr) orelse return error.UnsupportedAttribute;
            for (array_attr.values) |child| {
                _ = try self.internAttribute(child);
            }
        }

        try self.attrs.append(self.allocator, attr);
        return @intCast(self.attrs.items.len - 1);
    }

    pub fn internLocation(self: *TableBuilder, loc: ir.Location) !u32 {
        if (findLocationIndex(self.locs.items, loc)) |id| return id;

        switch (loc) {
            .unknown => {},
            .file => |file_loc| {
                _ = try self.internString(file_loc.filename);
            },
            .file_range => |file_range| {
                _ = try self.internString(file_range.filename);
            },
            .name => |name_loc| {
                _ = try self.internString(name_loc.name);
                if (name_loc.child) |child| {
                    _ = try self.internLocation(child.*);
                }
            },
            .fused => |fused| {
                for (fused.locations) |child_loc| {
                    _ = try self.internLocation(child_loc);
                }
            },
            .call_site => |call_site| {
                _ = try self.internLocation(call_site.callee.*);
                _ = try self.internLocation(call_site.caller.*);
            },
        }

        try self.locs.append(self.allocator, loc);
        return @intCast(self.locs.items.len - 1);
    }
};

pub fn encodeTables(allocator: std.mem.Allocator, builder: *TableBuilder) ![]u8 {
    var sections: std.ArrayList(SectionData) = .empty;
    defer {
        for (sections.items) |section| {
            allocator.free(@constCast(section.data));
        }
        sections.deinit(allocator);
    }

    const strings_data = try encodeStringsSection(allocator, builder);
    try sections.append(
        allocator,
        .{
            .kind = @backingInt(SectionKind.strings),
            .flags = 0,
            .data = strings_data,
        },
    );

    const dialects_data = try encodeDialectsSection(allocator, builder);
    try sections.append(
        allocator,
        .{
            .kind = @backingInt(SectionKind.dialects),
            .flags = 0,
            .data = dialects_data,
        },
    );

    const types_data = try encodeTypesSection(allocator, builder);
    try sections.append(
        allocator,
        .{
            .kind = @backingInt(SectionKind.types),
            .flags = 0,
            .data = types_data,
        },
    );

    const attrs_data = try encodeAttributesSection(allocator, builder);
    try sections.append(
        allocator,
        .{
            .kind = @backingInt(SectionKind.attributes),
            .flags = 0,
            .data = attrs_data,
        },
    );

    const locs_data = try encodeLocationsSection(allocator, builder);
    try sections.append(
        allocator,
        .{
            .kind = @backingInt(SectionKind.locations),
            .flags = 0,
            .data = locs_data,
        },
    );

    return try writeContainer(allocator, sections.items);
}

pub fn encodeModule(allocator: std.mem.Allocator, module: *ir.Operation) ![]u8 {
    return encodeModuleWithResources(allocator, module, &.{});
}

pub fn encodeModuleWithResources(
    allocator: std.mem.Allocator,
    module: *ir.Operation,
    resources: []const Resource,
) ![]u8 {
    try validateResourceKeys(allocator, resources);
    var builder = TableBuilder.init(allocator, module.context);
    defer builder.deinit();

    _ = try builder.internLocation(ir.Location.getUnknown());
    try collectOperationTables(&builder, module);

    var sections: std.ArrayList(SectionData) = .empty;
    defer {
        for (sections.items) |section| {
            allocator.free(@constCast(section.data));
        }
        sections.deinit(allocator);
    }

    try appendOwnedSection(
        allocator,
        &sections,
        @backingInt(SectionKind.strings),
        try encodeStringsSection(allocator, &builder),
    );

    try appendOwnedSection(
        allocator,
        &sections,
        @backingInt(SectionKind.dialects),
        try encodeDialectsSection(allocator, &builder),
    );

    try appendOwnedSection(
        allocator,
        &sections,
        @backingInt(SectionKind.types),
        try encodeTypesSection(allocator, &builder),
    );

    try appendOwnedSection(
        allocator,
        &sections,
        @backingInt(SectionKind.attributes),
        try encodeAttributesSection(allocator, &builder),
    );

    try appendOwnedSection(
        allocator,
        &sections,
        @backingInt(SectionKind.locations),
        try encodeLocationsSection(allocator, &builder),
    );

    try appendOwnedSection(
        allocator,
        &sections,
        @backingInt(SectionKind.module),
        try encodeModuleSection(allocator, &builder, module),
    );

    if (resources.len != 0) {
        try appendOwnedSection(
            allocator,
            &sections,
            @backingInt(SectionKind.resources),
            try encodeResourcesSection(allocator, resources),
        );
    }

    return try writeContainer(allocator, sections.items);
}

fn appendOwnedSection(
    allocator: std.mem.Allocator,
    sections: *std.ArrayList(SectionData),
    kind: u32,
    data: []const u8,
) !void {
    errdefer allocator.free(@constCast(data));
    try sections.append(allocator, .{ .kind = kind, .flags = 0, .data = data });
}

fn decodePartialTables(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    bytes: []const u8,
) !DecodedTables {
    const sections = try parseSections(bytes);
    return decodeTablesFromSections(allocator, ctx, sections, null);
}

fn decodeTablesFromSections(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    sections: ParsedSections,
    trace: ?*ConstructionTrace,
) !DecodedTables {
    const strings_bytes = sections.strings orelse return error.MissingStrings;
    const strings = try decodeStrings(allocator, strings_bytes);
    errdefer freeStringTable(allocator, strings);

    const dialects = try decodeDialects(allocator, sections.dialects, strings);
    errdefer allocator.free(dialects);
    var declarations = try wire.Declarations.init(allocator, dialects);
    errdefer declarations.deinit(allocator);
    try validateDialects(ctx, dialects);

    try validateTableFootprint(sections, strings, dialects, declarations);

    const types = try decodeTypes(allocator, ctx, sections.types, strings, dialects, trace);
    errdefer allocator.free(types);

    const attrs = try decodeAttributes(
        allocator,
        ctx,
        sections.attrs,
        strings,
        dialects,
        types,
        trace,
    );
    errdefer allocator.free(attrs);

    var loc_slices: std.ArrayList([]const ir.Location) = .empty;
    errdefer {
        for (loc_slices.items) |slice| {
            allocator.free(@constCast(slice));
        }
        loc_slices.deinit(allocator);
    }

    const locs = try decodeLocations(allocator, sections.locs, strings, &loc_slices);
    errdefer allocator.free(locs);

    return .{
        .allocator = allocator,
        .format = sections.header.compatibility(),
        .strings = strings,
        .dialects = dialects,
        .declarations = declarations,
        .types = types,
        .attrs = attrs,
        .locs = locs,
        .loc_slices = loc_slices,
    };
}

pub fn decodeModule(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    bytes: []const u8,
) !DecodedModule {
    return decodeModuleTraced(allocator, ctx, bytes, null);
}

const ConstructionTrace = struct { types: usize = 0, attributes: usize = 0, operations: usize = 0 };

fn decodeModuleTraced(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    bytes: []const u8,
    trace: ?*ConstructionTrace,
) !DecodedModule {
    const sections = try parseSections(bytes);
    const module_bytes = sections.module orelse return error.MissingModule;

    const resources = try decodeResourcesSection(allocator, sections.resources);
    errdefer freeResources(allocator, resources);
    try validateResources(ctx, resources);

    var tables = try decodeTablesFromSections(allocator, ctx, sections, trace);
    errdefer tables.deinit();

    const module_op = try decodeModuleSection(allocator, ctx, module_bytes, &tables, trace);
    return .{
        .module = module_op,
        .tables = tables,
        .resources = resources,
    };
}

fn headerSize() u64 {
    return 8 + 4 + 1 + 1 + 2 + 8 + 8 + 8;
}

fn sectionEntrySize() u64 {
    return 4 + 4 + 8 + 8;
}

fn writeContainer(allocator: std.mem.Allocator, sections: []const SectionData) ![]u8 {
    const section_count: u64 = @intCast(sections.len);
    const table_offset = headerSize();
    const table_size = section_count * sectionEntrySize();

    var metas = try allocator.alloc(SectionMeta, sections.len);
    defer allocator.free(metas);

    var cursor = table_offset + table_size;
    for (sections, 0..) |section, idx| {
        metas[idx] = .{
            .kind = section.kind,
            .flags = section.flags,
            .offset = cursor,
            .size = @intCast(section.data.len),
        };
        cursor += @intCast(section.data.len);
    }

    var writer = BufferWriter.init(allocator);
    errdefer writer.deinit();

    try writer.writeAll(magic);
    try writer.writeU32(format_version);
    try writer.writeByte(current_endianness);
    try writer.writeByte(@intCast(@sizeOf(usize)));
    try writer.writeU16(0);
    try writer.writeU64(table_offset);
    try writer.writeU64(section_count);
    try writer.writeU64(0);

    for (metas) |meta| {
        try writer.writeU32(meta.kind);
        try writer.writeU32(meta.flags);
        try writer.writeU64(meta.offset);
        try writer.writeU64(meta.size);
    }

    for (sections) |section| {
        try writer.writeAll(section.data);
    }

    return writer.toOwnedSlice();
}

pub fn inspectHeader(bytes: []const u8) !ContainerHeader {
    var reader = Reader.init(bytes);
    return readHeader(&reader);
}

fn readHeader(reader: *Reader) !ContainerHeader {
    const got_magic = try reader.readBytes(magic.len);
    if (!std.mem.eql(u8, got_magic, magic)) return error.InvalidHeader;

    return .{
        .version = try reader.readU32(),
        .endianness = try reader.readByte(),
        .ptr_size = try reader.readByte(),
        .flags = try reader.readU16(),
        .section_table_offset = try reader.readU64(),
        .section_count = try reader.readU64(),
        .file_hash = try reader.readU64(),
    };
}

pub const ParsedSections = struct {
    header: ContainerHeader,
    strings: ?[]const u8,
    dialects: ?[]const u8,
    types: ?[]const u8,
    attrs: ?[]const u8,
    locs: ?[]const u8,
    module: ?[]const u8,
    resources: ?[]const u8,
};

pub fn parseSections(bytes: []const u8) !ParsedSections {
    var header_reader = Reader.init(bytes);
    const header = try readHeader(&header_reader);

    if (!header.compatibility().readable()) return error.UnsupportedVersion;
    if (header.endianness != current_endianness) return error.UnsupportedEndianness;

    const bytes_len_u64: u64 = @intCast(bytes.len);
    const section_table_size = std.math.mul(
        u64,
        header.section_count,
        sectionEntrySize(),
    ) catch return error.InvalidSectionTable;
    const section_table_end = std.math.add(
        u64,
        header.section_table_offset,
        section_table_size,
    ) catch return error.InvalidSectionTable;
    if (section_table_end > bytes_len_u64) return error.InvalidSectionTable;

    var sections = ParsedSections{
        .header = header,
        .strings = null,
        .dialects = null,
        .types = null,
        .attrs = null,
        .locs = null,
        .module = null,
        .resources = null,
    };

    const table_offset: usize = @intCast(header.section_table_offset);
    var table_reader = Reader.init(bytes[table_offset..]);
    var i: u64 = 0;
    while (i < header.section_count) : (i += 1) {
        const kind_raw = try table_reader.readU32();
        const flags = try table_reader.readU32();
        const offset = try table_reader.readU64();
        const size = try table_reader.readU64();
        _ = flags;

        const end_u64 = std.math.add(
            u64,
            offset,
            size,
        ) catch return error.InvalidSection;
        if (end_u64 > bytes_len_u64) return error.InvalidSection;
        const start: usize = @intCast(offset);
        const end: usize = @intCast(end_u64);
        const slice = bytes[start..end];

        switch (kind_raw) {
            @backingInt(SectionKind.strings) => {
                if (sections.strings != null) return error.DuplicateSection;
                sections.strings = slice;
            },
            @backingInt(SectionKind.dialects) => {
                if (sections.dialects != null) return error.DuplicateSection;
                sections.dialects = slice;
            },
            @backingInt(SectionKind.types) => {
                if (sections.types != null) return error.DuplicateSection;
                sections.types = slice;
            },
            @backingInt(SectionKind.attributes) => {
                if (sections.attrs != null) return error.DuplicateSection;
                sections.attrs = slice;
            },
            @backingInt(SectionKind.locations) => {
                if (sections.locs != null) return error.DuplicateSection;
                sections.locs = slice;
            },
            @backingInt(SectionKind.module) => {
                if (sections.module != null) return error.DuplicateSection;
                sections.module = slice;
            },
            @backingInt(SectionKind.resources) => {
                if (sections.resources != null) return error.DuplicateSection;
                sections.resources = slice;
            },
            else => {},
        }
    }

    return sections;
}

fn encodeStringsSection(allocator: std.mem.Allocator, builder: *TableBuilder) ![]u8 {
    var writer = BufferWriter.init(allocator);
    errdefer writer.deinit();

    try writer.writeULEB(builder.strings.items.items.len);
    for (builder.strings.items.items) |value| {
        try writer.writeBytes(value);
    }

    return writer.toOwnedSlice();
}

fn encodeDialectsSection(allocator: std.mem.Allocator, builder: *TableBuilder) ![]u8 {
    var writer = BufferWriter.init(allocator);
    errdefer writer.deinit();

    try writer.writeULEB(builder.dialects.items.items.len);
    for (builder.dialects.items.items) |dialect| {
        const name = builder.strings.items.items[dialect.name_id];
        const registered = builder.context.getDialect(name) orelse return error.UnknownDialect;
        const declaration = registered.loaded_spec orelse return error.UnknownDialect;
        if (declaration.version != dialect.version) return error.ConflictingDialectVersion;
        try writer.writeULEB(dialect.name_id);
        try writer.writeULEB(dialect.version);
        try writer.writeULEB(dialect.flags);
    }

    return writer.toOwnedSlice();
}

fn encodeTypesSection(allocator: std.mem.Allocator, builder: *TableBuilder) ![]u8 {
    var writer = BufferWriter.init(allocator);
    errdefer writer.deinit();

    try writer.writeULEB(builder.types.items.len);
    for (builder.types.items) |typ| {
        try encodeType(builder, &writer, typ);
    }

    return writer.toOwnedSlice();
}

fn encodeAttributesSection(allocator: std.mem.Allocator, builder: *TableBuilder) ![]u8 {
    var writer = BufferWriter.init(allocator);
    errdefer writer.deinit();

    try writer.writeULEB(builder.attrs.items.len);
    for (builder.attrs.items) |attr| {
        try encodeAttribute(builder, &writer, attr);
    }

    return writer.toOwnedSlice();
}

fn encodeLocationsSection(allocator: std.mem.Allocator, builder: *TableBuilder) ![]u8 {
    var writer = BufferWriter.init(allocator);
    errdefer writer.deinit();

    try writer.writeULEB(builder.locs.items.len);
    for (builder.locs.items) |loc| {
        try encodeLocation(builder, &writer, loc);
    }

    return writer.toOwnedSlice();
}

fn encodeResourcesSection(
    allocator: std.mem.Allocator,
    resources: []const Resource,
) ![]u8 {
    var writer = BufferWriter.init(allocator);
    errdefer writer.deinit();

    try writer.writeULEB(resources.len);
    for (resources) |resource| {
        try writer.writeBytes(resource.namespace);
        try writer.writeBytes(resource.name);
        try schema.validate(resource.schema);
        try writer.writeBytes(resource.schema.name);
        try writer.writeULEB(resource.schema.version);
        try writer.writeByte(if (resource.required) 1 else 0);
        try writer.writeBytes(resource.data);
    }

    return writer.toOwnedSlice();
}

pub fn readResource(reader: *Reader) !Resource {
    const namespace = try reader.readBytesWithLen();
    const name = try reader.readBytesWithLen();
    const identity = schema.Identity{
        .name = try reader.readBytesWithLen(),
        .version = try reader.readULEBToU32(),
    };
    try schema.validate(identity);
    const flags = try reader.readByte();
    if (flags & ~@as(u8, 1) != 0) return error.InvalidResourceFlags;
    return .{
        .namespace = namespace,
        .name = name,
        .schema = identity,
        .required = flags & 1 != 0,
        .data = try reader.readBytesWithLen(),
    };
}

pub fn canonicalResources(allocator: std.mem.Allocator, resources: []const Resource) ![]Resource {
    const ordered = try allocator.dupe(Resource, resources);
    errdefer allocator.free(ordered);
    std.mem.sortUnstable(Resource, ordered, {}, resourceLess);
    for (ordered, 0..) |item, index| {
        if (index > 0 and !resourceLess(
            {},
            ordered[index - 1],
            item,
        )) return error.DuplicateResourceKey;
    }
    return ordered;
}

fn resourceLess(_: void, first: Resource, second: Resource) bool {
    const namespace = std.mem.order(u8, first.namespace, second.namespace);
    if (namespace != .eq) return namespace == .lt;
    return std.mem.lessThan(u8, first.name, second.name);
}

pub fn validateResourceKeys(allocator: std.mem.Allocator, resources: []const Resource) !void {
    const ordered = try canonicalResources(allocator, resources);
    defer allocator.free(ordered);
}

fn ownResource(allocator: std.mem.Allocator, value: Resource) !Resource {
    const namespace = try allocator.dupe(u8, value.namespace);
    errdefer allocator.free(namespace);
    const name = try allocator.dupe(u8, value.name);
    errdefer allocator.free(name);
    const identity_name = try allocator.dupe(u8, value.schema.name);
    errdefer allocator.free(identity_name);
    return .{
        .namespace = namespace,
        .name = name,
        .schema = .{ .name = identity_name, .version = value.schema.version },
        .required = value.required,
        .data = try allocator.dupe(u8, value.data),
    };
}

fn decodeResourcesSection(allocator: std.mem.Allocator, bytes_opt: ?[]const u8) ![]const Resource {
    const bytes = bytes_opt orelse return &.{};
    var reader = Reader.init(bytes);
    const count = try reader.readCount(wire.minimum.resource);
    const resources = try allocator.alloc(Resource, count);
    var initialized: usize = 0;
    errdefer {
        for (resources[0..initialized]) |resource| freeResource(allocator, resource);
        allocator.free(resources);
    }
    for (resources) |*resource| {
        resource.* = try ownResource(allocator, try readResource(&reader));
        initialized += 1;
    }
    try validateResourceKeys(allocator, resources);
    try reader.finish();
    return resources;
}

fn freeResource(allocator: std.mem.Allocator, resource: Resource) void {
    allocator.free(resource.namespace);
    allocator.free(resource.name);
    allocator.free(resource.schema.name);
    allocator.free(resource.data);
}

fn freeResources(allocator: std.mem.Allocator, resources: []const Resource) void {
    for (resources) |resource| freeResource(allocator, resource);
    if (resources.len != 0) allocator.free(resources);
}

fn validateResources(ctx: *ir.Context, resources: []const Resource) !void {
    const schemas = ctx.resource_schemas;
    schemas.seal();
    for (resources) |resource| {
        if (ctx.resourceSchema(resource.schema)) |hooks| {
            try hooks.validate(resource.data);
            continue;
        }
        for (0..schemas.use().entries) |index| {
            const identity = schemas.identityAt(@fromBackingInt(@intCast(index)));
            if (std.mem.eql(u8, identity.name, resource.schema.name))
                return error.UnsupportedResourceVersion;
        }
        if (resource.required) return error.UnknownRequiredResource;
    }
}

fn decodeStrings(allocator: std.mem.Allocator, bytes: []const u8) ![]const []const u8 {
    var reader = Reader.init(bytes);
    const count = try reader.readCount(wire.minimum.string);

    const strings = try allocator.alloc([]const u8, count);
    var initialized: usize = 0;
    errdefer {
        for (strings[0..initialized]) |value| allocator.free(value);
        allocator.free(strings);
    }
    for (strings) |*slot| {
        const slice = try reader.readBytesWithLen();
        const owned = try allocator.dupe(u8, slice);
        slot.* = owned;
        initialized += 1;
    }

    try reader.finish();
    return strings;
}

fn decodeDialects(
    allocator: std.mem.Allocator,
    bytes_opt: ?[]const u8,
    strings: []const []const u8,
) ![]const DialectEntry {
    if (bytes_opt == null) return allocator.alloc(DialectEntry, 0);

    var reader = Reader.init(bytes_opt.?);
    const count = try reader.readCount(wire.minimum.dialect);
    const dialects = try allocator.alloc(DialectEntry, count);
    errdefer allocator.free(dialects);
    for (dialects) |*slot| slot.* = try wire.dialect(&reader, .{ .strings = strings });

    try reader.finish();
    return dialects;
}

fn validateDialects(ctx: *ir.Context, dialects: []const DialectEntry) !void {
    for (dialects) |entry| {
        const dialect = try ctx.getOrLoadDialect(entry.name);
        const declaration = dialect.loaded_spec orelse return error.UnknownDialect;
        if (entry.version != declaration.version)
            return error.UnsupportedDialectVersion;
    }
}

fn validateTableFootprint(
    sections: ParsedSections,
    strings: []const []const u8,
    dialects: []const DialectEntry,
    declarations: wire.Declarations,
) !void {
    var footprint = wire.Footprint{};
    var bounds = wire.Bounds{ .strings = strings, .dialects = dialects };
    if (sections.types) |bytes| {
        var reader = Reader.init(bytes);
        const count = try reader.readCount(wire.minimum.typ);
        bounds.types = count;
        for (0..count) |_| {
            footprint.includeType(try wire.typ(&reader, bounds));
        }
        try reader.finish();
    }
    if (sections.attrs) |bytes| {
        var reader = Reader.init(bytes);
        const count = try reader.readCount(wire.minimum.attribute);
        for (0..count) |index| {
            bounds.attributes = index;
            footprint.includeAttribute(try wire.attribute(&reader, bounds));
        }
        try reader.finish();
    }
    try footprint.validate(declarations);
}

fn decodeTypes(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    bytes_opt: ?[]const u8,
    strings: []const []const u8,
    dialects: []const DialectEntry,
    trace: ?*ConstructionTrace,
) ![]const ir.Type {
    if (bytes_opt == null) return allocator.alloc(ir.Type, 0);

    var reader = Reader.init(bytes_opt.?);
    const count = try reader.readCount(wire.minimum.typ);
    const types = try allocator.alloc(ir.Type, count);
    errdefer allocator.free(types);
    for (types) |*slot| {
        if (trace) |counter| counter.types += 1;
        slot.* = try decodeType(ctx, &reader, strings, dialects, types);
    }

    try reader.finish();
    return types;
}

fn decodeAttributes(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    bytes_opt: ?[]const u8,
    strings: []const []const u8,
    dialects: []const DialectEntry,
    types: []const ir.Type,
    trace: ?*ConstructionTrace,
) ![]const ir.Attribute {
    if (bytes_opt == null) return allocator.alloc(ir.Attribute, 0);

    var reader = Reader.init(bytes_opt.?);
    const count = try reader.readCount(wire.minimum.attribute);
    const attrs = try allocator.alloc(ir.Attribute, count);
    errdefer allocator.free(attrs);
    for (attrs, 0..) |*slot, index| {
        if (trace) |counter| counter.attributes += 1;
        slot.* = try decodeAttribute(
            allocator,
            ctx,
            &reader,
            strings,
            dialects,
            types,
            attrs[0..index],
        );
    }

    try reader.finish();
    return attrs;
}

fn decodeLocations(
    allocator: std.mem.Allocator,
    bytes_opt: ?[]const u8,
    strings: []const []const u8,
    loc_slices: *std.ArrayList([]const ir.Location),
) ![]const ir.Location {
    if (bytes_opt == null) return allocator.alloc(ir.Location, 0);

    var reader = Reader.init(bytes_opt.?);
    const count = try reader.readCount(wire.minimum.location);
    const locs = try allocator.alloc(ir.Location, count);
    errdefer allocator.free(locs);

    var idx: usize = 0;
    while (idx < count) : (idx += 1) {
        locs[idx] = try decodeLocation(allocator, &reader, strings, locs[0..idx], loc_slices);
    }

    try reader.finish();
    return locs;
}

fn freeStringTable(allocator: std.mem.Allocator, strings: []const []const u8) void {
    for (strings) |value| {
        allocator.free(@constCast(value));
    }
    allocator.free(strings);
}

fn decodeType(
    ctx: *ir.Context,
    reader: *Reader,
    strings: []const []const u8,
    dialects: []const DialectEntry,
    decoded: []const ir.Type,
) !ir.Type {
    _ = decoded;
    const record = try wire.typ(reader, .{ .strings = strings, .dialects = dialects });
    switch (record) {
        .scalar => |scalar| return ctx.getDialectTypeFromName(builtinScalarName(
            scalar.kind,
            scalar.width,
        ).?),
        .named => |named| {
            const dialect = dialects[named.dialect].name;
            const key = if (named.key) |id| strings[id] else "";
            if (named.name) |id| {
                const allocator = ir.context.transientAllocator(ctx);
                const full_name = try std.fmt.allocPrint(
                    allocator,
                    "{s}.{s}",
                    .{
                        dialect,
                        strings[id],
                    },
                );
                defer allocator.free(full_name);
                return ctx.getDialectTypeFromNameWithKey(full_name, key);
            }
            return ctx.getDialectTypeFromNameWithKey(dialect, key);
        },
    }
}

fn decodeAttribute(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    reader: *Reader,
    strings: []const []const u8,
    dialects: []const DialectEntry,
    types: []const ir.Type,
    decoded: []const ir.Attribute,
) !ir.Attribute {
    const record = try wire.attribute(reader, .{
        .strings = strings,
        .dialects = dialects,
        .types = types.len,
        .attributes = decoded.len,
    });
    switch (record) {
        .integer => |value| return ctx.getIntegerAttr(value.value, value.width, value.signed),
        .float_ => |value| return ctx.getFloatAttr(@bitCast(value.bits), value.width),
        .bool_ => |value| return ctx.getBoolAttr(value),
        .string => |value| return ctx.getStringAttr(value),
        .symbol_ref => |value| {
            const nested = try materializeStrings(allocator, value.nested);
            defer allocator.free(nested);
            return ctx.getSymbolRefAttr(value.root, nested);
        },
        .string_list => |list| {
            const values = try materializeStrings(allocator, list);
            defer allocator.free(values);
            return ctx.getStringListAttr(values);
        },
        .type_list => |list| {
            const values = try materializeIds(ir.Type, allocator, list, types);
            defer allocator.free(values);
            return ctx.getTypeListAttr(values);
        },
        .array => |list| {
            const values = try materializeIds(ir.Attribute, allocator, list, decoded);
            defer allocator.free(values);
            return ctx.getArrayAttr(values);
        },
        .dialect => |value| {
            const transient_allocator = ir.context.transientAllocator(ctx);
            const full_name = try std.fmt.allocPrint(
                transient_allocator,
                "{s}.{s}",
                .{
                    dialects[value.dialect].name,
                    strings[value.name],
                },
            );
            defer transient_allocator.free(full_name);
            return ctx.getDialectAttr(full_name, value.payload);
        },
    }
}

fn materializeStrings(allocator: std.mem.Allocator, list: wire.Ids) ![][]const u8 {
    const values = try allocator.alloc([]const u8, list.count);
    errdefer allocator.free(values);
    var reader = Reader.init(list.bytes);
    for (values) |*slot| slot.* = try reader.readBytesWithLen();
    return values;
}

fn materializeIds(
    comptime T: type,
    allocator: std.mem.Allocator,
    list: wire.Ids,
    table: []const T,
) ![]T {
    const values = try allocator.alloc(T, list.count);
    errdefer allocator.free(values);
    var reader = Reader.init(list.bytes);
    for (values) |*slot| slot.* = table[try reader.readULEBToU32()];
    return values;
}

fn decodeLocation(
    allocator: std.mem.Allocator,
    reader: *Reader,
    strings: []const []const u8,
    locs: []const ir.Location,
    loc_slices: *std.ArrayList([]const ir.Location),
) !ir.Location {
    const record = try wire.location(reader, .{ .strings = strings, .locations = locs.len });
    return switch (record) {
        .unknown => ir.Location.getUnknown(),
        .file => |value| ir.Location.getFile(strings[value.name], value.line, value.column),
        .file_range => |value| ir.Location.getFileRange(
            strings[value.name],
            .{
                .byte = value.start.byte,
                .line = value.start.line,
                .column = value.start.column,
            },
            .{
                .byte = value.end.byte,
                .line = value.end.line,
                .column = value.end.column,
            },
        ),
        .name => |value| ir.Location.getName(
            strings[value.name],
            if (value.child) |id| &locs[id] else null,
        ),
        .fused => |list| blk: {
            const values = try materializeIds(ir.Location, allocator, list, locs);
            errdefer allocator.free(values);
            try loc_slices.append(allocator, values);
            break :blk .{ .fused = .{ .locations = values, .metadata = null } };
        },
        .call_site => |value| .{ .call_site = .{
            .callee = &locs[value.callee],
            .caller = &locs[value.caller],
        } },
    };
}

fn encodeType(builder: *TableBuilder, writer: *BufferWriter, typ: ir.Type) !void {
    const storage = typ.getDialectStorage() orelse return error.UnsupportedType;
    if (builtinScalarFromName(storage.name)) |builtin| {
        if (storage.param_key.len > 0) return error.UnsupportedType;
        try writer.writeByte(@backingInt(TypeKind.builtin_scalar));
        try writer.writeByte(@backingInt(builtin.kind));
        try writer.writeByte(builtin.width);
        return;
    }
    const dialect = dialectNamespace(storage.name);
    if (dialect.len == 0) {
        try writer.writeByte(@backingInt(TypeKind.dialect_only));
        const dialect_id = try builder.internDialect(storage.name);
        try writer.writeULEB(dialect_id);
        if (storage.param_key.len > 0) {
            try writer.writeByte(1);
            try writer.writeULEB(try builder.internString(storage.param_key));
        } else {
            try writer.writeByte(0);
        }
        return;
    }
    try writer.writeByte(@backingInt(TypeKind.dialect));
    const dialect_id = try builder.internDialect(dialect);
    try writer.writeULEB(dialect_id);
    const type_name = dialectTypeName(storage.name);
    try writer.writeULEB(try builder.internString(type_name));
    if (storage.param_key.len > 0) {
        try writer.writeByte(1);
        try writer.writeULEB(try builder.internString(storage.param_key));
    } else {
        try writer.writeByte(0);
    }
}

fn encodeAttribute(builder: *TableBuilder, writer: *BufferWriter, attr: ir.Attribute) !void {
    if (attr.abstract.name.len == 0) return error.UnsupportedAttribute;
    const full_name = attr.abstract.name;

    if (std.mem.eql(u8, full_name, ir.builtin_attr_names.integer)) {
        const int_attr = attr.cast(ir.Attribute.IntegerAttr) orelse return error.UnsupportedAttribute;
        try writer.writeByte(@backingInt(AttrKind.integer));
        try writer.writeSLEB(int_attr.value);
        try writer.writeByte(int_attr.width);
        try writer.writeByte(if (int_attr.is_signed) 1 else 0);
        return;
    } else if (std.mem.eql(u8, full_name, ir.builtin_attr_names.float_)) {
        const float_attr = attr.cast(ir.Attribute.FloatAttr) orelse return error.UnsupportedAttribute;
        try writer.writeByte(@backingInt(AttrKind.float_));
        try writer.writeU64(@bitCast(float_attr.value));
        try writer.writeByte(float_attr.width);
        return;
    } else if (std.mem.eql(u8, full_name, ir.builtin_attr_names.bool_)) {
        const bool_attr = attr.cast(ir.Attribute.BoolAttr) orelse return error.UnsupportedAttribute;
        try writer.writeByte(@backingInt(AttrKind.bool_));
        try writer.writeByte(if (bool_attr.value) 1 else 0);
        return;
    } else if (std.mem.eql(u8, full_name, ir.builtin_attr_names.string)) {
        const str_attr = attr.cast(ir.Attribute.StringAttr) orelse return error.UnsupportedAttribute;
        try writer.writeByte(@backingInt(AttrKind.string));
        try writer.writeBytes(str_attr.value);
        return;
    } else if (std.mem.eql(u8, full_name, ir.builtin_attr_names.symbol_ref)) {
        const symbol_ref_attr = attr.cast(ir.Attribute.SymbolRefAttr) orelse return error.UnsupportedAttribute;
        try writer.writeByte(@backingInt(AttrKind.symbol_ref));
        try writer.writeBytes(symbol_ref_attr.root_reference);
        try writer.writeULEB(symbol_ref_attr.nested_references.len);
        for (symbol_ref_attr.nested_references) |nested| {
            try writer.writeBytes(nested);
        }
        return;
    } else if (std.mem.eql(u8, full_name, ir.builtin_attr_names.string_list)) {
        const str_list_attr = attr.cast(ir.Attribute.StringListAttr) orelse return error.UnsupportedAttribute;
        try writer.writeByte(@backingInt(AttrKind.string_list));
        try writer.writeULEB(str_list_attr.values.len);
        for (str_list_attr.values) |value| {
            try writer.writeBytes(value);
        }
        return;
    } else if (std.mem.eql(u8, full_name, ir.builtin_attr_names.type_list)) {
        const type_list_attr = attr.cast(ir.Attribute.TypeListAttr) orelse return error.UnsupportedAttribute;
        try writer.writeByte(@backingInt(AttrKind.type_list));
        try writer.writeULEB(type_list_attr.values.len);
        for (type_list_attr.values) |typ| {
            try writer.writeULEB(try lookupTypeId(builder, typ));
        }
        return;
    } else if (std.mem.eql(u8, full_name, ir.builtin_attr_names.array)) {
        const array_attr = attr.cast(ir.Attribute.ArrayAttr) orelse return error.UnsupportedAttribute;
        try writer.writeByte(@backingInt(AttrKind.array));
        try writer.writeULEB(array_attr.values.len);
        for (array_attr.values) |child| {
            try writer.writeULEB(try lookupAttrId(builder, child));
        }
        return;
    }

    const dialect = dialectNamespace(full_name);
    const dialect_id = if (dialect.len > 0)
        try builder.internDialect(dialect)
    else
        0;
    const attr_name = dialectTypeName(full_name);
    const attr_name_id = try builder.internString(attr_name);

    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse return error.UnsupportedAttribute;

    try writer.writeByte(@backingInt(AttrKind.dialect));
    try writer.writeULEB(dialect_id);
    try writer.writeULEB(attr_name_id);
    try writer.writeBytes(dialect_attr.payload);
}

fn encodeLocation(builder: *TableBuilder, writer: *BufferWriter, loc: ir.Location) !void {
    switch (loc) {
        .unknown => {
            try writer.writeByte(@backingInt(LocationKind.unknown));
        },
        .file => |file_loc| {
            try writer.writeByte(@backingInt(LocationKind.file));
            try writer.writeULEB(try builder.internString(file_loc.filename));
            try writer.writeULEB(file_loc.line);
            try writer.writeULEB(file_loc.column);
        },
        .file_range => |range| {
            try writer.writeByte(@backingInt(LocationKind.file_range));
            try writer.writeULEB(try builder.internString(range.filename));
            try writer.writeULEB(range.start.byte);
            try writer.writeULEB(range.start.line);
            try writer.writeULEB(range.start.column);
            try writer.writeULEB(range.end.byte);
            try writer.writeULEB(range.end.line);
            try writer.writeULEB(range.end.column);
        },
        .name => |name_loc| {
            try writer.writeByte(@backingInt(LocationKind.name));
            try writer.writeULEB(try builder.internString(name_loc.name));
            if (name_loc.child) |child| {
                try writer.writeByte(1);
                try writer.writeULEB(try builder.internLocation(child.*));
            } else {
                try writer.writeByte(0);
            }
        },
        .fused => |fused| {
            try writer.writeByte(@backingInt(LocationKind.fused));
            try writer.writeULEB(fused.locations.len);
            for (fused.locations) |child_loc| {
                try writer.writeULEB(try builder.internLocation(child_loc));
            }
        },
        .call_site => |call_site| {
            try writer.writeByte(@backingInt(LocationKind.call_site));
            try writer.writeULEB(try builder.internLocation(call_site.callee.*));
            try writer.writeULEB(try builder.internLocation(call_site.caller.*));
        },
    }
}

fn collectOperationTables(builder: *TableBuilder, op: *ir.Operation) anyerror!void {
    _ = try builder.internString(op.name.name);
    const namespace = dialectNamespace(op.name.name);
    if (namespace.len == 0) return error.UnknownDialect;
    _ = try builder.internDialect(namespace);
    _ = try builder.internLocation(op.location);

    for (op.results.items) |result| {
        _ = try builder.internType(result.type);
    }
    for (op.operands.items) |operand| {
        _ = try builder.internType(operand.value.type);
    }
    for (op.getRawDictionaryAttrs()) |attr| {
        _ = try builder.internString(attr.name);
        _ = try builder.internAttribute(attr.value);
    }
    if (try op.getPropertiesAsAttr()) |properties| {
        _ = try builder.internAttribute(properties);
    }

    for (op.regions.items) |*region| {
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            for (block.arguments.items, 0..) |arg, index| {
                _ = try builder.internType(arg.type);
                _ = try builder.internLocation(block.getArgumentLocation(index).?);
            }

            var current: ?*ir.Operation = if (block.operations.head) |any_ptr|
                @ptrCast(@alignCast(any_ptr))
            else
                null;
            while (current) |child| {
                try collectOperationTables(builder, child);
                current = child.next_op;
            }
        }
    }
}

fn lookupStringId(builder: *TableBuilder, value: []const u8) !u32 {
    return builder.strings.map.get(value) orelse error.MissingTableEntry;
}

fn lookupTypeId(builder: *TableBuilder, typ: ir.Type) !u32 {
    return findTypeIndex(builder.types.items, typ) orelse error.MissingTableEntry;
}

fn lookupAttrId(builder: *TableBuilder, attr: ir.Attribute) !u32 {
    return findAttrIndex(builder.attrs.items, attr) orelse error.MissingTableEntry;
}

fn lookupLocationId(builder: *TableBuilder, loc: ir.Location) !u32 {
    return findLocationIndex(builder.locs.items, loc) orelse error.MissingTableEntry;
}

const ModuleEncoder = struct {
    allocator: std.mem.Allocator,
    builder: *TableBuilder,
    value_ids: std.AutoHashMap(*ir.Value, u32),
    next_value_id: u32,

    pub fn init(allocator: std.mem.Allocator, builder: *TableBuilder) !ModuleEncoder {
        return .{
            .allocator = allocator,
            .builder = builder,
            .value_ids = std.AutoHashMap(*ir.Value, u32).init(allocator),
            .next_value_id = 0,
        };
    }

    pub fn deinit(self: *ModuleEncoder) void {
        self.value_ids.deinit();
    }

    pub fn defineValue(self: *ModuleEncoder, value: *ir.Value) !u32 {
        if (self.value_ids.get(value)) |id| return id;
        const id = self.next_value_id;
        self.next_value_id += 1;
        try self.value_ids.put(value, id);
        return id;
    }

    pub fn getValueId(self: *ModuleEncoder, value: *ir.Value) !u32 {
        return self.value_ids.get(value) orelse error.InvalidModule;
    }
};

fn encodeModuleSection(
    allocator: std.mem.Allocator,
    builder: *TableBuilder,
    module: *ir.Operation,
) ![]u8 {
    var encoder = try ModuleEncoder.init(allocator, builder);
    defer encoder.deinit();

    var writer = BufferWriter.init(allocator);
    errdefer writer.deinit();

    try encodeOperation(&encoder, &writer, module, null);

    return writer.toOwnedSlice();
}

fn indexRegionBlocks(
    encoder: *ModuleEncoder,
    region: *ir.Region,
    blocks: *std.ArrayList(*ir.Block),
    block_ids: *std.AutoHashMap(*ir.Block, u32),
) anyerror!void {
    var iter = region.getBlocks();
    while (iter.next()) |block| {
        const id: u32 = @intCast(blocks.items.len);
        try blocks.append(encoder.allocator, block);
        try block_ids.put(block, id);
    }
}

fn encodeBlockArguments(
    encoder: *ModuleEncoder,
    writer: *BufferWriter,
    block: *ir.Block,
) anyerror!void {
    try writer.writeULEB(block.arguments.items.len);
    for (block.arguments.items, 0..) |arg, index| {
        try writer.writeULEB(try lookupTypeId(encoder.builder, arg.type));
        try writer.writeULEB(try lookupLocationId(
            encoder.builder,
            block.getArgumentLocation(index).?,
        ));
        _ = try encoder.defineValue(arg);
    }
}

fn countBlockOps(block: *ir.Block) usize {
    var count: usize = 0;
    var current: ?*ir.Operation = if (block.operations.head) |any_ptr|
        @ptrCast(@alignCast(any_ptr))
    else
        null;
    while (current) |op| {
        count += 1;
        current = op.next_op;
    }
    return count;
}

fn encodeOperation(
    encoder: *ModuleEncoder,
    writer: *BufferWriter,
    op: *ir.Operation,
    block_ids: ?*const std.AutoHashMap(*ir.Block, u32),
) anyerror!void {
    const name_id = try lookupStringId(encoder.builder, op.name.name);
    const loc_id = try lookupLocationId(encoder.builder, op.location);

    try writer.writeULEB(name_id);
    try writer.writeULEB(loc_id);

    try writer.writeULEB(op.results.items.len);
    for (op.results.items) |result| {
        try writer.writeULEB(try lookupTypeId(encoder.builder, result.type));
    }

    try writer.writeULEB(op.operands.items.len);
    for (op.operands.items) |operand| {
        const value_id = try encoder.getValueId(operand.value);
        try writer.writeULEB(value_id);
    }

    const attrs = op.getRawDictionaryAttrs();
    try writer.writeULEB(attrs.len);
    for (attrs) |attr| {
        const attr_name_id = try lookupStringId(encoder.builder, attr.name);
        const attr_id = try lookupAttrId(encoder.builder, attr.value);
        try writer.writeULEB(attr_name_id);
        try writer.writeULEB(attr_id);
    }

    if (try op.getPropertiesAsAttr()) |properties| {
        try writer.writeByte(1);
        try writer.writeULEB(try lookupAttrId(encoder.builder, properties));
    } else {
        try writer.writeByte(0);
    }

    try writer.writeULEB(op.successors.items.len);
    if (op.successors.items.len > 0) {
        const map = block_ids orelse return error.InvalidModule;
        for (op.successors.items) |succ| {
            const block_id = map.get(succ) orelse return error.InvalidModule;
            try writer.writeULEB(block_id);
        }
    }

    try writer.writeULEB(op.regions.items.len);

    for (op.results.items) |*result| {
        _ = try encoder.defineValue(result);
    }

    for (op.regions.items) |*region| {
        var region_blocks: std.ArrayList(*ir.Block) = .empty;
        defer region_blocks.deinit(encoder.allocator);

        var region_block_ids = std.AutoHashMap(*ir.Block, u32).init(encoder.allocator);
        defer region_block_ids.deinit();

        try indexRegionBlocks(encoder, region, &region_blocks, &region_block_ids);
        try writer.writeULEB(region_blocks.items.len);

        for (region_blocks.items) |block| {
            try encodeBlockArguments(encoder, writer, block);

            const op_count = countBlockOps(block);
            try writer.writeULEB(op_count);

            var current: ?*ir.Operation = if (block.operations.head) |any_ptr|
                @ptrCast(@alignCast(any_ptr))
            else
                null;
            while (current) |child| {
                try encodeOperation(encoder, writer, child, &region_block_ids);
                current = child.next_op;
            }
        }
    }
}

const ModuleDecoder = struct {
    trace: ?*ConstructionTrace = null,
    allocator: std.mem.Allocator,
    dialects: []const DialectEntry,
    declarations: wire.Declarations,
    ctx: *ir.Context,
    strings: []const []const u8,
    types: []const ir.Type,
    attrs: []const ir.Attribute,
    locs: []const ir.Location,
    values: std.ArrayList(*ir.Value),
    value_base: usize,

    pub fn init(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        tables: *DecodedTables,
    ) ModuleDecoder {
        return .{
            .allocator = allocator,
            .dialects = tables.dialects,
            .declarations = tables.declarations,
            .ctx = ctx,
            .strings = tables.strings,
            .types = tables.types,
            .attrs = tables.attrs,
            .locs = tables.locs,
            .values = .empty,
            .value_base = 0,
        };
    }

    fn bounds(self: *const ModuleDecoder, blocks: ?[]const *ir.Block) wire.Bounds {
        return .{
            .strings = self.strings,
            .dialects = self.dialects,
            .declarations = self.declarations,
            .types = self.types.len,
            .attributes = self.attrs.len,
            .locations = self.locs.len,
            .values = self.value_base + self.values.items.len,
            .value_base = self.value_base,
            .blocks = if (blocks) |items| items.len else 0,
        };
    }

    pub fn deinit(self: *ModuleDecoder) void {
        self.values.deinit(self.allocator);
    }
};

const FlatModuleEnvelope = struct {
    name: []const u8,
    location: ir.Location,
    operation_count: usize,
};

fn decodeFlatModuleEnvelope(decoder: *ModuleDecoder, reader: *Reader) !FlatModuleEnvelope {
    const record = try wire.operation(reader, decoder.bounds(null));
    if (record.results.count != 0 or record.operands.count != 0 or record.successors.count != 0 or record.regions != 1) return error.InvalidModule;
    if (try wire.region(reader, decoder.bounds(null)) != 1) return error.InvalidModule;
    const block = try wire.block(reader, decoder.bounds(null));
    if (block.arguments.count != 0) return error.InvalidModule;
    return .{
        .name = decoder.strings[record.name],
        .location = decoder.locs[record.location],
        .operation_count = block.operations,
    };
}

fn decodeModuleSection(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    bytes: []const u8,
    tables: *DecodedTables,
    trace: ?*ConstructionTrace,
) !*ir.Operation {
    var decoder = ModuleDecoder.init(allocator, ctx, tables);
    defer decoder.deinit();
    decoder.trace = trace;

    var reader = Reader.init(bytes);
    const module_op = try decodeOperation(&decoder, &reader, null, null);
    errdefer module_op.erase();
    if (reader.offset != bytes.len) return error.InvalidModule;
    return module_op;
}

fn createRegionBlocks(
    decoder: *ModuleDecoder,
    reader: *Reader,
    region: *ir.Region,
) anyerror!std.ArrayList(*ir.Block) {
    const block_count = try wire.region(reader, decoder.bounds(null));

    var blocks: std.ArrayList(*ir.Block) = .empty;
    errdefer blocks.deinit(decoder.allocator);

    var i: usize = 0;
    while (i < block_count) : (i += 1) {
        const block = try region.addBlock();
        try blocks.append(decoder.allocator, block);
    }

    return blocks;
}

fn decodeBlockArguments(
    decoder: *ModuleDecoder,
    record: wire.Block,
    block: *ir.Block,
) anyerror!void {
    const arg_count = record.arguments.count;
    if (arg_count > 0) try block.arguments.ensureTotalCapacity(block.allocator, arg_count);
    var reader = Reader.init(record.arguments.bytes);
    for (0..arg_count) |_| {
        const typ = decoder.types[try reader.readULEBToU32()];
        const loc = decoder.locs[try reader.readULEBToU32()];
        const value = try block.addArgument(typ, loc);
        try decoder.values.append(decoder.allocator, value);
    }
}

fn decodeOperation(
    decoder: *ModuleDecoder,
    reader: *Reader,
    blocks: ?[]const *ir.Block,
    parent_block: ?*ir.Block,
) anyerror!*ir.Operation {
    const record = try wire.operation(reader, decoder.bounds(blocks));
    const name_id = record.name;
    const loc_id = record.location;

    const result_count = record.results.count;
    const result_types = try materializeIds(
        ir.Type,
        decoder.allocator,
        record.results,
        decoder.types,
    );
    defer decoder.allocator.free(result_types);
    const operand_count = record.operands.count;
    const operands = try decoder.allocator.alloc(*ir.Value, operand_count);
    defer decoder.allocator.free(operands);
    var operand_reader = Reader.init(record.operands.bytes);
    for (operands) |*slot| slot.* = decoder.values.items[(try operand_reader.readULEBToU32()) - decoder.value_base];
    const attr_count = record.attributes.count;
    const attrs = try decoder.allocator.alloc(ir.NamedAttribute, attr_count);
    defer decoder.allocator.free(attrs);
    var attr_reader = Reader.init(record.attributes.bytes);
    for (attrs) |*slot| slot.* = .{
        .name = decoder.strings[try attr_reader.readULEBToU32()],
        .value = decoder.attrs[try attr_reader.readULEBToU32()],
    };
    const properties = if (record.properties) |id| decoder.attrs[id] else null;
    const succ_count = record.successors.count;
    const successors = try materializeIds(
        *ir.Block,
        decoder.allocator,
        record.successors,
        blocks orelse &.{},
    );
    defer decoder.allocator.free(successors);
    const region_count = record.regions;

    var state = ir.Operation.State.init(decoder.strings[name_id], decoder.locs[loc_id]);
    if (operand_count > 0) state.addOperands(operands);
    if (result_count > 0) state.addTypes(result_types);
    if (attr_count > 0) state.addRawAttributes(attrs);
    if (properties) |payload| try state.setPropertiesAttr(payload);
    if (succ_count > 0) state.addSuccessors(successors);
    var region_idx: usize = 0;
    while (region_idx < region_count) : (region_idx += 1) {
        state.addRegion();
    }

    if (decoder.trace) |counter| counter.operations += 1;
    const op = try decoder.ctx.createOperation(state);
    errdefer op.erase();
    if (parent_block) |block| {
        try block.addOperation(op);
    }

    for (op.results.items) |*result| {
        try decoder.values.append(decoder.allocator, result);
    }

    region_idx = 0;
    while (region_idx < region_count) : (region_idx += 1) {
        const region = op.getRegion(region_idx) orelse return error.InvalidModule;
        var region_blocks = try createRegionBlocks(decoder, reader, region);
        defer region_blocks.deinit(decoder.allocator);

        for (region_blocks.items) |block| {
            const block_record = try wire.block(reader, decoder.bounds(region_blocks.items));
            try decodeBlockArguments(decoder, block_record, block);

            const op_count = block_record.operations;
            var op_idx: usize = 0;
            while (op_idx < op_count) : (op_idx += 1) {
                _ = try decodeOperation(decoder, reader, region_blocks.items, block);
            }
        }
    }

    return op;
}

fn builtinScalarFromName(name: []const u8) ?struct { kind: BuiltinScalarKind, width: u8 } {
    if (std.mem.eql(u8, name, "arith.index")) return .{ .kind = .index, .width = 0 };
    if (std.mem.eql(u8, name, "arith.bool")) return .{ .kind = .bool_, .width = 1 };
    if (std.mem.eql(u8, name, "arith.i8")) return .{ .kind = .integer, .width = 8 };
    if (std.mem.eql(u8, name, "arith.i16")) return .{ .kind = .integer, .width = 16 };
    if (std.mem.eql(u8, name, "arith.i32")) return .{ .kind = .integer, .width = 32 };
    if (std.mem.eql(u8, name, "arith.i64")) return .{ .kind = .integer, .width = 64 };
    if (std.mem.eql(u8, name, "arith.f16")) return .{ .kind = .float_, .width = 16 };
    if (std.mem.eql(u8, name, "arith.f32")) return .{ .kind = .float_, .width = 32 };
    if (std.mem.eql(u8, name, "arith.f64")) return .{ .kind = .float_, .width = 64 };
    return null;
}

fn findTypeIndex(list: []const ir.Type, typ: ir.Type) ?u32 {
    for (list, 0..) |item, idx| {
        if (item.eql(typ)) return @intCast(idx);
    }
    return null;
}

fn findAttrIndex(list: []const ir.Attribute, attr: ir.Attribute) ?u32 {
    for (list, 0..) |item, idx| {
        if (attrEqual(item, attr)) return @intCast(idx);
    }
    return null;
}

fn findLocationIndex(list: []const ir.Location, loc: ir.Location) ?u32 {
    for (list, 0..) |item, idx| {
        if (locationEqual(item, loc)) return @intCast(idx);
    }
    return null;
}

fn attrEqual(a: ir.Attribute, b: ir.Attribute) bool {
    return a.eql(b);
}

fn locationEqual(a: ir.Location, b: ir.Location) bool {
    if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
    switch (a) {
        .unknown => return true,
        .file => |lhs| {
            const rhs = b.file;
            return lhs.line == rhs.line and lhs.column == rhs.column and std.mem.eql(
                u8,
                lhs.filename,
                rhs.filename,
            );
        },
        .file_range => |lhs| {
            const rhs = b.file_range;
            return lhs.start.byte == rhs.start.byte and
                lhs.start.line == rhs.start.line and
                lhs.start.column == rhs.start.column and
                lhs.end.byte == rhs.end.byte and
                lhs.end.line == rhs.end.line and
                lhs.end.column == rhs.end.column and
                std.mem.eql(u8, lhs.filename, rhs.filename);
        },
        .name => |lhs| {
            const rhs = b.name;
            if (!std.mem.eql(u8, lhs.name, rhs.name)) return false;
            if (lhs.child == null and rhs.child == null) return true;
            if (lhs.child == null or rhs.child == null) return false;
            return locationEqual(lhs.child.?.*, rhs.child.?.*);
        },
        .fused => |lhs| {
            const rhs = b.fused;
            if (lhs.locations.len != rhs.locations.len) return false;
            for (lhs.locations, 0..) |loc, idx| {
                if (!locationEqual(loc, rhs.locations[idx])) return false;
            }
            return true;
        },
        .call_site => |lhs| {
            const rhs = b.call_site;
            return locationEqual(
                lhs.callee.*,
                rhs.callee.*,
            ) and locationEqual(
                lhs.caller.*,
                rhs.caller.*,
            );
        },
    }
}

fn dialectNamespace(full_name: []const u8) []const u8 {
    const op_name = ir.Operation.OperationName.init(full_name);
    return op_name.getDialectNamespace();
}

fn dialectTypeName(full_name: []const u8) []const u8 {
    if (std.mem.indexOf(u8, full_name, ".")) |idx| {
        return full_name[idx + 1 ..];
    }
    return full_name;
}

const BufferWriter = struct {
    allocator: std.mem.Allocator,
    buffer: std.ArrayList(u8),

    pub fn init(allocator: std.mem.Allocator) BufferWriter {
        return .{ .allocator = allocator, .buffer = .empty };
    }

    pub fn deinit(self: *BufferWriter) void {
        self.buffer.deinit(self.allocator);
    }

    pub fn toOwnedSlice(self: *BufferWriter) ![]u8 {
        return self.buffer.toOwnedSlice(self.allocator);
    }

    pub fn writeAll(self: *BufferWriter, bytes: []const u8) !void {
        try self.buffer.appendSlice(self.allocator, bytes);
    }

    pub fn writeByte(self: *BufferWriter, value: u8) !void {
        try self.buffer.append(self.allocator, value);
    }

    pub fn writeU16(self: *BufferWriter, value: u16) !void {
        var buf: [2]u8 = undefined;
        std.mem.writeInt(u16, &buf, value, .little);
        try self.writeAll(buf[0..]);
    }

    pub fn writeU32(self: *BufferWriter, value: u32) !void {
        var buf: [4]u8 = undefined;
        std.mem.writeInt(u32, &buf, value, .little);
        try self.writeAll(buf[0..]);
    }

    pub fn writeU64(self: *BufferWriter, value: u64) !void {
        var buf: [8]u8 = undefined;
        std.mem.writeInt(u64, &buf, value, .little);
        try self.writeAll(buf[0..]);
    }

    pub fn writeULEB(self: *BufferWriter, value: anytype) !void {
        const v64: u64 = @intCast(value);
        var v = v64;
        while (true) {
            var byte: u8 = @intCast(v & 0x7f);
            v >>= 7;
            if (v != 0) byte |= 0x80;
            try self.writeByte(byte);
            if (v == 0) break;
        }
    }

    pub fn writeSLEB(self: *BufferWriter, value: i64) !void {
        var more = true;
        var v = value;
        while (more) {
            var byte: u8 = @intCast(v & 0x7f);
            const sign_bit = (byte & 0x40) != 0;
            v >>= 7;
            if ((v == 0 and !sign_bit) or (v == -1 and sign_bit)) {
                more = false;
            } else {
                byte |= 0x80;
            }
            try self.writeByte(byte);
        }
    }

    pub fn writeBytes(self: *BufferWriter, bytes: []const u8) !void {
        try self.writeULEB(bytes.len);
        try self.writeAll(bytes);
    }
};

fn registerBytecodeDialects(ctx: *ir.Context) !void {
    try @import("dialects").registerChoirDialect(ctx);
    try @import("dialects_fixture").registerTestDialect(ctx);
}

const BytecodeProperties = struct {
    payload: ?ir.Attribute = null,

    fn from(storage: *anyopaque) *@This() {
        return @ptrCast(@alignCast(storage));
    }

    fn fromConst(storage: *const anyopaque) *const @This() {
        return @ptrCast(@alignCast(storage));
    }

    fn init(storage: *anyopaque, _: std.mem.Allocator) anyerror!void {
        from(storage).* = .{};
    }

    fn deinit(_: *anyopaque, _: std.mem.Allocator) void {}

    fn get(_: *const ir.Operation, storage: *const anyopaque, name: []const u8) ?ir.Attribute {
        const payload = fromConst(storage).payload orelse return null;
        const values = payload.cast(ir.Attribute.ArrayAttr).?.values;
        if (std.mem.eql(u8, name, "left")) return values[0];
        if (std.mem.eql(u8, name, "right")) return values[1];
        return null;
    }

    fn getProperties(_: *const ir.Operation, storage: *const anyopaque) ?ir.Attribute {
        return fromConst(storage).payload;
    }

    fn setProperties(_: *ir.Operation, storage: *anyopaque, attr: ir.Attribute) anyerror!void {
        const array = attr.cast(ir.Attribute.ArrayAttr) orelse return error.InvalidTestProperties;
        if (array.values.len != 2) return error.InvalidTestProperties;
        from(storage).payload = attr;
    }

    fn copyProperties(dest: *anyopaque, source: *const anyopaque) anyerror!void {
        from(dest).* = fromConst(source).*;
    }

    const model = ir.OperationPropertiesModel{
        .name = "test.bytecode.properties",
        .size = @sizeOf(@This()),
        .alignment = std.mem.Alignment.fromByteUnits(@alignOf(@This())),
        .init = init,
        .deinit = deinit,
        .getInherentAttr = get,
        .getPropertiesAsAttr = getProperties,
        .setPropertiesFromAttr = setProperties,
        .copyProperties = copyProperties,
    };
};

fn registerBytecodeProperties(context: *ir.Context) !void {
    try context.allowUnregistered();
    _ = try context.registerOperation("test.bytecode_properties", .{});
    try context.registerOperationInherentAttributeNames(
        "test.bytecode_properties",
        &.{ "left", "right" },
    );
    try context.registerOperationPropertiesModel(
        "test.bytecode_properties",
        BytecodeProperties.model,
    );
}

fn testTableContainer(allocator: std.mem.Allocator, replacement: ?SectionData) ![]u8 {
    var sections = [_]SectionData{
        .{
            .kind = @backingInt(SectionKind.strings),
            .flags = 0,
            .data = "\x04\x04test\x01t\x05arith\x07builtin",
        },
        .{
            .kind = @backingInt(SectionKind.dialects),
            .flags = 0,
            .data = "\x03\x00\x00\x00\x02\x00\x00\x03\x00\x00",
        },
        .{ .kind = @backingInt(SectionKind.types), .flags = 0, .data = "\x01\x01\x02\x20" },
        .{ .kind = @backingInt(SectionKind.attributes), .flags = 0, .data = "\x01\x03\x01" },
        .{ .kind = @backingInt(SectionKind.locations), .flags = 0, .data = "\x02\x00\x03\x01\x00" },
        .{ .kind = @backingInt(SectionKind.module), .flags = 0, .data = "" },
    };
    if (replacement) |value| {
        for (&sections) |*section| {
            if (section.kind == value.kind) section.* = value;
        }
    }
    return writeContainer(allocator, &sections);
}

fn testTableAllocationFailure(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    bytes: []const u8,
) !void {
    var tables = try decodePartialTables(allocator, ctx, bytes);
    defer tables.deinit();
    try std.testing.expectEqual(@as(usize, 4), tables.strings.len);
    try std.testing.expectEqual(@as(usize, 3), tables.dialects.len);
    try std.testing.expectEqual(@as(usize, 1), tables.types.len);
    try std.testing.expectEqual(@as(usize, 1), tables.attrs.len);
    try std.testing.expectEqual(@as(usize, 2), tables.locs.len);
    try std.testing.expectEqual(@as(usize, 1), tables.locs[1].fused.locations.len);
    try std.testing.expectEqual(@as(usize, 1), tables.loc_slices.items.len);
}

fn hasType(types: []const ir.Type, needle: ir.Type) bool {
    for (types) |item| {
        if (item.eql(needle)) return true;
    }
    return false;
}

fn writeTestVersion(bytes: []u8, version: u32) void {
    std.mem.writeInt(u32, bytes[magic.len..][0..4], version, .little);
}

fn hasDialect(dialects: []const DialectEntry, needle: []const u8) bool {
    for (dialects) |item| {
        if (std.mem.eql(u8, item.name, needle)) return true;
    }
    return false;
}

fn hasAttr(attrs: []const ir.Attribute, needle: ir.Attribute) bool {
    for (attrs) |item| {
        if (attrEqual(item, needle)) return true;
    }
    return false;
}

fn hasLocation(locs: []const ir.Location, needle: ir.Location) bool {
    for (locs) |item| {
        if (locationEqual(item, needle)) return true;
    }
    return false;
}

fn installFence(ctx: *ir.Context, comptime version: u32) !void {
    try ir.dialects.loadDialectSpec(ctx, .{ .name = "vendor", .version = version });
    _ = try ctx.registerOperation("vendor.fence", .{});
}

fn testDuplicateDialectAllocationFailure(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    bytes: []const u8,
) !void {
    var tables = decodePartialTables(allocator, ctx, bytes) catch |err| switch (err) {
        error.DuplicateDialect => return,
        else => return err,
    };
    defer tables.deinit();
    return error.TestUnexpectedResult;
}

const ReviewWireProbe = struct {
    fn context(allocator: std.mem.Allocator) !ir.Context {
        var ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
        errdefer ctx.deinit(allocator);
        try @import("dialects").registerChoirDialect(&ctx);
        try ir.dialects.loadDialectSpec(&ctx, .{ .name = "readerprobe", .version = 11 });
        try ctx.allowUnregistered();
        return ctx;
    }

    fn encode(allocator: std.mem.Allocator, boolean_attr: bool, scalar_result: bool) ![]u8 {
        var ctx = try context(allocator);
        defer ctx.deinit(allocator);
        var state = ir.Operation.State.init("readerprobe.node", .unknown);
        if (scalar_result) state.addTypes(&.{try ctx.getDialectTypeFromName("arith.i64")});
        const op = try ctx.createOperation(state);
        if (boolean_attr) try op.setAttr("mark", try ctx.getBoolAttr(true));
        return encodeModule(allocator, op);
    }

    fn replace(
        allocator: std.mem.Allocator,
        bytes: []const u8,
        kind: SectionKind,
        body: []const u8,
    ) ![]u8 {
        const parsed = try parseSections(bytes);
        const candidates = [_]SectionData{
            .{ .kind = @backingInt(SectionKind.strings), .flags = 0, .data = parsed.strings.? },
            .{ .kind = @backingInt(SectionKind.dialects), .flags = 0, .data = parsed.dialects.? },
            .{ .kind = @backingInt(SectionKind.types), .flags = 0, .data = parsed.types.? },
            .{ .kind = @backingInt(SectionKind.attributes), .flags = 0, .data = parsed.attrs.? },
            .{ .kind = @backingInt(SectionKind.locations), .flags = 0, .data = parsed.locs.? },
            .{ .kind = @backingInt(SectionKind.module), .flags = 0, .data = parsed.module.? },
            .{
                .kind = @backingInt(SectionKind.resources),
                .flags = 0,
                .data = parsed.resources orelse "\x00",
            },
        };
        var sections = candidates;
        for (&sections) |*section| {
            if (section.kind == @backingInt(kind)) section.data = body;
        }
        return writeContainer(allocator, &sections);
    }

    fn omitDialect(allocator: std.mem.Allocator, bytes: []const u8, omitted: []const u8) ![]u8 {
        const parsed = try parseSections(bytes);
        const strings = try decodeStrings(allocator, parsed.strings.?);
        defer freeStringTable(allocator, strings);
        const declarations = try decodeDialects(allocator, parsed.dialects, strings);
        defer allocator.free(declarations);
        var kept: usize = 0;
        for (declarations) |entry| {
            if (!std.mem.eql(u8, entry.name, omitted)) kept += 1;
        }
        try std.testing.expect(kept + 1 == declarations.len);
        var writer = BufferWriter.init(allocator);
        defer writer.deinit();
        try writer.writeULEB(kept);
        for (declarations) |entry| {
            if (std.mem.eql(u8, entry.name, omitted)) continue;
            for (strings, 0..) |name, ordinal| {
                if (std.mem.eql(u8, name, entry.name)) {
                    try writer.writeULEB(ordinal);
                    break;
                }
            }
            try writer.writeULEB(entry.version);
            try writer.writeULEB(entry.flags);
        }
        return replace(allocator, bytes, .dialects, writer.buffer.items);
    }

    fn refuses(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        bytes: []const u8,
        expected: anyerror,
    ) !void {
        var decoded = decodeModule(allocator, ctx, bytes) catch |err| {
            try std.testing.expectEqual(expected, err);
            return;
        };
        defer decoded.deinit();
        return error.ReviewWitnessAcceptedMalformedInput;
    }
};

fn reviewDeclaration(
    a: std.mem.Allocator,
    spelling: []const u8,
    duplicate: bool,
    alias: bool,
    flags: u32,
) ![]u8 {
    const original = try ReviewWireProbe.encode(a, false, true);
    defer a.free(original);
    const parsed = try parseSections(original);
    const strings = try decodeStrings(a, parsed.strings.?);
    defer freeStringTable(a, strings);
    const declarations = try decodeDialects(a, parsed.dialects, strings);
    defer a.free(declarations);
    var sw = BufferWriter.init(a);
    defer sw.deinit();
    try sw.writeULEB(strings.len + 1);
    for (strings) |value| try sw.writeBytes(value);
    try sw.writeBytes(spelling);
    const with_strings = try ReviewWireProbe.replace(a, original, .strings, sw.buffer.items);
    defer a.free(with_strings);
    var dw = BufferWriter.init(a);
    defer dw.deinit();
    try dw.writeULEB(declarations.len + @intFromBool(duplicate));
    var ordinal: usize = 0;
    for (declarations, 0..) |entry, index| {
        var id: usize = 0;
        for (strings, 0..) |value, sid| {
            if (std.mem.eql(u8, value, entry.name)) {
                id = sid;
                break;
            }
        }
        const selected = std.mem.eql(u8, entry.name, "arith");
        if (selected) ordinal = index;
        try dw.writeULEB(if (selected and !duplicate) strings.len else id);
        try dw.writeULEB(entry.version);
        try dw.writeULEB(if (selected) flags else entry.flags);
        if (selected and duplicate) {
            try dw.writeULEB(if (alias) strings.len else id);
            try dw.writeULEB(entry.version);
            try dw.writeULEB(entry.flags);
        }
    }
    const result = try ReviewWireProbe.replace(a, with_strings, .dialects, dw.buffer.items);
    if (duplicate) return result;
    defer a.free(result);
    return ReviewWireProbe.replace(
        a,
        result,
        .types,
        &.{ 1, @backingInt(TypeKind.dialect_only), @intCast(ordinal), 0 },
    );
}

fn reviewRefusesAll(
    a: std.mem.Allocator,
    ctx: *ir.Context,
    bytes: []const u8,
    expected: anyerror,
) !void {
    var trace = ConstructionTrace{};
    if (decodeModuleTraced(a, ctx, bytes, &trace)) |value| {
        var decoded = value;
        defer decoded.deinit();
        return error.ReviewWitnessAcceptedMalformedInput;
    } else |err| try std.testing.expectEqual(expected, err);
    try std.testing.expectEqualDeep(ConstructionTrace{}, trace);
    if (@import("root.zig").image.Index.create(
        a,
        bytes,
        .{ .bytes = 8192, .entities = 256, .depth = 16 },
    )) |image| {
        image.destroy();
        return error.ReviewImageAcceptedMalformedInput;
    } else |err| try std.testing.expectEqual(expected, err);
    if (FlatModuleDecoder.initTraced(a, ctx, bytes, &trace)) |value| {
        var flat = value;
        defer flat.deinit();
        return error.ReviewFlatAcceptedMalformedInput;
    } else |err| try std.testing.expectEqual(expected, err);
    try std.testing.expectEqualDeep(ConstructionTrace{}, trace);
}

const review_resource = Resource{
    .namespace = "readerprobe",
    .name = "notes",
    .schema = .{ .name = "readerprobe.notes", .version = 2 },
    .data = "retained opaque bytes",
};

fn reviewEncodeResources(allocator: std.mem.Allocator, resources: []const Resource) ![]u8 {
    var ctx = try ReviewWireProbe.context(allocator);
    defer ctx.deinit(allocator);
    const op = try ctx.createOperation(ir.Operation.State.init("readerprobe.node", .unknown));
    return encodeModuleWithResources(allocator, op, resources);
}

fn encodeModuleWithReviewDuplicates(allocator: std.mem.Allocator) ![]u8 {
    return reviewEncodeResources(allocator, &.{ review_resource, review_resource });
}
