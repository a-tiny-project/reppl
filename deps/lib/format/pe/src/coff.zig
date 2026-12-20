const std = @import("std");
const image = @import("image.zig");
const model = @import("model.zig");
const raw = @import("raw.zig");

const Error = model.Error;
const Header = model.Header;
const Section = model.Section;

pub const header_bytes: usize = image.header_bytes;
pub const section_header_bytes: usize = image.section_header_bytes;
pub const symbol_bytes: usize = image.symbol_bytes;
pub const relocation_bytes: usize = 10;

pub const Symbol = struct {
    index: u32,
    raw_name: *const [8]u8,
    value: u32,
    section_number: i16,
    kind: u16,
    storage_class: u8,
    aux_count: u8,

    pub fn name(self: Symbol, strings: []const u8) Error![]const u8 {
        if (raw.read32(self.raw_name, 0) == 0) {
            const offset = raw.read32(self.raw_name, 4);
            return stringAt(strings, offset);
        }
        const end = std.mem.indexOfScalar(u8, self.raw_name, 0) orelse self.raw_name.len;
        return self.raw_name[0..end];
    }
};

pub const ObjectRelocation = struct {
    virtual_address: u32,
    symbol_table_index: u32,
    kind: u16,
};

pub const Object = struct {
    bytes: []const u8,
    header: Header,
    strings: []const u8,

    pub fn parse(bytes: []const u8) Error!Object {
        if (bytes.len < header_bytes) return error.Truncated;
        const header = image.readHeader(bytes, 0);
        if (header.size_of_optional_header != 0) return error.BadOptionalHeader;
        const table_bytes = @as(u64, header.number_of_sections) * section_header_bytes;
        if (!raw.within(bytes, header_bytes, table_bytes)) return error.Truncated;
        const strings = try parseStringTable(bytes, header);
        return .{
            .bytes = bytes,
            .header = header,
            .strings = strings,
        };
    }

    pub fn sectionTable(self: *const Object) usize {
        _ = self;
        return header_bytes;
    }

    pub fn section(self: *const Object, index: u16) Section {
        std.debug.assert(index < self.header.number_of_sections);
        const entry = header_bytes + @as(usize, index) * section_header_bytes;
        return image.readSection(self.bytes, entry, index, self.strings);
    }

    pub fn sectionNameStrict(self: *const Object, index: u16) Error![]const u8 {
        std.debug.assert(index < self.header.number_of_sections);
        const entry = header_bytes + @as(usize, index) * section_header_bytes;
        const field = self.bytes[entry..][0..8];
        const short = field[0 .. std.mem.indexOfScalar(u8, field, 0) orelse field.len];
        if (short.len == 0 or short[0] != '/') return short;
        if (short.len == 1) return error.BadSection;
        const offset = std.fmt.parseInt(u32, short[1..], 10) catch return error.BadSection;
        return stringAt(self.strings, offset);
    }

    pub fn sections(self: *const Object) ObjectSections {
        return .{ .object = self.* };
    }

    pub fn sectionBytes(self: *const Object, of: Section) Error![]const u8 {
        if (of.size_of_raw_data == 0 or of.pointer_to_raw_data == 0) return &.{};
        if (!raw.within(self.bytes, of.pointer_to_raw_data, of.size_of_raw_data)) {
            return error.BadSection;
        }
        return self.bytes[of.pointer_to_raw_data..][0..of.size_of_raw_data];
    }

    pub fn relocations(self: *const Object, of: Section) Error!ObjectRelocations {
        if (of.number_of_relocations == 0) return .{ .bytes = &.{} };
        const total = @as(u64, of.number_of_relocations) * relocation_bytes;
        if (!raw.within(self.bytes, of.pointer_to_relocations, total)) return error.BadRelocation;
        return .{
            .bytes = self.bytes[of.pointer_to_relocations..][0..@intCast(total)],
        };
    }

    pub fn symbolBytes(self: *const Object) Error![]const u8 {
        if (self.header.number_of_symbols == 0) return &.{};
        if (self.header.pointer_to_symbol_table == 0) return error.BadLayout;
        const total = std.math.mul(u64, self.header.number_of_symbols, symbol_bytes) catch {
            return error.BadLayout;
        };
        if (!raw.within(self.bytes, self.header.pointer_to_symbol_table, total)) {
            return error.Truncated;
        }
        return self.bytes[self.header.pointer_to_symbol_table..][0..@intCast(total)];
    }

    pub fn symbols(self: *const Object) Error!Symbols {
        return .{
            .bytes = try self.symbolBytes(),
            .count = self.header.number_of_symbols,
        };
    }

    pub fn symbolAt(self: *const Object, index: u32) Error!Symbol {
        const table = try self.symbolBytes();
        if (index >= self.header.number_of_symbols) return error.BadLayout;
        return decodeSymbol(table, index);
    }

    pub fn string(self: *const Object, offset: u32) Error![]const u8 {
        return stringAt(self.strings, offset);
    }
};

pub const ObjectSections = struct {
    object: Object,
    index: u16 = 0,

    pub fn next(self: *ObjectSections) ?Section {
        if (self.index == self.object.header.number_of_sections) return null;
        defer self.index += 1;
        return self.object.section(self.index);
    }
};

pub const ObjectRelocations = struct {
    bytes: []const u8,
    index: usize = 0,

    pub fn count(self: ObjectRelocations) usize {
        return self.bytes.len / relocation_bytes;
    }

    pub fn at(self: ObjectRelocations, index: usize) ObjectRelocation {
        std.debug.assert(index < self.count());
        const offset = index * relocation_bytes;
        return .{
            .virtual_address = raw.read32(self.bytes, offset),
            .symbol_table_index = raw.read32(self.bytes, offset + 4),
            .kind = raw.read16(self.bytes, offset + 8),
        };
    }

    pub fn next(self: *ObjectRelocations) ?ObjectRelocation {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};

pub const Symbols = struct {
    bytes: []const u8,
    count: u32,
    index: u32 = 0,

    pub fn next(self: *Symbols) Error!?Symbol {
        if (self.index >= self.count) return null;
        const symbol = decodeSymbol(self.bytes, self.index);
        const step = std.math.add(u64, 1, symbol.aux_count) catch return error.BadLayout;
        const next_index = std.math.add(u64, self.index, step) catch return error.BadLayout;
        if (next_index > self.count) return error.BadLayout;
        self.index = @intCast(next_index);
        return symbol;
    }
};

fn decodeSymbol(table: []const u8, index: u32) Symbol {
    const offset = @as(usize, index) * symbol_bytes;
    return .{
        .index = index,
        .raw_name = table[offset..][0..8],
        .value = raw.read32(table, offset + 8),
        .section_number = @bitCast(raw.read16(table, offset + 12)),
        .kind = raw.read16(table, offset + 14),
        .storage_class = table[offset + 16],
        .aux_count = table[offset + 17],
    };
}

fn parseStringTable(bytes: []const u8, header: Header) Error![]const u8 {
    if (header.pointer_to_symbol_table == 0) {
        if (header.number_of_symbols != 0) return error.BadLayout;
        return &.{};
    }
    const sym_total = std.math.mul(u64, header.number_of_symbols, symbol_bytes) catch {
        return error.BadLayout;
    };
    const offset = std.math.add(u64, header.pointer_to_symbol_table, sym_total) catch {
        return error.BadLayout;
    };
    if (offset > bytes.len) return error.Truncated;
    if (offset == bytes.len) return &.{};
    if (bytes.len - offset < 4) return error.Truncated;
    const size = raw.read32(bytes, offset);
    if (size < 4 or !raw.within(bytes, offset, size)) return error.BadLayout;
    return bytes[@intCast(offset)..][0..size];
}

pub fn stringAt(strings: []const u8, offset: u32) Error![]const u8 {
    if (offset < 4 or offset >= strings.len) return error.BadLayout;
    const tail = strings[offset..];
    const end = std.mem.indexOfScalar(u8, tail, 0) orelse return error.BadLayout;
    return tail[0..end];
}

pub fn sectionAlignment(flags: model.SectionFlags) u16 {
    if (flags.alignment == 0) return 1;
    const shift: u4 = flags.alignment - 1;
    return @as(u16, 1) << shift;
}
