const std = @import("std");
const certificate = @import("certificate.zig");
const loading = @import("load.zig");
const model = @import("model.zig");
const raw = @import("raw.zig");
const relocation = @import("relocation.zig");

const Directory = model.Directory;
const Error = model.Error;
const Format = model.Format;
const Header = model.Header;
const Optional = model.Optional;
const Section = model.Section;

pub const dos_magic = "MZ";
pub const signature = "PE\x00\x00";
pub const dos_header_bytes: usize = 64;
pub const header_bytes: usize = 20;
pub const section_header_bytes: usize = 40;
pub const directory_bytes: usize = 8;
pub const symbol_bytes: usize = 18;

const new_header_field: usize = 0x3c;
const checksum_field: usize = 64;

pub const Headers = struct {
    bytes: []const u8,
    file_bytes: u64,
    header: Header,
    optional: Optional,
    optional_offset: usize,
    strings: []const u8,

    pub fn parse(bytes: []const u8, file_bytes: u64) Error!Headers {
        std.debug.assert(bytes.len <= file_bytes);
        const bounds: Bounds = .{ .bytes = bytes, .file_bytes = file_bytes };
        try bounds.check(0, dos_magic.len, error.BadDosHeader);
        if (!std.mem.eql(u8, bytes[0..dos_magic.len], dos_magic)) return error.BadDosHeader;
        try bounds.check(0, dos_header_bytes, error.Truncated);
        const new_header: u64 = raw.read32(bytes, new_header_field);
        try bounds.check(new_header, signature.len, error.BadSignature);
        if (!std.mem.eql(u8, bytes[@intCast(new_header)..][0..signature.len], signature)) return error.BadSignature;
        const header_offset = new_header + signature.len;
        try bounds.check(header_offset, header_bytes, error.Truncated);
        const header = readHeader(bytes, header_offset);
        const optional_offset = header_offset + header_bytes;
        const optional_size = header.size_of_optional_header;
        try bounds.check(optional_offset, optional_size, error.Truncated);
        const optional = try readOptional(bytes[@intCast(optional_offset)..][0..optional_size]);
        const table = optional_offset + optional_size;
        const table_size = @as(u64, header.number_of_sections) * section_header_bytes;
        try bounds.check(table, table_size, error.Truncated);
        for (0..header.number_of_sections) |index| {
            const entry = table + index * section_header_bytes;
            const size = raw.read32(bytes, entry + 16);
            const pointer = raw.read32(bytes, entry + 20);
            if (size != 0 and !bounds.inFile(pointer, size)) return error.BadSection;
        }
        return .{
            .bytes = bytes,
            .file_bytes = file_bytes,
            .header = header,
            .optional = optional,
            .optional_offset = @intCast(optional_offset),
            .strings = stringTable(bytes, header),
        };
    }

    pub fn directory(self: *const Headers, kind: Directory.Kind) Directory {
        const index = @backingInt(kind);
        if (index >= self.optional.number_of_rva_and_sizes) return .{ .address = 0, .size = 0 };
        const entry = self.optional_offset + fixedBytes(self.optional.format) + index * directory_bytes;
        return .{
            .address = raw.read32(self.bytes, entry),
            .size = raw.read32(self.bytes, entry + 4),
        };
    }

    pub fn sectionTable(self: *const Headers) usize {
        return self.optional_offset + self.header.size_of_optional_header;
    }

    pub fn section(self: *const Headers, index: u16) Section {
        std.debug.assert(index < self.header.number_of_sections);
        const entry = self.sectionTable() + @as(usize, index) * section_header_bytes;
        return readSection(self.bytes, entry, index, self.strings);
    }

    pub fn sections(self: *const Headers) Sections {
        return .{ .headers = self.* };
    }

    pub fn find(self: *const Headers, name: []const u8) ?Section {
        var iterator = self.sections();
        while (iterator.next()) |candidate| {
            if (std.mem.eql(u8, candidate.name, name)) return candidate;
        }
        return null;
    }
};

const Bounds = struct {
    bytes: []const u8,
    file_bytes: u64,

    fn inFile(self: Bounds, offset: u64, size: u64) bool {
        return offset <= self.file_bytes and size <= self.file_bytes - offset;
    }

    fn check(self: Bounds, offset: u64, size: u64, past_file: Error) Error!void {
        if (!self.inFile(offset, size)) return past_file;
        if (!raw.within(self.bytes, offset, size)) return error.HeadersTooLarge;
    }
};

pub const RvaLocation = struct {
    section: ?Section,
    offset: usize,
    bytes: []const u8,
};

pub const Image = struct {
    bytes: []const u8,
    header: Header,
    optional: Optional,
    optional_offset: usize,
    strings: []const u8,

    pub fn parse(bytes: []const u8) Error!Image {
        const found = try Headers.parse(bytes, bytes.len);
        return .{
            .bytes = bytes,
            .header = found.header,
            .optional = found.optional,
            .optional_offset = found.optional_offset,
            .strings = found.strings,
        };
    }

    pub fn headers(self: *const Image) Headers {
        return .{
            .bytes = self.bytes,
            .file_bytes = self.bytes.len,
            .header = self.header,
            .optional = self.optional,
            .optional_offset = self.optional_offset,
            .strings = self.strings,
        };
    }

    pub fn directory(self: *const Image, kind: Directory.Kind) Directory {
        return self.headers().directory(kind);
    }

    pub fn sectionTable(self: *const Image) usize {
        return self.headers().sectionTable();
    }

    pub fn section(self: *const Image, index: u16) Section {
        return self.headers().section(index);
    }

    pub fn sections(self: *const Image) Sections {
        return .{ .headers = self.headers() };
    }

    pub fn find(self: *const Image, name: []const u8) ?Section {
        return self.headers().find(name);
    }

    pub fn contents(self: *const Image, of: Section) []const u8 {
        const size = of.fileSize();
        if (size == 0) return &.{};
        return self.bytes[of.pointer_to_raw_data..][0..size];
    }

    pub fn rvaLocation(self: *const Image, address: u32, size: u32) ?RvaLocation {
        if (size == 0) return .{ .section = null, .offset = 0, .bytes = &.{} };
        const end = @as(u64, address) + size;
        if (end <= @min(self.optional.size_of_headers, self.bytes.len)) {
            return .{
                .section = null,
                .offset = address,
                .bytes = self.bytes[address..][0..size],
            };
        }
        var iterator = self.sections();
        while (iterator.next()) |candidate| {
            if (address < candidate.virtual_address) continue;
            if (end - candidate.virtual_address > candidate.fileSize()) continue;
            const offset = @as(usize, candidate.pointer_to_raw_data) + (address - candidate.virtual_address);
            return .{
                .section = candidate,
                .offset = offset,
                .bytes = self.bytes[offset..][0..size],
            };
        }
        return null;
    }

    pub fn rvaBytes(self: *const Image, address: u32, size: u32) ?[]const u8 {
        const location = self.rvaLocation(address, size) orelse return null;
        return location.bytes;
    }

    pub fn checksum(self: *const Image) u32 {
        const bytes = self.bytes;
        const field = self.optional_offset + checksum_field;
        var sum: u64 = 0;
        var index: usize = 0;
        while (index + 2 <= bytes.len) : (index += 2) {
            sum += std.mem.readInt(u16, bytes[index..][0..2], .little);
        }
        if (index < bytes.len) sum += bytes[index];
        var word = field & ~@as(usize, 1);
        while (word < field + 4) : (word += 2) {
            for (0..2) |half| {
                const at = word + half;
                if (at >= field and at < field + 4 and at < bytes.len) {
                    sum -= @as(u64, bytes[at]) << @intCast(8 * half);
                }
            }
        }
        while (sum > 0xffff) sum = (sum & 0xffff) + (sum >> 16);
        return @truncate(sum + bytes.len);
    }

    pub const relocations = relocation.relocations;
    pub const relocate = relocation.relocate;
    pub const certificates = certificate.certificates;
    pub const load = loading.load;
};

pub const Sections = struct {
    headers: Headers,
    index: u16 = 0,

    pub fn next(self: *Sections) ?Section {
        if (self.index == self.headers.header.number_of_sections) return null;
        defer self.index += 1;
        return self.headers.section(self.index);
    }
};

pub fn fixedBytes(format: Format) usize {
    return switch (format) {
        .pe32 => 96,
        .pe32_plus => 112,
    };
}

pub fn readHeader(bytes: []const u8, offset: u64) Header {
    return .{
        .machine = @fromBackingInt(raw.read16(bytes, offset)),
        .number_of_sections = raw.read16(bytes, offset + 2),
        .time_date_stamp = raw.read32(bytes, offset + 4),
        .pointer_to_symbol_table = raw.read32(bytes, offset + 8),
        .number_of_symbols = raw.read32(bytes, offset + 12),
        .size_of_optional_header = raw.read16(bytes, offset + 16),
        .characteristics = @bitCast(raw.read16(bytes, offset + 18)),
    };
}

pub fn readSection(bytes: []const u8, entry: usize, index: u16, strings: []const u8) Section {
    return .{
        .index = index,
        .name = sectionName(bytes[entry..][0..8], strings),
        .virtual_size = raw.read32(bytes, entry + 8),
        .virtual_address = raw.read32(bytes, entry + 12),
        .size_of_raw_data = raw.read32(bytes, entry + 16),
        .pointer_to_raw_data = raw.read32(bytes, entry + 20),
        .pointer_to_relocations = raw.read32(bytes, entry + 24),
        .pointer_to_linenumbers = raw.read32(bytes, entry + 28),
        .number_of_relocations = raw.read16(bytes, entry + 32),
        .number_of_linenumbers = raw.read16(bytes, entry + 34),
        .characteristics = @bitCast(raw.read32(bytes, entry + 36)),
    };
}

pub fn readOptional(bytes: []const u8) Error!Optional {
    if (bytes.len < 2) return error.BadOptionalHeader;
    const format: Format = switch (raw.read16(bytes, 0)) {
        0x10b => .pe32,
        0x20b => .pe32_plus,
        else => return error.BadOptionalHeader,
    };
    const fixed = fixedBytes(format);
    if (bytes.len < fixed) return error.BadOptionalHeader;
    const wide = format == .pe32_plus;
    const count = raw.read32(bytes, fixed - 4);
    if (@as(u64, count) * directory_bytes > bytes.len - fixed) return error.BadOptionalHeader;
    return .{
        .format = format,
        .linker_version = .{ .major = bytes[2], .minor = bytes[3] },
        .size_of_code = raw.read32(bytes, 4),
        .size_of_initialized_data = raw.read32(bytes, 8),
        .size_of_uninitialized_data = raw.read32(bytes, 12),
        .address_of_entry_point = raw.read32(bytes, 16),
        .base_of_code = raw.read32(bytes, 20),
        .base_of_data = if (wide) 0 else raw.read32(bytes, 24),
        .image_base = if (wide) raw.read64(bytes, 24) else raw.read32(bytes, 28),
        .section_alignment = raw.read32(bytes, 32),
        .file_alignment = raw.read32(bytes, 36),
        .operating_system_version = version(bytes, 40),
        .image_version = version(bytes, 44),
        .subsystem_version = version(bytes, 48),
        .win32_version_value = raw.read32(bytes, 52),
        .size_of_image = raw.read32(bytes, 56),
        .size_of_headers = raw.read32(bytes, 60),
        .checksum = raw.read32(bytes, 64),
        .subsystem = @fromBackingInt(raw.read16(bytes, 68)),
        .dll_characteristics = @bitCast(raw.read16(bytes, 70)),
        .size_of_stack_reserve = if (wide) raw.read64(bytes, 72) else raw.read32(bytes, 72),
        .size_of_stack_commit = if (wide) raw.read64(bytes, 80) else raw.read32(bytes, 76),
        .size_of_heap_reserve = if (wide) raw.read64(bytes, 88) else raw.read32(bytes, 80),
        .size_of_heap_commit = if (wide) raw.read64(bytes, 96) else raw.read32(bytes, 84),
        .loader_flags = raw.read32(bytes, fixed - 8),
        .number_of_rva_and_sizes = count,
    };
}

fn version(bytes: []const u8, offset: usize) model.Version {
    return .{ .major = raw.read16(bytes, offset), .minor = raw.read16(bytes, offset + 2) };
}

fn stringTable(bytes: []const u8, header: Header) []const u8 {
    if (header.pointer_to_symbol_table == 0) return &.{};
    const offset = @as(u64, header.pointer_to_symbol_table) +
        @as(u64, header.number_of_symbols) * symbol_bytes;
    if (!raw.within(bytes, offset, 4)) return &.{};
    const size = raw.read32(bytes, offset);
    if (size < 4 or !raw.within(bytes, offset, size)) return &.{};
    return bytes[@intCast(offset)..][0..size];
}

fn sectionName(field: *const [8]u8, strings: []const u8) []const u8 {
    const short = field[0 .. std.mem.indexOfScalar(u8, field, 0) orelse field.len];
    if (short.len < 2 or short[0] != '/' or strings.len == 0) return short;
    var offset: usize = 0;
    for (short[1..]) |digit| {
        if (digit < '0' or digit > '9') return short;
        offset = offset * 10 + (digit - '0');
    }
    if (offset < 4 or offset >= strings.len) return short;
    const rest = strings[offset..];
    const end = std.mem.indexOfScalar(u8, rest, 0) orelse return short;
    return rest[0..end];
}
