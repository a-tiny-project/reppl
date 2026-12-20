const std = @import("std");
const format = @import("format.zig");

const Error = format.Error;
const phdr_size = format.phdr_size;
const shdr_size = format.shdr_size;
const sym_size = format.sym_size;
const rela_size = format.rela_size;
const rel_size = format.rel_size;
const Header = format.Header;
const ProgramHeader = format.ProgramHeader;
const SectionHeader = format.SectionHeader;
const SymbolRecord = format.SymbolRecord;
const Rela = format.Rela;
const Rel = format.Rel;

pub const OpenError = error{
    ArtifactCapacityExceeded,
    Truncated,
    BadMagic,
    UnsupportedClass,
    UnsupportedEndian,
    UnsupportedVersion,
    BadHeader,
    UnsupportedType,
    UnsupportedMachine,
    BadProgramTable,
    EmptyProgramTable,
    ProgramCapacityExceeded,
    BadSectionTable,
    EmptySectionTable,
    SectionCapacityExceeded,
    InvalidSectionNamesIndex,
    BadStringTable,
    OffsetOverflow,
};

pub const SectionNamesPolicy = enum(u8) {
    none,
    optional,
    required,
};

pub const OpenOptions = struct {
    artifact_bytes_max: ?usize = null,
    expected_type: ?std.elf.ET = null,
    expected_machine: ?std.elf.EM = null,
    ignore_program_table: bool = false,
    program_headers_min: u16 = 0,
    program_headers_max: ?u16 = null,
    require_exact_phentsize: bool = false,
    section_headers_min: u32 = 0,
    section_headers_max: ?u32 = null,
    require_exact_shentsize: bool = true,
    validate_table_offsets: bool = false,
    section_names: SectionNamesPolicy = .optional,
    require_nonempty_shstrtab: bool = false,
};

pub const Found = struct {
    index: u32,
    header: SectionHeader,
};

pub const ProgramIterator = struct {
    view: View,
    index: u32 = 0,

    pub fn next(self: *ProgramIterator) ?ProgramHeader {
        if (self.index >= self.view.program_count) return null;
        defer self.index += 1;
        return self.view.program(self.index);
    }
};

pub const SectionIterator = struct {
    view: View,
    index: u32 = 0,

    pub fn next(self: *SectionIterator) ?Found {
        if (self.index >= self.view.section_count) return null;
        const current = self.index;
        self.index += 1;
        return .{
            .index = current,
            .header = self.view.section(current),
        };
    }
};

pub const SymbolTable = struct {
    bytes: []const u8 = &.{},
    index: usize = 0,

    pub fn count(self: SymbolTable) usize {
        return self.bytes.len / sym_size;
    }

    pub fn hasNullEntry(self: SymbolTable) bool {
        if (self.bytes.len < sym_size) return false;
        for (self.bytes[0..sym_size]) |byte| {
            if (byte != 0) return false;
        }
        return true;
    }

    pub fn at(self: SymbolTable, index: usize) SymbolRecord {
        std.debug.assert(index < self.count());
        return format.readSymbolRecord(self.bytes[index * sym_size ..][0..sym_size]);
    }

    pub fn next(self: *SymbolTable) ?SymbolRecord {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};

pub const RelaTable = struct {
    bytes: []const u8 = &.{},
    index: usize = 0,

    pub fn count(self: RelaTable) usize {
        return self.bytes.len / rela_size;
    }

    pub fn at(self: RelaTable, index: usize) Rela {
        std.debug.assert(index < self.count());
        return format.readRela(self.bytes[index * rela_size ..][0..rela_size]);
    }

    pub fn next(self: *RelaTable) ?Rela {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};

pub const RelTable = struct {
    bytes: []const u8 = &.{},
    index: usize = 0,

    pub fn count(self: RelTable) usize {
        return self.bytes.len / rel_size;
    }

    pub fn at(self: RelTable, index: usize) Rel {
        std.debug.assert(index < self.count());
        return format.readRel(self.bytes[index * rel_size ..][0..rel_size]);
    }

    pub fn next(self: *RelTable) ?Rel {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};

pub const View = struct {
    bytes: []const u8,
    header: Header,
    program_offset: usize = 0,
    program_stride: usize = 0,
    program_count: u32 = 0,
    section_count: u32,
    shstrndx: u32,
    names: []const u8,

    pub fn parse(bytes: []const u8) Error!View {
        const header = try format.readHeader(bytes);
        const table = try format.resolveSectionTable(bytes, header.shoff, header.shnum, header.shstrndx);

        const name_table_offset = header.shoff + @as(u64, table.shstrndx) * shdr_size;
        const name_table = format.readSectionHeader(bytes, name_table_offset);
        const wire = format.WireHeader.parse(bytes) catch return error.InvalidElfHeader;
        const program_table = admitProgramTable(bytes, wire, .{}) catch |err| switch (err) {
            error.OffsetOverflow, error.Truncated => return error.InvalidRange,
            else => return error.InvalidElfHeader,
        };
        return .{
            .bytes = bytes,
            .header = header,
            .program_offset = program_table.offset,
            .program_stride = program_table.stride,
            .program_count = program_table.count,
            .section_count = table.shnum,
            .shstrndx = table.shstrndx,
            .names = try format.sectionBytes(bytes, name_table),
        };
    }

    pub fn open(bytes: []const u8, options: OpenOptions) OpenError!View {
        if (options.artifact_bytes_max) |max_bytes| {
            if (bytes.len > max_bytes) return error.ArtifactCapacityExceeded;
        }
        const wire = format.WireHeader.parse(bytes) catch |err| switch (err) {
            error.Truncated => return error.Truncated,
            error.BadMagic => return error.BadMagic,
            error.UnsupportedClass => return error.UnsupportedClass,
            error.UnsupportedEndian => return error.UnsupportedEndian,
            error.UnsupportedVersion => return error.UnsupportedVersion,
            else => return error.BadHeader,
        };
        if (options.expected_type) |expected| {
            if (wire.type != expected) return error.UnsupportedType;
        }
        if (options.expected_machine) |expected| {
            if (wire.machine != expected) return error.UnsupportedMachine;
        }
        if (!options.ignore_program_table and options.require_exact_phentsize and wire.phentsize != phdr_size) {
            return error.BadProgramTable;
        }
        if (options.require_exact_shentsize and wire.shentsize != shdr_size) {
            return error.BadSectionTable;
        }
        if (!options.ignore_program_table and wire.phnum < options.program_headers_min) {
            return error.EmptyProgramTable;
        }
        if (options.ignore_program_table and options.program_headers_min > 0) {
            return error.EmptyProgramTable;
        }
        if (!options.ignore_program_table) {
            if (options.program_headers_max) |max_programs| {
                if (wire.phnum > max_programs) return error.ProgramCapacityExceeded;
            }
        }
        if (wire.shnum < options.section_headers_min) {
            return error.EmptySectionTable;
        }
        if (options.section_headers_max) |max_sections| {
            if (wire.shnum > max_sections) return error.SectionCapacityExceeded;
        }

        const program_table = try admitProgramTable(bytes, wire, options);
        const section_count = try admitSectionTable(bytes, wire, options);

        const header = Header{
            .type = wire.type,
            .machine = wire.machine,
            .entry = wire.entry,
            .flags = wire.flags,
            .phoff = wire.phoff,
            .phnum = wire.phnum,
            .shoff = wire.shoff,
            .shnum = wire.shnum,
            .shstrndx = wire.shstrndx,
        };

        var names: []const u8 = &.{};
        const shstrndx: u32 = wire.shstrndx;
        switch (options.section_names) {
            .none => {},
            .optional => {
                if (shstrndx != 0) {
                    if (shstrndx >= section_count) return error.InvalidSectionNamesIndex;
                    const names_offset = wire.shoff + @as(u64, shstrndx) * shdr_size;
                    const names_section = format.readSectionHeader(bytes, names_offset);
                    if (names_section.section_type != std.elf.SHT_STRTAB) {
                        return error.BadStringTable;
                    }
                    if (options.require_nonempty_shstrtab and names_section.size == 0) {
                        return error.BadStringTable;
                    }
                    names = try checkedSlice(bytes, names_section.offset, names_section.size);
                }
            },
            .required => {
                if (shstrndx == 0 or shstrndx >= section_count) {
                    return error.InvalidSectionNamesIndex;
                }
                const names_offset = wire.shoff + @as(u64, shstrndx) * shdr_size;
                const names_section = format.readSectionHeader(bytes, names_offset);
                if (names_section.section_type != std.elf.SHT_STRTAB) {
                    return error.BadStringTable;
                }
                if (options.require_nonempty_shstrtab and names_section.size == 0) {
                    return error.BadStringTable;
                }
                names = try checkedSlice(bytes, names_section.offset, names_section.size);
            },
        }

        return .{
            .bytes = bytes,
            .header = header,
            .program_offset = program_table.offset,
            .program_stride = program_table.stride,
            .program_count = program_table.count,
            .section_count = section_count,
            .shstrndx = shstrndx,
            .names = names,
        };
    }

    pub fn programCount(self: View) u32 {
        return self.program_count;
    }

    pub fn program(self: View, index: u32) ProgramHeader {
        std.debug.assert(index < self.program_count);
        const offset = self.program_offset + @as(usize, index) * self.program_stride;
        return format.readProgramHeader(self.bytes, offset);
    }

    pub fn programs(self: View) ProgramIterator {
        return .{ .view = self };
    }

    pub fn programBytes(self: View, phdr: ProgramHeader) Error![]const u8 {
        try format.requireRange(self.bytes, phdr.offset, phdr.filesz);
        const start: usize = @intCast(phdr.offset);
        const size: usize = @intCast(phdr.filesz);
        return self.bytes[start..][0..size];
    }

    pub fn sectionCount(self: View) u32 {
        return self.section_count;
    }

    pub fn section(self: View, index: u32) SectionHeader {
        std.debug.assert(index < self.section_count);
        const offset = self.header.shoff + @as(u64, index) * shdr_size;
        return format.readSectionHeader(self.bytes, offset);
    }

    pub fn sections(self: View) SectionIterator {
        return .{ .view = self };
    }

    pub fn sectionName(self: View, header: SectionHeader) Error![]const u8 {
        return format.stringFromTable(self.names, header.name_offset);
    }

    pub fn find(self: View, name: []const u8) Error!?Found {
        var index: u32 = 0;
        while (index < self.section_count) : (index += 1) {
            const header = self.section(index);
            if (std.mem.eql(u8, try self.sectionName(header), name)) {
                return .{ .index = index, .header = header };
            }
        }
        return null;
    }

    pub fn sectionBytes(self: View, header: SectionHeader) Error![]const u8 {
        return format.sectionBytes(self.bytes, header);
    }

    pub fn symbols(self: View, symtab: SectionHeader) Error!SymbolTable {
        if (symtab.section_type != std.elf.SHT_SYMTAB and
            symtab.section_type != std.elf.SHT_DYNSYM)
        {
            return error.InvalidObject;
        }
        if (symtab.entry_size != sym_size) return error.InvalidObject;
        const table = try self.sectionBytes(symtab);
        if (table.len % sym_size != 0) return error.InvalidObject;
        return .{ .bytes = table };
    }

    pub fn admittedSymbols(self: View, symtab: SectionHeader) Error!SymbolTable {
        const table = try self.symbols(symtab);
        if (!table.hasNullEntry()) return error.InvalidObject;
        return table;
    }

    pub fn relas(self: View, shdr: SectionHeader) Error!RelaTable {
        if (shdr.section_type != std.elf.SHT_RELA or shdr.entry_size != rela_size) {
            return error.InvalidObject;
        }
        const table = try self.sectionBytes(shdr);
        if (table.len % rela_size != 0) return error.InvalidObject;
        return .{ .bytes = table };
    }

    pub fn rels(self: View, shdr: SectionHeader) Error!RelTable {
        if (shdr.section_type != std.elf.SHT_REL or shdr.entry_size != rel_size) {
            return error.InvalidObject;
        }
        const table = try self.sectionBytes(shdr);
        if (table.len % rel_size != 0) return error.InvalidObject;
        return .{ .bytes = table };
    }

    pub fn symbolCount(self: View, symtab: SectionHeader) Error!usize {
        return (try self.symbols(symtab)).count();
    }

    pub fn symbol(self: View, symtab: SectionHeader, index: usize) Error!SymbolRecord {
        const table = try self.symbols(symtab);
        if (index >= table.count()) return error.InvalidRange;
        return table.at(index);
    }

    pub fn string(self: View, strtab: SectionHeader, offset: u32) Error![]const u8 {
        return format.stringFromTable(try self.sectionBytes(strtab), offset);
    }
};

const ProgramTable = struct {
    offset: usize = 0,
    stride: usize = 0,
    count: u32 = 0,
};

fn admitProgramTable(bytes: []const u8, wire: format.WireHeader, options: OpenOptions) OpenError!ProgramTable {
    if (options.ignore_program_table) {
        if (options.program_headers_min > 0) return error.EmptyProgramTable;
        return .{};
    }
    var program_offset: usize = 0;
    var program_stride: usize = 0;
    const program_count: u32 = wire.phnum;
    if (options.validate_table_offsets or program_count > 0) {
        program_offset = std.math.cast(usize, wire.phoff) orelse return error.OffsetOverflow;
    }
    if (program_count > 0) {
        if (wire.phentsize < phdr_size) return error.BadProgramTable;
        const table_bytes = std.math.mul(u64, program_count, wire.phentsize) catch {
            return error.OffsetOverflow;
        };
        const end = std.math.add(u64, wire.phoff, table_bytes) catch {
            return error.OffsetOverflow;
        };
        if (end > bytes.len) return error.Truncated;
        program_stride = wire.phentsize;
    }
    return .{
        .offset = program_offset,
        .stride = program_stride,
        .count = program_count,
    };
}

fn admitSectionTable(bytes: []const u8, wire: format.WireHeader, options: OpenOptions) OpenError!u32 {
    const section_count: u32 = wire.shnum;
    if (options.validate_table_offsets or section_count > 0) {
        _ = std.math.cast(usize, wire.shoff) orelse return error.OffsetOverflow;
    }
    if (section_count > 0) {
        if (wire.shentsize != shdr_size) return error.BadSectionTable;
        const table_bytes = std.math.mul(u64, section_count, shdr_size) catch {
            return error.OffsetOverflow;
        };
        const end = std.math.add(u64, wire.shoff, table_bytes) catch {
            return error.OffsetOverflow;
        };
        if (end > bytes.len) return error.Truncated;
    }
    return section_count;
}

fn checkedSlice(bytes: []const u8, offset: u64, size: u64) OpenError![]const u8 {
    const start = std.math.cast(usize, offset) orelse return error.OffsetOverflow;
    const len = std.math.cast(usize, size) orelse return error.OffsetOverflow;
    const end = std.math.add(usize, start, len) catch return error.OffsetOverflow;
    if (end > bytes.len) return error.Truncated;
    return bytes[start..end];
}
