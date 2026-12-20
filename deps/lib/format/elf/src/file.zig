const std = @import("std");
const model = @import("model.zig");

const Error = model.Error;
const Header = model.Header;
const ProgramHeader = model.ProgramHeader;
const SectionHeader = model.SectionHeader;
const SymbolRecord = model.SymbolRecord;
const Rela = model.Rela;
const Rel = model.Rel;

pub const FoundSection = struct {
    index: u32,
    header: SectionHeader,
};

pub const SectionTable = struct {
    offset: usize,
    count: u32,
    shstrndx: u32,
};

pub fn isElf(bytes: []const u8) bool {
    return bytes.len >= model.magic.len and
        std.mem.eql(u8, bytes[0..model.magic.len], &model.magic);
}

pub fn within(bytes: []const u8, offset: u64, size: u64) bool {
    if (offset > bytes.len) return false;
    return size <= bytes.len - offset;
}

pub fn stringAt(table: []const u8, offset: u32) Error![]const u8 {
    if (offset >= table.len) return error.BadStringTable;
    const start: usize = @intCast(offset);
    const tail = table[start..];
    const end = std.mem.findScalar(u8, tail, 0) orelse return error.BadStringTable;
    return tail[0..end];
}

pub fn sectionBytes(bytes: []const u8, section: SectionHeader) Error![]const u8 {
    if (section.section_type == std.elf.SHT_NOBITS) return &.{};
    if (!within(bytes, section.offset, section.size)) return error.BadSection;
    const start: usize = @intCast(section.offset);
    const size: usize = @intCast(section.size);
    return bytes[start..][0..size];
}

pub fn resolveSectionTable(
    bytes: []const u8,
    shoff: u64,
    shentsize: u16,
    raw_shnum: u16,
    raw_shstrndx: u16,
) Error!SectionTable {
    if (shoff == 0 and raw_shnum == 0) {
        return .{ .offset = 0, .count = 0, .shstrndx = 0 };
    }
    if (shoff == 0 or shentsize != model.section_header_bytes) {
        return error.BadSectionTable;
    }
    var count: u32 = raw_shnum;
    var shstrndx: u32 = raw_shstrndx;
    if (raw_shnum == 0 or raw_shstrndx == model.shn_xindex) {
        if (!within(bytes, shoff, model.section_header_bytes)) return error.BadSectionTable;
        const first = try SectionHeader.parse(bytes[@intCast(shoff)..]);
        if (raw_shnum == 0) {
            if (first.size == 0) return error.BadSectionTable;
            count = std.math.cast(u32, first.size) orelse return error.BadSectionTable;
        }
        if (raw_shstrndx == model.shn_xindex) {
            shstrndx = first.link;
        }
    }
    if (count == 0) return error.BadSectionTable;
    if (shstrndx != 0 and shstrndx >= count) return error.BadSectionTable;
    const table_bytes = std.math.mul(u64, count, model.section_header_bytes) catch {
        return error.BadSectionTable;
    };
    if (!within(bytes, shoff, table_bytes)) return error.BadSectionTable;
    return .{
        .offset = @intCast(shoff),
        .count = count,
        .shstrndx = shstrndx,
    };
}

pub fn decodeSectionHeaders(bytes: []const u8, shoff: u64, dest: []SectionHeader) Error!void {
    const byte_count = std.math.mul(u64, dest.len, model.section_header_bytes) catch {
        return error.BadSectionTable;
    };
    if (!within(bytes, shoff, byte_count)) return error.BadSectionTable;
    const start: usize = @intCast(shoff);
    if (model.native_endian == .little) {
        @memcpy(std.mem.sliceAsBytes(dest), bytes[start..][0..@intCast(byte_count)]);
        return;
    }
    for (dest, 0..) |*entry, index| {
        const at = start + index * model.section_header_bytes;
        entry.* = try SectionHeader.parse(bytes[at..]);
    }
}

pub const File = struct {
    bytes: []const u8,
    header: Header,
    program_offset: usize,
    program_stride: usize,
    program_count: u32,
    section_offset: usize,
    section_count: u32,
    shstrndx: u32,

    pub fn parse(bytes: []const u8) Error!File {
        const header = try Header.parse(bytes);

        var program_offset: usize = 0;
        var program_stride: usize = 0;
        const program_count: u32 = header.phnum;
        if (program_count > 0) {
            if (header.phentsize < model.program_header_bytes) return error.BadProgramTable;
            const table_bytes = std.math.mul(u64, program_count, header.phentsize) catch {
                return error.BadProgramTable;
            };
            if (!within(bytes, header.phoff, table_bytes)) return error.BadProgramTable;
            program_offset = @intCast(header.phoff);
            program_stride = header.phentsize;
        }

        const section_table = try resolveSectionTable(
            bytes,
            header.shoff,
            header.shentsize,
            header.shnum,
            header.shstrndx,
        );

        return .{
            .bytes = bytes,
            .header = header,
            .program_offset = program_offset,
            .program_stride = program_stride,
            .program_count = program_count,
            .section_offset = section_table.offset,
            .section_count = section_table.count,
            .shstrndx = section_table.shstrndx,
        };
    }

    pub fn program(self: File, index: u32) ProgramHeader {
        std.debug.assert(index < self.program_count);
        const at = self.program_offset + @as(usize, index) * self.program_stride;
        return ProgramHeader.parse(self.bytes[at..]) catch unreachable;
    }

    pub fn programs(self: File) ProgramHeaders {
        return .{ .file = self };
    }

    pub fn programBytes(self: File, phdr: ProgramHeader) Error![]const u8 {
        if (!within(self.bytes, phdr.offset, phdr.filesz)) return error.BadProgramTable;
        const start: usize = @intCast(phdr.offset);
        const size: usize = @intCast(phdr.filesz);
        return self.bytes[start..][0..size];
    }

    pub fn section(self: File, index: u32) SectionHeader {
        std.debug.assert(index < self.section_count);
        const at = self.section_offset + @as(usize, index) * model.section_header_bytes;
        return SectionHeader.parse(self.bytes[at..]) catch unreachable;
    }

    pub fn sections(self: File) SectionHeaders {
        return .{ .file = self };
    }

    pub fn sectionData(self: File, shdr: SectionHeader) Error![]const u8 {
        return sectionBytes(self.bytes, shdr);
    }

    pub fn sectionNames(self: File) Error![]const u8 {
        if (self.section_count == 0 or self.shstrndx == 0) return &.{};
        return self.sectionData(self.section(self.shstrndx));
    }

    pub fn sectionName(self: File, shdr: SectionHeader) Error![]const u8 {
        const names = try self.sectionNames();
        return stringAt(names, shdr.name_offset);
    }

    pub fn findSection(self: File, name: []const u8) Error!?FoundSection {
        if (self.section_count == 0) return null;
        const names = try self.sectionNames();
        var index: u32 = 0;
        while (index < self.section_count) : (index += 1) {
            const shdr = self.section(index);
            const entry_name = try stringAt(names, shdr.name_offset);
            if (std.mem.eql(u8, entry_name, name)) {
                return .{ .index = index, .header = shdr };
            }
        }
        return null;
    }

    pub fn stringTable(self: File, shdr: SectionHeader) Error![]const u8 {
        if (shdr.section_type != std.elf.SHT_STRTAB) return error.BadStringTable;
        return self.sectionData(shdr) catch error.BadStringTable;
    }

    pub fn symbols(self: File, symtab: SectionHeader) Error!Symbols {
        if (symtab.entry_size != model.symbol_bytes) return error.BadSymbolTable;
        const table = self.sectionData(symtab) catch return error.BadSymbolTable;
        if (table.len % model.symbol_bytes != 0) return error.BadSymbolTable;
        return .{ .bytes = table };
    }

    pub fn symtabShndx(
        self: File,
        shndx_section: SectionHeader,
        symbol_count: usize,
    ) Error![]const u8 {
        if (shndx_section.entry_size != 0 and shndx_section.entry_size != 4) {
            return error.BadSymbolTable;
        }
        const expected = std.math.mul(usize, symbol_count, 4) catch return error.BadSymbolTable;
        const table = self.sectionData(shndx_section) catch return error.BadSymbolTable;
        if (table.len != expected) return error.BadSymbolTable;
        return table;
    }

    pub fn relas(self: File, shdr: SectionHeader) Error!Relas {
        if (shdr.section_type != std.elf.SHT_RELA or shdr.entry_size != model.rela_bytes) {
            return error.BadRelocationTable;
        }
        const table = self.sectionData(shdr) catch return error.BadRelocationTable;
        if (table.len % model.rela_bytes != 0) return error.BadRelocationTable;
        return .{ .bytes = table };
    }

    pub fn rels(self: File, shdr: SectionHeader) Error!Rels {
        if (shdr.section_type != std.elf.SHT_REL or shdr.entry_size != model.rel_bytes) {
            return error.BadRelocationTable;
        }
        const table = self.sectionData(shdr) catch return error.BadRelocationTable;
        if (table.len % model.rel_bytes != 0) return error.BadRelocationTable;
        return .{ .bytes = table };
    }
};

pub const ProgramHeaders = struct {
    file: File,
    index: u32 = 0,

    pub fn next(self: *ProgramHeaders) ?ProgramHeader {
        if (self.index >= self.file.program_count) return null;
        defer self.index += 1;
        return self.file.program(self.index);
    }
};

pub const SectionHeaders = struct {
    file: File,
    index: u32 = 0,

    pub fn next(self: *SectionHeaders) ?FoundSection {
        if (self.index >= self.file.section_count) return null;
        const current = self.index;
        self.index += 1;
        return .{
            .index = current,
            .header = self.file.section(current),
        };
    }
};

pub const Symbols = struct {
    bytes: []const u8,
    index: usize = 0,

    pub fn count(self: Symbols) usize {
        return self.bytes.len / model.symbol_bytes;
    }

    pub fn at(self: Symbols, index: usize) SymbolRecord {
        std.debug.assert(index < self.count());
        const at_offset = index * model.symbol_bytes;
        return SymbolRecord.parse(self.bytes[at_offset..]) catch unreachable;
    }

    pub fn sectionIndexAt(
        self: Symbols,
        index: usize,
        shndx_bytes: ?[]const u8,
    ) Error!u32 {
        const record = self.at(index);
        if (record.section_index != model.shn_xindex) return record.section_index;
        const table = shndx_bytes orelse return error.BadSymbolTable;
        const offset = std.math.mul(usize, index, 4) catch return error.BadSymbolTable;
        if (offset > table.len or table.len - offset < 4) return error.BadSymbolTable;
        return std.mem.readInt(u32, table[offset..][0..4], .little);
    }

    pub fn next(self: *Symbols) ?SymbolRecord {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};

pub const Relas = struct {
    bytes: []const u8,
    index: usize = 0,

    pub fn count(self: Relas) usize {
        return self.bytes.len / model.rela_bytes;
    }

    pub fn at(self: Relas, index: usize) Rela {
        std.debug.assert(index < self.count());
        const at_offset = index * model.rela_bytes;
        return Rela.parse(self.bytes[at_offset..]) catch unreachable;
    }

    pub fn next(self: *Relas) ?Rela {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};

pub const Rels = struct {
    bytes: []const u8,
    index: usize = 0,

    pub fn count(self: Rels) usize {
        return self.bytes.len / model.rel_bytes;
    }

    pub fn at(self: Rels, index: usize) Rel {
        std.debug.assert(index < self.count());
        const at_offset = index * model.rel_bytes;
        return Rel.parse(self.bytes[at_offset..]) catch unreachable;
    }

    pub fn next(self: *Rels) ?Rel {
        if (self.index >= self.count()) return null;
        defer self.index += 1;
        return self.at(self.index);
    }
};
