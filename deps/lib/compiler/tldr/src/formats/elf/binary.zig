const std = @import("std");
const elf_format = @import("elf");
const record = @import("record.zig");
const byte = @import("byte.zig");

const shdr_size = record.shdr_size;
const ProgramHeader = record.ProgramHeader;
const SectionHeader = record.SectionHeader;
const Symbol = record.Symbol;
const SymbolRecord = record.SymbolRecord;
const Rela = record.Rela;
const Rel = record.Rel;
const readU32 = byte.readU32;

pub const Error = error{
    InvalidAlignment,
    InvalidElfHeader,
    InvalidObject,
    InvalidRange,
    InvalidStringTable,
    MissingSection,
    UnsupportedFormat,
};

pub fn sectionBytes(bytes: []const u8, section: SectionHeader) Error![]const u8 {
    return elf_format.sectionBytes(bytes, toWireSection(section)) catch error.InvalidRange;
}

pub fn isElf(bytes: []const u8) bool {
    return elf_format.isElf(bytes);
}

pub fn within(bytes: []const u8, offset: u64, size: u64) bool {
    return elf_format.within(bytes, offset, size);
}

pub fn requireRange(bytes: []const u8, offset: u64, size: u64) Error!void {
    if (!elf_format.within(bytes, offset, size)) return error.InvalidRange;
}

pub fn stringFromTable(table: []const u8, offset: u32) Error![]const u8 {
    return elf_format.stringAt(table, offset) catch error.InvalidStringTable;
}

pub fn readProgramHeader(bytes: []const u8, offset: u64) ProgramHeader {
    const start: usize = @intCast(offset);
    return ProgramHeader.parse(bytes[start..]) catch unreachable;
}

pub fn decodeSectionHeaders(bytes: []const u8, shoff: u64, sections: []SectionHeader) void {
    const start: usize = @intCast(shoff);
    if (record.native_endian == .little) {
        const byte_count = sections.len * shdr_size;
        @memcpy(std.mem.sliceAsBytes(sections), bytes[start..][0..byte_count]);
        return;
    }
    for (sections, 0..) |*section, index| {
        const offset: u64 = shoff + @as(u64, @intCast(index)) * shdr_size;
        section.* = readSectionHeader(bytes, offset);
    }
}

pub fn readSectionHeader(bytes: []const u8, offset: u64) SectionHeader {
    const start: usize = @intCast(offset);
    const wire = elf_format.SectionHeader.parse(bytes[start..]) catch unreachable;
    return fromWireSection(wire);
}

pub const SectionTableHeader = struct {
    shnum: u32,
    shstrndx: u32,
};

pub fn resolveSectionTable(
    bytes: []const u8,
    shoff: u64,
    raw_shnum: u16,
    raw_shstrndx: u16,
) Error!SectionTableHeader {
    var shnum: u32 = raw_shnum;
    var shstrndx: u32 = raw_shstrndx;
    if (raw_shnum == 0 or raw_shstrndx == record.shn_xindex) {
        if (shoff == 0) return error.MissingSection;
        try requireRange(bytes, shoff, shdr_size);
        const first = readSectionHeader(bytes, shoff);
        if (raw_shnum == 0) {
            if (first.size == 0) return error.MissingSection;
            shnum = std.math.cast(u32, first.size) orelse return error.InvalidElfHeader;
        }
        if (raw_shstrndx == record.shn_xindex) {
            shstrndx = first.link;
        }
    }
    if (shnum == 0) return error.MissingSection;
    if (shstrndx >= shnum) return error.InvalidElfHeader;
    const table_bytes = std.math.mul(u64, shnum, shdr_size) catch return error.InvalidElfHeader;
    try requireRange(bytes, shoff, table_bytes);
    const resolved = elf_format.resolveSectionTable(
        bytes,
        shoff,
        shdr_size,
        raw_shnum,
        raw_shstrndx,
    ) catch return error.InvalidElfHeader;
    return .{
        .shnum = resolved.count,
        .shstrndx = resolved.shstrndx,
    };
}

pub fn readSymbolRecord(bytes: []const u8) SymbolRecord {
    const wire = elf_format.SymbolRecord.parse(bytes) catch unreachable;
    return .{
        .name_offset = wire.name_offset,
        .info = wire.info,
        .other = wire.other,
        .section_index = wire.section_index,
        .value = wire.value,
        .size = wire.size,
    };
}

pub fn readSymbol(bytes: []const u8) Symbol {
    const wire = readSymbolRecord(bytes);
    return .{
        .name_offset = wire.name_offset,
        .info = wire.info,
        .other = wire.other,
        .section_index = wire.section_index,
        .value = wire.value,
        .size = wire.size,
    };
}

pub fn readRela(bytes: []const u8) Rela {
    const wire = elf_format.Rela.parse(bytes) catch unreachable;
    return .{
        .offset = wire.offset,
        .info = wire.info,
        .addend = wire.addend,
    };
}

pub fn readRel(bytes: []const u8) Rel {
    return elf_format.Rel.parse(bytes) catch unreachable;
}

pub fn readSymbolWithShndx(
    symtab_bytes: []const u8,
    symtab_shndx_bytes: ?[]const u8,
    symbol_index: usize,
) Error!Symbol {
    const wire = readSymbolRecord(symtab_bytes[symbol_index * record.sym_size ..][0..record.sym_size]);
    if (wire.section_index == record.shn_xindex) {
        const shndx_table = symtab_shndx_bytes orelse return error.InvalidObject;
        const offset = std.math.mul(usize, symbol_index, 4) catch return error.InvalidObject;
        if (offset > shndx_table.len or 4 > shndx_table.len - offset) return error.InvalidObject;
        const extended = readU32(shndx_table, offset);
        return .{
            .name_offset = wire.name_offset,
            .info = wire.info,
            .other = wire.other,
            .section_index = extended,
            .extended_section = extended != std.elf.SHN_UNDEF,
            .value = wire.value,
            .size = wire.size,
        };
    }
    return .{
        .name_offset = wire.name_offset,
        .info = wire.info,
        .other = wire.other,
        .section_index = wire.section_index,
        .extended_section = false,
        .value = wire.value,
        .size = wire.size,
    };
}

pub fn validateAlignment(alignment: u64) Error!void {
    if (alignment == 0) return;
    if ((alignment & (alignment - 1)) != 0) return error.InvalidAlignment;
}

pub fn alignForward(value: usize, alignment: usize) usize {
    if (alignment == 0) return value;
    const mask = alignment - 1;
    return (value + mask) & ~mask;
}

pub fn alignForwardU64(value: u64, alignment: u64) u64 {
    if (alignment == 0) return value;
    const mask = alignment - 1;
    return (value + mask) & ~mask;
}

fn toWireSection(section: SectionHeader) elf_format.SectionHeader {
    return .{
        .name_offset = section.name_offset,
        .section_type = section.section_type,
        .flags = section.flags,
        .address = section.address,
        .offset = section.offset,
        .size = section.size,
        .link = section.link,
        .info = section.info,
        .alignment = section.alignment,
        .entry_size = section.entry_size,
    };
}

fn fromWireSection(wire: elf_format.SectionHeader) SectionHeader {
    return .{
        .name_offset = wire.name_offset,
        .section_type = wire.section_type,
        .flags = wire.flags,
        .address = wire.address,
        .offset = wire.offset,
        .size = wire.size,
        .link = wire.link,
        .info = wire.info,
        .alignment = wire.alignment,
        .entry_size = wire.entry_size,
    };
}
