const std = @import("std");
const root = @import("../../root.zig");
const format = @import("format.zig");
const build_id_note = @import("note.zig");

const incremental = root.incremental;
const model = root.model;
const phdr_size = format.phdr_size;
const shdr_size = format.shdr_size;
const SectionHeader = format.SectionHeader;
const requireRange = format.requireRange;
const sectionBytes = format.sectionBytes;
const stringFromTable = format.stringFromTable;
const readSectionHeader = format.readSectionHeader;
const readU16 = format.readU16;
const readU32 = format.readU32;
const readU64 = format.readU64;

pub const ProgramHeader = struct {
    flags: u32,
    file_offset: u64,
    virtual_address: u64,
    file_size: u64,
    memory_size: u64,
};

pub const LinkedSymbol = struct {
    section_index: u16,
    value: u64,
    size: u64,
};

pub fn finishIncrementalMetadata(image: []u8, options: model.LinkOptions) model.Error!void {
    try finishGeneratedBuildIdNote(image, options.build_id);
}

pub const MetadataRange = struct {
    offset: usize,
    len: usize,
};

pub fn buildIdNoteRange(image: []const u8) model.Error!?MetadataRange {
    const note = linkedSectionByName(image, build_id_note.section_name) catch |err| switch (err) {
        error.MissingSection => return null,
        else => return err,
    };
    return .{
        .offset = std.math.cast(usize, note.offset) orelse return error.InvalidRange,
        .len = std.math.cast(usize, note.size) orelse return error.InvalidRange,
    };
}

fn finishGeneratedBuildIdNote(image: []u8, mode: model.BuildIdMode) model.Error!void {
    if (mode == .none) return;
    const note = try linkedSectionByName(image, build_id_note.section_name);
    try build_id_note.finishBuildIdSection(image, note, mode);
}

pub fn manifestSection(manifest: incremental.Manifest, name: []const u8) ?incremental.SectionRecord {
    for (manifest.sections) |section| {
        if (std.mem.eql(u8, manifest.string(section.name_id), name)) return section;
    }
    return null;
}

pub fn manifestContribution(
    manifest: incremental.Manifest,
    input_name: []const u8,
    kind: incremental.ContributionKind,
    name: []const u8,
    ordinal: u32,
) ?incremental.ContributionRecord {
    for (manifest.contributions) |contribution| {
        if (!std.mem.eql(u8, manifest.string(contribution.input_name_id), input_name)) continue;
        if (contribution.kind != kind) continue;
        if (contribution.ordinal != ordinal) continue;
        if (std.mem.eql(u8, manifest.string(contribution.name_id), name)) return contribution;
    }
    return null;
}

pub fn manifestDiscardedContribution(
    manifest: incremental.Manifest,
    input_name: []const u8,
    name: []const u8,
    ordinal: u32,
) ?incremental.DiscardedContributionRecord {
    for (manifest.discarded_contributions) |contribution| {
        if (!std.mem.eql(u8, manifest.string(contribution.input_name_id), input_name)) continue;
        if (contribution.ordinal != ordinal) continue;
        if (std.mem.eql(u8, manifest.string(contribution.name_id), name)) return contribution;
    }
    return null;
}

pub fn linkedSectionByName(image: []const u8, name: []const u8) model.Error!SectionHeader {
    const shoff = readU64(image, 40);
    const shnum = readU16(image, 60);
    const shstrndx = readU16(image, 62);
    if (shstrndx >= shnum) return error.InvalidElfHeader;
    try requireRange(image, shoff, @as(u64, shnum) * shdr_size);

    const shstrtab_header = readSectionHeader(image, shoff + @as(u64, shstrndx) * shdr_size);
    const shstrtab = try sectionBytes(image, shstrtab_header);
    for (0..shnum) |index| {
        const section = readSectionHeader(image, shoff + @as(u64, @intCast(index)) * shdr_size);
        const section_name = try stringFromTable(shstrtab, section.name_offset);
        if (std.mem.eql(u8, section_name, name)) return section;
    }
    return error.MissingSection;
}

pub fn linkedSymbolByName(image: []const u8, name: []const u8) model.Error!LinkedSymbol {
    const symtab_header = try linkedSectionByName(image, ".symtab");
    const strtab_header = try linkedSectionByName(image, ".strtab");
    const symtab = try sectionBytes(image, symtab_header);
    const strtab = try sectionBytes(image, strtab_header);
    const stride = format.sym_size;
    var offset: usize = 0;
    while (offset + stride <= symtab.len) : (offset += stride) {
        const name_offset = readU32(symtab, offset);
        const symbol_name = try stringFromTable(strtab, name_offset);
        if (!std.mem.eql(u8, symbol_name, name)) continue;
        return .{
            .section_index = readU16(symtab, offset + 6),
            .value = readU64(symtab, offset + 8),
            .size = readU64(symtab, offset + 16),
        };
    }
    return error.UndefinedSymbol;
}

pub fn loadProgramHeaderByAddress(image: []const u8, virtual_address: u64) model.Error!ProgramHeader {
    return loadProgramHeaderByAddressAndType(image, virtual_address, @backingInt(std.elf.PT.LOAD));
}

pub fn programHeaderByType(image: []const u8, program_type: u32) model.Error!ProgramHeader {
    return loadProgramHeaderByAddressAndType(image, null, program_type);
}

fn loadProgramHeaderByAddressAndType(image: []const u8, virtual_address: ?u64, program_type: u32) model.Error!ProgramHeader {
    const phoff = readU64(image, 32);
    const phentsize = readU16(image, 54);
    const phnum = readU16(image, 56);
    if (phentsize != phdr_size) return error.InvalidElfHeader;
    try requireRange(image, phoff, @as(u64, phnum) * phdr_size);

    for (0..phnum) |index| {
        const offset = phoff + @as(u64, @intCast(index)) * phdr_size;
        if (readU32(image, @intCast(offset)) != program_type) continue;
        const header_virtual_address = readU64(image, @intCast(offset + 16));
        const memory_size = readU64(image, @intCast(offset + 40));
        if (virtual_address) |address| {
            if (address < header_virtual_address) continue;
            if (address - header_virtual_address >= memory_size) continue;
        }
        return .{
            .flags = readU32(image, @intCast(offset + 4)),
            .file_offset = readU64(image, @intCast(offset + 8)),
            .virtual_address = header_virtual_address,
            .file_size = readU64(image, @intCast(offset + 32)),
            .memory_size = memory_size,
        };
    }
    return error.MissingSection;
}
