const builtin = @import("builtin");
const std = @import("std");
const elf_format = @import("elf");
const byte = @import("byte.zig");

const readU16 = byte.readU16;
const readU32 = byte.readU32;
const readU64 = byte.readU64;

pub const ehdr_size = elf_format.header_bytes;
pub const phdr_size = elf_format.program_header_bytes;
pub const shdr_size = elf_format.section_header_bytes;
pub const sym_size = elf_format.symbol_bytes;
pub const rela_size = elf_format.rela_bytes;
pub const rel_size = elf_format.rel_bytes;
pub const group_word_size = 4;
pub const shn_undef: u16 = elf_format.shn_undef;
pub const shn_loreserve: u16 = elf_format.shn_loreserve;
pub const shn_abs: u16 = elf_format.shn_abs;
pub const shn_common: u16 = elf_format.shn_common;
pub const shn_xindex: u16 = elf_format.shn_xindex;
pub const pt_null: u32 = elf_format.pt_null;
pub const pt_load: u32 = elf_format.pt_load;
pub const pt_dynamic: u32 = elf_format.pt_dynamic;
pub const pt_interp: u32 = elf_format.pt_interp;
pub const pt_note: u32 = elf_format.pt_note;
pub const pt_phdr: u32 = elf_format.pt_phdr;
pub const pt_tls: u32 = elf_format.pt_tls;
pub const pt_gnu_eh_frame: u32 = elf_format.pt_gnu_eh_frame;
pub const pt_gnu_stack: u32 = elf_format.pt_gnu_stack;
pub const pt_gnu_relro: u32 = elf_format.pt_gnu_relro;
pub const sht_relr: u32 = elf_format.sht_relr;
pub const eh_frame = elf_format.eh_frame;
pub const WireError = elf_format.Error;
pub const WireHeader = elf_format.Header;
pub const ProgramHeader = elf_format.ProgramHeader;
pub const Rel = elf_format.Rel;
pub const native_endian = builtin.cpu.arch.endian();
pub const build_id_note_desc_offset = 16;
pub const build_id_fast_desc_size = 8;
pub const build_id_sha1_desc_size = 20;
pub const eh_frame_hdr_fixed_size = 12;
pub const eh_frame_hdr_entry_size = 8;
pub const dwarf_eh_pe_udata4: u8 = elf_format.eh_frame.pe_udata4;
pub const dwarf_eh_pe_sdata4: u8 = elf_format.eh_frame.pe_sdata4;
pub const dwarf_eh_pe_pcrel: u8 = elf_format.eh_frame.pe_pcrel;
pub const dwarf_eh_pe_datarel: u8 = elf_format.eh_frame.pe_datarel;

pub const parallel_relocation_threshold = 50_000;
pub const relocations_per_worker = 25_000;

pub const HeaderError = error{
    InvalidElfHeader,
    UnsupportedFormat,
};

pub const Header = struct {
    type: std.elf.ET = .REL,
    machine: std.elf.EM = .X86_64,
    entry: u64 = 0,
    flags: u32 = 0,
    phoff: u64 = 0,
    phnum: u16 = 0,
    shoff: u64 = 0,
    shnum: u16 = 0,
    shstrndx: u16 = 0,

    pub fn write(self: Header, buffer: []u8) void {
        (elf_format.Header{
            .type = self.type,
            .machine = self.machine,
            .entry = self.entry,
            .flags = self.flags,
            .phoff = self.phoff,
            .phentsize = if (self.phnum == 0) 0 else phdr_size,
            .phnum = self.phnum,
            .shoff = self.shoff,
            .shentsize = shdr_size,
            .shnum = self.shnum,
            .shstrndx = self.shstrndx,
        }).write(buffer) catch unreachable;
    }
};

pub fn readHeader(bytes: []const u8) HeaderError!Header {
    const parsed = elf_format.Header.parse(bytes) catch |err| switch (err) {
        error.UnsupportedClass, error.UnsupportedEndian => return error.UnsupportedFormat,
        else => return error.InvalidElfHeader,
    };
    if (parsed.shentsize != shdr_size) return error.InvalidElfHeader;
    return .{
        .type = parsed.type,
        .machine = parsed.machine,
        .entry = parsed.entry,
        .flags = parsed.flags,
        .phoff = parsed.phoff,
        .phnum = parsed.phnum,
        .shoff = parsed.shoff,
        .shnum = parsed.shnum,
        .shstrndx = parsed.shstrndx,
    };
}

pub const SectionHeader = extern struct {
    name_offset: u32 = 0,
    section_type: u32 = std.elf.SHT_NULL,
    flags: u64 = 0,
    address: u64 = 0,
    offset: u64 = 0,
    size: u64 = 0,
    link: u32 = 0,
    info: u32 = 0,
    alignment: u64 = 0,
    entry_size: u64 = 0,

    pub fn write(self: SectionHeader, buffer: []u8, at: usize) void {
        const wire: elf_format.SectionHeader = .{
            .name_offset = self.name_offset,
            .section_type = self.section_type,
            .flags = self.flags,
            .address = self.address,
            .offset = self.offset,
            .size = self.size,
            .link = self.link,
            .info = self.info,
            .alignment = self.alignment,
            .entry_size = self.entry_size,
        };
        wire.write(buffer[at..][0..shdr_size]) catch unreachable;
    }

    pub fn isAllocated(self: SectionHeader) bool {
        return (self.flags & std.elf.SHF_ALLOC) != 0;
    }

    pub fn isWritable(self: SectionHeader) bool {
        return (self.flags & std.elf.SHF_WRITE) != 0;
    }

    pub fn isExecutable(self: SectionHeader) bool {
        return (self.flags & std.elf.SHF_EXECINSTR) != 0;
    }

    pub fn isTls(self: SectionHeader) bool {
        return (self.flags & std.elf.SHF_TLS) != 0;
    }
};

pub fn sectionIsAllocated(section: SectionHeader) bool {
    return section.isAllocated();
}

pub const SymbolRecord = extern struct {
    name_offset: u32 = 0,
    info: u8 = 0,
    other: u8 = 0,
    section_index: u16 = std.elf.SHN_UNDEF,
    value: u64 = 0,
    size: u64 = 0,

    pub fn write(self: SymbolRecord, buffer: []u8, at: usize) void {
        const wire: elf_format.SymbolRecord = .{
            .name_offset = self.name_offset,
            .info = self.info,
            .other = self.other,
            .section_index = self.section_index,
            .value = self.value,
            .size = self.size,
        };
        wire.write(buffer[at..][0..sym_size]) catch unreachable;
    }

    pub fn binding(self: SymbolRecord) u8 {
        return self.info >> 4;
    }

    pub fn kind(self: SymbolRecord) u8 {
        return self.info & 0xf;
    }

    pub fn visibility(self: SymbolRecord) u8 {
        return self.other & 0x3;
    }
};

pub const Symbol = struct {
    name_offset: u32,
    info: u8,
    other: u8,
    section_index: u32,
    extended_section: bool = false,
    value: u64,
    size: u64,
    name: []const u8 = "",

    pub fn binding(self: Symbol) u8 {
        return self.info >> 4;
    }

    pub fn kind(self: Symbol) u8 {
        return self.info & 0xf;
    }

    pub fn isUndefined(self: Symbol) bool {
        return self.section_index == std.elf.SHN_UNDEF;
    }

    pub fn isWeakUndefined(self: Symbol) bool {
        return self.isUndefined() and self.binding() == std.elf.STB_WEAK;
    }

    pub fn isOptionalUndefined(self: Symbol) bool {
        return self.isUndefined() and self.binding() != std.elf.STB_GLOBAL;
    }

    pub fn isCommon(self: Symbol) bool {
        return !self.extended_section and self.section_index == std.elf.SHN_COMMON;
    }

    pub fn isAbsolute(self: Symbol) bool {
        return !self.extended_section and self.section_index == std.elf.SHN_ABS;
    }

    pub fn isSpecialSection(self: Symbol) bool {
        return !self.extended_section and self.section_index >= std.elf.SHN_LORESERVE;
    }

    pub fn definedSectionIndex(self: Symbol, section_count: usize) ?usize {
        if (self.section_index == std.elf.SHN_UNDEF or self.isSpecialSection()) return null;
        if (self.section_index >= section_count) return null;
        return self.section_index;
    }

    pub fn isSection(self: Symbol) bool {
        return self.kind() == std.elf.STT_SECTION;
    }

    pub fn isGlobalDefinition(self: Symbol) bool {
        if (self.isUndefined() or self.isSection() or self.name.len == 0) return false;
        return symbolBindingIsExternalDefinition(self.binding());
    }

    pub fn isGnuUnique(self: Symbol) bool {
        return self.binding() == std.elf.STB_GNU_UNIQUE;
    }
};

pub fn symbolBindingIsExternalDefinition(binding: u8) bool {
    return binding == std.elf.STB_GLOBAL or
        binding == std.elf.STB_WEAK or
        binding == std.elf.STB_GNU_UNIQUE;
}

pub const Rela = extern struct {
    offset: u64 = 0,
    info: u64 = 0,
    addend: i64 = 0,

    pub fn symbolIndex(self: Rela) u32 {
        return @intCast(self.info >> 32);
    }

    pub fn relocationType(self: Rela) u32 {
        return @truncate(self.info);
    }

    pub fn write(self: Rela, buffer: []u8, at: usize) void {
        const wire: elf_format.Rela = .{
            .offset = self.offset,
            .info = self.info,
            .addend = self.addend,
        };
        wire.write(buffer[at..][0..rela_size]) catch unreachable;
    }
};
