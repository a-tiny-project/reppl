const std = @import("std");
const elf_format = @import("elf");

const group_word_size: usize = 4;

pub const DescriptionError = error{
    InvalidAlignment,
    InvalidSize,
    InvalidSectionIndex,
    SymbolOrder,
    TooManySections,
    TooManySymbols,
    SizeOverflow,
};

pub const Error = std.mem.Allocator.Error || DescriptionError;

pub const Header = struct {
    type: std.elf.ET = .REL,
    machine: std.elf.EM = .X86_64,
    entry: u64 = 0,
    flags: u32 = 0,
};

pub const Section = struct {
    name: []const u8,
    section_type: u32 = std.elf.SHT_PROGBITS,
    flags: u64 = 0,
    alignment: u64 = 1,
    bytes: []const u8 = &.{},
    size: u64 = 0,
    address: u64 = 0,
    link: u32 = 0,
    info: u32 = 0,
    entry_size: u64 = 0,

    pub fn progbits(name: []const u8, bytes: []const u8, flags: u64, alignment: u64) Section {
        return .{
            .name = name,
            .section_type = std.elf.SHT_PROGBITS,
            .flags = flags | std.elf.SHF_ALLOC,
            .alignment = alignment,
            .bytes = bytes,
        };
    }

    pub fn nobits(name: []const u8, size: u64, flags: u64, alignment: u64) Section {
        return .{
            .name = name,
            .section_type = std.elf.SHT_NOBITS,
            .flags = flags | std.elf.SHF_ALLOC,
            .alignment = alignment,
            .size = size,
        };
    }

    pub fn mergeable(
        name: []const u8,
        bytes: []const u8,
        flags: u64,
        alignment: u64,
        entry_size: u64,
    ) Section {
        return .{
            .name = name,
            .section_type = std.elf.SHT_PROGBITS,
            .flags = flags | std.elf.SHF_ALLOC | std.elf.SHF_MERGE,
            .alignment = alignment,
            .bytes = bytes,
            .entry_size = entry_size,
        };
    }

    pub fn strings(name: []const u8, bytes: []const u8, alignment: u64) Section {
        return .{
            .name = name,
            .section_type = std.elf.SHT_PROGBITS,
            .flags = std.elf.SHF_ALLOC | std.elf.SHF_MERGE | std.elf.SHF_STRINGS,
            .alignment = alignment,
            .bytes = bytes,
            .entry_size = 1,
        };
    }

    pub fn nonAlloc(
        name: []const u8,
        bytes: []const u8,
        section_type: u32,
        alignment: u64,
    ) Section {
        return .{
            .name = name,
            .section_type = section_type,
            .alignment = alignment,
            .bytes = bytes,
        };
    }

    pub fn group(name: []const u8, bytes: []const u8, signature_symbol: u32) Section {
        return .{
            .name = name,
            .section_type = std.elf.SHT_GROUP,
            .alignment = group_word_size,
            .bytes = bytes,
            .info = signature_symbol,
            .entry_size = group_word_size,
        };
    }

    pub fn isNoBits(self: Section) bool {
        return self.section_type == std.elf.SHT_NOBITS;
    }

    pub fn fileSize(self: Section) u64 {
        if (self.isNoBits()) return 0;
        return self.bytes.len;
    }

    pub fn wireSize(self: Section) u64 {
        if (self.isNoBits()) return self.size;
        return self.bytes.len;
    }
};

pub fn groupBytes(out: []u8, members: []const u16) []u8 {
    const needed = (members.len + 1) * group_word_size;
    std.debug.assert(out.len >= needed);
    const bytes = out[0..needed];
    std.mem.writeInt(u32, bytes[0..4], std.elf.GRP_COMDAT, .little);
    for (members, 0..) |member, index| {
        const at = (index + 1) * group_word_size;
        std.mem.writeInt(u32, bytes[at..][0..4], member, .little);
    }
    return bytes;
}

pub const Symbol = struct {
    name: []const u8 = "",
    binding: u8 = std.elf.STB_LOCAL,
    kind: u8 = std.elf.STT_NOTYPE,
    other: u8 = 0,
    section_index: u32 = std.elf.SHN_UNDEF,
    extended_section: bool = false,
    value: u64 = 0,
    size: u64 = 0,

    pub fn section(index: u32) Symbol {
        return .{
            .kind = std.elf.STT_SECTION,
            .section_index = index,
            .extended_section = index >= std.elf.SHN_LORESERVE,
        };
    }

    pub fn function(name: []const u8, section_index: u32, value: u64, size: u64) Symbol {
        return defined(name, std.elf.STB_GLOBAL, std.elf.STT_FUNC, section_index, value, size);
    }

    pub fn weakFunction(name: []const u8, section_index: u32, value: u64, size: u64) Symbol {
        return defined(name, std.elf.STB_WEAK, std.elf.STT_FUNC, section_index, value, size);
    }

    pub fn ifunc(name: []const u8, section_index: u32, value: u64, size: u64) Symbol {
        return defined(name, std.elf.STB_GLOBAL, std.elf.STT_GNU_IFUNC, section_index, value, size);
    }

    pub fn object(name: []const u8, section_index: u32, value: u64, size: u64) Symbol {
        return defined(name, std.elf.STB_GLOBAL, std.elf.STT_OBJECT, section_index, value, size);
    }

    pub fn localFunction(name: []const u8, section_index: u32, value: u64, size: u64) Symbol {
        return defined(name, std.elf.STB_LOCAL, std.elf.STT_FUNC, section_index, value, size);
    }

    pub fn localObject(name: []const u8, section_index: u32, value: u64, size: u64) Symbol {
        return defined(name, std.elf.STB_LOCAL, std.elf.STT_OBJECT, section_index, value, size);
    }

    pub fn gnuUniqueObject(name: []const u8, section_index: u32, value: u64, size: u64) Symbol {
        return defined(name, std.elf.STB_GNU_UNIQUE, std.elf.STT_OBJECT, section_index, value, size);
    }

    pub fn tlsObject(name: []const u8, section_index: u32, value: u64, size: u64) Symbol {
        return defined(name, std.elf.STB_GLOBAL, std.elf.STT_TLS, section_index, value, size);
    }

    pub fn absoluteObject(name: []const u8, value: u64, size: u64) Symbol {
        return special(name, std.elf.STB_GLOBAL, std.elf.STT_OBJECT, std.elf.SHN_ABS, value, size);
    }

    pub fn commonObject(name: []const u8, alignment: u64, size: u64) Symbol {
        return special(name, std.elf.STB_GLOBAL, std.elf.STT_OBJECT, std.elf.SHN_COMMON, alignment, size);
    }

    pub fn undefinedObject(name: []const u8) Symbol {
        return special(name, std.elf.STB_GLOBAL, std.elf.STT_OBJECT, std.elf.SHN_UNDEF, 0, 0);
    }

    pub fn undefinedFunction(name: []const u8) Symbol {
        return special(name, std.elf.STB_GLOBAL, std.elf.STT_FUNC, std.elf.SHN_UNDEF, 0, 0);
    }

    pub fn weakUndefinedFunction(name: []const u8) Symbol {
        return special(name, std.elf.STB_WEAK, std.elf.STT_FUNC, std.elf.SHN_UNDEF, 0, 0);
    }

    pub fn undefinedSymbol(name: []const u8) Symbol {
        return special(name, std.elf.STB_GLOBAL, std.elf.STT_NOTYPE, std.elf.SHN_UNDEF, 0, 0);
    }

    pub fn isLocal(self: Symbol) bool {
        return self.binding == std.elf.STB_LOCAL;
    }

    pub fn info(self: Symbol) u8 {
        return elf_format.symbolInfo(self.binding, self.kind);
    }

    pub fn needsExtendedSectionIndex(self: Symbol) bool {
        return self.extended_section or self.section_index > std.math.maxInt(u16);
    }

    fn defined(
        name: []const u8,
        binding: u8,
        kind: u8,
        section_index: u32,
        value: u64,
        size: u64,
    ) Symbol {
        return .{
            .name = name,
            .binding = binding,
            .kind = kind,
            .section_index = section_index,
            .extended_section = section_index >= std.elf.SHN_LORESERVE,
            .value = value,
            .size = size,
        };
    }

    fn special(
        name: []const u8,
        binding: u8,
        kind: u8,
        section_index: u16,
        value: u64,
        size: u64,
    ) Symbol {
        return .{
            .name = name,
            .binding = binding,
            .kind = kind,
            .section_index = section_index,
            .extended_section = false,
            .value = value,
            .size = size,
        };
    }
};

pub const Relocation = struct {
    section: u32,
    offset: u64,
    symbol: u32,
    type: u32,
    addend: i64 = 0,

    pub fn x86_64(
        section: u32,
        offset: u64,
        symbol: u32,
        kind: std.elf.R_X86_64,
        addend: i64,
    ) Relocation {
        return .{
            .section = section,
            .offset = offset,
            .symbol = symbol,
            .type = @backingInt(kind),
            .addend = addend,
        };
    }

    pub fn aarch64(
        section: u32,
        offset: u64,
        symbol: u32,
        kind: std.elf.R_AARCH64,
        addend: i64,
    ) Relocation {
        return .{
            .section = section,
            .offset = offset,
            .symbol = symbol,
            .type = @backingInt(kind),
            .addend = addend,
        };
    }

    pub fn riscv64(
        section: u32,
        offset: u64,
        symbol: u32,
        kind: std.elf.R_RISCV,
        addend: i64,
    ) Relocation {
        return .{
            .section = section,
            .offset = offset,
            .symbol = symbol,
            .type = @backingInt(kind),
            .addend = addend,
        };
    }

    pub fn info(self: Relocation) u64 {
        return (@as(u64, self.symbol) << 32) | self.type;
    }
};

pub const Description = struct {
    header: Header = .{},
    sections: []const Section,
    symbols: []const Symbol = &.{},
    relocations: []const Relocation = &.{},
};
