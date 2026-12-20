const builtin = @import("builtin");
const std = @import("std");
const cursor = @import("cursor");

pub const native_endian = builtin.cpu.arch.endian();

pub const magic = [4]u8{ 0x7f, 'E', 'L', 'F' };
pub const header_bytes: usize = 64;
pub const program_header_bytes: usize = 56;
pub const section_header_bytes: usize = 64;
pub const symbol_bytes: usize = 24;
pub const rela_bytes: usize = 24;
pub const rel_bytes: usize = 16;

pub const class_64: u8 = std.elf.ELFCLASS64;
pub const data_lsb: u8 = std.elf.ELFDATA2LSB;
pub const version_current: u8 = 1;

pub const shn_undef: u16 = std.elf.SHN_UNDEF;
pub const shn_loreserve: u16 = std.elf.SHN_LORESERVE;
pub const shn_abs: u16 = std.elf.SHN_ABS;
pub const shn_common: u16 = std.elf.SHN_COMMON;
pub const shn_xindex: u16 = 0xffff;

pub const pt_null: u32 = 0;
pub const pt_load: u32 = 1;
pub const pt_dynamic: u32 = 2;
pub const pt_interp: u32 = 3;
pub const pt_note: u32 = 4;
pub const pt_phdr: u32 = 6;
pub const pt_tls: u32 = 7;
pub const pt_gnu_eh_frame: u32 = 0x6474_e550;
pub const pt_gnu_stack: u32 = 0x6474_e551;
pub const pt_gnu_relro: u32 = 0x6474_e552;
pub const sht_relr: u32 = 19;

pub const Error = error{
    Truncated,
    BadMagic,
    UnsupportedClass,
    UnsupportedEndian,
    UnsupportedVersion,
    BadHeader,
    BadProgramTable,
    BadSectionTable,
    BadSection,
    BadStringTable,
    BadSymbolTable,
    BadRelocationTable,
    BadEhFrame,
    UnsupportedEhEncoding,
};

pub fn symbolInfo(binding: u8, kind: u8) u8 {
    return (binding << 4) | (kind & 0xf);
}

pub const Header = struct {
    type: std.elf.ET = .REL,
    machine: std.elf.EM = .X86_64,
    version: u32 = version_current,
    entry: u64 = 0,
    phoff: u64 = 0,
    shoff: u64 = 0,
    flags: u32 = 0,
    ehsize: u16 = header_bytes,
    phentsize: u16 = 0,
    phnum: u16 = 0,
    shentsize: u16 = section_header_bytes,
    shnum: u16 = 0,
    shstrndx: u16 = 0,
    osabi: u8 = 0,
    abi_version: u8 = 0,

    pub fn parse(bytes: []const u8) Error!Header {
        if (bytes.len < header_bytes) return error.Truncated;
        var reader = cursor.Read.init(bytes[0..header_bytes]);
        const ident = reader.takeArray(16) catch return error.Truncated;
        if (!std.mem.eql(u8, ident[0..4], &magic)) return error.BadMagic;
        if (ident[std.elf.EI_CLASS] != class_64) return error.UnsupportedClass;
        if (ident[std.elf.EI_DATA] != data_lsb) return error.UnsupportedEndian;
        if (ident[std.elf.EI_VERSION] != version_current) return error.UnsupportedVersion;

        const kind_raw = reader.intLittle(u16) catch return error.Truncated;
        const machine_raw = reader.intLittle(u16) catch return error.Truncated;
        const version = reader.intLittle(u32) catch return error.Truncated;
        if (version != version_current) return error.UnsupportedVersion;

        const entry = reader.intLittle(u64) catch return error.Truncated;
        const phoff = reader.intLittle(u64) catch return error.Truncated;
        const shoff = reader.intLittle(u64) catch return error.Truncated;
        const flags = reader.intLittle(u32) catch return error.Truncated;
        const ehsize = reader.intLittle(u16) catch return error.Truncated;
        if (ehsize != header_bytes) return error.BadHeader;

        const phentsize = reader.intLittle(u16) catch return error.Truncated;
        const phnum = reader.intLittle(u16) catch return error.Truncated;
        const shentsize = reader.intLittle(u16) catch return error.Truncated;
        const shnum = reader.intLittle(u16) catch return error.Truncated;
        const shstrndx = reader.intLittle(u16) catch return error.Truncated;
        std.debug.assert(reader.atEnd());

        return .{
            .type = @fromBackingInt(kind_raw),
            .machine = @fromBackingInt(machine_raw),
            .version = version,
            .entry = entry,
            .phoff = phoff,
            .shoff = shoff,
            .flags = flags,
            .ehsize = ehsize,
            .phentsize = phentsize,
            .phnum = phnum,
            .shentsize = shentsize,
            .shnum = shnum,
            .shstrndx = shstrndx,
            .osabi = ident[std.elf.EI_OSABI],
            .abi_version = ident[std.elf.EI_ABIVERSION],
        };
    }

    pub fn write(self: Header, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < header_bytes) return error.NoSpace;
        var writer = cursor.Write.init(buffer[0..header_bytes]);
        try writer.put(&magic);
        try writer.byte(class_64);
        try writer.byte(data_lsb);
        try writer.byte(version_current);
        try writer.byte(self.osabi);
        try writer.byte(self.abi_version);
        try writer.putZeros(7);
        try writer.intLittle(u16, @backingInt(self.type));
        try writer.intLittle(u16, @backingInt(self.machine));
        try writer.intLittle(u32, self.version);
        try writer.intLittle(u64, self.entry);
        try writer.intLittle(u64, self.phoff);
        try writer.intLittle(u64, self.shoff);
        try writer.intLittle(u32, self.flags);
        try writer.intLittle(u16, self.ehsize);
        const phentsize: u16 = if (self.phentsize != 0)
            self.phentsize
        else if (self.phnum != 0)
            program_header_bytes
        else
            0;
        try writer.intLittle(u16, phentsize);
        try writer.intLittle(u16, self.phnum);
        try writer.intLittle(u16, self.shentsize);
        try writer.intLittle(u16, self.shnum);
        try writer.intLittle(u16, self.shstrndx);
        std.debug.assert(writer.position() == header_bytes);
    }
};

pub const ProgramHeader = extern struct {
    kind: u32 = 0,
    flags: u32 = 0,
    offset: u64 = 0,
    vaddr: u64 = 0,
    paddr: u64 = 0,
    filesz: u64 = 0,
    memsz: u64 = 0,
    alignment: u64 = 0,

    pub fn parse(bytes: []const u8) Error!ProgramHeader {
        if (bytes.len < program_header_bytes) return error.Truncated;
        if (native_endian == .little) {
            var value: ProgramHeader = undefined;
            @memcpy(std.mem.asBytes(&value), bytes[0..program_header_bytes]);
            return value;
        }
        var reader = cursor.Read.init(bytes[0..program_header_bytes]);
        return .{
            .kind = reader.intLittle(u32) catch return error.Truncated,
            .flags = reader.intLittle(u32) catch return error.Truncated,
            .offset = reader.intLittle(u64) catch return error.Truncated,
            .vaddr = reader.intLittle(u64) catch return error.Truncated,
            .paddr = reader.intLittle(u64) catch return error.Truncated,
            .filesz = reader.intLittle(u64) catch return error.Truncated,
            .memsz = reader.intLittle(u64) catch return error.Truncated,
            .alignment = reader.intLittle(u64) catch return error.Truncated,
        };
    }

    pub fn write(self: ProgramHeader, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < program_header_bytes) return error.NoSpace;
        if (native_endian == .little) {
            @memcpy(buffer[0..program_header_bytes], std.mem.asBytes(&self));
            return;
        }
        var writer = cursor.Write.init(buffer[0..program_header_bytes]);
        try writer.intLittle(u32, self.kind);
        try writer.intLittle(u32, self.flags);
        try writer.intLittle(u64, self.offset);
        try writer.intLittle(u64, self.vaddr);
        try writer.intLittle(u64, self.paddr);
        try writer.intLittle(u64, self.filesz);
        try writer.intLittle(u64, self.memsz);
        try writer.intLittle(u64, self.alignment);
    }

    pub fn readable(self: ProgramHeader) bool {
        return (self.flags & std.elf.PF_R) != 0;
    }

    pub fn writable(self: ProgramHeader) bool {
        return (self.flags & std.elf.PF_W) != 0;
    }

    pub fn executable(self: ProgramHeader) bool {
        return (self.flags & std.elf.PF_X) != 0;
    }
};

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

    pub fn parse(bytes: []const u8) Error!SectionHeader {
        if (bytes.len < section_header_bytes) return error.Truncated;
        if (native_endian == .little) {
            var value: SectionHeader = undefined;
            @memcpy(std.mem.asBytes(&value), bytes[0..section_header_bytes]);
            return value;
        }
        var reader = cursor.Read.init(bytes[0..section_header_bytes]);
        return .{
            .name_offset = reader.intLittle(u32) catch return error.Truncated,
            .section_type = reader.intLittle(u32) catch return error.Truncated,
            .flags = reader.intLittle(u64) catch return error.Truncated,
            .address = reader.intLittle(u64) catch return error.Truncated,
            .offset = reader.intLittle(u64) catch return error.Truncated,
            .size = reader.intLittle(u64) catch return error.Truncated,
            .link = reader.intLittle(u32) catch return error.Truncated,
            .info = reader.intLittle(u32) catch return error.Truncated,
            .alignment = reader.intLittle(u64) catch return error.Truncated,
            .entry_size = reader.intLittle(u64) catch return error.Truncated,
        };
    }

    pub fn write(self: SectionHeader, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < section_header_bytes) return error.NoSpace;
        if (native_endian == .little) {
            @memcpy(buffer[0..section_header_bytes], std.mem.asBytes(&self));
            return;
        }
        var writer = cursor.Write.init(buffer[0..section_header_bytes]);
        try writer.intLittle(u32, self.name_offset);
        try writer.intLittle(u32, self.section_type);
        try writer.intLittle(u64, self.flags);
        try writer.intLittle(u64, self.address);
        try writer.intLittle(u64, self.offset);
        try writer.intLittle(u64, self.size);
        try writer.intLittle(u32, self.link);
        try writer.intLittle(u32, self.info);
        try writer.intLittle(u64, self.alignment);
        try writer.intLittle(u64, self.entry_size);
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

pub const SymbolRecord = extern struct {
    name_offset: u32 = 0,
    info: u8 = 0,
    other: u8 = 0,
    section_index: u16 = shn_undef,
    value: u64 = 0,
    size: u64 = 0,

    pub fn parse(bytes: []const u8) Error!SymbolRecord {
        if (bytes.len < symbol_bytes) return error.Truncated;
        if (native_endian == .little) {
            var value: SymbolRecord = undefined;
            @memcpy(std.mem.asBytes(&value), bytes[0..symbol_bytes]);
            return value;
        }
        var reader = cursor.Read.init(bytes[0..symbol_bytes]);
        return .{
            .name_offset = reader.intLittle(u32) catch return error.Truncated,
            .info = reader.byte() catch return error.Truncated,
            .other = reader.byte() catch return error.Truncated,
            .section_index = reader.intLittle(u16) catch return error.Truncated,
            .value = reader.intLittle(u64) catch return error.Truncated,
            .size = reader.intLittle(u64) catch return error.Truncated,
        };
    }

    pub fn write(self: SymbolRecord, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < symbol_bytes) return error.NoSpace;
        if (native_endian == .little) {
            @memcpy(buffer[0..symbol_bytes], std.mem.asBytes(&self));
            return;
        }
        var writer = cursor.Write.init(buffer[0..symbol_bytes]);
        try writer.intLittle(u32, self.name_offset);
        try writer.byte(self.info);
        try writer.byte(self.other);
        try writer.intLittle(u16, self.section_index);
        try writer.intLittle(u64, self.value);
        try writer.intLittle(u64, self.size);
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

pub const Rela = extern struct {
    offset: u64 = 0,
    info: u64 = 0,
    addend: i64 = 0,

    pub fn makeInfo(symbol_index: u32, relocation_type: u32) u64 {
        return (@as(u64, symbol_index) << 32) | relocation_type;
    }

    pub fn symbolIndex(self: Rela) u32 {
        return @intCast(self.info >> 32);
    }

    pub fn relocationType(self: Rela) u32 {
        return @truncate(self.info);
    }

    pub fn parse(bytes: []const u8) Error!Rela {
        if (bytes.len < rela_bytes) return error.Truncated;
        if (native_endian == .little) {
            var value: Rela = undefined;
            @memcpy(std.mem.asBytes(&value), bytes[0..rela_bytes]);
            return value;
        }
        var reader = cursor.Read.init(bytes[0..rela_bytes]);
        return .{
            .offset = reader.intLittle(u64) catch return error.Truncated,
            .info = reader.intLittle(u64) catch return error.Truncated,
            .addend = reader.intLittle(i64) catch return error.Truncated,
        };
    }

    pub fn write(self: Rela, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < rela_bytes) return error.NoSpace;
        if (native_endian == .little) {
            @memcpy(buffer[0..rela_bytes], std.mem.asBytes(&self));
            return;
        }
        var writer = cursor.Write.init(buffer[0..rela_bytes]);
        try writer.intLittle(u64, self.offset);
        try writer.intLittle(u64, self.info);
        try writer.intLittle(i64, self.addend);
    }
};

pub const Rel = extern struct {
    offset: u64 = 0,
    info: u64 = 0,

    pub fn makeInfo(symbol_index: u32, relocation_type: u32) u64 {
        return (@as(u64, symbol_index) << 32) | relocation_type;
    }

    pub fn symbolIndex(self: Rel) u32 {
        return @intCast(self.info >> 32);
    }

    pub fn relocationType(self: Rel) u32 {
        return @truncate(self.info);
    }

    pub fn parse(bytes: []const u8) Error!Rel {
        if (bytes.len < rel_bytes) return error.Truncated;
        if (native_endian == .little) {
            var value: Rel = undefined;
            @memcpy(std.mem.asBytes(&value), bytes[0..rel_bytes]);
            return value;
        }
        var reader = cursor.Read.init(bytes[0..rel_bytes]);
        return .{
            .offset = reader.intLittle(u64) catch return error.Truncated,
            .info = reader.intLittle(u64) catch return error.Truncated,
        };
    }

    pub fn write(self: Rel, buffer: []u8) cursor.WriteError!void {
        if (buffer.len < rel_bytes) return error.NoSpace;
        if (native_endian == .little) {
            @memcpy(buffer[0..rel_bytes], std.mem.asBytes(&self));
            return;
        }
        var writer = cursor.Write.init(buffer[0..rel_bytes]);
        try writer.intLittle(u64, self.offset);
        try writer.intLittle(u64, self.info);
    }
};

comptime {
    std.debug.assert(@sizeOf(ProgramHeader) == program_header_bytes);
    std.debug.assert(@sizeOf(SectionHeader) == section_header_bytes);
    std.debug.assert(@sizeOf(SymbolRecord) == symbol_bytes);
    std.debug.assert(@sizeOf(Rela) == rela_bytes);
    std.debug.assert(@sizeOf(Rel) == rel_bytes);
}
