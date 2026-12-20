const std = @import("std");
const root = @import("../../root.zig");
const format = @import("format.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const ehdr_size = format.ehdr_size;
const phdr_size = format.phdr_size;
const shdr_size = format.shdr_size;
const sym_size = format.sym_size;
const SectionHeader = format.SectionHeader;
const decodeSectionHeaders = format.decodeSectionHeaders;
const readSymbol = format.readSymbol;
const resolveSectionTable = format.resolveSectionTable;
const readU16 = format.readU16;
const readU32 = format.readU32;
const readU64 = format.readU64;
const sectionBytes = format.sectionBytes;
const stringFromTable = format.stringFromTable;
const symbolBindingIsExternalDefinition = format.symbolBindingIsExternalDefinition;

const sht_gnu_verdef: u32 = 0x6ffffffd;
const sht_gnu_versym: u32 = 0x6fffffff;
const ver_flg_base: u16 = 1;
const versym_hidden: u16 = 0x8000;
const versym_index_mask: u16 = 0x7fff;
const stt_common: u8 = 5;

pub const SharedSymbol = struct {
    name: []const u8,
    info: u8,
    size: u64,
    version: ?[]const u8 = null,

    pub fn binding(self: SharedSymbol) u8 {
        return self.info >> 4;
    }

    pub fn kind(self: SharedSymbol) u8 {
        return self.info & 0xf;
    }

    pub fn isObject(self: SharedSymbol) bool {
        return self.kind() == std.elf.STT_OBJECT or self.kind() == stt_common;
    }

    pub fn isTls(self: SharedSymbol) bool {
        return self.kind() == std.elf.STT_TLS;
    }
};

pub const SharedLibrary = struct {
    name: []const u8,
    input_index: usize,
    machine: std.elf.EM,
    soname: []const u8,
    symbols: []SharedSymbol,

    pub fn deinit(self: *SharedLibrary, allocator: Allocator) void {
        if (self.symbols.len != 0) allocator.free(self.symbols);
        self.* = undefined;
    }
};

pub fn isSharedObject(bytes: []const u8) bool {
    if (bytes.len < ehdr_size) return false;
    if (!std.mem.eql(u8, bytes[0..4], std.elf.MAGIC)) return false;
    if (bytes[std.elf.EI_CLASS] != std.elf.ELFCLASS64) return false;
    if (bytes[std.elf.EI_DATA] != std.elf.ELFDATA2LSB) return false;
    return readU16(bytes, 16) == @backingInt(std.elf.ET.DYN);
}

pub fn parseSharedLibrary(
    allocator: Allocator,
    input: model.Input,
    input_index: usize,
) model.Error!SharedLibrary {
    const bytes = input.bytes;
    if (bytes.len < ehdr_size) return error.InvalidElfHeader;
    if (!std.mem.eql(u8, bytes[0..4], std.elf.MAGIC)) return error.InvalidElfHeader;
    if (bytes[std.elf.EI_CLASS] != std.elf.ELFCLASS64) return error.UnsupportedFormat;
    if (bytes[std.elf.EI_DATA] != std.elf.ELFDATA2LSB) return error.UnsupportedFormat;
    if (readU16(bytes, 16) != @backingInt(std.elf.ET.DYN)) return error.UnsupportedOutputKind;
    const machine: std.elf.EM = switch (readU16(bytes, 18)) {
        @backingInt(std.elf.EM.X86_64) => .X86_64,
        @backingInt(std.elf.EM.AARCH64) => .AARCH64,
        else => return error.UnsupportedArchitecture,
    };

    const shoff = readU64(bytes, 40);
    const shentsize = readU16(bytes, 58);
    const raw_shnum = readU16(bytes, 60);
    const raw_shstrndx = readU16(bytes, 62);
    if (shentsize != shdr_size) return error.InvalidElfHeader;
    const section_table = resolveSectionTable(bytes, shoff, raw_shnum, raw_shstrndx) catch |err| switch (err) {
        error.MissingSection => return error.InvalidElfHeader,
        else => return err,
    };
    const shnum = section_table.shnum;

    const sections = try allocator.alloc(SectionHeader, shnum);
    defer allocator.free(sections);
    decodeSectionHeaders(bytes, shoff, sections);

    var dynsym_index: ?usize = null;
    var dynamic_index: ?usize = null;
    var versym_index: ?usize = null;
    var verdef_index: ?usize = null;
    for (sections, 0..) |section, index| {
        switch (section.section_type) {
            std.elf.SHT_DYNSYM => if (dynsym_index == null) {
                dynsym_index = index;
            },
            std.elf.SHT_DYNAMIC => if (dynamic_index == null) {
                dynamic_index = index;
            },
            sht_gnu_versym => if (versym_index == null) {
                versym_index = index;
            },
            sht_gnu_verdef => if (verdef_index == null) {
                verdef_index = index;
            },
            else => {},
        }
    }

    var dynstr: []const u8 = &.{};
    var symbols_list: std.ArrayListUnmanaged(SharedSymbol) = .empty;
    errdefer symbols_list.deinit(allocator);

    var verdef_names: std.AutoHashMapUnmanaged(u16, []const u8) = .{};
    defer verdef_names.deinit(allocator);

    if (verdef_index) |vd_idx| {
        const verdef_section = sections[vd_idx];
        if (verdef_section.link < sections.len) {
            const vd_strtab = try sectionBytes(bytes, sections[verdef_section.link]);
            const vd_bytes = try sectionBytes(bytes, verdef_section);
            try parseVerdefTable(allocator, vd_bytes, vd_strtab, &verdef_names);
        }
    }

    if (dynsym_index) |ds_idx| {
        const dynsym_section = sections[ds_idx];
        if (dynsym_section.entry_size != sym_size or dynsym_section.size % sym_size != 0) return error.InvalidObject;
        if (dynsym_section.link >= sections.len) return error.MissingStringTable;
        dynstr = try sectionBytes(bytes, sections[dynsym_section.link]);
        const dynsym_bytes = try sectionBytes(bytes, dynsym_section);
        const sym_count = dynsym_bytes.len / sym_size;

        const versym_bytes: ?[]const u8 = if (versym_index) |vs_idx| blk: {
            const vs_sec = sections[vs_idx];
            const vs_data = try sectionBytes(bytes, vs_sec);
            if (vs_data.len >= sym_count * 2) break :blk vs_data;
            break :blk null;
        } else null;

        try symbols_list.ensureTotalCapacity(allocator, sym_count);
        var sym_idx: usize = 1;
        while (sym_idx < sym_count) : (sym_idx += 1) {
            var sym = readSymbol(dynsym_bytes[sym_idx * sym_size ..][0..sym_size]);
            if (sym.isUndefined()) continue;
            if (!symbolBindingIsExternalDefinition(sym.binding())) continue;
            if (sym.name_offset == 0) continue;
            sym.name = try stringFromTable(dynstr, sym.name_offset);
            if (sym.name.len == 0) continue;

            var version: ?[]const u8 = null;
            if (versym_bytes) |vs_data| {
                const raw_vs = readU16(vs_data, sym_idx * 2);
                if ((raw_vs & versym_hidden) != 0) continue;
                const ver_ndx = raw_vs & versym_index_mask;
                if (ver_ndx >= 2) {
                    version = verdef_names.get(ver_ndx);
                }
            }

            var info = sym.info;
            if (sym.kind() == std.elf.STT_GNU_IFUNC) {
                info = format.elfSymbolInfo(sym.binding(), std.elf.STT_FUNC);
            }

            try symbols_list.append(allocator, .{
                .name = sym.name,
                .info = info,
                .size = sym.size,
                .version = version,
            });
        }
    }

    var soname: ?[]const u8 = null;
    if (dynamic_index) |dyn_idx| {
        const dyn_section = sections[dyn_idx];
        const dyn_strtab = if (dyn_section.link < sections.len)
            try sectionBytes(bytes, sections[dyn_section.link])
        else
            dynstr;
        const dyn_bytes = try sectionBytes(bytes, dyn_section);
        soname = parseSonameFromDynamic(dyn_bytes, dyn_strtab);
    } else {
        soname = parseSonameFromProgramHeaders(bytes, dynstr);
    }

    return .{
        .name = input.name,
        .input_index = input_index,
        .machine = machine,
        .soname = soname orelse std.fs.path.basename(input.name),
        .symbols = try symbols_list.toOwnedSlice(allocator),
    };
}

fn parseVerdefTable(
    allocator: Allocator,
    bytes: []const u8,
    strtab: []const u8,
    out: *std.AutoHashMapUnmanaged(u16, []const u8),
) model.Error!void {
    var offset: usize = 0;
    while (offset + 20 <= bytes.len) {
        const flags = readU16(bytes, offset + 2);
        const ndx = readU16(bytes, offset + 4);
        const cnt = readU16(bytes, offset + 6);
        const aux = readU32(bytes, offset + 12);
        const next = readU32(bytes, offset + 16);
        if ((flags & ver_flg_base) == 0 and cnt > 0 and ndx >= 2) {
            const aux_off = offset + aux;
            if (aux_off + 8 <= bytes.len) {
                const name_off = readU32(bytes, aux_off);
                const ver_name = stringFromTable(strtab, name_off) catch "";
                if (ver_name.len != 0) {
                    try out.put(allocator, ndx, ver_name);
                }
            }
        }
        if (next == 0) break;
        if (next > bytes.len - offset) break;
        offset += next;
    }
}

fn parseSonameFromDynamic(dyn_bytes: []const u8, strtab: []const u8) ?[]const u8 {
    if (strtab.len == 0) return null;
    var offset: usize = 0;
    while (offset + 16 <= dyn_bytes.len) : (offset += 16) {
        const tag = readU64(dyn_bytes, offset);
        const val = readU64(dyn_bytes, offset + 8);
        if (tag == std.elf.DT_NULL) break;
        if (tag == std.elf.DT_SONAME) {
            const str_off = std.math.cast(u32, val) orelse return null;
            return stringFromTable(strtab, str_off) catch null;
        }
    }
    return null;
}

fn parseSonameFromProgramHeaders(bytes: []const u8, strtab: []const u8) ?[]const u8 {
    if (strtab.len == 0) return null;
    const phoff = readU64(bytes, 32);
    const phentsize = readU16(bytes, 54);
    const phnum = readU16(bytes, 56);
    if (phentsize != phdr_size or phnum == 0) return null;
    const total = @as(u64, phnum) * phdr_size;
    if (phoff > bytes.len or total > bytes.len - phoff) return null;
    var index: usize = 0;
    while (index < phnum) : (index += 1) {
        const off: usize = @intCast(phoff + @as(u64, index) * phdr_size);
        if (readU32(bytes, off) != @backingInt(std.elf.PT.DYNAMIC)) continue;
        const p_offset = readU64(bytes, off + 8);
        const p_filesz = readU64(bytes, off + 32);
        if (p_offset > bytes.len or p_filesz > bytes.len - p_offset) return null;
        return parseSonameFromDynamic(bytes[@intCast(p_offset)..][0..@intCast(p_filesz)], strtab);
    }
    return null;
}
