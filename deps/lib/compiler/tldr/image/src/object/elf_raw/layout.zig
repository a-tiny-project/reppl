const std = @import("std");
const elf_format = @import("elf");
const model = @import("model.zig");

const Allocator = std.mem.Allocator;
const ehdr_size = elf_format.header_bytes;
const shdr_size = elf_format.section_header_bytes;
const sym_size = elf_format.symbol_bytes;
const rela_size = elf_format.rela_bytes;
const Description = model.Description;
const Error = model.Error;
const Section = model.Section;
const Symbol = model.Symbol;

pub const rela_name_prefix = ".rela";
pub const symtab_name = ".symtab";
pub const symtab_shndx_name = ".symtab_shndx";
pub const strtab_name = ".strtab";
pub const shstrtab_name = ".shstrtab";

pub const fixed_section_count = 4;

const words_per_section = 3;

pub const Layout = struct {
    size: usize,
    shoff: u64,
    shnum: u32,
    symtab_index: u32,
    symtab_shndx_index: ?u32,
    strtab_index: u32,
    shstrtab_index: u32,
    first_global: u32,
    symtab_offset: u64,
    symtab_size: u64,
    symtab_shndx_offset: u64,
    symtab_shndx_size: u64,
    strtab_offset: u64,
    strtab_size: u64,
    shstrtab_offset: u64,
    shstrtab_size: u64,
    scratch: []u64,
    section_offsets: []u64,
    rela_counts: []u64,
    rela_starts: []u64,
    order: []u64,

    pub fn plan(allocator: Allocator, description: Description) Error!Layout {
        if (description.symbols.len >= std.math.maxInt(u32)) return error.TooManySymbols;
        for (description.sections) |section| try validateSection(section);
        const first_global = try firstGlobalIndex(description.symbols);

        var needs_symtab_shndx = false;
        for (description.symbols) |symbol| {
            if (symbol.needsExtendedSectionIndex()) {
                needs_symtab_shndx = true;
                break;
            }
        }

        const section_count = description.sections.len;
        const words = words_per_section * section_count + description.relocations.len;
        const scratch = try allocator.alloc(u64, words);
        errdefer allocator.free(scratch);
        const section_offsets = scratch[0..section_count];
        const rela_counts = scratch[section_count..][0..section_count];
        const rela_starts = scratch[2 * section_count ..][0..section_count];
        const order = scratch[words_per_section * section_count ..];
        const carved = section_offsets.len + rela_counts.len + rela_starts.len;
        std.debug.assert(carved + order.len == scratch.len);

        const relocated_sections =
            try countRelocations(description, rela_counts, rela_starts, order);

        const extra_sections: usize = if (needs_symtab_shndx) 1 else 0;
        const shnum_count = section_count + relocated_sections + fixed_section_count + extra_sections;
        if (shnum_count > std.math.maxInt(u32)) return error.TooManySections;
        const symtab_index: u32 = @intCast(1 + section_count + relocated_sections);
        const symtab_shndx_index: ?u32 = if (needs_symtab_shndx) symtab_index + 1 else null;
        const strtab_index: u32 = symtab_index + 1 + @as(u32, @intFromBool(needs_symtab_shndx));
        const shstrtab_index: u32 = strtab_index + 1;

        var offset = try placePayloads(description, section_offsets, rela_counts, rela_starts);
        offset = try alignForward(offset, 8);
        const symtab_offset = offset;
        const symtab_size = try mul(description.symbols.len + 1, sym_size);
        offset = try add(offset, symtab_size);

        var symtab_shndx_offset: u64 = 0;
        var symtab_shndx_size: u64 = 0;
        if (needs_symtab_shndx) {
            offset = try alignForward(offset, 4);
            symtab_shndx_offset = offset;
            symtab_shndx_size = try mul(description.symbols.len + 1, 4);
            offset = try add(offset, symtab_shndx_size);
        }

        const strtab_offset = offset;
        const strtab_size = try symbolNameTableSize(description.symbols);
        offset = try add(offset, strtab_size);

        const shstrtab_offset = offset;
        const shstrtab_size = try sectionNameTableSize(description.sections, rela_counts, needs_symtab_shndx);
        offset = try add(offset, shstrtab_size);

        const shoff = try alignForward(offset, 8);
        const total = try add(shoff, try mul(shnum_count, shdr_size));

        return .{
            .size = std.math.cast(usize, total) orelse return error.SizeOverflow,
            .shoff = shoff,
            .shnum = @intCast(shnum_count),
            .symtab_index = symtab_index,
            .symtab_shndx_index = symtab_shndx_index,
            .strtab_index = strtab_index,
            .shstrtab_index = shstrtab_index,
            .first_global = first_global,
            .symtab_offset = symtab_offset,
            .symtab_size = symtab_size,
            .symtab_shndx_offset = symtab_shndx_offset,
            .symtab_shndx_size = symtab_shndx_size,
            .strtab_offset = strtab_offset,
            .strtab_size = strtab_size,
            .shstrtab_offset = shstrtab_offset,
            .shstrtab_size = shstrtab_size,
            .scratch = scratch,
            .section_offsets = section_offsets,
            .rela_counts = rela_counts,
            .rela_starts = rela_starts,
            .order = order,
        };
    }

    pub fn deinit(self: *Layout, allocator: Allocator) void {
        allocator.free(self.scratch);
        self.* = undefined;
    }
};

fn placePayloads(
    description: Description,
    section_offsets: []u64,
    rela_counts: []const u64,
    rela_starts: []u64,
) Error!u64 {
    var offset: u64 = ehdr_size;
    for (description.sections, 0..) |section, index| {
        offset = try alignForward(offset, section.alignment);
        section_offsets[index] = offset;
        offset = try add(offset, section.fileSize());
    }
    for (rela_counts, 0..) |count, index| {
        if (count == 0) {
            rela_starts[index] = 0;
            continue;
        }
        offset = try alignForward(offset, 8);
        rela_starts[index] = offset;
        offset = try add(offset, try mul(count, rela_size));
    }
    return offset;
}

fn countRelocations(
    description: Description,
    rela_counts: []u64,
    rela_starts: []u64,
    order: []u64,
) Error!usize {
    @memset(rela_counts, 0);
    for (description.relocations) |relocation| {
        if (relocation.section == 0) return error.InvalidSectionIndex;
        const target = @as(usize, relocation.section);
        if (target > description.sections.len) return error.InvalidSectionIndex;
        rela_counts[relocation.section - 1] += 1;
    }

    var running: u64 = 0;
    var relocated_sections: usize = 0;
    for (rela_counts, 0..) |count, index| {
        rela_starts[index] = running;
        running += count;
        if (count != 0) relocated_sections += 1;
    }
    std.debug.assert(running == description.relocations.len);
    for (description.relocations, 0..) |relocation, index| {
        const target = relocation.section - 1;
        order[@intCast(rela_starts[target])] = index;
        rela_starts[target] += 1;
    }
    return relocated_sections;
}

fn validateSection(section: Section) Error!void {
    const aligned = section.alignment == 0 or std.math.isPowerOfTwo(section.alignment);
    if (!aligned) return error.InvalidAlignment;
    if (section.isNoBits()) {
        if (section.bytes.len != 0) return error.InvalidSize;
        return;
    }
    if (section.size != 0 and section.size != section.bytes.len) return error.InvalidSize;
}

fn firstGlobalIndex(symbols: []const Symbol) Error!u32 {
    var locals: usize = 0;
    var seen_global = false;
    for (symbols) |symbol| {
        if (!symbol.isLocal()) {
            seen_global = true;
            continue;
        }
        if (seen_global) return error.SymbolOrder;
        locals += 1;
    }
    return @intCast(1 + locals);
}

fn symbolNameTableSize(symbols: []const Symbol) Error!u64 {
    var size: u64 = 1;
    for (symbols) |symbol| {
        if (symbol.name.len == 0) continue;
        size = try add(size, try add(symbol.name.len, 1));
    }
    if (size > std.math.maxInt(u32)) return error.SizeOverflow;
    return size;
}

fn sectionNameTableSize(
    sections: []const Section,
    rela_counts: []const u64,
    needs_symtab_shndx: bool,
) Error!u64 {
    var size: u64 = 1;
    for (sections) |section| size = try add(size, try add(section.name.len, 1));
    for (sections, 0..) |section, index| {
        if (rela_counts[index] == 0) continue;
        size = try add(size, try add(rela_name_prefix.len + section.name.len, 1));
    }
    size = try add(size, symtab_name.len + 1);
    if (needs_symtab_shndx) size = try add(size, symtab_shndx_name.len + 1);
    size = try add(size, strtab_name.len + 1);
    size = try add(size, shstrtab_name.len + 1);
    if (size > std.math.maxInt(u32)) return error.SizeOverflow;
    return size;
}

fn add(left: u64, right: u64) Error!u64 {
    return std.math.add(u64, left, right) catch error.SizeOverflow;
}

fn mul(left: u64, right: u64) Error!u64 {
    return std.math.mul(u64, left, right) catch error.SizeOverflow;
}

fn alignForward(value: u64, alignment: u64) Error!u64 {
    if (alignment <= 1) return value;
    const mask = alignment - 1;
    return (try add(value, mask)) & ~mask;
}
