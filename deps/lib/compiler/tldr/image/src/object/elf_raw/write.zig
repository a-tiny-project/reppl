const std = @import("std");
const elf_format = @import("elf");
const model = @import("model.zig");
const layout_plan = @import("layout.zig");

const Allocator = std.mem.Allocator;
const shdr_size = elf_format.section_header_bytes;
const sym_size = elf_format.symbol_bytes;
const rela_size = elf_format.rela_bytes;
const Description = model.Description;
const Error = model.Error;
const Layout = layout_plan.Layout;

pub fn write(description: Description, layout: Layout, out: []u8) void {
    std.debug.assert(out.len == layout.size);
    @memset(out, 0);

    (elf_format.Header{
        .type = description.header.type,
        .machine = description.header.machine,
        .entry = description.header.entry,
        .flags = description.header.flags,
        .phoff = 0,
        .phentsize = 0,
        .phnum = 0,
        .shoff = layout.shoff,
        .shentsize = shdr_size,
        .shnum = if (layout.shnum >= std.elf.SHN_LORESERVE) 0 else @intCast(layout.shnum),
        .shstrndx = if (layout.shstrtab_index >= std.elf.SHN_LORESERVE)
            elf_format.shn_xindex
        else
            @intCast(layout.shstrtab_index),
    }).write(out) catch unreachable;

    for (description.sections, 0..) |section, index| {
        copyInto(out, @intCast(layout.section_offsets[index]), section.bytes);
    }
    writeRelocations(description, layout, out);
    writeSymbols(description, layout, out);
    writeSectionHeaders(description, layout, out);
}

pub fn build(allocator: Allocator, description: Description) Error![]u8 {
    var layout = try Layout.plan(allocator, description);
    defer layout.deinit(allocator);
    const out = try allocator.alloc(u8, layout.size);
    write(description, layout, out);
    return out;
}

fn copyInto(buffer: []u8, offset: usize, bytes: []const u8) void {
    if (bytes.len == 0) return;
    @memcpy(buffer[offset..][0..bytes.len], bytes);
}

fn writeRelocations(description: Description, layout: Layout, out: []u8) void {
    var placed: usize = 0;
    for (description.sections, 0..) |_, index| {
        const count: usize = @intCast(layout.rela_counts[index]);
        if (count == 0) continue;
        const start: usize = @intCast(layout.rela_starts[index]);
        var slot: usize = 0;
        while (slot < count) : (slot += 1) {
            const relocation = description.relocations[@intCast(layout.order[placed + slot])];
            (elf_format.Rela{
                .offset = relocation.offset,
                .info = relocation.info(),
                .addend = relocation.addend,
            }).write(out[start + slot * rela_size ..][0..rela_size]) catch unreachable;
        }
        placed += count;
    }
    std.debug.assert(placed == layout.order.len);
}

fn writeSymbols(description: Description, layout: Layout, out: []u8) void {
    const table = out[@intCast(layout.symtab_offset)..];
    const names = out[@intCast(layout.strtab_offset)..];
    const shndx_table: ?[]u8 = if (layout.symtab_shndx_index != null)
        out[@intCast(layout.symtab_shndx_offset)..][0..@intCast(layout.symtab_shndx_size)]
    else
        null;
    (elf_format.SymbolRecord{}).write(table[0..sym_size]) catch unreachable;

    var cursor: usize = 1;
    for (description.symbols, 0..) |symbol, index| {
        var name_offset: u32 = 0;
        if (symbol.name.len != 0) {
            name_offset = @intCast(cursor);
            copyInto(names, cursor, symbol.name);
            cursor += symbol.name.len + 1;
        }
        const wire_shndx: u16 = if (symbol.needsExtendedSectionIndex()) blk: {
            const shndx_at = (index + 1) * 4;
            std.mem.writeInt(u32, shndx_table.?[shndx_at..][0..4], symbol.section_index, .little);
            break :blk elf_format.shn_xindex;
        } else @intCast(symbol.section_index);
        (elf_format.SymbolRecord{
            .name_offset = name_offset,
            .info = symbol.info(),
            .other = symbol.other,
            .section_index = wire_shndx,
            .value = symbol.value,
            .size = symbol.size,
        }).write(table[(index + 1) * sym_size ..][0..sym_size]) catch unreachable;
    }
    std.debug.assert(cursor == layout.strtab_size);
}

fn writeSectionHeaders(description: Description, layout: Layout, out: []u8) void {
    const table = out[@intCast(layout.shoff)..];
    const names = out[@intCast(layout.shstrtab_offset)..];
    (elf_format.SectionHeader{
        .size = if (layout.shnum >= std.elf.SHN_LORESERVE) layout.shnum else 0,
        .link = if (layout.shstrtab_index >= std.elf.SHN_LORESERVE) layout.shstrtab_index else 0,
    }).write(table[0..shdr_size]) catch unreachable;

    var cursor: usize = 1;
    for (description.sections, 0..) |section, index| {
        copyInto(names, cursor, section.name);
        (elf_format.SectionHeader{
            .name_offset = @intCast(cursor),
            .section_type = section.section_type,
            .flags = section.flags,
            .address = section.address,
            .offset = layout.section_offsets[index],
            .size = section.wireSize(),
            .link = sectionLink(section, layout),
            .info = section.info,
            .alignment = section.alignment,
            .entry_size = section.entry_size,
        }).write(table[(index + 1) * shdr_size ..][0..shdr_size]) catch unreachable;
        cursor += section.name.len + 1;
    }

    var rela_index: usize = description.sections.len + 1;
    for (description.sections, 0..) |section, index| {
        const count = layout.rela_counts[index];
        if (count == 0) continue;
        copyInto(names, cursor, layout_plan.rela_name_prefix);
        copyInto(names, cursor + layout_plan.rela_name_prefix.len, section.name);
        (elf_format.SectionHeader{
            .name_offset = @intCast(cursor),
            .section_type = std.elf.SHT_RELA,
            .offset = layout.rela_starts[index],
            .size = count * rela_size,
            .link = layout.symtab_index,
            .info = @intCast(index + 1),
            .alignment = 8,
            .entry_size = rela_size,
        }).write(table[rela_index * shdr_size ..][0..shdr_size]) catch unreachable;
        cursor += layout_plan.rela_name_prefix.len + section.name.len + 1;
        rela_index += 1;
    }
    std.debug.assert(rela_index == layout.symtab_index);

    writeTrailingHeaders(layout, table, names, cursor);
}

fn writeTrailingHeaders(layout: Layout, table: []u8, names: []u8, start: usize) void {
    var cursor = start;
    copyInto(names, cursor, layout_plan.symtab_name);
    (elf_format.SectionHeader{
        .name_offset = @intCast(cursor),
        .section_type = std.elf.SHT_SYMTAB,
        .offset = layout.symtab_offset,
        .size = layout.symtab_size,
        .link = layout.strtab_index,
        .info = layout.first_global,
        .alignment = 8,
        .entry_size = sym_size,
    }).write(table[@as(usize, layout.symtab_index) * shdr_size ..][0..shdr_size]) catch unreachable;
    cursor += layout_plan.symtab_name.len + 1;

    if (layout.symtab_shndx_index) |symtab_shndx_index| {
        copyInto(names, cursor, layout_plan.symtab_shndx_name);
        (elf_format.SectionHeader{
            .name_offset = @intCast(cursor),
            .section_type = std.elf.SHT_SYMTAB_SHNDX,
            .offset = layout.symtab_shndx_offset,
            .size = layout.symtab_shndx_size,
            .link = layout.symtab_index,
            .alignment = 4,
            .entry_size = 4,
        }).write(table[@as(usize, symtab_shndx_index) * shdr_size ..][0..shdr_size]) catch unreachable;
        cursor += layout_plan.symtab_shndx_name.len + 1;
    }

    copyInto(names, cursor, layout_plan.strtab_name);
    (elf_format.SectionHeader{
        .name_offset = @intCast(cursor),
        .section_type = std.elf.SHT_STRTAB,
        .offset = layout.strtab_offset,
        .size = layout.strtab_size,
        .alignment = 1,
    }).write(table[@as(usize, layout.strtab_index) * shdr_size ..][0..shdr_size]) catch unreachable;
    cursor += layout_plan.strtab_name.len + 1;

    copyInto(names, cursor, layout_plan.shstrtab_name);
    (elf_format.SectionHeader{
        .name_offset = @intCast(cursor),
        .section_type = std.elf.SHT_STRTAB,
        .offset = layout.shstrtab_offset,
        .size = layout.shstrtab_size,
        .alignment = 1,
    }).write(table[@as(usize, layout.shstrtab_index) * shdr_size ..][0..shdr_size]) catch unreachable;
    cursor += layout_plan.shstrtab_name.len + 1;
    std.debug.assert(cursor == layout.shstrtab_size);
}

fn sectionLink(section: model.Section, layout: Layout) u32 {
    if (section.section_type == std.elf.SHT_GROUP) return layout.symtab_index;
    return section.link;
}
