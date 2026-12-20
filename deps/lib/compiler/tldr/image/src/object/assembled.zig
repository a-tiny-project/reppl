const std = @import("std");
const root = @import("isa").@"asm";

const Allocator = std.mem.Allocator;
const Object = root.Object;
const RelocKind = root.RelocKind;

pub const EmitError = Allocator.Error || error{
    UnsupportedRelocation,
    TooManySections,
    TooManySymbols,
};

const Prepared = struct {
    sections: std.ArrayList(WorkSection) = .empty,
    symbols: std.ArrayList(WorkSymbol) = .empty,
    relocs: std.ArrayList(WorkReloc) = .empty,
};

const WorkSection = struct {
    name: []const u8,
    kind: root.SectionKind,
    flags: root.SectionFlags,
    alignment: u32,
    bytes: std.ArrayList(u8) = .empty,
    size: u64,
};

const WorkSymbol = struct {
    name: []const u8,
    section: ?u32,
    offset: u64,
    size: u64,
    binding: root.Binding,
    sym_type: root.SymbolType,
    defined: bool,
    is_absolute: bool,
};

const WorkReloc = struct {
    section: u32,
    offset: u64,
    symbol_name: []const u8,
    kind: RelocKind,
    addend: i64,
};

fn prepareObject(arena: Allocator, obj: *const Object, skip_gnu_notes: bool) EmitError!Prepared {
    var prep: Prepared = .{};
    const sec_remap = try arena.alloc(?u32, obj.sections.len);
    @memset(sec_remap, null);

    var text_idx: ?u32 = null;
    for (obj.sections, 0..) |sec, i| {
        if (skip_gnu_notes and sec.kind == .note and std.mem.startsWith(u8, sec.name, ".note.GNU-")) {
            continue;
        }
        const out_idx: u32 = @intCast(prep.sections.items.len);
        sec_remap[i] = out_idx;
        if (std.mem.eql(u8, sec.name, ".text")) text_idx = out_idx;
        var bytes: std.ArrayList(u8) = .empty;
        if (sec.flags.progbits and sec.bytes.len != 0) {
            try bytes.appendSlice(arena, sec.bytes);
        }
        try prep.sections.append(arena, .{
            .name = sec.name,
            .kind = sec.kind,
            .flags = sec.flags,
            .alignment = @max(sec.alignment, 1),
            .bytes = bytes,
            .size = sec.size,
        });
    }

    var sym_map: std.StringHashMapUnmanaged(usize) = .{};

    for (obj.symbols) |sym| {
        if (!sym.defined and sym.alias_of != null) {
            const target = sym.alias_of.?;
            const t_idx = text_idx orelse blk: {
                const idx: u32 = @intCast(prep.sections.items.len);
                try prep.sections.append(arena, .{
                    .name = ".text",
                    .kind = .text,
                    .flags = .{ .alloc = true, .exec = true, .progbits = true },
                    .alignment = 16,
                    .size = 0,
                });
                text_idx = idx;
                break :blk idx;
            };
            const tsec = &prep.sections.items[t_idx];
            if (obj.arch == .aarch64) {
                while ((tsec.size & 3) != 0) {
                    try tsec.bytes.append(arena, 0);
                    tsec.size += 1;
                }
            }
            const stub_off = tsec.size;
            switch (obj.arch) {
                .x86_64 => {
                    try tsec.bytes.appendSlice(arena, &.{ 0xe9, 0x00, 0x00, 0x00, 0x00 });
                    tsec.size += 5;
                    try prep.relocs.append(arena, .{
                        .section = t_idx,
                        .offset = stub_off + 1,
                        .symbol_name = target,
                        .kind = .x86_plt32,
                        .addend = -4,
                    });
                },
                .aarch64 => {
                    try tsec.bytes.appendSlice(arena, &.{ 0x00, 0x00, 0x00, 0x14 });
                    tsec.size += 4;
                    try prep.relocs.append(arena, .{
                        .section = t_idx,
                        .offset = stub_off,
                        .symbol_name = target,
                        .kind = .aarch64_branch26,
                        .addend = 0,
                    });
                },
            }
            const stub_size: u64 = if (obj.arch == .x86_64) 5 else 4;
            const out_sym_idx = prep.symbols.items.len;
            try prep.symbols.append(arena, .{
                .name = sym.name,
                .section = t_idx,
                .offset = stub_off,
                .size = stub_size,
                .binding = if (sym.binding == .local) .local else sym.binding,
                .sym_type = if (sym.sym_type == .none) .func else sym.sym_type,
                .defined = true,
                .is_absolute = false,
            });
            try sym_map.put(arena, sym.name, out_sym_idx);
            continue;
        }

        const mapped_sec: ?u32 = if (sym.section) |s| sec_remap[s] else null;
        if (sym.defined and !sym.is_absolute and mapped_sec == null) continue;
        const out_sym_idx = prep.symbols.items.len;
        try prep.symbols.append(arena, .{
            .name = sym.name,
            .section = mapped_sec,
            .offset = sym.offset,
            .size = sym.size,
            .binding = if (!sym.defined and sym.binding == .local) .global else sym.binding,
            .sym_type = sym.sym_type,
            .defined = sym.defined,
            .is_absolute = sym.is_absolute,
        });
        try sym_map.put(arena, sym.name, out_sym_idx);
    }

    for (obj.relocations) |rel| {
        const mapped_sec = sec_remap[rel.section] orelse continue;
        try prep.relocs.append(arena, .{
            .section = mapped_sec,
            .offset = rel.offset,
            .symbol_name = rel.symbol,
            .kind = rel.kind,
            .addend = rel.addend,
        });
    }

    for (prep.relocs.items) |rel| {
        if (!sym_map.contains(rel.symbol_name)) {
            const idx = prep.symbols.items.len;
            try prep.symbols.append(arena, .{
                .name = rel.symbol_name,
                .section = null,
                .offset = 0,
                .size = 0,
                .binding = .global,
                .sym_type = .none,
                .defined = false,
                .is_absolute = false,
            });
            try sym_map.put(arena, rel.symbol_name, idx);
        }
    }

    return prep;
}

pub fn emitElf(allocator: Allocator, obj: *const Object) EmitError![]u8 {
    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const prep = try prepareObject(arena, obj, false);
    const num_user_secs = prep.sections.items.len;

    const rela_counts = try arena.alloc(usize, num_user_secs);
    @memset(rela_counts, 0);
    for (prep.relocs.items) |rel| rela_counts[rel.section] += 1;

    var num_rela_secs: usize = 0;
    for (rela_counts) |c| {
        if (c != 0) num_rela_secs += 1;
    }

    const total_secs = 1 + num_user_secs + num_rela_secs + 3;
    if (total_secs >= 0xff00) return error.TooManySections;

    const symtab_shndx: u32 = @intCast(1 + num_user_secs + num_rela_secs);
    const strtab_shndx: u32 = symtab_shndx + 1;
    const shstrtab_shndx: u32 = symtab_shndx + 2;

    var shstrtab: std.ArrayList(u8) = .empty;
    try shstrtab.append(arena, 0);
    const user_sec_name_offs = try arena.alloc(u32, num_user_secs);
    for (prep.sections.items, 0..) |sec, i| {
        user_sec_name_offs[i] = @intCast(shstrtab.items.len);
        try shstrtab.appendSlice(arena, sec.name);
        try shstrtab.append(arena, 0);
    }
    const rela_sec_name_offs = try arena.alloc(u32, num_user_secs);
    @memset(rela_sec_name_offs, 0);
    for (prep.sections.items, 0..) |sec, i| {
        if (rela_counts[i] == 0) continue;
        rela_sec_name_offs[i] = @intCast(shstrtab.items.len);
        try shstrtab.appendSlice(arena, ".rela");
        try shstrtab.appendSlice(arena, sec.name);
        try shstrtab.append(arena, 0);
    }
    const symtab_name_off: u32 = @intCast(shstrtab.items.len);
    try shstrtab.appendSlice(arena, ".symtab\x00");
    const strtab_name_off: u32 = @intCast(shstrtab.items.len);
    try shstrtab.appendSlice(arena, ".strtab\x00");
    const shstrtab_name_off: u32 = @intCast(shstrtab.items.len);
    try shstrtab.appendSlice(arena, ".shstrtab\x00");

    var strtab: std.ArrayList(u8) = .empty;
    try strtab.append(arena, 0);

    const ElfSym = struct {
        st_name: u32,
        st_info: u8,
        st_other: u8,
        st_shndx: u16,
        st_value: u64,
        st_size: u64,
    };

    var elf_syms: std.ArrayList(ElfSym) = .empty;
    try elf_syms.append(arena, .{ .st_name = 0, .st_info = 0, .st_other = 0, .st_shndx = 0, .st_value = 0, .st_size = 0 });

    for (0..num_user_secs) |i| {
        try elf_syms.append(arena, .{
            .st_name = 0,
            .st_info = (@as(u8, std.elf.STB_LOCAL) << 4) | std.elf.STT_SECTION,
            .st_other = 0,
            .st_shndx = @intCast(i + 1),
            .st_value = 0,
            .st_size = 0,
        });
    }

    var sym_index_by_name: std.StringHashMapUnmanaged(u32) = .{};

    for (prep.symbols.items) |sym| {
        if (sym.binding != .local or !sym.defined) continue;
        const idx: u32 = @intCast(elf_syms.items.len);
        const name_off: u32 = @intCast(strtab.items.len);
        try strtab.appendSlice(arena, sym.name);
        try strtab.append(arena, 0);
        try elf_syms.append(arena, .{
            .st_name = name_off,
            .st_info = (@as(u8, std.elf.STB_LOCAL) << 4) | elfSymType(sym.sym_type),
            .st_other = 0,
            .st_shndx = if (sym.is_absolute) std.elf.SHN_ABS else @intCast(sym.section.? + 1),
            .st_value = sym.offset,
            .st_size = sym.size,
        });
        try sym_index_by_name.put(arena, sym.name, idx);
    }

    const first_global: u32 = @intCast(elf_syms.items.len);

    for (prep.symbols.items) |sym| {
        if (sym.binding == .local and sym.defined) continue;
        const idx: u32 = @intCast(elf_syms.items.len);
        const name_off: u32 = @intCast(strtab.items.len);
        try strtab.appendSlice(arena, sym.name);
        try strtab.append(arena, 0);
        const bind: u8 = switch (sym.binding) {
            .weak => std.elf.STB_WEAK,
            .global, .local => std.elf.STB_GLOBAL,
        };
        const shndx: u16 = if (!sym.defined)
            std.elf.SHN_UNDEF
        else if (sym.is_absolute)
            std.elf.SHN_ABS
        else
            @intCast(sym.section.? + 1);
        try elf_syms.append(arena, .{
            .st_name = name_off,
            .st_info = (bind << 4) | elfSymType(sym.sym_type),
            .st_other = 0,
            .st_shndx = shndx,
            .st_value = sym.offset,
            .st_size = sym.size,
        });
        try sym_index_by_name.put(arena, sym.name, idx);
    }

    var buf: std.ArrayList(u8) = .empty;
    try buf.appendNTimes(arena, 0, 64);

    const user_sec_offsets = try arena.alloc(u64, num_user_secs);
    for (prep.sections.items, 0..) |sec, i| {
        if (!sec.flags.progbits) {
            user_sec_offsets[i] = buf.items.len;
            continue;
        }
        try alignBuf(arena, &buf, sec.alignment);
        user_sec_offsets[i] = buf.items.len;
        try buf.appendSlice(arena, sec.bytes.items);
    }

    const rela_sec_offsets = try arena.alloc(u64, num_user_secs);
    @memset(rela_sec_offsets, 0);
    for (0..num_user_secs) |i| {
        if (rela_counts[i] == 0) continue;
        try alignBuf(arena, &buf, 8);
        rela_sec_offsets[i] = buf.items.len;
        for (prep.relocs.items) |rel| {
            if (rel.section != i) continue;
            const sym_idx = sym_index_by_name.get(rel.symbol_name) orelse return error.UnsupportedRelocation;
            const r_type = try elfRelocType(rel.kind);
            var entry: [24]u8 = undefined;
            std.mem.writeInt(u64, entry[0..8], rel.offset, .little);
            std.mem.writeInt(u64, entry[8..16], (@as(u64, sym_idx) << 32) | r_type, .little);
            std.mem.writeInt(i64, entry[16..24], rel.addend, .little);
            try buf.appendSlice(arena, &entry);
        }
    }

    try alignBuf(arena, &buf, 8);
    const symtab_off: u64 = buf.items.len;
    for (elf_syms.items) |s| {
        var rec: [24]u8 = undefined;
        std.mem.writeInt(u32, rec[0..4], s.st_name, .little);
        rec[4] = s.st_info;
        rec[5] = s.st_other;
        std.mem.writeInt(u16, rec[6..8], s.st_shndx, .little);
        std.mem.writeInt(u64, rec[8..16], s.st_value, .little);
        std.mem.writeInt(u64, rec[16..24], s.st_size, .little);
        try buf.appendSlice(arena, &rec);
    }
    const symtab_size: u64 = buf.items.len - symtab_off;

    const strtab_off: u64 = buf.items.len;
    try buf.appendSlice(arena, strtab.items);
    const shstrtab_off: u64 = buf.items.len;
    try buf.appendSlice(arena, shstrtab.items);

    try alignBuf(arena, &buf, 8);
    const shoff: u64 = buf.items.len;

    try appendShdr(arena, &buf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    for (prep.sections.items, 0..) |sec, i| {
        const sh_type: u32 = if (!sec.flags.progbits)
            std.elf.SHT_NOBITS
        else if (sec.kind == .note and !std.mem.eql(u8, sec.name, ".note.GNU-stack"))
            std.elf.SHT_NOTE
        else
            std.elf.SHT_PROGBITS;
        var sh_flags: u64 = 0;
        if (sec.flags.alloc) sh_flags |= std.elf.SHF_ALLOC;
        if (sec.flags.write) sh_flags |= std.elf.SHF_WRITE;
        if (sec.flags.exec) sh_flags |= std.elf.SHF_EXECINSTR;
        if (sec.flags.merge) sh_flags |= std.elf.SHF_MERGE;
        if (sec.flags.strings) sh_flags |= std.elf.SHF_STRINGS;
        try appendShdr(arena, &buf, user_sec_name_offs[i], sh_type, sh_flags, 0, user_sec_offsets[i], sec.size, 0, 0, sec.alignment, if (sec.flags.strings) 1 else 0);
    }
    for (0..num_user_secs) |i| {
        if (rela_counts[i] == 0) continue;
        try appendShdr(arena, &buf, rela_sec_name_offs[i], std.elf.SHT_RELA, std.elf.SHF_INFO_LINK, 0, rela_sec_offsets[i], rela_counts[i] * 24, symtab_shndx, @intCast(i + 1), 8, 24);
    }
    try appendShdr(arena, &buf, symtab_name_off, std.elf.SHT_SYMTAB, 0, 0, symtab_off, symtab_size, strtab_shndx, first_global, 8, 24);
    try appendShdr(arena, &buf, strtab_name_off, std.elf.SHT_STRTAB, 0, 0, strtab_off, strtab.items.len, 0, 0, 1, 0);
    try appendShdr(arena, &buf, shstrtab_name_off, std.elf.SHT_STRTAB, 0, 0, shstrtab_off, shstrtab.items.len, 0, 0, 1, 0);

    const hdr = buf.items[0..64];
    @memcpy(hdr[0..4], std.elf.MAGIC);
    hdr[4] = std.elf.ELFCLASS64;
    hdr[5] = std.elf.ELFDATA2LSB;
    hdr[6] = 1;
    std.mem.writeInt(u16, hdr[16..18], @backingInt(std.elf.ET.REL), .little);
    const machine: u16 = switch (obj.arch) {
        .x86_64 => @backingInt(std.elf.EM.X86_64),
        .aarch64 => @backingInt(std.elf.EM.AARCH64),
    };
    std.mem.writeInt(u16, hdr[18..20], machine, .little);
    std.mem.writeInt(u32, hdr[20..24], 1, .little);
    std.mem.writeInt(u64, hdr[40..48], shoff, .little);
    std.mem.writeInt(u16, hdr[52..54], 64, .little);
    std.mem.writeInt(u16, hdr[58..60], 64, .little);
    std.mem.writeInt(u16, hdr[60..62], @intCast(total_secs), .little);
    std.mem.writeInt(u16, hdr[62..64], @intCast(shstrtab_shndx), .little);

    return try allocator.dupe(u8, buf.items);
}

pub fn emitMachO(allocator: Allocator, obj: *const Object) EmitError![]u8 {
    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const prep = try prepareObject(arena, obj, true);
    const nsects = prep.sections.items.len;
    if (nsects > 255) return error.TooManySections;

    var sym_index_by_name: std.StringHashMapUnmanaged(u32) = .{};
    for (prep.symbols.items, 0..) |sym, i| {
        try sym_index_by_name.put(arena, sym.name, @intCast(i));
    }

    const seg_cmd_size: usize = 72 + nsects * 80;
    const symtab_cmd_size: usize = 24;
    const cmds_size: usize = seg_cmd_size + symtab_cmd_size;

    var buf: std.ArrayList(u8) = .empty;
    try buf.appendNTimes(arena, 0, 32 + cmds_size);

    const sec_addrs = try arena.alloc(u64, nsects);
    const sec_fileoffs = try arena.alloc(u32, nsects);
    var vm_cursor: u64 = 0;

    for (prep.sections.items, 0..) |sec, i| {
        const alignment: u64 = @max(sec.alignment, 1);
        vm_cursor = std.mem.alignForward(u64, vm_cursor, alignment);
        sec_addrs[i] = vm_cursor;
        vm_cursor += sec.size;
        if (!sec.flags.progbits) {
            sec_fileoffs[i] = 0;
        } else {
            try alignBuf(arena, &buf, @intCast(alignment));
            sec_fileoffs[i] = @intCast(buf.items.len);
            try buf.appendSlice(arena, sec.bytes.items);
        }
    }

    const sec_reloffs = try arena.alloc(u32, nsects);
    const sec_nrelocs = try arena.alloc(u32, nsects);
    @memset(sec_reloffs, 0);
    @memset(sec_nrelocs, 0);

    for (0..nsects) |i| {
        try alignBuf(arena, &buf, 4);
        const start_off: u32 = @intCast(buf.items.len);
        var count: u32 = 0;
        for (prep.relocs.items) |rel| {
            if (rel.section != i) continue;
            const sym_idx = sym_index_by_name.get(rel.symbol_name) orelse return error.UnsupportedRelocation;
            const mrel = try machoRelocSpec(obj.arch, rel.kind);
            if (obj.arch == .aarch64 and rel.addend != 0 and mrel.kind != 0) {
                const addend_bits: u24 = @bitCast(@as(i24, @intCast(rel.addend)));
                try appendMachOReloc(arena, &buf, @intCast(rel.offset), addend_bits, false, 2, false, 10);
                count += 1;
            } else if (mrel.kind == 0 and rel.addend != 0 and prep.sections.items[i].flags.progbits) {
                const file_at: usize = sec_fileoffs[i] + @as(usize, @intCast(rel.offset));
                if (mrel.length == 3) {
                    std.mem.writeInt(i64, buf.items[file_at..][0..8], rel.addend, .little);
                } else {
                    std.mem.writeInt(i32, buf.items[file_at..][0..4], @intCast(rel.addend), .little);
                }
            }
            try appendMachOReloc(arena, &buf, @intCast(rel.offset), sym_idx, mrel.pcrel, mrel.length, true, mrel.kind);
            count += 1;
        }
        if (count != 0) {
            sec_reloffs[i] = start_off;
            sec_nrelocs[i] = count;
        }
    }

    try alignBuf(arena, &buf, 8);
    const symoff: u32 = @intCast(buf.items.len);
    var strtab: std.ArrayList(u8) = .empty;
    try strtab.append(arena, 0);

    for (prep.symbols.items) |sym| {
        const strx: u32 = @intCast(strtab.items.len);
        try strtab.appendSlice(arena, sym.name);
        try strtab.append(arena, 0);

        const ext_bit: u8 = if (sym.binding != .local or !sym.defined) 0x01 else 0;
        const n_type: u8 = if (!sym.defined)
            (std.macho.N_UNDF | ext_bit)
        else if (sym.is_absolute)
            (std.macho.N_ABS | ext_bit)
        else
            (std.macho.N_SECT | ext_bit);
        const n_sect: u8 = if (!sym.defined or sym.is_absolute) 0 else @intCast(sym.section.? + 1);
        const n_desc: u16 = if (sym.binding == .weak and sym.defined) 0x0080 else 0;
        const n_value: u64 = if (!sym.defined)
            0
        else if (sym.is_absolute)
            sym.offset
        else
            sec_addrs[sym.section.?] + sym.offset;

        var rec: [16]u8 = undefined;
        std.mem.writeInt(u32, rec[0..4], strx, .little);
        rec[4] = n_type;
        rec[5] = n_sect;
        std.mem.writeInt(u16, rec[6..8], n_desc, .little);
        std.mem.writeInt(u64, rec[8..16], n_value, .little);
        try buf.appendSlice(arena, &rec);
    }

    const stroff: u32 = @intCast(buf.items.len);
    try buf.appendSlice(arena, strtab.items);

    const out = buf.items;
    std.mem.writeInt(u32, out[0..4], std.macho.MH_MAGIC_64, .little);
    const cputype: u32 = switch (obj.arch) {
        .x86_64 => @bitCast(std.macho.CPU_TYPE_X86_64),
        .aarch64 => @bitCast(std.macho.CPU_TYPE_ARM64),
    };
    std.mem.writeInt(u32, out[4..8], cputype, .little);
    std.mem.writeInt(u32, out[12..16], std.macho.MH_OBJECT, .little);
    std.mem.writeInt(u32, out[16..20], 2, .little);
    std.mem.writeInt(u32, out[20..24], @intCast(cmds_size), .little);

    std.mem.writeInt(u32, out[32..36], 0x19, .little);
    std.mem.writeInt(u32, out[36..40], @intCast(seg_cmd_size), .little);
    std.mem.writeInt(u64, out[32 + 32 ..][0..8], vm_cursor, .little);
    const data_start = 32 + cmds_size;
    std.mem.writeInt(u64, out[32 + 40 ..][0..8], data_start, .little);
    std.mem.writeInt(u64, out[32 + 48 ..][0..8], if (symoff > data_start) symoff - data_start else 0, .little);
    std.mem.writeInt(u32, out[32 + 56 ..][0..4], 7, .little);
    std.mem.writeInt(u32, out[32 + 60 ..][0..4], 7, .little);
    std.mem.writeInt(u32, out[32 + 64 ..][0..4], @intCast(nsects), .little);

    for (prep.sections.items, 0..) |sec, i| {
        const so = 32 + 72 + i * 80;
        const mapped = machoSectionNames(sec);
        @memcpy(out[so..][0..@min(mapped.sect.len, 16)], mapped.sect[0..@min(mapped.sect.len, 16)]);
        @memcpy(out[so + 16 ..][0..@min(mapped.seg.len, 16)], mapped.seg[0..@min(mapped.seg.len, 16)]);
        std.mem.writeInt(u64, out[so + 32 ..][0..8], sec_addrs[i], .little);
        std.mem.writeInt(u64, out[so + 40 ..][0..8], sec.size, .little);
        std.mem.writeInt(u32, out[so + 48 ..][0..4], sec_fileoffs[i], .little);
        const shift: u32 = @intCast(@ctz(@max(sec.alignment, 1)));
        std.mem.writeInt(u32, out[so + 52 ..][0..4], shift, .little);
        std.mem.writeInt(u32, out[so + 56 ..][0..4], sec_reloffs[i], .little);
        std.mem.writeInt(u32, out[so + 60 ..][0..4], sec_nrelocs[i], .little);
        std.mem.writeInt(u32, out[so + 64 ..][0..4], mapped.flags, .little);
    }

    const sym_cmd = 32 + seg_cmd_size;
    std.mem.writeInt(u32, out[sym_cmd..][0..4], 0x02, .little);
    std.mem.writeInt(u32, out[sym_cmd + 4 ..][0..4], 24, .little);
    std.mem.writeInt(u32, out[sym_cmd + 8 ..][0..4], symoff, .little);
    std.mem.writeInt(u32, out[sym_cmd + 12 ..][0..4], @intCast(prep.symbols.items.len), .little);
    std.mem.writeInt(u32, out[sym_cmd + 16 ..][0..4], stroff, .little);
    std.mem.writeInt(u32, out[sym_cmd + 20 ..][0..4], @intCast(strtab.items.len), .little);

    return try allocator.dupe(u8, out);
}

pub fn emitCoff(allocator: Allocator, obj: *const Object) EmitError![]u8 {
    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const prep = try prepareObject(arena, obj, true);
    const nsects = prep.sections.items.len;
    if (nsects > 0xffff) return error.TooManySections;

    var sym_index_by_name: std.StringHashMapUnmanaged(u32) = .{};
    for (prep.symbols.items, 0..) |sym, i| {
        try sym_index_by_name.put(arena, sym.name, @intCast(i));
    }

    var strtab: std.ArrayList(u8) = .empty;
    try strtab.appendNTimes(arena, 0, 4);

    const sec_names = try arena.alloc([8]u8, nsects);
    for (prep.sections.items, 0..) |sec, i| {
        const mapped = if (std.mem.eql(u8, sec.name, ".rodata")) ".rdata" else sec.name;
        sec_names[i] = try coffSectionName(arena, &strtab, mapped);
    }

    const header_len: usize = 20 + nsects * 40;
    var buf: std.ArrayList(u8) = .empty;
    try buf.appendNTimes(arena, 0, header_len);

    const sec_fileoffs = try arena.alloc(u32, nsects);
    const sec_reloffs = try arena.alloc(u32, nsects);
    const sec_nrelocs = try arena.alloc(u16, nsects);
    @memset(sec_fileoffs, 0);
    @memset(sec_reloffs, 0);
    @memset(sec_nrelocs, 0);

    for (prep.sections.items, 0..) |sec, i| {
        if (!sec.flags.progbits or sec.bytes.items.len == 0) continue;
        try alignBuf(arena, &buf, 4);
        sec_fileoffs[i] = @intCast(buf.items.len);
        try buf.appendSlice(arena, sec.bytes.items);
    }

    for (0..nsects) |i| {
        try alignBuf(arena, &buf, 4);
        const start_off: u32 = @intCast(buf.items.len);
        var count: u32 = 0;
        for (prep.relocs.items) |rel| {
            if (rel.section != i) continue;
            const sym_idx = sym_index_by_name.get(rel.symbol_name) orelse return error.UnsupportedRelocation;
            const crel = try coffRelocSpec(obj.arch, rel.kind, rel.addend);
            if (prep.sections.items[i].flags.progbits and crel.in_place != 0) {
                const file_at: usize = sec_fileoffs[i] + @as(usize, @intCast(rel.offset));
                if (crel.width == 8) {
                    const prev = std.mem.readInt(i64, buf.items[file_at..][0..8], .little);
                    std.mem.writeInt(i64, buf.items[file_at..][0..8], prev + crel.in_place, .little);
                } else if (crel.width == 4) {
                    const prev = std.mem.readInt(i32, buf.items[file_at..][0..4], .little);
                    std.mem.writeInt(i32, buf.items[file_at..][0..4], prev + @as(i32, @intCast(crel.in_place)), .little);
                }
            }
            var rec: [10]u8 = undefined;
            std.mem.writeInt(u32, rec[0..4], @intCast(rel.offset), .little);
            std.mem.writeInt(u32, rec[4..8], sym_idx, .little);
            std.mem.writeInt(u16, rec[8..10], crel.kind, .little);
            try buf.appendSlice(arena, &rec);
            count += 1;
        }
        if (count > 0xffff) return error.TooManySymbols;
        if (count != 0) {
            sec_reloffs[i] = start_off;
            sec_nrelocs[i] = @intCast(count);
        }
    }

    try alignBuf(arena, &buf, 4);
    const symtab_off: u32 = @intCast(buf.items.len);
    for (prep.symbols.items) |sym| {
        var rec: [18]u8 = @splat(0);
        if (sym.name.len <= 8) {
            @memcpy(rec[0..sym.name.len], sym.name);
        } else {
            const off: u32 = @intCast(strtab.items.len);
            try strtab.appendSlice(arena, sym.name);
            try strtab.append(arena, 0);
            std.mem.writeInt(u32, rec[4..8], off, .little);
        }
        const value: u32 = if (!sym.defined) 0 else @truncate(sym.offset);
        const section_number: i16 = if (!sym.defined)
            0
        else if (sym.is_absolute)
            -1
        else
            @intCast(sym.section.? + 1);
        const sym_type: u16 = if (sym.sym_type == .func) 0x20 else 0;
        const storage_class: u8 = if (sym.binding != .local or !sym.defined)
            @backingInt(std.coff.StorageClass.EXTERNAL)
        else
            @backingInt(std.coff.StorageClass.STATIC);
        std.mem.writeInt(u32, rec[8..12], value, .little);
        std.mem.writeInt(i16, rec[12..14], section_number, .little);
        std.mem.writeInt(u16, rec[14..16], sym_type, .little);
        rec[16] = storage_class;
        rec[17] = 0;
        try buf.appendSlice(arena, &rec);
    }

    std.mem.writeInt(u32, strtab.items[0..4], @intCast(strtab.items.len), .little);
    try buf.appendSlice(arena, strtab.items);

    const out = buf.items;
    const machine: u16 = switch (obj.arch) {
        .x86_64 => @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64),
        .aarch64 => @backingInt(std.coff.IMAGE.FILE.MACHINE.ARM64),
    };
    std.mem.writeInt(u16, out[0..2], machine, .little);
    std.mem.writeInt(u16, out[2..4], @intCast(nsects), .little);
    std.mem.writeInt(u32, out[8..12], symtab_off, .little);
    std.mem.writeInt(u32, out[12..16], @intCast(prep.symbols.items.len), .little);
    std.mem.writeInt(u16, out[16..18], 0, .little);
    std.mem.writeInt(u16, out[18..20], 0, .little);

    for (prep.sections.items, 0..) |sec, i| {
        const so = 20 + i * 40;
        @memcpy(out[so..][0..8], &sec_names[i]);
        std.mem.writeInt(u32, out[so + 16 ..][0..4], @intCast(sec.size), .little);
        std.mem.writeInt(u32, out[so + 20 ..][0..4], sec_fileoffs[i], .little);
        std.mem.writeInt(u32, out[so + 24 ..][0..4], sec_reloffs[i], .little);
        std.mem.writeInt(u16, out[so + 32 ..][0..2], sec_nrelocs[i], .little);
        std.mem.writeInt(u32, out[so + 36 ..][0..4], coffSectionFlags(sec), .little);
    }

    return try allocator.dupe(u8, out);
}

fn coffSectionName(arena: Allocator, strtab: *std.ArrayList(u8), name: []const u8) Allocator.Error![8]u8 {
    var out: [8]u8 = @splat(0);
    if (name.len <= 8) {
        @memcpy(out[0..name.len], name);
        return out;
    }
    const off: u32 = @intCast(strtab.items.len);
    try strtab.appendSlice(arena, name);
    try strtab.append(arena, 0);
    const formatted = std.fmt.bufPrint(&out, "/{d}", .{off}) catch unreachable;
    _ = formatted;
    return out;
}

fn coffSectionFlags(sec: WorkSection) u32 {
    var flags: u32 = if (sec.kind == .text or sec.flags.exec)
        0x6000_0020
    else if (!sec.flags.progbits or sec.kind == .bss)
        0xc000_0080
    else if (sec.flags.write)
        0xc000_0040
    else
        0x4000_0040;
    const align_val: u32 = @min(@max(sec.alignment, 1), 8192);
    const encoded: u32 = @as(u32, @ctz(align_val)) + 1;
    flags |= (encoded & 0xf) << 20;
    return flags;
}

fn coffRelocSpec(arch: root.Arch, kind: RelocKind, addend: i64) EmitError!struct { kind: u16, width: u8, in_place: i64 } {
    return switch (arch) {
        .x86_64 => switch (kind) {
            .x86_pc32, .x86_plt32, .x86_rip_disp32 => .{ .kind = @backingInt(std.coff.IMAGE.REL.AMD64.REL32), .width = 4, .in_place = addend + 4 },
            .x86_abs64 => .{ .kind = @backingInt(std.coff.IMAGE.REL.AMD64.ADDR64), .width = 8, .in_place = addend },
            .x86_abs32, .x86_abs32s => .{ .kind = @backingInt(std.coff.IMAGE.REL.AMD64.ADDR32), .width = 4, .in_place = addend },
            else => error.UnsupportedRelocation,
        },
        .aarch64 => switch (kind) {
            .aarch64_branch26, .aarch64_call26 => .{ .kind = @backingInt(std.coff.IMAGE.REL.ARM64.BRANCH26), .width = 0, .in_place = 0 },
            .aarch64_adr_prel_pg_hi21 => .{ .kind = @backingInt(std.coff.IMAGE.REL.ARM64.PAGEBASE_REL21), .width = 0, .in_place = 0 },
            .aarch64_add_abs_lo12_nc => .{ .kind = @backingInt(std.coff.IMAGE.REL.ARM64.PAGEOFFSET_12A), .width = 0, .in_place = 0 },
            .aarch64_ldst8_abs_lo12_nc,
            .aarch64_ldst16_abs_lo12_nc,
            .aarch64_ldst32_abs_lo12_nc,
            .aarch64_ldst64_abs_lo12_nc,
            .aarch64_ldst128_abs_lo12_nc,
            => .{ .kind = @backingInt(std.coff.IMAGE.REL.ARM64.PAGEOFFSET_12L), .width = 0, .in_place = 0 },
            .aarch64_abs64 => .{ .kind = @backingInt(std.coff.IMAGE.REL.ARM64.ADDR64), .width = 8, .in_place = addend },
            .aarch64_abs32 => .{ .kind = @backingInt(std.coff.IMAGE.REL.ARM64.ADDR32), .width = 4, .in_place = addend },
            else => error.UnsupportedRelocation,
        },
    };
}

fn machoSectionNames(sec: WorkSection) struct { seg: []const u8, sect: []const u8, flags: u32 } {
    if (sec.kind == .text or sec.flags.exec) {
        return .{ .seg = "__TEXT", .sect = "__text", .flags = 0x8000_0400 };
    }
    if (sec.kind == .rodata or (!sec.flags.write and sec.flags.progbits)) {
        return .{ .seg = "__TEXT", .sect = "__const", .flags = 0 };
    }
    if (!sec.flags.progbits or sec.kind == .bss) {
        return .{ .seg = "__DATA", .sect = "__bss", .flags = 1 };
    }
    return .{ .seg = "__DATA", .sect = "__data", .flags = 0 };
}

fn machoRelocSpec(arch: root.Arch, kind: RelocKind) EmitError!struct { kind: u4, pcrel: bool, length: u2 } {
    return switch (arch) {
        .aarch64 => switch (kind) {
            .aarch64_branch26, .aarch64_call26 => .{ .kind = 2, .pcrel = true, .length = 2 },
            .aarch64_adr_prel_pg_hi21 => .{ .kind = 3, .pcrel = true, .length = 2 },
            .aarch64_add_abs_lo12_nc,
            .aarch64_ldst8_abs_lo12_nc,
            .aarch64_ldst16_abs_lo12_nc,
            .aarch64_ldst32_abs_lo12_nc,
            .aarch64_ldst64_abs_lo12_nc,
            .aarch64_ldst128_abs_lo12_nc,
            => .{ .kind = 4, .pcrel = false, .length = 2 },
            .aarch64_adr_got_page => .{ .kind = 5, .pcrel = true, .length = 2 },
            .aarch64_ld64_got_lo12_nc => .{ .kind = 6, .pcrel = false, .length = 2 },
            .aarch64_abs64 => .{ .kind = 0, .pcrel = false, .length = 3 },
            .aarch64_abs32 => .{ .kind = 0, .pcrel = false, .length = 2 },
            else => error.UnsupportedRelocation,
        },
        .x86_64 => switch (kind) {
            .x86_plt32 => .{ .kind = 2, .pcrel = true, .length = 2 },
            .x86_pc32, .x86_rip_disp32 => .{ .kind = 1, .pcrel = true, .length = 2 },
            .x86_gotpcrel => .{ .kind = 4, .pcrel = true, .length = 2 },
            .x86_abs64 => .{ .kind = 0, .pcrel = false, .length = 3 },
            .x86_abs32, .x86_abs32s => .{ .kind = 0, .pcrel = false, .length = 2 },
            else => error.UnsupportedRelocation,
        },
    };
}

fn appendMachOReloc(arena: Allocator, buf: *std.ArrayList(u8), address: i32, symnum: u32, pcrel: bool, length: u2, external: bool, kind: u4) Allocator.Error!void {
    var rec: [8]u8 = undefined;
    std.mem.writeInt(i32, rec[0..4], address, .little);
    const info: u32 = (symnum & 0x00ff_ffff) |
        (@as(u32, @intFromBool(pcrel)) << 24) |
        (@as(u32, length) << 25) |
        (@as(u32, @intFromBool(external)) << 27) |
        (@as(u32, kind) << 28);
    std.mem.writeInt(u32, rec[4..8], info, .little);
    try buf.appendSlice(arena, &rec);
}

fn elfSymType(t: root.SymbolType) u8 {
    return switch (t) {
        .none => std.elf.STT_NOTYPE,
        .func => std.elf.STT_FUNC,
        .object => std.elf.STT_OBJECT,
    };
}

fn elfRelocType(kind: RelocKind) EmitError!u32 {
    return switch (kind) {
        .x86_pc32, .x86_rip_disp32 => @backingInt(std.elf.R_X86_64.PC32),
        .x86_plt32 => @backingInt(std.elf.R_X86_64.PLT32),
        .x86_gotpcrel => @backingInt(std.elf.R_X86_64.GOTPCREL),
        .x86_abs64 => @backingInt(std.elf.R_X86_64.@"64"),
        .x86_abs32 => @backingInt(std.elf.R_X86_64.@"32"),
        .x86_abs32s => @backingInt(std.elf.R_X86_64.@"32S"),
        .aarch64_branch26 => @backingInt(std.elf.R_AARCH64.JUMP26),
        .aarch64_call26 => @backingInt(std.elf.R_AARCH64.CALL26),
        .aarch64_condbr19 => @backingInt(std.elf.R_AARCH64.CONDBR19),
        .aarch64_adr_prel_lo21 => @backingInt(std.elf.R_AARCH64.ADR_PREL_LO21),
        .aarch64_adr_prel_pg_hi21 => @backingInt(std.elf.R_AARCH64.ADR_PREL_PG_HI21),
        .aarch64_add_abs_lo12_nc => @backingInt(std.elf.R_AARCH64.ADD_ABS_LO12_NC),
        .aarch64_ldst8_abs_lo12_nc => @backingInt(std.elf.R_AARCH64.LDST8_ABS_LO12_NC),
        .aarch64_ldst16_abs_lo12_nc => @backingInt(std.elf.R_AARCH64.LDST16_ABS_LO12_NC),
        .aarch64_ldst32_abs_lo12_nc => @backingInt(std.elf.R_AARCH64.LDST32_ABS_LO12_NC),
        .aarch64_ldst64_abs_lo12_nc => @backingInt(std.elf.R_AARCH64.LDST64_ABS_LO12_NC),
        .aarch64_ldst128_abs_lo12_nc => @backingInt(std.elf.R_AARCH64.LDST128_ABS_LO12_NC),
        .aarch64_adr_got_page => @backingInt(std.elf.R_AARCH64.ADR_GOT_PAGE),
        .aarch64_ld64_got_lo12_nc => @backingInt(std.elf.R_AARCH64.LD64_GOT_LO12_NC),
        .aarch64_abs64 => @backingInt(std.elf.R_AARCH64.ABS64),
        .aarch64_abs32 => @backingInt(std.elf.R_AARCH64.ABS32),
    };
}

fn alignBuf(arena: Allocator, buf: *std.ArrayList(u8), alignment: u32) Allocator.Error!void {
    const a: usize = @max(alignment, 1);
    const rem = buf.items.len & (a - 1);
    if (rem != 0) try buf.appendNTimes(arena, 0, a - rem);
}

fn appendShdr(
    arena: Allocator,
    buf: *std.ArrayList(u8),
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
) Allocator.Error!void {
    var rec: [64]u8 = undefined;
    std.mem.writeInt(u32, rec[0..4], sh_name, .little);
    std.mem.writeInt(u32, rec[4..8], sh_type, .little);
    std.mem.writeInt(u64, rec[8..16], sh_flags, .little);
    std.mem.writeInt(u64, rec[16..24], sh_addr, .little);
    std.mem.writeInt(u64, rec[24..32], sh_offset, .little);
    std.mem.writeInt(u64, rec[32..40], sh_size, .little);
    std.mem.writeInt(u32, rec[40..44], sh_link, .little);
    std.mem.writeInt(u32, rec[44..48], sh_info, .little);
    std.mem.writeInt(u64, rec[48..56], sh_addralign, .little);
    std.mem.writeInt(u64, rec[56..64], sh_entsize, .little);
    try buf.appendSlice(arena, &rec);
}
