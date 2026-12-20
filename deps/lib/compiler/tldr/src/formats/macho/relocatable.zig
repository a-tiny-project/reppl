const std = @import("std");
const root = @import("../../root.zig");
const macho = @import("root.zig");

const Allocator = std.mem.Allocator;
const Error = root.Error;

const header_size: u64 = @sizeOf(std.macho.mach_header_64);
const segment_command_64_size: u64 = @sizeOf(std.macho.segment_command_64);
const section_64_size: u64 = @sizeOf(std.macho.section_64);
const symtab_command_size: u64 = @sizeOf(std.macho.symtab_command);
const nlist_64_size: u64 = @sizeOf(std.macho.nlist_64);
const relocation_info_size: u64 = @sizeOf(std.macho.relocation_info);

const n_stab: u8 = std.macho.N_STAB;
const n_type_mask: u8 = std.macho.N_TYPE;
const n_undf: u8 = std.macho.N_UNDF;
const n_abs: u8 = std.macho.N_ABS;
const n_sect: u8 = std.macho.N_SECT;
const n_weak_def: u16 = 0x0080;

const s_zerofill: u32 = 0x1;
const s_gb_zerofill: u32 = 0xc;
const s_thread_local_zerofill: u32 = 0x12;

const arm64_subtractor: u8 = @intCast(@backingInt(std.macho.reloc_type_arm64.ARM64_RELOC_SUBTRACTOR));
const x86_64_subtractor: u8 = @intCast(@backingInt(std.macho.reloc_type_x86_64.X86_64_RELOC_SUBTRACTOR));

const OutReloc = struct {
    address: i32,
    symbol_number: u32,
    pc_relative: bool,
    length: u8,
    external: bool,
    kind: u8,
};

const OutSec = struct {
    segment_name: []const u8,
    name: []const u8,
    flags: u32,
    alignment_shift: u32,
    zerofill: bool,
    bytes: std.ArrayListUnmanaged(u8) = .empty,
    relocs: std.ArrayListUnmanaged(OutReloc) = .empty,
    size: u64 = 0,
    address: u64 = 0,
    file_offset: u32 = 0,
    relocation_offset: u32 = 0,
};

const SecMapEntry = struct {
    out_idx: ?u8 = null,
    base_offset: u64 = 0,
};

const OutSym = struct {
    name: []const u8,
    str_offset: u32 = 0,
    kind: u8,
    section_index: u8,
    desc: u16,
    value: u64,
};

const GlobalRank = enum(u8) {
    undef = 0,
    common = 1,
    weak_def = 2,
    strong_def = 3,
};

const GlobalEntry = struct {
    global_idx: u32,
    rank: GlobalRank,
    common_size: u64,
};

pub fn linkRelocatable(
    allocator: Allocator,
    inputs: []const root.Input,
    options: root.LinkOptions,
) Error!root.LinkedImage {
    if (options.diagnostics) |diagnostics| diagnostics.clear();
    if (options.target.object_format != .macho or
        options.target.endianness != .little or
        options.target.pointer_width_bits != 64)
    {
        return error.UnsupportedArchitecture;
    }
    if (options.target.architecture != .aarch64 and options.target.architecture != .x86_64) {
        return error.UnsupportedArchitecture;
    }
    if (inputs.len == 0) return error.NoAllocSections;

    var scratch_state = std.heap.ArenaAllocator.init(allocator);
    defer scratch_state.deinit();
    const scratch = scratch_state.allocator();

    var manifest_builder = try root.incremental.Builder.init(allocator, options);
    errdefer manifest_builder.deinit();
    for (inputs) |input| try manifest_builder.addInput(input);

    const parsed = try scratch.alloc(macho.Object, inputs.len);
    for (inputs, parsed) |input, *dst| {
        if (root.archive.isArchive(input.bytes)) return error.UnsupportedFormat;
        dst.* = try macho.parseObject(scratch, input.bytes);
        if (dst.target.object_format != .macho) return error.UnsupportedFormat;
        if (dst.target.architecture != options.target.architecture) return error.UnsupportedArchitecture;
    }

    var out_secs = std.ArrayListUnmanaged(OutSec).empty;
    const sec_maps = try scratch.alloc([]SecMapEntry, parsed.len);

    for (parsed, 0..) |obj, oi| {
        sec_maps[oi] = try scratch.alloc(SecMapEntry, obj.sections.len);
        @memset(sec_maps[oi], .{});
        for (obj.sections, 0..) |sec, si| {
            if (sec.alignment_shift > 28) return error.InvalidAlignment;
            const zerofill = isZerofill(sec.flags);
            var target_idx: ?u8 = null;
            for (out_secs.items, 0..) |existing, ei| {
                if (std.mem.eql(u8, existing.segment_name, sec.segment_name) and
                    std.mem.eql(u8, existing.name, sec.name) and
                    existing.flags == sec.flags)
                {
                    target_idx = @intCast(ei);
                    break;
                }
            }
            const out_idx: u8 = target_idx orelse blk: {
                if (out_secs.items.len >= 255) return error.TooManySections;
                const idx: u8 = @intCast(out_secs.items.len);
                try out_secs.append(scratch, .{
                    .segment_name = sec.segment_name,
                    .name = sec.name,
                    .flags = sec.flags,
                    .alignment_shift = sec.alignment_shift,
                    .zerofill = zerofill,
                });
                break :blk idx;
            };
            var dst = &out_secs.items[out_idx];
            if (sec.alignment_shift > dst.alignment_shift) dst.alignment_shift = sec.alignment_shift;
            const al = @as(u64, 1) << @intCast(sec.alignment_shift);
            const base = try alignForward(dst.size, al);
            if (!zerofill) {
                if (base > dst.bytes.items.len) {
                    const pad = try checkedUsize(base - dst.bytes.items.len);
                    try dst.bytes.appendNTimes(scratch, 0, pad);
                }
                if (sec.size != 0) {
                    const off = try checkedUsize(sec.offset);
                    const len = try checkedUsize(sec.size);
                    if (off > inputs[oi].bytes.len or len > inputs[oi].bytes.len - off) return error.InvalidRange;
                    try dst.bytes.appendSlice(scratch, inputs[oi].bytes[off..][0..len]);
                }
                dst.size = dst.bytes.items.len;
            } else {
                dst.size = try checkedAddU64(base, sec.size);
            }
            sec_maps[oi][si] = .{ .out_idx = out_idx, .base_offset = base };
        }
    }

    var virtual_cursor: u64 = 0;
    for (out_secs.items) |*sec| {
        const al = @as(u64, 1) << @intCast(sec.alignment_shift);
        virtual_cursor = try alignForward(virtual_cursor, al);
        sec.address = virtual_cursor;
        virtual_cursor = try checkedAddU64(virtual_cursor, sec.size);
    }

    const sym_maps = try scratch.alloc([]u32, parsed.len);
    for (parsed, 0..) |obj, oi| {
        sym_maps[oi] = try scratch.alloc(u32, obj.symbols.len);
        @memset(sym_maps[oi], 0);
    }

    var out_syms = std.ArrayListUnmanaged(OutSym).empty;

    for (parsed, 0..) |obj, oi| {
        for (obj.symbols, 0..) |sym, si| {
            if (sym.external) continue;
            var out_sect: u8 = sym.section_index;
            var out_val: u64 = sym.value;
            if ((sym.kind & n_stab) == 0 and (sym.kind & n_type_mask) == n_sect and sym.section_index != 0) {
                const in_si: usize = @intCast(sym.section_index - 1);
                if (in_si >= sec_maps[oi].len) return error.InvalidObject;
                const mapped = sec_maps[oi][in_si];
                const out_idx = mapped.out_idx orelse return error.InvalidObject;
                const in_sec = obj.sections[in_si];
                const in_off = if (sym.value >= in_sec.address) sym.value - in_sec.address else sym.value;
                out_sect = out_idx + 1;
                out_val = try checkedAddU64(out_secs.items[out_idx].address, try checkedAddU64(mapped.base_offset, in_off));
            }
            if (out_syms.items.len > 0x00ff_ffff) return error.SectionLayoutOverflow;
            const out_sym_idx: u32 = @intCast(out_syms.items.len);
            try out_syms.append(scratch, .{
                .name = sym.name,
                .kind = sym.kind,
                .section_index = out_sect,
                .desc = sym.desc,
                .value = out_val,
            });
            sym_maps[oi][si] = out_sym_idx;
        }
    }

    const local_count: u32 = @intCast(out_syms.items.len);
    var global_syms = std.ArrayListUnmanaged(OutSym).empty;
    var global_map: std.StringHashMapUnmanaged(GlobalEntry) = .{};

    for (parsed, 0..) |obj, oi| {
        for (obj.symbols, 0..) |sym, si| {
            if (!sym.external) continue;
            const sym_type = sym.kind & n_type_mask;
            var out_sect: u8 = 0;
            var out_val: u64 = sym.value;
            var rank: GlobalRank = .undef;
            var common_size: u64 = 0;

            if (sym_type == n_sect) {
                if (sym.section_index == 0) return error.InvalidObject;
                const in_si: usize = @intCast(sym.section_index - 1);
                if (in_si >= sec_maps[oi].len) return error.InvalidObject;
                const mapped = sec_maps[oi][in_si];
                const out_idx = mapped.out_idx orelse return error.InvalidObject;
                const in_sec = obj.sections[in_si];
                const in_off = if (sym.value >= in_sec.address) sym.value - in_sec.address else sym.value;
                out_sect = out_idx + 1;
                out_val = try checkedAddU64(out_secs.items[out_idx].address, try checkedAddU64(mapped.base_offset, in_off));
                rank = if ((sym.desc & n_weak_def) != 0) .weak_def else .strong_def;
            } else if (sym_type == n_abs) {
                out_sect = 0;
                out_val = sym.value;
                rank = if ((sym.desc & n_weak_def) != 0) .weak_def else .strong_def;
            } else if (sym_type == n_undf and sym.value != 0) {
                rank = .common;
                common_size = sym.value;
            }

            const gop = try global_map.getOrPut(scratch, sym.name);
            if (!gop.found_existing) {
                const gidx: u32 = @intCast(global_syms.items.len);
                try global_syms.append(scratch, .{
                    .name = sym.name,
                    .kind = sym.kind,
                    .section_index = out_sect,
                    .desc = sym.desc,
                    .value = out_val,
                });
                gop.value_ptr.* = .{
                    .global_idx = gidx,
                    .rank = rank,
                    .common_size = common_size,
                };
            } else {
                const existing = gop.value_ptr;
                const replace = switch (rank) {
                    .undef => false,
                    .common => existing.rank == .undef or (existing.rank == .common and common_size > existing.common_size),
                    .weak_def => existing.rank == .undef or existing.rank == .common,
                    .strong_def => existing.rank != .strong_def,
                };
                if (rank == .strong_def and existing.rank == .strong_def) {
                    return error.DuplicateSymbol;
                }
                if (replace) {
                    global_syms.items[existing.global_idx] = .{
                        .name = sym.name,
                        .kind = sym.kind,
                        .section_index = out_sect,
                        .desc = sym.desc,
                        .value = out_val,
                    };
                    existing.rank = rank;
                    existing.common_size = common_size;
                }
            }
            sym_maps[oi][si] = gop.value_ptr.global_idx;
        }
    }

    const global_remap = try scratch.alloc(u32, global_syms.items.len);
    for (global_syms.items, 0..) |sym, gi| {
        if ((sym.kind & n_type_mask) != n_undf) {
            if (out_syms.items.len > 0x00ff_ffff) return error.SectionLayoutOverflow;
            global_remap[gi] = @intCast(out_syms.items.len);
            try out_syms.append(scratch, sym);
        }
    }
    for (global_syms.items, 0..) |sym, gi| {
        if ((sym.kind & n_type_mask) == n_undf) {
            if (out_syms.items.len > 0x00ff_ffff) return error.SectionLayoutOverflow;
            global_remap[gi] = @intCast(out_syms.items.len);
            try out_syms.append(scratch, sym);
        }
    }
    _ = local_count;

    for (parsed, 0..) |obj, oi| {
        for (obj.symbols, 0..) |sym, si| {
            if (!sym.external) continue;
            sym_maps[oi][si] = global_remap[sym_maps[oi][si]];
        }
    }

    const subtractor_kind: u8 = if (options.target.architecture == .aarch64) arm64_subtractor else x86_64_subtractor;

    for (parsed, 0..) |obj, oi| {
        var ri: usize = 0;
        while (ri < obj.relocations.len) : (ri += 1) {
            const rel = obj.relocations[ri];
            if (rel.section_index >= sec_maps[oi].len) return error.InvalidObject;
            const src_mapped = sec_maps[oi][rel.section_index];
            const src_out_idx = src_mapped.out_idx orelse return error.InvalidObject;
            if (rel.address < 0) return error.InvalidObject;
            const new_addr_u64 = try checkedAddU64(src_mapped.base_offset, @intCast(rel.address));
            const new_addr = std.math.cast(i32, new_addr_u64) orelse return error.SectionLayoutOverflow;

            if (options.target.architecture == .aarch64 and !rel.external and rel.kind == macho.classic.arm64_addend) {
                try out_secs.items[src_out_idx].relocs.append(scratch, .{
                    .address = new_addr,
                    .symbol_number = rel.symbol_number,
                    .pc_relative = rel.pc_relative,
                    .length = rel.length,
                    .external = false,
                    .kind = rel.kind,
                });
                continue;
            }

            if (rel.kind == subtractor_kind) {
                if (ri + 1 >= obj.relocations.len) return error.UnsupportedRelocation;
                const add_rel = obj.relocations[ri + 1];
                if (add_rel.section_index != rel.section_index or add_rel.address != rel.address or add_rel.kind != 0) {
                    return error.UnsupportedRelocation;
                }
                ri += 1;

                var sub_symnum: u32 = undefined;
                var delta: i64 = 0;
                if (rel.external) {
                    if (rel.symbol_number >= sym_maps[oi].len) return error.InvalidObject;
                    sub_symnum = sym_maps[oi][rel.symbol_number];
                } else {
                    const target = try mapLocalSectionTarget(obj.sections, sec_maps[oi], out_secs.items, rel.symbol_number);
                    sub_symnum = target.out_ordinal;
                    delta -= target.delta;
                }

                var add_symnum: u32 = undefined;
                if (add_rel.external) {
                    if (add_rel.symbol_number >= sym_maps[oi].len) return error.InvalidObject;
                    add_symnum = sym_maps[oi][add_rel.symbol_number];
                } else {
                    const target = try mapLocalSectionTarget(obj.sections, sec_maps[oi], out_secs.items, add_rel.symbol_number);
                    add_symnum = target.out_ordinal;
                    delta += target.delta;
                }

                if (delta != 0) {
                    try adjustInPlaceBytes(out_secs.items[src_out_idx].bytes.items, new_addr_u64, add_rel.length, delta);
                }

                try out_secs.items[src_out_idx].relocs.append(scratch, .{
                    .address = new_addr,
                    .symbol_number = sub_symnum,
                    .pc_relative = rel.pc_relative,
                    .length = rel.length,
                    .external = rel.external,
                    .kind = rel.kind,
                });
                try out_secs.items[src_out_idx].relocs.append(scratch, .{
                    .address = new_addr,
                    .symbol_number = add_symnum,
                    .pc_relative = add_rel.pc_relative,
                    .length = add_rel.length,
                    .external = add_rel.external,
                    .kind = add_rel.kind,
                });
                continue;
            }

            if (rel.external) {
                if (rel.symbol_number >= sym_maps[oi].len) return error.InvalidObject;
                try out_secs.items[src_out_idx].relocs.append(scratch, .{
                    .address = new_addr,
                    .symbol_number = sym_maps[oi][rel.symbol_number],
                    .pc_relative = rel.pc_relative,
                    .length = rel.length,
                    .external = true,
                    .kind = rel.kind,
                });
                continue;
            }

            const target = try mapLocalSectionTarget(obj.sections, sec_maps[oi], out_secs.items, rel.symbol_number);
            const in_src_sec = obj.sections[rel.section_index];
            const out_src_sec = &out_secs.items[src_out_idx];
            const src_delta = try checkedSubI64(
                try checkedI64(try checkedAddU64(out_src_sec.address, src_mapped.base_offset)),
                try checkedI64(in_src_sec.address),
            );

            if (rel.kind == 0 and !rel.pc_relative) {
                if (target.delta != 0) {
                    try adjustInPlaceBytes(out_src_sec.bytes.items, new_addr_u64, rel.length, target.delta);
                }
            } else if (options.target.architecture == .x86_64 and rel.pc_relative and rel.length == 2) {
                const rel_delta = try checkedSubI64(target.delta, src_delta);
                if (rel_delta != 0) {
                    try adjustInPlaceBytes(out_src_sec.bytes.items, new_addr_u64, 2, rel_delta);
                }
            } else if (target.delta != 0 or src_delta != 0) {
                return error.UnsupportedRelocation;
            }

            try out_src_sec.relocs.append(scratch, .{
                .address = new_addr,
                .symbol_number = target.out_ordinal,
                .pc_relative = rel.pc_relative,
                .length = rel.length,
                .external = false,
                .kind = rel.kind,
            });
        }
    }

    var strings = std.ArrayListUnmanaged(u8).empty;
    try strings.append(scratch, 0);
    for (out_syms.items) |*sym| {
        if (sym.name.len == 0) {
            sym.str_offset = 0;
            continue;
        }
        sym.str_offset = std.math.cast(u32, strings.items.len) orelse return error.SectionLayoutOverflow;
        try strings.appendSlice(scratch, sym.name);
        try strings.append(scratch, 0);
    }

    const seg_cmd_size = try checkedAddU64(segment_command_64_size, try checkedMulU64(out_secs.items.len, section_64_size));
    const sizeofcmds = try checkedAddU64(seg_cmd_size, symtab_command_size);
    var file_cursor = try checkedAddU64(header_size, sizeofcmds);

    var first_sec_fileoff: ?u64 = null;
    for (out_secs.items) |*sec| {
        if (sec.zerofill) {
            sec.file_offset = 0;
            continue;
        }
        const al = @as(u64, 1) << @intCast(sec.alignment_shift);
        file_cursor = try alignForward(file_cursor, al);
        if (first_sec_fileoff == null) first_sec_fileoff = file_cursor;
        sec.file_offset = std.math.cast(u32, file_cursor) orelse return error.SectionLayoutOverflow;
        file_cursor = try checkedAddU64(file_cursor, sec.bytes.items.len);
    }
    const seg_fileoff: u64 = first_sec_fileoff orelse file_cursor;
    const seg_filesize: u64 = file_cursor - seg_fileoff;

    file_cursor = try alignForward(file_cursor, 4);
    for (out_secs.items) |*sec| {
        if (sec.relocs.items.len == 0) {
            sec.relocation_offset = 0;
            continue;
        }
        sec.relocation_offset = std.math.cast(u32, file_cursor) orelse return error.SectionLayoutOverflow;
        file_cursor = try checkedAddU64(file_cursor, try checkedMulU64(sec.relocs.items.len, relocation_info_size));
    }

    file_cursor = try alignForward(file_cursor, 8);
    const symoff = std.math.cast(u32, file_cursor) orelse return error.SectionLayoutOverflow;
    const nsyms = std.math.cast(u32, out_syms.items.len) orelse return error.SectionLayoutOverflow;
    file_cursor = try checkedAddU64(file_cursor, try checkedMulU64(out_syms.items.len, nlist_64_size));

    const stroff = std.math.cast(u32, file_cursor) orelse return error.SectionLayoutOverflow;
    const strsize = std.math.cast(u32, strings.items.len) orelse return error.SectionLayoutOverflow;
    file_cursor = try checkedAddU64(file_cursor, strings.items.len);

    const total_size = try checkedUsize(file_cursor);
    const out = try allocator.alloc(u8, total_size);
    errdefer allocator.free(out);
    @memset(out, 0);

    writeU32(out, 0, std.macho.MH_MAGIC_64);
    switch (options.target.architecture) {
        .aarch64 => {
            writeU32(out, 4, @bitCast(std.macho.CPU_TYPE_ARM64));
            writeU32(out, 8, 0);
        },
        .x86_64 => {
            writeU32(out, 4, @bitCast(std.macho.CPU_TYPE_X86_64));
            writeU32(out, 8, @bitCast(std.macho.CPU_SUBTYPE_X86_64_ALL));
        },
        else => unreachable,
    }
    writeU32(out, 12, std.macho.MH_OBJECT);
    writeU32(out, 16, 2);
    writeU32(out, 20, std.math.cast(u32, sizeofcmds) orelse return error.SectionLayoutOverflow);
    writeU32(out, 24, 0);

    const seg_off: usize = @intCast(header_size);
    writeU32(out, seg_off, @backingInt(std.macho.LC.SEGMENT_64));
    writeU32(out, seg_off + 4, std.math.cast(u32, seg_cmd_size) orelse return error.SectionLayoutOverflow);
    writeU64(out, seg_off + 24, 0);
    writeU64(out, seg_off + 32, virtual_cursor);
    writeU64(out, seg_off + 40, seg_fileoff);
    writeU64(out, seg_off + 48, seg_filesize);
    writeU32(out, seg_off + 56, 7);
    writeU32(out, seg_off + 60, 7);
    writeU32(out, seg_off + 64, @intCast(out_secs.items.len));

    for (out_secs.items, 0..) |sec, idx| {
        const rec = seg_off + @as(usize, @intCast(segment_command_64_size)) + idx * @as(usize, @intCast(section_64_size));
        writeName(out, rec, 16, sec.name);
        writeName(out, rec + 16, 16, sec.segment_name);
        writeU64(out, rec + 32, sec.address);
        writeU64(out, rec + 40, sec.size);
        writeU32(out, rec + 48, sec.file_offset);
        writeU32(out, rec + 52, sec.alignment_shift);
        writeU32(out, rec + 56, sec.relocation_offset);
        writeU32(out, rec + 60, std.math.cast(u32, sec.relocs.items.len) orelse return error.SectionLayoutOverflow);
        writeU32(out, rec + 64, sec.flags);

        if (!sec.zerofill and sec.bytes.items.len != 0) {
            @memcpy(out[sec.file_offset..][0..sec.bytes.items.len], sec.bytes.items);
        }
        for (sec.relocs.items, 0..) |rel, ridx| {
            const roff = @as(usize, sec.relocation_offset) + ridx * @as(usize, @intCast(relocation_info_size));
            const encoded: u32 = (rel.symbol_number & 0x00ff_ffff) |
                (@as(u32, @intFromBool(rel.pc_relative)) << 24) |
                (@as(u32, rel.length & 0x3) << 25) |
                (@as(u32, @intFromBool(rel.external)) << 27) |
                (@as(u32, rel.kind & 0xf) << 28);
            std.mem.writeInt(i32, out[roff..][0..4], rel.address, .little);
            writeU32(out, roff + 4, encoded);
        }
    }

    const symtab_off: usize = seg_off + @as(usize, @intCast(seg_cmd_size));
    writeU32(out, symtab_off, @backingInt(std.macho.LC.SYMTAB));
    writeU32(out, symtab_off + 4, @intCast(symtab_command_size));
    writeU32(out, symtab_off + 8, symoff);
    writeU32(out, symtab_off + 12, nsyms);
    writeU32(out, symtab_off + 16, stroff);
    writeU32(out, symtab_off + 20, strsize);

    for (out_syms.items, 0..) |sym, sidx| {
        const soff = @as(usize, symoff) + sidx * @as(usize, @intCast(nlist_64_size));
        writeU32(out, soff, sym.str_offset);
        out[soff + 4] = sym.kind;
        out[soff + 5] = sym.section_index;
        writeU16(out, soff + 6, sym.desc);
        writeU64(out, soff + 8, sym.value);
    }

    @memcpy(out[stroff..][0..strings.items.len], strings.items);

    return .{
        .bytes = out,
        .manifest = try manifest_builder.finish(),
    };
}

const LocalTarget = struct {
    out_ordinal: u32,
    delta: i64,
};

fn mapLocalSectionTarget(
    in_secs: []const macho.Section,
    sec_map: []const SecMapEntry,
    out_secs: []const OutSec,
    symbol_number: u32,
) Error!LocalTarget {
    if (symbol_number == 0) return error.InvalidObject;
    const t_si: usize = @intCast(symbol_number - 1);
    if (t_si >= sec_map.len or t_si >= in_secs.len) return error.InvalidObject;
    const mapped = sec_map[t_si];
    const out_idx = mapped.out_idx orelse return error.InvalidObject;
    const in_sec = in_secs[t_si];
    const out_sec = out_secs[out_idx];
    const delta = try checkedSubI64(
        try checkedI64(try checkedAddU64(out_sec.address, mapped.base_offset)),
        try checkedI64(in_sec.address),
    );
    return .{
        .out_ordinal = @as(u32, out_idx) + 1,
        .delta = delta,
    };
}

fn adjustInPlaceBytes(bytes: []u8, offset_u64: u64, length: u8, delta: i64) Error!void {
    const off = try checkedUsize(offset_u64);
    if (length == 2) {
        if (off > bytes.len or bytes.len - off < 4) return error.InvalidRange;
        const cur = std.mem.readInt(i32, bytes[off..][0..4], .little);
        const next = try checkedAddI64(cur, delta);
        const narrowed = std.math.cast(i32, next) orelse return error.RelocationOverflow;
        std.mem.writeInt(i32, bytes[off..][0..4], narrowed, .little);
    } else if (length == 3) {
        if (off > bytes.len or bytes.len - off < 8) return error.InvalidRange;
        const cur = std.mem.readInt(i64, bytes[off..][0..8], .little);
        const next = try checkedAddI64(cur, delta);
        std.mem.writeInt(i64, bytes[off..][0..8], next, .little);
    } else {
        return error.UnsupportedRelocation;
    }
}

fn isZerofill(flags: u32) bool {
    const stype = flags & 0xff;
    return stype == s_zerofill or stype == s_gb_zerofill or stype == s_thread_local_zerofill;
}

fn alignForward(value: u64, alignment: u64) Error!u64 {
    if (alignment <= 1) return value;
    const mask = alignment - 1;
    const added = std.math.add(u64, value, mask) catch return error.SectionLayoutOverflow;
    return added & ~mask;
}

fn checkedAddU64(a: u64, b: u64) Error!u64 {
    return std.math.add(u64, a, b) catch error.SectionLayoutOverflow;
}

fn checkedMulU64(a: u64, b: u64) Error!u64 {
    return std.math.mul(u64, a, b) catch error.SectionLayoutOverflow;
}

fn checkedI64(v: u64) Error!i64 {
    return std.math.cast(i64, v) orelse error.SectionLayoutOverflow;
}

fn checkedAddI64(a: i64, b: i64) Error!i64 {
    return std.math.add(i64, a, b) catch error.RelocationOverflow;
}

fn checkedSubI64(a: i64, b: i64) Error!i64 {
    return std.math.sub(i64, a, b) catch error.RelocationOverflow;
}

fn checkedUsize(v: u64) Error!usize {
    return std.math.cast(usize, v) orelse error.SectionLayoutOverflow;
}

fn writeU16(out: []u8, offset: usize, value: u16) void {
    std.mem.writeInt(u16, out[offset..][0..2], value, .little);
}

fn writeU32(out: []u8, offset: usize, value: u32) void {
    std.mem.writeInt(u32, out[offset..][0..4], value, .little);
}

fn writeU64(out: []u8, offset: usize, value: u64) void {
    std.mem.writeInt(u64, out[offset..][0..8], value, .little);
}

fn writeName(out: []u8, offset: usize, len: usize, name: []const u8) void {
    const n = @min(len, name.len);
    @memcpy(out[offset..][0..n], name[0..n]);
}
