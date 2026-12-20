const std = @import("std");
const cursor = @import("cursor");
const pe_format = @import("pe");
const data = @import("data.zig");
const fixup = @import("fixup.zig");

const Allocator = std.mem.Allocator;
const Fixup = fixup.Fixup;

pub const ObjectError = Allocator.Error || fixup.Error || error{
    UnsupportedArchitecture,
    TooManySections,
    TooManyRelocations,
    DuplicateSymbol,
    SectionTooLarge,
    InvalidAlignment,
    InvalidDataSymbol,
    InvalidTextSymbol,
    DataTooLarge,
};

pub const TextSymbol = struct {
    name: []const u8,
    offset: u64,
    size: u64,
    binding: data.DataSymbolBinding,
    unwind: []const u8 = &.{},
};

pub const ObjectSpec = struct {
    architecture: fixup.Architecture,
    text: []const u8,
    text_alignment: u32 = 16,
    text_symbols: []const TextSymbol = &.{},
    data_symbols: []const data.DataSymbol = &.{},
    fixups: []const Fixup = &.{},
};

const SecKind = enum { text, rodata, relro, data, bss, pdata, xdata };

const OutSec = struct {
    name: []const u8,
    kind: SecKind,
    flags: u32,
    alignment: u32,
    bytes: std.ArrayList(u8) = .empty,
    size: u32 = 0,
    is_bss: bool = false,
    relocs: std.ArrayList(CoffReloc) = .empty,
    file_offset: u32 = 0,
    reloc_offset: u32 = 0,
    sym_idx: u32 = 0,
};

const CoffReloc = struct {
    offset: u32,
    sym_idx: u32,
    kind: u16,
};

const CoffSym = struct {
    name: []const u8,
    value: u32,
    section_number: i16,
    sym_type: u16,
    storage_class: u8,
};

fn alignFlags(alignment: u32) u32 {
    const a: u32 = @min(@max(alignment, 1), 8192);
    const encoded: u32 = @as(u32, @ctz(a)) + 1;
    return (encoded & 0xf) << 20;
}

fn alignBuf(arena: Allocator, buf: *std.ArrayList(u8), alignment: usize) Allocator.Error!void {
    const rem = buf.items.len & (alignment - 1);
    if (rem != 0) try buf.appendNTimes(arena, 0, alignment - rem);
}

const GroupMember = struct { sym: data.DataSymbol, offset: u32 };

fn buildGroupBytes(
    arena: Allocator,
    all_symbols: []const data.DataSymbol,
    section: data.DataSection,
    relro: bool,
    out_bytes: *std.ArrayList(u8),
    out_alignment: *u32,
    out_size: *u32,
    members_out: *std.ArrayList(GroupMember),
) ObjectError!bool {
    var members: std.ArrayList(data.DataSymbol) = .empty;
    for (all_symbols) |s| {
        if (s.thread) continue;
        if (s.section != section or s.relro != relro) continue;
        try members.append(arena, s);
    }
    if (members.items.len == 0) return false;
    const layout = try data.DataLayout.init(arena, members.items);
    if (layout.size > std.math.maxInt(u32)) return error.SectionTooLarge;
    out_alignment.* = @intCast(@max(layout.alignment, 1));
    out_size.* = @intCast(layout.size);
    if (section.carriesBytes()) {
        try out_bytes.appendNTimes(arena, 0, layout.size);
        for (members.items, layout.offsets) |s, at| {
            @memcpy(out_bytes.items[at..][0..s.bytes.len], s.bytes);
            try members_out.append(arena, .{ .sym = s, .offset = @intCast(at) });
        }
    } else {
        for (members.items, layout.offsets) |s, at| {
            try members_out.append(arena, .{ .sym = s, .offset = @intCast(at) });
        }
    }
    return true;
}

pub fn buildRelocatableObject(allocator: Allocator, spec: ObjectSpec) ObjectError![]u8 {
    return buildRelocatableObjectInto(allocator, allocator, spec);
}

pub fn buildRelocatableObjectInto(work_allocator: Allocator, out_allocator: Allocator, spec: ObjectSpec) ObjectError![]u8 {
    if (spec.architecture != .x86_64) return error.UnsupportedArchitecture;

    var arena_state = std.heap.ArenaAllocator.init(work_allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var sections: std.ArrayList(OutSec) = .empty;
    var sec_by_kind: [7]?usize = @splat(null);

    if (spec.text.len != 0 or spec.text_symbols.len != 0) {
        if (spec.text.len > std.math.maxInt(u32)) return error.SectionTooLarge;
        var bytes: std.ArrayList(u8) = .empty;
        try bytes.appendSlice(arena, spec.text);
        const idx = sections.items.len;
        sec_by_kind[@backingInt(SecKind.text)] = idx;
        try sections.append(arena, .{
            .name = ".text",
            .kind = .text,
            .flags = 0x6000_0020 | alignFlags(spec.text_alignment),
            .alignment = spec.text_alignment,
            .bytes = bytes,
            .size = @intCast(spec.text.len),
        });
    }

    var syms: std.ArrayList(CoffSym) = .empty;
    var sym_map: std.StringHashMapUnmanaged(u32) = .{};

    const DataGroup = struct {
        name: []const u8,
        kind: SecKind,
        data_sec: data.DataSection,
        relro: bool,
        base_flags: u32,
        is_bss: bool,
    };
    const data_groups = [_]DataGroup{
        .{ .name = ".rdata", .kind = .rodata, .data_sec = .rodata, .relro = false, .base_flags = 0x4000_0040, .is_bss = false },
        .{ .name = ".data$r", .kind = .relro, .data_sec = .rodata, .relro = true, .base_flags = 0xc000_0040, .is_bss = false },
        .{ .name = ".data", .kind = .data, .data_sec = .data, .relro = false, .base_flags = 0xc000_0040, .is_bss = false },
        .{ .name = ".bss", .kind = .bss, .data_sec = .bss, .relro = false, .base_flags = 0xc000_0080, .is_bss = true },
    };

    const DataMember = struct { sym: data.DataSymbol, offset: u32, sec_num: i16 };
    var placed_data: std.ArrayList(DataMember) = .empty;

    for (data_groups) |g| {
        var bytes: std.ArrayList(u8) = .empty;
        var alignment: u32 = 1;
        var size: u32 = 0;
        var members: std.ArrayList(GroupMember) = .empty;
        if (try buildGroupBytes(arena, spec.data_symbols, g.data_sec, g.relro, &bytes, &alignment, &size, &members)) {
            const idx = sections.items.len;
            sec_by_kind[@backingInt(g.kind)] = idx;
            try sections.append(arena, .{
                .name = g.name,
                .kind = g.kind,
                .flags = g.base_flags | alignFlags(alignment),
                .alignment = alignment,
                .bytes = bytes,
                .size = size,
                .is_bss = g.is_bss,
            });
            for (members.items) |m| {
                try placed_data.append(arena, .{ .sym = m.sym, .offset = m.offset, .sec_num = @intCast(idx + 1) });
            }
        }
    }

    var has_unwind = false;
    for (spec.text_symbols) |ts| {
        if (ts.unwind.len != 0) {
            has_unwind = true;
            break;
        }
    }
    if (has_unwind) {
        const pdata_idx = sections.items.len;
        sec_by_kind[@backingInt(SecKind.pdata)] = pdata_idx;
        try sections.append(arena, .{
            .name = ".pdata",
            .kind = .pdata,
            .flags = 0x4000_0040 | alignFlags(4),
            .alignment = 4,
        });
        const xdata_idx = sections.items.len;
        sec_by_kind[@backingInt(SecKind.xdata)] = xdata_idx;
        try sections.append(arena, .{
            .name = ".xdata",
            .kind = .xdata,
            .flags = 0x4000_0040 | alignFlags(4),
            .alignment = 4,
        });
    }

    for (sections.items, 0..) |*sec, i| {
        sec.sym_idx = @intCast(syms.items.len);
        try syms.append(arena, .{
            .name = sec.name,
            .value = 0,
            .section_number = @intCast(i + 1),
            .sym_type = 0,
            .storage_class = @backingInt(std.coff.StorageClass.STATIC),
        });
    }

    if (sec_by_kind[@backingInt(SecKind.text)]) |text_idx| {
        const text_sec_num: i16 = @intCast(text_idx + 1);
        for (spec.text_symbols) |ts| {
            const idx: u32 = @intCast(syms.items.len);
            const gop = try sym_map.getOrPut(arena, ts.name);
            if (gop.found_existing) return error.DuplicateSymbol;
            gop.value_ptr.* = idx;
            try syms.append(arena, .{
                .name = ts.name,
                .value = @intCast(ts.offset),
                .section_number = text_sec_num,
                .sym_type = 0x20,
                .storage_class = if (ts.binding == .local)
                    @backingInt(std.coff.StorageClass.STATIC)
                else
                    @backingInt(std.coff.StorageClass.EXTERNAL),
            });
        }
    }

    for (placed_data.items) |m| {
        const idx: u32 = @intCast(syms.items.len);
        const gop = try sym_map.getOrPut(arena, m.sym.name);
        if (gop.found_existing) return error.DuplicateSymbol;
        gop.value_ptr.* = idx;
        try syms.append(arena, .{
            .name = m.sym.name,
            .value = m.offset,
            .section_number = m.sec_num,
            .sym_type = 0,
            .storage_class = if (m.sym.binding == .local)
                @backingInt(std.coff.StorageClass.STATIC)
            else
                @backingInt(std.coff.StorageClass.EXTERNAL),
        });
    }

    if (has_unwind) {
        const text_idx = sec_by_kind[@backingInt(SecKind.text)].?;
        const pdata_idx = sec_by_kind[@backingInt(SecKind.pdata)].?;
        const xdata_idx = sec_by_kind[@backingInt(SecKind.xdata)].?;
        const text_sym = sections.items[text_idx].sym_idx;
        const xdata_sym = sections.items[xdata_idx].sym_idx;
        const addr32nb: u16 = @backingInt(std.coff.IMAGE.REL.AMD64.ADDR32NB);

        for (spec.text_symbols) |ts| {
            if (ts.unwind.len == 0) continue;
            var xsec = &sections.items[xdata_idx];
            try alignBuf(arena, &xsec.bytes, 4);
            const xoff: u32 = @intCast(xsec.bytes.items.len);
            try xsec.bytes.appendSlice(arena, ts.unwind);
            try alignBuf(arena, &xsec.bytes, 4);
            xsec.size = @intCast(xsec.bytes.items.len);

            var psec = &sections.items[pdata_idx];
            const poff: u32 = @intCast(psec.bytes.items.len);
            var rec: [12]u8 = undefined;
            var w = cursor.Write.init(&rec);
            w.intLittle(u32, @intCast(ts.offset)) catch unreachable;
            w.intLittle(u32, @intCast(ts.offset + ts.size)) catch unreachable;
            w.intLittle(u32, xoff) catch unreachable;
            try psec.bytes.appendSlice(arena, &rec);
            psec.size = @intCast(psec.bytes.items.len);

            try psec.relocs.append(arena, .{ .offset = poff + 0, .sym_idx = text_sym, .kind = addr32nb });
            try psec.relocs.append(arena, .{ .offset = poff + 4, .sym_idx = text_sym, .kind = addr32nb });
            try psec.relocs.append(arena, .{ .offset = poff + 8, .sym_idx = xdata_sym, .kind = addr32nb });
        }
    }

    for (spec.fixups) |f| {
        const sec_idx_opt: ?usize = switch (f.section) {
            .text => sec_by_kind[@backingInt(SecKind.text)],
            .rodata => sec_by_kind[@backingInt(SecKind.rodata)],
            .relro => sec_by_kind[@backingInt(SecKind.relro)],
            .data => sec_by_kind[@backingInt(SecKind.data)],
            .thread => return error.UnsupportedRelocation,
        };
        const sec_idx = sec_idx_opt orelse return error.UnsupportedRelocation;
        const rel_kind = try fixup.coffType(spec.architecture, f);
        const sym_idx = if (sym_map.get(f.symbol)) |existing| existing else blk: {
            const idx: u32 = @intCast(syms.items.len);
            try syms.append(arena, .{
                .name = f.symbol,
                .value = 0,
                .section_number = 0,
                .sym_type = if (f.target == .function) 0x20 else 0,
                .storage_class = @backingInt(std.coff.StorageClass.EXTERNAL),
            });
            try sym_map.put(arena, f.symbol, idx);
            break :blk idx;
        };

        var sec = &sections.items[sec_idx];
        const place: usize = @intCast(f.place());
        fixup.clear(f.site, sec.bytes.items[place..][0..f.site.bytes]);
        if (f.addend != 0) {
            if (f.site.bytes == 8) {
                std.mem.writeInt(i64, sec.bytes.items[place..][0..8], f.addend, .little);
            } else if (f.site.bytes == 4) {
                std.mem.writeInt(i32, sec.bytes.items[place..][0..4], @intCast(f.addend), .little);
            }
        }
        try sec.relocs.append(arena, .{
            .offset = @intCast(place),
            .sym_idx = sym_idx,
            .kind = rel_kind,
        });
    }

    const nsects = sections.items.len;
    if (nsects > 0xffff) return error.TooManySections;

    var strtab: std.ArrayList(u8) = .empty;
    try strtab.appendNTimes(arena, 0, 4);

    const sec_names = try arena.alloc([8]u8, nsects);
    for (sections.items, 0..) |sec, i| {
        var name_buf: [8]u8 = @splat(0);
        if (sec.name.len <= 8) {
            @memcpy(name_buf[0..sec.name.len], sec.name);
        } else {
            const off: u32 = @intCast(strtab.items.len);
            try strtab.appendSlice(arena, sec.name);
            try strtab.append(arena, 0);
            _ = std.fmt.bufPrint(&name_buf, "/{d}", .{off}) catch unreachable;
        }
        sec_names[i] = name_buf;
    }

    var buf: std.ArrayList(u8) = .empty;
    try buf.appendNTimes(arena, 0, pe_format.header_bytes + nsects * pe_format.section_header_bytes);

    for (sections.items) |*sec| {
        if (sec.is_bss or sec.bytes.items.len == 0) continue;
        try alignBuf(arena, &buf, 4);
        sec.file_offset = @intCast(buf.items.len);
        try buf.appendSlice(arena, sec.bytes.items);
    }

    for (sections.items) |*sec| {
        if (sec.relocs.items.len == 0) continue;
        if (sec.relocs.items.len > 0xffff) return error.TooManyRelocations;
        try alignBuf(arena, &buf, 4);
        sec.reloc_offset = @intCast(buf.items.len);
        for (sec.relocs.items) |r| {
            var rec: [pe_format.coff.relocation_bytes]u8 = undefined;
            var w = cursor.Write.init(&rec);
            w.intLittle(u32, r.offset) catch unreachable;
            w.intLittle(u32, r.sym_idx) catch unreachable;
            w.intLittle(u16, r.kind) catch unreachable;
            try buf.appendSlice(arena, &rec);
        }
    }

    try alignBuf(arena, &buf, 4);
    const symtab_off: u32 = @intCast(buf.items.len);
    for (syms.items) |s| {
        var rec: [pe_format.coff.symbol_bytes]u8 = @splat(0);
        if (s.name.len <= 8) {
            @memcpy(rec[0..s.name.len], s.name);
        } else {
            const off: u32 = @intCast(strtab.items.len);
            try strtab.appendSlice(arena, s.name);
            try strtab.append(arena, 0);
            std.mem.writeInt(u32, rec[4..8], off, .little);
        }
        var w = cursor.Write.init(rec[8..]);
        w.intLittle(u32, s.value) catch unreachable;
        w.intLittle(i16, s.section_number) catch unreachable;
        w.intLittle(u16, s.sym_type) catch unreachable;
        w.byte(s.storage_class) catch unreachable;
        w.byte(0) catch unreachable;
        try buf.appendSlice(arena, &rec);
    }

    std.mem.writeInt(u32, strtab.items[0..4], @intCast(strtab.items.len), .little);
    try buf.appendSlice(arena, strtab.items);

    const out = buf.items;
    var hdr = cursor.Write.init(out[0..pe_format.header_bytes]);
    hdr.intLittle(u16, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64)) catch unreachable;
    hdr.intLittle(u16, @intCast(nsects)) catch unreachable;
    hdr.intLittle(u32, 0) catch unreachable;
    hdr.intLittle(u32, symtab_off) catch unreachable;
    hdr.intLittle(u32, @intCast(syms.items.len)) catch unreachable;
    hdr.intLittle(u16, 0) catch unreachable;
    hdr.intLittle(u16, 0) catch unreachable;

    for (sections.items, 0..) |sec, i| {
        const so = pe_format.header_bytes + i * pe_format.section_header_bytes;
        var sh = cursor.Write.init(out[so..][0..pe_format.section_header_bytes]);
        sh.put(&sec_names[i]) catch unreachable;
        sh.intLittle(u32, 0) catch unreachable;
        sh.intLittle(u32, 0) catch unreachable;
        sh.intLittle(u32, sec.size) catch unreachable;
        sh.intLittle(u32, sec.file_offset) catch unreachable;
        sh.intLittle(u32, sec.reloc_offset) catch unreachable;
        sh.intLittle(u32, 0) catch unreachable;
        sh.intLittle(u16, @intCast(sec.relocs.items.len)) catch unreachable;
        sh.intLittle(u16, 0) catch unreachable;
        sh.intLittle(u32, sec.flags) catch unreachable;
    }

    return try out_allocator.dupe(u8, out);
}
