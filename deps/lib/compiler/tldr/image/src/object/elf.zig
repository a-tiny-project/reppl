const std = @import("std");
const elf_format = @import("elf");
const data = @import("data.zig");
const fixup = @import("fixup.zig");

const Allocator = std.mem.Allocator;

const ehdr_size = elf_format.header_bytes;
const shdr_size = elf_format.section_header_bytes;
const sym_size = elf_format.symbol_bytes;
const rela_size = elf_format.rela_bytes;
const shn_xindex: u16 = elf_format.shn_xindex;

pub const ObjectError = Allocator.Error || ValidationError;

const ValidationError = error{
    DuplicateSymbol,
    InvalidAlignment,
    InvalidDataSymbol,
    InvalidTextSymbol,
    InvalidRelocationOffset,
    MissingRelocationSymbol,
    UnsupportedArchitecture,
    UnsupportedRelocation,
    ObjectSizeOverflow,
};

pub const Relocation = struct {
    section: []const u8 = ".text",
    offset: u64,
    symbol: []const u8,
    kind: data.RelocationKind,
    addend: i64 = 0,
    width_bits: u16 = 64,
};

pub const TextSymbol = struct {
    name: []const u8,
    offset: u64,
    size: u64,
    binding: data.DataSymbolBinding = .global,
};

pub const TextSection = struct {
    name: []const u8,
    bytes: []const u8,
    symbol_size: ?u64 = null,
    alignment: usize = 16,
    binding: data.DataSymbolBinding = .global,
    fixups: []const fixup.Fixup = &.{},
};

pub const ExtraRelocation = struct {
    offset: u64,
    target: Target,
    kind: Kind,
    addend: i64 = 0,

    pub const Target = union(enum) {
        symbol: []const u8,
        text_section,
        extra_section: usize,
    };

    pub const Kind = enum {
        abs64,
        abs32,
        pc32,
    };
};

pub const ExtraSection = struct {
    name: []const u8,
    section_type: u32 = std.elf.SHT_PROGBITS,
    flags: u64 = 0,
    alignment: usize = 1,
    entry_size: u64 = 0,
    bytes: []const u8,
    relocations: []const ExtraRelocation = &.{},
};

pub const RelocatableObject = struct {
    architecture: data.Architecture = .x86_64,
    entry_symbol: []const u8,
    text: []const u8,
    text_alignment: usize = 16,
    text_symbols: []const TextSymbol = &.{},
    text_sections: []const TextSection = &.{},
    data_symbols: []const data.DataSymbol = &.{},
    relocations: []const Relocation = &.{},
    fixups: []const fixup.Fixup = &.{},
    extra_sections: []const ExtraSection = &.{},
    executable_stack: bool = false,
    sort_undef_symbols: bool = false,
    data_sections: bool = false,
    merge_strings: bool = true,
};

pub const X86_64MachineCodeObject = struct {
    entry_symbol: []const u8,
    code: []const u8,
    text_symbols: []const TextSymbol = &.{},
    relocations: []const data.CallRelocation = &.{},
    data_relocations: []const data.DataRelocation = &.{},
    data_symbols: []const data.DataSymbol = &.{},
    executable_stack: bool = false,
};

pub fn buildX86_64MachineCodeObject(
    allocator: Allocator,
    input: X86_64MachineCodeObject,
) ObjectError![]u8 {
    const object_relocations = try allocator.alloc(Relocation, input.relocations.len + input.data_relocations.len);
    defer allocator.free(object_relocations);

    for (input.relocations, 0..) |relocation, index| {
        object_relocations[index] = .{
            .offset = relocation.offset,
            .symbol = relocation.target,
            .kind = .call,
            .width_bits = relocation.width_bits,
        };
    }
    for (input.data_relocations, 0..) |relocation, index| {
        object_relocations[input.relocations.len + index] = .{
            .offset = relocation.offset,
            .symbol = relocation.target,
            .kind = .absolute,
            .addend = relocation.addend,
            .width_bits = relocation.width_bits,
        };
    }

    return buildRelocatableObject(allocator, .{
        .architecture = .x86_64,
        .entry_symbol = input.entry_symbol,
        .text = input.code,
        .text_symbols = input.text_symbols,
        .data_symbols = input.data_symbols,
        .relocations = object_relocations,
        .executable_stack = input.executable_stack,
    });
}

pub fn buildRelocatableObject(
    allocator: Allocator,
    input: RelocatableObject,
) ObjectError![]u8 {
    return buildRelocatableObjectInto(allocator, allocator, input);
}

pub fn buildRelocatableObjectInto(
    allocator: Allocator,
    out_allocator: Allocator,
    input: RelocatableObject,
) ObjectError![]u8 {
    const architecture: fixup.Architecture = switch (input.architecture) {
        .x86_64 => .x86_64,
        .aarch64 => .aarch64,
        .riscv64 => .riscv64,
        else => return error.UnsupportedArchitecture,
    };
    const use_text_sections = input.text_sections.len != 0;
    const use_data_sections = use_text_sections or input.data_sections;
    try validateAlignment(input.text_alignment);
    const default_symbols = [_]TextSymbol{.{
        .name = input.entry_symbol,
        .offset = 0,
        .size = input.text.len,
    }};
    const text_symbols: []const TextSymbol = if (use_text_sections)
        &.{}
    else if (input.text_symbols.len == 0 and input.entry_symbol.len != 0)
        &default_symbols
    else
        input.text_symbols;
    for (text_symbols) |symbol| try validateTextSymbol(input.text.len, symbol);
    for (input.text_sections) |ts| {
        if (ts.name.len == 0 or (ts.symbol_size orelse ts.bytes.len) > ts.bytes.len) return error.InvalidTextSymbol;
        try validateAlignment(ts.alignment);
    }

    var rodata = try DataSectionLayout.build(allocator, input.data_symbols, .rodata, !use_data_sections);
    defer rodata.deinit(allocator);
    var data_sec = try DataSectionLayout.build(allocator, input.data_symbols, .data, !use_data_sections);
    defer data_sec.deinit(allocator);
    var bss = try DataSectionLayout.build(allocator, input.data_symbols, .bss, false);
    defer bss.deinit(allocator);
    var relro = try DataSectionLayout.buildRelro(allocator, input.data_symbols, !use_data_sections);
    defer relro.deinit(allocator);
    var tdata = try DataSectionLayout.buildThread(allocator, input.data_symbols, .data);
    defer tdata.deinit(allocator);
    var tbss = try DataSectionLayout.buildThread(allocator, input.data_symbols, .bss);
    defer tbss.deinit(allocator);

    const fixups = try adapt(allocator, input.relocations, input.fixups);
    defer allocator.free(fixups);

    var split_data: SplitDataLayout = if (use_data_sections)
        try SplitDataLayout.build(allocator, rodata, data_sec, bss, relro, fixups, use_text_sections)
    else
        .{};
    defer split_data.deinit(allocator);

    var sections = try Sections.init(allocator, input, fixups, rodata, data_sec, bss, relro, tdata, tbss, split_data);
    defer sections.deinit(allocator);
    if (!use_data_sections) {
        try sections.addExtra(allocator, input.extra_sections);
    }
    var symbols = try Symbols.init(allocator);
    defer symbols.deinit(allocator);
    try symbols.collect(allocator, &sections, .{
        .rodata = rodata.symbols,
        .data = data_sec.symbols,
        .bss = bss.symbols,
        .relro = relro.symbols,
        .tdata = tdata.symbols,
        .tbss = tbss.symbols,
    }, split_data, use_data_sections, text_symbols, input.text_sections, fixups, input.extra_sections, input.sort_undef_symbols);
    if (symbols.has_extended_section) {
        try sections.addSymtabShndx(allocator, symbols.records.items.len);
    }

    const contents: TargetBytes = .{ input.text, rodata.bytes, data_sec.bytes, relro.bytes, tdata.bytes };
    var groups = try collectRelocations(allocator, architecture, fixups, contents, &symbols.indices, split_data.fixup_owner);
    defer groups.deinit(allocator);
    var text_relas = try collectTextSectionRelocations(allocator, architecture, input.text_sections, &symbols.indices);
    defer text_relas.deinit(allocator);
    var split_data_relas = try collectSplitDataRelocations(allocator, architecture, split_data, fixups, &symbols.indices);
    defer split_data_relas.deinit(allocator);
    var extra_relas = try collectExtraRelocations(allocator, architecture, input.extra_sections, &symbols.indices, &symbols.extra_section_syms);
    defer extra_relas.deinit(allocator);

    const layout = try sections.place(&symbols, groups);
    const buffer = try out_allocator.alloc(u8, layout.size);
    errdefer out_allocator.free(buffer);
    @memset(buffer, 0);

    if (use_text_sections) {
        for (input.text_sections, 0..) |ts, idx| {
            const sec = sections.text_sections[idx];
            const offset = sections.headers.items[sec].offset;
            copyInto(buffer, offset, ts.bytes);
            scrubRelocationSlots(buffer[offset..][0..ts.bytes.len], ts.fixups, .text);
            const rela_sec = sections.text_relas[idx];
            if (rela_sec != 0) {
                writeRelaRecords(buffer, sections.headers.items[rela_sec].offset, text_relas.slice(idx));
            }
        }
    }
    if (use_data_sections) {
        for (split_data.entries, 0..) |entry, idx| {
            if (entry.kind != .bss) {
                const sec = sections.data_sections[idx];
                const offset = sections.headers.items[sec].offset;
                copyInto(buffer, offset, entry.symbol.bytes);
            }
            const rela_sec = sections.data_relas[idx];
            if (rela_sec != 0) {
                writeRelaRecords(buffer, sections.headers.items[rela_sec].offset, split_data_relas.slice(idx));
            }
        }
        for (fixups, 0..) |f, f_idx| {
            const owner = split_data.fixup_owner[f_idx];
            if (owner == SplitDataLayout.no_owner) continue;
            const sym = split_data.entries[owner].symbol;
            const sec = sections.data_sections[owner];
            const offset = sections.headers.items[sec].offset;
            const local_place: usize = @intCast((f.offset - sym.offset) + f.site.at);
            fixup.clear(f.site, buffer[offset + local_place ..][0..f.site.bytes]);
        }
    }
    for (relocation_targets, contents) |target, bytes| {
        const section = sections.of(target);
        if (section == 0) continue;
        const offset = sections.headers.items[section].offset;
        copyInto(buffer, offset, bytes);
        scrubRelocationSlots(buffer[offset..][0..bytes.len], fixups, target);
    }
    for (relocation_targets) |target| {
        const section = sections.rela[@backingInt(target)];
        if (section == 0) continue;
        writeRelaRecords(buffer, sections.headers.items[section].offset, groups.slice(target));
    }
    for (input.extra_sections, 0..) |extra, idx| {
        const sec = sections.extra_sections[idx];
        copyInto(buffer, sections.headers.items[sec].offset, extra.bytes);
        const rela_sec = sections.extra_relas[idx];
        if (rela_sec != 0) {
            writeRelaRecords(buffer, sections.headers.items[rela_sec].offset, extra_relas.slice(idx));
        }
    }
    const shndx_off: ?usize = if (sections.symtab_shndx != 0) sections.headers.items[sections.symtab_shndx].offset else null;
    writeSymbolRecords(buffer, sections.headers.items[sections.symbols].offset, shndx_off, symbols.records.items);
    copyInto(buffer, sections.headers.items[sections.strings].offset, symbols.strings.bytes());
    const shstr_off = sections.headers.items[sections.names].offset;
    copyInto(buffer, shstr_off, Sections.names_text);
    if (sections.relro != 0) copyInto(buffer, shstr_off + Sections.names_text.len, Sections.relro_names);
    if (sections.tdata != 0 or sections.tbss != 0) copyInto(buffer, shstr_off + sections.threadNamesAt(), Sections.thread_names);
    if (sections.text_names.items.len != 0) copyInto(buffer, shstr_off + sections.textNamesAt(), sections.text_names.items);
    if (sections.data_names.items.len != 0) copyInto(buffer, shstr_off + sections.dataNamesAt(), sections.data_names.items);
    if (sections.extra_names.items.len != 0) copyInto(buffer, shstr_off + sections.extraNamesAt(), sections.extra_names.items);
    if (sections.symtab_shndx != 0) copyInto(buffer, shstr_off + sections.symtabShndxNameAt(), Sections.symtab_shndx_name);
    writeElfHeader(buffer, .{
        .machine = switch (architecture) {
            .x86_64 => std.elf.EM.X86_64,
            .aarch64 => std.elf.EM.AARCH64,
            .riscv64 => std.elf.EM.RISCV,
        },
        .section_header_offset = layout.headers,
        .section_count = @intCast(sections.headers.items.len),
        .section_string_table_index = sections.names,
    });
    sections.write(buffer, layout.headers);
    std.debug.assert(buffer.len >= input.text.len);
    return buffer;
}

const Sections = struct {
    headers: std.ArrayListUnmanaged(SectionHeader) = .empty,
    text: u32 = 0,
    rodata: u32 = 0,
    data: u32 = 0,
    bss: u32 = 0,
    relro: u32 = 0,
    tdata: u32 = 0,
    tbss: u32 = 0,
    rela: [relocation_target_count]u32 = @splat(0),
    symbols: u32 = 0,
    symtab_shndx: u32 = 0,
    strings: u32 = 0,
    names: u32 = 0,
    extra_sections: [16]u32 = @splat(0),
    extra_relas: [16]u32 = @splat(0),
    extra_count: usize = 0,
    extra_names: std.ArrayListUnmanaged(u8) = .empty,
    text_sections: []u32 = &.{},
    text_relas: []u32 = &.{},
    text_names: std.ArrayListUnmanaged(u8) = .empty,
    data_sections: []u32 = &.{},
    data_relas: []u32 = &.{},
    data_names: std.ArrayListUnmanaged(u8) = .empty,

    fn deinit(self: *Sections, allocator: Allocator) void {
        self.headers.deinit(allocator);
        self.extra_names.deinit(allocator);
        self.text_names.deinit(allocator);
        self.data_names.deinit(allocator);
        if (self.text_sections.len != 0) allocator.free(self.text_sections);
        if (self.text_relas.len != 0) allocator.free(self.text_relas);
        if (self.data_sections.len != 0) allocator.free(self.data_sections);
        if (self.data_relas.len != 0) allocator.free(self.data_relas);
    }

    fn textNamesAt(self: *const Sections) usize {
        return self.threadNamesAt() + if (self.tdata != 0 or self.tbss != 0) thread_names.len else 0;
    }

    fn dataNamesAt(self: *const Sections) usize {
        return self.textNamesAt() + self.text_names.items.len;
    }

    fn extraNamesAt(self: *const Sections) usize {
        return self.dataNamesAt() + self.data_names.items.len;
    }

    fn symtabShndxNameAt(self: *const Sections) usize {
        return self.extraNamesAt() + self.extra_names.items.len;
    }

    fn addSymtabShndx(self: *Sections, allocator: Allocator, symbol_count: usize) ObjectError!void {
        const name_off = std.math.cast(u32, self.symtabShndxNameAt()) orelse return error.ObjectSizeOverflow;
        const table_size = std.math.mul(usize, symbol_count, 4) catch return error.ObjectSizeOverflow;
        self.symtab_shndx = try self.addNamed(allocator, name_off, .{
            .section_type = std.elf.SHT_SYMTAB_SHNDX,
            .size = table_size,
            .link = self.symbols,
            .alignment = 4,
            .entry_size = 4,
        });
        self.headers.items[self.names].size = self.symtabShndxNameAt() + symtab_shndx_name.len;
    }

    fn addExtra(self: *Sections, allocator: Allocator, extras: []const ExtraSection) ObjectError!void {
        if (extras.len == 0) return;
        if (extras.len > self.extra_sections.len) return error.ObjectSizeOverflow;
        const base_names = self.extraNamesAt();
        for (extras, 0..) |extra, idx| {
            try validateAlignment(extra.alignment);
            const name_start = base_names + self.extra_names.items.len;
            var sec_name_off = std.math.cast(u32, name_start) orelse return error.ObjectSizeOverflow;
            var rela_name_off: u32 = 0;
            if (extra.relocations.len != 0) {
                rela_name_off = sec_name_off;
                try self.extra_names.appendSlice(allocator, ".rela");
                sec_name_off = rela_name_off + @as(u32, ".rela".len);
            }
            try self.extra_names.appendSlice(allocator, extra.name);
            try self.extra_names.append(allocator, 0);
            const sec_idx = try self.addNamed(allocator, sec_name_off, .{
                .section_type = extra.section_type,
                .flags = extra.flags,
                .size = extra.bytes.len,
                .alignment = extra.alignment,
                .entry_size = extra.entry_size,
            });
            self.extra_sections[idx] = sec_idx;
            if (extra.relocations.len != 0) {
                var rh = relaHeader(sec_idx);
                rh.link = self.symbols;
                rh.size = std.math.mul(usize, extra.relocations.len, rela_size) catch {
                    return error.ObjectSizeOverflow;
                };
                self.extra_relas[idx] = try self.addNamed(allocator, rela_name_off, rh);
            }
        }
        self.extra_count = extras.len;
        self.headers.items[self.names].size = base_names + self.extra_names.items.len;
    }

    const names_text = "\x00.text\x00.rodata\x00.data\x00.bss\x00.rela.text\x00" ++
        ".rela.rodata\x00.rela.data\x00.symtab\x00.strtab\x00.shstrtab\x00" ++
        ".note.GNU-stack\x00";
    const relro_names = ".rela.data.rel.ro\x00";
    const thread_names = ".rela.tdata\x00.tbss\x00";
    const symtab_shndx_name = ".symtab_shndx\x00";
    const Layout = struct { headers: usize, size: usize };

    fn of(self: *const Sections, target: RelocationTarget) u32 {
        return switch (target) {
            .text => self.text,
            .rodata => self.rodata,
            .data => self.data,
            .relro => self.relro,
            .thread => self.tdata,
        };
    }

    fn init(
        allocator: Allocator,
        input: RelocatableObject,
        fixups: []const fixup.Fixup,
        rodata: DataSectionLayout,
        data_sec: DataSectionLayout,
        bss: DataSectionLayout,
        relro: DataSectionLayout,
        tdata: DataSectionLayout,
        tbss: DataSectionLayout,
        split_data: SplitDataLayout,
    ) ObjectError!Sections {
        var self: Sections = .{};
        errdefer self.deinit(allocator);
        try self.headers.append(allocator, .null_header);
        const use_text_sections = input.text_sections.len != 0;
        const use_data_sections = use_text_sections or input.data_sections;
        if (use_data_sections) {
            const has_thread = tdata.size != 0 or tbss.size != 0;
            const text_base = names_text.len + (if (has_thread) thread_names.len else 0);
            var text_rela_name_offs: []u32 = &.{};
            defer if (text_rela_name_offs.len != 0) allocator.free(text_rela_name_offs);
            if (use_text_sections) {
                self.text_sections = try allocator.alloc(u32, input.text_sections.len);
                self.text_relas = try allocator.alloc(u32, input.text_sections.len);
                @memset(self.text_relas, 0);
                text_rela_name_offs = try allocator.alloc(u32, input.text_sections.len);
                for (input.text_sections, 0..) |ts, idx| {
                    const name_start = text_base + self.text_names.items.len;
                    var sec_name_off = std.math.cast(u32, name_start) orelse return error.ObjectSizeOverflow;
                    var rela_name_off: u32 = 0;
                    if (ts.fixups.len != 0) {
                        rela_name_off = sec_name_off;
                        try self.text_names.appendSlice(allocator, ".rela");
                        sec_name_off = rela_name_off + @as(u32, ".rela".len);
                    }
                    try self.text_names.appendSlice(allocator, ".text.");
                    try self.text_names.appendSlice(allocator, ts.name);
                    try self.text_names.append(allocator, 0);
                    text_rela_name_offs[idx] = rela_name_off;
                    self.text_sections[idx] = try self.addNamed(allocator, sec_name_off, .{
                        .section_type = std.elf.SHT_PROGBITS,
                        .flags = std.elf.SHF_ALLOC | std.elf.SHF_EXECINSTR,
                        .size = ts.bytes.len,
                        .alignment = ts.alignment,
                    });
                }
            } else {
                self.text = try self.add(allocator, ".text", .{
                    .section_type = std.elf.SHT_PROGBITS,
                    .flags = std.elf.SHF_ALLOC | std.elf.SHF_EXECINSTR,
                    .size = input.text.len,
                    .alignment = input.text_alignment,
                });
            }
            const data_base = text_base + self.text_names.items.len;
            var data_rela_name_offs: []u32 = &.{};
            defer if (data_rela_name_offs.len != 0) allocator.free(data_rela_name_offs);
            if (split_data.entries.len != 0) {
                self.data_sections = try allocator.alloc(u32, split_data.entries.len);
                self.data_relas = try allocator.alloc(u32, split_data.entries.len);
                @memset(self.data_relas, 0);
                data_rela_name_offs = try allocator.alloc(u32, split_data.entries.len);
                for (split_data.entries, 0..) |entry, idx| {
                    const name_start = data_base + self.data_names.items.len;
                    var sec_name_off = std.math.cast(u32, name_start) orelse return error.ObjectSizeOverflow;
                    var rela_name_off: u32 = 0;
                    if (split_data.rela_counts[idx] != 0) {
                        rela_name_off = sec_name_off;
                        try self.data_names.appendSlice(allocator, ".rela");
                        sec_name_off = rela_name_off + @as(u32, ".rela".len);
                    }
                    try self.data_names.appendSlice(allocator, entry.kind.prefix());
                    try self.data_names.appendSlice(allocator, entry.symbol.name);
                    try self.data_names.append(allocator, 0);
                    data_rela_name_offs[idx] = rela_name_off;
                    const merge_string = input.merge_strings and isMergeableStringEntry(entry, split_data.rela_counts[idx]);
                    self.data_sections[idx] = try self.addNamed(allocator, sec_name_off, .{
                        .section_type = entry.kind.sectionType(),
                        .flags = entry.kind.flags() | (if (merge_string) @as(u64, std.elf.SHF_MERGE | std.elf.SHF_STRINGS) else 0),
                        .size = @intCast(entry.symbol.size),
                        .alignment = entry.symbol.alignment,
                        .entry_size = if (merge_string) 1 else 0,
                    });
                }
            }
            const thread_at: u32 = @intCast(names_text.len);
            if (tdata.size != 0) self.tdata = try self.addNamed(allocator, thread_at + @as(u32, ".rela".len), .{
                .section_type = std.elf.SHT_PROGBITS,
                .flags = std.elf.SHF_ALLOC | std.elf.SHF_WRITE | std.elf.SHF_TLS,
                .size = tdata.size,
                .alignment = tdata.alignment,
            });
            if (tbss.size != 0) self.tbss = try self.addNamed(allocator, thread_at + @as(u32, ".rela.tdata\x00".len), .{
                .section_type = std.elf.SHT_NOBITS,
                .flags = std.elf.SHF_ALLOC | std.elf.SHF_WRITE | std.elf.SHF_TLS,
                .size = tbss.size,
                .alignment = tbss.alignment,
            });
            std.debug.assert(text_base == self.textNamesAt());
            std.debug.assert(data_base == self.dataNamesAt());
            if (input.extra_sections.len > self.extra_sections.len) return error.ObjectSizeOverflow;
            var extra_rela_name_offs: [16]u32 = @splat(0);
            const extra_base = self.extraNamesAt();
            for (input.extra_sections, 0..) |extra, idx| {
                try validateAlignment(extra.alignment);
                const name_start = extra_base + self.extra_names.items.len;
                var sec_name_off: u32 = @intCast(name_start);
                if (extra.relocations.len != 0) {
                    extra_rela_name_offs[idx] = @intCast(name_start);
                    try self.extra_names.appendSlice(allocator, ".rela");
                    sec_name_off = extra_rela_name_offs[idx] + @as(u32, ".rela".len);
                }
                try self.extra_names.appendSlice(allocator, extra.name);
                try self.extra_names.append(allocator, 0);
                self.extra_sections[idx] = try self.addNamed(allocator, sec_name_off, .{
                    .section_type = extra.section_type,
                    .flags = extra.flags,
                    .size = extra.bytes.len,
                    .alignment = extra.alignment,
                    .entry_size = extra.entry_size,
                });
            }
            self.extra_count = input.extra_sections.len;
            _ = try self.add(allocator, ".note.GNU-stack", .{
                .section_type = std.elf.SHT_PROGBITS,
                .flags = if (input.executable_stack) std.elf.SHF_EXECINSTR else 0,
                .alignment = 1,
            });
            self.symbols = try self.add(allocator, ".symtab", .{
                .section_type = std.elf.SHT_SYMTAB,
                .alignment = 8,
                .entry_size = sym_size,
            });
            self.strings = try self.add(allocator, ".strtab", .{ .section_type = std.elf.SHT_STRTAB, .alignment = 1 });
            self.names = try self.add(allocator, ".shstrtab", .{
                .section_type = std.elf.SHT_STRTAB,
                .size = self.extraNamesAt() + self.extra_names.items.len,
                .alignment = 1,
            });
            self.headers.items[self.symbols].link = self.strings;
            try self.addRelocationSections(allocator, fixups);
            for (self.rela) |section| {
                if (section != 0) self.headers.items[section].link = self.symbols;
            }
            for (input.extra_sections, 0..) |extra, idx| {
                if (extra.relocations.len == 0) continue;
                var rh = relaHeader(self.extra_sections[idx]);
                rh.link = self.symbols;
                rh.size = std.math.mul(usize, extra.relocations.len, rela_size) catch {
                    return error.ObjectSizeOverflow;
                };
                self.extra_relas[idx] = try self.addNamed(allocator, extra_rela_name_offs[idx], rh);
            }
            for (input.text_sections, 0..) |ts, idx| {
                if (ts.fixups.len == 0) continue;
                var rh = relaHeader(self.text_sections[idx]);
                rh.link = self.symbols;
                rh.size = std.math.mul(usize, ts.fixups.len, rela_size) catch {
                    return error.ObjectSizeOverflow;
                };
                self.text_relas[idx] = try self.addNamed(allocator, text_rela_name_offs[idx], rh);
            }
            for (split_data.rela_counts, 0..) |count, idx| {
                if (count == 0) continue;
                var rh = relaHeader(self.data_sections[idx]);
                rh.link = self.symbols;
                rh.size = std.math.mul(usize, count, rela_size) catch {
                    return error.ObjectSizeOverflow;
                };
                self.data_relas[idx] = try self.addNamed(allocator, data_rela_name_offs[idx], rh);
            }
            return self;
        }
        self.text = try self.add(allocator, ".text", .{
            .section_type = std.elf.SHT_PROGBITS,
            .flags = std.elf.SHF_ALLOC | std.elf.SHF_EXECINSTR,
            .size = input.text.len,
            .alignment = input.text_alignment,
        });
        if (rodata.size != 0) self.rodata = try self.add(allocator, ".rodata", .{
            .section_type = std.elf.SHT_PROGBITS,
            .flags = std.elf.SHF_ALLOC,
            .size = rodata.size,
            .alignment = rodata.alignment,
        });
        if (data_sec.size != 0) self.data = try self.add(allocator, ".data", .{
            .section_type = std.elf.SHT_PROGBITS,
            .flags = std.elf.SHF_ALLOC | std.elf.SHF_WRITE,
            .size = data_sec.size,
            .alignment = data_sec.alignment,
        });
        if (bss.size != 0) self.bss = try self.add(allocator, ".bss", .{
            .section_type = std.elf.SHT_NOBITS,
            .flags = std.elf.SHF_ALLOC | std.elf.SHF_WRITE,
            .size = bss.size,
            .alignment = bss.alignment,
        });
        if (relro.size != 0) self.relro = try self.addNamed(allocator, names_text.len + ".rela".len, .{
            .section_type = std.elf.SHT_PROGBITS,
            .flags = std.elf.SHF_ALLOC | std.elf.SHF_WRITE,
            .size = relro.size,
            .alignment = relro.alignment,
        });
        const thread_at: u32 = @intCast(names_text.len + @as(usize, if (relro.size != 0) relro_names.len else 0));
        if (tdata.size != 0) self.tdata = try self.addNamed(allocator, thread_at + @as(u32, ".rela".len), .{
            .section_type = std.elf.SHT_PROGBITS,
            .flags = std.elf.SHF_ALLOC | std.elf.SHF_WRITE | std.elf.SHF_TLS,
            .size = tdata.size,
            .alignment = tdata.alignment,
        });
        if (tbss.size != 0) self.tbss = try self.addNamed(allocator, thread_at + @as(u32, ".rela.tdata\x00".len), .{
            .section_type = std.elf.SHT_NOBITS,
            .flags = std.elf.SHF_ALLOC | std.elf.SHF_WRITE | std.elf.SHF_TLS,
            .size = tbss.size,
            .alignment = tbss.alignment,
        });
        try self.addRelocationSections(allocator, fixups);
        self.symbols = try self.add(allocator, ".symtab", .{
            .section_type = std.elf.SHT_SYMTAB,
            .alignment = 8,
            .entry_size = sym_size,
        });
        self.strings = try self.add(allocator, ".strtab", .{ .section_type = std.elf.SHT_STRTAB, .alignment = 1 });
        self.names = try self.add(allocator, ".shstrtab", .{
            .section_type = std.elf.SHT_STRTAB,
            .size = self.threadNamesAt() + if (self.tdata != 0 or self.tbss != 0) thread_names.len else 0,
            .alignment = 1,
        });
        _ = try self.add(allocator, ".note.GNU-stack", .{
            .section_type = std.elf.SHT_PROGBITS,
            .flags = if (input.executable_stack) std.elf.SHF_EXECINSTR else 0,
            .alignment = 1,
        });
        self.headers.items[self.symbols].link = self.strings;
        for (self.rela) |section| {
            if (section != 0) self.headers.items[section].link = self.symbols;
        }
        return self;
    }

    fn threadNamesAt(self: *const Sections) usize {
        return names_text.len + if (self.relro != 0) relro_names.len else 0;
    }

    fn addRelocationSections(self: *Sections, allocator: Allocator, fixups: []const fixup.Fixup) ObjectError!void {
        if (self.text != 0 and relocationCount(fixups, .text) != 0) {
            self.rela[@backingInt(RelocationTarget.text)] =
                try self.add(allocator, ".rela.text", relaHeader(self.text));
        }
        if (self.rodata != 0 and relocationCount(fixups, .rodata) != 0) {
            self.rela[@backingInt(RelocationTarget.rodata)] =
                try self.add(allocator, ".rela.rodata", relaHeader(self.rodata));
        }
        if (self.data != 0 and relocationCount(fixups, .data) != 0) {
            self.rela[@backingInt(RelocationTarget.data)] =
                try self.add(allocator, ".rela.data", relaHeader(self.data));
        }
        if (self.relro != 0 and relocationCount(fixups, .relro) != 0) {
            self.rela[@backingInt(RelocationTarget.relro)] =
                try self.addNamed(allocator, names_text.len, relaHeader(self.relro));
        }
        if (self.tdata != 0 and relocationCount(fixups, .thread) != 0) {
            self.rela[@backingInt(RelocationTarget.thread)] =
                try self.addNamed(allocator, @intCast(self.threadNamesAt()), relaHeader(self.tdata));
        }
    }

    fn relaHeader(target_section: u32) SectionHeader {
        return .{
            .section_type = std.elf.SHT_RELA,
            .info = target_section,
            .alignment = 8,
            .entry_size = rela_size,
        };
    }

    fn add(self: *Sections, allocator: Allocator, comptime name: []const u8, header: SectionHeader) ObjectError!u32 {
        return self.addNamed(allocator, comptime std.mem.indexOf(u8, names_text, name).?, header);
    }

    fn addNamed(self: *Sections, allocator: Allocator, name: u32, header: SectionHeader) ObjectError!u32 {
        if (self.headers.items.len >= std.math.maxInt(u32)) return error.ObjectSizeOverflow;
        const index: u32 = @intCast(self.headers.items.len);
        var placed = header;
        placed.name = name;
        try self.headers.append(allocator, placed);
        return index;
    }

    fn place(
        self: *Sections,
        symbols: *const Symbols,
        groups: RelocationGroups,
    ) ObjectError!Layout {
        const shnum = std.math.cast(u32, self.headers.items.len) orelse return error.ObjectSizeOverflow;
        self.headers.items[0].size = if (shnum >= std.elf.SHN_LORESERVE) shnum else 0;
        self.headers.items[0].link = if (self.names >= std.elf.SHN_LORESERVE) self.names else 0;
        self.headers.items[self.symbols].size = std.math.mul(usize, symbols.records.items.len, sym_size) catch {
            return error.ObjectSizeOverflow;
        };
        self.headers.items[self.symbols].info = symbols.first_global;
        self.headers.items[self.strings].size = symbols.strings.bytes().len;
        for (self.rela, groups.counts) |section, count| {
            if (section == 0) {
                std.debug.assert(count == 0);
                continue;
            }
            self.headers.items[section].size = std.math.mul(usize, count, rela_size) catch {
                return error.ObjectSizeOverflow;
            };
        }
        var offset: usize = ehdr_size;
        for (self.headers.items[1..]) |*header| {
            const mask = header.alignment - 1;
            const aligned = std.math.add(usize, offset, mask) catch return error.ObjectSizeOverflow;
            offset = aligned & ~mask;
            header.offset = offset;
            if (header.section_type == std.elf.SHT_NOBITS) continue;
            offset = std.math.add(usize, offset, header.size) catch return error.ObjectSizeOverflow;
        }
        const padded = std.math.add(usize, offset, 7) catch return error.ObjectSizeOverflow;
        const headers = padded & ~@as(usize, 7);
        const size = std.math.add(usize, headers, self.headers.items.len * shdr_size) catch {
            return error.ObjectSizeOverflow;
        };
        std.debug.assert(size >= headers);
        return .{ .headers = headers, .size = size };
    }

    fn write(self: *const Sections, buffer: []u8, table_offset: usize) void {
        for (self.headers.items, 0..) |header, index| {
            writeSectionHeader(buffer, table_offset, @intCast(index), header);
        }
    }
};

const Symbols = struct {
    records: std.ArrayListUnmanaged(SymbolRecord) = .empty,
    indices: std.StringHashMapUnmanaged(u32) = .{},
    strings: StringTable,
    first_global: u32 = 0,
    has_extended_section: bool = false,
    extra_section_syms: [16]u32 = @splat(0),

    fn init(allocator: Allocator) Allocator.Error!Symbols {
        return .{ .strings = try StringTable.init(allocator) };
    }

    fn deinit(self: *Symbols, allocator: Allocator) void {
        self.records.deinit(allocator);
        self.indices.deinit(allocator);
        self.strings.deinit(allocator);
        self.* = undefined;
    }

    fn collect(
        self: *Symbols,
        allocator: Allocator,
        sections: *const Sections,
        layouts: SymbolLayouts,
        split_data: SplitDataLayout,
        use_data_sections: bool,
        text: []const TextSymbol,
        text_sections: []const TextSection,
        fixups: []const fixup.Fixup,
        extra_sections: []const ExtraSection,
        sort_undef_symbols: bool,
    ) ObjectError!void {
        std.debug.assert(self.records.items.len == 0);
        const data_sections = [_]DataSectionSymbols{
            .{ .section = sections.rodata, .symbols = layouts.rodata },
            .{ .section = sections.data, .symbols = layouts.data },
            .{ .section = sections.bss, .symbols = layouts.bss },
            .{ .section = sections.relro, .symbols = layouts.relro },
            .{ .section = sections.tdata, .symbols = layouts.tdata, .kind = .tls },
            .{ .section = sections.tbss, .symbols = layouts.tbss, .kind = .tls },
        };
        try self.add(allocator, .{});
        if (text_sections.len != 0) {
            for (sections.text_sections) |sec| {
                try self.add(allocator, .{ .kind = .section, .section = sec });
            }
        } else {
            try self.add(allocator, .{ .kind = .section, .section = sections.text });
        }
        if (use_data_sections) {
            for (sections.data_sections) |sec| {
                try self.add(allocator, .{ .kind = .section, .section = sec });
            }
        }
        for (data_sections) |entry| {
            if (entry.section == 0) continue;
            try self.add(allocator, .{ .kind = .section, .section = entry.section });
        }
        var need_extra_sym: [16]bool = @splat(false);
        for (extra_sections) |extra| {
            for (extra.relocations) |r| {
                switch (r.target) {
                    .extra_section => |eidx| {
                        if (eidx >= extra_sections.len) return error.MissingRelocationSymbol;
                        need_extra_sym[eidx] = true;
                    },
                    else => {},
                }
            }
        }
        for (0..extra_sections.len) |eidx| {
            if (!need_extra_sym[eidx]) continue;
            self.extra_section_syms[eidx] = @intCast(self.records.items.len);
            try self.add(allocator, .{ .kind = .section, .section = sections.extra_sections[eidx] });
        }
        if (use_data_sections) {
            try self.splitData(allocator, sections.data_sections, split_data.entries, .local);
        }
        for (data_sections) |entry| {
            if (entry.section == 0) continue;
            try self.dataSymbols(allocator, entry.section, entry.symbols, .local, entry.kind);
        }
        if (text_sections.len != 0) {
            try self.sectionFunctions(allocator, sections.text_sections, text_sections, .local);
        } else {
            try self.functions(allocator, sections.text, text, .local);
        }
        self.first_global = @intCast(self.records.items.len);
        if (use_data_sections) {
            try self.splitData(allocator, sections.data_sections, split_data.entries, .global);
        }
        for (data_sections) |entry| {
            if (entry.section == 0) continue;
            try self.dataSymbols(allocator, entry.section, entry.symbols, .global, entry.kind);
        }
        if (text_sections.len != 0) {
            try self.sectionFunctions(allocator, sections.text_sections, text_sections, .global);
        } else {
            try self.functions(allocator, sections.text, text, .global);
        }
        if (sort_undef_symbols) {
            const UndefEntry = struct {
                name: []const u8,
                kind: SymbolKind,
            };
            var undef_map: std.StringHashMapUnmanaged(SymbolKind) = .empty;
            defer undef_map.deinit(allocator);
            var undef_list: std.ArrayListUnmanaged(UndefEntry) = .empty;
            defer undef_list.deinit(allocator);
            for (text_sections) |ts| {
                for (ts.fixups) |f| {
                    if (self.indices.contains(f.symbol) or undef_map.contains(f.symbol)) continue;
                    const kind: SymbolKind = switch (f.target) {
                        .unknown => .none,
                        .function => .function,
                        .object => .object,
                        .thread => .tls,
                    };
                    try undef_map.put(allocator, f.symbol, kind);
                    try undef_list.append(allocator, .{ .name = f.symbol, .kind = kind });
                }
            }
            for (fixups) |f| {
                if (self.indices.contains(f.symbol) or undef_map.contains(f.symbol)) continue;
                const kind: SymbolKind = switch (f.target) {
                    .unknown => .none,
                    .function => .function,
                    .object => .object,
                    .thread => .tls,
                };
                try undef_map.put(allocator, f.symbol, kind);
                try undef_list.append(allocator, .{ .name = f.symbol, .kind = kind });
            }
            if (undef_list.items.len > 1) {
                std.mem.sort(UndefEntry, undef_list.items, {}, struct {
                    fn less(_: void, a: UndefEntry, b: UndefEntry) bool {
                        return std.mem.lessThan(u8, a.name, b.name);
                    }
                }.less);
            }
            for (undef_list.items) |u| {
                try self.add(allocator, .{
                    .name = u.name,
                    .binding = .global,
                    .kind = u.kind,
                    .section = std.elf.SHN_UNDEF,
                });
            }
        } else {
            for (text_sections) |ts| {
                for (ts.fixups) |f| {
                    if (self.indices.contains(f.symbol)) continue;
                    try self.add(allocator, .{
                        .name = f.symbol,
                        .binding = .global,
                        .kind = switch (f.target) {
                            .unknown => .none,
                            .function => .function,
                            .object => .object,
                            .thread => .tls,
                        },
                        .section = std.elf.SHN_UNDEF,
                    });
                }
            }
            for (fixups) |f| {
                if (self.indices.contains(f.symbol)) continue;
                try self.add(allocator, .{
                    .name = f.symbol,
                    .binding = .global,
                    .kind = switch (f.target) {
                        .unknown => .none,
                        .function => .function,
                        .object => .object,
                        .thread => .tls,
                    },
                    .section = std.elf.SHN_UNDEF,
                });
            }
        }
        std.debug.assert(self.first_global <= self.records.items.len);
    }

    fn sectionFunctions(
        self: *Symbols,
        allocator: Allocator,
        section_indices: []const u32,
        text_sections: []const TextSection,
        binding: data.DataSymbolBinding,
    ) ObjectError!void {
        for (text_sections, section_indices) |ts, sec| {
            if (ts.binding != binding) continue;
            try self.add(allocator, .{
                .name = ts.name,
                .binding = if (binding == .local) .local else .global,
                .kind = .function,
                .section = sec,
                .value = 0,
                .size = ts.symbol_size orelse ts.bytes.len,
            });
        }
    }

    fn functions(
        self: *Symbols,
        allocator: Allocator,
        section: u32,
        text: []const TextSymbol,
        binding: data.DataSymbolBinding,
    ) ObjectError!void {
        for (text) |symbol| {
            if (symbol.binding != binding) continue;
            try self.add(allocator, .{
                .name = symbol.name,
                .binding = if (binding == .local) .local else .global,
                .kind = .function,
                .section = section,
                .value = symbol.offset,
                .size = symbol.size,
            });
        }
    }

    fn splitData(
        self: *Symbols,
        allocator: Allocator,
        section_indices: []const u32,
        entries: []const SplitDataEntry,
        binding: data.DataSymbolBinding,
    ) ObjectError!void {
        for (entries, section_indices) |entry, sec| {
            if (entry.symbol.binding != binding) continue;
            try self.add(allocator, .{
                .name = entry.symbol.name,
                .binding = if (binding == .local) .local else .global,
                .kind = .object,
                .section = sec,
                .value = 0,
                .size = entry.symbol.size,
            });
        }
    }

    fn dataSymbols(
        self: *Symbols,
        allocator: Allocator,
        section: u32,
        symbols: []const DataSymbolLayout,
        binding: data.DataSymbolBinding,
        kind: SymbolKind,
    ) ObjectError!void {
        for (symbols) |symbol| {
            if (symbol.binding != binding) continue;
            try self.add(allocator, .{
                .name = symbol.name,
                .binding = if (binding == .local) .local else .global,
                .kind = kind,
                .section = section,
                .value = symbol.offset,
                .size = symbol.size,
            });
        }
    }

    fn add(self: *Symbols, allocator: Allocator, fields: SymbolFields) ObjectError!void {
        if (fields.section >= std.elf.SHN_LORESERVE) self.has_extended_section = true;
        try appendSymbol(allocator, &self.strings, &self.records, &self.indices, fields);
    }
};

const RelocationTarget = fixup.Section;

const relocation_targets = std.enums.values(RelocationTarget);
const relocation_target_count = relocation_targets.len;

const TargetBytes = [relocation_target_count][]const u8;

const SymbolLayouts = struct {
    rodata: []const DataSymbolLayout,
    data: []const DataSymbolLayout,
    bss: []const DataSymbolLayout,
    relro: []const DataSymbolLayout,
    tdata: []const DataSymbolLayout,
    tbss: []const DataSymbolLayout,
};

const DataSectionSymbols = struct { section: u32, symbols: []const DataSymbolLayout, kind: SymbolKind = .object };

fn relocationTarget(section: []const u8) ObjectError!RelocationTarget {
    if (std.mem.eql(u8, section, ".text")) return .text;
    if (std.mem.eql(u8, section, ".rodata")) return .rodata;
    if (std.mem.eql(u8, section, ".data")) return .data;
    if (std.mem.eql(u8, section, ".data.rel.ro")) return .relro;
    if (std.mem.eql(u8, section, ".tdata")) return .thread;
    return error.UnsupportedRelocation;
}

fn relocationCount(fixups: []const fixup.Fixup, target: RelocationTarget) usize {
    var count: usize = 0;
    for (fixups) |f| {
        if (f.section == target) count += 1;
    }
    return count;
}

fn adapt(
    allocator: Allocator,
    relocations: []const Relocation,
    fixups: []const fixup.Fixup,
) ObjectError![]fixup.Fixup {
    const out = try allocator.alloc(fixup.Fixup, relocations.len + fixups.len);
    errdefer allocator.free(out);
    for (relocations, out[0..relocations.len]) |relocation, *f| f.* = try fixupOf(relocation);
    @memcpy(out[relocations.len..], fixups);
    return out;
}

fn fixupOf(relocation: Relocation) ObjectError!fixup.Fixup {
    if (relocation.width_bits != 32 and relocation.width_bits != 64) return error.UnsupportedRelocation;
    const wide = relocation.width_bits == 64;
    const window_end: u8 = if (relocation.addend == 0) 4 else 0;
    const site: fixup.Site = switch (relocation.kind) {
        .call => if (wide) fixup.absolute(8, false) else fixup.relative32(window_end, false),
        .plt => if (wide) return error.UnsupportedRelocation else fixup.relative32(window_end, false),
        .absolute => fixup.absolute(if (wide) 8 else 4, false),
        .relative => if (wide) return error.UnsupportedRelocation else fixup.relative32(0, false),
        .got => if (wide) return error.UnsupportedRelocation else fixup.relative32(0, true),
        .unknown => return error.UnsupportedRelocation,
    };
    return .{
        .section = try relocationTarget(relocation.section),
        .offset = relocation.offset,
        .symbol = relocation.symbol,
        .target = switch (relocation.kind) {
            .call, .plt => .function,
            else => .unknown,
        },
        .addend = relocation.addend,
        .site = site,
    };
}

const RelocationGroups = struct {
    records: []RelaRecord = &.{},
    starts: [relocation_target_count]usize = @splat(0),
    counts: [relocation_target_count]usize = @splat(0),

    fn slice(self: RelocationGroups, target: RelocationTarget) []const RelaRecord {
        const index = @backingInt(target);
        return self.records[self.starts[index]..][0..self.counts[index]];
    }

    fn deinit(self: *RelocationGroups, allocator: Allocator) void {
        if (self.records.len != 0) allocator.free(self.records);
        self.* = .{};
    }
};

fn collectRelocations(
    allocator: Allocator,
    architecture: fixup.Architecture,
    fixups: []const fixup.Fixup,
    contents: TargetBytes,
    symbols: *const std.StringHashMapUnmanaged(u32),
    split_owners: []const usize,
) ObjectError!RelocationGroups {
    if (fixups.len == 0) return .{};
    var remaining: usize = 0;
    for (fixups, 0..) |_, idx| {
        if (split_owners.len != 0 and split_owners[idx] != SplitDataLayout.no_owner) continue;
        remaining += 1;
    }
    if (remaining == 0) return .{};
    const records = try allocator.alloc(RelaRecord, remaining);
    errdefer allocator.free(records);
    var groups: RelocationGroups = .{ .records = records };
    var written: usize = 0;
    for (relocation_targets) |target| {
        groups.starts[@backingInt(target)] = written;
        const bytes = contents[@backingInt(target)];
        for (fixups, 0..) |f, idx| {
            if (split_owners.len != 0 and split_owners[idx] != SplitDataLayout.no_owner) continue;
            if (f.section != target) continue;
            const symbol_index = symbols.get(f.symbol) orelse
                return error.MissingRelocationSymbol;
            try validateRelocationSlot(bytes.len, f);
            const place: usize = @intCast(f.place());
            const word: u32 = if (f.site.bytes >= 4) std.mem.readInt(u32, bytes[place..][0..4], .little) else 0;
            const relocation_type = fixup.elfType(architecture, f, word) catch return error.UnsupportedRelocation;
            records[written] = .{
                .offset = f.place(),
                .info = (@as(u64, symbol_index) << 32) | relocation_type,
                .addend = fixup.elfAddend(f),
            };
            written += 1;
        }
        const start = groups.starts[@backingInt(target)];
        std.mem.sort(RelaRecord, records[start..written], {}, relaRecordLess);
        groups.counts[@backingInt(target)] = written - start;
    }
    std.debug.assert(written == remaining);
    return groups;
}

fn relaRecordLess(_: void, a: RelaRecord, b: RelaRecord) bool {
    if (a.offset != b.offset) return a.offset < b.offset;
    if (a.info != b.info) return a.info < b.info;
    return a.addend < b.addend;
}

const SplitDataKind = enum {
    rodata,
    data,
    bss,
    relro,

    fn prefix(self: SplitDataKind) []const u8 {
        return switch (self) {
            .rodata => ".rodata.",
            .data => ".data.",
            .bss => ".bss.",
            .relro => ".data.rel.ro.",
        };
    }

    fn sectionType(self: SplitDataKind) u32 {
        return if (self == .bss) std.elf.SHT_NOBITS else std.elf.SHT_PROGBITS;
    }

    fn flags(self: SplitDataKind) u64 {
        return switch (self) {
            .rodata => std.elf.SHF_ALLOC,
            .data, .bss, .relro => std.elf.SHF_ALLOC | std.elf.SHF_WRITE,
        };
    }
};

const SplitDataEntry = struct {
    kind: SplitDataKind,
    symbol: DataSymbolLayout,
};

fn isMergeableStringEntry(entry: SplitDataEntry, rela_count: usize) bool {
    if (entry.kind != .rodata) return false;
    if (rela_count != 0) return false;
    if (entry.symbol.alignment != 1) return false;
    const bytes = entry.symbol.bytes;
    if (bytes.len == 0 or bytes.len != entry.symbol.size) return false;
    if (bytes[bytes.len - 1] != 0) return false;
    return std.mem.indexOfScalar(u8, bytes[0 .. bytes.len - 1], 0) == null;
}

const SplitDataLayout = struct {
    const no_owner = std.math.maxInt(usize);

    entries: []SplitDataEntry = &.{},
    fixup_owner: []usize = &.{},
    rela_counts: []usize = &.{},

    fn build(
        allocator: Allocator,
        rodata: DataSectionLayout,
        data_sec: DataSectionLayout,
        bss: DataSectionLayout,
        relro: DataSectionLayout,
        fixups: []const fixup.Fixup,
        use_text_sections: bool,
    ) ObjectError!SplitDataLayout {
        const rodata_start: usize = 0;
        const data_start = rodata_start + rodata.symbols.len;
        const bss_start = data_start + data_sec.symbols.len;
        const relro_start = bss_start + bss.symbols.len;
        const total = relro_start + relro.symbols.len;

        var entries: []SplitDataEntry = &.{};
        var rela_counts: []usize = &.{};
        if (total != 0) {
            entries = try allocator.alloc(SplitDataEntry, total);
            errdefer allocator.free(entries);
            for (rodata.symbols, 0..) |sym, i| entries[rodata_start + i] = .{ .kind = .rodata, .symbol = sym };
            for (data_sec.symbols, 0..) |sym, i| entries[data_start + i] = .{ .kind = .data, .symbol = sym };
            for (bss.symbols, 0..) |sym, i| entries[bss_start + i] = .{ .kind = .bss, .symbol = sym };
            for (relro.symbols, 0..) |sym, i| entries[relro_start + i] = .{ .kind = .relro, .symbol = sym };

            rela_counts = try allocator.alloc(usize, total);
            errdefer allocator.free(rela_counts);
            @memset(rela_counts, 0);
        }
        errdefer {
            if (entries.len != 0) allocator.free(entries);
            if (rela_counts.len != 0) allocator.free(rela_counts);
        }

        var fixup_owner: []usize = &.{};
        if (fixups.len != 0) {
            fixup_owner = try allocator.alloc(usize, fixups.len);
            errdefer allocator.free(fixup_owner);
            @memset(fixup_owner, no_owner);
            for (fixups, 0..) |f, f_idx| {
                const owner: ?usize = switch (f.section) {
                    .text => if (use_text_sections) return error.UnsupportedRelocation else null,
                    .thread => null,
                    .rodata => rodata_start + try findDataSymbolForFixup(rodata.symbols, f),
                    .data => data_start + try findDataSymbolForFixup(data_sec.symbols, f),
                    .relro => relro_start + try findDataSymbolForFixup(relro.symbols, f),
                };
                if (owner) |o| {
                    fixup_owner[f_idx] = o;
                    rela_counts[o] += 1;
                }
            }
        }

        return .{
            .entries = entries,
            .fixup_owner = fixup_owner,
            .rela_counts = rela_counts,
        };
    }

    fn deinit(self: *SplitDataLayout, allocator: Allocator) void {
        if (self.entries.len != 0) allocator.free(self.entries);
        if (self.fixup_owner.len != 0) allocator.free(self.fixup_owner);
        if (self.rela_counts.len != 0) allocator.free(self.rela_counts);
        self.* = .{};
    }
};

fn findDataSymbolForFixup(symbols: []const DataSymbolLayout, f: fixup.Fixup) ObjectError!usize {
    if (f.site.bytes == 0) return error.UnsupportedRelocation;
    if (f.offset > std.math.maxInt(usize) - 256) return error.InvalidRelocationOffset;
    if (symbols.len == 0) return error.InvalidRelocationOffset;
    const place = f.place();
    const end = place + f.site.bytes;
    var lo: usize = 0;
    var hi: usize = symbols.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (symbols[mid].offset <= place) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if (lo == 0) return error.InvalidRelocationOffset;
    const idx = lo - 1;
    const sym = symbols[idx];
    if (f.offset < sym.offset or place < sym.offset or end > sym.offset + sym.size) {
        return error.InvalidRelocationOffset;
    }
    return idx;
}

fn collectSplitDataRelocations(
    allocator: Allocator,
    architecture: fixup.Architecture,
    split_data: SplitDataLayout,
    fixups: []const fixup.Fixup,
    symbols: *const std.StringHashMapUnmanaged(u32),
) ObjectError!TextSectionRelocationGroups {
    if (split_data.entries.len == 0 or fixups.len == 0) return .{};
    var total: usize = 0;
    for (split_data.rela_counts) |c| total += c;
    if (total == 0) return .{};

    const records = try allocator.alloc(RelaRecord, total);
    errdefer allocator.free(records);
    const starts = try allocator.alloc(usize, split_data.entries.len);
    errdefer allocator.free(starts);
    const counts = try allocator.alloc(usize, split_data.entries.len);
    errdefer allocator.free(counts);
    const write_pos = try allocator.alloc(usize, split_data.entries.len);
    defer allocator.free(write_pos);

    var cursor: usize = 0;
    for (split_data.rela_counts, 0..) |c, idx| {
        starts[idx] = cursor;
        counts[idx] = c;
        write_pos[idx] = cursor;
        cursor += c;
    }
    std.debug.assert(cursor == total);

    var written: usize = 0;
    for (fixups, 0..) |f, f_idx| {
        const owner = split_data.fixup_owner[f_idx];
        if (owner == SplitDataLayout.no_owner) continue;
        const sym = split_data.entries[owner].symbol;
        var local_f = f;
        local_f.offset = f.offset - sym.offset;
        const symbol_index = symbols.get(local_f.symbol) orelse
            return error.MissingRelocationSymbol;
        try validateRelocationSlot(sym.bytes.len, local_f);
        const place: usize = @intCast(local_f.place());
        const word: u32 = if (local_f.site.bytes >= 4) std.mem.readInt(u32, sym.bytes[place..][0..4], .little) else 0;
        const relocation_type = fixup.elfType(architecture, local_f, word) catch return error.UnsupportedRelocation;
        records[write_pos[owner]] = .{
            .offset = local_f.place(),
            .info = (@as(u64, symbol_index) << 32) | relocation_type,
            .addend = fixup.elfAddend(local_f),
        };
        write_pos[owner] += 1;
        written += 1;
    }
    std.debug.assert(written == total);
    for (starts, counts) |s, c| {
        std.mem.sort(RelaRecord, records[s..][0..c], {}, relaRecordLess);
    }
    return .{ .records = records, .starts = starts, .counts = counts };
}

const TextSectionRelocationGroups = struct {
    records: []RelaRecord = &.{},
    starts: []usize = &.{},
    counts: []usize = &.{},

    fn slice(self: TextSectionRelocationGroups, index: usize) []const RelaRecord {
        return self.records[self.starts[index]..][0..self.counts[index]];
    }

    fn deinit(self: *TextSectionRelocationGroups, allocator: Allocator) void {
        if (self.records.len != 0) allocator.free(self.records);
        if (self.starts.len != 0) allocator.free(self.starts);
        if (self.counts.len != 0) allocator.free(self.counts);
        self.* = .{};
    }
};

fn collectTextSectionRelocations(
    allocator: Allocator,
    architecture: fixup.Architecture,
    text_sections: []const TextSection,
    symbols: *const std.StringHashMapUnmanaged(u32),
) ObjectError!TextSectionRelocationGroups {
    if (text_sections.len == 0) return .{};
    var total: usize = 0;
    for (text_sections) |ts| total += ts.fixups.len;
    if (total == 0) return .{};
    const records = try allocator.alloc(RelaRecord, total);
    errdefer allocator.free(records);
    const starts = try allocator.alloc(usize, text_sections.len);
    errdefer allocator.free(starts);
    const counts = try allocator.alloc(usize, text_sections.len);
    errdefer allocator.free(counts);
    var written: usize = 0;
    for (text_sections, 0..) |ts, idx| {
        starts[idx] = written;
        for (ts.fixups) |f| {
            if (f.section != .text) return error.UnsupportedRelocation;
            const symbol_index = symbols.get(f.symbol) orelse
                return error.MissingRelocationSymbol;
            try validateRelocationSlot(ts.bytes.len, f);
            const place: usize = @intCast(f.place());
            const word: u32 = if (f.site.bytes >= 4) std.mem.readInt(u32, ts.bytes[place..][0..4], .little) else 0;
            const relocation_type = fixup.elfType(architecture, f, word) catch return error.UnsupportedRelocation;
            records[written] = .{
                .offset = f.place(),
                .info = (@as(u64, symbol_index) << 32) | relocation_type,
                .addend = fixup.elfAddend(f),
            };
            written += 1;
        }
        counts[idx] = written - starts[idx];
    }
    std.debug.assert(written == total);
    for (starts, counts) |s, c| {
        std.mem.sort(RelaRecord, records[s..][0..c], {}, relaRecordLess);
    }
    return .{ .records = records, .starts = starts, .counts = counts };
}

const ExtraRelocationGroups = struct {
    records: []RelaRecord = &.{},
    starts: [16]usize = @splat(0),
    counts: [16]usize = @splat(0),

    fn slice(self: ExtraRelocationGroups, index: usize) []const RelaRecord {
        return self.records[self.starts[index]..][0..self.counts[index]];
    }

    fn deinit(self: *ExtraRelocationGroups, allocator: Allocator) void {
        if (self.records.len != 0) allocator.free(self.records);
        self.* = .{};
    }
};

fn elfExtraRelocType(architecture: fixup.Architecture, kind: ExtraRelocation.Kind) u32 {
    return switch (architecture) {
        .x86_64 => switch (kind) {
            .abs64 => @backingInt(std.elf.R_X86_64.@"64"),
            .abs32 => @backingInt(std.elf.R_X86_64.@"32"),
            .pc32 => @backingInt(std.elf.R_X86_64.PC32),
        },
        .aarch64 => switch (kind) {
            .abs64 => @backingInt(std.elf.R_AARCH64.ABS64),
            .abs32 => @backingInt(std.elf.R_AARCH64.ABS32),
            .pc32 => @backingInt(std.elf.R_AARCH64.PREL32),
        },
        .riscv64 => switch (kind) {
            .abs64 => @backingInt(std.elf.R_RISCV.@"64"),
            .abs32 => @backingInt(std.elf.R_RISCV.@"32"),
            .pc32 => @backingInt(std.elf.R_RISCV.@"32_PCREL"),
        },
    };
}

fn collectExtraRelocations(
    allocator: Allocator,
    architecture: fixup.Architecture,
    extras: []const ExtraSection,
    symbols: *const std.StringHashMapUnmanaged(u32),
    extra_section_syms: *const [16]u32,
) ObjectError!ExtraRelocationGroups {
    var total: usize = 0;
    for (extras) |extra| total += extra.relocations.len;
    if (total == 0) return .{};
    const records = try allocator.alloc(RelaRecord, total);
    errdefer allocator.free(records);
    var out: ExtraRelocationGroups = .{ .records = records };
    var written: usize = 0;
    for (extras, 0..) |extra, idx| {
        out.starts[idx] = written;
        for (extra.relocations) |r| {
            const width: u64 = if (r.kind == .abs64) 8 else 4;
            if (r.offset > extra.bytes.len or width > extra.bytes.len - r.offset) {
                return error.InvalidRelocationOffset;
            }
            const sym_idx: u32 = switch (r.target) {
                .text_section => 1,
                .symbol => |name| symbols.get(name) orelse return error.MissingRelocationSymbol,
                .extra_section => |eidx| blk: {
                    if (eidx >= extras.len or extra_section_syms[eidx] == 0) return error.MissingRelocationSymbol;
                    break :blk extra_section_syms[eidx];
                },
            };
            records[written] = .{
                .offset = r.offset,
                .info = (@as(u64, sym_idx) << 32) | elfExtraRelocType(architecture, r.kind),
                .addend = r.addend,
            };
            written += 1;
        }
        std.mem.sort(RelaRecord, records[out.starts[idx]..written], {}, relaRecordLess);
        out.counts[idx] = written - out.starts[idx];
    }
    std.debug.assert(written == total);
    return out;
}

const DataSectionLayout = struct {
    bytes: []u8 = &.{},
    size: usize = 0,
    symbols: []DataSymbolLayout = &.{},
    alignment: usize = 1,

    fn build(
        allocator: Allocator,
        symbols: []const data.DataSymbol,
        section: data.DataSection,
        copy_bytes: bool,
    ) ObjectError!DataSectionLayout {
        return select(allocator, symbols, section, false, false, copy_bytes);
    }

    fn buildRelro(allocator: Allocator, symbols: []const data.DataSymbol, copy_bytes: bool) ObjectError!DataSectionLayout {
        return select(allocator, symbols, .rodata, true, false, copy_bytes);
    }

    fn buildThread(allocator: Allocator, symbols: []const data.DataSymbol, section: data.DataSection) ObjectError!DataSectionLayout {
        return select(allocator, symbols, section, false, true, section.carriesBytes());
    }

    fn select(
        allocator: Allocator,
        symbols: []const data.DataSymbol,
        section: data.DataSection,
        relro: bool,
        thread: bool,
        copy_bytes: bool,
    ) ObjectError!DataSectionLayout {
        var count: usize = 0;
        for (symbols) |symbol| {
            if (symbol.section == section and symbol.relro == relro and symbol.thread == thread) count += 1;
        }
        if (count == 0) return .{};

        const selected = try allocator.alloc(data.DataSymbol, count);
        defer allocator.free(selected);
        var filled: usize = 0;
        for (symbols) |symbol| {
            if (symbol.section != section or symbol.relro != relro or symbol.thread != thread) continue;
            selected[filled] = symbol;
            filled += 1;
        }
        std.debug.assert(filled == count);

        var layout = data.DataLayout.init(allocator, selected) catch |err| return switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            error.InvalidDataSymbol => error.InvalidDataSymbol,
            error.DataTooLarge => error.ObjectSizeOverflow,
        };
        defer layout.deinit(allocator);

        const placed = try allocator.alloc(DataSymbolLayout, count);
        errdefer allocator.free(placed);
        for (selected, layout.offsets, placed) |symbol, offset, *entry| {
            entry.* = .{
                .name = symbol.name,
                .binding = symbol.binding,
                .offset = offset,
                .size = symbol.size(),
                .alignment = symbol.alignment,
                .bytes = symbol.bytes,
            };
        }
        if (!section.carriesBytes() or !copy_bytes) {
            return .{ .size = layout.size, .symbols = placed, .alignment = layout.alignment };
        }

        const bytes = try allocator.alloc(u8, layout.size);
        layout.write(selected, bytes);
        return .{
            .bytes = bytes,
            .size = layout.size,
            .symbols = placed,
            .alignment = layout.alignment,
        };
    }

    fn deinit(self: *DataSectionLayout, allocator: Allocator) void {
        if (self.bytes.len != 0) allocator.free(self.bytes);
        if (self.symbols.len != 0) allocator.free(self.symbols);
        self.* = .{};
    }
};

const DataSymbolLayout = struct {
    name: []const u8,
    binding: data.DataSymbolBinding,
    offset: u64,
    size: u64,
    alignment: usize,
    bytes: []const u8,
};

const StringTable = struct {
    data: std.ArrayListUnmanaged(u8) = .empty,

    fn init(allocator: Allocator) Allocator.Error!StringTable {
        var table = StringTable{};
        try table.data.append(allocator, 0);
        return table;
    }

    fn deinit(self: *StringTable, allocator: Allocator) void {
        self.data.deinit(allocator);
    }

    fn add(self: *StringTable, allocator: Allocator, name: []const u8) Allocator.Error!u32 {
        const offset: u32 = @intCast(self.data.items.len);
        try self.data.appendSlice(allocator, name);
        try self.data.append(allocator, 0);
        return offset;
    }

    fn bytes(self: *const StringTable) []const u8 {
        return self.data.items;
    }
};

const SymbolBinding = enum {
    local,
    global,
};

const SymbolKind = enum {
    none,
    section,
    function,
    object,
    tls,
};

const SymbolFields = struct {
    name: []const u8 = "",
    binding: SymbolBinding = .local,
    kind: SymbolKind = .none,
    section: u32 = std.elf.SHN_UNDEF,
    value: u64 = 0,
    size: u64 = 0,
};

const SymbolRecord = struct {
    name: u32 = 0,
    info: u8 = 0,
    other: u8 = 0,
    section: u32 = std.elf.SHN_UNDEF,
    value: u64 = 0,
    size: u64 = 0,
};

fn appendSymbol(
    allocator: Allocator,
    strtab: *StringTable,
    symbols: *std.ArrayListUnmanaged(SymbolRecord),
    symbol_indices: *std.StringHashMapUnmanaged(u32),
    fields: SymbolFields,
) ObjectError!void {
    if (fields.name.len != 0 and symbol_indices.contains(fields.name)) return error.DuplicateSymbol;

    const index: u32 = @intCast(symbols.items.len);
    const name_offset = if (fields.name.len == 0) 0 else try strtab.add(allocator, fields.name);
    try symbols.append(allocator, .{
        .name = name_offset,
        .info = elf_format.symbolInfo(elfBinding(fields.binding), elfSymbolKind(fields.kind)),
        .section = fields.section,
        .value = fields.value,
        .size = fields.size,
    });
    if (fields.name.len != 0) {
        try symbol_indices.putNoClobber(allocator, fields.name, index);
    }
}

const RelaRecord = struct {
    offset: u64,
    info: u64,
    addend: i64,
};

const ElfHeaderSpec = struct {
    machine: std.elf.EM,
    section_header_offset: usize,
    section_count: u32,
    section_string_table_index: u32,
};

fn writeElfHeader(buffer: []u8, spec: ElfHeaderSpec) void {
    (elf_format.Header{
        .type = .REL,
        .machine = spec.machine,
        .entry = 0,
        .flags = 0,
        .phoff = 0,
        .phentsize = 0,
        .phnum = 0,
        .shoff = @intCast(spec.section_header_offset),
        .shentsize = shdr_size,
        .shnum = if (spec.section_count >= std.elf.SHN_LORESERVE) 0 else @intCast(spec.section_count),
        .shstrndx = if (spec.section_string_table_index >= std.elf.SHN_LORESERVE)
            shn_xindex
        else
            @intCast(spec.section_string_table_index),
    }).write(buffer[0..ehdr_size]) catch unreachable;
}

const SectionHeader = struct {
    name: u32 = 0,
    section_type: u32 = std.elf.SHT_NULL,
    flags: u64 = 0,
    address: u64 = 0,
    offset: usize = 0,
    size: usize = 0,
    link: u32 = 0,
    info: u32 = 0,
    alignment: usize = 0,
    entry_size: usize = 0,

    const null_header: SectionHeader = .{};
};

fn writeSectionHeader(buffer: []u8, table_offset: usize, section_index: u32, header: SectionHeader) void {
    const offset = table_offset + @as(usize, section_index) * shdr_size;
    (elf_format.SectionHeader{
        .name_offset = header.name,
        .section_type = header.section_type,
        .flags = header.flags,
        .address = header.address,
        .offset = @intCast(header.offset),
        .size = @intCast(header.size),
        .link = header.link,
        .info = header.info,
        .alignment = @intCast(header.alignment),
        .entry_size = @intCast(header.entry_size),
    }).write(buffer[offset..][0..shdr_size]) catch unreachable;
}

fn writeSymbolRecords(buffer: []u8, offset: usize, shndx_offset: ?usize, symbols: []const SymbolRecord) void {
    for (symbols, 0..) |symbol, index| {
        const start = offset + index * sym_size;
        const wire_shndx: u16 = if (symbol.section >= std.elf.SHN_LORESERVE) blk: {
            const shndx_at = shndx_offset.? + index * 4;
            std.mem.writeInt(u32, buffer[shndx_at..][0..4], symbol.section, .little);
            break :blk shn_xindex;
        } else @intCast(symbol.section);
        (elf_format.SymbolRecord{
            .name_offset = symbol.name,
            .info = symbol.info,
            .other = symbol.other,
            .section_index = wire_shndx,
            .value = symbol.value,
            .size = symbol.size,
        }).write(buffer[start..][0..sym_size]) catch unreachable;
    }
}

fn writeRelaRecords(buffer: []u8, offset: usize, records: []const RelaRecord) void {
    for (records, 0..) |record, index| {
        const start = offset + index * rela_size;
        (elf_format.Rela{
            .offset = record.offset,
            .info = record.info,
            .addend = record.addend,
        }).write(buffer[start..][0..rela_size]) catch unreachable;
    }
}

fn copyInto(buffer: []u8, offset: usize, bytes: []const u8) void {
    if (bytes.len == 0) return;
    std.mem.copyForwards(u8, buffer[offset .. offset + bytes.len], bytes);
}

fn validateAlignment(alignment: usize) ObjectError!void {
    if (alignment == 0 or (alignment & (alignment - 1)) != 0) return error.InvalidAlignment;
}

fn validateTextSymbol(text_len: usize, symbol: TextSymbol) ObjectError!void {
    if (symbol.name.len == 0) return error.InvalidTextSymbol;
    if (symbol.offset > std.math.maxInt(usize) or symbol.size > std.math.maxInt(usize)) {
        return error.InvalidTextSymbol;
    }
    const offset: usize = @intCast(symbol.offset);
    const size: usize = @intCast(symbol.size);
    if (offset > text_len or size > text_len - offset) return error.InvalidTextSymbol;
}

fn validateRelocationSlot(section_len: usize, f: fixup.Fixup) ObjectError!void {
    if (f.site.bytes == 0) return error.UnsupportedRelocation;
    if (f.offset > std.math.maxInt(usize) - 256) return error.InvalidRelocationOffset;
    const place: usize = @intCast(f.place());
    if (place > section_len or f.site.bytes > section_len - place) {
        return error.InvalidRelocationOffset;
    }
}

fn scrubRelocationSlots(
    bytes: []u8,
    fixups: []const fixup.Fixup,
    target: RelocationTarget,
) void {
    for (fixups) |f| {
        if (f.section != target) continue;
        const place: usize = @intCast(f.place());
        fixup.clear(f.site, bytes[place..][0..f.site.bytes]);
    }
}

fn elfBinding(binding: SymbolBinding) u8 {
    return switch (binding) {
        .local => std.elf.STB_LOCAL,
        .global => std.elf.STB_GLOBAL,
    };
}

fn elfSymbolKind(kind: SymbolKind) u8 {
    return switch (kind) {
        .none => std.elf.STT_NOTYPE,
        .section => std.elf.STT_SECTION,
        .function => std.elf.STT_FUNC,
        .object => std.elf.STT_OBJECT,
        .tls => std.elf.STT_TLS,
    };
}
