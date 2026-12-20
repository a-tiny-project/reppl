const std = @import("std");
const alloc_phase = @import("alloc_phase");
const macho_format = @import("macho");
const data = @import("../data.zig");
const macho = @import("root.zig");

const f = macho.format;
const Allocator = std.mem.Allocator;
const ObjectError = f.ObjectError;

pub const WriteResult = union(enum) {
    written: usize,
    short_buffer: struct { required: usize, available: usize },
};

pub const ByteCounts = struct {
    header_commands: u64 = f.header_bytes,
    initialized_payload: u64,
    padding: u64,
    relocations: u64,
    symbols: u64,
    strings: u64,
    file: u64,
    virtual_sections: [section_count]u64,
    bss_reservation: u64,
};

pub const SectionLayout = struct {
    address: u64 = 0,
    size: u64 = 0,
    alignment: usize = 1,
    file_offset: u32 = 0,
    relocation_offset: u32 = 0,
    relocation_count: u32 = 0,
};

const Symbol = struct {
    name: []const u8,
    string_offset: u32,
    ordinal: u8,
    offset: u64,
    binding: data.DataSymbolBinding,
};
const DataPlacement = struct { section: f.Section, offset: u64 };
const Fixup = struct { source: f.fixup.Fixup, section: f.Section, symbol_index: u32, kind: f.fixup.MachO };
const ExtraFixup = struct { section_index: usize, offset: u64, symbol_index: u32, addend: i64 };
const section_count = std.enums.values(f.Section).len;

pub const Layout = struct {
    input: f.RelocatableObject,
    sections: [section_count]SectionLayout = @splat(.{}),
    extra_sections: []SectionLayout = &.{},
    count: u8 = 4,
    symbols: std.ArrayListUnmanaged(Symbol) = .empty,
    indices: std.StringHashMapUnmanaged(u32) = .{},
    strings: std.ArrayListUnmanaged(u8) = .empty,
    placements: []DataPlacement = &.{},
    fixups: []Fixup = &.{},
    extra_fixups: []ExtraFixup = &.{},
    images: std.ArrayListUnmanaged([]u8) = .empty,
    descriptors: u32 = 0,
    symbol_offset: u32 = 0,
    string_offset: u32 = 0,
    counts: ByteCounts = undefined,

    pub fn init(allocator: Allocator, input: f.RelocatableObject) ObjectError!Layout {
        var self: Layout = .{ .input = input };
        errdefer self.deinit(allocator);
        if (input.text.len > std.math.maxInt(u32) or input.text_symbols.len > 0x1000000 or
            input.data_symbols.len > 0x1000000 or
            input.relocations.len + input.fixups.len > std.math.maxInt(u32) / (2 * f.relocation_bytes))
            return error.ObjectSizeOverflow;
        try f.validateAlignment(input.text_alignment);
        self.sections[0].alignment = input.text_alignment;
        self.sections[0].size = input.text.len;
        try validateSymbols(allocator, input.text_symbols, input.text.len, error.InvalidTextSymbol);
        self.placements = try allocator.alloc(DataPlacement, input.data_symbols.len);
        var payload: u64 = input.text.len;
        for (input.data_symbols, self.placements) |symbol, *placement| {
            try f.validateName(symbol.name);
            if (!symbol.isValid()) return error.InvalidDataSymbol;
            const section = f.Section.ofSymbol(symbol);
            if (section == .relro and self.count < 5) self.count = 5;
            if (symbol.thread) {
                if (symbol.alignment > f.max_thread_alignment) return error.InvalidAlignment;
                self.count = section_count;
                self.descriptors += 1;
            }
            const layout = &self.sections[@backingInt(section)];
            layout.alignment = @max(layout.alignment, symbol.alignment);
            const offset = try f.alignForward(layout.size, symbol.alignment);
            layout.size = try f.add(offset, symbol.size());
            placement.* = .{ .section = section, .offset = offset };
            payload = try f.add(payload, symbol.bytes.len);
        }
        const vars = &self.sections[@backingInt(f.Section.thread_vars)];
        vars.alignment = 8;
        vars.size = try f.multiply(self.descriptors, f.descriptor_bytes);
        var extra_reloc_count: usize = 0;
        if (input.extra_sections.len != 0) {
            if (input.extra_sections.len > 128) return error.ObjectSizeOverflow;
            self.extra_sections = try allocator.alloc(SectionLayout, input.extra_sections.len);
            for (input.extra_sections, self.extra_sections) |extra, *sec| {
                try f.validateName(extra.name);
                try f.validateName(extra.segment);
                if (extra.name.len > 16 or extra.segment.len > 16) return error.InvalidName;
                try f.validateAlignment(extra.alignment);
                try validateSymbols(allocator, extra.symbols, extra.bytes.len, error.InvalidDataSymbol);
                if (extra.bytes.len > std.math.maxInt(u32)) return error.ObjectSizeOverflow;
                sec.* = .{ .size = extra.bytes.len, .alignment = extra.alignment };
                payload = try f.add(payload, extra.bytes.len);
                extra_reloc_count = @intCast(try f.add(extra_reloc_count, extra.relocations.len));
            }
            if (extra_reloc_count > std.math.maxInt(u32) / f.relocation_bytes) return error.ObjectSizeOverflow;
        }
        try self.strings.append(allocator, 0);
        for (input.text_symbols) |symbol| try self.addSymbol(allocator, .{
            .name = symbol.name,
            .ordinal = f.Section.text.ordinal(),
            .offset = symbol.offset,
            .binding = symbol.binding,
            .string_offset = 0,
        });
        var descriptor: u64 = 0;
        for (input.data_symbols, self.placements) |symbol, placement| {
            if (!symbol.thread) {
                try self.addSymbol(allocator, .{
                    .name = symbol.name,
                    .ordinal = placement.section.ordinal(),
                    .offset = placement.offset,
                    .binding = symbol.binding,
                    .string_offset = 0,
                });
                continue;
            }
            try self.images.ensureUnusedCapacity(allocator, 1);
            const image = try std.mem.concat(allocator, u8, &.{ symbol.name, f.thread_image_suffix });
            self.images.appendAssumeCapacity(image);
            try self.addSymbol(allocator, .{
                .name = image,
                .ordinal = placement.section.ordinal(),
                .offset = placement.offset,
                .binding = .local,
                .string_offset = 0,
            });
            try self.addSymbol(allocator, .{
                .name = symbol.name,
                .ordinal = f.Section.thread_vars.ordinal(),
                .offset = descriptor,
                .binding = symbol.binding,
                .string_offset = 0,
            });
            descriptor += f.descriptor_bytes;
        }
        for (input.extra_sections, 0..) |extra, k| {
            for (extra.symbols) |symbol| try self.addSymbol(allocator, .{
                .name = symbol.name,
                .ordinal = @intCast(self.count + k + 1),
                .offset = symbol.offset,
                .binding = symbol.binding,
                .string_offset = 0,
            });
        }
        const given = input.relocations.len + input.fixups.len;
        self.fixups = try allocator.alloc(Fixup, given + 2 * @as(usize, self.descriptors));
        for (self.fixups, 0..) |*fixup, index| {
            var section: f.Section = .thread_vars;
            const source = if (index < input.relocations.len)
                try fixupOf(input.relocations[index])
            else if (index < given)
                input.fixups[index - input.relocations.len]
            else blk: {
                const k = (index - given) / 2;
                const bootstrap = (index - given) % 2 == 0;
                break :blk f.fixup.Fixup{
                    .section = .data,
                    .offset = k * f.descriptor_bytes + @as(u64, if (bootstrap) 0 else 16),
                    .symbol = if (bootstrap) f.thread_bootstrap else self.images.items[k],
                    .site = f.fixup.absolute(8, false),
                };
            };
            if (index < given) section = f.Section.ofFixup(source.section);
            try self.validateFixup(source, section);
            if (!self.indices.contains(source.symbol)) try self.addSymbol(allocator, .{
                .name = source.symbol,
                .ordinal = 0,
                .offset = 0,
                .binding = .global,
                .string_offset = 0,
            });
            const kind = f.fixup.machoType(input.architecture, source) catch return error.UnsupportedRelocation;
            if (!kind.in_place and source.addend != 0 and
                !f.fixup.macho_addend_range.contains(source.addend)) return error.UnsupportedRelocation;
            fixup.* = .{
                .source = source,
                .section = section,
                .symbol_index = self.indices.get(source.symbol).?,
                .kind = kind,
            };
        }
        std.mem.sort(Fixup, self.fixups, {}, fixupLess);
        for (self.fixups, 0..) |fixup, index| {
            if (index != 0) {
                const previous = self.fixups[index - 1].source;
                if (self.fixups[index - 1].section == fixup.section and
                    previous.place() - fixup.source.place() < fixup.source.site.bytes)
                    return error.OverlappingRelocations;
            }
            const section = &self.sections[@backingInt(fixup.section)];
            const records: u32 = if (addendRecord(fixup)) 2 else 1;
            if (section.relocation_count > std.math.maxInt(u32) - records) return error.ObjectSizeOverflow;
            section.relocation_count += records;
        }
        if (extra_reloc_count != 0) {
            self.extra_fixups = try allocator.alloc(ExtraFixup, extra_reloc_count);
            var cursor: usize = 0;
            for (input.extra_sections, 0..) |extra, ei| {
                for (extra.relocations) |rel| {
                    try f.validateName(rel.symbol);
                    const end = try f.add(rel.offset, 8);
                    if (end > extra.bytes.len or rel.offset > std.math.maxInt(i32)) return error.InvalidRelocationOffset;
                    if (!self.indices.contains(rel.symbol)) try self.addSymbol(allocator, .{
                        .name = rel.symbol,
                        .ordinal = 0,
                        .offset = 0,
                        .binding = .global,
                        .string_offset = 0,
                    });
                    self.extra_fixups[cursor] = .{
                        .section_index = ei,
                        .offset = rel.offset,
                        .symbol_index = self.indices.get(rel.symbol).?,
                        .addend = rel.addend,
                    };
                    cursor += 1;
                }
            }
            std.mem.sort(ExtraFixup, self.extra_fixups, {}, extraFixupLess);
            for (self.extra_fixups, 0..) |ef, index| {
                if (index != 0) {
                    const prev = self.extra_fixups[index - 1];
                    if (prev.section_index == ef.section_index and prev.offset - ef.offset < 8)
                        return error.OverlappingRelocations;
                }
                const section = &self.extra_sections[ef.section_index];
                if (section.relocation_count == std.math.maxInt(u32)) return error.ObjectSizeOverflow;
                section.relocation_count += 1;
            }
        }
        try self.place(payload);
        return self;
    }

    pub fn deinit(self: *Layout, allocator: Allocator) void {
        self.symbols.deinit(allocator);
        self.indices.deinit(allocator);
        self.strings.deinit(allocator);
        allocator.free(self.placements);
        allocator.free(self.fixups);
        if (self.extra_sections.len != 0) allocator.free(self.extra_sections);
        if (self.extra_fixups.len != 0) allocator.free(self.extra_fixups);
        for (self.images.items) |image| allocator.free(image);
        self.images.deinit(allocator);
        self.* = undefined;
    }

    pub fn byteCounts(self: *const Layout) ByteCounts {
        return self.counts;
    }

    pub fn requiredBytes(self: *const Layout) usize {
        return @intCast(self.counts.file);
    }

    pub fn write(self: *const Layout, buffer: []u8) WriteResult {
        const required = self.requiredBytes();
        if (buffer.len < required) return .{ .short_buffer = .{
            .required = required,
            .available = buffer.len,
        } };
        const out = buffer[0..required];
        std.debug.assert(
            self.counts.file == self.counts.header_commands + self.counts.initialized_payload +
                self.counts.padding +
                self.counts.relocations + self.counts.symbols + self.counts.strings,
        );
        std.debug.assert(
            self.sections[3].file_offset == 0 and self.sections[3].relocation_count == 0,
        );
        const header = f.headerBytes(@as(usize, self.count) + self.extra_sections.len);
        @memset(out, 0);
        @memcpy(out[self.sections[0].file_offset..][0..self.input.text.len], self.input.text);
        for (self.input.data_symbols, self.placements) |symbol, placement| {
            if (placement.section.zerofill()) continue;
            const section = self.sections[@backingInt(placement.section)];
            const offset: usize = @intCast(section.file_offset + placement.offset);
            @memcpy(out[offset..][0..symbol.bytes.len], symbol.bytes);
        }
        for (self.input.extra_sections, self.extra_sections) |extra, section| {
            if (extra.bytes.len == 0) continue;
            @memcpy(out[section.file_offset..][0..extra.bytes.len], extra.bytes);
        }
        self.writeHeaders(out, header);
        var indices: [section_count]usize = @splat(0);
        for (self.fixups) |fixup| {
            const source = fixup.source;
            const section_index = @backingInt(fixup.section);
            const section = self.sections[section_index];
            const address: i32 = @intCast(source.place());
            if (addendRecord(fixup)) {
                const record = section.relocation_offset + indices[section_index] * f.relocation_bytes;
                const addend: u24 = @truncate(@as(u64, @bitCast(source.addend)));
                (macho_format.Relocation{
                    .address = address,
                    .symbol_number = addend,
                    .pc_relative = false,
                    .length = 2,
                    .external = false,
                    .kind = f.fixup.macho_addend_kind,
                }).write(out[record..][0..f.relocation_bytes]) catch unreachable;
                indices[section_index] += 1;
            }
            const record = section.relocation_offset + indices[section_index] * f.relocation_bytes;
            (macho_format.Relocation{
                .address = address,
                .symbol_number = fixup.symbol_index,
                .pc_relative = fixup.kind.pcrel,
                .length = fixup.kind.length,
                .external = true,
                .kind = fixup.kind.kind,
            }).write(out[record..][0..f.relocation_bytes]) catch unreachable;
            const slot: usize = @intCast(section.file_offset + source.offset);
            source.site.insert(out[slot..], if (fixup.kind.in_place) @bitCast(source.addend) else 0);
            indices[section_index] += 1;
        }
        var cur_extra: usize = std.math.maxInt(usize);
        var extra_rel_idx: usize = 0;
        for (self.extra_fixups) |ef| {
            if (ef.section_index != cur_extra) {
                cur_extra = ef.section_index;
                extra_rel_idx = 0;
            }
            const section = self.extra_sections[ef.section_index];
            const record = section.relocation_offset + extra_rel_idx * f.relocation_bytes;
            const sym = self.symbols.items[ef.symbol_index];
            const slot: usize = @intCast(section.file_offset + ef.offset);
            if (sym.ordinal != 0 and self.input.extra_sections[ef.section_index].flags & f.s_attr_debug != 0) {
                (macho_format.Relocation{
                    .address = @intCast(ef.offset),
                    .symbol_number = sym.ordinal,
                    .pc_relative = false,
                    .length = 3,
                    .external = false,
                    .kind = 0,
                }).write(out[record..][0..f.relocation_bytes]) catch unreachable;
                const target_addr = self.symbolAddress(sym);
                f.put(u64, out, slot, target_addr +% @as(u64, @bitCast(ef.addend)));
            } else {
                (macho_format.Relocation{
                    .address = @intCast(ef.offset),
                    .symbol_number = ef.symbol_index,
                    .pc_relative = false,
                    .length = 3,
                    .external = true,
                    .kind = 0,
                }).write(out[record..][0..f.relocation_bytes]) catch unreachable;
                f.put(u64, out, slot, @bitCast(ef.addend));
            }
            extra_rel_idx += 1;
        }
        for (self.symbols.items, 0..) |symbol, index| {
            const record = self.symbol_offset + index * f.symbol_bytes;
            const kind: u8 = (if (symbol.ordinal != 0) @as(u8, 0x0e) else 0) |
                (if (symbol.binding == .global) @as(u8, 1) else 0);
            const sect = symbol.ordinal;
            const value = self.symbolAddress(symbol);
            (macho_format.Symbol{
                .strx = symbol.string_offset,
                .kind = kind,
                .sect = sect,
                .desc = 0,
                .value = value,
            }).write(out[record..][0..f.symbol_bytes]) catch unreachable;
        }
        @memcpy(out[self.string_offset..][0..self.strings.items.len], self.strings.items);
        return .{ .written = required };
    }

    fn symbolAddress(self: *const Layout, symbol: Symbol) u64 {
        if (symbol.ordinal == 0) return 0;
        const index = symbol.ordinal - 1;
        const section = if (index < self.count) self.sections[index] else self.extra_sections[index - self.count];
        return section.address + symbol.offset;
    }

    fn addSymbol(self: *Layout, allocator: Allocator, symbol: Symbol) ObjectError!void {
        try f.validateName(symbol.name);
        if (self.symbols.items.len > 0xffffff) return error.ObjectSizeOverflow;
        if (self.indices.contains(symbol.name)) return error.DuplicateSymbol;
        const string_end = try f.add(self.strings.items.len, try f.add(symbol.name.len, 1));
        if (string_end > std.math.maxInt(u32)) return error.ObjectSizeOverflow;
        var record = symbol;
        record.string_offset = @intCast(self.strings.items.len);
        try self.indices.put(allocator, symbol.name, @intCast(self.symbols.items.len));
        try self.symbols.append(allocator, record);
        try self.strings.appendSlice(allocator, symbol.name);
        try self.strings.append(allocator, 0);
    }

    fn validateFixup(self: *const Layout, source: f.fixup.Fixup, section: f.Section) ObjectError!void {
        try f.validateName(source.symbol);
        if (source.site.bytes == 0) return error.UnsupportedRelocation;
        const end = try f.add(source.place(), source.site.bytes);
        if (end > self.sections[@backingInt(section)].size or
            source.place() > std.math.maxInt(i32)) return error.InvalidRelocationOffset;
    }

    fn place(self: *Layout, payload: u64) ObjectError!void {
        const header = f.headerBytes(@as(usize, self.count) + self.extra_sections.len);
        var file: u64 = header;
        var virtual: u64 = 0;
        for (self.sections[0..self.count], 0..) |*section, index| {
            section.address = try f.alignForward(virtual, section.alignment);
            virtual = try f.add(section.address, section.size);
            if (@as(f.Section, @fromBackingInt(@intCast(index))).zerofill()) continue;
            file = try f.alignForward(file, section.alignment);
            section.file_offset = try fileOffset(file);
            file = try f.add(file, section.size);
        }
        for (self.extra_sections) |*section| {
            section.address = try f.alignForward(virtual, section.alignment);
            virtual = try f.add(section.address, section.size);
            file = try f.alignForward(file, section.alignment);
            section.file_offset = try fileOffset(file);
            file = try f.add(file, section.size);
        }
        file = try f.alignForward(file, 4);
        for (self.sections[0..self.count]) |*section| {
            if (section.relocation_count == 0) continue;
            section.relocation_offset = try fileOffset(file);
            file = try f.add(file, try f.multiply(section.relocation_count, f.relocation_bytes));
        }
        for (self.extra_sections) |*section| {
            if (section.relocation_count == 0) continue;
            section.relocation_offset = try fileOffset(file);
            file = try f.add(file, try f.multiply(section.relocation_count, f.relocation_bytes));
        }
        file = try f.alignForward(file, 8);
        self.symbol_offset = try fileOffset(file);
        const symbols = try f.multiply(self.symbols.items.len, f.symbol_bytes);
        file = try f.add(file, symbols);
        self.string_offset = try fileOffset(file);
        file = try f.add(file, self.strings.items.len);
        _ = try fileOffset(file);
        if (file > std.math.maxInt(usize)) return error.ObjectSizeOverflow;
        var records: u64 = 0;
        for (self.sections[0..self.count]) |section| records += section.relocation_count;
        for (self.extra_sections) |section| records += section.relocation_count;
        const relocations = try f.multiply(records, f.relocation_bytes);
        self.counts = .{
            .header_commands = header,
            .initialized_payload = payload,
            .padding = file - header -
                payload - relocations - symbols - self.strings.items.len,
            .relocations = relocations,
            .symbols = symbols,
            .strings = self.strings.items.len,
            .file = file,
            .virtual_sections = sizes: {
                var sizes: [section_count]u64 = undefined;
                for (self.sections, &sizes) |section, *size| size.* = section.size;
                break :sizes sizes;
            },
            .bss_reservation = self.sections[3].size + self.sections[7].size,
        };
    }

    fn writeHeaders(self: *const Layout, out: []u8, header: u32) void {
        const cpu_type: u32 = switch (self.input.architecture) {
            .aarch64 => @bitCast(std.macho.CPU_TYPE_ARM64),
            .x86_64 => @bitCast(std.macho.CPU_TYPE_X86_64),
            .riscv64 => unreachable,
        };
        const cpu_subtype: u32 = switch (self.input.architecture) {
            .aarch64 => 0,
            .x86_64 => @bitCast(std.macho.CPU_SUBTYPE_X86_64_ALL),
            .riscv64 => unreachable,
        };
        (macho_format.Header{
            .cpu_type = cpu_type,
            .cpu_subtype = cpu_subtype,
            .filetype = std.macho.MH_OBJECT,
            .ncmds = 2,
            .sizeofcmds = header - @as(u32, @intCast(macho_format.header_bytes)),
            .flags = if (self.input.subsections_via_symbols) f.mh_subsections_via_symbols else 0,
        }).write(out[0..macho_format.header_bytes]) catch unreachable;

        const total_sections: u32 = @intCast(@as(usize, self.count) + self.extra_sections.len);
        var virtual_end: u64 = 0;
        var file_end: u64 = 0;
        for (self.sections[0..self.count], 0..) |section, index| {
            virtual_end = @max(virtual_end, section.address + section.size);
            if (!@as(f.Section, @fromBackingInt(@intCast(index))).zerofill()) {
                file_end = @max(file_end, section.file_offset + section.size);
            }
        }
        for (self.extra_sections) |section| {
            virtual_end = @max(virtual_end, section.address + section.size);
            file_end = @max(file_end, section.file_offset + section.size);
        }
        (macho_format.Segment64{
            .vmaddr = 0,
            .vmsize = virtual_end,
            .fileoff = self.sections[0].file_offset,
            .filesize = file_end - self.sections[0].file_offset,
            .maxprot = 7,
            .initprot = 7,
            .nsects = total_sections,
        }).write(out[macho_format.header_bytes..][0..macho_format.segment_command_bytes]) catch unreachable;

        const names = [_][]const u8{
            "__text",  "__const",       "__data",        "__bss",
            "__const", "__thread_vars", "__thread_data", "__thread_bss",
        };
        const segments = [_][]const u8{
            "__TEXT",       "__TEXT", "__DATA", "__DATA",
            "__DATA_CONST", "__DATA", "__DATA", "__DATA",
        };
        const flags = [_]u32{ 0x400, 0, 0, 1, 0, 0x13, 0x11, 0x12 };
        const sections_base = macho_format.header_bytes + macho_format.segment_command_bytes;
        for (self.sections[0..self.count], 0..) |section, index| {
            const record = sections_base + index * macho_format.section_bytes;
            (macho_format.Section64{
                .sectname = macho_format.encodePaddedName(names[index]),
                .segname = macho_format.encodePaddedName(segments[index]),
                .addr = section.address,
                .size = section.size,
                .offset = section.file_offset,
                .alignment_shift = @intCast(@ctz(section.alignment)),
                .reloff = section.relocation_offset,
                .nreloc = section.relocation_count,
                .flags = flags[index],
            }).write(out[record..][0..macho_format.section_bytes]) catch unreachable;
        }
        for (self.extra_sections, self.input.extra_sections, 0..) |section, extra, k| {
            const record = sections_base + (@as(usize, self.count) + k) * macho_format.section_bytes;
            (macho_format.Section64{
                .sectname = macho_format.encodePaddedName(extra.name),
                .segname = macho_format.encodePaddedName(extra.segment),
                .addr = section.address,
                .size = section.size,
                .offset = section.file_offset,
                .alignment_shift = @intCast(@ctz(section.alignment)),
                .reloff = section.relocation_offset,
                .nreloc = section.relocation_count,
                .flags = extra.flags,
            }).write(out[record..][0..macho_format.section_bytes]) catch unreachable;
        }
        const symtab = header - macho_format.symtab_command_bytes;
        (macho_format.SymtabCommand{
            .symoff = self.symbol_offset,
            .nsyms = @intCast(self.symbols.items.len),
            .stroff = self.string_offset,
            .strsize = @intCast(self.strings.items.len),
        }).write(out[symtab..][0..macho_format.symtab_command_bytes]) catch unreachable;
    }
};

fn fileOffset(offset: u64) ObjectError!u32 {
    return std.math.cast(u32, offset) orelse error.ObjectSizeOverflow;
}

fn fixupLess(_: void, left: Fixup, right: Fixup) bool {
    if (left.source.section != right.source.section) {
        return @backingInt(left.source.section) < @backingInt(right.source.section);
    }
    return left.source.place() > right.source.place();
}

fn extraFixupLess(_: void, left: ExtraFixup, right: ExtraFixup) bool {
    if (left.section_index != right.section_index) return left.section_index < right.section_index;
    return left.offset > right.offset;
}

fn addendRecord(fixup: Fixup) bool {
    return !fixup.kind.in_place and fixup.source.addend != 0;
}

fn fixupOf(relocation: f.Relocation) ObjectError!f.fixup.Fixup {
    if (relocation.section.zerofill() or relocation.section == .thread_vars or relocation.section == .thread_data or relocation.width_bits != 64 or
        (relocation.kind != .absolute and relocation.kind != .call) or
        (relocation.kind == .call and relocation.addend != 0)) return error.UnsupportedRelocation;
    return .{
        .section = switch (relocation.section) {
            .text => .text,
            .rodata => .rodata,
            .data => .data,
            .relro => .relro,
            .bss, .thread_vars, .thread_data, .thread_bss => unreachable,
        },
        .offset = relocation.offset,
        .symbol = relocation.symbol,
        .target = if (relocation.kind == .call) .function else .unknown,
        .addend = relocation.addend,
        .site = f.fixup.absolute(8, false),
    };
}

fn textLess(_: void, left: f.TextSymbol, right: f.TextSymbol) bool {
    return left.offset < right.offset;
}

fn validateSymbols(allocator: Allocator, symbols: []const f.TextSymbol, size: usize, invalid: ObjectError) ObjectError!void {
    const sorted = try allocator.dupe(f.TextSymbol, symbols);
    defer allocator.free(sorted);
    std.mem.sort(f.TextSymbol, sorted, {}, textLess);
    var end: u64 = 0;
    for (sorted) |symbol| {
        try f.validateName(symbol.name);
        if (symbol.size == 0 or symbol.offset < end) return invalid;
        end = try f.add(symbol.offset, symbol.size);
        if (end > size) return invalid;
    }
}

comptime {
    alloc_phase.capacity.declareDynamicUnbounded("tldr_image.macho_layout", Layout);
}
