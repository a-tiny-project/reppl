const std = @import("std");
const pe_format = @import("pe");
const root = @import("../root.zig");
const incremental = root.incremental;
const model = root.model;
const trace = root.trace;

const Allocator = std.mem.Allocator;

const header_size = pe_format.header_bytes;
const section_header_size = pe_format.section_header_bytes;
const symbol_size = pe_format.symbol_bytes;
const relocation_size = pe_format.coff.relocation_bytes;
const absolute_relocation_kind: u16 = 0;
const pe_offset = 0x80;
const pe_signature_size = 4;
const pe32_plus_optional_header_size = 240;
const pe_data_directory_count = 16;
const coff_file_alignment = 0x200;
const coff_text_section_flags = 0x60000020;
const coff_rdata_section_flags = 0x40000040;
const coff_data_section_flags = 0xc0000040;
const coff_bss_section_flags = 0xc0000080;
const coff_reloc_section_flags = 0x42000040;
const coff_executable_flags = 0x22;
const coff_code_flags = 0x20;
const coff_initialized_data_flags = 0x40;
const coff_uninitialized_data_flags = 0x80;
const coff_discardable_flags = 0x02000000;
const coff_execute_flags = 0x20000000;
const coff_write_flags = 0x80000000;
const pe32_plus_magic = 0x20b;
const nx_compat_dll_characteristic = 0x0100;
const dynamic_base_dll_characteristic = 0x0040;

pub const Object = struct {
    target: model.Target,
    sections: []Section,
    relocations: []Relocation,
    symbols: []Symbol,
    string_table: []const u8,

    pub fn deinit(self: *Object, allocator: Allocator) void {
        if (self.sections.len != 0) allocator.free(self.sections);
        if (self.relocations.len != 0) allocator.free(self.relocations);
        if (self.symbols.len != 0) allocator.free(self.symbols);
        self.* = undefined;
    }
};

pub const Section = struct {
    name: []const u8,
    size: u32,
    offset: u32,
    relocation_offset: u32,
    relocation_count: u16,
    flags: u32,
    alignment: u16,
};

pub const Relocation = struct {
    section_index: usize,
    virtual_address: u32,
    symbol_table_index: u32,
    kind: u16,
};

pub const Symbol = struct {
    raw_index: u32,
    name: []const u8,
    value: u32,
    section_number: i16,
    kind: u16,
    storage_class: u8,
    aux_count: u8,
};

const Bucket = enum(u8) {
    text = 0,
    rdata = 1,
    data = 2,
    pdata = 3,
    xdata = 4,

    fn name(self: Bucket) []const u8 {
        return switch (self) {
            .text => ".text",
            .rdata => ".rdata",
            .data => ".data",
            .pdata => ".pdata",
            .xdata => ".xdata",
        };
    }

    fn characteristics(self: Bucket, raw_size: u64) u32 {
        return switch (self) {
            .text => coff_text_section_flags,
            .rdata => coff_rdata_section_flags,
            .data => if (raw_size == 0) coff_bss_section_flags else coff_data_section_flags,
            .pdata => coff_rdata_section_flags,
            .xdata => coff_rdata_section_flags,
        };
    }
};

const bucket_count = 5;

const Contribution = struct {
    bucket: Bucket,
    input_index: usize,
    input_name: []const u8,
    section_index: usize,
    section_name: []const u8,
    bytes: []const u8,
    size: u64,
    is_bss: bool,
    alignment: u64,
    output_offset: u64 = 0,
};

const OutputSection = struct {
    name: []const u8,
    bucket: ?Bucket,
    rva: u64 = 0,
    file_offset: u64 = 0,
    virtual_size: u64 = 0,
    init_size: u64 = 0,
    raw_size: u64 = 0,
    characteristics: u32 = 0,
};

const LinkObject = struct {
    input_name: []const u8,
    input_index: usize,
    object: Object,
};

const SymbolDefinition = struct {
    input_index: usize,
    section_index: usize,
    value: u32,
};

pub fn isObject(bytes: []const u8) bool {
    if (bytes.len < pe_format.header_bytes) return false;
    const header = pe_format.readHeader(bytes, 0);
    return switch (header.machine) {
        .amd64, .arm64 => header.size_of_optional_header == 0,
        else => false,
    };
}

pub fn linkExecutable(
    allocator: Allocator,
    inputs: []const model.Input,
    options: model.LinkOptions,
) model.Error!root.LinkedImage {
    const link_phase = trace.scope("link.coff");
    defer link_phase.end();
    if (options.diagnostics) |diagnostics| diagnostics.clear();
    if (options.output_kind != .executable) return error.UnsupportedOutputKind;
    if (options.target.architecture != .x86_64 or options.target.endianness != .little) {
        return error.UnsupportedArchitecture;
    }
    if (options.page_size < coff_file_alignment) return error.InvalidAlignment;
    if (options.gc_sections or options.icf != .off) return error.UnsupportedFormat;
    if (inputs.len == 0) return error.NoAllocSections;

    var scratch_state = std.heap.ArenaAllocator.init(allocator);
    defer scratch_state.deinit();
    const scratch = scratch_state.allocator();

    var manifest_builder = build_manifest: {
        const manifest_phase = trace.product(.manifest_recording);
        defer manifest_phase.end();
        var builder = try incremental.Builder.init(allocator, options);
        errdefer builder.deinit();
        for (inputs) |input| try builder.addInput(input);
        break :build_manifest builder;
    };
    errdefer manifest_builder.deinit();

    var contributions = std.ArrayListUnmanaged(Contribution).empty;
    defer contributions.deinit(scratch);

    var definitions: std.StringHashMapUnmanaged(SymbolDefinition) = .{};
    defer definitions.deinit(scratch);

    var objects = std.ArrayListUnmanaged(LinkObject).empty;
    defer objects.deinit(scratch);

    for (inputs, 0..) |input, input_index| {
        if (root.archive.isArchive(input.bytes)) return error.UnsupportedFormat;
        const object = try parseObject(scratch, input.bytes);
        if (object.target.object_format != .coff) return error.UnsupportedFormat;
        if (object.target.architecture != options.target.architecture) return error.UnsupportedArchitecture;

        try objects.append(scratch, .{
            .input_name = input.name,
            .input_index = input_index,
            .object = object,
        });
    }

    {
        const layout_phase = trace.product(.section_contribution_graph);
        defer layout_phase.end();
        for (objects.items) |link_object| {
            const input = inputs[link_object.input_index];
            try collectContributions(scratch, &contributions, input, link_object.input_index, link_object.object.sections);
        }
    }
    {
        const symbol_phase = trace.product(.symbol_database);
        defer symbol_phase.end();
        for (objects.items) |link_object| {
            try indexExternalDefinitions(scratch, &definitions, link_object.input_index, link_object.object);
        }
    }

    var bucket_virtual: [bucket_count]u64 = @splat(0);
    var bucket_init: [bucket_count]u64 = @splat(0);
    {
        const layout_phase = trace.product(.address_assignment);
        defer layout_phase.end();
        try layoutContributions(contributions.items, &bucket_virtual, &bucket_init);
    }
    if (bucket_virtual[@backingInt(Bucket.text)] == 0) return error.NoAllocSections;

    const entry = resolve_entry: {
        const symbol_phase = trace.product(.symbol_database);
        defer symbol_phase.end();
        const entry_definition = definitions.get(options.entry_symbol) orelse return error.MissingEntrySymbol;
        const entry_contribution = contributionForDefinition(contributions.items, entry_definition) orelse return error.MissingEntrySymbol;
        if (entry_definition.value > entry_contribution.size) return error.InvalidRange;
        break :resolve_entry .{
            .definition = entry_definition,
            .contribution = entry_contribution,
        };
    };

    var addr64_count: usize = 0;
    for (objects.items) |link_object| {
        for (link_object.object.relocations) |relocation| {
            if (relocation.section_index >= link_object.object.sections.len) continue;
            if (classifySection(link_object.object.sections[relocation.section_index]) == null) continue;
            if (relocation.kind == @backingInt(std.coff.IMAGE.REL.AMD64.ADDR64)) addr64_count += 1;
        }
    }

    var out_sections: [bucket_count + 1]OutputSection = undefined;
    var out_count: usize = 0;
    var bucket_to_out: [bucket_count]?usize = @splat(null);
    const section_alignment = options.page_size;
    var rva_cursor: u64 = section_alignment;

    for (0..bucket_count) |b_idx| {
        const vsize = bucket_virtual[b_idx];
        if (vsize == 0) continue;
        const bucket: Bucket = @fromBackingInt(@as(u8, @intCast(b_idx)));
        const init_size = bucket_init[b_idx];
        const raw_size = if (init_size == 0) 0 else try alignForward(init_size, coff_file_alignment);
        bucket_to_out[b_idx] = out_count;
        out_sections[out_count] = .{
            .name = bucket.name(),
            .bucket = bucket,
            .rva = rva_cursor,
            .virtual_size = vsize,
            .init_size = init_size,
            .raw_size = raw_size,
            .characteristics = bucket.characteristics(raw_size),
        };
        out_count += 1;
        rva_cursor = try alignForward(try checkedAddU64(rva_cursor, vsize), section_alignment);
    }

    var reloc_rvas = std.ArrayListUnmanaged(u32).empty;
    defer reloc_rvas.deinit(scratch);
    if (addr64_count != 0) {
        try reloc_rvas.ensureTotalCapacity(scratch, addr64_count);
        for (objects.items) |link_object| {
            for (link_object.object.relocations) |relocation| {
                if (relocation.kind != @backingInt(std.coff.IMAGE.REL.AMD64.ADDR64)) continue;
                if (relocation.section_index >= link_object.object.sections.len) continue;
                const source = contributionForSection(contributions.items, link_object.input_index, relocation.section_index) orelse continue;
                const out_idx = bucket_to_out[@backingInt(source.bucket)] orelse continue;
                const place_rva = try checkedU32FromU64(try checkedAddU64(out_sections[out_idx].rva, try checkedAddU64(source.output_offset, relocation.virtual_address)));
                reloc_rvas.appendAssumeCapacity(place_rva);
            }
        }
    }
    const reloc_bytes = try buildBaseRelocSection(scratch, reloc_rvas.items);
    var reloc_out_idx: ?usize = null;
    if (reloc_bytes.len != 0) {
        reloc_out_idx = out_count;
        out_sections[out_count] = .{
            .name = ".reloc",
            .bucket = null,
            .rva = rva_cursor,
            .virtual_size = reloc_bytes.len,
            .init_size = reloc_bytes.len,
            .raw_size = try alignForward(reloc_bytes.len, coff_file_alignment),
            .characteristics = coff_reloc_section_flags,
        };
        out_count += 1;
        rva_cursor = try alignForward(try checkedAddU64(rva_cursor, reloc_bytes.len), section_alignment);
    }

    const active_sections = out_sections[0..out_count];
    const headers_size = try alignForward(
        pe_offset + pe_signature_size + header_size + pe32_plus_optional_header_size + active_sections.len * section_header_size,
        coff_file_alignment,
    );
    var file_cursor: u64 = headers_size;
    for (active_sections) |*sec| {
        if (sec.raw_size == 0) {
            sec.file_offset = 0;
        } else {
            sec.file_offset = file_cursor;
            file_cursor = try checkedAddU64(file_cursor, sec.raw_size);
        }
    }

    const entry_out = active_sections[bucket_to_out[@backingInt(entry.contribution.bucket)].?];
    const entry_rva = try checkedU32FromU64(try checkedAddU64(entry_out.rva, try checkedAddU64(entry.contribution.output_offset, entry.definition.value)));
    const size_of_image = rva_cursor;
    const total_size = file_cursor;

    const image = try allocator.alloc(u8, try checkedUsize(total_size));
    errdefer allocator.free(image);
    {
        const write_phase = trace.product(.output_writing);
        defer write_phase.end();
        @memset(image, 0);

        const pdata_sec: ?OutputSection = if (bucket_to_out[@backingInt(Bucket.pdata)]) |idx| active_sections[idx] else null;
        const reloc_sec: ?OutputSection = if (reloc_out_idx) |idx| active_sections[idx] else null;
        try writePeHeaders(
            image,
            options,
            active_sections,
            headers_size,
            entry_rva,
            size_of_image,
            pdata_sec,
            reloc_sec,
        );
        if (bucket_to_out[@backingInt(Bucket.text)]) |text_idx| {
            const text_sec = active_sections[text_idx];
            if (text_sec.init_size != 0) {
                const start = try checkedUsize(text_sec.file_offset);
                const len = try checkedUsize(text_sec.init_size);
                @memset(image[start..][0..len], 0xcc);
            }
        }
        for (contributions.items) |contribution| {
            if (contribution.is_bss or contribution.bytes.len == 0) continue;
            const out_sec = active_sections[bucket_to_out[@backingInt(contribution.bucket)].?];
            const start = try checkedUsize(try checkedAddU64(out_sec.file_offset, contribution.output_offset));
            @memcpy(image[start..][0..contribution.bytes.len], contribution.bytes);
        }
        if (reloc_out_idx) |idx| {
            const sec = active_sections[idx];
            const start = try checkedUsize(sec.file_offset);
            @memcpy(image[start..][0..reloc_bytes.len], reloc_bytes);
        }
    }
    {
        const manifest_phase = trace.product(.manifest_recording);
        defer manifest_phase.end();
        for (contributions.items) |contribution| {
            const out_sec = active_sections[bucket_to_out[@backingInt(contribution.bucket)].?];
            try manifest_builder.addContribution(
                contribution.input_name,
                contribution.input_index,
                .section,
                contribution.section_name,
                @intCast(contribution.section_index),
                out_sec.name,
                try checkedAddU64(options.image_base, try checkedAddU64(out_sec.rva, contribution.output_offset)),
                if (contribution.is_bss) 0 else try checkedAddU64(out_sec.file_offset, contribution.output_offset),
                contribution.size,
                contribution.bytes.len,
                contribution.alignment,
            );
        }
    }
    try applyRelocations(
        image,
        objects.items,
        contributions.items,
        &definitions,
        options,
        active_sections,
        bucket_to_out,
    );

    if (bucket_to_out[@backingInt(Bucket.pdata)]) |pdata_idx| {
        const psec = active_sections[pdata_idx];
        const pstart = try checkedUsize(psec.file_offset);
        const psize = try checkedUsize(psec.init_size);
        sortPdataEntries(image[pstart..][0..psize]);
    }

    {
        const manifest_phase = trace.product(.manifest_recording);
        defer manifest_phase.end();
        for (active_sections) |sec| {
            try manifest_builder.addSection(
                sec.name,
                try checkedAddU64(options.image_base, sec.rva),
                sec.file_offset,
                sec.virtual_size,
                sec.raw_size,
                section_alignment,
            );
        }
    }

    const manifest = finish_manifest: {
        const manifest_phase = trace.product(.manifest_recording);
        defer manifest_phase.end();
        break :finish_manifest try manifest_builder.finish();
    };

    return .{
        .bytes = image,
        .manifest = manifest,
    };
}

pub fn parseObject(allocator: Allocator, bytes: []const u8) model.Error!Object {
    const phase = trace.product(.input_discovery);
    defer phase.end();
    _ = try range(bytes, 0, header_size);

    const raw_header = pe_format.readHeader(bytes, 0);
    const target = try targetFromMachine(@backingInt(raw_header.machine));
    if (raw_header.size_of_optional_header != 0) return error.UnsupportedFormat;

    const section_count = raw_header.number_of_sections;
    const section_bytes_len = try checkedMul(@as(usize, section_count), section_header_size);
    _ = try range(bytes, header_size, section_bytes_len);

    const raw_symbol_count = raw_header.number_of_symbols;
    const symbol_table_offset = raw_header.pointer_to_symbol_table;
    const string_table = try coffStringTable(bytes, symbol_table_offset, raw_symbol_count);
    _ = try coffSymbolRange(bytes, symbol_table_offset, raw_symbol_count);

    const parsed = pe_format.coff.Object.parse(bytes) catch |err| switch (err) {
        error.Truncated => return error.InvalidRange,
        error.BadOptionalHeader => return error.UnsupportedFormat,
        else => return error.InvalidObject,
    };

    const sections = try allocator.alloc(Section, section_count);
    errdefer allocator.free(sections);
    for (sections, 0..) |*section, index| {
        const wire = parsed.section(@intCast(index));
        _ = parsed.sectionBytes(wire) catch return error.InvalidRange;
        _ = parsed.relocations(wire) catch return error.InvalidRange;
        const name = parsed.sectionNameStrict(@intCast(index)) catch {
            return error.InvalidStringTable;
        };
        section.* = .{
            .name = name,
            .size = wire.size_of_raw_data,
            .offset = wire.pointer_to_raw_data,
            .relocation_offset = wire.pointer_to_relocations,
            .relocation_count = wire.number_of_relocations,
            .flags = @bitCast(wire.characteristics),
            .alignment = pe_format.coff.sectionAlignment(wire.characteristics),
        };
    }

    const primary_symbol_indices = try allocator.alloc(bool, try checkedUsize(raw_symbol_count));
    defer if (primary_symbol_indices.len != 0) allocator.free(primary_symbol_indices);
    @memset(primary_symbol_indices, false);

    var retained_symbol_count: usize = 0;
    var count_iter = parsed.symbols() catch return error.InvalidObject;
    while (count_iter.next() catch return error.InvalidObject) |sym| {
        primary_symbol_indices[sym.index] = true;
        retained_symbol_count += 1;
    }

    const relocations = try parseRelocations(allocator, &parsed, target.architecture, sections, primary_symbol_indices);
    errdefer if (relocations.len != 0) allocator.free(relocations);

    const symbols = try allocator.alloc(Symbol, retained_symbol_count);
    errdefer allocator.free(symbols);
    var cursor: usize = 0;
    var sym_iter = parsed.symbols() catch return error.InvalidObject;
    while (sym_iter.next() catch return error.InvalidObject) |sym| {
        try validateSymbolSectionNumber(sym.section_number, section_count);
        symbols[cursor] = .{
            .raw_index = sym.index,
            .name = sym.name(string_table) catch return error.InvalidStringTable,
            .value = sym.value,
            .section_number = sym.section_number,
            .kind = sym.kind,
            .storage_class = sym.storage_class,
            .aux_count = sym.aux_count,
        };
        cursor += 1;
    }

    return .{
        .target = target,
        .sections = sections,
        .relocations = relocations,
        .symbols = symbols,
        .string_table = string_table,
    };
}

pub fn parseObjectMetadata(allocator: Allocator, bytes: []const u8) model.Error!root.Object {
    var object = try parseObject(allocator, bytes);
    defer object.deinit(allocator);

    const sections = try allocator.alloc(root.ObjectSection, object.sections.len);
    errdefer allocator.free(sections);
    for (sections, object.sections) |*section, source| {
        section.* = .{
            .name = source.name,
            .size = source.size,
            .offset = source.offset,
            .alignment = source.alignment,
            .flags = source.flags,
            .relocation_count = source.relocation_count,
        };
    }

    const symbols = try allocator.alloc(root.ObjectSymbol, object.symbols.len);
    errdefer allocator.free(symbols);
    for (symbols, object.symbols) |*symbol, source| {
        symbol.* = .{
            .name = source.name,
            .section_index = source.section_number,
            .value = source.value,
            .kind = source.kind,
            .binding = source.storage_class,
            .external = source.storage_class == @backingInt(std.coff.StorageClass.EXTERNAL),
            .undefined = source.section_number == 0,
        };
    }

    return .{
        .target = object.target,
        .sections = sections,
        .symbols = symbols,
    };
}

fn collectContributions(
    allocator: Allocator,
    contributions: *std.ArrayListUnmanaged(Contribution),
    input: model.Input,
    input_index: usize,
    sections: []const Section,
) model.Error!void {
    for (sections, 0..) |section, section_index| {
        const bucket = classifySection(section) orelse continue;
        const is_bss = (section.flags & coff_uninitialized_data_flags != 0) or (section.offset == 0 and section.size != 0);
        const data: []const u8 = if (is_bss) &.{} else try sectionData(input.bytes, section);
        try contributions.append(allocator, .{
            .bucket = bucket,
            .input_index = input_index,
            .input_name = input.name,
            .section_index = section_index,
            .section_name = section.name,
            .bytes = data,
            .size = section.size,
            .is_bss = is_bss,
            .alignment = @max(section.alignment, 1),
        });
    }
}

fn applyRelocations(
    image: []u8,
    objects: []const LinkObject,
    contributions: []const Contribution,
    definitions: *const std.StringHashMapUnmanaged(SymbolDefinition),
    options: model.LinkOptions,
    active_sections: []const OutputSection,
    bucket_to_out: [bucket_count]?usize,
) model.Error!void {
    const phase = trace.product(.relocation_application);
    defer phase.end();
    for (objects) |link_object| {
        for (link_object.object.relocations) |relocation| {
            if (relocation.kind == absolute_relocation_kind) continue;
            if (relocation.section_index >= link_object.object.sections.len) return error.InvalidObject;
            const section = link_object.object.sections[relocation.section_index];
            if (classifySection(section) == null) continue;
            const source = contributionForSection(
                contributions,
                link_object.input_index,
                relocation.section_index,
            ) orelse return error.InvalidObject;
            if (source.is_bss) return error.InvalidObject;
            const source_out = active_sections[bucket_to_out[@backingInt(source.bucket)].?];
            const symbol = symbolByRawIndex(link_object.object.symbols, relocation.symbol_table_index) orelse return error.InvalidObject;
            const target = try definitionForRelocationSymbol(
                definitions,
                link_object.input_name,
                link_object.input_index,
                link_object.object.sections,
                symbol,
                options,
            );
            const target_contribution = contributionForDefinition(contributions, target) orelse return error.InvalidObject;
            if (target.value > target_contribution.size) return error.InvalidRange;
            const target_out = active_sections[bucket_to_out[@backingInt(target_contribution.bucket)].?];
            const target_rva = try symbolRva(target_out.rva, target_contribution, target.value);

            switch (@as(std.coff.IMAGE.REL.AMD64, @fromBackingInt(@intCast(relocation.kind)))) {
                .ADDR64 => try applyAddr64(
                    image,
                    source_out.file_offset,
                    source,
                    relocation,
                    try checkedRelocationAddU64(options.image_base, target_rva),
                ),
                .ADDR32 => try applyAddr32(
                    image,
                    source_out.file_offset,
                    source,
                    relocation,
                    try checkedRelocationAddU64(options.image_base, target_rva),
                ),
                .ADDR32NB => try applyAddr32(
                    image,
                    source_out.file_offset,
                    source,
                    relocation,
                    target_rva,
                ),
                .REL32 => try applyRel32(
                    image,
                    source_out.file_offset,
                    source_out.rva,
                    source,
                    relocation,
                    target_rva,
                    4,
                ),
                .REL32_1 => try applyRel32(
                    image,
                    source_out.file_offset,
                    source_out.rva,
                    source,
                    relocation,
                    target_rva,
                    5,
                ),
                .REL32_2 => try applyRel32(
                    image,
                    source_out.file_offset,
                    source_out.rva,
                    source,
                    relocation,
                    target_rva,
                    6,
                ),
                .REL32_3 => try applyRel32(
                    image,
                    source_out.file_offset,
                    source_out.rva,
                    source,
                    relocation,
                    target_rva,
                    7,
                ),
                .REL32_4 => try applyRel32(
                    image,
                    source_out.file_offset,
                    source_out.rva,
                    source,
                    relocation,
                    target_rva,
                    8,
                ),
                .REL32_5 => try applyRel32(
                    image,
                    source_out.file_offset,
                    source_out.rva,
                    source,
                    relocation,
                    target_rva,
                    9,
                ),
                else => {
                    if (options.diagnostics) |diagnostics| {
                        diagnostics.recordUnsupportedRelocation(
                            link_object.input_name,
                            section.name,
                            symbol.name,
                            relocation.kind,
                        );
                    }
                    return error.UnsupportedRelocation;
                },
            }
        }
    }
}

fn applyAddr64(
    image: []u8,
    section_file_offset: u64,
    source: Contribution,
    relocation: Relocation,
    target_address: u64,
) model.Error!void {
    const patch_index = try relocationPatchIndex(image, section_file_offset, source, relocation, 8);
    const addend = std.mem.readInt(u64, image[patch_index..][0..8], .little);
    std.mem.writeInt(u64, image[patch_index..][0..8], try checkedRelocationAddU64(target_address, addend), .little);
}

fn applyAddr32(
    image: []u8,
    section_file_offset: u64,
    source: Contribution,
    relocation: Relocation,
    target_address: u64,
) model.Error!void {
    const patch_index = try relocationPatchIndex(image, section_file_offset, source, relocation, 4);
    const addend: u64 = std.mem.readInt(u32, image[patch_index..][0..4], .little);
    const value = try checkedRelocationAddU64(target_address, addend);
    std.mem.writeInt(u32, image[patch_index..][0..4], try checkedU32FromRelocation(value), .little);
}

fn applyRel32(
    image: []u8,
    section_file_offset: u64,
    section_rva: u64,
    source: Contribution,
    relocation: Relocation,
    target_rva: u64,
    base_distance: u64,
) model.Error!void {
    const patch_index = try relocationPatchIndex(image, section_file_offset, source, relocation, 4);

    const place_rva = try checkedAddU64(
        section_rva,
        try checkedAddU64(source.output_offset, relocation.virtual_address),
    );
    const addend: i64 = std.mem.readInt(i32, image[patch_index..][0..4], .little);
    const value = try checkedSubI64(
        try checkedAddI64(try checkedI64FromU64(target_rva), addend),
        try checkedI64FromU64(try checkedAddU64(place_rva, base_distance)),
    );
    std.mem.writeInt(i32, image[patch_index..][0..4], try checkedI32FromI64(value), .little);
}

fn relocationPatchIndex(
    image: []const u8,
    section_file_offset: u64,
    source: Contribution,
    relocation: Relocation,
    width: usize,
) model.Error!usize {
    const patch_file_offset = try checkedAddU64(
        section_file_offset,
        try checkedAddU64(source.output_offset, relocation.virtual_address),
    );
    const patch_index = try checkedUsize(patch_file_offset);
    if (patch_index > image.len or width > image.len - patch_index) return error.InvalidRange;
    return patch_index;
}

fn symbolRva(section_rva: u64, target: Contribution, target_value: u32) model.Error!u64 {
    return try checkedAddU64(
        section_rva,
        try checkedAddU64(target.output_offset, target_value),
    );
}

fn symbolByRawIndex(symbols: []const Symbol, raw_index: u32) ?Symbol {
    for (symbols) |symbol| {
        if (symbol.raw_index == raw_index) return symbol;
    }
    return null;
}

fn definitionForRelocationSymbol(
    definitions: *const std.StringHashMapUnmanaged(SymbolDefinition),
    input_name: []const u8,
    input_index: usize,
    sections: []const Section,
    symbol: Symbol,
    options: model.LinkOptions,
) model.Error!SymbolDefinition {
    if (symbol.section_number > 0) {
        const section_index: usize = @intCast(symbol.section_number - 1);
        if (section_index >= sections.len) return error.InvalidObject;
        return .{
            .input_index = input_index,
            .section_index = section_index,
            .value = symbol.value,
        };
    }
    if (symbol.section_number != 0) return error.InvalidObject;
    if (definitions.get(symbol.name)) |definition| return definition;
    if (options.diagnostics) |diagnostics| diagnostics.recordUndefinedSymbol(input_name, symbol.name);
    return error.UndefinedSymbol;
}

fn indexExternalDefinitions(
    allocator: Allocator,
    definitions: *std.StringHashMapUnmanaged(SymbolDefinition),
    input_index: usize,
    object: Object,
) model.Error!void {
    for (object.symbols) |symbol| {
        if (symbol.storage_class != @backingInt(std.coff.StorageClass.EXTERNAL)) continue;
        if (symbol.section_number <= 0) continue;
        const section_index: usize = @intCast(symbol.section_number - 1);
        if (section_index >= object.sections.len) return error.InvalidObject;
        if (classifySection(object.sections[section_index]) == null) continue;
        const gop = try definitions.getOrPut(allocator, symbol.name);
        if (gop.found_existing) return error.DuplicateSymbol;
        gop.value_ptr.* = .{
            .input_index = input_index,
            .section_index = section_index,
            .value = symbol.value,
        };
    }
}

fn contributionForSection(
    contributions: []const Contribution,
    input_index: usize,
    section_index: usize,
) ?Contribution {
    for (contributions) |contribution| {
        if (contribution.input_index != input_index) continue;
        if (contribution.section_index != section_index) continue;
        return contribution;
    }
    return null;
}

fn layoutContributions(
    contributions: []Contribution,
    bucket_virtual: *[bucket_count]u64,
    bucket_init: *[bucket_count]u64,
) model.Error!void {
    for (0..bucket_count) |b_idx| {
        const bucket: Bucket = @fromBackingInt(@as(u8, @intCast(b_idx)));
        var cursor: u64 = 0;
        for (contributions) |*contribution| {
            if (contribution.bucket != bucket or contribution.is_bss) continue;
            cursor = try alignForward(cursor, contribution.alignment);
            contribution.output_offset = cursor;
            cursor = try checkedAddU64(cursor, contribution.size);
        }
        bucket_init[b_idx] = cursor;
        for (contributions) |*contribution| {
            if (contribution.bucket != bucket or !contribution.is_bss) continue;
            cursor = try alignForward(cursor, contribution.alignment);
            contribution.output_offset = cursor;
            cursor = try checkedAddU64(cursor, contribution.size);
        }
        bucket_virtual[b_idx] = cursor;
    }
}

fn contributionForDefinition(
    contributions: []const Contribution,
    definition: SymbolDefinition,
) ?Contribution {
    for (contributions) |contribution| {
        if (contribution.input_index != definition.input_index) continue;
        if (contribution.section_index != definition.section_index) continue;
        return contribution;
    }
    return null;
}

fn classifySection(section: Section) ?Bucket {
    if (section.size == 0) return null;
    if (section.flags & coff_discardable_flags != 0) return null;
    if (std.mem.startsWith(u8, section.name, ".debug") or
        std.mem.eql(u8, section.name, ".drectve") or
        std.mem.eql(u8, section.name, ".llvm_addrsig")) return null;
    if (std.mem.eql(u8, section.name, ".pdata") or std.mem.startsWith(u8, section.name, ".pdata$")) return .pdata;
    if (std.mem.eql(u8, section.name, ".xdata") or std.mem.startsWith(u8, section.name, ".xdata$")) return .xdata;
    if (section.flags & (coff_code_flags | coff_execute_flags) != 0) return .text;
    if (section.flags & coff_write_flags != 0) return .data;
    if (section.flags & coff_initialized_data_flags != 0) return .rdata;
    return null;
}

fn buildBaseRelocSection(allocator: Allocator, rvas: []u32) Allocator.Error![]u8 {
    if (rvas.len == 0) return &.{};
    std.mem.sort(u32, rvas, {}, std.sort.asc(u32));
    var out: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < rvas.len) {
        const page = rvas[i] & ~@as(u32, 0xfff);
        var j = i;
        while (j < rvas.len and (rvas[j] & ~@as(u32, 0xfff)) == page) : (j += 1) {}
        const count = j - i;
        const padded_count = (count + 1) & ~@as(usize, 1);
        const block_size: u32 = @intCast(8 + padded_count * 2);
        var hdr: [8]u8 = undefined;
        std.mem.writeInt(u32, hdr[0..4], page, .little);
        std.mem.writeInt(u32, hdr[4..8], block_size, .little);
        try out.appendSlice(allocator, &hdr);
        for (rvas[i..j]) |rva| {
            const entry: u16 = (10 << 12) | @as(u16, @truncate(rva & 0xfff));
            var eb: [2]u8 = undefined;
            std.mem.writeInt(u16, &eb, entry, .little);
            try out.appendSlice(allocator, &eb);
        }
        if (padded_count != count) {
            try out.appendSlice(allocator, &.{ 0, 0 });
        }
        i = j;
    }
    return out.items;
}

fn sortPdataEntries(bytes: []u8) void {
    const count = bytes.len / 12;
    if (count < 2) return;
    var i: usize = 1;
    while (i < count) : (i += 1) {
        var cur: [12]u8 = bytes[i * 12 ..][0..12].*;
        const cur_begin = std.mem.readInt(u32, cur[0..4], .little);
        var j: usize = i;
        while (j > 0) {
            const prev_begin = std.mem.readInt(u32, bytes[(j - 1) * 12 ..][0..4], .little);
            if (prev_begin <= cur_begin) break;
            @memcpy(bytes[j * 12 ..][0..12], bytes[(j - 1) * 12 ..][0..12]);
            j -= 1;
        }
        @memcpy(bytes[j * 12 ..][0..12], &cur);
    }
}

fn sectionData(bytes: []const u8, section: Section) model.Error![]const u8 {
    return try range(bytes, try checkedUsize(section.offset), try checkedUsize(section.size));
}

fn writePeHeaders(
    image: []u8,
    options: model.LinkOptions,
    sections: []const OutputSection,
    headers_size: u64,
    entry_rva: u32,
    size_of_image: u64,
    pdata_sec: ?OutputSection,
    reloc_sec: ?OutputSection,
) model.Error!void {
    image[0] = 'M';
    image[1] = 'Z';
    writeU32(image, 0x3c, pe_offset);
    @memcpy(image[pe_offset..][0..pe_signature_size], "PE\x00\x00");

    const coff_offset = pe_offset + pe_signature_size;
    writeU16(image, coff_offset, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64));
    writeU16(image, coff_offset + 2, @intCast(sections.len));
    writeU32(image, coff_offset + 16, pe32_plus_optional_header_size);
    writeU16(image, coff_offset + 18, coff_executable_flags);

    var size_of_code: u64 = 0;
    var size_of_init_data: u64 = 0;
    var size_of_uninit_data: u64 = 0;
    var base_of_code: u64 = options.page_size;
    for (sections) |sec| {
        if (sec.bucket == .text) {
            size_of_code = try checkedAddU64(size_of_code, sec.raw_size);
            base_of_code = sec.rva;
        } else {
            size_of_init_data = try checkedAddU64(size_of_init_data, sec.raw_size);
            if (sec.virtual_size > sec.init_size) {
                size_of_uninit_data = try checkedAddU64(size_of_uninit_data, sec.virtual_size - sec.init_size);
            }
        }
    }

    const optional_offset = coff_offset + header_size;
    writeU16(image, optional_offset, pe32_plus_magic);
    writeU32(image, optional_offset + 4, try checkedU32FromU64(size_of_code));
    writeU32(image, optional_offset + 8, try checkedU32FromU64(size_of_init_data));
    writeU32(image, optional_offset + 12, try checkedU32FromU64(size_of_uninit_data));
    writeU32(image, optional_offset + 16, entry_rva);
    writeU32(image, optional_offset + 20, try checkedU32FromU64(base_of_code));
    writeU64(image, optional_offset + 24, options.image_base);
    writeU32(image, optional_offset + 32, try checkedU32FromU64(options.page_size));
    writeU32(image, optional_offset + 36, coff_file_alignment);
    writeU16(image, optional_offset + 40, 6);
    writeU16(image, optional_offset + 48, 6);
    writeU32(image, optional_offset + 56, try checkedU32FromU64(size_of_image));
    writeU32(image, optional_offset + 60, try checkedU32FromU64(headers_size));
    writeU16(image, optional_offset + 68, options.pe_subsystem);
    const dll_chars: u16 = @as(u16, nx_compat_dll_characteristic) | if (reloc_sec != null) @as(u16, dynamic_base_dll_characteristic) else 0;
    writeU16(image, optional_offset + 70, dll_chars);
    writeU64(image, optional_offset + 72, 0x100000);
    writeU64(image, optional_offset + 80, 0x1000);
    writeU64(image, optional_offset + 88, 0x100000);
    writeU64(image, optional_offset + 96, 0x1000);
    writeU32(image, optional_offset + 108, pe_data_directory_count);

    const dd_base = optional_offset + 112;
    if (pdata_sec) |psec| {
        writeU32(image, dd_base + 3 * 8, try checkedU32FromU64(psec.rva));
        writeU32(image, dd_base + 3 * 8 + 4, try checkedU32FromU64(psec.virtual_size));
    }
    if (reloc_sec) |rsec| {
        writeU32(image, dd_base + 5 * 8, try checkedU32FromU64(rsec.rva));
        writeU32(image, dd_base + 5 * 8 + 4, try checkedU32FromU64(rsec.virtual_size));
    }

    const section_table = optional_offset + pe32_plus_optional_header_size;
    for (sections, 0..) |sec, idx| {
        const so = section_table + idx * section_header_size;
        writeName(image, so, 8, sec.name);
        writeU32(image, so + 8, try checkedU32FromU64(sec.virtual_size));
        writeU32(image, so + 12, try checkedU32FromU64(sec.rva));
        writeU32(image, so + 16, try checkedU32FromU64(sec.raw_size));
        writeU32(image, so + 20, try checkedU32FromU64(sec.file_offset));
        writeU32(image, so + 36, sec.characteristics);
    }
}

fn alignForward(value: u64, alignment: u64) model.Error!u64 {
    if (alignment == 0) return error.InvalidAlignment;
    if (!std.math.isPowerOfTwo(alignment)) return error.InvalidAlignment;
    const mask = alignment - 1;
    return (try checkedAddU64(value, mask)) & ~mask;
}

fn targetFromMachine(machine: u16) model.Error!model.Target {
    return switch (@as(std.coff.IMAGE.FILE.MACHINE, @fromBackingInt(@intCast(machine)))) {
        .AMD64 => .{
            .object_format = .coff,
            .architecture = .x86_64,
            .endianness = .little,
            .pointer_width_bits = 64,
        },
        .ARM64 => .{
            .object_format = .coff,
            .architecture = .aarch64,
            .endianness = .little,
            .pointer_width_bits = 64,
        },
        else => error.UnsupportedArchitecture,
    };
}

fn coffStringTable(bytes: []const u8, symbol_table_offset: u32, symbol_count: u32) model.Error![]const u8 {
    if (symbol_table_offset == 0) return &.{};
    const symbol_bytes_len = try checkedMul(try checkedUsize(symbol_count), symbol_size);
    const string_table_offset = try checkedUsize(symbol_table_offset) + symbol_bytes_len;
    _ = try range(bytes, string_table_offset, 4);
    const string_table_size = try readU32(bytes, string_table_offset);
    if (string_table_size < 4) return error.InvalidStringTable;
    return try range(bytes, string_table_offset, try checkedUsize(string_table_size));
}

fn coffSymbolRange(bytes: []const u8, symbol_table_offset: u32, symbol_count: u32) model.Error![]const u8 {
    if (symbol_count == 0) return &.{};
    if (symbol_table_offset == 0) return error.InvalidObject;
    return try range(
        bytes,
        try checkedUsize(symbol_table_offset),
        try checkedMul(try checkedUsize(symbol_count), symbol_size),
    );
}

fn parseRelocations(
    allocator: Allocator,
    parsed: *const pe_format.coff.Object,
    architecture: model.Architecture,
    sections: []const Section,
    primary_symbol_indices: []const bool,
) model.Error![]Relocation {
    var relocation_count: usize = 0;
    for (sections) |section| {
        relocation_count = try checkedAdd(relocation_count, section.relocation_count);
    }

    const relocations = try allocator.alloc(Relocation, relocation_count);
    errdefer allocator.free(relocations);

    var cursor: usize = 0;
    for (sections, 0..) |section, section_index| {
        var relocs = parsed.relocations(parsed.section(@intCast(section_index))) catch {
            return error.InvalidRange;
        };
        while (relocs.next()) |reloc| {
            if (reloc.kind != absolute_relocation_kind) {
                try validateRelocationSpan(architecture, reloc.kind, reloc.virtual_address, section.size);
                if (!isPrimarySymbolIndex(primary_symbol_indices, reloc.symbol_table_index)) {
                    return error.InvalidObject;
                }
            }
            relocations[cursor] = .{
                .section_index = section_index,
                .virtual_address = reloc.virtual_address,
                .symbol_table_index = reloc.symbol_table_index,
                .kind = reloc.kind,
            };
            cursor += 1;
        }
    }

    return relocations;
}

fn validateRelocationSpan(
    architecture: model.Architecture,
    kind: u16,
    virtual_address: u32,
    section_size: u32,
) model.Error!void {
    if (virtual_address >= section_size) return error.InvalidObject;
    if (coffRelocationWidth(architecture, kind)) |width| {
        const offset: u64 = virtual_address;
        const size: u64 = section_size;
        if (width > size - offset) return error.InvalidObject;
    }
}

fn coffRelocationWidth(architecture: model.Architecture, kind: u16) ?u64 {
    return switch (architecture) {
        .x86_64 => coffAmd64RelocationWidth(kind),
        .aarch64 => coffArm64RelocationWidth(kind),
        else => null,
    };
}

fn coffAmd64RelocationWidth(kind: u16) ?u64 {
    return switch (@as(std.coff.IMAGE.REL.AMD64, @fromBackingInt(@intCast(kind)))) {
        .ADDR64 => 8,
        .SECTION => 2,
        .SECREL7 => 1,
        .ADDR32,
        .ADDR32NB,
        .REL32,
        .REL32_1,
        .REL32_2,
        .REL32_3,
        .REL32_4,
        .REL32_5,
        .SECREL,
        .TOKEN,
        .SREL32,
        .SSPAN32,
        => 4,
        else => null,
    };
}

fn coffArm64RelocationWidth(kind: u16) ?u64 {
    return switch (@as(std.coff.IMAGE.REL.ARM64, @fromBackingInt(@intCast(kind)))) {
        .SECTION => 2,
        .ADDR64 => 8,
        .ADDR32,
        .ADDR32NB,
        .BRANCH26,
        .PAGEBASE_REL21,
        .REL21,
        .PAGEOFFSET_12A,
        .PAGEOFFSET_12L,
        .SECREL,
        .SECREL_LOW12A,
        .SECREL_HIGH12A,
        .SECREL_LOW12L,
        .TOKEN,
        .BRANCH19,
        .BRANCH14,
        .REL32,
        => 4,
        else => null,
    };
}

fn isPrimarySymbolIndex(primary_symbol_indices: []const bool, symbol_table_index: u32) bool {
    const index = std.math.cast(usize, symbol_table_index) orelse return false;
    return index < primary_symbol_indices.len and primary_symbol_indices[index];
}

fn validateSymbolSectionNumber(section_number: i16, section_count: u16) model.Error!void {
    if (section_number == 0 or section_number == -1 or section_number == -2) return;
    if (section_number < 0) return error.InvalidObject;
    if (@as(u16, @intCast(section_number)) > section_count) return error.InvalidObject;
}

fn range(bytes: []const u8, offset: usize, len: usize) model.Error![]const u8 {
    if (offset > bytes.len) return error.InvalidRange;
    if (len > bytes.len - offset) return error.InvalidRange;
    return bytes[offset..][0..len];
}

fn readU16(bytes: []const u8, offset: usize) model.Error!u16 {
    return std.mem.readInt(u16, (try range(bytes, offset, 2))[0..2], .little);
}

fn readU32(bytes: []const u8, offset: usize) model.Error!u32 {
    return std.mem.readInt(u32, (try range(bytes, offset, 4))[0..4], .little);
}

fn checkedUsize(value: anytype) model.Error!usize {
    return std.math.cast(usize, value) orelse error.InvalidRange;
}

fn checkedMul(a: usize, b: usize) model.Error!usize {
    return std.math.mul(usize, a, b) catch error.InvalidRange;
}

fn checkedAdd(a: usize, b: usize) model.Error!usize {
    return std.math.add(usize, a, b) catch error.InvalidRange;
}

fn checkedAddU64(a: u64, b: u64) model.Error!u64 {
    return std.math.add(u64, a, b) catch error.InvalidRange;
}

fn checkedAddI64(a: i64, b: i64) model.Error!i64 {
    return std.math.add(i64, a, b) catch error.InvalidRange;
}

fn checkedSubI64(a: i64, b: i64) model.Error!i64 {
    return std.math.sub(i64, a, b) catch error.InvalidRange;
}

fn checkedU32FromU64(value: u64) model.Error!u32 {
    return std.math.cast(u32, value) orelse error.InvalidRange;
}

fn checkedRelocationAddU64(a: u64, b: u64) model.Error!u64 {
    return std.math.add(u64, a, b) catch error.RelocationOverflow;
}

fn checkedU32FromRelocation(value: u64) model.Error!u32 {
    return std.math.cast(u32, value) orelse error.RelocationOverflow;
}

fn checkedI64FromU64(value: u64) model.Error!i64 {
    return std.math.cast(i64, value) orelse error.InvalidRange;
}

fn checkedI32FromI64(value: i64) model.Error!i32 {
    return std.math.cast(i32, value) orelse error.RelocationOverflow;
}

fn writeU16(bytes: []u8, offset: usize, value: u16) void {
    std.mem.writeInt(u16, bytes[offset..][0..2], value, .little);
}

fn writeI16(bytes: []u8, offset: usize, value: i16) void {
    std.mem.writeInt(i16, bytes[offset..][0..2], value, .little);
}

fn writeU32(bytes: []u8, offset: usize, value: u32) void {
    std.mem.writeInt(u32, bytes[offset..][0..4], value, .little);
}

fn writeU64(bytes: []u8, offset: usize, value: u64) void {
    std.mem.writeInt(u64, bytes[offset..][0..8], value, .little);
}

fn writeName(bytes: []u8, offset: usize, comptime size: usize, value: []const u8) void {
    @memset(bytes[offset..][0..size], 0);
    @memcpy(bytes[offset..][0..value.len], value);
}

fn fixtureObject(allocator: Allocator) ![]u8 {
    const text = "\xe8\x00\x00\x00\x00\x90\x90\xc3";
    const section_offset = header_size;
    const text_offset = header_size + section_header_size;
    const relocation_offset = text_offset + text.len;
    const symbol_offset = relocation_offset + relocation_size;
    const string_name = "long_external_symbol";
    const string_table_size = 4 + string_name.len + 1;
    const string_table_offset = symbol_offset + 2 * symbol_size;
    const total_size = string_table_offset + string_table_size;

    const bytes = try allocator.alloc(u8, total_size);
    @memset(bytes, 0);

    writeU16(bytes, 0, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64));
    writeU16(bytes, 2, 1);
    writeU32(bytes, 8, @intCast(symbol_offset));
    writeU32(bytes, 12, 2);

    writeName(bytes, section_offset, 8, ".text");
    writeU32(bytes, section_offset + 16, text.len);
    writeU32(bytes, section_offset + 20, @intCast(text_offset));
    writeU32(bytes, section_offset + 24, @intCast(relocation_offset));
    writeU16(bytes, section_offset + 32, 1);
    writeU32(bytes, section_offset + 36, 0x60500020);
    @memcpy(bytes[text_offset..][0..text.len], text);
    writeU32(bytes, relocation_offset, 1);
    writeU32(bytes, relocation_offset + 4, 0);
    writeU16(bytes, relocation_offset + 8, @backingInt(std.coff.IMAGE.REL.AMD64.REL32));

    writeName(bytes, symbol_offset, 8, "_start");
    writeU32(bytes, symbol_offset + 8, 0);
    writeI16(bytes, symbol_offset + 12, 1);
    bytes[symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);

    const long_symbol_offset = symbol_offset + symbol_size;
    writeU32(bytes, long_symbol_offset + 4, 4);
    writeU32(bytes, long_symbol_offset + 8, 1);
    writeI16(bytes, long_symbol_offset + 12, 1);
    bytes[long_symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);

    writeU32(bytes, string_table_offset, string_table_size);
    @memcpy(bytes[string_table_offset + 4 ..][0..string_name.len], string_name);
    return bytes;
}

fn fixtureRelocationOnlyObject(allocator: Allocator) ![]u8 {
    const section_offset = header_size;
    const text = "\x00\x00\x00\x00";
    const text_offset = header_size + section_header_size;
    const relocation_offset = text_offset + text.len;
    const symbol_offset = relocation_offset + relocation_size;
    const string_table_offset = symbol_offset + symbol_size;
    const total_size = string_table_offset + 4;

    const bytes = try allocator.alloc(u8, total_size);
    @memset(bytes, 0);

    writeU16(bytes, 0, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64));
    writeU16(bytes, 2, 1);
    writeU32(bytes, 8, @intCast(symbol_offset));
    writeU32(bytes, 12, 1);

    writeName(bytes, section_offset, 8, ".text");
    writeU32(bytes, section_offset + 16, text.len);
    writeU32(bytes, section_offset + 20, @intCast(text_offset));
    writeU32(bytes, section_offset + 24, @intCast(relocation_offset));
    writeU16(bytes, section_offset + 32, 1);
    writeU32(bytes, section_offset + 36, 0x60500020);
    @memcpy(bytes[text_offset..][0..text.len], text);

    writeU32(bytes, relocation_offset, 0);
    writeU32(bytes, relocation_offset + 4, 0);
    writeU16(bytes, relocation_offset + 8, @backingInt(std.coff.IMAGE.REL.AMD64.ADDR32NB));

    writeName(bytes, symbol_offset, 8, "_target");
    writeI16(bytes, symbol_offset + 12, 1);
    bytes[symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);
    writeU32(bytes, string_table_offset, 4);

    return bytes;
}

fn fixtureExecutableObject(allocator: Allocator) ![]u8 {
    const section_offset = header_size;
    const text = "\x31\xc0\xc3";
    const text_offset = header_size + section_header_size;
    const symbol_offset = text_offset + text.len;
    const string_table_offset = symbol_offset + symbol_size;
    const total_size = string_table_offset + 4;

    const bytes = try allocator.alloc(u8, total_size);
    @memset(bytes, 0);

    writeU16(bytes, 0, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64));
    writeU16(bytes, 2, 1);
    writeU32(bytes, 8, @intCast(symbol_offset));
    writeU32(bytes, 12, 1);

    writeName(bytes, section_offset, 8, ".text");
    writeU32(bytes, section_offset + 16, text.len);
    writeU32(bytes, section_offset + 20, @intCast(text_offset));
    writeU32(bytes, section_offset + 36, 0x60500020);
    @memcpy(bytes[text_offset..][0..text.len], text);

    writeName(bytes, symbol_offset, 8, "_start");
    writeI16(bytes, symbol_offset + 12, 1);
    bytes[symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);
    writeU32(bytes, string_table_offset, 4);

    return bytes;
}

fn fixtureRel32CallerObject(allocator: Allocator) ![]u8 {
    const section_offset = header_size;
    const text = "\xe8\x00\x00\x00\x00\xc3";
    const text_offset = header_size + section_header_size;
    const relocation_offset = text_offset + text.len;
    const symbol_offset = relocation_offset + relocation_size;
    const string_table_offset = symbol_offset + 2 * symbol_size;
    const total_size = string_table_offset + 4;

    const bytes = try allocator.alloc(u8, total_size);
    @memset(bytes, 0);

    writeU16(bytes, 0, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64));
    writeU16(bytes, 2, 1);
    writeU32(bytes, 8, @intCast(symbol_offset));
    writeU32(bytes, 12, 2);

    writeName(bytes, section_offset, 8, ".text");
    writeU32(bytes, section_offset + 16, text.len);
    writeU32(bytes, section_offset + 20, @intCast(text_offset));
    writeU32(bytes, section_offset + 24, @intCast(relocation_offset));
    writeU16(bytes, section_offset + 32, 1);
    writeU32(bytes, section_offset + 36, 0x60500020);
    @memcpy(bytes[text_offset..][0..text.len], text);

    writeU32(bytes, relocation_offset, 1);
    writeU32(bytes, relocation_offset + 4, 1);
    writeU16(bytes, relocation_offset + 8, @backingInt(std.coff.IMAGE.REL.AMD64.REL32));

    writeName(bytes, symbol_offset, 8, "_start");
    writeI16(bytes, symbol_offset + 12, 1);
    bytes[symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);

    const callee_symbol_offset = symbol_offset + symbol_size;
    writeName(bytes, callee_symbol_offset, 8, "callee");
    writeI16(bytes, callee_symbol_offset + 12, 0);
    bytes[callee_symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);

    writeU32(bytes, string_table_offset, 4);
    return bytes;
}

fn fixtureRel32CalleeObject(allocator: Allocator) ![]u8 {
    const section_offset = header_size;
    const text = "\xc3";
    const text_offset = header_size + section_header_size;
    const symbol_offset = text_offset + text.len;
    const string_table_offset = symbol_offset + symbol_size;
    const total_size = string_table_offset + 4;

    const bytes = try allocator.alloc(u8, total_size);
    @memset(bytes, 0);

    writeU16(bytes, 0, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64));
    writeU16(bytes, 2, 1);
    writeU32(bytes, 8, @intCast(symbol_offset));
    writeU32(bytes, 12, 1);

    writeName(bytes, section_offset, 8, ".text");
    writeU32(bytes, section_offset + 16, text.len);
    writeU32(bytes, section_offset + 20, @intCast(text_offset));
    writeU32(bytes, section_offset + 36, 0x60500020);
    @memcpy(bytes[text_offset..][0..text.len], text);

    writeName(bytes, symbol_offset, 8, "callee");
    writeI16(bytes, symbol_offset + 12, 1);
    bytes[symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);
    writeU32(bytes, string_table_offset, 4);

    return bytes;
}

fn fixtureAmd64AddressRelocationObject(allocator: Allocator) ![]u8 {
    const section_offset = header_size;
    const text_len = 17;
    const text_offset = header_size + section_header_size;
    const relocation_count = 3;
    const relocation_offset = text_offset + text_len;
    const symbol_offset = relocation_offset + relocation_count * relocation_size;
    const string_table_offset = symbol_offset + 2 * symbol_size;
    const total_size = string_table_offset + 4;

    const bytes = try allocator.alloc(u8, total_size);
    @memset(bytes, 0);

    writeU16(bytes, 0, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64));
    writeU16(bytes, 2, 1);
    writeU32(bytes, 8, @intCast(symbol_offset));
    writeU32(bytes, 12, 2);

    writeName(bytes, section_offset, 8, ".text");
    writeU32(bytes, section_offset + 16, text_len);
    writeU32(bytes, section_offset + 20, @intCast(text_offset));
    writeU32(bytes, section_offset + 24, @intCast(relocation_offset));
    writeU16(bytes, section_offset + 32, relocation_count);
    writeU32(bytes, section_offset + 36, 0x60500020);
    writeU64(bytes, text_offset, 5);
    writeU32(bytes, text_offset + 8, 7);
    writeU32(bytes, text_offset + 12, 11);
    bytes[text_offset + 16] = 0xc3;

    writeU32(bytes, relocation_offset, 0);
    writeU32(bytes, relocation_offset + 4, 1);
    writeU16(bytes, relocation_offset + 8, @backingInt(std.coff.IMAGE.REL.AMD64.ADDR64));

    const addr32_relocation_offset = relocation_offset + relocation_size;
    writeU32(bytes, addr32_relocation_offset, 8);
    writeU32(bytes, addr32_relocation_offset + 4, 1);
    writeU16(bytes, addr32_relocation_offset + 8, @backingInt(std.coff.IMAGE.REL.AMD64.ADDR32));

    const rva_relocation_offset = addr32_relocation_offset + relocation_size;
    writeU32(bytes, rva_relocation_offset, 12);
    writeU32(bytes, rva_relocation_offset + 4, 1);
    writeU16(bytes, rva_relocation_offset + 8, @backingInt(std.coff.IMAGE.REL.AMD64.ADDR32NB));

    writeName(bytes, symbol_offset, 8, "_start");
    writeI16(bytes, symbol_offset + 12, 1);
    bytes[symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);

    const target_symbol_offset = symbol_offset + symbol_size;
    writeName(bytes, target_symbol_offset, 8, "target");
    writeU32(bytes, target_symbol_offset + 8, 16);
    writeI16(bytes, target_symbol_offset + 12, 1);
    bytes[target_symbol_offset + 16] = @backingInt(std.coff.StorageClass.STATIC);
    writeU32(bytes, string_table_offset, 4);

    return bytes;
}

fn fixtureRel32VariantsObject(allocator: Allocator) ![]u8 {
    const section_offset = header_size;
    const text_len = 33;
    const target_offset = 32;
    const text_offset = header_size + section_header_size;
    const relocation_count = 6;
    const relocation_offset = text_offset + text_len;
    const symbol_offset = relocation_offset + relocation_count * relocation_size;
    const string_table_offset = symbol_offset + 2 * symbol_size;
    const total_size = string_table_offset + 4;

    const bytes = try allocator.alloc(u8, total_size);
    @memset(bytes, 0);

    writeU16(bytes, 0, @backingInt(std.coff.IMAGE.FILE.MACHINE.AMD64));
    writeU16(bytes, 2, 1);
    writeU32(bytes, 8, @intCast(symbol_offset));
    writeU32(bytes, 12, 2);

    writeName(bytes, section_offset, 8, ".text");
    writeU32(bytes, section_offset + 16, text_len);
    writeU32(bytes, section_offset + 20, @intCast(text_offset));
    writeU32(bytes, section_offset + 24, @intCast(relocation_offset));
    writeU16(bytes, section_offset + 32, relocation_count);
    writeU32(bytes, section_offset + 36, 0x60500020);
    bytes[text_offset + target_offset] = 0xc3;

    const kinds = [_]std.coff.IMAGE.REL.AMD64{
        .REL32,
        .REL32_1,
        .REL32_2,
        .REL32_3,
        .REL32_4,
        .REL32_5,
    };
    for (kinds, 0..) |kind, index| {
        const current_relocation_offset = relocation_offset + index * relocation_size;
        writeU32(bytes, current_relocation_offset, @intCast(index * 4));
        writeU32(bytes, current_relocation_offset + 4, 1);
        writeU16(bytes, current_relocation_offset + 8, @backingInt(kind));
    }

    writeName(bytes, symbol_offset, 8, "_start");
    writeI16(bytes, symbol_offset + 12, 1);
    bytes[symbol_offset + 16] = @backingInt(std.coff.StorageClass.EXTERNAL);

    const target_symbol_offset = symbol_offset + symbol_size;
    writeName(bytes, target_symbol_offset, 8, "target");
    writeU32(bytes, target_symbol_offset + 8, target_offset);
    writeI16(bytes, target_symbol_offset + 12, 1);
    bytes[target_symbol_offset + 16] = @backingInt(std.coff.StorageClass.STATIC);
    writeU32(bytes, string_table_offset, 4);

    return bytes;
}
