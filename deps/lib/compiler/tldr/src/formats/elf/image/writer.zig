const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const symbols = @import("symbols.zig");
const retained = @import("retained.zig");
const zero = @import("zero.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const trace = root.trace;
const StringTable = elf.string.Table;
const ObjectFile = elf.parser.ObjectFile;
const ObjectLayout = elf.layout.ObjectLayout;
const OutputSection = elf.layout.OutputSection;
const GlobalSymbol = elf.layout.GlobalSymbol;
const SymbolRef = elf.layout.SymbolRef;
const GotLayout = elf.layout.GotLayout;
const SymbolAddressCache = elf.addressing.Cache;
const SectionHeader = elf.format.SectionHeader;
const SymbolRecord = elf.format.SymbolRecord;
const shdr_size = elf.format.shdr_size;
const sym_size = elf.format.sym_size;
const alignForwardU64 = elf.format.alignForwardU64;
const copyInto = elf.format.copyInto;
const elfSymbolInfo = elf.format.elfSymbolInfo;

pub fn write(
    scratch: Allocator,
    image_allocator: Allocator,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    global_symbol_refs: []const SymbolRef,
    symbol_addresses: *SymbolAddressCache,
    got_layout: GotLayout,
    dynamic_state: *const elf.dynamic.DynamicState,
    manifest_builder: ?*root.incremental.Builder,
    options: model.LinkOptions,
    entry_address: u64,
    live_output_count: usize,
    program_header_count: usize,
    jobs: []const elf.relocation.application.RelocationJob,
) model.Error!root.LinkedImage.Storage.Allocation {
    var shstrtab = try StringTable.init(scratch);
    defer shstrtab.deinit(scratch);
    var strtab = try StringTable.init(scratch);
    defer strtab.deinit(scratch);

    const sh_names = try scratch.alloc(u32, output_sections.len);
    defer scratch.free(sh_names);
    @memset(sh_names, 0);
    for (output_sections, 0..) |section, index| {
        if (section.logicalSize() != 0) sh_names[index] = try shstrtab.add(scratch, section.name());
    }
    const omit_symtab = options.strip_all;
    const sh_name_symtab: u32 = if (omit_symtab) 0 else try shstrtab.add(scratch, ".symtab");
    const sh_name_strtab: u32 = if (omit_symtab) 0 else try shstrtab.add(scratch, ".strtab");
    const sh_name_shstrtab = try shstrtab.add(scratch, ".shstrtab");

    const record_symtab_refs = if (omit_symtab)
        false
    else if (manifest_builder) |builder|
        options.incremental_reserve_strategy == .bucket and builder.recordsContributions()
    else
        false;
    var emitted_refs = std.ArrayListUnmanaged(SymbolRef).empty;
    defer emitted_refs.deinit(scratch);
    const emitted_refs_ptr: ?*std.ArrayListUnmanaged(SymbolRef) = if (record_symtab_refs or options.emit_relocs) &emitted_refs else null;

    var executable_symbols = std.ArrayListUnmanaged(SymbolRecord).empty;
    defer executable_symbols.deinit(scratch);
    var named_symbol_start: usize = 0;
    var first_global_symbol: u32 = 0;
    if (!omit_symtab) {
        const emit_locals = options.emit_relocs or (options.keep_local_symbols and !options.strip_debug);
        var local_symbol_estimate: usize = 0;
        var strtab_bytes_estimate: usize = 0;
        if (emit_locals) {
            for (objects) |object| {
                for (object.symbols) |symbol| {
                    if (!symbols.emitLocal(symbol, options.emit_relocs)) continue;
                    local_symbol_estimate += 1;
                    strtab_bytes_estimate += symbol.name.len + 1;
                }
            }
        }
        for (global_symbol_refs) |ref| {
            strtab_bytes_estimate += objects[ref.object_index].symbols[ref.symbol_index].name.len + 1;
        }

        const local_symbol_capacity = std.math.add(usize, 1, live_output_count) catch return error.InvalidObject;
        const named_symbol_estimate = std.math.add(usize, local_symbol_estimate, global_symbol_refs.len) catch return error.InvalidObject;
        const executable_symbol_capacity = std.math.add(usize, local_symbol_capacity, named_symbol_estimate) catch return error.InvalidObject;
        try executable_symbols.ensureTotalCapacity(scratch, executable_symbol_capacity);
        if (emitted_refs_ptr != null) try emitted_refs.ensureTotalCapacity(scratch, named_symbol_estimate);
        if (strtab_bytes_estimate != 0) try strtab.ensureUnusedCapacity(scratch, strtab_bytes_estimate);
        try executable_symbols.append(scratch, .{});
        for (output_sections) |section| {
            if (section.logicalSize() == 0) continue;
            try executable_symbols.append(scratch, .{
                .info = elfSymbolInfo(std.elf.STB_LOCAL, std.elf.STT_SECTION),
                .section_index = section.section_index,
                .value = if (options.emit_relocs) section.address else 0,
            });
        }
        named_symbol_start = executable_symbols.items.len;
        if (emit_locals) try symbols.appendLocals(scratch, &executable_symbols, emitted_refs_ptr, &strtab, objects, layouts, output_sections, globals, options.emit_relocs, symbol_addresses);
        first_global_symbol = @intCast(executable_symbols.items.len);
        {
            const symbol_phase = trace.product(.write_symbol_table);
            defer symbol_phase.end();
            try symbols.appendExecutable(scratch, &executable_symbols, emitted_refs_ptr, &strtab, objects, layouts, output_sections, globals, global_symbol_refs, symbol_addresses, options.max_link_jobs);
        }
    }

    const relocations = retained.Source{
        .jobs = if (options.emit_relocs) jobs else &.{},
        .objects = objects,
        .layouts = layouts,
        .sections = output_sections,
        .globals = globals,
        .addresses = symbol_addresses,
    };
    const symbol_indices = try relocations.indexSymbols(scratch, &executable_symbols, &strtab, emitted_refs.items, named_symbol_start);
    defer scratch.free(symbol_indices);
    const symtab_size = executable_symbols.items.len * sym_size;

    var last_load_end: u64 = 0;
    for (output_sections) |section| {
        if (section.logicalSize() == 0) continue;
        const file_end = if (section.isNoBits())
            section.file_offset
        else
            section.file_offset + section.fileLoadSize();
        last_load_end = @max(last_load_end, file_end);
    }

    var metadata_offset = alignForwardU64(last_load_end, 8);
    const metadata_start = metadata_offset;
    const tables = try relocations.plan(scratch, &shstrtab, &metadata_offset);
    defer scratch.free(tables.by_section);
    const symtab_offset = metadata_offset;
    if (!omit_symtab) metadata_offset += symtab_size;
    const strtab_offset = metadata_offset;
    if (!omit_symtab) metadata_offset += strtab.bytes().len;
    const shstrtab_offset = metadata_offset;
    metadata_offset += shstrtab.bytes().len;
    const shoff = alignForwardU64(metadata_offset, 8);
    if (manifest_builder) |builder| {
        builder.setSectionHeaderOffset(shoff);
        if (record_symtab_refs) {
            try builder.ensureSymtabCapacity(emitted_refs.items.len);
            var last_object_index: usize = std.math.maxInt(usize);
            var last_input_name_id: u32 = 0;
            for (emitted_refs.items, 0..) |ref, idx| {
                const object = objects[ref.object_index];
                if (ref.object_index != last_object_index) {
                    last_object_index = ref.object_index;
                    last_input_name_id = try builder.internString(object.name);
                }
                const sym_offset = symtab_offset + @as(u64, @intCast(named_symbol_start + idx)) * sym_size;
                try builder.addSymtabSymbolWithNameId(
                    sym_offset,
                    object.input_index,
                    last_input_name_id,
                    @intCast(ref.symbol_index),
                    object.symbols[ref.symbol_index].size,
                );
            }
        }
    }

    const shnum = 1 + live_output_count + tables.count + (if (omit_symtab) @as(usize, 1) else 3);
    if (shnum > std.math.maxInt(u16)) return error.TooManySections;
    const symtab_section_index: u16 = @intCast(1 + live_output_count + tables.count);
    const strtab_section_index: u16 = symtab_section_index + 1;
    const shstrtab_section_index: u16 = if (omit_symtab) @intCast(1 + live_output_count) else strtab_section_index + 1;
    const total_size = shoff + shnum * shdr_size;

    var allocation = try root.LinkedImage.Storage.allocate(image_allocator, @intCast(total_size), options);
    errdefer allocation.deinit(image_allocator);
    const image = allocation.bytes;
    if (allocation.needsZeroFill()) {
        const zero_phase = trace.product(.write_zero_fill);
        defer zero_phase.end();
        try zero.unwrittenFileRanges(scratch, image, objects, layouts, output_sections, metadata_start, metadata_offset, shoff, options.exec_padding_byte);
    }
    try writeGeneratedPayloads(scratch, image, objects, layouts, output_sections, globals, symbol_addresses, options);
    try elf.dynamic.writeSections(scratch, image, objects, layouts, output_sections, globals, symbol_addresses, dynamic_state);
    try elf.got_table.writePayload(image, objects, layouts, output_sections, globals, symbol_addresses, got_layout, dynamic_state);

    elf.program.writeElfHeader(image, .{
        .elf_type = if (options.pie) .DYN else .EXEC,
        .machine = if (options.target.architecture == .aarch64) .AARCH64 else .X86_64,
        .entry_address = entry_address,
        .program_header_count = @intCast(program_header_count),
        .section_header_offset = shoff,
        .section_count = @intCast(shnum),
        .section_string_table_index = shstrtab_section_index,
    });
    elf.program.writeProgramHeaders(image, output_sections, options, program_header_count);
    const metadata_phase = trace.product(.write_metadata);
    if (!omit_symtab) {
        const symbol_table = image[@as(usize, @intCast(symtab_offset))..];
        for (executable_symbols.items, 0..) |entry, index| {
            entry.write(symbol_table, index * sym_size);
        }
        copyInto(image, @intCast(strtab_offset), strtab.bytes());
    }
    copyInto(image, @intCast(shstrtab_offset), shstrtab.bytes());
    metadata_phase.end();

    const dynsym_section_index: u32 = elf.layout.fixedSectionConst(output_sections, .dynsym).section_index;
    const dynstr_section_index: u32 = elf.layout.fixedSectionConst(output_sections, .dynstr).section_index;
    const got_plt_section_index: u32 = elf.layout.fixedSectionConst(output_sections, .got_plt).section_index;

    const section_table = image[@as(usize, @intCast(shoff))..];
    var next_section_index: u16 = 1;
    (SectionHeader{}).write(section_table, 0);
    for (output_sections, 0..) |section, output_index| {
        if (section.logicalSize() == 0) continue;
        var sh_link: u32 = 0;
        var sh_info: u32 = 0;
        if (section.kind) |kind| switch (kind) {
            .gnu_hash, .gnu_version, .rela_dyn => sh_link = dynsym_section_index,
            .dynsym => {
                sh_link = dynstr_section_index;
                sh_info = 1;
            },
            .gnu_version_r => {
                sh_link = dynstr_section_index;
                sh_info = dynamic_state.verneed_count;
            },
            .rela_plt => {
                sh_link = dynsym_section_index;
                sh_info = got_plt_section_index;
            },
            .dynamic => sh_link = dynstr_section_index,
            else => {},
        };
        (SectionHeader{
            .name_offset = sh_names[output_index],
            .section_type = section.sectionType(),
            .flags = section.flags(),
            .address = section.address,
            .offset = section.file_offset,
            .size = section.logicalSize(),
            .link = sh_link,
            .info = sh_info,
            .alignment = section.alignment,
            .entry_size = section.entrySize(),
        }).write(section_table, @as(usize, next_section_index) * shdr_size);
        next_section_index += 1;
    }
    if (tables.count != 0) {
        tables.writeHeaders(output_sections, section_table, next_section_index, symtab_section_index);
        try relocations.write(scratch, tables, symbol_indices, image);
    }
    if (!omit_symtab) {
        (SectionHeader{
            .name_offset = sh_name_symtab,
            .section_type = std.elf.SHT_SYMTAB,
            .offset = symtab_offset,
            .size = symtab_size,
            .link = strtab_section_index,
            .info = first_global_symbol,
            .alignment = 8,
            .entry_size = sym_size,
        }).write(section_table, @as(usize, symtab_section_index) * shdr_size);
        (SectionHeader{
            .name_offset = sh_name_strtab,
            .section_type = std.elf.SHT_STRTAB,
            .offset = strtab_offset,
            .size = strtab.bytes().len,
            .alignment = 1,
        }).write(section_table, @as(usize, strtab_section_index) * shdr_size);
    }
    (SectionHeader{
        .name_offset = sh_name_shstrtab,
        .section_type = std.elf.SHT_STRTAB,
        .offset = shstrtab_offset,
        .size = shstrtab.bytes().len,
        .alignment = 1,
    }).write(section_table, @as(usize, shstrtab_section_index) * shdr_size);

    return allocation;
}

fn writeGeneratedPayloads(
    scratch: Allocator,
    image: []u8,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    symbol_addresses: *SymbolAddressCache,
    options: model.LinkOptions,
) model.Error!void {
    if (options.build_id != .none) {
        const section = elf.layout.fixedSectionConst(output_sections, .build_id_note);
        try elf.note.writeBuildIdHeader(image, section.file_offset);
    }
    try elf.ehframe.writeHeader(scratch, image, objects, layouts, output_sections, globals, symbol_addresses, options);
}
