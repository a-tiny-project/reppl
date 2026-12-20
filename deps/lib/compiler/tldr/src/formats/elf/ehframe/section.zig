const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const record = @import("record.zig");

const model = root.model;
const format = elf.format;
const layout = elf.layout;
const parser = elf.parser;
const section_state = elf.section_state;
const ObjectFile = parser.ObjectFile;
const SectionHeader = format.SectionHeader;
const Rela = format.Rela;
const OutputSection = layout.OutputSection;
const SectionContribution = layout.SectionContribution;
const EhFrameCieLayout = layout.EhFrameCieLayout;
const GlobalSymbol = layout.GlobalSymbol;
const SymbolRef = layout.SymbolRef;
const validateAlignment = format.validateAlignment;
const alignForwardU64 = format.alignForwardU64;
const contributionReserveSize = layout.contributionReserveSize;
const sectionDiscarded = section_state.sectionDiscarded;
const foldedSection = section_state.foldedSection;
const sectionNameOrEmpty = parser.sectionNameOrEmpty;
const sectionIsAllocated = format.sectionIsAllocated;
const sectionBytes = format.sectionBytes;

pub fn is(object: ObjectFile, section_index: usize, section: SectionHeader) bool {
    if (!sectionIsAllocated(section)) return false;
    if (section.section_type == std.elf.SHT_X86_64_UNWIND) return true;
    return std.mem.eql(u8, sectionNameOrEmpty(object, section_index), ".eh_frame");
}

pub fn walk(
    objects: []const ObjectFile,
    object_index: usize,
    bytes: []const u8,
    source_relocations: []const Rela,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    consumer: anytype,
) model.Error!u64 {
    var window_cursor = record.Cursor.init(source_relocations);
    var query_cursor = window_cursor;

    var input_offset: u64 = 0;
    var output_size: u64 = 0;
    while (try record.read(bytes, input_offset)) |entry| : (input_offset = entry.end()) {
        var keep_record = true;
        var patch_cie_pointer = false;
        var cie_pointer: u32 = 0;
        switch (entry.kind) {
            .terminator => {},
            .cie => consumer.cie(entry.offset, output_size),
            .fde => {
                if (query_cursor.at(entry.initialLocationOffset())) |relocation| {
                    keep_record = (try function(objects, object_index, relocation, globals)) != .discarded;
                }
                if (keep_record) {
                    const cie_field_offset = entry.offset + 4;
                    if (entry.id > cie_field_offset) return error.InvalidObject;
                    cie_pointer = try consumer.resolve(cie_field_offset - entry.id, output_size);
                    patch_cie_pointer = true;
                }
            },
        }

        if (keep_record) {
            emitRelocations(&window_cursor, entry, output_size, consumer);
            consumer.piece(.{
                .input_offset = entry.offset,
                .size = entry.size,
                .output_offset = output_size,
                .patch_cie_pointer = patch_cie_pointer,
                .cie_pointer = cie_pointer,
            });
            output_size += entry.size;
        }
        if (entry.kind == .terminator) break;
    }
    return output_size;
}

pub fn assign(
    output_sections: []OutputSection,
    contributions: []SectionContribution,
    section: SectionHeader,
    section_index: usize,
    output_size: u64,
    options: model.LinkOptions,
) model.Error!void {
    const output_index = layout.fixedSectionIndex(output_sections, .eh_frame);
    var output = &output_sections[output_index];
    try validateAlignment(section.alignment);
    output.alignment = @max(output.alignment, @max(section.alignment, 1));
    const alignment = record.alignment;
    const aligned_offset = if (section.section_type == std.elf.SHT_NOBITS)
        alignForwardU64(output.memory_size, alignment)
    else
        alignForwardU64(output.file_size, alignment);
    const reserved_size = alignForwardU64(contributionReserveSize(output_size, alignment, options), alignment);
    contributions[section_index] = SectionContribution.init(
        output_index,
        aligned_offset,
        output_size,
        reserved_size,
        alignment,
    );

    if (section.section_type == std.elf.SHT_NOBITS) {
        output.memory_size = aligned_offset + reserved_size;
    } else {
        output.file_size = aligned_offset + reserved_size;
        output.memory_size = output.file_size;
    }
}

pub fn cieOutputOffset(cies: []const EhFrameCieLayout, input_offset: u64) ?u64 {
    for (cies) |cie| {
        if (cie.input_offset == input_offset) return cie.output_offset;
    }
    return null;
}

fn emitRelocations(
    cursor: *record.Cursor,
    entry: record.Record,
    output_offset: u64,
    consumer: anytype,
) void {
    var window = cursor.within(entry.offset, entry.end());
    while (window.next()) |relocation| {
        var adjusted = relocation;
        adjusted.offset = output_offset + relocation.offset - entry.offset;
        consumer.relocation(adjusted);
    }
}

pub fn references(
    objects: []const ObjectFile,
    object_index: usize,
    section_index: usize,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    consumer: anytype,
) model.Error!void {
    const object = objects[object_index];
    const relocations = object.relocationsForSection(section_index);
    if (relocations.len == 0) return;
    const bytes = try sectionBytes(object.bytes, object.sections[section_index]);
    var windows = record.Cursor.init(relocations);
    var queries = windows;

    var offset: u64 = 0;
    while (try record.read(bytes, offset)) |entry| : (offset = entry.end()) {
        const described: Function = switch (entry.kind) {
            .terminator, .cie => .outside,
            .fde => if (queries.at(entry.initialLocationOffset())) |relocation|
                try function(objects, object_index, relocation, globals)
            else
                .outside,
        };

        var window = windows.within(entry.offset, entry.end());
        while (window.next()) |relocation| {
            if (elf.relocation.isNone(relocation)) continue;
            if (relocation.symbolIndex() >= object.symbols.len) return error.UndefinedSymbol;
            switch (described) {
                .discarded => {},
                .outside => try consumer.always(relocation),
                .section => |function_section| {
                    if (relocation.offset == entry.initialLocationOffset()) continue;
                    try consumer.withFunction(function_section, relocation);
                },
            }
        }
        if (entry.kind == .terminator) break;
    }
}

pub const Function = union(enum) {
    discarded,
    outside,
    section: usize,
};

pub fn function(
    objects: []const ObjectFile,
    object_index: usize,
    relocation: Rela,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
) model.Error!Function {
    const object = objects[object_index];
    const symbol_index = relocation.symbolIndex();
    if (symbol_index >= object.symbols.len) return error.UndefinedSymbol;
    const symbol = object.symbols[symbol_index];
    if (symbol.isUndefined() or symbol.isCommon() or symbol.isAbsolute()) return .outside;
    const section_index = symbol.definedSectionIndex(object.sections.len) orelse return error.UnsupportedRelocation;
    if (foldedSection(object, section_index) != null) return .discarded;
    if (!sectionDiscarded(object, section_index)) return .{ .section = section_index };
    if (symbol.name.len == 0) return .discarded;
    const global = globals.get(symbol.name) orelse return .discarded;
    const current_ref = SymbolRef{ .object_index = object_index, .symbol_index = symbol_index };
    return if (global.ref.eql(current_ref)) .discarded else .outside;
}
