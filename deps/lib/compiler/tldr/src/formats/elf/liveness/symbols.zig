const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const state = @import("state.zig");

const model = root.model;
const GlobalSymbol = elf.layout.GlobalSymbol;
const ObjectFile = elf.parser.ObjectFile;
const SectionRef = elf.parser.SectionRef;
const State = state.State;
const SymbolRef = elf.layout.SymbolRef;
const SyntheticBoundary = elf.addressing.Boundary;
const boundarySectionNameMatches = elf.addressing.boundarySectionNameMatches;
const foldedSection = elf.section_state.foldedSection;
const sectionDiscarded = elf.section_state.sectionDiscarded;
const sectionIsAllocated = elf.format.sectionIsAllocated;
const sectionNameOrEmpty = elf.parser.sectionNameOrEmpty;
const symbolDisplaced = elf.section_state.symbolDisplaced;
const syntheticBoundaryForSymbol = elf.addressing.boundaryForSymbol;

pub fn mark(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    shared_symbols: *const std.StringHashMapUnmanaged(void),
    live: *State,
    symbol_ref: SymbolRef,
    options: model.LinkOptions,
) model.Error!void {
    if (symbol_ref.object_index >= objects.len) return error.InvalidObject;
    const object = objects[symbol_ref.object_index];
    if (symbol_ref.symbol_index >= object.symbols.len) return error.UndefinedSymbol;

    const symbol = object.symbols[symbol_ref.symbol_index];
    if (symbol.isUndefined()) {
        const global = globals.get(symbol.name) orelse {
            if (symbol.isOptionalUndefined()) return;
            if (shared_symbols.contains(symbol.name)) return;
            if (syntheticBoundaryForSymbol(symbol.name)) |boundary| {
                if (try markSyntheticBoundarySections(objects, live, boundary)) return;
                if (boundary.optional()) return;
                if (options.output_kind == .shared_library) return;
                elf.diagnostic.recordUndefinedSymbol(options, object, symbol);
                return error.UndefinedSymbol;
            }
            if (options.output_kind == .shared_library and symbol.name.len != 0) return;
            elf.diagnostic.recordUndefinedSymbol(options, object, symbol);
            return error.UndefinedSymbol;
        };
        return mark(objects, globals, shared_symbols, live, global.ref, options);
    }
    if (symbolDisplaced(object, symbol_ref.symbol_index, symbol) and symbol.name.len != 0) {
        const global = globals.get(symbol.name) orelse return error.MissingSection;
        return mark(objects, globals, shared_symbols, live, global.ref, options);
    }
    if (symbol.isCommon()) {
        if (symbol.name.len == 0) return;
        const global = globals.get(symbol.name) orelse return;
        if (global.ref.eql(symbol_ref)) return;
        return mark(objects, globals, shared_symbols, live, global.ref, options);
    }
    if (symbol.isAbsolute()) return;
    const section_index = symbol.definedSectionIndex(object.sections.len) orelse return error.UnsupportedRelocation;

    try state.markSection(
        live,
        objects,
        .{
            .object_index = symbol_ref.object_index,
            .section_index = section_index,
        },
    );
}

fn markSyntheticBoundarySections(
    objects: []const ObjectFile,
    live: *State,
    boundary: SyntheticBoundary,
) model.Error!bool {
    var found = false;
    for (objects, 0..) |object, object_index| {
        for (object.sections, 0..) |section, section_index| {
            if (!sectionIsAllocated(section)) continue;
            if (section.size == 0) continue;
            if (sectionDiscarded(object, section_index)) continue;
            if (foldedSection(object, section_index) != null) continue;
            if (!boundarySectionNameMatches(boundary, sectionNameOrEmpty(object, section_index))) continue;
            try state.markSection(
                live,
                objects,
                .{
                    .object_index = object_index,
                    .section_index = section_index,
                },
            );
            found = true;
        }
    }
    return found;
}

pub fn markRelocationTargets(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    shared_symbols: *const std.StringHashMapUnmanaged(void),
    live: *State,
    section_ref: SectionRef,
    options: model.LinkOptions,
) model.Error!void {
    const object = objects[section_ref.object_index];
    const relocations = object.relocationsForSection(section_ref.section_index);
    for (relocations, 0..) |entry, relocation_index| {
        if (elf.relocation.isNone(entry)) continue;
        if (elf.relocation.isRelaxedTlsRuntimeResolver(object, relocations, relocation_index)) continue;
        if (entry.symbolIndex() >= object.symbols.len) return error.UndefinedSymbol;
        try mark(
            objects,
            globals,
            shared_symbols,
            live,
            .{
                .object_index = section_ref.object_index,
                .symbol_index = @intCast(entry.symbolIndex()),
            },
            options,
        );
    }
}
