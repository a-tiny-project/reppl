const std = @import("std");
const record = @import("record.zig");

const Allocator = std.mem.Allocator;
const Symbol = record.Symbol;

pub const SectionRef = struct {
    object_index: usize,
    section_index: usize,
};

pub fn ensureDiscardedSections(allocator: Allocator, object: anytype) Allocator.Error![]bool {
    if (object.discarded_sections.len != 0) return object.discarded_sections;
    object.discarded_sections = try allocator.alloc(bool, object.sections.len);
    @memset(object.discarded_sections, false);
    return object.discarded_sections;
}

pub fn ensureFoldedSections(allocator: Allocator, object: anytype) Allocator.Error![]?SectionRef {
    if (object.folded_sections.len != 0) return object.folded_sections;
    object.folded_sections = try allocator.alloc(?SectionRef, object.sections.len);
    @memset(object.folded_sections, null);
    return object.folded_sections;
}

pub fn ensureSupersededSymbols(allocator: Allocator, object: anytype) Allocator.Error![]bool {
    if (object.superseded_symbols.len != 0) return object.superseded_symbols;
    object.superseded_symbols = try allocator.alloc(bool, object.symbols.len);
    @memset(object.superseded_symbols, false);
    return object.superseded_symbols;
}

pub inline fn symbolSuperseded(object: anytype, symbol_index: usize) bool {
    if (symbol_index >= object.superseded_symbols.len) return false;
    return object.superseded_symbols[symbol_index];
}

pub inline fn symbolDisplaced(object: anytype, symbol_index: usize, symbol: Symbol) bool {
    return symbolSuperseded(object, symbol_index) or symbolSectionDiscarded(object, symbol);
}

pub inline fn sectionDiscarded(object: anytype, section_index: usize) bool {
    if (section_index >= object.discarded_sections.len) return false;
    return object.discarded_sections[section_index];
}

pub inline fn foldedSection(object: anytype, section_index: usize) ?SectionRef {
    if (section_index >= object.folded_sections.len) return null;
    return object.folded_sections[section_index];
}

pub fn symbolSectionDiscarded(object: anytype, symbol: Symbol) bool {
    const section_index = symbol.definedSectionIndex(object.sections.len) orelse return false;
    return sectionDiscarded(object, section_index);
}
