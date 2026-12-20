const std = @import("std");
const elf = @import("../root.zig");

const Allocator = std.mem.Allocator;
const format = elf.format;
const Rela = format.Rela;

pub const ObjectParseOptions = struct {
    strip_debug: bool = false,
    worker_budget: usize = 1,
};

pub const ParsedRelocations = struct {
    owned_relocations: []Rela = &.{},
    owned: bool = false,
    total_count: usize = 0,
    sections: [][]const Rela = &.{},

    pub fn deinit(self: ParsedRelocations, allocator: Allocator) void {
        if (self.owned and self.owned_relocations.len != 0) allocator.free(self.owned_relocations);
        if (self.sections.len != 0) allocator.free(self.sections);
    }

    pub fn forSection(self: ParsedRelocations, section_index: usize) []const Rela {
        if (self.sections.len == 0) return &.{};
        return self.sections[section_index];
    }
};

pub const RelocationCounts = struct {
    counts: []usize = &.{},
    duplicate_targets: bool = false,

    pub fn deinit(self: *RelocationCounts, allocator: Allocator) void {
        if (self.counts.len != 0) allocator.free(self.counts);
    }
};

pub const SectionMetadata = struct {
    symtab_index: ?usize = null,
    symtab_shndx_index: ?usize = null,
    has_relocation_sections: bool = false,
    has_group_sections: bool = false,
};
