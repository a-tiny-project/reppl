const std = @import("std");
const root = @import("../../../root.zig");
const addressing = @import("../address/root.zig");
const ehframe = @import("../ehframe/root.zig");
const format = @import("../format.zig");
const layout = @import("../layout/root.zig");
const parser = @import("../parser.zig");
const output_section = @import("../section.zig");

const model = root.model;
const ObjectFile = parser.ObjectFile;
const OutputSectionKind = output_section.OutputSectionKind;
const runs = layout.runs;
const SectionHeader = format.SectionHeader;
const Symbol = format.Symbol;
const Rela = format.Rela;
const sectionName = parser.sectionName;

pub const SectionBucketTag = enum(u8) {
    normal,
    metadata,
    stripped_debug,
    patchable,
    debug,
    eh_frame,

    pub fn relocationsRelaxable(self: SectionBucketTag) bool {
        return switch (self) {
            .patchable, .debug, .eh_frame, .stripped_debug => true,
            .normal, .metadata => false,
        };
    }
};

pub fn isBucketMode(options: model.LinkOptions) bool {
    return options.incremental_mode != .off and options.incremental_reserve_strategy == .bucket;
}

pub fn hashCoveredPayloadSection(section: SectionHeader, name: []const u8) bool {
    if (section.section_type == std.elf.SHT_NOBITS) return false;
    return !directPayloadSection(section, name);
}

pub fn directPayloadSection(section: SectionHeader, name: []const u8) bool {
    return patchablePayloadSection(section, name) or stableRelocatedPayloadSection(section, name);
}

pub fn filelessPayloadSection(section: SectionHeader) bool {
    if ((section.flags & std.elf.SHF_ALLOC) == 0) return false;
    if ((section.flags & std.elf.SHF_MERGE) != 0) return false;
    return section.section_type == std.elf.SHT_NOBITS;
}

pub fn patchablePayloadSection(section: SectionHeader, name: []const u8) bool {
    if ((section.flags & std.elf.SHF_ALLOC) == 0) {
        if ((section.flags & std.elf.SHF_MERGE) != 0) return false;
        if ((section.flags & std.elf.SHF_COMPRESSED) != 0) return false;
        if (section.section_type != std.elf.SHT_PROGBITS) return false;
        return output_section.debugOutputIndexForName(name) != null;
    }
    if ((section.flags & std.elf.SHF_MERGE) != 0) return false;
    if (section.section_type != std.elf.SHT_PROGBITS) return false;
    if (std.mem.eql(u8, name, ".eh_frame")) return false;
    return true;
}

pub fn stableRelocatedPayloadSection(section: SectionHeader, name: []const u8) bool {
    if ((section.flags & std.elf.SHF_ALLOC) == 0) return false;
    if ((section.flags & std.elf.SHF_MERGE) != 0) return false;
    return section.section_type == std.elf.SHT_X86_64_UNWIND or std.mem.eql(u8, name, ".eh_frame");
}

pub fn isBucketPatchableSection(
    object: ObjectFile,
    section_index: usize,
    section: SectionHeader,
    name: []const u8,
) bool {
    if (section.size == 0) return false;
    if ((section.flags & std.elf.SHF_ALLOC) == 0) return false;
    if ((section.flags & std.elf.SHF_MERGE) != 0) return false;
    if (section.section_type != std.elf.SHT_PROGBITS and section.section_type != std.elf.SHT_NOBITS) return false;
    if (ehframe.isSection(object, section_index, section)) return false;
    if (addressing.isCIdentifier(name)) return false;
    const output_index = output_section.indexForAllocatedNamed(section, name, false);
    const kind: OutputSectionKind = @fromBackingInt(@intCast(output_index));
    if (!kind.reservesAfterContributions()) return false;
    return !runs.grouped(kind, name);
}

pub fn isBucketDebugSection(section: SectionHeader, name: []const u8, options: model.LinkOptions) bool {
    if (options.strip_debug) return false;
    if (section.size == 0) return false;
    if ((section.flags & std.elf.SHF_ALLOC) != 0) return false;
    if ((section.flags & std.elf.SHF_MERGE) != 0) return false;
    if ((section.flags & std.elf.SHF_COMPRESSED) != 0) return false;
    if (section.section_type != std.elf.SHT_PROGBITS) return false;
    return output_section.debugOutputIndexForName(name) != null;
}

pub fn isStrippedDebugSection(object: ObjectFile, section_index: usize, options: model.LinkOptions) bool {
    if (!options.strip_debug) return false;
    if (section_index >= object.sections.len) return false;
    const section = object.sections[section_index];
    if ((section.flags & std.elf.SHF_ALLOC) != 0) return false;
    if (section.section_type != std.elf.SHT_PROGBITS) return false;
    return output_section.debugOutputIndexForName(parser.sectionNameOrEmpty(object, section_index)) != null;
}

pub fn isBucketEhFrameSection(
    object: ObjectFile,
    section_index: usize,
    section: SectionHeader,
    options: model.LinkOptions,
) bool {
    if (options.gc_sections) return false;
    if (section.size == 0) return false;
    if (object.relocationsForSection(section_index).len == 0) return false;
    return ehframe.isSection(object, section_index, section);
}

pub fn relocationsRelaxableForSection(
    object: ObjectFile,
    section_index: usize,
    options: model.LinkOptions,
) model.Error!bool {
    if (!isBucketMode(options)) return false;
    if (section_index >= object.sections.len) return false;
    const section = object.sections[section_index];
    const name = try sectionName(object, section_index);
    return isBucketPatchableSection(object, section_index, section, name) or
        isBucketDebugSection(section, name, options) or
        isBucketEhFrameSection(object, section_index, section, options) or
        isStrippedDebugSection(object, section_index, options);
}

pub fn symbolSizeRelaxable(object: ObjectFile, symbol: Symbol) bool {
    const section_index = symbol.definedSectionIndex(object.sections.len) orelse return false;
    const section = object.sections[section_index];
    const name = parser.sectionNameOrEmpty(object, section_index);
    return isBucketPatchableSection(object, section_index, section, name);
}

pub fn sectionHasSizeRelocation(machine: std.elf.EM, relocations: []const Rela) bool {
    if (machine != .X86_64) return false;
    for (relocations) |entry| {
        const rel_type = entry.relocationType();
        if (rel_type == @backingInt(std.elf.R_X86_64.SIZE32) or rel_type == @backingInt(std.elf.R_X86_64.SIZE64)) {
            return true;
        }
    }
    return false;
}

pub fn isMetadataOnlySection(
    object: ObjectFile,
    section_index: usize,
    section: SectionHeader,
    options: model.LinkOptions,
) model.Error!bool {
    if ((section.flags & std.elf.SHF_ALLOC) != 0) return false;
    if ((section_index == 0 and section.section_type == std.elf.SHT_NULL) or
        section.section_type == std.elf.SHT_SYMTAB or
        section.section_type == std.elf.SHT_STRTAB or
        section.section_type == std.elf.SHT_SYMTAB_SHNDX)
    {
        return true;
    }
    if ((section.section_type == std.elf.SHT_RELA or section.section_type == std.elf.SHT_REL) and
        try relocationsRelaxableForSection(object, section.info, options))
    {
        return true;
    }
    return false;
}

pub fn classifyBucketSections(
    tags: []SectionBucketTag,
    object: ObjectFile,
    options: model.LinkOptions,
) model.Error!void {
    for (object.sections, 0..) |section, section_index| {
        if ((section.flags & std.elf.SHF_ALLOC) == 0 and
            ((section_index == 0 and section.section_type == std.elf.SHT_NULL) or
                section.section_type == std.elf.SHT_SYMTAB or
                section.section_type == std.elf.SHT_STRTAB or
                section.section_type == std.elf.SHT_SYMTAB_SHNDX))
        {
            tags[section_index] = .metadata;
            continue;
        }
        if ((section.flags & std.elf.SHF_ALLOC) == 0 and
            (section.section_type == std.elf.SHT_RELA or section.section_type == std.elf.SHT_REL))
        {
            tags[section_index] = .normal;
            continue;
        }
        if (isStrippedDebugSection(object, section_index, options)) {
            tags[section_index] = .stripped_debug;
            continue;
        }
        const name = try sectionName(object, section_index);
        if (isBucketPatchableSection(object, section_index, section, name)) {
            tags[section_index] = .patchable;
            continue;
        }
        if (isBucketDebugSection(section, name, options)) {
            tags[section_index] = .debug;
            continue;
        }
        if (isBucketEhFrameSection(object, section_index, section, options)) {
            tags[section_index] = .eh_frame;
            continue;
        }
        tags[section_index] = .normal;
    }
    for (object.sections, 0..) |section, section_index| {
        if ((section.flags & std.elf.SHF_ALLOC) != 0) continue;
        if (section.section_type != std.elf.SHT_RELA and section.section_type != std.elf.SHT_REL) continue;
        if (section.info < tags.len and tags[section.info].relocationsRelaxable()) {
            tags[section_index] = .metadata;
        }
    }
}
