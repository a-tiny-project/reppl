const std = @import("std");
const elf = @import("../root.zig");

const OutputSectionKind = elf.output_section.OutputSectionKind;

pub const OutputSection = struct {
    kind: ?OutputSectionKind = null,
    custom_name: []const u8 = "",
    custom_flags: u64 = 0,
    custom_section_type: u32 = std.elf.SHT_PROGBITS,
    file_size: u64 = 0,
    memory_size: u64 = 0,
    alignment: u64 = 1,
    file_offset: u64 = 0,
    address: u64 = 0,
    reserved_size: u64 = 0,
    section_index: u16 = 0,
    fixed_size: bool = false,

    pub fn initFixed(kind: OutputSectionKind, alignment: u64) OutputSection {
        return .{ .kind = kind, .alignment = alignment };
    }

    pub fn initCustom(section_name: []const u8, section_flags: u64, section_type: u32) OutputSection {
        return .{
            .kind = null,
            .custom_name = section_name,
            .custom_flags = section_flags,
            .custom_section_type = section_type,
            .alignment = 1,
        };
    }

    pub fn initSyntheticPad(section_name: []const u8, pad_bytes: u64, alignment: u64) OutputSection {
        return .{
            .kind = null,
            .custom_name = section_name,
            .custom_flags = std.elf.SHF_ALLOC,
            .custom_section_type = std.elf.SHT_PROGBITS,
            .file_size = pad_bytes,
            .memory_size = pad_bytes,
            .alignment = @max(alignment, 1),
            .fixed_size = true,
        };
    }

    pub fn name(self: OutputSection) []const u8 {
        if (self.kind) |k| return k.name();
        return self.custom_name;
    }

    pub fn flags(self: OutputSection) u64 {
        if (self.kind) |k| return k.flags();
        return self.custom_flags;
    }

    pub fn sectionType(self: OutputSection) u32 {
        if (self.kind) |k| return k.sectionType();
        return self.custom_section_type;
    }

    pub fn programFlags(self: OutputSection) u32 {
        if (self.kind) |k| return k.programFlags();
        if (!self.isAllocated()) return 0;
        var pflags: u32 = std.elf.PF_R;
        if ((self.custom_flags & std.elf.SHF_WRITE) != 0) pflags |= std.elf.PF_W;
        if ((self.custom_flags & std.elf.SHF_EXECINSTR) != 0) pflags |= std.elf.PF_X;
        return pflags;
    }

    pub fn isAllocated(self: OutputSection) bool {
        return (self.flags() & std.elf.SHF_ALLOC) != 0;
    }

    pub fn isNoBits(self: OutputSection) bool {
        return self.sectionType() == std.elf.SHT_NOBITS;
    }

    pub fn isTls(self: OutputSection) bool {
        return (self.flags() & std.elf.SHF_TLS) != 0;
    }

    pub fn isDynamicMetadata(self: OutputSection) bool {
        if (self.kind) |k| return k.isDynamicMetadata();
        return false;
    }

    pub fn entrySize(self: OutputSection) u64 {
        if (self.kind) |k| return k.entrySize();
        return 0;
    }

    pub fn reservesAfterContributions(self: OutputSection) bool {
        if (self.kind) |k| return k.reservesAfterContributions();
        return false;
    }

    pub fn logicalSize(self: OutputSection) u64 {
        if (self.isAllocated()) return self.memory_size;
        return self.file_size;
    }

    pub fn fileLoadSize(self: OutputSection) u64 {
        if (self.isNoBits()) return 0;
        return self.reserved_size;
    }
};

pub fn fixedSectionIndex(output_sections: []const OutputSection, kind: OutputSectionKind) usize {
    const direct = @backingInt(kind);
    if (direct < output_sections.len and output_sections[direct].kind == kind) return direct;
    for (output_sections, 0..) |section, index| {
        if (section.kind == kind) return index;
    }
    unreachable;
}

pub fn fixedSection(output_sections: []OutputSection, kind: OutputSectionKind) *OutputSection {
    return &output_sections[fixedSectionIndex(output_sections, kind)];
}

pub fn fixedSectionConst(output_sections: []const OutputSection, kind: OutputSectionKind) OutputSection {
    return output_sections[fixedSectionIndex(output_sections, kind)];
}

pub const SectionContribution = struct {
    output_index_plus_one: u32 = 0,
    offset: u64 = 0,
    size: u64 = 0,
    reserved_size: u64 = 0,
    alignment: u64 = 0,
    in_run: bool = false,

    pub fn init(output_index: usize, offset: u64, size: u64, reserved_size: u64, alignment: u64) SectionContribution {
        std.debug.assert(output_index < std.math.maxInt(u32));
        return .{
            .output_index_plus_one = @intCast(output_index + 1),
            .offset = offset,
            .size = size,
            .reserved_size = reserved_size,
            .alignment = alignment,
        };
    }

    pub inline fn isPresent(self: SectionContribution) bool {
        return self.output_index_plus_one != 0;
    }

    pub inline fn outputIndex(self: SectionContribution) usize {
        std.debug.assert(self.isPresent());
        return @as(usize, self.output_index_plus_one) - 1;
    }
};

pub inline fn contributionAt(contributions: []const SectionContribution, index: usize) ?*const SectionContribution {
    if (index >= contributions.len) return null;
    const contribution = &contributions[index];
    if (!contribution.isPresent()) return null;
    return contribution;
}
