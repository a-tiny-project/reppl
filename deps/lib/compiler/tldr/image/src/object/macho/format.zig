const std = @import("std");
const macho_format = @import("macho");
const binary = @import("../../binary.zig");
const data = @import("../data.zig");
pub const fixup = @import("../fixup.zig");

pub const header_bytes = headerBytes(4);

pub fn headerBytes(sections: usize) u32 {
    return @intCast(
        macho_format.header_bytes +
            macho_format.segment_command_bytes +
            sections * macho_format.section_bytes +
            macho_format.symtab_command_bytes,
    );
}

pub const symbol_bytes = macho_format.symbol_bytes;
pub const descriptor_bytes = 24;
pub const max_thread_alignment = 16;
pub const thread_bootstrap = "__tlv_bootstrap";
pub const thread_image_suffix = "$tlv$init";
pub const relocation_bytes = macho_format.relocation_bytes;
pub const mh_subsections_via_symbols: u32 = macho_format.mh_subsections_via_symbols;
pub const s_attr_debug: u32 = macho_format.s_attr_debug;
pub const max_alignment = data.max_data_alignment;
pub const ObjectError = std.mem.Allocator.Error || ValidationError;

pub const ValidationError = error{
    InvalidName,
    DuplicateSymbol,
    InvalidAlignment,
    InvalidTextSymbol,
    InvalidDataSymbol,
    InvalidRelocationOffset,
    OverlappingRelocations,
    UnsupportedRelocation,
    ObjectSizeOverflow,
};

pub const Section = enum(u8) {
    text,
    rodata,
    data,
    bss,
    relro,
    thread_vars,
    thread_data,
    thread_bss,

    pub fn ordinal(self: Section) u8 {
        return @backingInt(self) + 1;
    }

    pub fn ofData(section: data.DataSection) Section {
        return switch (section) {
            .rodata => .rodata,
            .data => .data,
            .bss => .bss,
        };
    }

    pub fn ofSymbol(symbol: data.DataSymbol) Section {
        if (symbol.thread) return if (symbol.section == .bss) .thread_bss else .thread_data;
        return if (symbol.relro) .relro else ofData(symbol.section);
    }

    pub fn zerofill(self: Section) bool {
        return self == .bss or self == .thread_bss;
    }

    pub fn ofFixup(section: fixup.Section) Section {
        return switch (section) {
            .text => .text,
            .rodata => .rodata,
            .data => .data,
            .relro => .relro,
            .thread => .thread_data,
        };
    }
};

pub const TextSymbol = struct {
    name: []const u8,
    offset: u64,
    size: u64,
    binding: data.DataSymbolBinding = .global,
};

pub const Relocation = struct {
    section: Section = .text,
    offset: u64,
    symbol: []const u8,
    kind: data.RelocationKind,
    addend: i64 = 0,
    width_bits: u16 = 64,
};

pub const ExtraRelocation = struct {
    offset: u64,
    symbol: []const u8,
    addend: i64 = 0,
};

pub const SectionName = struct { segment: []const u8, name: []const u8 };

pub fn parseSectionName(raw: []const u8) ObjectError!SectionName {
    const comma = std.mem.indexOfScalar(u8, raw, ',') orelse return error.InvalidName;
    const segment = raw[0..comma];
    const name = raw[comma + 1 ..];
    if (segment.len > 16 or name.len > 16 or std.mem.indexOfScalar(u8, name, ',') != null) return error.InvalidName;
    try validateName(segment);
    try validateName(name);
    return .{ .segment = segment, .name = name };
}

pub const ExtraSection = struct {
    symbols: []const TextSymbol = &.{},
    name: []const u8,
    segment: []const u8 = "__DWARF",
    flags: u32 = s_attr_debug,
    alignment: usize = 1,
    bytes: []const u8,
    relocations: []const ExtraRelocation = &.{},
};

pub const RelocatableObject = struct {
    architecture: fixup.Architecture = .aarch64,
    subsections_via_symbols: bool = false,
    fixups: []const fixup.Fixup = &.{},
    text: []const u8,
    text_alignment: usize = 16,
    text_symbols: []const TextSymbol = &.{},
    data_symbols: []const data.DataSymbol = &.{},
    relocations: []const Relocation = &.{},
    extra_sections: []const ExtraSection = &.{},
};

pub fn add(left: u64, right: u64) ObjectError!u64 {
    return std.math.add(u64, left, right) catch error.ObjectSizeOverflow;
}

pub fn multiply(left: u64, right: u64) ObjectError!u64 {
    return std.math.mul(u64, left, right) catch error.ObjectSizeOverflow;
}

pub fn alignForward(value: u64, alignment: u64) ObjectError!u64 {
    return binary.alignForward(u64, value, alignment) orelse error.ObjectSizeOverflow;
}

pub fn validateAlignment(alignment: usize) ObjectError!void {
    if (alignment == 0 or alignment > max_alignment or !std.math.isPowerOfTwo(alignment)) {
        return error.InvalidAlignment;
    }
}

pub fn validateName(bytes: []const u8) ObjectError!void {
    if (bytes.len == 0 or std.mem.indexOfScalar(u8, bytes, 0) != null) return error.InvalidName;
}

pub fn put(comptime T: type, out: []u8, offset: usize, value: T) void {
    std.mem.writeInt(T, out[offset..][0..@sizeOf(T)], value, .little);
}
