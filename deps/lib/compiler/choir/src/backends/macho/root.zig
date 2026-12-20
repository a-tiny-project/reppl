const std = @import("std");
const choir_load = @import("choir_load");
const obj = @import("tldr_image").object;
const backends = @import("../root.zig");
const machine = backends.machine_code;
const fixup = @import("../fixup.zig");

const Allocator = std.mem.Allocator;
const obj_macho = obj.macho;
const obj_data = obj.data;

pub const format = obj_macho.format;
pub const ByteCounts = obj_macho.ByteCounts;
pub const Section = obj_macho.Section;
pub const ExtraRelocation = obj_macho.ExtraRelocation;
pub const ExtraSection = obj_macho.ExtraSection;
pub const ObjectError = obj_macho.ObjectError;

pub const TextSymbol = struct {
    name: []const u8,
    offset: u64,
    size: u64,
    binding: machine.DataSymbolBinding = .global,
};

pub const Relocation = struct {
    section: Section = .text,
    offset: u64,
    symbol: []const u8,
    kind: choir_load.artifact.RelocationKind,
    addend: i64 = 0,
    width_bits: u16 = 64,
};

pub const RelocatableObject = struct {
    architecture: fixup.Architecture = .aarch64,
    subsections_via_symbols: bool = false,
    fixups: []const fixup.Fixup = &.{},
    text: []const u8,
    text_alignment: usize = 16,
    text_symbols: []const TextSymbol = &.{},
    data_symbols: []const machine.DataSymbol = &.{},
    relocations: []const Relocation = &.{},
    extra_sections: []const ExtraSection = &.{},
};

const Convert = struct {
    fn binding(value: machine.DataSymbolBinding) obj_data.DataSymbolBinding {
        return switch (value) {
            .local => .local,
            .global => .global,
        };
    }

    fn section(value: machine.DataSection) obj_data.DataSection {
        return switch (value) {
            .rodata => .rodata,
            .data => .data,
            .bss => .bss,
        };
    }

    fn relocationKind(kind: choir_load.artifact.RelocationKind) obj_data.RelocationKind {
        return switch (kind) {
            .unknown => .unknown,
            .call => .call,
            .absolute => .absolute,
            .relative => .relative,
            .got => .got,
            .plt => .plt,
        };
    }
};

pub const Layout = struct {
    inner: obj_macho.Layout,
    text_symbols: []obj_macho.TextSymbol = &.{},
    data_symbols: []obj_data.DataSymbol = &.{},
    relocations: []obj_macho.Relocation = &.{},

    pub fn init(allocator: Allocator, input: RelocatableObject) ObjectError!Layout {
        const text_symbols: []obj_macho.TextSymbol = if (input.text_symbols.len == 0)
            &.{}
        else
            try allocator.alloc(obj_macho.TextSymbol, input.text_symbols.len);
        errdefer if (text_symbols.len != 0) allocator.free(text_symbols);
        for (input.text_symbols, text_symbols) |src, *dst| {
            dst.* = .{
                .name = src.name,
                .offset = src.offset,
                .size = src.size,
                .binding = Convert.binding(src.binding),
            };
        }

        const data_symbols: []obj_data.DataSymbol = if (input.data_symbols.len == 0)
            &.{}
        else
            try allocator.alloc(obj_data.DataSymbol, input.data_symbols.len);
        errdefer if (data_symbols.len != 0) allocator.free(data_symbols);
        for (input.data_symbols, data_symbols) |src, *dst| {
            dst.* = .{
                .name = src.name,
                .bytes = src.bytes,
                .reserved_size = src.reserved_size,
                .alignment = src.alignment,
                .binding = Convert.binding(src.binding),
                .section = Convert.section(src.section),
                .relro = src.relro,
                .thread = src.thread,
            };
        }

        const relocations: []obj_macho.Relocation = if (input.relocations.len == 0)
            &.{}
        else
            try allocator.alloc(obj_macho.Relocation, input.relocations.len);
        errdefer if (relocations.len != 0) allocator.free(relocations);
        for (input.relocations, relocations) |src, *dst| {
            dst.* = .{
                .section = src.section,
                .offset = src.offset,
                .symbol = src.symbol,
                .kind = Convert.relocationKind(src.kind),
                .addend = src.addend,
                .width_bits = src.width_bits,
            };
        }

        const inner = try obj_macho.Layout.init(allocator, .{
            .architecture = input.architecture,
            .subsections_via_symbols = input.subsections_via_symbols,
            .fixups = input.fixups,
            .text = input.text,
            .text_alignment = input.text_alignment,
            .text_symbols = text_symbols,
            .data_symbols = data_symbols,
            .relocations = relocations,
            .extra_sections = input.extra_sections,
        });
        return .{
            .inner = inner,
            .text_symbols = text_symbols,
            .data_symbols = data_symbols,
            .relocations = relocations,
        };
    }

    pub fn deinit(self: *Layout, allocator: Allocator) void {
        self.inner.deinit(allocator);
        if (self.text_symbols.len != 0) allocator.free(self.text_symbols);
        if (self.data_symbols.len != 0) allocator.free(self.data_symbols);
        if (self.relocations.len != 0) allocator.free(self.relocations);
        self.* = undefined;
    }

    pub fn byteCounts(self: *const Layout) ByteCounts {
        return self.inner.byteCounts();
    }

    pub fn requiredBytes(self: *const Layout) usize {
        return self.inner.requiredBytes();
    }

    pub fn write(self: *const Layout, buffer: []u8) @TypeOf(self.inner.write(buffer)) {
        return self.inner.write(buffer);
    }
};

pub fn buildRelocatableObject(
    allocator: Allocator,
    input: RelocatableObject,
) ObjectError![]u8 {
    var layout = try Layout.init(allocator, input);
    defer layout.deinit(allocator);
    const output = try allocator.alloc(u8, layout.requiredBytes());
    errdefer allocator.free(output);
    switch (layout.write(output)) {
        .written => {},
        .short_buffer => unreachable,
    }
    return output;
}
