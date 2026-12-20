const std = @import("std");
const obj = @import("tldr_image").object;
const artifact = @import("choir_load").artifact;
const machine = @import("machine.zig");
const fixup = @import("fixup.zig");

const Allocator = std.mem.Allocator;
const obj_elf = obj.elf;
const obj_data = obj.data;

pub const ObjectError = obj_elf.ObjectError;
pub const ExtraRelocation = obj_elf.ExtraRelocation;
pub const ExtraSection = obj_elf.ExtraSection;

pub const Relocation = struct {
    section: []const u8 = ".text",
    offset: u64,
    symbol: []const u8,
    kind: artifact.RelocationKind,
    addend: i64 = 0,
    width_bits: u16 = 64,
};

pub const TextSymbol = struct {
    name: []const u8,
    offset: u64,
    size: u64,
    binding: machine.DataSymbolBinding = .global,
};

pub const TextSection = struct {
    name: []const u8,
    bytes: []const u8,
    symbol_size: ?u64 = null,
    alignment: usize = 16,
    binding: machine.DataSymbolBinding = .global,
    fixups: []const fixup.Fixup = &.{},
};

pub const RelocatableObject = struct {
    architecture: artifact.Architecture = .x86_64,
    entry_symbol: []const u8,
    text: []const u8,
    text_alignment: usize = 16,
    text_symbols: []const TextSymbol = &.{},
    text_sections: []const TextSection = &.{},
    data_symbols: []const machine.DataSymbol = &.{},
    relocations: []const Relocation = &.{},
    fixups: []const fixup.Fixup = &.{},
    extra_sections: []const ExtraSection = &.{},
    executable_stack: bool = false,
    sort_undef_symbols: bool = false,
    data_sections: bool = false,
};

pub const X86_64MachineCodeObject = struct {
    entry_symbol: []const u8,
    code: []const u8,
    text_symbols: []const TextSymbol = &.{},
    relocations: []const machine.CallRelocation = &.{},
    data_relocations: []const machine.DataRelocation = &.{},
    data_symbols: []const machine.DataSymbol = &.{},
    executable_stack: bool = false,
};

fn toBinding(binding: machine.DataSymbolBinding) obj_data.DataSymbolBinding {
    return switch (binding) {
        .local => .local,
        .global => .global,
    };
}

fn toSection(section: machine.DataSection) obj_data.DataSection {
    return switch (section) {
        .rodata => .rodata,
        .data => .data,
        .bss => .bss,
    };
}

fn toArch(architecture: artifact.Architecture) obj_data.Architecture {
    return switch (architecture) {
        .unknown => .unknown,
        .x86_64 => .x86_64,
        .aarch64 => .aarch64,
        .wasm => .wasm,
        .riscv64 => .riscv64,
    };
}

fn toRelocKind(kind: artifact.RelocationKind) obj_data.RelocationKind {
    return switch (kind) {
        .unknown => .unknown,
        .call => .call,
        .absolute => .absolute,
        .relative => .relative,
        .got => .got,
        .plt => .plt,
    };
}

fn toDataSymbol(sym: machine.DataSymbol) obj_data.DataSymbol {
    return .{
        .name = sym.name,
        .bytes = sym.bytes,
        .reserved_size = sym.reserved_size,
        .alignment = sym.alignment,
        .binding = toBinding(sym.binding),
        .section = toSection(sym.section),
        .relro = sym.relro,
        .thread = sym.thread,
    };
}

pub fn buildX86_64MachineCodeObject(
    allocator: Allocator,
    input: X86_64MachineCodeObject,
) ObjectError![]u8 {
    const object_relocations = try allocator.alloc(Relocation, input.relocations.len + input.data_relocations.len);
    defer allocator.free(object_relocations);

    for (input.relocations, 0..) |relocation, index| {
        object_relocations[index] = .{
            .offset = relocation.offset,
            .symbol = relocation.target,
            .kind = .call,
            .width_bits = relocation.width_bits,
        };
    }
    for (input.data_relocations, 0..) |relocation, index| {
        object_relocations[input.relocations.len + index] = .{
            .offset = relocation.offset,
            .symbol = relocation.target,
            .kind = .absolute,
            .addend = relocation.addend,
            .width_bits = relocation.width_bits,
        };
    }

    return buildRelocatableObject(allocator, .{
        .architecture = .x86_64,
        .entry_symbol = input.entry_symbol,
        .text = input.code,
        .text_symbols = input.text_symbols,
        .data_symbols = input.data_symbols,
        .relocations = object_relocations,
        .executable_stack = input.executable_stack,
    });
}

pub fn buildRelocatableObject(
    allocator: Allocator,
    input: RelocatableObject,
) ObjectError![]u8 {
    return buildRelocatableObjectInto(allocator, allocator, input);
}

pub fn buildRelocatableObjectInto(
    allocator: Allocator,
    out_allocator: Allocator,
    input: RelocatableObject,
) ObjectError![]u8 {
    const text_symbols = try allocator.alloc(obj_elf.TextSymbol, input.text_symbols.len);
    defer allocator.free(text_symbols);
    for (input.text_symbols, text_symbols) |src, *dst| {
        dst.* = .{
            .name = src.name,
            .offset = src.offset,
            .size = src.size,
            .binding = toBinding(src.binding),
        };
    }

    const text_sections = try allocator.alloc(obj_elf.TextSection, input.text_sections.len);
    defer allocator.free(text_sections);
    for (input.text_sections, text_sections) |src, *dst| {
        dst.* = .{
            .name = src.name,
            .bytes = src.bytes,
            .symbol_size = src.symbol_size,
            .alignment = src.alignment,
            .binding = toBinding(src.binding),
            .fixups = src.fixups,
        };
    }

    const data_symbols = try allocator.alloc(obj_data.DataSymbol, input.data_symbols.len);
    defer allocator.free(data_symbols);
    for (input.data_symbols, data_symbols) |src, *dst| dst.* = toDataSymbol(src);

    const relocations = try allocator.alloc(obj_elf.Relocation, input.relocations.len);
    defer allocator.free(relocations);
    for (input.relocations, relocations) |src, *dst| {
        dst.* = .{
            .section = src.section,
            .offset = src.offset,
            .symbol = src.symbol,
            .kind = toRelocKind(src.kind),
            .addend = src.addend,
            .width_bits = src.width_bits,
        };
    }

    return obj_elf.buildRelocatableObjectInto(allocator, out_allocator, .{
        .architecture = toArch(input.architecture),
        .entry_symbol = input.entry_symbol,
        .text = input.text,
        .text_alignment = input.text_alignment,
        .text_symbols = text_symbols,
        .text_sections = text_sections,
        .data_symbols = data_symbols,
        .relocations = relocations,
        .fixups = input.fixups,
        .extra_sections = input.extra_sections,
        .executable_stack = input.executable_stack,
        .sort_undef_symbols = input.sort_undef_symbols,
        .data_sections = input.data_sections,
    });
}
