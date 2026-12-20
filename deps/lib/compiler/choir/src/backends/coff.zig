const std = @import("std");
const obj = @import("tldr_image").object;
const fixup = @import("fixup.zig");
const machine = @import("machine.zig");

const Allocator = std.mem.Allocator;
const obj_coff = obj.coff;
const obj_data = obj.data;

pub const ObjectError = obj_coff.ObjectError;

pub const TextSymbol = struct {
    name: []const u8,
    offset: u64,
    size: u64,
    binding: machine.DataSymbolBinding,
    unwind: []const u8 = &.{},
};

pub const ObjectSpec = struct {
    architecture: fixup.Architecture,
    text: []const u8,
    text_alignment: u32 = 16,
    text_symbols: []const TextSymbol = &.{},
    data_symbols: []const machine.DataSymbol = &.{},
    fixups: []const fixup.Fixup = &.{},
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

pub fn buildRelocatableObject(allocator: Allocator, spec: ObjectSpec) ObjectError![]u8 {
    return buildRelocatableObjectInto(allocator, allocator, spec);
}

pub fn buildRelocatableObjectInto(
    work_allocator: Allocator,
    out_allocator: Allocator,
    spec: ObjectSpec,
) ObjectError![]u8 {
    const text_symbols = try work_allocator.alloc(obj_coff.TextSymbol, spec.text_symbols.len);
    defer work_allocator.free(text_symbols);
    for (spec.text_symbols, text_symbols) |src, *dst| {
        dst.* = .{
            .name = src.name,
            .offset = src.offset,
            .size = src.size,
            .binding = toBinding(src.binding),
            .unwind = src.unwind,
        };
    }

    const data_symbols = try work_allocator.alloc(obj_data.DataSymbol, spec.data_symbols.len);
    defer work_allocator.free(data_symbols);
    for (spec.data_symbols, data_symbols) |src, *dst| {
        dst.* = .{
            .name = src.name,
            .bytes = src.bytes,
            .reserved_size = src.reserved_size,
            .alignment = src.alignment,
            .binding = toBinding(src.binding),
            .section = toSection(src.section),
            .relro = src.relro,
            .thread = src.thread,
        };
    }

    return obj_coff.buildRelocatableObjectInto(work_allocator, out_allocator, .{
        .architecture = spec.architecture,
        .text = spec.text,
        .text_alignment = spec.text_alignment,
        .text_symbols = text_symbols,
        .data_symbols = data_symbols,
        .fixups = spec.fixups,
    });
}
