const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const fold = @import("fold.zig");
const match = @import("match.zig");

const model = root.model;
const GlobalSymbol = elf.layout.GlobalSymbol;
const ObjectFile = elf.parser.ObjectFile;
const hashU64 = elf.format.hashU64;
const sectionBytes = elf.format.sectionBytes;

pub fn section(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    frames: *const fold.FrameMap,
    object_index: usize,
    section_index: usize,
) model.Error!u64 {
    const object = objects[object_index];
    const input_section = object.sections[section_index];
    var value: u64 = 0x9ae16a3b2f90404f;
    value = hashU64(value, input_section.section_type);
    value = hashU64(value, input_section.flags);
    value = hashU64(value, @max(input_section.alignment, 1));
    value = hashU64(value, input_section.size);
    if (frames.get(.{ .object_index = object_index, .section_index = section_index })) |fde| {
        value = hashU64(value, 1);
        value = hashU64(value, fde.reloc_type);
        value = hashU64(value, @bitCast(fde.init_offset));
        value = std.hash.Wyhash.hash(value, fde.cie);
        value = std.hash.Wyhash.hash(value, fde.fde_tail);
    } else {
        value = hashU64(value, 0);
    }
    value = std.hash.Wyhash.hash(value, try sectionBytes(object.bytes, input_section));
    for (object.relocationsForSection(section_index)) |entry| {
        if (elf.relocation.isNone(entry)) continue;
        value = hashU64(value, entry.offset);
        value = hashU64(value, entry.relocationType());
        value = hashU64(value, @as(u64, @bitCast(entry.addend)));
        if (entry.symbolIndex() >= object.symbols.len) return error.UndefinedSymbol;
        value = relocationTarget(value, match.resolveTarget(objects, globals, object_index, @intCast(entry.symbolIndex())));
    }
    return value;
}

fn relocationTarget(seed: u64, target: match.Target) u64 {
    var value = seed;
    switch (target) {
        .section => |resolved| {
            value = hashU64(value, 1);
            value = hashU64(value, resolved.ref.object_index);
            value = hashU64(value, resolved.ref.section_index);
            return hashU64(value, resolved.offset);
        },
        .named => |resolved| {
            value = hashU64(value, 2);
            value = hashU64(value, resolved.kind);
            value = hashU64(value, @intFromBool(resolved.is_undefined));
            value = hashU64(value, @intFromBool(resolved.is_common));
            value = hashU64(value, @intFromBool(resolved.is_absolute));
            value = hashU64(value, resolved.value);
            return std.hash.Wyhash.hash(value, resolved.name);
        },
        .unmatchable => return hashU64(value, 3),
    }
}
