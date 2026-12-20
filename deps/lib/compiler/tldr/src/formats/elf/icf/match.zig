const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const fold = @import("fold.zig");

const model = root.model;
const GlobalSymbol = elf.layout.GlobalSymbol;
const ObjectFile = elf.parser.ObjectFile;
const Rela = elf.format.Rela;
const SectionRef = elf.parser.SectionRef;
const sectionBytes = elf.format.sectionBytes;

pub const Target = union(enum) {
    section: struct {
        ref: SectionRef,
        offset: u64,
    },
    named: struct {
        name: []const u8,
        kind: u8,
        is_undefined: bool,
        is_common: bool,
        is_absolute: bool,
        value: u64,
    },
    unmatchable,
};

pub fn resolveTarget(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    object_index: usize,
    symbol_index: usize,
) Target {
    const object = objects[object_index];
    const symbol = object.symbols[symbol_index];
    if (symbol.binding() == std.elf.STB_LOCAL) {
        if (symbol.kind() == std.elf.STT_GNU_IFUNC) return .unmatchable;
        const section_index = symbol.definedSectionIndex(object.sections.len) orelse return .unmatchable;
        const canonical = fold.canonicalSection(objects, .{
            .object_index = object_index,
            .section_index = section_index,
        });
        return .{ .section = .{ .ref = canonical, .offset = symbol.value } };
    }
    if (symbol.name.len == 0) return .unmatchable;
    if (globals.get(symbol.name)) |global| {
        const target_object = objects[global.ref.object_index];
        const target_symbol = target_object.symbols[global.ref.symbol_index];
        if (target_symbol.kind() != std.elf.STT_GNU_IFUNC) {
            if (target_symbol.definedSectionIndex(target_object.sections.len)) |target_section| {
                const canonical = fold.canonicalSection(objects, .{
                    .object_index = global.ref.object_index,
                    .section_index = target_section,
                });
                return .{ .section = .{ .ref = canonical, .offset = target_symbol.value } };
            }
        }
        return .{ .named = .{
            .name = symbol.name,
            .kind = target_symbol.kind(),
            .is_undefined = target_symbol.isUndefined(),
            .is_common = target_symbol.isCommon(),
            .is_absolute = target_symbol.isAbsolute(),
            .value = if (target_symbol.isAbsolute()) target_symbol.value else 0,
        } };
    }
    return .{ .named = .{
        .name = symbol.name,
        .kind = symbol.kind(),
        .is_undefined = symbol.isUndefined(),
        .is_common = symbol.isCommon(),
        .is_absolute = symbol.isAbsolute(),
        .value = if (symbol.isAbsolute()) symbol.value else 0,
    } };
}

pub fn sections(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    frames: *const fold.FrameMap,
    left_object_index: usize,
    left_index: usize,
    right_object_index: usize,
    right_index: usize,
) model.Error!bool {
    const left_object = objects[left_object_index];
    const right_object = objects[right_object_index];
    const left = left_object.sections[left_index];
    const right = right_object.sections[right_index];
    if (left.section_type != right.section_type) return false;
    if (left.flags != right.flags) return false;
    if (@max(left.alignment, 1) != @max(right.alignment, 1)) return false;
    if (left.size != right.size) return false;

    const left_fde = frames.get(.{ .object_index = left_object_index, .section_index = left_index });
    const right_fde = frames.get(.{ .object_index = right_object_index, .section_index = right_index });
    if (left_fde) |lf| {
        const rf = right_fde orelse return false;
        if (!lf.eql(rf)) return false;
    } else if (right_fde != null) {
        return false;
    }

    const left_bytes = try sectionBytes(left_object.bytes, left);
    const right_bytes = try sectionBytes(right_object.bytes, right);
    if (!std.mem.eql(u8, left_bytes, right_bytes)) return false;

    return relocations(
        objects,
        globals,
        left_object_index,
        left_object.relocationsForSection(left_index),
        right_object_index,
        right_object.relocationsForSection(right_index),
    );
}

fn relocations(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    left_object_index: usize,
    left_relocations: []const Rela,
    right_object_index: usize,
    right_relocations: []const Rela,
) model.Error!bool {
    const left_object = objects[left_object_index];
    const right_object = objects[right_object_index];
    var left_index: usize = 0;
    var right_index: usize = 0;
    while (true) {
        const left = nextRelocation(left_relocations, &left_index);
        const right = nextRelocation(right_relocations, &right_index);
        if (left == null or right == null) return left == null and right == null;
        const left_relocation = left.?;
        const right_relocation = right.?;

        if (left_relocation.offset != right_relocation.offset) return false;
        if (left_relocation.relocationType() != right_relocation.relocationType()) return false;
        if (left_relocation.addend != right_relocation.addend) return false;
        if (left_relocation.symbolIndex() >= left_object.symbols.len) return error.UndefinedSymbol;
        if (right_relocation.symbolIndex() >= right_object.symbols.len) return error.UndefinedSymbol;
        if (!targetsEqual(
            resolveTarget(objects, globals, left_object_index, @intCast(left_relocation.symbolIndex())),
            resolveTarget(objects, globals, right_object_index, @intCast(right_relocation.symbolIndex())),
        )) return false;
    }
}

fn nextRelocation(relocations_input: []const Rela, index: *usize) ?Rela {
    while (index.* < relocations_input.len) {
        const entry = relocations_input[index.*];
        index.* += 1;
        if (!elf.relocation.isNone(entry)) return entry;
    }
    return null;
}

fn targetsEqual(left: Target, right: Target) bool {
    return switch (left) {
        .section => |l| switch (right) {
            .section => |r| l.ref.object_index == r.ref.object_index and
                l.ref.section_index == r.ref.section_index and
                l.offset == r.offset,
            else => false,
        },
        .named => |l| switch (right) {
            .named => |r| l.kind == r.kind and
                l.is_undefined == r.is_undefined and
                l.is_common == r.is_common and
                l.is_absolute == r.is_absolute and
                l.value == r.value and
                std.mem.eql(u8, l.name, r.name),
            else => false,
        },
        .unmatchable => false,
    };
}
