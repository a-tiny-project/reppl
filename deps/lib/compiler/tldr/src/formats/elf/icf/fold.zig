const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const hash = @import("hash.zig");
const match = @import("match.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const GlobalSymbol = elf.layout.GlobalSymbol;
const ObjectFile = elf.parser.ObjectFile;
const SectionRef = elf.parser.SectionRef;
const isCIdentifier = elf.addressing.isCIdentifier;
const sectionNameOrEmpty = elf.parser.sectionNameOrEmpty;
const sectionBytes = elf.format.sectionBytes;
const ensureFoldedSections = elf.section_state.ensureFoldedSections;
const foldedSection = elf.section_state.foldedSection;
const sectionDiscarded = elf.section_state.sectionDiscarded;

const ClassMap = std.AutoHashMapUnmanaged(u64, std.ArrayListUnmanaged(SectionRef));
const SectionSet = std.AutoHashMapUnmanaged(SectionRef, void);

pub const FdeSignature = struct {
    cie: []const u8,
    fde_tail: []const u8,
    reloc_type: u32,
    init_offset: i64,

    pub fn eql(left: FdeSignature, right: FdeSignature) bool {
        return left.reloc_type == right.reloc_type and
            left.init_offset == right.init_offset and
            std.mem.eql(u8, left.cie, right.cie) and
            std.mem.eql(u8, left.fde_tail, right.fde_tail);
    }
};

pub const FrameMap = std.AutoHashMapUnmanaged(SectionRef, FdeSignature);

const FrameScan = struct {
    unfoldable: SectionSet = .empty,
    signatures: FrameMap = .empty,

    fn deinit(self: *FrameScan, allocator: Allocator) void {
        self.unfoldable.deinit(allocator);
        self.signatures.deinit(allocator);
    }
};

fn is64BitInitRelocation(machine: std.elf.EM, reloc_type: u32) bool {
    return switch (machine) {
        .X86_64 => reloc_type == @backingInt(std.elf.R_X86_64.@"64") or reloc_type == @backingInt(std.elf.R_X86_64.PC64),
        .AARCH64 => reloc_type == @backingInt(std.elf.R_AARCH64.ABS64) or reloc_type == @backingInt(std.elf.R_AARCH64.PREL64),
        else => false,
    };
}

fn scanFrameInfo(
    allocator: Allocator,
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
) model.Error!FrameScan {
    var scan: FrameScan = .{};
    errdefer scan.deinit(allocator);

    const CieEntry = struct {
        bytes: []const u8,
        has_reloc: bool,
    };
    var cies = std.AutoHashMapUnmanaged(u64, CieEntry).empty;
    defer cies.deinit(allocator);

    for (objects, 0..) |object, object_index| {
        for (object.sections, 0..) |section, section_index| {
            if (!elf.ehframe.isSection(object, section_index, section)) continue;
            if (sectionDiscarded(object, section_index)) continue;
            const relocations = object.relocationsForSection(section_index);
            if (relocations.len == 0) continue;
            const bytes = try sectionBytes(object.bytes, section);
            cies.clearRetainingCapacity();

            var windows = elf.ehframe.record.Cursor.init(relocations);
            var queries = windows;

            var offset: u64 = 0;
            while (try elf.ehframe.record.read(bytes, offset)) |entry| : (offset = entry.end()) {
                var window = windows.within(entry.offset, entry.end());
                switch (entry.kind) {
                    .terminator => break,
                    .cie => {
                        var has_reloc = false;
                        while (window.next()) |rel| {
                            if (!elf.relocation.isNone(rel)) {
                                has_reloc = true;
                                break;
                            }
                        }
                        const payload_start = std.math.cast(usize, entry.offset + 8) orelse return error.InvalidObject;
                        const payload_end = std.math.cast(usize, entry.end()) orelse return error.InvalidObject;
                        if (payload_start > payload_end or payload_end > bytes.len) return error.InvalidObject;
                        try cies.put(allocator, entry.offset, .{
                            .bytes = bytes[payload_start..payload_end],
                            .has_reloc = has_reloc,
                        });
                    },
                    .fde => {
                        const init_off = entry.initialLocationOffset();
                        const init_rel = queries.at(init_off) orelse continue;
                        const fn_target = try elf.ehframe.section.function(objects, object_index, init_rel, globals);
                        const fn_sec = switch (fn_target) {
                            .section => |sec| sec,
                            .discarded => continue,
                            .outside => {
                                const sym_idx = init_rel.symbolIndex();
                                if (sym_idx < object.symbols.len) {
                                    const sym = object.symbols[sym_idx];
                                    if (sym.name.len != 0) {
                                        if (globals.get(sym.name)) |global| {
                                            const target_obj = objects[global.ref.object_index];
                                            const target_sym = target_obj.symbols[global.ref.symbol_index];
                                            if (target_sym.definedSectionIndex(target_obj.sections.len)) |target_sec| {
                                                try scan.unfoldable.put(allocator, .{
                                                    .object_index = global.ref.object_index,
                                                    .section_index = target_sec,
                                                }, {});
                                            }
                                        }
                                    }
                                }
                                continue;
                            },
                        };
                        const ref = SectionRef{ .object_index = object_index, .section_index = fn_sec };
                        var extra_reloc = false;
                        while (window.next()) |rel| {
                            if (elf.relocation.isNone(rel)) continue;
                            if (rel.offset != init_off) {
                                extra_reloc = true;
                                break;
                            }
                        }
                        if (extra_reloc) {
                            try scan.unfoldable.put(allocator, ref, {});
                            continue;
                        }
                        const cie_field_offset = entry.offset + 4;
                        if (entry.id > cie_field_offset) {
                            try scan.unfoldable.put(allocator, ref, {});
                            continue;
                        }
                        const cie = cies.get(cie_field_offset - entry.id) orelse {
                            try scan.unfoldable.put(allocator, ref, {});
                            continue;
                        };
                        if (cie.has_reloc) {
                            try scan.unfoldable.put(allocator, ref, {});
                            continue;
                        }
                        const rel_type = init_rel.relocationType();
                        const init_width: u64 = if (is64BitInitRelocation(object.machine, rel_type)) 8 else 4;
                        const tail_start_u64 = init_off + init_width;
                        if (tail_start_u64 > entry.end()) {
                            try scan.unfoldable.put(allocator, ref, {});
                            continue;
                        }
                        const sym_idx = init_rel.symbolIndex();
                        if (sym_idx >= object.symbols.len) return error.UndefinedSymbol;
                        const init_sum: i128 = @as(i128, object.symbols[sym_idx].value) + init_rel.addend;
                        const init_offset = std.math.cast(i64, init_sum) orelse {
                            try scan.unfoldable.put(allocator, ref, {});
                            continue;
                        };
                        const tail_start: usize = @intCast(tail_start_u64);
                        const tail_end: usize = @intCast(entry.end());
                        const gop = try scan.signatures.getOrPut(allocator, ref);
                        if (gop.found_existing) {
                            try scan.unfoldable.put(allocator, ref, {});
                            continue;
                        }
                        gop.value_ptr.* = .{
                            .cie = cie.bytes,
                            .fde_tail = bytes[tail_start..tail_end],
                            .reloc_type = rel_type,
                            .init_offset = init_offset,
                        };
                    },
                }
            }
        }
    }
    return scan;
}

pub fn canonicalSection(objects: []const ObjectFile, ref: SectionRef) SectionRef {
    var current = ref;
    while (foldedSection(objects[current.object_index], current.section_index)) |next| {
        current = next;
    }
    return current;
}

pub fn fold(
    allocator: Allocator,
    objects: []ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
) model.Error!void {
    var classes: ClassMap = .{};
    defer {
        var values = classes.valueIterator();
        while (values.next()) |sections| sections.deinit(allocator);
        classes.deinit(allocator);
    }
    var frame_scan = try scanFrameInfo(allocator, objects, globals);
    defer frame_scan.deinit(allocator);

    for (objects) |*object| {
        _ = try ensureFoldedSections(allocator, object);
    }

    while (true) {
        var values = classes.valueIterator();
        while (values.next()) |sections| sections.clearRetainingCapacity();

        var folded_any = false;
        for (objects, 0..) |*object, object_index| {
            const folded_sections = object.folded_sections;
            for (object.sections, 0..) |_, section_index| {
                if (!sectionEligible(object.*, section_index)) continue;
                const ref = SectionRef{ .object_index = object_index, .section_index = section_index };
                if (frame_scan.unfoldable.contains(ref)) continue;

                const section_hash = try hash.section(objects, globals, &frame_scan.signatures, object_index, section_index);
                const gop = try classes.getOrPut(allocator, section_hash);
                if (!gop.found_existing) gop.value_ptr.* = .empty;

                var folded = false;
                for (gop.value_ptr.items) |candidate_ref| {
                    if (try match.sections(objects, globals, &frame_scan.signatures, object_index, section_index, candidate_ref.object_index, candidate_ref.section_index)) {
                        folded_sections[section_index] = candidate_ref;
                        folded_any = true;
                        folded = true;
                        break;
                    }
                }
                if (!folded) {
                    try gop.value_ptr.append(allocator, ref);
                }
            }
        }
        if (!folded_any) break;
    }

    for (objects) |*object| {
        for (object.folded_sections) |*slot| {
            if (slot.*) |target| slot.* = canonicalSection(objects, target);
        }
    }
}

fn sectionEligible(object: ObjectFile, section_index: usize) bool {
    if (sectionDiscarded(object, section_index)) return false;
    if (foldedSection(object, section_index) != null) return false;
    const input_section = object.sections[section_index];
    if (input_section.size == 0) return false;
    if (input_section.section_type != std.elf.SHT_PROGBITS) return false;
    if ((input_section.flags & std.elf.SHF_ALLOC) == 0) return false;
    if ((input_section.flags & std.elf.SHF_WRITE) != 0) return false;
    if ((input_section.flags & std.elf.SHF_TLS) != 0) return false;
    if ((input_section.flags & std.elf.SHF_MERGE) != 0) return false;
    const name = sectionNameOrEmpty(object, section_index);
    if (std.mem.eql(u8, name, ".init") or std.mem.eql(u8, name, ".fini")) return false;
    if (isCIdentifier(name)) return false;
    if ((input_section.flags & std.elf.SHF_EXECINSTR) != 0) return true;
    if (elf.ehframe.isSection(object, section_index, input_section)) return false;
    return std.mem.startsWith(u8, name, ".rodata.");
}
