const std = @import("std");
const root = @import("../../root.zig");
const addressing = @import("address/root.zig");
const format = @import("format.zig");
const layout = @import("layout/root.zig");
const parser = @import("parser.zig");
const relocation = @import("relocation/root.zig");
const sections = @import("sections.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const ObjectFile = parser.ObjectFile;
const GlobalSymbol = layout.GlobalSymbol;
const GotEntry = layout.GotEntry;
const GotLayout = layout.GotLayout;
const ObjectLayout = layout.ObjectLayout;
const OutputSection = layout.OutputSection;
const SymbolRef = layout.SymbolRef;
const foldedSection = sections.foldedSection;
const sectionDiscarded = sections.sectionDiscarded;
const sectionRelocationsAffectOutput = relocation.sectionRelocationsAffectOutput;
const symbolAddress = addressing.symbolAddress;
const symbolDisplaced = sections.symbolDisplaced;
const writeU64 = format.writeU64;

pub fn collectEntries(
    allocator: Allocator,
    objects: []const ObjectFile,
    output_sections: []OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    dynamic_state: *const @import("dynamic.zig").DynamicState,
) model.Error!GotLayout {
    var entries: std.ArrayListUnmanaged(GotEntry) = .empty;
    errdefer entries.deinit(allocator);

    for (objects, 0..) |object, object_index| {
        if (object.relocation_count == 0) continue;
        for (object.sections, 0..) |_, section_index| {
            if (!sectionRelocationsAffectOutput(object, section_index)) continue;
            if (sectionDiscarded(object, section_index)) continue;
            if (foldedSection(object, section_index) != null) continue;
            for (object.relocationsForSection(section_index)) |relocation_record| {
                try observeRelocation(allocator, &entries, objects, globals, dynamic_state, object_index, section_index, relocation_record);
            }
        }
    }

    if (entries.items.len != 0) {
        const size = try checkedSize(entries.items.len);
        var output = layout.fixedSection(output_sections, .got);
        output.file_size = size;
        output.memory_size = size;
        output.alignment = @max(output.alignment, 8);
    }

    return .{ .entries = try entries.toOwnedSlice(allocator) };
}

pub fn collectEntriesWithIfunc(
    allocator: Allocator,
    objects: []const ObjectFile,
    output_sections: []OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    dynamic_state: *const @import("dynamic.zig").DynamicState,
    ifunc_collector: anytype,
) model.Error!GotLayout {
    var entries: std.ArrayListUnmanaged(GotEntry) = .empty;
    errdefer entries.deinit(allocator);

    for (objects, 0..) |object, object_index| {
        if (object.relocation_count == 0) continue;
        for (object.sections, 0..) |_, section_index| {
            if (sectionDiscarded(object, section_index)) continue;
            if (foldedSection(object, section_index) != null) continue;
            const affects_output = sectionRelocationsAffectOutput(object, section_index);
            if (!affects_output) continue;
            for (object.relocationsForSection(section_index)) |relocation_record| {
                try ifunc_collector.observe(allocator, object_index, relocation_record);
                try observeRelocation(allocator, &entries, objects, globals, dynamic_state, object_index, section_index, relocation_record);
            }
        }
    }

    if (entries.items.len != 0) {
        const size = try checkedSize(entries.items.len);
        var output = layout.fixedSection(output_sections, .got);
        output.file_size = size;
        output.memory_size = size;
        output.alignment = @max(output.alignment, 8);
    }

    return .{ .entries = try entries.toOwnedSlice(allocator) };
}

fn observeRelocation(
    allocator: Allocator,
    entries: *std.ArrayListUnmanaged(GotEntry),
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    dynamic_state: *const @import("dynamic.zig").DynamicState,
    object_index: usize,
    section_index: usize,
    relocation_record: format.Rela,
) model.Error!void {
    const object = objects[object_index];
    const symbol_index: usize = @intCast(relocation_record.symbolIndex());
    if (symbol_index >= object.symbols.len) return;
    const rel_type = relocation_record.relocationType();

    const is_tls_ie = if (object.machine == .AARCH64)
        rel_type == @backingInt(std.elf.R_AARCH64.TLSIE_ADR_GOTTPREL_PAGE21) or
            rel_type == @backingInt(std.elf.R_AARCH64.TLSIE_LD64_GOTTPREL_LO12_NC)
    else
        rel_type == @backingInt(std.elf.R_X86_64.GOTTPOFF);

    if (is_tls_ie) {
        if (!dynamic_state.isDynamicTlsImport(objects, globals, object_index, symbol_index)) return;
        const sym = object.symbols[symbol_index];
        const imp_idx = dynamic_state.lookupImportIndex(sym.name) orelse return;
        if ((GotLayout{ .entries = entries.items }).importEntryOffset(imp_idx, true) != null) return;
        const offset = try checkedOffset(entries.items.len);
        try entries.append(allocator, .{
            .ref = .{ .object_index = object_index, .symbol_index = symbol_index },
            .offset = offset,
            .import_index = imp_idx,
            .tls = true,
        });
        return;
    }

    if (!needsEntryDynamic(objects, globals, dynamic_state, object_index, section_index, relocation_record)) return;

    const sym = object.symbols[symbol_index];
    if (dynamic_state.enabled and sym.isUndefined() and !globals.contains(sym.name)) {
        if (dynamic_state.lookupImportIndex(sym.name)) |imp_idx| {
            if ((GotLayout{ .entries = entries.items }).importEntryOffset(imp_idx, false) != null) return;
            const offset = try checkedOffset(entries.items.len);
            try entries.append(allocator, .{
                .ref = .{ .object_index = object_index, .symbol_index = symbol_index },
                .offset = offset,
                .import_index = imp_idx,
                .tls = false,
            });
            return;
        }
    }

    const ref = try canonicalSymbolRef(objects, globals, object_index, symbol_index);
    if ((GotLayout{ .entries = entries.items }).entryOffset(ref) != null) return;
    const offset = try checkedOffset(entries.items.len);
    try entries.append(allocator, .{ .ref = ref, .offset = offset });
}

fn needsEntryDynamic(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    dynamic_state: *const @import("dynamic.zig").DynamicState,
    object_index: usize,
    section_index: usize,
    record: format.Rela,
) bool {
    const object = objects[object_index];
    if (object.machine == .AARCH64) {
        return relocation.aarch64.needsGotEntry(record.relocationType());
    }
    return switch (record.relocationType()) {
        @backingInt(std.elf.R_X86_64.GOTPCREL),
        @backingInt(std.elf.R_X86_64.GOTPCRELX),
        @backingInt(std.elf.R_X86_64.REX_GOTPCRELX),
        => blk: {
            const rewrite = relocation.relax.gotRewriteIn(object, section_index, record) orelse break :blk true;
            break :blk !dynamic_state.canRelaxGot(objects, globals, object_index, @intCast(record.symbolIndex()), rewrite);
        },
        else => false,
    };
}

pub fn needsEntry(object: ObjectFile, section_index: usize, record: format.Rela) bool {
    if (object.machine == .AARCH64) {
        return relocation.aarch64.needsGotEntry(record.relocationType());
    }
    return switch (record.relocationType()) {
        @backingInt(std.elf.R_X86_64.GOTPCREL),
        @backingInt(std.elf.R_X86_64.GOTPCRELX),
        @backingInt(std.elf.R_X86_64.REX_GOTPCRELX),
        => relocation.relax.gotRewriteIn(object, section_index, record) == null,
        else => false,
    };
}

pub fn canonicalSymbolRef(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    object_index: usize,
    symbol_index: usize,
) model.Error!SymbolRef {
    if (object_index >= objects.len) return error.UndefinedSymbol;
    const object = objects[object_index];
    if (symbol_index >= object.symbols.len) return error.UndefinedSymbol;
    const symbol = object.symbols[symbol_index];
    const current_ref = SymbolRef{ .object_index = object_index, .symbol_index = symbol_index };
    if (symbol.isUndefined()) {
        const global = globals.get(symbol.name) orelse return current_ref;
        return global.ref;
    }
    if ((symbolDisplaced(object, symbol_index, symbol) or symbol.isCommon()) and symbol.name.len != 0) {
        const global = globals.get(symbol.name) orelse return current_ref;
        return global.ref;
    }
    return current_ref;
}

pub fn writePayload(
    image: []u8,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    symbol_addresses: *addressing.Cache,
    got_layout: GotLayout,
    dynamic_state: *const @import("dynamic.zig").DynamicState,
) model.Error!void {
    if (got_layout.entries.len == 0) return;
    const got = layout.fixedSectionConst(output_sections, .got);
    for (got_layout.entries) |entry| {
        if (entry.import_index) |imp_idx| {
            const imp = dynamic_state.imports.items[imp_idx];
            if (!imp.needs_copy) {
                writeU64(image, @intCast(got.file_offset + entry.offset), 0);
                continue;
            }
        }
        const address = try symbolAddress(.serial, objects, layouts, output_sections, globals, symbol_addresses, entry.ref.object_index, entry.ref.symbol_index);
        writeU64(image, @intCast(got.file_offset + entry.offset), address);
    }
}

fn checkedOffset(entry_count: usize) model.Error!u64 {
    if (entry_count > std.math.maxInt(u64) / 8) return error.InvalidRange;
    return @as(u64, @intCast(entry_count)) * 8;
}

fn checkedSize(entry_count: usize) model.Error!u64 {
    return checkedOffset(entry_count);
}
