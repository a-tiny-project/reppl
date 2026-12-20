const std = @import("std");
const image_relocation = @import("tldr_image").relocation;
const root = @import("../../../root.zig");
const elf_ehframe = @import("../ehframe/root.zig");
const format = @import("../format.zig");
const layout = @import("../layout/root.zig");
const parser = @import("../parser.zig");
const relocation = @import("../relocation/root.zig");
const context_mod = @import("context.zig");
const relocate = @import("relocate.zig");

const Allocator = std.mem.Allocator;
const incremental = root.incremental;
const model = root.model;
const ContributionRecord = incremental.ContributionRecord;
const ObjectFile = parser.ObjectFile;
const reserve = layout.reserve;
const SectionHeader = format.SectionHeader;
const Rela = format.Rela;
const sectionBytes = format.sectionBytes;
const DirectRelocationContext = context_mod.DirectRelocationContext;
const DirectResolver = relocate.DirectResolver;

pub fn rebuiltEhFramePayloadAlloc(
    allocator: Allocator,
    context: *DirectRelocationContext,
    contribution: ContributionRecord,
    object: ObjectFile,
    recorded_index: usize,
    section: SectionHeader,
    relocations: []const Rela,
    bucket_ehframe: bool,
) model.Error!?[]u8 {
    const bytes = try sectionBytes(object.bytes, section);
    var out: std.ArrayListUnmanaged(u8) = .empty;
    defer out.deinit(allocator);
    try out.ensureTotalCapacity(allocator, @intCast(@max(contribution.size, section.size)));

    const CieOffset = layout.EhFrameCieLayout;
    var cies: std.ArrayListUnmanaged(CieOffset) = .empty;
    defer cies.deinit(allocator);
    var adjusted: std.ArrayListUnmanaged(Rela) = .empty;
    defer adjusted.deinit(allocator);
    var local_hdr_entries: std.ArrayListUnmanaged(incremental.EhFrameHdrEntry) = .empty;
    defer local_hdr_entries.deinit(allocator);

    const resolver = DirectResolver{
        .context = context,
        .object = &object,
        .section_index = contribution.ordinal,
        .recorded_index = recorded_index,
    };

    var window_cursor = elf_ehframe.record.Cursor.init(relocations);
    var query_cursor = window_cursor;
    var input_offset: u64 = 0;
    var output_size: u64 = 0;
    while (elf_ehframe.record.read(bytes, input_offset) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    }) |entry| : (input_offset = entry.end()) {
        var keep_record = true;
        var patch_cie_pointer = false;
        var cie_pointer: u32 = 0;
        switch (entry.kind) {
            .terminator => {},
            .cie => try cies.append(allocator, .{ .input_offset = entry.offset, .output_offset = output_size }),
            .fde => {
                var initial_reloc: ?Rela = null;
                if (query_cursor.at(entry.initialLocationOffset())) |reloc| {
                    initial_reloc = reloc;
                    const discarded = ehFrameFunctionDiscarded(context, object, recorded_index, reloc) orelse return null;
                    keep_record = !discarded;
                }
                if (keep_record) {
                    const cie_field_offset = entry.offset + 4;
                    if (entry.id > cie_field_offset) return null;
                    const cie_output_offset = elf_ehframe.section.cieOutputOffset(cies.items, cie_field_offset - entry.id) orelse return null;
                    if (output_size + 4 < cie_output_offset) return null;
                    cie_pointer = std.math.cast(u32, output_size + 4 - cie_output_offset) orelse return null;
                    patch_cie_pointer = true;
                    if (bucket_ehframe and context.options.eh_frame_header) {
                        if (initial_reloc) |reloc| {
                            const hdr_section = context.eh_frame_hdr_section orelse return null;
                            const target = (resolver.target(@intCast(reloc.symbolIndex()), reloc, .address) catch |err| switch (err) {
                                error.OutOfMemory => return error.OutOfMemory,
                                else => return null,
                            }) orelse return null;
                            const start_ip = relocation.checkedU64(target.address + target.addend) catch return null;
                            const fde_address = contribution.address + output_size;
                            const start_ip_rel = image_relocation.signed32(@as(i128, @intCast(start_ip)) - @as(i128, @intCast(hdr_section.address))) catch return null;
                            const fde_rel = image_relocation.signed32(@as(i128, @intCast(fde_address)) - @as(i128, @intCast(hdr_section.address))) catch return null;
                            try local_hdr_entries.append(allocator, .{
                                .start_ip_rel = start_ip_rel,
                                .fde_rel = fde_rel,
                            });
                        }
                    }
                }
            },
        }
        if (keep_record) {
            var window = window_cursor.within(entry.offset, entry.end());
            while (window.next()) |reloc| {
                var shifted = reloc;
                shifted.offset = output_size + reloc.offset - entry.offset;
                try adjusted.append(allocator, shifted);
            }
            const start: usize = @intCast(entry.offset);
            const len: usize = @intCast(entry.size);
            try out.appendSlice(allocator, bytes[start..][0..len]);
            if (patch_cie_pointer) format.writeU32(out.items, @intCast(output_size + 4), cie_pointer);
            output_size += entry.size;
        }
        if (entry.kind == .terminator) break;
    }

    if (bucket_ehframe) {
        if (output_size == 0 or output_size > contribution.reserved_size) return null;
        const expected_eh = reserve.bucketSize(output_size, elf_ehframe.record.alignment, context.options.incremental_reserve_quantum);
        if (expected_eh != contribution.reserved_size) return null;
    } else if (output_size != contribution.size) return null;
    const payload = try out.toOwnedSlice(allocator);
    var keep_payload = false;
    defer if (!keep_payload) allocator.free(payload);

    for (adjusted.items, 0..) |entry, relocation_index| {
        if (relocation.isNone(entry)) continue;
        if (relocation.isRelaxedTlsRuntimeResolver(object, adjusted.items, relocation_index)) continue;
        const applied = relocation.applyOne(&resolver, payload, payload.len, contribution.address, 0, entry) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        if (!applied) return null;
    }

    if (local_hdr_entries.items.len != 0) {
        try context.eh_frame_hdr_ranges.append(allocator, .{
            .address_start = contribution.address,
            .address_end = contribution.address + contribution.reserved_size,
        });
        try context.eh_frame_hdr_entries.appendSlice(allocator, local_hdr_entries.items);
    }

    keep_payload = true;
    return payload;
}

fn ehFrameFunctionDiscarded(
    context: *const DirectRelocationContext,
    object: ObjectFile,
    recorded_index: usize,
    reloc: Rela,
) ?bool {
    const symbol_index = reloc.symbolIndex();
    if (symbol_index >= object.symbols.len) return null;
    const symbol = object.symbols[symbol_index];
    if (symbol.isUndefined() or symbol.isCommon() or symbol.isAbsolute()) return false;
    const section_index = symbol.definedSectionIndex(object.sections.len) orelse return null;
    if (!context.isSectionDiscarded(object.name, recorded_index, section_index)) return false;
    if (symbol.name.len == 0) return true;
    return context.externalTarget(symbol.name) == null;
}
