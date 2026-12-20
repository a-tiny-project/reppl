const std = @import("std");
const root = @import("../../../root.zig");
const elf_ehframe = @import("../ehframe/root.zig");
const format = @import("../format.zig");
const layout = @import("../layout/root.zig");
const parser = @import("../parser.zig");
const bucket = @import("bucket.zig");
const context_mod = @import("context.zig");
const ehframe_relink = @import("ehframe.zig");
const hash = @import("hash.zig");
const prove = @import("prove.zig");
const relocate = @import("relocate.zig");

const Allocator = std.mem.Allocator;
const incremental = root.incremental;
const model = root.model;
const ContributionRecord = incremental.ContributionRecord;
const DirectRelinkEvidence = incremental.DirectRelinkEvidence;
const InputChanges = incremental.InputChanges;
const Manifest = incremental.Manifest;
const ReplacementContribution = incremental.ReplacementContribution;
const ObjectFile = parser.ObjectFile;
const reserve = layout.reserve;
const sectionBytes = format.sectionBytes;
const sectionName = parser.sectionName;
const DirectRelocationContext = context_mod.DirectRelocationContext;

pub fn directEvidenceAlloc(
    allocator: Allocator,
    manifest: Manifest,
    inputs: []const model.Input,
    input_changes: InputChanges,
    options: model.LinkOptions,
) model.Error!DirectRelinkEvidence {
    if (!directReplacementsEnabled(options)) return .{};

    const changed_inputs = try context_mod.changedInputFilterAlloc(allocator, manifest, input_changes);
    defer allocator.free(changed_inputs);

    var context = try DirectRelocationContext.init(allocator, manifest, changed_inputs, options);
    defer context.deinit(allocator);
    if (context.has_duplicate_contribution) return .{};
    try context.seedGotEntries(allocator, manifest.got_entries);
    try context.seedMergePieces(allocator, manifest.merge_pieces);
    const inputs_proven = try prove.addProvenInputs(&context, allocator, manifest, inputs, input_changes, options);
    if (!inputs_proven) return .{};

    const member_updates = try context.member_updates.toOwnedSlice(allocator);
    errdefer if (member_updates.len != 0) allocator.free(member_updates);

    if (input_changes.summary.changed == 0 or manifest.contributions.len == 0) {
        return .{ .member_updates = member_updates, .inputs_proven = true };
    }

    var replacements: std.ArrayListUnmanaged(ReplacementContribution) = .empty;
    errdefer freeReplacementList(allocator, &replacements);

    for (input_changes.changes) |change| {
        if (change.kind != .changed) continue;
        const recorded_index = change.recorded_index orelse continue;
        if (recorded_index >= manifest.inputs.len) continue;
        try appendProvenInputReplacements(&context, allocator, &replacements, recorded_index);
    }

    const metadata_u64_patches = try context.metadata_u64_patches.toOwnedSlice(allocator);
    errdefer if (metadata_u64_patches.len != 0) allocator.free(metadata_u64_patches);
    const section_size_updates = try context.section_size_updates.toOwnedSlice(allocator);
    errdefer if (section_size_updates.len != 0) allocator.free(section_size_updates);
    const symtab_size_updates = try context.symtab_size_updates.toOwnedSlice(allocator);
    errdefer if (symtab_size_updates.len != 0) allocator.free(symtab_size_updates);
    const eh_hdr_ranges = if (context.eh_frame_hdr_section != null and context.eh_frame_hdr_ranges.items.len != 0)
        try context.eh_frame_hdr_ranges.toOwnedSlice(allocator)
    else
        &.{};
    errdefer if (eh_hdr_ranges.len != 0) allocator.free(eh_hdr_ranges);
    const eh_hdr_entries = if (eh_hdr_ranges.len != 0)
        try context.eh_frame_hdr_entries.toOwnedSlice(allocator)
    else
        &.{};
    errdefer if (eh_hdr_entries.len != 0) allocator.free(eh_hdr_entries);
    const eh_frame_hdr_patch: incremental.EhFrameHdrPatch = if (eh_hdr_ranges.len != 0) .{
        .file_offset = context.eh_frame_hdr_section.?.file_offset,
        .address = context.eh_frame_hdr_section.?.address,
        .byte_len = context.eh_frame_hdr_section.?.size,
        .replaced_ranges = eh_hdr_ranges,
        .entries = eh_hdr_entries,
    } else .{};

    if (replacements.items.len == 0) {
        replacements.deinit(allocator);
        return .{
            .member_updates = member_updates,
            .metadata_u64_patches = metadata_u64_patches,
            .section_size_updates = section_size_updates,
            .symtab_size_updates = symtab_size_updates,
            .eh_frame_hdr_patch = eh_frame_hdr_patch,
            .inputs_proven = true,
        };
    }
    return .{
        .replacements = try replacements.toOwnedSlice(allocator),
        .member_updates = member_updates,
        .metadata_u64_patches = metadata_u64_patches,
        .section_size_updates = section_size_updates,
        .symtab_size_updates = symtab_size_updates,
        .eh_frame_hdr_patch = eh_frame_hdr_patch,
        .inputs_proven = true,
    };
}

fn directReplacementsEnabled(options: model.LinkOptions) bool {
    return options.icf == .off and !options.requiresDynamicLinking();
}

fn appendProvenInputReplacements(
    context: *DirectRelocationContext,
    allocator: Allocator,
    replacements: *std.ArrayListUnmanaged(ReplacementContribution),
    input_index: usize,
) model.Error!void {
    if (input_index < context.proven_unchanged_members.len) {
        for (context.proven_unchanged_members[input_index].items) |member_name| {
            try appendUnchangedMemberReplacements(context, allocator, replacements, member_name, input_index);
        }
    }
    if (input_index >= context.proven_input_objects.len) return;
    for (context.proven_input_objects[input_index].items) |object| {
        try appendInputReplacements(allocator, replacements, context, object, input_index);
    }
}

fn appendUnchangedMemberReplacements(
    context: *const DirectRelocationContext,
    allocator: Allocator,
    replacements: *std.ArrayListUnmanaged(ReplacementContribution),
    member_name: []const u8,
    input_index: usize,
) model.Error!void {
    for (context.contributionIndexesForInputName(member_name, input_index)) |contribution_index| {
        if (contribution_index >= context.contributions.len) continue;
        const contribution = context.contributions[contribution_index];
        if (contribution.input_index != input_index or !std.mem.eql(u8, context.manifest.string(contribution.input_name_id), member_name)) continue;
        try replacements.append(allocator, .{
            .input_name = context.manifest.string(contribution.input_name_id),
            .input_index = @intCast(contribution.input_index),
            .kind = contribution.kind,
            .name = context.manifest.string(contribution.name_id),
            .ordinal = contribution.ordinal,
            .size = contribution.size,
            .alignment = contribution.alignment,
            .output_section_name = context.manifest.string(contribution.output_section_name_id),
            .address = contribution.address,
            .file_offset = contribution.file_offset,
            .reserved_size = contribution.reserved_size,
            .unchanged = true,
            .manifest_index = contribution_index,
            .content_hash = contribution.content_hash,
        });
    }
}

fn appendInputReplacements(
    allocator: Allocator,
    replacements: *std.ArrayListUnmanaged(ReplacementContribution),
    context: *DirectRelocationContext,
    object: ObjectFile,
    recorded_index: usize,
) model.Error!void {
    const contribution_indexes = context.contributionIndexesForInputName(object.name, recorded_index);
    try replacements.ensureUnusedCapacity(allocator, contribution_indexes.len);
    for (contribution_indexes) |contribution_index| {
        if (contribution_index >= context.contributions.len) continue;
        const contribution = context.contributions[contribution_index];
        if (contribution.input_index != recorded_index or !std.mem.eql(u8, context.manifest.string(contribution.input_name_id), object.name)) continue;
        const replacement = try replacementForContribution(allocator, context, contribution_index, contribution, object, recorded_index) orelse continue;
        errdefer freeReplacementPayload(allocator, replacement);
        try replacements.append(allocator, replacement);
    }
    if (bucket.isBucketMode(context.options) and !context.manifest.has_size_relocations) {
        for (context.symtabIndexesForInputName(object.name, recorded_index)) |symtab_index| {
            const sym_record = context.manifest.symtab_symbols[symtab_index];
            if (sym_record.ordinal >= object.symbols.len) continue;
            const symbol = object.symbols[sym_record.ordinal];
            if (sym_record.symbol_size == symbol.size) continue;
            if (!bucket.symbolSizeRelaxable(object, symbol)) continue;
            try context.metadata_u64_patches.append(allocator, .{
                .file_offset = sym_record.file_offset + 16,
                .value = symbol.size,
            });
            try context.symtab_size_updates.append(allocator, .{
                .symtab_index = symtab_index,
                .symbol_size = symbol.size,
            });
        }
    }
}

fn replacementForContribution(
    allocator: Allocator,
    context: *DirectRelocationContext,
    contribution_index: usize,
    contribution: ContributionRecord,
    object: ObjectFile,
    recorded_index: usize,
) model.Error!?ReplacementContribution {
    if (contribution.kind == .common_symbol) return replacementForCommonContribution(context.manifest, contribution_index, contribution, object);
    if (contribution.kind != .section) return null;

    const section_index: usize = contribution.ordinal;
    if (section_index >= object.sections.len) return null;
    const section = object.sections[section_index];
    const name = try sectionName(object, section_index);
    if (!std.mem.eql(u8, name, context.manifest.string(contribution.name_id))) return null;
    if (@max(section.alignment, 1) > @max(contribution.alignment, 1)) return null;

    const content_hash = try hash.sectionContentHash(object, section_index);
    if (contribution.content_hash != 0 and
        content_hash == contribution.content_hash and
        section.size == contribution.size and
        @max(section.alignment, 1) == @max(contribution.alignment, 1))
    {
        return hashCoveredReplacement(context.manifest, contribution_index, contribution);
    }

    const frame = elf_ehframe.isSection(object, section_index, section);
    const bucket_mode = bucket.isBucketMode(context.options);
    const bucket_alloc = bucket_mode and bucket.isBucketPatchableSection(object, section_index, section, name);
    const bucket_debug = bucket_mode and bucket.isBucketDebugSection(section, name, context.options);
    const bucket_ehframe = bucket_mode and bucket.isBucketEhFrameSection(object, section_index, section, context.options);
    var debug_section_update: ?incremental.SectionSizeUpdate = null;
    if (bucket_alloc) {
        if (section.size == 0) return null;
        const expected_reserve = reserve.contribution(section.size, @max(section.alignment, 1), context.options);
        if (expected_reserve != contribution.reserved_size or section.size > contribution.reserved_size) return null;
    } else if (bucket_debug) {
        const sec_idx = manifestSectionIndexByNameId(context.manifest, contribution.output_section_name_id) orelse return null;
        const sec = context.manifest.sections[sec_idx];
        const is_last_in_section = contribution.file_offset + contribution.reserved_size == sec.file_offset + sec.reserved_size;
        if (!is_last_in_section) {
            if (section.size != contribution.size) return null;
        } else {
            if (section.size == 0 or section.size > contribution.reserved_size) return null;
            if (contribution.file_offset < sec.file_offset) return null;
            const new_section_size = (contribution.file_offset - sec.file_offset) + section.size;
            const expected_sec_reserve = reserve.bucketSize(new_section_size, @max(sec.alignment, 1), context.options.incremental_reserve_quantum);
            if (expected_sec_reserve != sec.reserved_size) return null;
            if (new_section_size != sec.size) {
                if (context.manifest.section_header_offset == 0) return null;
                debug_section_update = .{ .section_index = sec_idx, .size = new_section_size };
            }
        }
    } else if (!frame) {
        if (section.size != contribution.size) return null;
    }

    const relocations = object.relocationsForSection(section_index);
    if (bucket.hashCoveredPayloadSection(section, name)) return hashCoveredReplacement(context.manifest, contribution_index, contribution);
    const payload_owned = section.section_type != std.elf.SHT_NOBITS and (relocations.len != 0 or frame);
    const payload = if (section.section_type == std.elf.SHT_NOBITS) payload: {
        if (!bucket.filelessPayloadSection(section)) return null;
        break :payload &.{};
    } else if (!payload_owned) payload: {
        if (contribution.file_size != contribution.size) return null;
        break :payload try sectionBytes(object.bytes, section);
    } else if (frame and relocations.len != 0 and (section.size != contribution.size or bucket_ehframe)) payload: {
        if (contribution.file_size != contribution.size) return null;
        const rebuilt = (try ehframe_relink.rebuiltEhFramePayloadAlloc(allocator, context, contribution, object, recorded_index, section, relocations, bucket_ehframe)) orelse return null;
        errdefer allocator.free(rebuilt);
        try elf_ehframe.record.cover(rebuilt, contribution.reserved_size);
        break :payload rebuilt;
    } else payload: {
        if (!bucket_alloc and !bucket_debug and !bucket_ehframe and section.size != contribution.size) return null;
        if (contribution.file_size != contribution.size) return null;
        const relocated = (try relocate.relocatedPayloadAlloc(allocator, context, contribution, object, recorded_index, section, relocations)) orelse return null;
        errdefer allocator.free(relocated);
        if (frame) {
            if (bucket_ehframe) {
                const expected_eh = reserve.bucketSize(relocated.len, elf_ehframe.record.alignment, context.options.incremental_reserve_quantum);
                if (expected_eh != contribution.reserved_size or relocated.len > contribution.reserved_size) {
                    allocator.free(relocated);
                    return null;
                }
            }
            try elf_ehframe.record.cover(relocated, contribution.reserved_size);
        }
        break :payload relocated;
    };
    errdefer if (payload_owned) allocator.free(payload);

    if (debug_section_update) |update| {
        const shdr_size_offset = context.manifest.section_header_offset +
            @as(u64, @intCast(update.section_index + 1)) * format.shdr_size + 32;
        try context.metadata_u64_patches.append(allocator, .{
            .file_offset = shdr_size_offset,
            .value = update.size,
        });
        try context.section_size_updates.append(allocator, update);
    }

    const replacement_size: u64 = if (section.section_type == std.elf.SHT_NOBITS) section.size else payload.len;
    const padding_byte: u8 = if ((section.flags & std.elf.SHF_EXECINSTR) != 0) context.options.exec_padding_byte else 0;

    return .{
        .input_name = context.manifest.string(contribution.input_name_id),
        .input_index = @intCast(contribution.input_index),
        .kind = contribution.kind,
        .name = context.manifest.string(contribution.name_id),
        .ordinal = contribution.ordinal,
        .size = replacement_size,
        .alignment = @max(section.alignment, 1),
        .output_section_name = context.manifest.string(contribution.output_section_name_id),
        .address = contribution.address,
        .file_offset = contribution.file_offset,
        .reserved_size = contribution.reserved_size,
        .payload = payload,
        .payload_owned = payload_owned,
        .padding_byte = padding_byte,
        .manifest_index = contribution_index,
        .content_hash = content_hash,
    };
}

fn hashCoveredReplacement(manifest: Manifest, contribution_index: usize, contribution: ContributionRecord) ReplacementContribution {
    return .{
        .input_name = manifest.string(contribution.input_name_id),
        .input_index = @intCast(contribution.input_index),
        .kind = contribution.kind,
        .name = manifest.string(contribution.name_id),
        .ordinal = contribution.ordinal,
        .size = contribution.size,
        .alignment = contribution.alignment,
        .output_section_name = manifest.string(contribution.output_section_name_id),
        .address = contribution.address,
        .file_offset = contribution.file_offset,
        .reserved_size = contribution.reserved_size,
        .unchanged = true,
        .manifest_index = contribution_index,
        .content_hash = contribution.content_hash,
    };
}

fn replacementForCommonContribution(
    manifest: Manifest,
    contribution_index: usize,
    contribution: ContributionRecord,
    object: ObjectFile,
) ?ReplacementContribution {
    const symbol_index: usize = contribution.ordinal;
    if (symbol_index >= object.symbols.len) return null;
    const symbol = object.symbols[symbol_index];
    if (!symbol.isCommon()) return null;
    if (!std.mem.eql(u8, symbol.name, manifest.string(contribution.name_id))) return null;
    if (symbol.size != contribution.size) return null;
    if (@max(symbol.value, 1) > @max(contribution.alignment, 1)) return null;
    return .{
        .input_name = manifest.string(contribution.input_name_id),
        .input_index = @intCast(contribution.input_index),
        .kind = contribution.kind,
        .name = manifest.string(contribution.name_id),
        .ordinal = contribution.ordinal,
        .size = symbol.size,
        .alignment = @max(symbol.value, 1),
        .output_section_name = manifest.string(contribution.output_section_name_id),
        .address = contribution.address,
        .file_offset = contribution.file_offset,
        .reserved_size = contribution.reserved_size,
        .manifest_index = contribution_index,
    };
}

fn manifestSectionIndexByNameId(manifest: Manifest, name_id: u32) ?usize {
    const target_name = manifest.string(name_id);
    for (manifest.sections, 0..) |section, index| {
        if (section.name_id == name_id or std.mem.eql(u8, manifest.string(section.name_id), target_name)) {
            return index;
        }
    }
    return null;
}

fn freeReplacementList(allocator: Allocator, replacements: *std.ArrayListUnmanaged(ReplacementContribution)) void {
    for (replacements.items) |replacement| freeReplacementPayload(allocator, replacement);
    replacements.deinit(allocator);
}

fn freeReplacementPayload(allocator: Allocator, replacement: ReplacementContribution) void {
    if (replacement.payload_owned) allocator.free(replacement.payload);
}
