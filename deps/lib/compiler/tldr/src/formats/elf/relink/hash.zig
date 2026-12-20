const std = @import("std");
const root = @import("../../../root.zig");
const archive_selection = @import("../archive/root.zig");
const ehframe = @import("../ehframe/root.zig");
const format = @import("../format.zig");
const got = @import("../got.zig");
const layout = @import("../layout/root.zig");
const parser = @import("../parser.zig");
const relocation = @import("../relocation/root.zig");
const bucket = @import("bucket.zig");

const Allocator = std.mem.Allocator;
const archive = root.archive;
const incremental = root.incremental;
const model = root.model;
const ObjectFile = parser.ObjectFile;
const reserve = layout.reserve;
const Rela = format.Rela;
const sectionBytes = format.sectionBytes;
const sectionName = parser.sectionName;
const SectionBucketTag = bucket.SectionBucketTag;

pub fn sectionContentHash(object: ObjectFile, section_index: usize) model.Error!u64 {
    comptime std.debug.assert(@sizeOf(Rela) == 24);
    const section = object.sections[section_index];
    var hasher = std.hash.Wyhash.init(0x544c4452434f4e54);
    hashU64(&hasher, section.size);
    hashU64(&hasher, @max(section.alignment, 1));
    if (section.section_type != std.elf.SHT_NOBITS) {
        hashBytes(&hasher, try sectionBytes(object.bytes, section));
    }
    const rels = object.relocationsForSection(section_index);
    hashU64(&hasher, rels.len);
    if (rels.len != 0) hasher.update(std.mem.sliceAsBytes(rels));
    const digest = hasher.final();
    return if (digest == 0) 1 else digest;
}

pub fn linkageHash(object: ObjectFile) model.Error!u64 {
    return linkageHashWithOptions(object, .{}, false, false);
}

pub fn linkageHashWithOptions(
    object: ObjectFile,
    options: model.LinkOptions,
    has_ifuncs: bool,
    has_size_relocations: bool,
) model.Error!u64 {
    if (bucket.isBucketMode(options) and object.sections.len <= 256) {
        var stack_tags: [256]SectionBucketTag = undefined;
        const tags = stack_tags[0..object.sections.len];
        try bucket.classifyBucketSections(tags, object, options);
        return linkageHashWithTags(object, options, has_ifuncs, has_size_relocations, tags);
    }
    var hasher = std.hash.Wyhash.init(0x544c44524c494e4b);
    try hashSectionsWithOptions(&hasher, object, options);
    try hashSymbolsWithOptions(&hasher, object, options, has_size_relocations);
    try hashRelocationsWithOptions(&hasher, object, options, has_ifuncs);
    hashGotEntryNeedsWithOptions(&hasher, object, options);
    return hasher.final();
}

pub fn linkageHashWithOptionsAlloc(
    allocator: Allocator,
    object: ObjectFile,
    options: model.LinkOptions,
    has_ifuncs: bool,
    has_size_relocations: bool,
) model.Error!u64 {
    if (!bucket.isBucketMode(options)) {
        return linkageHashWithOptions(object, options, has_ifuncs, has_size_relocations);
    }
    if (object.sections.len <= 256) {
        var stack_tags: [256]SectionBucketTag = undefined;
        const tags = stack_tags[0..object.sections.len];
        try bucket.classifyBucketSections(tags, object, options);
        return linkageHashWithTags(object, options, has_ifuncs, has_size_relocations, tags);
    }
    const tags = try allocator.alloc(SectionBucketTag, object.sections.len);
    defer allocator.free(tags);
    try bucket.classifyBucketSections(tags, object, options);
    return linkageHashWithTags(object, options, has_ifuncs, has_size_relocations, tags);
}

fn linkageHashWithTags(
    object: ObjectFile,
    options: model.LinkOptions,
    has_ifuncs: bool,
    has_size_relocations: bool,
    tags: []const SectionBucketTag,
) model.Error!u64 {
    var hasher = std.hash.Wyhash.init(0x544c44524c494e4b);
    try hashSectionsWithTags(&hasher, object, options, tags);
    try hashSymbolsWithTags(&hasher, object, has_size_relocations, tags);
    try hashRelocationsWithTags(&hasher, object, options, has_ifuncs, tags);
    hashGotEntryNeedsWithOptions(&hasher, object, options);
    return hasher.final();
}

pub fn recordInputLinkEvidence(
    builder: *incremental.Builder,
    allocator: Allocator,
    inputs: []const model.Input,
    objects: []const ObjectFile,
    archive_state: *const archive_selection.ExtractionState,
) model.Error!void {
    return recordInputLinkEvidenceWithOptions(builder, allocator, inputs, objects, archive_state, .{}, false, false);
}

pub fn recordInputLinkEvidenceWithOptions(
    builder: *incremental.Builder,
    allocator: Allocator,
    inputs: []const model.Input,
    objects: []const ObjectFile,
    archive_state: *const archive_selection.ExtractionState,
    options: model.LinkOptions,
    has_ifuncs: bool,
    has_size_relocations: bool,
) model.Error!void {
    if (inputs.len == 0) return;

    const states = try allocator.alloc(InputLinkHashState, inputs.len);
    defer allocator.free(states);
    for (states) |*state| state.* = InputLinkHashState.init(options, has_ifuncs, has_size_relocations);

    for (objects) |object| {
        if (object.input_index >= states.len) continue;
        try states[object.input_index].updateAlloc(allocator, object);
    }

    for (states, inputs, 0..) |*state, input, input_index| {
        if (archive.isArchive(input.bytes)) {
            builder.setInputSelectionHash(input_index, try selectionHashForInput(allocator, input));
        }
        if (state.count == 0) continue;
        builder.setInputLinkHash(input_index, state.final());
    }

    for (objects) |object| {
        if (object.input_index >= inputs.len) continue;
        if (!archive.isArchive(inputs[object.input_index].bytes)) continue;
        try builder.addArchiveMember(
            object.input_index,
            object.name,
            incremental.hashBytes(object.bytes),
            try linkageHashWithOptionsAlloc(allocator, object, options, has_ifuncs, has_size_relocations),
            true,
        );
    }
    for (archive_state.candidates.items) |candidate| {
        if (candidate.extracted) continue;
        if (candidate.object == null) continue;
        try builder.addArchiveMember(
            candidate.archive_input_index,
            candidate.member.name,
            incremental.hashBytes(candidate.member.bytes),
            0,
            false,
        );
    }
}

pub fn inputLinkHashForObject(object: ObjectFile) model.Error!u64 {
    return inputLinkHashForObjectWithOptions(object, .{}, false, false);
}

pub fn inputLinkHashForObjectWithOptions(
    object: ObjectFile,
    options: model.LinkOptions,
    has_ifuncs: bool,
    has_size_relocations: bool,
) model.Error!u64 {
    var state = InputLinkHashState.init(options, has_ifuncs, has_size_relocations);
    try state.update(object);
    return state.final();
}

pub fn inputLinkHashForObjectWithOptionsAlloc(
    allocator: Allocator,
    object: ObjectFile,
    options: model.LinkOptions,
    has_ifuncs: bool,
    has_size_relocations: bool,
) model.Error!u64 {
    var state = InputLinkHashState.init(options, has_ifuncs, has_size_relocations);
    try state.updateAlloc(allocator, object);
    return state.final();
}

pub fn selectionHashForInput(allocator: Allocator, input: model.Input) model.Error!u64 {
    var parsed = archive.parseDetailed(allocator, input) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return incremental.hashBytes(input.bytes),
    };
    defer parsed.deinit(allocator);
    return structuralSelectionHash(parsed);
}

pub fn structuralSelectionHash(parsed: archive.ParsedArchive) u64 {
    var hasher = std.hash.Wyhash.init(0x544c445241524348);
    hashU8(&hasher, if (parsed.has_symbol_index) 1 else 0);
    hashU64(&hasher, parsed.symbol_index.len);
    for (parsed.symbol_index) |entry| {
        hashBytes(&hasher, entry.name);
        hashU64(&hasher, memberOrdinalByOffset(parsed.members, entry.member_offset) orelse std.math.maxInt(u64));
    }
    hashU64(&hasher, parsed.members.len);
    for (parsed.members) |member| hashBytes(&hasher, member.name);
    return hasher.final();
}

fn memberOrdinalByOffset(members: []const archive.Member, offset: u64) ?u64 {
    var low: usize = 0;
    var high: usize = members.len;
    while (low < high) {
        const middle = low + (high - low) / 2;
        const member_offset = members[middle].header_offset;
        if (member_offset == offset) return @intCast(middle);
        if (offset < member_offset) {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    return null;
}

const InputLinkHashState = struct {
    hasher: std.hash.Wyhash,
    count: u64,
    options: model.LinkOptions,
    has_ifuncs: bool,
    has_size_relocations: bool,

    fn init(options: model.LinkOptions, has_ifuncs: bool, has_size_relocations: bool) InputLinkHashState {
        return .{
            .hasher = std.hash.Wyhash.init(0x544c4452494e5055),
            .count = 0,
            .options = options,
            .has_ifuncs = has_ifuncs,
            .has_size_relocations = has_size_relocations,
        };
    }

    fn update(self: *InputLinkHashState, object: ObjectFile) model.Error!void {
        hashBytes(&self.hasher, object.name);
        hashU64(&self.hasher, try linkageHashWithOptions(object, self.options, self.has_ifuncs, self.has_size_relocations));
        self.count += 1;
    }

    fn updateAlloc(self: *InputLinkHashState, allocator: Allocator, object: ObjectFile) model.Error!void {
        hashBytes(&self.hasher, object.name);
        hashU64(&self.hasher, try linkageHashWithOptionsAlloc(allocator, object, self.options, self.has_ifuncs, self.has_size_relocations));
        self.count += 1;
    }

    fn final(self: *InputLinkHashState) u64 {
        hashU64(&self.hasher, self.count);
        return self.hasher.final();
    }
};

const EhFrameSectionSummary = struct {
    output_size: u64,
    header_entry_count: u64,
};

fn ehFrameSectionSummary(bytes: []const u8, relocations: []const Rela) model.Error!EhFrameSectionSummary {
    var cursor = ehframe.record.Cursor.init(relocations);
    var offset: u64 = 0;
    var output_size: u64 = 0;
    var header_entry_count: u64 = 0;
    while (try ehframe.record.read(bytes, offset)) |entry| : (offset = entry.end()) {
        if (entry.kind == .fde and cursor.at(entry.initialLocationOffset()) != null) {
            header_entry_count += 1;
        }
        output_size += entry.size;
        if (entry.kind == .terminator) break;
    }
    return .{
        .output_size = output_size,
        .header_entry_count = header_entry_count,
    };
}

fn hashSectionsWithOptions(
    hasher: *std.hash.Wyhash,
    object: ObjectFile,
    options: model.LinkOptions,
) model.Error!void {
    const bucket_mode = bucket.isBucketMode(options);
    if (!bucket_mode) {
        hashU64(hasher, object.sections.len);
        for (object.sections, 0..) |section, section_index| {
            const name = try sectionName(object, section_index);
            hashBytes(hasher, name);
            hashU32(hasher, section.section_type);
            hashU64(hasher, section.flags);
            hashU64(hasher, section.size);
            hashU32(hasher, section.link);
            hashU32(hasher, section.info);
            hashU64(hasher, section.alignment);
            hashU64(hasher, section.entry_size);
            if (!bucket.patchablePayloadSection(section, name)) hashBytes(hasher, try sectionBytes(object.bytes, section));
        }
        return;
    }
    var kept_count: u64 = 0;
    for (object.sections, 0..) |section, section_index| {
        if (try bucket.isMetadataOnlySection(object, section_index, section, options)) continue;
        kept_count += 1;
        const name = try sectionName(object, section_index);
        hashU64(hasher, section_index);
        hashBytes(hasher, name);
        hashU32(hasher, section.section_type);
        hashU64(hasher, section.flags);
        hashU32(hasher, section.link);
        hashU32(hasher, section.info);
        hashU64(hasher, section.alignment);
        hashU64(hasher, section.entry_size);
        if (bucket.isStrippedDebugSection(object, section_index, options)) {
            hashU8(hasher, 6);
            continue;
        }
        if (bucket.isBucketPatchableSection(object, section_index, section, name)) {
            hashU8(hasher, 1);
            hashU64(hasher, reserve.contribution(section.size, @max(section.alignment, 1), options));
            continue;
        }
        if (bucket.isBucketDebugSection(section, name, options)) {
            hashU8(hasher, 2);
            hashU64(hasher, reserve.bucketSize(section.size, @max(section.alignment, 1), options.incremental_reserve_quantum));
            continue;
        }
        if (bucket.isBucketEhFrameSection(object, section_index, section, options)) {
            const eh_summary = try ehFrameSectionSummary(
                try sectionBytes(object.bytes, section),
                object.relocationsForSection(section_index),
            );
            hashU8(hasher, 3);
            hashU64(hasher, reserve.bucketSize(eh_summary.output_size, ehframe.record.alignment, options.incremental_reserve_quantum));
            if (options.eh_frame_header) hashU64(hasher, eh_summary.header_entry_count);
            continue;
        }
        hashU8(hasher, 0);
        hashU64(hasher, section.size);
        if (!bucket.patchablePayloadSection(section, name)) hashBytes(hasher, try sectionBytes(object.bytes, section));
    }
    hashU64(hasher, kept_count);
}

fn hashSymbolsWithOptions(
    hasher: *std.hash.Wyhash,
    object: ObjectFile,
    options: model.LinkOptions,
    has_size_relocations: bool,
) model.Error!void {
    const bucket_mode = bucket.isBucketMode(options);
    hashU64(hasher, object.symbols.len);
    for (object.symbols) |symbol| {
        hashBytes(hasher, symbol.name);
        hashU8(hasher, symbol.info);
        hashU8(hasher, symbol.other);
        hashU32(hasher, symbol.section_index);
        hashU8(hasher, @intFromBool(symbol.extended_section));
        hashU64(hasher, symbol.value);
        if (bucket_mode and !has_size_relocations and bucket.symbolSizeRelaxable(object, symbol)) {
            hashU8(hasher, 1);
        } else {
            hashU8(hasher, 0);
            hashU64(hasher, symbol.size);
        }
    }
}

fn hashRelocationsWithOptions(
    hasher: *std.hash.Wyhash,
    object: ObjectFile,
    options: model.LinkOptions,
    has_ifuncs: bool,
) model.Error!void {
    if (!bucket.isBucketMode(options)) {
        hashU64(hasher, object.relocation_count);
        for (object.section_relocations) |rels| {
            for (rels) |entry| {
                hashU64(hasher, entry.offset);
                hashU64(hasher, entry.info);
                hashI64(hasher, entry.addend);
            }
        }
        return;
    }
    var kept_count: u64 = 0;
    for (object.sections, 0..) |section, section_index| {
        if (try bucket.isMetadataOnlySection(object, section_index, section, options)) continue;
        kept_count += 1;
        const rels = object.relocationsForSection(section_index);
        if (!try bucket.relocationsRelaxableForSection(object, section_index, options)) {
            hashU8(hasher, 0);
            hashU64(hasher, section_index);
            hashRelocations(hasher, rels);
            continue;
        }
        hashU8(hasher, 1);
        hashU64(hasher, section_index);
        hashU8(hasher, @intFromBool(bucket.sectionHasSizeRelocation(object.machine, rels)));
        if (options.gc_sections or has_ifuncs) {
            var seen: [256]u32 = undefined;
            var seen_len: usize = 0;
            var overflowed = false;
            for (rels) |entry| {
                if (relocation.isNone(entry)) continue;
                const sym_idx = entry.symbolIndex();
                var duplicate = false;
                for (seen[0..seen_len]) |prev| {
                    if (prev == sym_idx) {
                        duplicate = true;
                        break;
                    }
                }
                if (duplicate) continue;
                if (seen_len == seen.len) {
                    overflowed = true;
                    break;
                }
                seen[seen_len] = sym_idx;
                seen_len += 1;
            }
            if (overflowed) {
                hashU8(hasher, 2);
                hashRelocations(hasher, rels);
            } else {
                hashU8(hasher, 1);
                hashU64(hasher, seen_len);
                for (seen[0..seen_len]) |sym_idx| hashU32(hasher, sym_idx);
            }
        }
    }
    hashU64(hasher, kept_count);
}

fn hashRelocations(hasher: *std.hash.Wyhash, relocations: []const Rela) void {
    hashU64(hasher, relocations.len);
    for (relocations) |entry| {
        hashU64(hasher, entry.offset);
        hashU64(hasher, entry.info);
        hashI64(hasher, entry.addend);
    }
}

fn hashSectionsWithTags(
    hasher: *std.hash.Wyhash,
    object: ObjectFile,
    options: model.LinkOptions,
    tags: []const SectionBucketTag,
) model.Error!void {
    var kept_count: u64 = 0;
    for (object.sections, tags, 0..) |section, tag, section_index| {
        if (tag == .metadata) continue;
        kept_count += 1;
        const name = try sectionName(object, section_index);
        hashU64(hasher, section_index);
        hashBytes(hasher, name);
        hashU32(hasher, section.section_type);
        hashU64(hasher, section.flags);
        hashU32(hasher, section.link);
        hashU32(hasher, section.info);
        hashU64(hasher, section.alignment);
        hashU64(hasher, section.entry_size);
        switch (tag) {
            .stripped_debug => hashU8(hasher, 6),
            .patchable => {
                hashU8(hasher, 1);
                hashU64(hasher, reserve.contribution(section.size, @max(section.alignment, 1), options));
            },
            .debug => {
                hashU8(hasher, 2);
                hashU64(hasher, reserve.bucketSize(section.size, @max(section.alignment, 1), options.incremental_reserve_quantum));
            },
            .eh_frame => {
                const eh_summary = try ehFrameSectionSummary(
                    try sectionBytes(object.bytes, section),
                    object.relocationsForSection(section_index),
                );
                hashU8(hasher, 3);
                hashU64(hasher, reserve.bucketSize(eh_summary.output_size, ehframe.record.alignment, options.incremental_reserve_quantum));
                if (options.eh_frame_header) hashU64(hasher, eh_summary.header_entry_count);
            },
            .normal => {
                hashU8(hasher, 0);
                hashU64(hasher, section.size);
                if (!bucket.patchablePayloadSection(section, name)) hashBytes(hasher, try sectionBytes(object.bytes, section));
            },
            .metadata => unreachable,
        }
    }
    hashU64(hasher, kept_count);
}

fn hashSymbolsWithTags(
    hasher: *std.hash.Wyhash,
    object: ObjectFile,
    has_size_relocations: bool,
    tags: []const SectionBucketTag,
) model.Error!void {
    hashU64(hasher, object.symbols.len);
    for (object.symbols) |symbol| {
        hashBytes(hasher, symbol.name);
        hashU8(hasher, symbol.info);
        hashU8(hasher, symbol.other);
        hashU32(hasher, symbol.section_index);
        hashU8(hasher, @intFromBool(symbol.extended_section));
        hashU64(hasher, symbol.value);
        const relaxable = if (symbol.definedSectionIndex(tags.len)) |section_index|
            !has_size_relocations and tags[section_index] == .patchable
        else
            false;
        if (relaxable) {
            hashU8(hasher, 1);
        } else {
            hashU8(hasher, 0);
            hashU64(hasher, symbol.size);
        }
    }
}

fn hashRelocationsWithTags(
    hasher: *std.hash.Wyhash,
    object: ObjectFile,
    options: model.LinkOptions,
    has_ifuncs: bool,
    tags: []const SectionBucketTag,
) model.Error!void {
    var kept_count: u64 = 0;
    for (tags, 0..) |tag, section_index| {
        if (tag == .metadata) continue;
        kept_count += 1;
        const rels = object.relocationsForSection(section_index);
        if (!tag.relocationsRelaxable()) {
            hashU8(hasher, 0);
            hashU64(hasher, section_index);
            hashRelocations(hasher, rels);
            continue;
        }
        hashU8(hasher, 1);
        hashU64(hasher, section_index);
        hashU8(hasher, @intFromBool(bucket.sectionHasSizeRelocation(object.machine, rels)));
        if (options.gc_sections or has_ifuncs) {
            var seen: [256]u32 = undefined;
            var seen_len: usize = 0;
            var overflowed = false;
            for (rels) |entry| {
                if (relocation.isNone(entry)) continue;
                const sym_idx = entry.symbolIndex();
                var duplicate = false;
                for (seen[0..seen_len]) |prev| {
                    if (prev == sym_idx) {
                        duplicate = true;
                        break;
                    }
                }
                if (duplicate) continue;
                if (seen_len == seen.len) {
                    overflowed = true;
                    break;
                }
                seen[seen_len] = sym_idx;
                seen_len += 1;
            }
            if (overflowed) {
                hashU8(hasher, 2);
                hashRelocations(hasher, rels);
            } else {
                hashU8(hasher, 1);
                hashU64(hasher, seen_len);
                for (seen[0..seen_len]) |sym_idx| hashU32(hasher, sym_idx);
            }
        }
    }
    hashU64(hasher, kept_count);
}

fn hashGotEntryNeedsWithOptions(
    hasher: *std.hash.Wyhash,
    object: ObjectFile,
    options: model.LinkOptions,
) void {
    if (!bucket.isBucketMode(options)) {
        hashGotEntryNeeds(hasher, object);
        return;
    }
    var count: u64 = 0;
    for (0..object.sections.len) |section_index| {
        const rels = object.relocationsForSection(section_index);
        if (rels.len == 0) continue;
        var seen: [256]u32 = undefined;
        var seen_len: usize = 0;
        var overflowed = false;
        for (rels) |entry| {
            if (!got.needsEntry(object, section_index, entry)) continue;
            const sym_idx = entry.symbolIndex();
            var duplicate = false;
            for (seen[0..seen_len]) |prev| {
                if (prev == sym_idx) {
                    duplicate = true;
                    break;
                }
            }
            if (duplicate) continue;
            if (seen_len == seen.len) {
                overflowed = true;
                break;
            }
            seen[seen_len] = sym_idx;
            seen_len += 1;
        }
        if (overflowed) {
            for (rels) |entry| {
                if (!got.needsEntry(object, section_index, entry)) continue;
                hashU64(hasher, section_index);
                hashU64(hasher, entry.offset);
                hashU32(hasher, entry.symbolIndex());
                count += 1;
            }
        } else {
            for (seen[0..seen_len]) |sym_idx| {
                hashU64(hasher, section_index);
                hashU32(hasher, sym_idx);
                count += 1;
            }
        }
    }
    hashU64(hasher, count);
}

fn hashGotEntryNeeds(hasher: *std.hash.Wyhash, object: ObjectFile) void {
    var count: u64 = 0;
    for (0..object.sections.len) |section_index| {
        for (object.relocationsForSection(section_index)) |entry| {
            if (!got.needsEntry(object, section_index, entry)) continue;
            hashU64(hasher, section_index);
            hashU64(hasher, entry.offset);
            count += 1;
        }
    }
    hashU64(hasher, count);
}

pub fn hashBytes(hasher: *std.hash.Wyhash, bytes: []const u8) void {
    hashU64(hasher, bytes.len);
    hasher.update(bytes);
}

pub fn hashU8(hasher: *std.hash.Wyhash, value: u8) void {
    hasher.update(&.{value});
}

pub fn hashU32(hasher: *std.hash.Wyhash, value: u32) void {
    var bytes: [4]u8 = undefined;
    std.mem.writeInt(u32, &bytes, value, .little);
    hasher.update(&bytes);
}

pub fn hashU64(hasher: *std.hash.Wyhash, value: anytype) void {
    var bytes: [8]u8 = undefined;
    std.mem.writeInt(u64, &bytes, @intCast(value), .little);
    hasher.update(&bytes);
}

pub fn hashI64(hasher: *std.hash.Wyhash, value: i64) void {
    var bytes: [8]u8 = undefined;
    std.mem.writeInt(i64, &bytes, value, .little);
    hasher.update(&bytes);
}
