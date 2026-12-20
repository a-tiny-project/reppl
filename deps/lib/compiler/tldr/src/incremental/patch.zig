const std = @import("std");
const incremental = @import("root.zig");

const Allocator = std.mem.Allocator;
const ContributionKind = incremental.ContributionKind;
const ContributionRecord = incremental.ContributionRecord;
const Manifest = incremental.Manifest;

pub const ReplacementContribution = struct {
    input_name: []const u8,
    input_index: usize,
    kind: ContributionKind,
    name: []const u8,
    ordinal: u32,
    size: u64,
    alignment: u64,
    output_section_name: ?[]const u8 = null,
    address: ?u64 = null,
    file_offset: ?u64 = null,
    reserved_size: ?u64 = null,
    payload: []const u8 = &.{},
    payload_owned: bool = false,
    unchanged: bool = false,
    padding_byte: u8 = 0,
    manifest_index: ?usize = null,
    content_hash: u64 = 0,
};

pub const FileRange = struct {
    offset: usize,
    len: usize,
};

pub fn replacementFileRange(record: ContributionRecord, replacement: ReplacementContribution) ?FileRange {
    if (replacement.unchanged) return null;
    if (record.file_size == 0 and replacement.payload.len == 0) return null;
    const offset = std.math.cast(usize, record.file_offset) orelse return null;
    const len = std.math.cast(usize, record.reserved_size) orelse return null;
    if (len == 0) return null;
    return .{ .offset = offset, .len = len };
}

pub fn freeReplacementContributions(allocator: Allocator, replacements: []const ReplacementContribution) void {
    for (replacements) |replacement| {
        if (replacement.payload_owned) allocator.free(replacement.payload);
    }
    if (replacements.len != 0) allocator.free(replacements);
}

pub const MemberHashUpdate = struct {
    member_index: usize,
    hash: u64,
};

pub const MetadataU64Patch = struct {
    file_offset: u64,
    value: u64,
};

pub const SectionSizeUpdate = struct {
    section_index: usize,
    size: u64,
};

pub const SymtabSizeUpdate = struct {
    symtab_index: usize,
    symbol_size: u64,
};

pub const EhFrameHdrRange = struct {
    address_start: u64,
    address_end: u64,
};

pub const EhFrameHdrEntry = struct {
    start_ip_rel: i32,
    fde_rel: i32,
};

pub const EhFrameHdrPatch = struct {
    file_offset: u64 = 0,
    address: u64 = 0,
    byte_len: u64 = 0,
    replaced_ranges: []const EhFrameHdrRange = &.{},
    entries: []const EhFrameHdrEntry = &.{},

    pub fn isActive(self: EhFrameHdrPatch) bool {
        return self.byte_len != 0 and self.replaced_ranges.len != 0;
    }

    pub fn deinit(self: EhFrameHdrPatch, allocator: Allocator) void {
        if (self.replaced_ranges.len != 0) allocator.free(self.replaced_ranges);
        if (self.entries.len != 0) allocator.free(self.entries);
    }
};

pub const DirectRelinkEvidence = struct {
    replacements: []const ReplacementContribution = &.{},
    member_updates: []const MemberHashUpdate = &.{},
    metadata_u64_patches: []const MetadataU64Patch = &.{},
    section_size_updates: []const SectionSizeUpdate = &.{},
    symtab_size_updates: []const SymtabSizeUpdate = &.{},
    eh_frame_hdr_patch: EhFrameHdrPatch = .{},
    inputs_proven: bool = false,

    pub fn deinit(self: DirectRelinkEvidence, allocator: Allocator) void {
        freeReplacementContributions(allocator, self.replacements);
        if (self.member_updates.len != 0) allocator.free(self.member_updates);
        if (self.metadata_u64_patches.len != 0) allocator.free(self.metadata_u64_patches);
        if (self.section_size_updates.len != 0) allocator.free(self.section_size_updates);
        if (self.symtab_size_updates.len != 0) allocator.free(self.symtab_size_updates);
        self.eh_frame_hdr_patch.deinit(allocator);
    }
};

pub fn applyMetadataU64Patches(
    image: []u8,
    patches: []const MetadataU64Patch,
) PatchApplyError!void {
    for (patches) |entry| {
        const offset = std.math.cast(usize, entry.file_offset) orelse return error.PatchRangeOutOfBounds;
        if (offset > image.len or 8 > image.len - offset) return error.PatchRangeOutOfBounds;
        std.mem.writeInt(u64, image[offset..][0..8], entry.value, .little);
    }
}

const EhFrameHdrTableContext = struct {
    bytes: []u8,

    pub fn lessThan(ctx: EhFrameHdrTableContext, a: usize, b: usize) bool {
        const a_off = a * 8;
        const b_off = b * 8;
        const a_ip = std.mem.readInt(i32, ctx.bytes[a_off..][0..4], .little);
        const b_ip = std.mem.readInt(i32, ctx.bytes[b_off..][0..4], .little);
        if (a_ip != b_ip) return a_ip < b_ip;
        const a_fde = std.mem.readInt(i32, ctx.bytes[a_off + 4 ..][0..4], .little);
        const b_fde = std.mem.readInt(i32, ctx.bytes[b_off + 4 ..][0..4], .little);
        return a_fde < b_fde;
    }

    pub fn swap(ctx: EhFrameHdrTableContext, a: usize, b: usize) void {
        const a_off = a * 8;
        const b_off = b * 8;
        var tmp: [8]u8 = undefined;
        @memcpy(&tmp, ctx.bytes[a_off..][0..8]);
        @memcpy(ctx.bytes[a_off..][0..8], ctx.bytes[b_off..][0..8]);
        @memcpy(ctx.bytes[b_off..][0..8], &tmp);
    }
};

pub fn applyEhFrameHdrPatch(
    image: []u8,
    patch_data: EhFrameHdrPatch,
) PatchApplyError!void {
    if (!patch_data.isActive()) return;
    const start = std.math.cast(usize, patch_data.file_offset) orelse return error.PatchRangeOutOfBounds;
    const byte_len = std.math.cast(usize, patch_data.byte_len) orelse return error.PatchRangeOutOfBounds;
    if (byte_len < 12 or ((byte_len - 12) % 8) != 0) return error.PatchRangeOutOfBounds;
    if (start > image.len or byte_len > image.len - start) return error.PatchRangeOutOfBounds;
    const entry_count: usize = std.mem.readInt(u32, image[start + 8 ..][0..4], .little);
    if (12 + entry_count * 8 != byte_len) return error.PatchPayloadMismatch;

    const table = image[start + 12 ..][0 .. entry_count * 8];
    var next_new: usize = 0;
    for (0..entry_count) |index| {
        const slot_offset = index * 8;
        const fde_rel = std.mem.readInt(i32, table[slot_offset + 4 ..][0..4], .little);
        const fde_signed = @as(i128, @intCast(patch_data.address)) + @as(i128, fde_rel);
        if (fde_signed < 0) continue;
        const fde_address: u64 = std.math.cast(u64, fde_signed) orelse continue;
        var replaced = false;
        for (patch_data.replaced_ranges) |range| {
            if (fde_address >= range.address_start and fde_address < range.address_end) {
                replaced = true;
                break;
            }
        }
        if (!replaced) continue;
        if (next_new >= patch_data.entries.len) return error.PatchPayloadMismatch;
        const entry = patch_data.entries[next_new];
        next_new += 1;
        std.mem.writeInt(i32, table[slot_offset..][0..4], entry.start_ip_rel, .little);
        std.mem.writeInt(i32, table[slot_offset + 4 ..][0..4], entry.fde_rel, .little);
    }
    if (next_new != patch_data.entries.len) return error.PatchPayloadMismatch;
    std.sort.pdqContext(0, entry_count, EhFrameHdrTableContext{ .bytes = table });
}

pub const PatchDecision = enum {
    in_place,
    full_link,
};

pub const PatchBlocker = enum {
    missing_contribution,
    unpatchable_contribution,
    layout_changed,
    grew_past_reserve,
    alignment_increased,
};

pub const PatchPlan = struct {
    decision: PatchDecision,
    blocker: ?PatchBlocker = null,
    blocking_index: ?usize = null,
};

pub const PatchApplication = struct {
    plan: PatchPlan,
    contributions_written: usize = 0,
    bytes_written: usize = 0,
    zero_fill_bytes: usize = 0,
};

pub const PatchApplyError = error{
    PatchPayloadMismatch,
    PatchRangeOutOfBounds,
};

pub const ContributionMatch = struct {
    record: ContributionRecord,
    index: usize,
};

pub const ContributionCursor = struct {
    index: usize = 0,

    pub fn find(
        self: *ContributionCursor,
        manifest: Manifest,
        replacement: ReplacementContribution,
    ) ?ContributionMatch {
        const match = findContributionFrom(manifest, replacement, self.index) orelse
            findContributionFrom(manifest, replacement, 0) orelse return null;
        if (match.index >= self.index) self.index = match.index + 1;
        return match;
    }
};

const ContributionKey = struct {
    input_name: []const u8,
    input_index: usize,
    kind: ContributionKind,
    name: []const u8,
    ordinal: u32,

    fn fromRecord(manifest: Manifest, record: ContributionRecord) ContributionKey {
        return .{
            .input_name = manifest.string(record.input_name_id),
            .input_index = @intCast(record.input_index),
            .kind = record.kind,
            .name = manifest.string(record.name_id),
            .ordinal = record.ordinal,
        };
    }

    fn fromReplacement(replacement: ReplacementContribution) ContributionKey {
        return .{
            .input_name = replacement.input_name,
            .input_index = replacement.input_index,
            .kind = replacement.kind,
            .name = replacement.name,
            .ordinal = replacement.ordinal,
        };
    }
};

const ContributionKeyContext = struct {
    pub fn hash(_: ContributionKeyContext, key: ContributionKey) u64 {
        var hasher = std.hash.Wyhash.init(0);
        hasher.update(key.input_name);
        hasher.update(&.{0});
        var input_index_bytes: [@sizeOf(usize)]u8 = undefined;
        std.mem.writeInt(usize, &input_index_bytes, key.input_index, .little);
        hasher.update(&input_index_bytes);
        hasher.update(&.{0});
        hasher.update(&.{@backingInt(key.kind)});
        hasher.update(&.{0});
        hasher.update(key.name);
        hasher.update(&.{0});
        var ordinal_bytes: [4]u8 = undefined;
        std.mem.writeInt(u32, &ordinal_bytes, key.ordinal, .little);
        hasher.update(&ordinal_bytes);
        return hasher.final();
    }

    pub fn eql(_: ContributionKeyContext, a: ContributionKey, b: ContributionKey) bool {
        return a.kind == b.kind and
            a.ordinal == b.ordinal and
            a.input_index == b.input_index and
            std.mem.eql(u8, a.input_name, b.input_name) and
            std.mem.eql(u8, a.name, b.name);
    }
};

const contribution_key_context = ContributionKeyContext{};
const ContributionIndexMap = std.HashMapUnmanaged(ContributionKey, usize, ContributionKeyContext, 80);

const DuplicateContributionError = error{
    DuplicateContribution,
};

pub const IndexError = Allocator.Error || DuplicateContributionError;

pub const ContributionIndex = struct {
    map: ContributionIndexMap = .empty,

    pub fn init(allocator: Allocator, manifest: Manifest) IndexError!ContributionIndex {
        var index = ContributionIndex{};
        errdefer index.deinit(allocator);
        try index.map.ensureTotalCapacity(allocator, @intCast(manifest.contributions.len));
        for (manifest.contributions, 0..) |contribution, contribution_index| {
            const gop = index.map.getOrPutAssumeCapacityContext(
                ContributionKey.fromRecord(manifest, contribution),
                contribution_key_context,
            );
            if (gop.found_existing) return error.DuplicateContribution;
            gop.value_ptr.* = contribution_index;
        }
        return index;
    }

    pub fn initForReplacements(
        allocator: Allocator,
        manifest: Manifest,
        replacements: []const ReplacementContribution,
    ) IndexError!ContributionIndex {
        var index = ContributionIndex{};
        errdefer index.deinit(allocator);
        if (replacements.len == 0 or manifest.contributions.len == 0) return index;

        var max_input_index: usize = 0;
        for (manifest.contributions) |contribution| {
            max_input_index = @max(max_input_index, contribution.input_index);
        }
        var inputs = try std.DynamicBitSetUnmanaged.initEmpty(allocator, max_input_index + 1);
        defer inputs.deinit(allocator);
        for (replacements) |replacement| {
            if (replacement.input_index <= max_input_index) inputs.set(replacement.input_index);
        }

        var filtered: usize = 0;
        for (manifest.contributions) |contribution| {
            if (inputs.isSet(contribution.input_index)) filtered += 1;
        }
        if (filtered == 0) return index;

        try index.map.ensureTotalCapacity(allocator, @intCast(filtered));
        for (manifest.contributions, 0..) |contribution, contribution_index| {
            if (!inputs.isSet(contribution.input_index)) continue;
            const gop = index.map.getOrPutAssumeCapacityContext(
                ContributionKey.fromRecord(manifest, contribution),
                contribution_key_context,
            );
            if (gop.found_existing) return error.DuplicateContribution;
            gop.value_ptr.* = contribution_index;
        }
        return index;
    }

    pub fn deinit(self: *ContributionIndex, allocator: Allocator) void {
        self.map.deinit(allocator);
        self.* = .{};
    }

    pub fn contributionIndexForReplacement(self: ContributionIndex, replacement: ReplacementContribution) ?usize {
        return self.map.getContext(
            ContributionKey.fromReplacement(replacement),
            contribution_key_context,
        );
    }

    pub fn planContributionReplacement(
        self: ContributionIndex,
        manifest: Manifest,
        replacements: []const ReplacementContribution,
    ) PatchPlan {
        for (replacements, 0..) |replacement, replacement_index| {
            const contribution_index = directContributionIndex(manifest, replacement) orelse
                self.contributionIndexForReplacement(replacement) orelse return .{
                .decision = .full_link,
                .blocker = .missing_contribution,
                .blocking_index = replacement_index,
            };
            if (contribution_index >= manifest.contributions.len) {
                return .{
                    .decision = .full_link,
                    .blocker = .missing_contribution,
                    .blocking_index = replacement_index,
                };
            }
            const record = manifest.contributions[contribution_index];
            if (!contribution_key_context.eql(ContributionKey.fromRecord(manifest, record), ContributionKey.fromReplacement(replacement))) {
                return .{
                    .decision = .full_link,
                    .blocker = .missing_contribution,
                    .blocking_index = replacement_index,
                };
            }
            if (blockerForRecord(manifest, record, replacement, replacement_index)) |plan| {
                return plan;
            }
        }
        return .{ .decision = .in_place };
    }

    pub fn applyContributionReplacement(
        self: ContributionIndex,
        image: []u8,
        manifest: Manifest,
        replacements: []const ReplacementContribution,
    ) PatchApplyError!PatchApplication {
        var application = PatchApplication{
            .plan = self.planContributionReplacement(manifest, replacements),
        };
        if (application.plan.decision == .full_link) return application;
        for (replacements, 0..) |replacement, replacement_index| {
            if (replacement.unchanged) continue;
            const contribution_index = directContributionIndex(manifest, replacement) orelse
                self.contributionIndexForReplacement(replacement) orelse {
                application.plan = .{
                    .decision = .full_link,
                    .blocker = .missing_contribution,
                    .blocking_index = replacement_index,
                };
                return application;
            };
            if (contribution_index >= manifest.contributions.len) {
                application.plan = .{
                    .decision = .full_link,
                    .blocker = .missing_contribution,
                    .blocking_index = replacement_index,
                };
                return application;
            }
            try applyReplacementBytes(
                image,
                manifest.contributions[contribution_index],
                replacement,
                &application,
            );
        }
        return application;
    }

    pub fn applyContributionReplacementInPlace(
        self: ContributionIndex,
        image: []u8,
        manifest: Manifest,
        replacements: []const ReplacementContribution,
    ) PatchApplyError!PatchApplication {
        var application = PatchApplication{
            .plan = .{ .decision = .in_place },
        };
        for (replacements, 0..) |replacement, replacement_index| {
            if (replacement.unchanged) continue;
            const contribution_index = directContributionIndex(manifest, replacement) orelse
                self.contributionIndexForReplacement(replacement) orelse {
                application.plan = .{
                    .decision = .full_link,
                    .blocker = .missing_contribution,
                    .blocking_index = replacement_index,
                };
                return application;
            };
            if (contribution_index >= manifest.contributions.len) {
                application.plan = .{
                    .decision = .full_link,
                    .blocker = .missing_contribution,
                    .blocking_index = replacement_index,
                };
                return application;
            }
            try applyReplacementBytes(
                image,
                manifest.contributions[contribution_index],
                replacement,
                &application,
            );
        }
        return application;
    }
};

pub fn directContributionIndex(
    manifest: Manifest,
    replacement: ReplacementContribution,
) ?usize {
    const index = replacement.manifest_index orelse return null;
    if (index >= manifest.contributions.len) return null;
    if (!contributionMatchesReplacement(manifest, manifest.contributions[index], replacement)) return null;
    return index;
}

pub fn planContributionReplacement(
    manifest: Manifest,
    replacements: []const ReplacementContribution,
) PatchPlan {
    var cursor = ContributionCursor{};
    for (replacements, 0..) |replacement, replacement_index| {
        const record = if (directContributionIndex(manifest, replacement)) |direct_index|
            manifest.contributions[direct_index]
        else
            (cursor.find(manifest, replacement) orelse return .{
                .decision = .full_link,
                .blocker = .missing_contribution,
                .blocking_index = replacement_index,
            }).record;
        if (blockerForRecord(manifest, record, replacement, replacement_index)) |plan| {
            return plan;
        }
    }
    return .{ .decision = .in_place };
}

pub fn applyContributionReplacement(
    manifest: Manifest,
    image: []u8,
    replacements: []const ReplacementContribution,
) PatchApplyError!PatchApplication {
    const application = PatchApplication{
        .plan = planContributionReplacement(manifest, replacements),
    };
    if (application.plan.decision == .full_link) return application;
    return try applyPlannedContributionReplacement(manifest, image, replacements, application);
}

pub fn applyContributionReplacementInPlace(
    manifest: Manifest,
    image: []u8,
    replacements: []const ReplacementContribution,
) PatchApplyError!PatchApplication {
    const application = PatchApplication{
        .plan = .{ .decision = .in_place },
    };
    return try applyPlannedContributionReplacement(manifest, image, replacements, application);
}

fn applyPlannedContributionReplacement(
    manifest: Manifest,
    image: []u8,
    replacements: []const ReplacementContribution,
    accepted: PatchApplication,
) PatchApplyError!PatchApplication {
    var application = accepted;
    var cursor = ContributionCursor{};
    for (replacements, 0..) |replacement, replacement_index| {
        if (replacement.unchanged) continue;
        const record = if (directContributionIndex(manifest, replacement)) |direct_index|
            manifest.contributions[direct_index]
        else
            (cursor.find(manifest, replacement) orelse {
                application.plan = .{
                    .decision = .full_link,
                    .blocker = .missing_contribution,
                    .blocking_index = replacement_index,
                };
                return application;
            }).record;
        try applyReplacementBytes(image, record, replacement, &application);
    }
    return application;
}

fn findContributionFrom(
    manifest: Manifest,
    replacement: ReplacementContribution,
    start_index: usize,
) ?ContributionMatch {
    var contribution_index = start_index;
    while (contribution_index < manifest.contributions.len) : (contribution_index += 1) {
        const contribution = manifest.contributions[contribution_index];
        if (!contributionMatchesReplacement(manifest, contribution, replacement)) continue;
        return .{
            .record = contribution,
            .index = contribution_index,
        };
    }
    return null;
}

fn contributionMatchesReplacement(
    manifest: Manifest,
    contribution: ContributionRecord,
    replacement: ReplacementContribution,
) bool {
    return contribution.kind == replacement.kind and
        contribution.ordinal == replacement.ordinal and
        contribution.input_index == replacement.input_index and
        std.mem.eql(u8, manifest.string(contribution.input_name_id), replacement.input_name) and
        std.mem.eql(u8, manifest.string(contribution.name_id), replacement.name);
}

fn blockerForRecord(
    manifest: Manifest,
    record: ContributionRecord,
    replacement: ReplacementContribution,
    replacement_index: usize,
) ?PatchPlan {
    if (replacement.unchanged) return null;
    if (record.file_size != record.size and !(record.file_size == 0 and replacement.payload.len == 0)) {
        return .{
            .decision = .full_link,
            .blocker = .unpatchable_contribution,
            .blocking_index = replacement_index,
        };
    }
    if (replacement.output_section_name) |output_section_name| {
        if (!std.mem.eql(u8, manifest.string(record.output_section_name_id), output_section_name)) {
            return .{
                .decision = .full_link,
                .blocker = .layout_changed,
                .blocking_index = replacement_index,
            };
        }
    }
    if (replacement.address) |address| {
        if (record.address != address) {
            return .{
                .decision = .full_link,
                .blocker = .layout_changed,
                .blocking_index = replacement_index,
            };
        }
    }
    if (replacement.file_offset) |file_offset| {
        if (record.file_offset != file_offset) {
            return .{
                .decision = .full_link,
                .blocker = .layout_changed,
                .blocking_index = replacement_index,
            };
        }
    }
    if (replacement.reserved_size) |reserved_size| {
        if (record.reserved_size != reserved_size) {
            return .{
                .decision = .full_link,
                .blocker = .layout_changed,
                .blocking_index = replacement_index,
            };
        }
    }
    if (@max(replacement.alignment, 1) > @max(record.alignment, 1)) {
        return .{
            .decision = .full_link,
            .blocker = .alignment_increased,
            .blocking_index = replacement_index,
        };
    }
    if (replacement.size > record.reserved_size) {
        return .{
            .decision = .full_link,
            .blocker = .grew_past_reserve,
            .blocking_index = replacement_index,
        };
    }
    return null;
}

fn applyReplacementBytes(
    image: []u8,
    record: ContributionRecord,
    replacement: ReplacementContribution,
    application: *PatchApplication,
) PatchApplyError!void {
    if (replacement.unchanged) return;
    const size = std.math.cast(usize, replacement.size) orelse return error.PatchRangeOutOfBounds;
    if (record.file_size == 0 and replacement.payload.len == 0) {
        if (size > record.reserved_size) return error.PatchRangeOutOfBounds;
        if (record.size != 0) application.contributions_written += 1;
        return;
    }
    if (record.file_size != record.size) return error.PatchPayloadMismatch;

    const start = std.math.cast(usize, record.file_offset) orelse return error.PatchRangeOutOfBounds;
    const reserve = std.math.cast(usize, record.reserved_size) orelse return error.PatchRangeOutOfBounds;
    if (replacement.payload.len != size) return error.PatchPayloadMismatch;
    if (start > image.len or reserve > image.len - start) return error.PatchRangeOutOfBounds;
    if (size > reserve) return error.PatchRangeOutOfBounds;
    var wrote = false;
    const payload = image[start..][0..size];
    if (size != 0 and !std.mem.eql(u8, payload, replacement.payload)) {
        @memcpy(payload, replacement.payload);
        application.bytes_written += size;
        wrote = true;
    }
    const zero_fill = reserve - size;
    const zero_fill_payload = image[start + size ..][0..zero_fill];
    const fill_byte = replacement.padding_byte;
    if (zero_fill != 0 and !allEqualByte(zero_fill_payload, fill_byte)) {
        @memset(zero_fill_payload, fill_byte);
        application.zero_fill_bytes += zero_fill;
        wrote = true;
    }
    if (wrote) application.contributions_written += 1;
}

fn allEqualByte(bytes: []const u8, expected: u8) bool {
    for (bytes) |byte| {
        if (byte != expected) return false;
    }
    return true;
}
