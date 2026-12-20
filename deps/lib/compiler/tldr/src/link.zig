const std = @import("std");
const model = @import("model.zig");
const object = @import("object.zig");
const parallel = @import("parallel.zig");
const trace = @import("trace.zig");
const formats = @import("formats/root.zig");
const incremental = @import("incremental/root.zig");

const Input = model.Input;
const LinkOptions = model.LinkOptions;
const Error = model.Error;
const LinkedImage = object.LinkedImage;

pub fn link(
    allocator: std.mem.Allocator,
    inputs: []const Input,
    options: LinkOptions,
) Error!LinkedImage {
    const phase = trace.scope("link");
    defer phase.end();
    parallel.assertBudget(options.max_link_jobs);
    for (inputs) |input| std.debug.assert(input.unread_size == null);
    if (options.diagnostics) |diagnostics| diagnostics.clear();
    try model.validateOptions(options);
    return switch (options.target.object_format) {
        .elf => try formats.elf.linkExecutable(allocator, inputs, options),
        .coff => {
            {
                const input_phase = trace.product(.input_discovery);
                defer input_phase.end();
                try formats.validateInputFormats(inputs, options);
            }
            return try formats.coff.linkExecutable(allocator, inputs, options);
        },
        .macho => {
            {
                const input_phase = trace.product(.input_discovery);
                defer input_phase.end();
                try formats.validateInputFormats(inputs, options);
            }
            return try formats.macho.linkExecutable(allocator, inputs, options);
        },
        .wasm => error.UnsupportedFormat,
    };
}

pub fn finishDirectIncrementalMetadataPatch(
    image: []u8,
    options: LinkOptions,
) Error!void {
    return finishDirectIncrementalMetadataPatchForRanges(image, null, options);
}

pub fn finishDirectIncrementalMetadataPatchForRanges(
    image: []u8,
    dirty_ranges: ?[]const incremental.FileRange,
    options: LinkOptions,
) Error!void {
    return switch (options.target.object_format) {
        .elf => try formats.elf.finishIncrementalMetadata(image, options),
        .macho => try formats.macho.finishIncrementalMetadataForRanges(
            image,
            dirty_ranges,
            options.macho_signature_identifier orelse "a.out",
        ),
        .coff => {},
        .wasm => error.UnsupportedFormat,
    };
}

pub fn applyDirectRelinkMetadata(
    image: []u8,
    evidence: incremental.DirectRelinkEvidence,
    options: LinkOptions,
) Error!void {
    return applyDirectRelinkMetadataForRanges(image, evidence, null, options);
}

pub fn applyDirectRelinkMetadataForRanges(
    image: []u8,
    evidence: incremental.DirectRelinkEvidence,
    dirty_ranges: ?[]const incremental.FileRange,
    options: LinkOptions,
) Error!void {
    incremental.applyMetadataU64Patches(image, evidence.metadata_u64_patches) catch return error.InvalidRange;
    incremental.applyEhFrameHdrPatch(image, evidence.eh_frame_hdr_patch) catch return error.InvalidRange;
    try finishDirectIncrementalMetadataPatchForRanges(image, dirty_ranges, options);
}

pub const MetadataPatchRange = struct {
    offset: usize,
    len: usize,
};

pub const MetadataPatchRanges = struct {
    items: [2]MetadataPatchRange = undefined,
    len: usize = 0,

    pub fn slice(self: *const MetadataPatchRanges) []const MetadataPatchRange {
        return self.items[0..self.len];
    }
};

pub fn incrementalBuildIdNoteRange(
    image: []const u8,
    options: LinkOptions,
) Error!?MetadataPatchRange {
    return switch (options.target.object_format) {
        .elf => {
            const range = (try formats.elf.buildIdNoteRange(image)) orelse return null;
            return .{ .offset = range.offset, .len = range.len };
        },
        .coff, .macho => null,
        .wasm => error.UnsupportedFormat,
    };
}

pub fn incrementalMetadataRanges(
    image: []const u8,
    options: LinkOptions,
) Error!MetadataPatchRanges {
    var result: MetadataPatchRanges = .{};
    switch (options.target.object_format) {
        .elf => {
            if (try formats.elf.buildIdNoteRange(image)) |range| {
                result.items[0] = .{ .offset = range.offset, .len = range.len };
                result.len = 1;
            }
        },
        .macho => {
            if (try formats.macho.locateIncrementalMetadata(image)) |meta| {
                result.items[0] = .{ .offset = meta.uuid.offset, .len = meta.uuid.len };
                result.items[1] = .{ .offset = meta.signature.offset, .len = meta.signature.len };
                result.len = 2;
            }
        },
        .coff => {},
        .wasm => return error.UnsupportedFormat,
    }
    return result;
}

pub fn directIncrementalEvidenceAlloc(
    allocator: std.mem.Allocator,
    manifest: incremental.Manifest,
    inputs: []const Input,
    input_changes: incremental.InputChanges,
    options: LinkOptions,
) Error!incremental.DirectRelinkEvidence {
    return switch (options.target.object_format) {
        .elf => try formats.elf.relink.directEvidenceAlloc(allocator, manifest, inputs, input_changes, options),
        .macho => try formats.macho.relink.directEvidenceAlloc(allocator, manifest, inputs, input_changes, options),
        .coff, .wasm => .{},
    };
}
