const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const relocation_counts_mod = @import("count.zig");
const relocation_model = @import("model.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const parallel = root.parallel;
const format = elf.format;
const rela_size = format.rela_size;
const native_endian = format.native_endian;
const parallel_relocation_threshold = format.parallel_relocation_threshold;
const relocations_per_worker = format.relocations_per_worker;
const SectionHeader = format.SectionHeader;
const Rela = format.Rela;
const sectionBytes = format.sectionBytes;
const readU64 = format.readU64;
const ObjectParseOptions = relocation_model.ObjectParseOptions;
const RelocationCounts = relocation_model.RelocationCounts;
const ParsedRelocations = relocation_model.ParsedRelocations;
const relocationSectionSkipped = relocation_counts_mod.relocationSectionSkipped;
const relocationSectionAllNone = relocation_counts_mod.relocationSectionAllNone;

const RelocationDecodeJob = struct {
    rela_bytes: []const u8,
    rela_count: usize,
    output_base: usize,
    flat_start: usize,
};

const ParallelDecodeContext = struct {
    jobs: []const RelocationDecodeJob,
    relocations: []Rela,
};

fn decodeRelocationRange(job: RelocationDecodeJob, relocations: []Rela, lo: usize, hi: usize) void {
    if (native_endian == .little) {
        const out = relocations[job.output_base + lo ..][0 .. hi - lo];
        const bytes_start = lo * rela_size;
        const bytes_end = hi * rela_size;
        @memcpy(std.mem.sliceAsBytes(out), job.rela_bytes[bytes_start..bytes_end]);
        return;
    }

    var index = lo;
    while (index < hi) : (index += 1) {
        const raw = job.rela_bytes[index * rela_size ..][0..rela_size];
        relocations[job.output_base + index] = .{
            .offset = readU64(raw, 0),
            .info = readU64(raw, 8),
            .addend = @bitCast(readU64(raw, 16)),
        };
    }
}

fn firstRelocationJobIndex(jobs: []const RelocationDecodeJob, start: usize) usize {
    var lo: usize = 0;
    var hi: usize = jobs.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (jobs[mid].flat_start + jobs[mid].rela_count <= start) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

fn decodeRelocationChunk(context: *ParallelDecodeContext, worker: usize, start: usize, end: usize) void {
    _ = worker;
    const first = firstRelocationJobIndex(context.jobs, start);
    for (context.jobs[first..]) |job| {
        if (job.flat_start >= end) break;
        const job_end = job.flat_start + job.rela_count;
        const lo = if (start > job.flat_start) start - job.flat_start else 0;
        const hi = if (end < job_end) end - job.flat_start else job.rela_count;
        decodeRelocationRange(job, context.relocations, lo, hi);
    }
}

pub fn parseRelocationsBySection(
    allocator: Allocator,
    bytes: []const u8,
    sections: []const SectionHeader,
    section_names: []const u8,
    relocation_counts: RelocationCounts,
    parse_options: ObjectParseOptions,
) model.Error!ParsedRelocations {
    if (relocation_counts.counts.len == 0) return .{};

    var relocation_count: usize = 0;
    for (relocation_counts.counts) |count| {
        if (count > std.math.maxInt(usize) - relocation_count) return error.InvalidObject;
        relocation_count += count;
    }
    if (relocation_count == 0) return .{};

    const section_relocations = try allocator.alloc([]const Rela, sections.len);
    errdefer allocator.free(section_relocations);

    if (try tryBorrowRelocationSections(
        bytes,
        sections,
        section_names,
        relocation_counts,
        relocation_count,
        parse_options,
        section_relocations,
    )) {
        return .{
            .owned_relocations = &.{},
            .owned = false,
            .total_count = relocation_count,
            .sections = section_relocations,
        };
    }

    const relocations = try allocator.alloc(Rela, relocation_count);
    errdefer allocator.free(relocations);

    const section_starts = try allocator.alloc(usize, sections.len);
    defer allocator.free(section_starts);
    var cursor: usize = 0;
    for (section_relocations, section_starts, 0..) |*slot, *start_out, section_index| {
        const count = relocation_counts.counts[section_index];
        start_out.* = cursor;
        slot.* = relocations[cursor..][0..count];
        cursor += count;
    }
    std.debug.assert(cursor == relocation_count);

    var jobs = std.ArrayListUnmanaged(RelocationDecodeJob).empty;
    defer jobs.deinit(allocator);

    var flat_total: usize = 0;
    for (sections) |section| {
        if (section.section_type != std.elf.SHT_RELA) continue;
        if (try relocationSectionSkipped(section, sections, section_names, parse_options)) continue;
        if (section.size == 0) continue;
        if (relocation_counts.counts[section.info] == 0) continue;
        const rela_bytes = try sectionBytes(bytes, section);
        if (relocationSectionAllNone(rela_bytes)) continue;
        const rela_count = rela_bytes.len / rela_size;
        const output_base = section_starts[section.info];
        section_starts[section.info] += rela_count;
        try jobs.append(allocator, .{
            .rela_bytes = rela_bytes,
            .rela_count = rela_count,
            .output_base = output_base,
            .flat_start = flat_total,
        });
        flat_total += rela_count;
    }

    const workers = if (flat_total >= parallel_relocation_threshold)
        parallel.chooseWorkers(
            flat_total,
            parallel.grainWorkers(parse_options.worker_budget, flat_total, relocations_per_worker),
        )
    else
        1;

    if (workers <= 1) {
        for (jobs.items) |job| decodeRelocationRange(job, relocations, 0, job.rela_count);
    } else {
        var context = ParallelDecodeContext{ .jobs = jobs.items, .relocations = relocations };
        parallel.forChunks(flat_total, workers, &context, decodeRelocationChunk);
    }

    return .{
        .owned_relocations = relocations,
        .owned = true,
        .total_count = relocation_count,
        .sections = section_relocations,
    };
}

fn tryBorrowRelocationSections(
    bytes: []const u8,
    sections: []const SectionHeader,
    section_names: []const u8,
    relocation_counts: RelocationCounts,
    relocation_count: usize,
    parse_options: ObjectParseOptions,
    section_relocations: [][]const Rela,
) model.Error!bool {
    if (native_endian != .little) return false;
    if (relocation_counts.duplicate_targets) return false;

    @memset(section_relocations, &.{});
    var borrowed_total: usize = 0;
    for (sections) |section| {
        if (section.section_type != std.elf.SHT_RELA) continue;
        if (try relocationSectionSkipped(section, sections, section_names, parse_options)) continue;
        if (section.size == 0) continue;
        if (relocation_counts.counts[section.info] == 0) continue;
        const rela_bytes = try sectionBytes(bytes, section);
        if (relocationSectionAllNone(rela_bytes)) continue;
        if (section_relocations[section.info].len != 0) return false;
        if (!std.mem.isAligned(@intFromPtr(rela_bytes.ptr), @alignOf(Rela))) return false;
        const slice: []const Rela = @alignCast(std.mem.bytesAsSlice(Rela, rela_bytes));
        section_relocations[section.info] = slice;
        borrowed_total += slice.len;
    }
    return borrowed_total == relocation_count;
}
