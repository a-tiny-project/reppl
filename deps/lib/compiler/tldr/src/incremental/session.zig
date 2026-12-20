const std = @import("std");
const builtin = @import("builtin");
const parent = @import("../root.zig");
const manifest = @import("manifest.zig");
const patch_module = @import("patch.zig");

const Allocator = std.mem.Allocator;
const model = parent.model;
const FileRange = patch_module.FileRange;
const PreparedState = manifest.PreparedState;
const OutputIdentity = manifest.Manifest.OutputIdentity;

const threads_supported = builtin.os.tag != .freestanding and builtin.os.tag != .wasi and !builtin.single_threaded;
pub const mmap_supported = builtin.os.tag == .linux or builtin.os.tag.isDarwin();
pub const write_run_gap_limit: usize = 4096;

var mapped_tmp_seq = std.atomic.Value(u64).init(0);

pub const RelinkOutcome = union(enum) {
    output_reused,
    patched_in_place,
    manifest_unreadable,
    output_changed,
    refused: Refusal,

    pub const Refusal = struct {
        decision: manifest.RelinkDecision,
        blocker: ?manifest.RelinkBlocker,
        inputs_proven: bool,
    };

    pub fn write(self: RelinkOutcome, writer: *std.Io.Writer) !void {
        switch (self) {
            .output_reused => try writer.writeAll("tldr relink: output reused\n"),
            .patched_in_place => try writer.writeAll("tldr relink: patched in place\n"),
            .output_changed => try writer.writeAll("tldr relink: whole link, output missing or changed\n"),
            .manifest_unreadable => try writer.writeAll("tldr relink: whole link, manifest unreadable\n"),
            .refused => |refusal| try writer.print("tldr relink: whole link, plan={s} blocker={s} inputs_proven={}\n", .{
                @tagName(refusal.decision),
                if (refusal.blocker) |blocker| @tagName(blocker) else "none",
                refusal.inputs_proven,
            }),
        }
    }
};

pub const MappedPatchOutput = struct {
    private_map: model.PrivateMap,
    mapping: []u8,
    identity: OutputIdentity,

    pub fn open(io: std.Io, cwd: std.Io.Dir, path: []const u8, mapper: model.PrivateMapper, expected: OutputIdentity) !?MappedPatchOutput {
        if (comptime !mmap_supported) return null;
        var file = cwd.openFile(io, path, .{}) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        defer file.close(io);
        const observed_ns = std.Io.Timestamp.now(io, .real).nanoseconds;
        const stat = try file.stat(io);
        if (stat.kind != .file or stat.size == 0 or stat.size != expected.size) return null;
        if (comptime std.Io.File.Permissions.has_executable_bit) {
            if (stat.permissions.toMode() & 0o111 == 0) return null;
        }
        const size = std.math.cast(usize, stat.size) orelse return error.FileTooBig;
        const private_map = try mapper(file, size);
        const bytes = private_map.raw[0..size];
        const identity = expected.verify(bytes, stat, observed_ns) orelse {
            private_map.unmap(private_map.raw);
            return null;
        };
        return .{ .private_map = private_map, .mapping = bytes, .identity = identity };
    }

    pub fn openOptional(io: std.Io, path: []const u8, mapper: model.PrivateMapper, expected: OutputIdentity) ?MappedPatchOutput {
        return open(io, std.Io.Dir.cwd(), path, mapper, expected) catch null;
    }

    pub fn deinit(self: *MappedPatchOutput) void {
        self.private_map.unmap(self.private_map.raw);
        self.* = undefined;
    }
};

pub const MappedOutputFile = struct {
    io: std.Io,
    cwd: std.Io.Dir,
    tmp_path: []u8,
    output_path: []const u8,
    sideline_path: []u8,
    file: std.Io.File,
    file_open: bool = true,
    active: bool = true,
    delivered: bool = false,
    sideline: ?Sideline = null,

    const Sideline = struct {
        unlink_thread: ?std.Thread = null,
    };

    pub const InitOptions = struct {
        create_parent_dir: bool = false,
        with_sideline: bool = false,
    };

    pub fn init(
        allocator: Allocator,
        io: std.Io,
        cwd: std.Io.Dir,
        output_path: []const u8,
        options: InitOptions,
    ) !MappedOutputFile {
        if (options.create_parent_dir) {
            if (std.fs.path.dirname(output_path)) |dir_name| {
                if (dir_name.len != 0) cwd.createDirPath(io, dir_name) catch {};
            }
        }
        const seq = mapped_tmp_seq.fetchAdd(1, .monotonic);
        var nonce_bytes: [8]u8 = undefined;
        io.random(&nonce_bytes);
        const nonce = std.mem.readInt(u64, &nonce_bytes, .little);
        const tmp_path = try std.fmt.allocPrint(allocator, "{s}.tldr.{x}.{d}.tmp", .{ output_path, nonce, seq });
        errdefer allocator.free(tmp_path);
        const sideline_path: []u8 = if (options.with_sideline)
            try std.fmt.allocPrint(allocator, "{s}.tldr.{x}.{d}.old", .{ output_path, nonce, seq })
        else
            &.{};
        errdefer if (sideline_path.len != 0) allocator.free(sideline_path);
        const file = try cwd.createFile(io, tmp_path, .{
            .read = true,
            .truncate = true,
        });
        return .{
            .io = io,
            .cwd = cwd,
            .tmp_path = tmp_path,
            .output_path = output_path,
            .sideline_path = sideline_path,
            .file = file,
        };
    }

    pub fn initOptional(allocator: Allocator, io: std.Io, output_path: []const u8) Allocator.Error!?MappedOutputFile {
        if (comptime !mmap_supported) return null;
        return init(allocator, io, std.Io.Dir.cwd(), output_path, .{ .create_parent_dir = true }) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
    }

    pub fn commitObserver(self: *MappedOutputFile) model.LinkCommitObserver {
        return .{ .context = self, .committed = onLinkCommitted };
    }

    fn onLinkCommitted(context: *anyopaque) void {
        const self: *MappedOutputFile = @ptrCast(@alignCast(context));
        if (self.sideline != null or self.sideline_path.len == 0) return;
        const stat = self.cwd.statFile(self.io, self.output_path, .{ .follow_symlinks = false }) catch return;
        switch (stat.kind) {
            .file, .sym_link => {},
            else => return,
        }
        self.cwd.rename(self.output_path, self.cwd, self.sideline_path, self.io) catch return;
        self.sideline = .{
            .unlink_thread = if (comptime threads_supported)
                std.Thread.spawn(.{}, unlinkSidelineFile, .{ self.io, self.cwd, self.sideline_path }) catch null
            else
                null,
        };
    }

    pub fn finish(self: *MappedOutputFile, io: std.Io, cwd: std.Io.Dir, perms: std.Io.File.Permissions) !void {
        if (self.file_open) {
            try self.file.setPermissions(io, perms);
            self.file.close(io);
            self.file_open = false;
        }
        try cwd.rename(self.tmp_path, cwd, self.output_path, io);
        self.active = false;
        self.deliver(io, cwd);
    }

    pub fn finishBestEffort(self: *MappedOutputFile, io: std.Io, perms: std.Io.File.Permissions) bool {
        if (self.file_open) {
            self.file.setPermissions(io, perms) catch {};
            self.file.close(io);
            self.file_open = false;
        }
        const cwd = std.Io.Dir.cwd();
        cwd.rename(self.tmp_path, cwd, self.output_path, io) catch return false;
        self.active = false;
        self.deliver(io, cwd);
        return true;
    }

    pub fn deliver(self: *MappedOutputFile, io: std.Io, cwd: std.Io.Dir) void {
        self.delivered = true;
        self.resolveSideline(io, cwd);
    }

    fn resolveSideline(self: *MappedOutputFile, io: std.Io, cwd: std.Io.Dir) void {
        const sideline = self.sideline orelse return;
        self.sideline = null;
        if (sideline.unlink_thread) |thread| {
            thread.join();
            return;
        }
        if (self.delivered) {
            cwd.deleteFile(io, self.sideline_path) catch {};
        } else {
            cwd.rename(self.sideline_path, cwd, self.output_path, io) catch {};
        }
    }

    pub fn deinit(self: *MappedOutputFile, allocator: Allocator, io: std.Io, cwd: std.Io.Dir) void {
        self.resolveSideline(io, cwd);
        if (self.file_open) {
            self.file.close(io);
            self.file_open = false;
        }
        if (self.active) {
            cwd.deleteFile(io, self.tmp_path) catch {};
            self.active = false;
        }
        if (self.tmp_path.len != 0) allocator.free(self.tmp_path);
        if (self.sideline_path.len != 0) allocator.free(self.sideline_path);
        self.tmp_path = &.{};
        self.sideline_path = &.{};
    }
};

fn unlinkSidelineFile(io: std.Io, cwd: std.Io.Dir, path: []const u8) void {
    cwd.deleteFile(io, path) catch {};
}

pub const CoveringRuns = struct {
    ranges: []const FileRange,
    limit: usize,
    index: usize = 0,

    pub fn init(ranges: []FileRange, limit: usize) CoveringRuns {
        std.mem.sort(FileRange, ranges, {}, startsBefore);
        return .{ .ranges = ranges, .limit = limit };
    }

    pub fn next(self: *CoveringRuns) ?FileRange {
        while (self.index < self.ranges.len) {
            const first = self.within(self.ranges[self.index]);
            self.index += 1;
            if (first.len == 0) continue;
            var end = first.offset + first.len;
            while (self.index < self.ranges.len) : (self.index += 1) {
                const following = self.within(self.ranges[self.index]);
                if (following.len == 0) continue;
                if (following.offset > end and following.offset - end > write_run_gap_limit) break;
                end = @max(end, following.offset + following.len);
            }
            return .{ .offset = first.offset, .len = end - first.offset };
        }
        return null;
    }

    fn within(self: CoveringRuns, range: FileRange) FileRange {
        if (range.offset >= self.limit) return .{ .offset = self.limit, .len = 0 };
        return .{ .offset = range.offset, .len = @min(range.len, self.limit - range.offset) };
    }

    fn startsBefore(_: void, left: FileRange, right: FileRange) bool {
        return left.offset < right.offset;
    }
};

pub fn writeCoveringRuns(
    io: std.Io,
    file: std.Io.File,
    image: []const u8,
    ranges: []FileRange,
) !void {
    var runs = CoveringRuns.init(ranges, image.len);
    while (runs.next()) |covering| {
        try file.writePositionalAll(io, image[covering.offset..][0..covering.len], covering.offset);
    }
}

pub fn writeMappedRanges(
    io: std.Io,
    cwd: std.Io.Dir,
    path: []const u8,
    image: []const u8,
    ranges: []FileRange,
) !void {
    var file = try cwd.openFile(io, path, .{ .mode = .write_only });
    defer file.close(io);
    try writeCoveringRuns(io, file, image, ranges);
    try cwd.setFilePermissions(io, path, .executable_file, .{});
}

pub fn writeMappedRangesOrAtomic(
    io: std.Io,
    path: []const u8,
    image: []const u8,
    ranges: []FileRange,
) bool {
    const cwd = std.Io.Dir.cwd();
    var file = cwd.openFile(io, path, .{ .mode = .write_only }) catch {
        return writeExecutableAtomic(io, path, image);
    };
    defer file.close(io);
    var runs = CoveringRuns.init(ranges, image.len);
    while (runs.next()) |covering| {
        file.writePositionalAll(io, image[covering.offset..][0..covering.len], covering.offset) catch {
            return writeExecutableAtomic(io, path, image);
        };
    }
    return true;
}

pub fn writeExecutableAtomic(io: std.Io, path: []const u8, data: []const u8) bool {
    return writeAtomic(io, path, data, .executable_file);
}

pub fn writeFileAtomic(io: std.Io, path: []const u8, data: []const u8) bool {
    return writeAtomic(io, path, data, .default_file);
}

fn writeAtomic(io: std.Io, path: []const u8, data: []const u8, permissions: std.Io.File.Permissions) bool {
    var af = std.Io.Dir.cwd().createFileAtomic(io, path, .{ .make_path = true, .replace = true, .permissions = permissions }) catch return false;
    defer af.deinit(io);
    af.file.writeStreamingAll(io, data) catch return false;
    af.replace(io) catch return false;
    return true;
}

pub fn writeOutputManifest(gpa: Allocator, io: std.Io, state: *PreparedState, identity: OutputIdentity, manifest_path: []const u8) bool {
    state.manifest.output_identity = identity;
    return writeManifest(gpa, io, state, manifest_path);
}

fn writeManifest(gpa: Allocator, io: std.Io, state: *const PreparedState, path: []const u8) bool {
    const encoded = state.manifest.formatBinaryAlloc(gpa) catch return false;
    defer gpa.free(encoded);
    return writeFileAtomic(io, path, encoded);
}

pub fn isRelinkableImage(bytes: []const u8, format: model.ObjectFormat) bool {
    return switch (format) {
        .elf => bytes.len >= 64 and std.mem.eql(u8, bytes[0..4], "\x7fELF"),
        .macho => bytes.len >= 32 and std.mem.readInt(u32, bytes[0..4], .little) == 0xfeedfacf,
        else => false,
    };
}

pub fn relinkNeedsReplacements(
    plan: manifest.RelinkPlan,
    input_changes: manifest.InputChanges,
) bool {
    if (plan.decision == .full_link and plan.blocker == .replacement_missing) return true;
    return plan.decision == .in_place and input_changes.summary.changed != 0;
}

pub fn applyDirectRelinkInPlace(
    allocator: Allocator,
    state: *PreparedState,
    output: []u8,
    options: model.LinkOptions,
    inputs: []const model.Input,
    input_changes: manifest.InputChanges,
    evidence: manifest.DirectRelinkEvidence,
    relink_plan: manifest.RelinkPlan,
    mutated_out: ?*bool,
    patched_ranges_out: ?*std.ArrayListUnmanaged(FileRange),
) Allocator.Error!?PreparedState.RecordUpdates {
    if (mutated_out) |mutated| mutated.* = true;
    const applied = if (state.applyAcceptedChangedInputRelink(
        output,
        evidence.replacements,
        relink_plan,
    )) |application| application.plan.decision == .in_place else |err| switch (err) {
        error.PatchPayloadMismatch, error.PatchRangeOutOfBounds => false,
    };
    if (!applied) return null;

    var local_ranges: std.ArrayListUnmanaged(FileRange) = .empty;
    defer local_ranges.deinit(allocator);
    const ranges = patched_ranges_out orelse &local_ranges;
    if (patched_ranges_out != null or options.target.object_format == .macho) {
        try ranges.ensureUnusedCapacity(allocator, evidence.replacements.len + evidence.metadata_u64_patches.len + 2);
        for (evidence.replacements) |replacement| {
            if (replacement.unchanged) continue;
            if (state.replacementFileRange(replacement)) |range| {
                ranges.appendAssumeCapacity(range);
            }
        }
        for (evidence.metadata_u64_patches) |entry| {
            const off = std.math.cast(usize, entry.file_offset) orelse return null;
            if (off > output.len or 8 > output.len - off) continue;
            if (std.mem.readInt(u64, output[off..][0..8], .little) != entry.value) {
                ranges.appendAssumeCapacity(.{ .offset = off, .len = 8 });
            }
        }
        if (evidence.eh_frame_hdr_patch.isActive()) {
            if (std.math.cast(usize, evidence.eh_frame_hdr_patch.file_offset)) |eh_off| {
                if (std.math.cast(usize, evidence.eh_frame_hdr_patch.byte_len)) |eh_len| {
                    ranges.appendAssumeCapacity(.{ .offset = eh_off, .len = eh_len });
                }
            }
        }
        parent.applyDirectRelinkMetadataForRanges(output, evidence, ranges.items, options) catch return null;
    } else {
        parent.applyDirectRelinkMetadata(output, evidence, options) catch return null;
    }

    const updates = state.acceptDirectRelink(
        allocator,
        inputs,
        input_changes,
        evidence,
        options.inputs_read_at_ns,
        relink_plan,
    ) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.RelinkUpdateRequiresInPlacePlan,
        error.ReplacementMissing,
        error.MemberMissing,
        error.SectionMissing,
        error.SymtabMissing,
        => return null,
    };

    if (patched_ranges_out) |out_ranges| {
        const meta_ranges = parent.incrementalMetadataRanges(output, options) catch {
            var owned = updates;
            owned.deinit(allocator);
            return null;
        };
        for (meta_ranges.slice()) |r| {
            out_ranges.append(allocator, .{ .offset = r.offset, .len = r.len }) catch |err| {
                var owned = updates;
                owned.deinit(allocator);
                return err;
            };
        }
    }
    return updates;
}

pub const InPlaceStatus = enum { reused, patched, miss };

pub fn relinkInPlace(
    allocator: Allocator,
    state: *PreparedState,
    prev_output: []u8,
    inputs: []const model.Input,
    options: model.LinkOptions,
    mutated_out: *bool,
    patched_ranges_out: ?*std.ArrayListUnmanaged(FileRange),
) Allocator.Error!InPlaceStatus {
    if (state.canReuseFor(options, inputs)) return .reused;

    const limits = manifest.InputChangeStorage.Limits.inspect(
        manifest.RecordedInputs.fromManifest(&state.manifest),
        inputs,
    );
    const cap = manifest.InputChangeStorage.Capacity.derive(limits) catch return .miss;
    const storage_bytes = try allocator.alignedAlloc(u8, .fromByteUnits(manifest.InputChangeStorage.storage_alignment), cap.storage_bytes);
    defer allocator.free(storage_bytes);
    var storage = manifest.InputChangeStorage.init(storage_bytes, limits) catch return .miss;
    defer _ = storage.deinit();
    storage.activate();

    const input_changes = state.classifyInputs(&storage, inputs) catch return .miss;
    var evidence = parent.directIncrementalEvidenceAlloc(allocator, state.manifest, inputs, input_changes, options) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return .miss,
    };
    defer evidence.deinit(allocator);
    if (!evidence.inputs_proven) return .miss;

    if (evidence.replacements.len != 0) {
        state.ensureReplacementIndex(allocator, evidence.replacements) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .miss,
        };
    }
    const plan = state.planChangedInputRelinkFromInputChanges(options, input_changes, evidence.replacements);
    if (plan.decision != .in_place) return .miss;

    var updates = (try applyDirectRelinkInPlace(
        allocator,
        state,
        prev_output,
        options,
        inputs,
        input_changes,
        evidence,
        plan,
        mutated_out,
        patched_ranges_out,
    )) orelse return .miss;
    updates.deinit(allocator);
    return .patched;
}

pub const WarmRelink = struct {
    active: bool = false,
    mapped_backed: bool = false,
    key: [32]u8 = @splat(0),
    state: PreparedState = undefined,
    manifest_raw: []u8 = &.{},
    output: []u8 = &.{},
    output_path: []u8 = &.{},
    manifest_path: []u8 = &.{},
    dirty_disk: bool = false,
    hits: usize = 0,
    relinks: usize = 0,
    disk_loads: usize = 0,

    pub fn reset(self: *WarmRelink, gpa: Allocator) void {
        if (self.active) {
            self.state.deinit(gpa);
            self.active = false;
        }
        self.mapped_backed = false;
        if (self.manifest_raw.len != 0) {
            gpa.free(self.manifest_raw);
            self.manifest_raw = &.{};
        }
        if (self.output.len != 0) {
            gpa.free(self.output);
            self.output = &.{};
        }
        if (self.output_path.len != 0) {
            gpa.free(self.output_path);
            self.output_path = &.{};
        }
        if (self.manifest_path.len != 0) {
            gpa.free(self.manifest_path);
            self.manifest_path = &.{};
        }
        self.key = @splat(0);
        self.dirty_disk = false;
    }

    pub fn flushToDisk(self: *WarmRelink, gpa: Allocator, io: std.Io) void {
        if (!self.active or !self.dirty_disk) return;
        if (self.output_path.len == 0 or self.manifest_path.len == 0) return;
        if (!self.mapped_backed) {
            if (!writeExecutableAtomic(io, self.output_path, self.output)) return;
            self.state.manifest.output_identity = .of(self.output);
        }
        if (writeManifest(gpa, io, &self.state, self.manifest_path)) self.dirty_disk = false;
    }

    fn load(
        self: *WarmRelink,
        gpa: Allocator,
        io: std.Io,
        options: model.LinkOptions,
        output_path: []const u8,
        manifest_path: []const u8,
        key: [32]u8,
        mapped: bool,
    ) !void {
        const cwd = std.Io.Dir.cwd();
        const raw = try cwd.readFileAlloc(io, manifest_path, gpa, .unlimited);
        errdefer gpa.free(raw);
        const previous = try manifest.Manifest.fromBinary(gpa, raw, options.max_link_jobs);
        var state = try PreparedState.fromOwnedManifest(gpa, previous);
        errdefer state.deinit(gpa);
        const output: []u8 = if (mapped) &.{} else try cwd.readFileAlloc(io, output_path, gpa, .unlimited);
        errdefer if (output.len != 0) gpa.free(output);
        if (!mapped and (!previous.output_identity.matches(output) or
            !isRelinkableImage(output, options.target.object_format))) return error.OutputChanged;
        try self.seedOwned(gpa, key, state, raw, output, output_path, manifest_path, false, mapped);
        self.disk_loads += 1;
    }

    pub fn deinit(self: *WarmRelink, gpa: Allocator) void {
        self.reset(gpa);
    }

    pub fn seedOwned(
        self: *WarmRelink,
        gpa: Allocator,
        key: [32]u8,
        state: PreparedState,
        manifest_raw: []u8,
        output: []u8,
        output_path: []const u8,
        manifest_path: []const u8,
        dirty_disk: bool,
        mapped_backed: bool,
    ) Allocator.Error!void {
        const out_p: []u8 = if (output_path.len != 0) try gpa.dupe(u8, output_path) else &.{};
        errdefer if (out_p.len != 0) gpa.free(out_p);
        const man_p: []u8 = if (manifest_path.len != 0) try gpa.dupe(u8, manifest_path) else &.{};
        self.reset(gpa);
        self.state = state;
        self.manifest_raw = manifest_raw;
        self.active = true;
        self.mapped_backed = mapped_backed;
        self.output = output;
        self.output_path = out_p;
        self.manifest_path = man_p;
        self.key = key;
        self.dirty_disk = dirty_disk;
    }
};

pub fn tryIncrementalRelink(
    gpa: Allocator,
    arena: Allocator,
    io: std.Io,
    inputs: []const model.Input,
    options: model.LinkOptions,
    output_path: []const u8,
    manifest_path: []const u8,
    write_output: bool,
    warm_relink: ?*WarmRelink,
    warm_key: [32]u8,
    borrow_warm_output: bool,
    materialized_path_out: ?*?[]const u8,
) !?[]u8 {
    if (warm_relink) |warm| {
        if (!warm.active or !std.mem.eql(u8, &warm.key, &warm_key) or
            !std.mem.eql(u8, warm.output_path, output_path) or !std.mem.eql(u8, warm.manifest_path, manifest_path))
        {
            const mapped = mmap_supported and options.private_mapper != null and write_output;
            warm.load(gpa, io, options, output_path, manifest_path, warm_key, mapped) catch return null;
        }
        if (warm.mapped_backed) {
            const mapper = options.private_mapper orelse {
                warm.reset(gpa);
                return null;
            };
            var patch_target = MappedPatchOutput.openOptional(io, output_path, mapper, warm.state.manifest.output_identity) orelse {
                warm.reset(gpa);
                return null;
            };
            defer patch_target.deinit();
            if (!isRelinkableImage(patch_target.mapping, options.target.object_format)) {
                warm.reset(gpa);
                return null;
            }
            var mutated = false;
            var patched_ranges: std.ArrayListUnmanaged(FileRange) = .empty;
            defer patched_ranges.deinit(gpa);
            switch (try relinkInPlace(gpa, &warm.state, patch_target.mapping, inputs, options, &mutated, &patched_ranges)) {
                .reused => {
                    if (write_output and !std.meta.eql(warm.state.manifest.output_identity, patch_target.identity)) {
                        warm.state.manifest.output_identity = patch_target.identity;
                        warm.dirty_disk = true;
                    }
                    warm.hits += 1;
                    if (materialized_path_out) |mat_out| {
                        mat_out.* = try arena.dupe(u8, output_path);
                        return &.{};
                    }
                    return try arena.dupe(u8, patch_target.mapping);
                },
                .patched => {
                    if (write_output) {
                        if (!writeMappedRangesOrAtomic(io, output_path, patch_target.mapping, patched_ranges.items)) {
                            warm.reset(gpa);
                            return null;
                        }
                        warm.state.manifest.output_identity = .of(patch_target.mapping);
                        warm.dirty_disk = true;
                    } else {
                        warm.reset(gpa);
                    }
                    warm.hits += 1;
                    warm.relinks += 1;
                    if (materialized_path_out) |mat_out| {
                        if (write_output) {
                            mat_out.* = try arena.dupe(u8, output_path);
                            return &.{};
                        }
                    }
                    return try arena.dupe(u8, patch_target.mapping);
                },
                .miss => {
                    if (mutated) warm.reset(gpa);
                    return null;
                },
            }
        }
        var mutated = false;
        switch (try relinkInPlace(gpa, &warm.state, warm.output, inputs, options, &mutated, null)) {
            .reused => {
                warm.hits += 1;
                return if (borrow_warm_output) warm.output else try arena.dupe(u8, warm.output);
            },
            .patched => {
                warm.hits += 1;
                warm.relinks += 1;
                if (write_output) warm.dirty_disk = true;
                return if (borrow_warm_output) warm.output else try arena.dupe(u8, warm.output);
            },
            .miss => {
                if (mutated) warm.reset(gpa);
                return null;
            },
        }
    }

    const cwd = std.Io.Dir.cwd();
    const prev_manifest_raw = cwd.readFileAlloc(io, manifest_path, gpa, .unlimited) catch return null;
    defer gpa.free(prev_manifest_raw);
    const prev_manifest = manifest.Manifest.fromBinary(gpa, prev_manifest_raw, options.max_link_jobs) catch return null;
    var state = try PreparedState.fromOwnedManifest(gpa, prev_manifest);
    defer state.deinit(gpa);

    if (mmap_supported) {
        if (options.private_mapper) |mapper| {
            var patch_target = MappedPatchOutput.openOptional(io, output_path, mapper, state.manifest.output_identity) orelse return null;
            defer patch_target.deinit();
            if (!isRelinkableImage(patch_target.mapping, options.target.object_format)) return null;
            var mutated = false;
            var patched_ranges: std.ArrayListUnmanaged(FileRange) = .empty;
            defer patched_ranges.deinit(gpa);
            switch (try relinkInPlace(gpa, &state, patch_target.mapping, inputs, options, &mutated, &patched_ranges)) {
                .reused => {
                    if (write_output and !std.meta.eql(state.manifest.output_identity, patch_target.identity)) {
                        _ = writeOutputManifest(gpa, io, &state, patch_target.identity, manifest_path);
                    }
                    if (materialized_path_out) |mat_out| {
                        mat_out.* = try arena.dupe(u8, output_path);
                        return &.{};
                    }
                    return try arena.dupe(u8, patch_target.mapping);
                },
                .patched => {
                    if (write_output) {
                        if (!writeMappedRangesOrAtomic(io, output_path, patch_target.mapping, patched_ranges.items)) return null;
                        _ = writeOutputManifest(gpa, io, &state, .of(patch_target.mapping), manifest_path);
                    }
                    if (materialized_path_out) |mat_out| {
                        if (write_output) {
                            mat_out.* = try arena.dupe(u8, output_path);
                            return &.{};
                        }
                    }
                    return try arena.dupe(u8, patch_target.mapping);
                },
                .miss => return null,
            }
        }
    }

    const prev_output = cwd.readFileAlloc(io, output_path, gpa, .unlimited) catch return null;
    defer gpa.free(prev_output);
    if (!state.manifest.output_identity.matches(prev_output) or !isRelinkableImage(prev_output, options.target.object_format)) return null;

    var mutated = false;
    switch (try relinkInPlace(gpa, &state, prev_output, inputs, options, &mutated, null)) {
        .reused => return try arena.dupe(u8, prev_output),
        .patched => {
            if (write_output) {
                if (!writeExecutableAtomic(io, output_path, prev_output)) return null;
                _ = writeOutputManifest(gpa, io, &state, .of(prev_output), manifest_path);
            }
            return try arena.dupe(u8, prev_output);
        },
        .miss => return null,
    }
}
