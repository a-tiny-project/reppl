const std = @import("std");
const alloc_phase = @import("alloc_phase");
const parent = @import("../root.zig");
const records = @import("records.zig");
const manifest_mod = @import("manifest.zig");
const model = parent.model;

const InputRecord = records.InputRecord;
const StringSpan = records.StringSpan;
const hashBytes = records.hashBytes;
const Manifest = manifest_mod.Manifest;

pub const InputChangeKind = enum {
    unchanged,
    changed,
    added,
    removed,
};

pub const InputChange = struct {
    kind: InputChangeKind,
    recorded_index: ?usize = null,
    current_index: ?usize = null,
};

pub const InputChangeSummary = struct {
    unchanged: usize = 0,
    changed: usize = 0,
    added: usize = 0,
    removed: usize = 0,

    pub fn allUnchanged(self: InputChangeSummary) bool {
        return self.changed == 0 and self.added == 0 and self.removed == 0;
    }
};

pub const InputContributionSummary = struct {
    retained: usize = 0,
    discarded: usize = 0,
    retained_size: u64 = 0,
    discarded_size: u64 = 0,

    pub fn isEmpty(self: InputContributionSummary) bool {
        return self.retained == 0 and self.discarded == 0;
    }
};

pub const InputChanges = struct {
    changes: []const InputChange = &.{},
    summary: InputChangeSummary = .{},

    pub fn allUnchanged(self: InputChanges) bool {
        return self.summary.allUnchanged();
    }
};

pub const RecordedInputs = struct {
    inputs: []const InputRecord,
    inputs_read_at_ns: i64,
    spans: []const StringSpan,
    blob: []const u8,
    appendix_spans: []const StringSpan,
    appendix: []const u8,

    pub fn fromManifest(manifest: *const Manifest) RecordedInputs {
        return .{
            .inputs = manifest.inputs,
            .inputs_read_at_ns = manifest.inputs_read_at_ns,
            .spans = manifest.strings.spans,
            .blob = manifest.strings.blob,
            .appendix_spans = manifest.strings.appendix_spans.items,
            .appendix = manifest.strings.appendix.items,
        };
    }

    pub fn string(self: RecordedInputs, id: u32) []const u8 {
        const string_count = std.math.add(
            usize,
            self.spans.len,
            self.appendix_spans.len,
        ) catch unreachable;
        std.debug.assert(id < string_count);
        if (id < self.spans.len) {
            const span = self.spans[id];
            return self.blob[span.offset..][0..span.len];
        }
        const span = self.appendix_spans[id - self.spans.len];
        return self.appendix[span.offset..][0..span.len];
    }
};

const InputChangeLimits = struct {
    recorded_inputs: usize,
    current_inputs: usize,

    pub fn inspect(recorded: RecordedInputs, current_inputs: []const model.Input) InputChangeLimits {
        return .{
            .recorded_inputs = recorded.inputs.len,
            .current_inputs = current_inputs.len,
        };
    }
};

pub const InputChangeNameEntry = struct {
    key_index: u32 = no_input_index,
    head_index: u32 = no_input_index,
};

const InputChangeCapacity = struct {
    recorded_inputs: usize,
    current_inputs: usize,
    change_records: usize,
    matched_flags: usize,
    current_links: usize,
    name_slots: usize,
    changes_offset: usize,
    matched_offset: usize,
    links_offset: usize,
    names_offset: usize,
    storage_bytes: usize,

    pub const DeriveError = error{CapacityOverflow};

    pub fn derive(limits: InputChangeLimits) DeriveError!InputChangeCapacity {
        _ = std.math.cast(u32, limits.current_inputs) orelse
            return error.CapacityOverflow;
        const change_records = std.math.add(
            usize,
            limits.recorded_inputs,
            limits.current_inputs,
        ) catch return error.CapacityOverflow;
        const name_slots = try inputChangeNameSlots(limits.current_inputs);
        const changes = try placeInputChangeRegion(InputChange, 0, change_records);
        const matched = try placeInputChangeRegion(bool, changes.end, limits.current_inputs);
        const links = try placeInputChangeRegion(u32, matched.end, limits.current_inputs);
        const names = try placeInputChangeRegion(InputChangeNameEntry, links.end, name_slots);
        return .{
            .recorded_inputs = limits.recorded_inputs,
            .current_inputs = limits.current_inputs,
            .change_records = change_records,
            .matched_flags = limits.current_inputs,
            .current_links = limits.current_inputs,
            .name_slots = name_slots,
            .changes_offset = changes.start,
            .matched_offset = matched.start,
            .links_offset = links.start,
            .names_offset = names.start,
            .storage_bytes = names.end,
        };
    }
};

const InputChangeRegion = struct {
    start: usize,
    end: usize,
};

fn placeInputChangeRegion(
    comptime T: type,
    offset: usize,
    count: usize,
) InputChangeCapacity.DeriveError!InputChangeRegion {
    const mask: usize = @alignOf(T) - 1;
    const padded = std.math.add(usize, offset, mask) catch return error.CapacityOverflow;
    const start = padded & ~mask;
    const bytes = std.math.mul(usize, count, @sizeOf(T)) catch
        return error.CapacityOverflow;
    return .{
        .start = start,
        .end = std.math.add(usize, start, bytes) catch return error.CapacityOverflow,
    };
}

fn inputChangeNameSlots(current_inputs: usize) InputChangeCapacity.DeriveError!usize {
    if (current_inputs == 0) return 0;
    const doubled = std.math.mul(usize, current_inputs, 2) catch
        return error.CapacityOverflow;
    return std.math.ceilPowerOfTwo(usize, doubled) catch error.CapacityOverflow;
}

pub const InputChangeStorage = struct {
    phase: alloc_phase.capacity.Phase,
    capacity: Capacity,
    limits: Limits,
    storage: Storage,
    changes: []InputChange,
    matched_current: []bool,
    current_links: []u32,
    current_by_name: []InputChangeNameEntry,

    pub const storage_alignment: usize = @max(
        @alignOf(InputChange),
        @alignOf(InputChangeNameEntry),
    );
    pub const Storage = []align(storage_alignment) u8;
    pub const Limits: type = InputChangeLimits;
    pub const Capacity: type = InputChangeCapacity;

    pub const Exhaustion = error{InputCountExceedsCapacity};
    pub const InitError = Capacity.DeriveError || error{StorageTooShort};
    pub const work_limits: alloc_phase.capacity.WorkLimits = .{
        .transition_steps_max = std.math.maxInt(usize),
        .cleanup_steps_per_call_max = 0,
        .cleanup_calls_at_capacity_max = 0,
    };

    pub const claim: alloc_phase.capacity.Declaration = .{
        .source = .{
            .id = "tldr.input_change_storage",
            .kind = .phase_static,
            .limit_source = .caller,
            .storage = .{
                .covered = &.{
                    .{
                        .id = "classification_scratch_and_retained_name_index",
                        .lifetime = .steady,
                        .detail = "classification scratch and retained name index",
                    },
                },
                .excluded = &.{
                    "borrowed manifest records, strings, and current input bytes",
                    "downstream replacement and output storage",
                },
            },
            .capacity = .{
                .inputs = &.{
                    alloc_phase.capacity.bindInput(Limits, "current_inputs", "current_inputs"),
                    alloc_phase.capacity.bindInput(Limits, "recorded_inputs", "recorded_inputs"),
                },
                .type_selectors = &.{
                    alloc_phase.capacity.bindType(InputChange, "change"),
                    alloc_phase.capacity.bindType(u32, "u32"),
                    alloc_phase.capacity.bindType(InputChangeNameEntry, "nameslot"),
                },
                .nodes = &.{
                    .{ .input = 0 },
                    .{ .scale = .{ .node = 0, .coefficient = .{ .literal = 2 } } },
                    .{ .next_power_of_two = 1 },
                    .{ .input = 1 },
                    .{ .scale = .{ .node = 3, .coefficient = .{ .size_of_concrete_type = 0 } } },
                    .{ .alignment = .{ .node = 4, .alignment = .{ .literal = 16 } } },
                    .{ .alignment = .{ .node = 3, .alignment = .{ .literal = 16 } } },
                    .{ .scale = .{ .node = 0, .coefficient = .{ .size_of_concrete_type = 1 } } },
                    .{ .alignment = .{ .node = 7, .alignment = .{ .literal = 16 } } },
                    .{ .scale = .{ .node = 2, .coefficient = .{ .size_of_concrete_type = 2 } } },
                    .{ .alignment = .{ .node = 9, .alignment = .{ .literal = 16 } } },
                    .{ .add = .{ .left = 5, .right = 6 } },
                    .{ .add = .{ .left = 11, .right = 8 } },
                    .{ .add = .{ .left = 12, .right = 10 } },
                },
                .assertions = &.{.{
                    .scope = .closure_total,
                    .measure = .retained,
                    .relation = .exact,
                    .expression = 13,
                }},
            },
            .overload = .{
                .kind = .reject_before_mutation,
                .detail = "over-capacity input counts preserve the prior result and workspace",
            },
            .risks = .{
                .transitive = .{
                    .status = .witnessed,
                    .detail = "classification calls only fixed slices, Wyhash, and allocator-free content hashing",
                },
                .foreign = .{
                    .status = .excluded,
                    .detail = "classification has no callback or operating-system boundary",
                },
            },
            .work = .{ .equation = "linear matching scans current inputs; indexed lookup probes at most name_slots" },
            .obligations = &.{
                .{ .key = "tldr_input_change_capacity_capacity_model", .role = .capacity_model },
                .{ .key = "tldr_input_change_capacity_overload", .role = .overload },
                .{ .key = "tldr_input_change_oom_retry", .role = .custom },
                .{ .key = "tldr_input_change_region", .role = .overload },
                .{ .key = "tldr_input_change_sealed_transitive_risk", .role = .transitive_risk },
                .{ .key = "tldr_input_change_sealed_foreign_risk", .role = .foreign_risk },
                .{ .key = "tldr_input_change_max_plus_one", .role = .overload },
                .{ .key = "tldr_input_change_differential", .role = .work_bound },
            },
        },
        .bindings = .{
            .owner = @This(),
            .seal = .{
                .family = alloc_phase.capacity.selector(@This().activate),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
            .teardown = .{
                .family = alloc_phase.capacity.selector(@This().deinit),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
        },
    };

    pub fn init(storage: Storage, limits: Limits) InitError!InputChangeStorage {
        const capacity = try Capacity.derive(limits);
        if (storage.len < capacity.storage_bytes) return error.StorageTooShort;
        const owned = storage[0..capacity.storage_bytes];
        return .{
            .phase = .initialization,
            .capacity = capacity,
            .limits = limits,
            .storage = owned,
            .changes = inputChangeSlice(
                InputChange,
                owned,
                capacity.changes_offset,
                capacity.change_records,
            ),
            .matched_current = inputChangeSlice(
                bool,
                owned,
                capacity.matched_offset,
                capacity.matched_flags,
            ),
            .current_links = inputChangeSlice(
                u32,
                owned,
                capacity.links_offset,
                capacity.current_links,
            ),
            .current_by_name = inputChangeSlice(
                InputChangeNameEntry,
                owned,
                capacity.names_offset,
                capacity.name_slots,
            ),
        };
    }

    pub fn activate(self: *InputChangeStorage) void {
        std.debug.assert(self.phase == .initialization);
        self.assertStorage();
        self.phase = .steady;
    }

    pub fn classify(
        self: *InputChangeStorage,
        recorded: RecordedInputs,
        current_inputs: []const model.Input,
    ) Exhaustion!InputChanges {
        std.debug.assert(self.phase == .steady);
        if (recorded.inputs.len > self.capacity.recorded_inputs or
            current_inputs.len > self.capacity.current_inputs)
        {
            return error.InputCountExceedsCapacity;
        }
        self.assertStorage();
        if (recorded.inputs.len == current_inputs.len) {
            if (self.classifySameOrder(recorded, current_inputs)) |result| return result;
        }
        if (recorded.inputs.len <= linear_input_classification_limit or
            current_inputs.len <= linear_input_classification_limit)
        {
            return self.classifyLinear(recorded, current_inputs);
        }
        return self.classifyIndexed(recorded, current_inputs);
    }

    fn classifySameOrder(
        self: *InputChangeStorage,
        recorded_inputs: RecordedInputs,
        current_inputs: []const model.Input,
    ) ?InputChanges {
        var change_count: usize = 0;
        var summary: InputChangeSummary = .{};
        for (recorded_inputs.inputs, current_inputs, 0..) |recorded, current, idx| {
            if (!std.mem.eql(u8, recorded_inputs.string(recorded.name_id), current.name)) return null;
            self.append(&change_count, &summary, .{
                .kind = if (inputContentUnchanged(
                    recorded,
                    current,
                    recorded_inputs.inputs_read_at_ns,
                )) .unchanged else .changed,
                .recorded_index = idx,
                .current_index = idx,
            });
        }
        return .{ .changes = self.changes[0..change_count], .summary = summary };
    }

    pub fn deinit(self: *InputChangeStorage) Storage {
        std.debug.assert(self.phase != .teardown);
        self.assertStorage();
        const storage = self.storage;
        self.phase = .teardown;
        self.storage = &.{};
        self.changes = &.{};
        self.matched_current = &.{};
        self.current_links = &.{};
        self.current_by_name = &.{};
        return storage;
    }

    fn classifyLinear(
        self: *InputChangeStorage,
        recorded_inputs: RecordedInputs,
        current_inputs: []const model.Input,
    ) InputChanges {
        const matched_current = self.matched_current[0..current_inputs.len];
        @memset(matched_current, false);
        var change_count: usize = 0;
        var summary: InputChangeSummary = .{};
        for (recorded_inputs.inputs, 0..) |recorded, recorded_index| {
            const current_index = findUnmatchedInput(
                current_inputs,
                matched_current,
                recorded_inputs.string(recorded.name_id),
            ) orelse {
                self.append(&change_count, &summary, .{
                    .kind = .removed,
                    .recorded_index = recorded_index,
                });
                continue;
            };
            matched_current[current_index] = true;
            const current = current_inputs[current_index];
            self.append(&change_count, &summary, .{
                .kind = if (inputContentUnchanged(
                    recorded,
                    current,
                    recorded_inputs.inputs_read_at_ns,
                )) .unchanged else .changed,
                .recorded_index = recorded_index,
                .current_index = current_index,
            });
        }
        for (matched_current, 0..) |matched, current_index| {
            if (matched) continue;
            self.append(&change_count, &summary, .{
                .kind = .added,
                .current_index = current_index,
            });
        }
        return .{ .changes = self.changes[0..change_count], .summary = summary };
    }

    fn classifyIndexed(
        self: *InputChangeStorage,
        recorded_inputs: RecordedInputs,
        current_inputs: []const model.Input,
    ) InputChanges {
        const matched_current = self.matched_current[0..current_inputs.len];
        @memset(matched_current, false);
        const current_links = self.current_links[0..current_inputs.len];
        @memset(current_links, no_input_index);
        @memset(self.current_by_name, .{});
        var current_index = current_inputs.len;
        while (current_index != 0) {
            current_index -= 1;
            self.pushCurrent(current_inputs, current_links, current_index);
        }

        var change_count: usize = 0;
        var summary: InputChangeSummary = .{};
        for (recorded_inputs.inputs, 0..) |recorded, recorded_index| {
            const matched_index = self.popCurrent(
                current_inputs,
                current_links,
                recorded_inputs.string(recorded.name_id),
            ) orelse {
                self.append(&change_count, &summary, .{
                    .kind = .removed,
                    .recorded_index = recorded_index,
                });
                continue;
            };
            matched_current[matched_index] = true;
            const current = current_inputs[matched_index];
            self.append(&change_count, &summary, .{
                .kind = if (inputContentUnchanged(
                    recorded,
                    current,
                    recorded_inputs.inputs_read_at_ns,
                )) .unchanged else .changed,
                .recorded_index = recorded_index,
                .current_index = matched_index,
            });
        }
        for (matched_current, 0..) |matched, unmatched_index| {
            if (matched) continue;
            self.append(&change_count, &summary, .{
                .kind = .added,
                .current_index = unmatched_index,
            });
        }
        return .{ .changes = self.changes[0..change_count], .summary = summary };
    }

    fn append(
        self: *InputChangeStorage,
        count: *usize,
        summary: *InputChangeSummary,
        change: InputChange,
    ) void {
        std.debug.assert(count.* < self.changes.len);
        self.changes[count.*] = change;
        count.* += 1;
        switch (change.kind) {
            .unchanged => summary.unchanged += 1,
            .changed => summary.changed += 1,
            .added => summary.added += 1,
            .removed => summary.removed += 1,
        }
    }

    fn popCurrent(
        self: *InputChangeStorage,
        current_inputs: []const model.Input,
        current_links: []const u32,
        name: []const u8,
    ) ?usize {
        const entry = self.findCurrent(current_inputs, name) orelse return null;
        const input_index = entry.head_index;
        if (input_index == no_input_index) return null;
        const current_index: usize = @intCast(input_index);
        const next_index = current_links[current_index];
        entry.head_index = next_index;
        return current_index;
    }

    fn pushCurrent(
        self: *InputChangeStorage,
        current_inputs: []const model.Input,
        current_links: []u32,
        input_index: usize,
    ) void {
        const entry = self.findOrCreateCurrent(current_inputs, input_index);
        if (entry.head_index != no_input_index) {
            current_links[input_index] = entry.head_index;
        }
        entry.head_index = @intCast(input_index);
    }

    fn findOrCreateCurrent(
        self: *InputChangeStorage,
        current_inputs: []const model.Input,
        input_index: usize,
    ) *InputChangeNameEntry {
        std.debug.assert(input_index < current_inputs.len);
        const name = current_inputs[input_index].name;
        const slots = self.current_by_name;
        std.debug.assert(slots.len != 0);
        const mask = slots.len - 1;
        const hash: usize = @truncate(std.hash.Wyhash.hash(0, name));
        var slot_index = hash & mask;
        var probes: usize = 0;
        while (probes < slots.len) : (probes += 1) {
            const entry = &slots[slot_index];
            if (entry.key_index == no_input_index) {
                entry.* = .{ .key_index = @intCast(input_index) };
                return entry;
            }
            const key_index: usize = @intCast(entry.key_index);
            if (std.mem.eql(u8, current_inputs[key_index].name, name)) {
                return entry;
            }
            slot_index = (slot_index + 1) & mask;
        }
        unreachable;
    }

    fn findCurrent(
        self: *InputChangeStorage,
        current_inputs: []const model.Input,
        name: []const u8,
    ) ?*InputChangeNameEntry {
        const slots = self.current_by_name;
        if (slots.len == 0) return null;
        const mask = slots.len - 1;
        const hash: usize = @truncate(std.hash.Wyhash.hash(0, name));
        var slot_index = hash & mask;
        var probes: usize = 0;
        while (probes < slots.len) : (probes += 1) {
            const entry = &slots[slot_index];
            if (entry.key_index == no_input_index) return null;
            const key_index: usize = @intCast(entry.key_index);
            if (std.mem.eql(u8, current_inputs[key_index].name, name)) {
                return entry;
            }
            slot_index = (slot_index + 1) & mask;
        }
        return null;
    }

    fn assertStorage(self: *const InputChangeStorage) void {
        const expected = Capacity.derive(self.limits) catch unreachable;
        std.debug.assert(std.meta.eql(expected, self.capacity));
        std.debug.assert(self.storage.len == self.capacity.storage_bytes);
        std.debug.assert(self.changes.len == self.capacity.change_records);
        std.debug.assert(self.matched_current.len == self.capacity.matched_flags);
        std.debug.assert(self.current_links.len == self.capacity.current_links);
        std.debug.assert(self.current_by_name.len == self.capacity.name_slots);
    }
};

comptime {
    alloc_phase.capacity.requireProvisionedRejectingOwnerShape(InputChangeStorage);
}

fn inputChangeSlice(
    comptime T: type,
    storage: InputChangeStorage.Storage,
    offset: usize,
    count: usize,
) []T {
    const byte_count = std.math.mul(usize, count, @sizeOf(T)) catch unreachable;
    const bytes: []align(@alignOf(T)) u8 =
        @alignCast(storage[offset..][0..byte_count]);
    return std.mem.bytesAsSlice(T, bytes);
}

pub fn identityRecorded(record: InputRecord, input: model.Input) bool {
    const identity = input.identity orelse model.InputIdentity{ .mtime_ns = 0, .inode = 0 };
    return record.mtime_ns == identity.mtime_ns and
        record.inode == identity.inode and
        record.identity_recorded == (input.identity != null);
}

pub fn inputContentUnchanged(record: InputRecord, input: model.Input, inputs_read_at_ns: i64) bool {
    if (record.size != (input.unread_size orelse input.bytes.len)) return false;
    if (inputIdentityUnchanged(record, input, inputs_read_at_ns)) return true;
    if (input.content_hash) |precomputed| return record.hash == precomputed;
    if (input.unread_size != null) return false;
    return record.hash == hashBytes(input.bytes);
}

pub const input_timestamp_granularity_ns: i64 = 2 * std.time.ns_per_s;

fn inputIdentityUnchanged(record: InputRecord, input: model.Input, inputs_read_at_ns: i64) bool {
    comptime std.debug.assert(input_timestamp_granularity_ns >= 2 * std.time.ns_per_s);
    if (inputs_read_at_ns <= 0) return false;
    if (!record.identity_recorded) return false;
    const identity = input.identity orelse return false;
    if (record.inode != identity.inode or record.mtime_ns != identity.mtime_ns) return false;
    return record.mtime_ns <= inputs_read_at_ns - input_timestamp_granularity_ns;
}

const linear_input_classification_limit = 16;

const no_input_index = std.math.maxInt(u32);

fn findUnmatchedInput(
    inputs: []const model.Input,
    matched: []const bool,
    name: []const u8,
) ?usize {
    for (inputs, matched, 0..) |input, already_matched, index| {
        if (already_matched) continue;
        if (std.mem.eql(u8, input.name, name)) return index;
    }
    return null;
}
