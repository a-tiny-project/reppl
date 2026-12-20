const std = @import("std");
const kernel_library = @import("../kernel/library/root.zig");
const target = @import("target.zig");

pub const SchedulePolicyKey = enum {
    matrix_product,
    gather,
    scatter,
    scatter_add,
    row_sparse_cross_entropy,
    generated_scan,
    generated_row_pipeline,

    pub fn Value(comptime self: SchedulePolicyKey) type {
        return switch (self) {
            .matrix_product => kernel_library.MatrixProductSchedule,
            .gather => kernel_library.GatherSchedule,
            .scatter => kernel_library.ScatterSchedule,
            .scatter_add => kernel_library.ScatterAddSchedule,
            .row_sparse_cross_entropy => kernel_library.RowSparseCrossEntropySchedule,
            .generated_scan => target.GeneratedScanSchedule,
            .generated_row_pipeline => target.GeneratedRowPipelineSchedule,
        };
    }
};

pub const SchedulePolicy = union(SchedulePolicyKey) {
    matrix_product: kernel_library.MatrixProductSchedule,
    gather: kernel_library.GatherSchedule,
    scatter: kernel_library.ScatterSchedule,
    scatter_add: kernel_library.ScatterAddSchedule,
    row_sparse_cross_entropy: kernel_library.RowSparseCrossEntropySchedule,
    generated_scan: target.GeneratedScanSchedule,
    generated_row_pipeline: target.GeneratedRowPipelineSchedule,
};

pub const SchedulePolicyTable = struct {
    entries: [std.enums.values(SchedulePolicyKey).len]?SchedulePolicy = @splat(null),

    pub fn init(policies: []const SchedulePolicy) SchedulePolicyTable {
        var table: SchedulePolicyTable = .{};
        for (policies) |policy| table.set(policy);
        return table;
    }

    pub fn of(policy: SchedulePolicy) SchedulePolicyTable {
        var table: SchedulePolicyTable = .{};
        table.set(policy);
        return table;
    }

    pub fn get(self: SchedulePolicyTable, comptime key: SchedulePolicyKey) ?key.Value() {
        const entry = self.entries[@backingInt(key)] orelse return null;
        if (std.meta.activeTag(entry) != key) return null;
        return @field(entry, @tagName(key));
    }

    pub fn set(self: *SchedulePolicyTable, policy: SchedulePolicy) void {
        self.entries[@backingInt(std.meta.activeTag(policy))] = policy;
    }

    pub fn setValue(
        self: *SchedulePolicyTable,
        comptime key: SchedulePolicyKey,
        value: ?key.Value(),
    ) void {
        self.entries[@backingInt(key)] = if (value) |present|
            @unionInit(SchedulePolicy, @tagName(key), present)
        else
            null;
    }

    pub fn clear(self: *SchedulePolicyTable, key: SchedulePolicyKey) void {
        self.entries[@backingInt(key)] = null;
    }

    pub fn has(self: SchedulePolicyTable, key: SchedulePolicyKey) bool {
        const entry = self.entries[@backingInt(key)] orelse return false;
        return std.meta.activeTag(entry) == key;
    }

    pub fn isEmpty(self: SchedulePolicyTable) bool {
        for (self.entries) |entry| {
            if (entry != null) return false;
        }
        return true;
    }

    pub fn count(self: SchedulePolicyTable) usize {
        var total: usize = 0;
        for (self.entries) |entry| {
            if (entry != null) total += 1;
        }
        return total;
    }

    pub fn with(self: SchedulePolicyTable, policy: SchedulePolicy) SchedulePolicyTable {
        var copy = self;
        copy.set(policy);
        return copy;
    }

    pub fn pick(self: SchedulePolicyTable, keys: []const SchedulePolicyKey) SchedulePolicyTable {
        var selected: SchedulePolicyTable = .{};
        for (keys) |key| {
            const index = @backingInt(key);
            if (self.entries[index]) |entry| {
                if (std.meta.activeTag(entry) == key) selected.entries[index] = entry;
            }
        }
        return selected;
    }

    pub fn eql(self: SchedulePolicyTable, other: SchedulePolicyTable) bool {
        return std.meta.eql(self.entries, other.entries);
    }
};
