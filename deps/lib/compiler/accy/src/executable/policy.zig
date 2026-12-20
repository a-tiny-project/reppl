const std = @import("std");
const kernel_library = @import("../kernel/library/root.zig");
const preparation_policy = @import("../preparation/root.zig").policy;

pub const SchedulePolicyKey = preparation_policy.SchedulePolicyKey;
pub const SchedulePolicy = preparation_policy.SchedulePolicy;
pub const SchedulePolicyTable = preparation_policy.SchedulePolicyTable;

pub const TuningDomain = enum {
    family,
    matrix_product_schedule,
    generated_scan_schedule,
    generated_row_pipeline_schedule,
    launch,

    pub fn Value(comptime self: TuningDomain) type {
        return switch (self) {
            .family => FamilyTuningSource,
            .matrix_product_schedule,
            .generated_scan_schedule,
            .generated_row_pipeline_schedule,
            .launch,
            => []const u8,
        };
    }
};

pub const FamilyTuningSource = union(enum) {
    reader: *const kernel_library.tuning.FamilyTuningReader,
    artifact: []const u8,
};

pub const TuningBinding = union(TuningDomain) {
    family: FamilyTuningSource,
    matrix_product_schedule: []const u8,
    generated_scan_schedule: []const u8,
    generated_row_pipeline_schedule: []const u8,
    launch: []const u8,
};

pub const TuningBundle = struct {
    entries: [std.enums.values(TuningDomain).len]?TuningBinding = @splat(null),

    pub fn init(bindings: []const TuningBinding) TuningBundle {
        var bundle: TuningBundle = .{};
        for (bindings) |binding| bundle.set(binding);
        return bundle;
    }

    pub fn of(binding: TuningBinding) TuningBundle {
        var bundle: TuningBundle = .{};
        bundle.set(binding);
        return bundle;
    }

    pub fn ofArtifact(domain: TuningDomain, bytes: []const u8) TuningBundle {
        var bundle: TuningBundle = .{};
        bundle.setArtifact(domain, bytes);
        return bundle;
    }

    pub fn ofFamilyReader(reader: *const kernel_library.tuning.FamilyTuningReader) TuningBundle {
        var bundle: TuningBundle = .{};
        bundle.setFamilyReader(reader);
        return bundle;
    }

    pub fn get(self: TuningBundle, comptime domain: TuningDomain) ?domain.Value() {
        const entry = self.entries[@backingInt(domain)] orelse return null;
        if (std.meta.activeTag(entry) != domain) return null;
        return @field(entry, @tagName(domain));
    }

    pub fn artifact(self: TuningBundle, domain: TuningDomain) []const u8 {
        const entry = self.entries[@backingInt(domain)] orelse return &.{};
        if (std.meta.activeTag(entry) != domain) return &.{};
        return switch (entry) {
            .family => |source| switch (source) {
                .artifact => |bytes| bytes,
                .reader => &.{},
            },
            .matrix_product_schedule,
            .generated_scan_schedule,
            .generated_row_pipeline_schedule,
            .launch,
            => |bytes| bytes,
        };
    }

    pub fn familyReader(self: TuningBundle) ?*const kernel_library.tuning.FamilyTuningReader {
        const source = self.get(.family) orelse return null;
        return switch (source) {
            .reader => |reader| reader,
            .artifact => null,
        };
    }

    pub fn set(self: *TuningBundle, binding: TuningBinding) void {
        const domain = std.meta.activeTag(binding);
        const index = @backingInt(domain);
        switch (binding) {
            .family => |source| switch (source) {
                .artifact => |bytes| {
                    self.entries[index] = if (bytes.len != 0) binding else null;
                },
                .reader => self.entries[index] = binding,
            },
            .matrix_product_schedule,
            .generated_scan_schedule,
            .generated_row_pipeline_schedule,
            .launch,
            => |bytes| {
                self.entries[index] = if (bytes.len != 0) binding else null;
            },
        }
    }

    pub fn setArtifact(self: *TuningBundle, domain: TuningDomain, bytes: []const u8) void {
        if (bytes.len == 0) {
            self.clear(domain);
            return;
        }
        const binding: TuningBinding = switch (domain) {
            .family => .{ .family = .{ .artifact = bytes } },
            .matrix_product_schedule => .{ .matrix_product_schedule = bytes },
            .generated_scan_schedule => .{ .generated_scan_schedule = bytes },
            .generated_row_pipeline_schedule => .{ .generated_row_pipeline_schedule = bytes },
            .launch => .{ .launch = bytes },
        };
        self.set(binding);
    }

    pub fn setFamilyReader(
        self: *TuningBundle,
        reader: ?*const kernel_library.tuning.FamilyTuningReader,
    ) void {
        if (reader) |present| {
            self.set(.{ .family = .{ .reader = present } });
        } else if (self.familyReader() != null) {
            self.clear(.family);
        }
    }

    pub fn clear(self: *TuningBundle, domain: TuningDomain) void {
        self.entries[@backingInt(domain)] = null;
    }

    pub fn has(self: TuningBundle, domain: TuningDomain) bool {
        const entry = self.entries[@backingInt(domain)] orelse return false;
        return std.meta.activeTag(entry) == domain;
    }

    pub fn isEmpty(self: TuningBundle) bool {
        for (self.entries) |entry| {
            if (entry != null) return false;
        }
        return true;
    }

    pub fn count(self: TuningBundle) usize {
        var total: usize = 0;
        for (self.entries) |entry| {
            if (entry != null) total += 1;
        }
        return total;
    }

    pub fn with(self: TuningBundle, binding: TuningBinding) TuningBundle {
        var copy = self;
        copy.set(binding);
        return copy;
    }

    pub fn withArtifact(self: TuningBundle, domain: TuningDomain, bytes: []const u8) TuningBundle {
        var copy = self;
        copy.setArtifact(domain, bytes);
        return copy;
    }

    pub fn withFamilyReader(
        self: TuningBundle,
        reader: *const kernel_library.tuning.FamilyTuningReader,
    ) TuningBundle {
        var copy = self;
        copy.setFamilyReader(reader);
        return copy;
    }

    pub fn eql(self: TuningBundle, other: TuningBundle) bool {
        for (self.entries, other.entries) |lhs, rhs| {
            if (lhs == null and rhs == null) continue;
            if (lhs == null or rhs == null) return false;
            if (std.meta.activeTag(lhs.?) != std.meta.activeTag(rhs.?)) return false;
            switch (lhs.?) {
                .family => |lhs_source| switch (lhs_source) {
                    .reader => |lhs_reader| switch (rhs.?.family) {
                        .reader => |rhs_reader| if (lhs_reader != rhs_reader) return false,
                        .artifact => return false,
                    },
                    .artifact => |lhs_bytes| switch (rhs.?.family) {
                        .artifact => |rhs_bytes| {
                            if (!std.mem.eql(u8, lhs_bytes, rhs_bytes)) return false;
                        },
                        .reader => return false,
                    },
                },
                .matrix_product_schedule => |lhs_bytes| {
                    if (!std.mem.eql(u8, lhs_bytes, rhs.?.matrix_product_schedule)) return false;
                },
                .generated_scan_schedule => |lhs_bytes| {
                    if (!std.mem.eql(u8, lhs_bytes, rhs.?.generated_scan_schedule)) return false;
                },
                .generated_row_pipeline_schedule => |lhs_bytes| {
                    const rhs_bytes = rhs.?.generated_row_pipeline_schedule;
                    if (!std.mem.eql(u8, lhs_bytes, rhs_bytes)) return false;
                },
                .launch => |lhs_bytes| {
                    if (!std.mem.eql(u8, lhs_bytes, rhs.?.launch)) return false;
                },
            }
        }
        return true;
    }
};
