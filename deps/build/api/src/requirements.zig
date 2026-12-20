const std = @import("std");
pub const capacity = @import("capacity.zig");

pub const version: u16 = 7;
pub const step_bytes_max: usize = 128;
pub const directory_bytes_max: usize = 256;
pub const evidence_ref_bytes_max: usize = 512;

const mebibyte: u64 = 1024 * 1024;

pub const ResourceClass = enum {
    ordinary,
    heavy,
};

pub const Placement = enum {
    local,
    site,
    site_first,
};

pub const Repository = enum {
    snapshot,
    history,
};

pub const PlatformOs = enum {
    host,
    linux,
    macos,
    windows,
    freebsd,
    netbsd,
    openbsd,
};

pub const PlatformArchitecture = enum {
    host,
    aarch64,
    x86_64,
};

pub const Executable = enum(u8) {
    zig,
    lean,
    lake,
    z3,
    node,

    pub fn text(executable: Executable) []const u8 {
        return @tagName(executable);
    }
};

pub const executable_values = std.meta.tags(Executable).*;
pub const executable_capacity: usize = executable_values.len;
pub const ExecutablesInitError = error{
    DuplicateExecutable,
    TooManyExecutables,
};

pub const Executables = struct {
    included: [executable_capacity]bool = @splat(false),

    pub fn init(values: []const Executable) ExecutablesInitError!Executables {
        if (values.len > executable_capacity) return error.TooManyExecutables;
        var result: Executables = .{};
        for (values) |value| {
            if (result.contains(value)) return error.DuplicateExecutable;
            result.include(value);
        }
        return result;
    }

    pub fn include(executables: *Executables, executable: Executable) void {
        const index: usize = @backingInt(executable);
        std.debug.assert(index < executables.included.len);
        executables.included[index] = true;
    }

    pub fn merge(executables: *Executables, other: Executables) void {
        for (&executables.included, other.included) |*included, candidate| {
            included.* = included.* or candidate;
        }
    }

    pub fn contains(executables: Executables, executable: Executable) bool {
        const index: usize = @backingInt(executable);
        std.debug.assert(index < executables.included.len);
        return executables.included[index];
    }

    pub fn count(executables: Executables) usize {
        var result: usize = 0;
        for (executables.included) |included| result += @intFromBool(included);
        return result;
    }

    pub fn jsonStringify(executables: Executables, writer: anytype) !void {
        try writer.beginArray();
        inline for (executable_values) |executable| {
            if (executables.contains(executable)) try writer.write(executable.text());
        }
        try writer.endArray();
    }

    pub fn jsonParse(
        allocator: std.mem.Allocator,
        source: anytype,
        options: std.json.ParseOptions,
    ) std.json.ParseError(@TypeOf(source.*))!Executables {
        if (.array_begin != try source.next()) return error.UnexpectedToken;
        var result: Executables = .{};
        var parsed_count: usize = 0;
        while (try source.peekNextTokenType() != .array_end) {
            if (parsed_count == executable_capacity) return error.Overflow;
            const token = try source.nextAlloc(allocator, options.allocate.?);
            const text = switch (token) {
                inline .string, .allocated_string => |value| value,
                else => return error.UnexpectedToken,
            };
            const executable = std.meta.stringToEnum(Executable, text) orelse
                return error.UnexpectedToken;
            if (result.contains(executable)) return error.DuplicateField;
            result.include(executable);
            parsed_count += 1;
        }
        _ = try source.next();
        return result;
    }
};

pub const Platform = struct {
    os: PlatformOs,
    architecture: PlatformArchitecture,

    pub const host = Platform{
        .os = .host,
        .architecture = .host,
    };

    pub fn matches(scope: Platform, executor: Platform) bool {
        return (scope.os == .host or scope.os == executor.os) and
            (scope.architecture == .host or scope.architecture == executor.architecture);
    }

    pub fn overlaps(left: Platform, right: Platform) bool {
        const os_overlaps = left.os == .host or right.os == .host or left.os == right.os;
        const arch_overlaps = left.architecture == .host or right.architecture == .host or
            left.architecture == right.architecture;
        return os_overlaps and arch_overlaps;
    }
};

pub const EvidenceKind = enum { measured, exploratory, defaulted };

pub const Requirement = struct {
    class: ResourceClass,
    placement: Placement,
    repository: Repository = .snapshot,
    memory_mib: u32,
    memory_bytes: ?u64 = null,
    cpu_jobs: u16,
    evidence_kind: EvidenceKind = .defaulted,
    evidence_ref: []const u8 = capacity.default_evidence_ref,
    executables: Executables = .{},
    platform: Platform,
    writes_source: bool = false,

    pub fn valid(requirement: Requirement) bool {
        return requirement.memory_mib > 0 and requirement.cpu_jobs > 0 and
            (!requirement.writes_source or requirement.placement == .local) and
            (requirement.memory_bytes == null or requirement.memory_bytes.? > 0) and
            requirement.evidence_ref.len > 0 and
            requirement.evidence_ref.len <= evidence_ref_bytes_max and
            std.mem.indexOfAny(u8, requirement.evidence_ref, "\t\r\n") == null;
    }
};

pub fn defaultRequirement(class: ResourceClass) Requirement {
    return .{
        .class = class,
        .placement = switch (class) {
            .ordinary => .local,
            .heavy => .site,
        },
        .repository = .snapshot,
        .memory_mib = @intCast(switch (class) {
            .ordinary => capacity.ordinary.process_memory_claim,
            .heavy => capacity.heavy.process_memory_claim,
        } / mebibyte),
        .cpu_jobs = @intCast(capacity.buildCpuClaim()),
        .platform = .host,
    };
}

pub fn measuredRequirement(memory_mib: u32, evidence_ref: []const u8) Requirement {
    var requirement = defaultRequirement(.ordinary);
    requirement.memory_mib = memory_mib;
    requirement.evidence_kind = .measured;
    requirement.evidence_ref = evidence_ref;
    std.debug.assert(requirement.valid());
    return requirement;
}

pub const headroom_numerator: u64 = 5;
pub const headroom_denominator: u64 = 4;
pub const measured_claim_granule_mib: u64 = 64;
pub const tree_claim_floor_mib: u64 = 1024;

pub fn headroomMib(peak_mib: u64) u64 {
    const scaled = std.math.divCeil(
        u128,
        @as(u128, peak_mib) * headroom_numerator,
        headroom_denominator,
    ) catch unreachable;
    const granules = @max(1, std.math.divCeil(u128, scaled, measured_claim_granule_mib) catch unreachable);
    return @intCast(granules * measured_claim_granule_mib);
}

pub fn headroomMibFromKib(peak_kib: u64) u64 {
    const granule_kib: u128 = measured_claim_granule_mib * 1024;
    const scaled_kib = std.math.divCeil(
        u128,
        @as(u128, peak_kib) * headroom_numerator,
        headroom_denominator,
    ) catch unreachable;
    const granules = @max(1, std.math.divCeil(u128, scaled_kib, granule_kib) catch unreachable);
    return @intCast(granules * measured_claim_granule_mib);
}

pub fn measuredClaimMib(peak_kib: u64) u64 {
    return headroomMibFromKib(peak_kib);
}

pub fn treeClaimMib(peak_kib: u64) u64 {
    const base = headroomMibFromKib(peak_kib);
    const peak_mib = std.math.divCeil(u128, peak_kib, 1024) catch unreachable;
    const reserve_mib: u128 = capacity.tree_overhead_reserve_bytes / mebibyte;
    const reserve_granules = std.math.divCeil(
        u128,
        peak_mib + reserve_mib,
        measured_claim_granule_mib,
    ) catch unreachable;
    const with_reserve: u64 = @intCast(reserve_granules * measured_claim_granule_mib);
    return @max(tree_claim_floor_mib, @max(base, with_reserve));
}

pub fn headroomMibFor(peak_mib: u64, cap: capacity.Capacity) u64 {
    if (!capacity.isConstrained(cap)) return headroomMib(peak_mib);
    const granule = capacity.scaledWorkloads(cap).measured_claim_granule_mib;
    const scaled = std.math.divCeil(
        u128,
        @as(u128, peak_mib) * headroom_numerator,
        headroom_denominator,
    ) catch unreachable;
    const granules = @max(1, std.math.divCeil(u128, scaled, granule) catch unreachable);
    return @intCast(granules * granule);
}

pub fn headroomMibFromKibFor(peak_kib: u64, cap: capacity.Capacity) u64 {
    if (!capacity.isConstrained(cap)) return headroomMibFromKib(peak_kib);
    const granule = capacity.scaledWorkloads(cap).measured_claim_granule_mib;
    const granule_kib: u128 = @as(u128, granule) * 1024;
    const scaled_kib = std.math.divCeil(
        u128,
        @as(u128, peak_kib) * headroom_numerator,
        headroom_denominator,
    ) catch unreachable;
    const granules = @max(1, std.math.divCeil(u128, scaled_kib, granule_kib) catch unreachable);
    return @intCast(granules * granule);
}

pub fn treeClaimMibFor(peak_kib: u64, cap: capacity.Capacity) u64 {
    if (!capacity.isConstrained(cap)) return treeClaimMib(peak_kib);
    const scaled = capacity.scaledWorkloads(cap);
    const base = headroomMibFromKibFor(peak_kib, cap);
    const peak_mib = std.math.divCeil(u128, peak_kib, 1024) catch unreachable;
    const reserve_mib: u128 = scaled.tree_overhead_reserve_bytes / mebibyte;
    const reserve_granules = std.math.divCeil(
        u128,
        peak_mib + reserve_mib,
        scaled.measured_claim_granule_mib,
    ) catch unreachable;
    const with_reserve: u64 = @intCast(reserve_granules * scaled.measured_claim_granule_mib);
    return @max(scaled.tree_claim_floor_mib, @max(base, with_reserve));
}

pub fn defaultRequirementFor(class: ResourceClass, cap: capacity.Capacity) Requirement {
    var requirement = defaultRequirement(class);
    if (!capacity.isConstrained(cap)) return requirement;
    const scaled = capacity.scaledWorkloads(cap);
    requirement.memory_mib = @intCast((switch (class) {
        .ordinary => scaled.default_memory_bytes,
        .heavy => scaled.fallback_memory_bytes,
    }) / mebibyte);
    std.debug.assert(requirement.valid());
    return requirement;
}

pub fn fallbackRequirementFor(cap: capacity.Capacity) Requirement {
    var requirement = fallbackRequirement();
    if (!capacity.isConstrained(cap)) return requirement;
    requirement.memory_mib = @intCast(capacity.scaledWorkloads(cap).fallback_memory_bytes / mebibyte);
    std.debug.assert(requirement.valid());
    return requirement;
}

pub const package_catalog_requirement = measuredRequirement(960, "build/api/src/requirements.zig");

pub fn fallbackRequirement() Requirement {
    var requirement = defaultRequirement(.ordinary);
    requirement.memory_mib = @intCast(capacity.fallback_memory_bytes / mebibyte);
    std.debug.assert(requirement.valid());
    return requirement;
}

pub const Lane = struct {
    step: []const u8,
    directory: []const u8,
    requirement: Requirement,
    focused_requirement: ?*const Requirement = null,
    promoted_test_filters: bool = false,
};

pub const FocusedError = error{
    MissingLane,
    DuplicateFocusedRequirement,
    InvalidRequirement,
    PlatformMismatch,
    OutOfMemory,
};

pub const Catalog = struct {
    values: []Lane = &.{},
    count: usize = 0,

    pub const AddError = error{
        DuplicateLane,
        InvalidDirectory,
        InvalidRequirement,
        InvalidStep,
        OutOfMemory,
    };

    pub fn add(
        catalog: *Catalog,
        allocator: std.mem.Allocator,
        step: []const u8,
        directory: []const u8,
        requirement: Requirement,
    ) AddError!void {
        if (!validIdentity(step, step_bytes_max)) return error.InvalidStep;
        if (!validIdentity(directory, directory_bytes_max)) {
            return error.InvalidDirectory;
        }
        if (!requirement.valid()) return error.InvalidRequirement;
        if (catalog.hasOverlapping(step, directory, requirement.platform)) {
            return error.DuplicateLane;
        }
        if (catalog.count == catalog.values.len) {
            catalog.values = try allocator.realloc(catalog.values, @max(16, 2 * catalog.values.len));
        }
        catalog.values[catalog.count] = .{
            .step = step,
            .directory = directory,
            .requirement = requirement,
        };
        catalog.count += 1;
    }

    pub fn deinit(catalog: Catalog, allocator: std.mem.Allocator) void {
        for (catalog.items()) |lane| {
            if (lane.focused_requirement) |focused| allocator.destroy(focused);
        }
        allocator.free(catalog.values);
    }

    pub fn addFocused(
        catalog: *Catalog,
        allocator: std.mem.Allocator,
        step: []const u8,
        directory: []const u8,
        requirement: Requirement,
        promoted_test_filters: bool,
    ) FocusedError!void {
        if (!requirement.valid()) return error.InvalidRequirement;
        var matched_lane = false;
        for (catalog.values[0..catalog.count]) |*lane| {
            if (!std.mem.eql(u8, lane.step, step) or
                !std.mem.eql(u8, lane.directory, directory)) continue;
            matched_lane = true;
            if (!std.meta.eql(lane.requirement.platform, requirement.platform)) continue;
            if (lane.focused_requirement != null) return error.DuplicateFocusedRequirement;
            std.debug.assert(lane.focused_requirement == null);
            const focused = try allocator.create(Requirement);
            focused.* = requirement;
            lane.focused_requirement = focused;
            lane.promoted_test_filters = promoted_test_filters;
            return;
        }
        return if (matched_lane) error.PlatformMismatch else error.MissingLane;
    }

    pub fn hasLane(
        catalog: *const Catalog,
        step: []const u8,
        directory: []const u8,
    ) bool {
        return catalog.get(step, directory) != null;
    }

    pub fn get(
        catalog: *const Catalog,
        step: []const u8,
        directory: []const u8,
    ) ?Lane {
        for (catalog.items()) |lane| {
            if (std.mem.eql(u8, lane.step, step) and
                std.mem.eql(u8, lane.directory, directory))
            {
                return lane;
            }
        }
        return null;
    }

    pub fn getForPlatform(
        catalog: *const Catalog,
        step: []const u8,
        directory: []const u8,
        platform: Platform,
    ) ?Lane {
        for (catalog.items()) |lane| {
            if (std.mem.eql(u8, lane.step, step) and
                std.mem.eql(u8, lane.directory, directory) and
                lane.requirement.platform.matches(platform))
            {
                return lane;
            }
        }
        return null;
    }

    fn hasOverlapping(
        catalog: *const Catalog,
        step: []const u8,
        directory: []const u8,
        platform: Platform,
    ) bool {
        for (catalog.items()) |lane| {
            if (std.mem.eql(u8, lane.step, step) and
                std.mem.eql(u8, lane.directory, directory) and
                lane.requirement.platform.overlaps(platform))
            {
                return true;
            }
        }
        return false;
    }

    pub fn items(catalog: *const Catalog) []const Lane {
        return catalog.values[0..catalog.count];
    }

    pub fn jsonStringify(catalog: Catalog, writer: anytype) !void {
        try writer.beginObject();
        for (catalog.items(), 0..) |lane, index| {
            if (stepAppearsBefore(catalog.items(), index)) continue;
            try writer.objectField(lane.step);
            try writer.beginArray();
            for (catalog.items(), 0..) |candidate, candidate_index| {
                if (!std.mem.eql(u8, candidate.step, lane.step)) continue;
                if (laneAppearsBefore(catalog.items(), candidate_index)) continue;
                try writeGroupedWireLane(catalog.items(), candidate_index, writer);
            }
            try writer.endArray();
        }
        try writer.endObject();
    }

    pub fn jsonParse(
        allocator: std.mem.Allocator,
        source: anytype,
        options: std.json.ParseOptions,
    ) std.json.ParseError(@TypeOf(source.*))!Catalog {
        var catalog: Catalog = .{};
        try catalog.parseInto(allocator, source, options);
        return catalog;
    }

    fn parseInto(
        catalog: *Catalog,
        allocator: std.mem.Allocator,
        source: anytype,
        options: std.json.ParseOptions,
    ) std.json.ParseError(@TypeOf(source.*))!void {
        std.debug.assert(catalog.count == 0);
        if (.object_begin != try source.next()) return error.UnexpectedToken;
        while (true) {
            const token = try source.nextAlloc(allocator, options.allocate.?);
            const step = switch (token) {
                inline .string, .allocated_string => |value| value,
                .object_end => break,
                else => return error.UnexpectedToken,
            };
            if (catalog.containsStep(step)) return error.DuplicateField;
            try parseGroup(catalog, step, allocator, source, options);
        }
    }

    fn containsStep(catalog: *const Catalog, step: []const u8) bool {
        for (catalog.items()) |lane| {
            if (std.mem.eql(u8, lane.step, step)) return true;
        }
        return false;
    }
};

pub const Manifest = struct {
    schema_version: u16,
    requirements: Catalog,

    pub fn init(requirements: Catalog) Manifest {
        std.debug.assert(requirements.count > 0);
        return .{
            .schema_version = version,
            .requirements = requirements,
        };
    }

    pub fn jsonStringify(manifest: Manifest, writer: anytype) !void {
        try writer.beginObject();
        try writer.objectField("schema_version");
        try writer.write(manifest.schema_version);
        try writer.objectField("requirements");
        try writer.write(manifest.requirements);
        try writer.endObject();
    }

    pub fn jsonParse(
        allocator: std.mem.Allocator,
        source: anytype,
        options: std.json.ParseOptions,
    ) std.json.ParseError(@TypeOf(source.*))!Manifest {
        var catalog: Catalog = .{};
        var schema_version: ?u16 = null;
        var requirements_seen = false;
        var compatible_options = options;
        compatible_options.ignore_unknown_fields = true;
        compatible_options.duplicate_field_behavior = .@"error";
        if (.object_begin != try source.next()) return error.UnexpectedToken;
        while (true) {
            const token = try source.nextAlloc(allocator, options.allocate.?);
            const name = switch (token) {
                inline .string, .allocated_string => |value| value,
                .object_end => break,
                else => return error.UnexpectedToken,
            };
            if (std.mem.eql(u8, name, "schema_version")) {
                if (schema_version != null) return error.DuplicateField;
                schema_version = try std.json.innerParse(
                    u16,
                    allocator,
                    source,
                    compatible_options,
                );
            } else if (std.mem.eql(u8, name, "requirements")) {
                if (requirements_seen) return error.DuplicateField;
                requirements_seen = true;
                try catalog.parseInto(allocator, source, compatible_options);
            } else {
                try source.skipValue();
            }
        }
        if (schema_version == null or !requirements_seen) return error.MissingField;
        if (schema_version.? != version or catalog.count == 0) {
            return error.UnexpectedToken;
        }
        return .{
            .schema_version = schema_version.?,
            .requirements = catalog,
        };
    }
};

const WirePlatformRequirement = struct {
    class: ResourceClass,
    placement: Placement,
    repository: Repository,
    memory_mib: u32,
    memory_bytes: ?u64 = null,
    cpu_jobs: u16,
    evidence_kind: EvidenceKind = .defaulted,
    evidence_ref: []const u8 = capacity.default_evidence_ref,
    executables: Executables,
    platform: Platform,
    focused_requirement: ?Requirement = null,
    promoted_test_filters: bool = false,
    writes_source: bool = false,

    pub fn jsonStringify(entry: WirePlatformRequirement, writer: anytype) !void {
        try writer.beginObject();
        inline for (@typeInfo(WirePlatformRequirement).@"struct".field_names) |field_name| {
            const emit = if (comptime std.mem.eql(u8, field_name, "focused_requirement"))
                entry.focused_requirement != null
            else if (comptime std.mem.eql(u8, field_name, "promoted_test_filters"))
                entry.promoted_test_filters
            else if (comptime std.mem.eql(u8, field_name, "writes_source"))
                entry.writes_source
            else
                true;
            if (emit) {
                try writer.objectField(field_name);
                try writer.write(@field(entry, field_name));
            }
        }
        try writer.endObject();
    }

    fn from(lane: Lane) WirePlatformRequirement {
        return .{
            .class = lane.requirement.class,
            .placement = lane.requirement.placement,
            .repository = lane.requirement.repository,
            .memory_mib = lane.requirement.memory_mib,
            .memory_bytes = lane.requirement.memory_bytes,
            .cpu_jobs = lane.requirement.cpu_jobs,
            .evidence_kind = lane.requirement.evidence_kind,
            .evidence_ref = lane.requirement.evidence_ref,
            .executables = lane.requirement.executables,
            .platform = lane.requirement.platform,
            .focused_requirement = if (lane.focused_requirement) |focused| focused.* else null,
            .promoted_test_filters = lane.promoted_test_filters,
            .writes_source = lane.requirement.writes_source,
        };
    }

    fn requirement(wire: WirePlatformRequirement) Requirement {
        return .{
            .class = wire.class,
            .placement = wire.placement,
            .repository = wire.repository,
            .memory_mib = wire.memory_mib,
            .memory_bytes = wire.memory_bytes,
            .cpu_jobs = wire.cpu_jobs,
            .evidence_kind = wire.evidence_kind,
            .evidence_ref = wire.evidence_ref,
            .executables = wire.executables,
            .platform = wire.platform,
            .writes_source = wire.writes_source,
        };
    }
};

const WireLane = struct {
    directory: []const u8,
    class: ResourceClass,
    placement: Placement,
    repository: Repository,
    memory_mib: u32,
    memory_bytes: ?u64 = null,
    cpu_jobs: u16,
    evidence_kind: EvidenceKind = .defaulted,
    evidence_ref: []const u8 = capacity.default_evidence_ref,
    executables: Executables,
    platform: Platform,
    focused_requirement: ?Requirement = null,
    promoted_test_filters: bool = false,
    writes_source: bool = false,
    platform_requirements: []const WirePlatformRequirement = &.{},

    pub fn jsonStringify(lane: WireLane, writer: anytype) !void {
        try writer.beginObject();
        inline for (@typeInfo(WireLane).@"struct".field_names) |field_name| {
            const emit = if (comptime std.mem.eql(u8, field_name, "focused_requirement"))
                lane.focused_requirement != null
            else if (comptime std.mem.eql(u8, field_name, "promoted_test_filters"))
                lane.promoted_test_filters
            else if (comptime std.mem.eql(u8, field_name, "writes_source"))
                lane.writes_source
            else if (comptime std.mem.eql(u8, field_name, "platform_requirements"))
                lane.platform_requirements.len != 0
            else
                true;
            if (emit) {
                try writer.objectField(field_name);
                try writer.write(@field(lane, field_name));
            }
        }
        try writer.endObject();
    }

    fn from(lane: Lane) WireLane {
        return .{
            .directory = lane.directory,
            .class = lane.requirement.class,
            .placement = lane.requirement.placement,
            .repository = lane.requirement.repository,
            .memory_mib = lane.requirement.memory_mib,
            .memory_bytes = lane.requirement.memory_bytes,
            .cpu_jobs = lane.requirement.cpu_jobs,
            .evidence_kind = lane.requirement.evidence_kind,
            .evidence_ref = lane.requirement.evidence_ref,
            .executables = lane.requirement.executables,
            .platform = lane.requirement.platform,
            .focused_requirement = if (lane.focused_requirement) |focused| focused.* else null,
            .promoted_test_filters = lane.promoted_test_filters,
            .writes_source = lane.requirement.writes_source,
        };
    }

    fn requirement(wire: WireLane) Requirement {
        return .{
            .class = wire.class,
            .placement = wire.placement,
            .repository = wire.repository,
            .memory_mib = wire.memory_mib,
            .memory_bytes = wire.memory_bytes,
            .cpu_jobs = wire.cpu_jobs,
            .evidence_kind = wire.evidence_kind,
            .evidence_ref = wire.evidence_ref,
            .executables = wire.executables,
            .platform = wire.platform,
            .writes_source = wire.writes_source,
        };
    }
};

fn writeGroupedWireLane(lanes: []const Lane, first_index: usize, writer: anytype) !void {
    const primary = lanes[first_index];
    var matching_count: usize = 0;
    for (lanes[first_index..]) |candidate| {
        if (std.mem.eql(u8, candidate.step, primary.step) and
            std.mem.eql(u8, candidate.directory, primary.directory))
        {
            matching_count += 1;
        }
    }
    if (matching_count == 1) {
        try writer.write(WireLane.from(primary));
        return;
    }
    var wire = WireLane.from(primary);
    wire.platform = .host;
    if (wire.focused_requirement) |*focused| focused.platform = .host;
    try writer.beginObject();
    inline for (@typeInfo(WireLane).@"struct".field_names) |field_name| {
        if (comptime std.mem.eql(u8, field_name, "platform_requirements")) {
            try writer.objectField("platform_requirements");
            try writer.beginArray();
            for (lanes[first_index..]) |candidate| {
                if (!std.mem.eql(u8, candidate.step, primary.step) or
                    !std.mem.eql(u8, candidate.directory, primary.directory)) continue;
                try writer.write(WirePlatformRequirement.from(candidate));
            }
            try writer.endArray();
        } else {
            const emit = if (comptime std.mem.eql(u8, field_name, "focused_requirement"))
                wire.focused_requirement != null
            else if (comptime std.mem.eql(u8, field_name, "promoted_test_filters"))
                wire.promoted_test_filters
            else if (comptime std.mem.eql(u8, field_name, "writes_source"))
                wire.writes_source
            else
                true;
            if (emit) {
                try writer.objectField(field_name);
                try writer.write(@field(wire, field_name));
            }
        }
    }
    try writer.endObject();
}

fn laneAppearsBefore(lanes: []const Lane, index: usize) bool {
    std.debug.assert(index < lanes.len);
    for (lanes[0..index]) |lane| {
        if (std.mem.eql(u8, lane.step, lanes[index].step) and
            std.mem.eql(u8, lane.directory, lanes[index].directory))
        {
            return true;
        }
    }
    return false;
}

fn addParsedLane(
    catalog: *Catalog,
    allocator: std.mem.Allocator,
    step: []const u8,
    directory: []const u8,
    requirement: Requirement,
    focused_requirement: ?Requirement,
    promoted_test_filters: bool,
) error{ DuplicateField, OutOfMemory, UnexpectedToken }!void {
    catalog.add(allocator, step, directory, requirement) catch |err| {
        return switch (err) {
            error.DuplicateLane => error.DuplicateField,
            error.OutOfMemory => error.OutOfMemory,
            error.InvalidDirectory,
            error.InvalidRequirement,
            error.InvalidStep,
            => error.UnexpectedToken,
        };
    };
    if (focused_requirement) |focused| {
        catalog.addFocused(
            allocator,
            step,
            directory,
            focused,
            promoted_test_filters,
        ) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.UnexpectedToken,
        };
    } else {
        catalog.values[catalog.count - 1].promoted_test_filters = promoted_test_filters;
    }
}

fn parseGroup(
    catalog: *Catalog,
    step: []const u8,
    allocator: std.mem.Allocator,
    source: anytype,
    options: std.json.ParseOptions,
) std.json.ParseError(@TypeOf(source.*))!void {
    if (.array_begin != try source.next()) return error.UnexpectedToken;
    var group_count: u16 = 0;
    while (try source.peekNextTokenType() != .array_end) {
        var compatible_options = options;
        compatible_options.ignore_unknown_fields = true;
        compatible_options.duplicate_field_behavior = .@"error";
        const wire = try std.json.innerParse(WireLane, allocator, source, compatible_options);
        if (wire.platform_requirements.len > 0) {
            for (wire.platform_requirements) |entry| {
                try addParsedLane(
                    catalog,
                    allocator,
                    step,
                    wire.directory,
                    entry.requirement(),
                    entry.focused_requirement,
                    entry.promoted_test_filters,
                );
            }
        } else {
            try addParsedLane(
                catalog,
                allocator,
                step,
                wire.directory,
                wire.requirement(),
                wire.focused_requirement,
                wire.promoted_test_filters,
            );
        }
        group_count += 1;
    }
    _ = try source.next();
    if (group_count == 0) return error.UnexpectedToken;
}

fn stepAppearsBefore(lanes: []const Lane, index: usize) bool {
    std.debug.assert(index < lanes.len);
    for (lanes[0..index]) |lane| {
        if (std.mem.eql(u8, lane.step, lanes[index].step)) return true;
    }
    return false;
}

fn validIdentity(value: []const u8, maximum: usize) bool {
    return value.len > 0 and value.len <= maximum and
        std.mem.indexOfAny(u8, value, "\t\r\n") == null;
}

const ordinary = defaultRequirement(.ordinary);

const OldWireLane = struct {
    directory: []const u8,
    class: ResourceClass,
    placement: Placement,
    repository: Repository,
    memory_mib: u32,
    cpu_jobs: u16,
    platform: Platform,
};
const OldWireManifest = struct {
    schema_version: u16,
    requirements: struct { @"test": []const OldWireLane },
};

fn parseManifestOnBoundedStack(failure: *?anyerror) void {
    parseBoundedManifest() catch |err| {
        failure.* = err;
    };
}

fn parseBoundedManifest() !void {
    const bytes = "{\"schema_version\":7,\"requirements\":{\"test\":[{" ++
        "\"directory\":\"lib/syndicate/host\",\"class\":\"ordinary\"," ++
        "\"placement\":\"site_first\",\"repository\":\"snapshot\"," ++
        "\"memory_mib\":3584,\"cpu_jobs\":4,\"executables\":[]," ++
        "\"platform\":{\"os\":\"host\",\"architecture\":\"host\"}," ++
        "\"focused_requirement\":null,\"promoted_test_filters\":true}]}}";
    const parsed = try std.json.parseFromSlice(Manifest, std.testing.allocator, bytes, .{});
    defer parsed.deinit();
    const lane = parsed.value.requirements.get("test", "lib/syndicate/host").?;
    try std.testing.expectEqual(@as(u32, 3584), lane.requirement.memory_mib);
    try std.testing.expect(lane.promoted_test_filters);
}
