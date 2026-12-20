const std = @import("std");
const builtin = @import("builtin");

const fs_io = std.Options.debug_io;
const gibibyte: u64 = 1024 * 1024 * 1024;
const max_cgroup_bytes = 16 * 1024;
const max_path_bytes = 4096;
const max_value_bytes = 256;
const online_cpus_path = "/sys/devices/system/cpu/online";
const capacity_policy = @embedFile("capacity.policy");
const max_capacity_policy_bytes = 1024;
const workload_declarations = @embedFile("capacity.workloads");
const mebibyte: u64 = 1024 * 1024;

pub const max_waiters_per_lane: u32 = 64;
pub const max_queue_lanes: u32 = 2;
pub const max_ticket: u64 = std.math.maxInt(u64);
pub const max_u64: u64 = std.math.maxInt(u64);
pub const cpu_environment = "TINY_BUILD_RESOURCE_CPU_COUNT";
pub const memory_environment = "TINY_BUILD_RESOURCE_TOTAL_MIB";
pub const effective_cpu_environment = "TINY_BUILD_EFFECTIVE_CPU_COUNT";
pub const effective_memory_environment = "TINY_BUILD_EFFECTIVE_TOTAL_MIB";
pub const effective_tree_environment = "TINY_BUILD_EFFECTIVE_TREE_MIB";
pub const memory_profile_environment = "TINY_MEMORY_PROFILE";
pub const constrained_threshold_bytes: u64 = 8 * gibibyte;
const scale_reference_bytes: u64 = 16 * gibibyte;
const default_tree_claim_floor_mib: u64 = 1024;
const default_measured_claim_granule_mib: u64 = 64;

pub const MemoryProfile = enum {
    standard,
    toaster,
};

pub fn parseMemoryProfile(text: []const u8) ?MemoryProfile {
    if (std.mem.eql(u8, text, "standard") or std.mem.eql(u8, text, "default")) return .standard;
    if (std.mem.eql(u8, text, "toaster")) return .toaster;
    return null;
}

pub const Limits = struct {
    ordinary_max_slots: u32,
    heavy_max_slots: u32,
    max_cpu_tokens: u32,
    max_resource_fds: u32,
};

pub const limits: Limits = parsed: {
    if (capacity_policy.len >= max_capacity_policy_bytes) {
        @compileError("capacity policy exceeds its byte bound");
    }
    const value = parseLimits(capacity_policy) catch |err|
        @compileError("invalid capacity policy: " ++ @errorName(err));
    if (upgradedLeaseDescriptors(value.max_cpu_tokens) > value.max_resource_fds) {
        @compileError("an upgraded lease at the CPU token limit exceeds the descriptor limit");
    }
    break :parsed value;
};
pub const max_resource_fds: u32 = limits.max_resource_fds;

fn upgradedLeaseDescriptors(cpu_weight: u32) u32 {
    return 2 + cpu_weight + 1;
}

pub const default_evidence_ref = "build/api/src/capacity.workloads";
pub const host_reserve_bytes: u64 = workloads.host_reserve_mib * mebibyte;
pub const default_memory_bytes: u64 = workloads.default_memory_claim_mib * mebibyte;
pub const fallback_memory_bytes: u64 = workloads.fallback_memory_claim_mib * mebibyte;
pub const toolchain_memory_bytes: u64 = workloads.toolchain_memory_claim_mib * mebibyte;
pub const tree_overhead_reserve_bytes: u64 = workloads.tree_overhead_reserve_mib * mebibyte;
pub const test_step_memory_bytes: u64 = workloads.test_step_memory_claim_mib * mebibyte;
pub const compile_step_memory_bytes: u64 = workloads.compile_step_memory_claim_mib * mebibyte;
const build_cpu_claim: u32 = workloads.build_cpu_claim;
pub const zig_package_memory_bytes: u64 = workloads.zig_package_memory_claim_mib * mebibyte;
const zig_package_cpu_claim: u32 = workloads.zig_package_cpu_claim;

comptime {
    if (compile_step_memory_bytes > test_step_memory_bytes) {
        @compileError("the compile step claim exceeds the test step claim");
    }
    if (default_memory_bytes > fallback_memory_bytes) {
        @compileError("the default claim exceeds the fallback claim");
    }
    if (build_cpu_claim > limits.max_cpu_tokens) {
        @compileError("the build CPU claim exceeds the CPU token limit");
    }
    if (zig_package_cpu_claim > limits.max_cpu_tokens) {
        @compileError("the Zig package CPU claim exceeds the CPU token limit");
    }
    if (zig_package_memory_bytes <= tree_overhead_reserve_bytes) {
        @compileError("the Zig package claim leaves its Maker no budget");
    }
}

const Workloads = struct {
    host_reserve_mib: u32,
    default_memory_claim_mib: u32,
    fallback_memory_claim_mib: u32,
    toolchain_memory_claim_mib: u32,
    tree_overhead_reserve_mib: u32,
    test_step_memory_claim_mib: u32,
    compile_step_memory_claim_mib: u32,
    build_cpu_claim: u32,
    zig_package_memory_claim_mib: u32,
    zig_package_cpu_claim: u32,
};

const workloads = parseWorkloads(workload_declarations) catch |err|
    @compileError("invalid workload declarations: " ++ @errorName(err));

const TomlSetting = struct {
    name: []const u8,
    value: []const u8,
};

fn parseTomlSetting(raw_line: []const u8) !?TomlSetting {
    const without_comment = if (std.mem.indexOfScalar(u8, raw_line, '#')) |comment|
        raw_line[0..comment]
    else
        raw_line;
    const trimmed = std.mem.trim(u8, without_comment, " \t\r");
    if (trimmed.len == 0) return null;
    const separator = std.mem.indexOfScalar(u8, trimmed, '=') orelse
        return error.MissingEquals;
    const name = std.mem.trim(u8, trimmed[0..separator], " \t");
    const value = std.mem.trim(u8, trimmed[separator + 1 ..], " \t");
    if (name.len == 0) return error.MissingEquals;
    return .{ .name = name, .value = value };
}

fn parseWorkloads(text: []const u8) !Workloads {
    @setEvalBranchQuota(10_000);
    if (text.len >= max_capacity_policy_bytes) return error.CapacityExceeded;
    var result = std.mem.zeroes(Workloads);
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        const setting = (try parseTomlSetting(line)) orelse continue;
        var found = false;
        inline for (comptime std.meta.fieldNames(Workloads)) |field| {
            if (std.mem.eql(u8, setting.name, field)) {
                if (@field(result, field) != 0) return error.DuplicateSetting;
                @field(result, field) = try positive(u32, setting.value);
                found = true;
            }
        }
        if (!found) return error.UnknownSetting;
    }
    inline for (comptime std.meta.fieldNames(Workloads)) |field| {
        if (@field(result, field) == 0) return error.MissingSetting;
    }
    return result;
}

pub fn buildCpuClaim() u32 {
    return build_cpu_claim;
}

pub fn zigPackageCpuClaim() u32 {
    return zig_package_cpu_claim;
}

pub const Capacity = struct {
    cpu_count: usize,
    memory_bytes: u64,
    cpu_limited: bool = false,
    memory_limited: bool = false,
    tree_bytes: ?u64 = null,
    operating: ?Admission = null,
    profile: MemoryProfile = .standard,

    pub fn init(cpu_count: usize, memory_bytes: u64) Capacity {
        return .{
            .cpu_count = @max(1, cpu_count),
            .memory_bytes = @max(1, memory_bytes),
        };
    }
};

pub const ScaledWorkloads = struct {
    host_reserve_bytes: u64,
    default_memory_bytes: u64,
    fallback_memory_bytes: u64,
    toolchain_memory_bytes: u64,
    tree_overhead_reserve_bytes: u64,
    test_step_memory_bytes: u64,
    compile_step_memory_bytes: u64,
    zig_package_memory_bytes: u64,
    tree_claim_floor_mib: u64,
    measured_claim_granule_mib: u64,
};

pub fn isConstrained(cap: Capacity) bool {
    return cap.profile == .toaster or cap.memory_bytes <= constrained_threshold_bytes;
}

fn scaleBytes(base_bytes: u64, basis_bytes: u64) u64 {
    const scaled: u64 = @intCast((@as(u128, base_bytes) * @as(u128, basis_bytes)) / @as(u128, scale_reference_bytes));
    return @max(mebibyte, scaled);
}

fn scaleMib(base_mib: u64, basis_bytes: u64) u64 {
    const scaled: u64 = @intCast((@as(u128, base_mib) * @as(u128, basis_bytes)) / @as(u128, scale_reference_bytes));
    return @max(1, scaled);
}

pub fn scaledWorkloads(cap: Capacity) ScaledWorkloads {
    if (!isConstrained(cap)) {
        return .{
            .host_reserve_bytes = host_reserve_bytes,
            .default_memory_bytes = default_memory_bytes,
            .fallback_memory_bytes = fallback_memory_bytes,
            .toolchain_memory_bytes = toolchain_memory_bytes,
            .tree_overhead_reserve_bytes = tree_overhead_reserve_bytes,
            .test_step_memory_bytes = test_step_memory_bytes,
            .compile_step_memory_bytes = compile_step_memory_bytes,
            .zig_package_memory_bytes = zig_package_memory_bytes,
            .tree_claim_floor_mib = default_tree_claim_floor_mib,
            .measured_claim_granule_mib = default_measured_claim_granule_mib,
        };
    }
    const basis = @min(cap.memory_bytes, constrained_threshold_bytes);
    const granule_mib = scaleMib(default_measured_claim_granule_mib, basis);
    const raw_floor_mib = scaleMib(default_tree_claim_floor_mib, basis);
    const floor_granules = std.math.divCeil(u64, raw_floor_mib, granule_mib) catch unreachable;
    const floor_mib = floor_granules * granule_mib;
    const host_reserve = @min(scaleBytes(host_reserve_bytes, basis), cap.memory_bytes / 4);
    const tree_overhead = scaleBytes(tree_overhead_reserve_bytes, basis);
    const test_step = scaleBytes(test_step_memory_bytes, basis);
    const compile_step = @min(test_step, scaleBytes(compile_step_memory_bytes, basis));
    const default_mem = scaleBytes(default_memory_bytes, basis);
    const fallback_mem = @max(default_mem, scaleBytes(fallback_memory_bytes, basis));
    const zig_pkg_mem = @max(tree_overhead + mebibyte, scaleBytes(zig_package_memory_bytes, basis));
    return .{
        .host_reserve_bytes = host_reserve,
        .default_memory_bytes = default_mem,
        .fallback_memory_bytes = fallback_mem,
        .toolchain_memory_bytes = @max(fallback_mem, scaleBytes(toolchain_memory_bytes, basis)),
        .tree_overhead_reserve_bytes = tree_overhead,
        .test_step_memory_bytes = test_step,
        .compile_step_memory_bytes = compile_step,
        .zig_package_memory_bytes = zig_pkg_mem,
        .tree_claim_floor_mib = floor_mib,
        .measured_claim_granule_mib = granule_mib,
    };
}

pub fn scaledPolicy(base: Policy, cap: Capacity) Policy {
    if (!isConstrained(cap)) return base;
    const scaled = scaledWorkloads(cap);
    const claim = if (base.process_memory_claim == default_memory_bytes)
        scaled.default_memory_bytes
    else if (base.process_memory_claim == fallback_memory_bytes)
        scaled.fallback_memory_bytes
    else
        scaleBytes(base.process_memory_claim, @min(cap.memory_bytes, constrained_threshold_bytes));
    return .{
        .memory_reserve = scaled.host_reserve_bytes,
        .process_memory_claim = claim,
        .max_slots = base.max_slots,
    };
}

pub fn reservableBytesFor(cap: Capacity) u64 {
    return cap.memory_bytes -| scaledWorkloads(cap).host_reserve_bytes;
}

pub fn treeBudgetBytesFor(tree_bytes: u64, cap: Capacity) u64 {
    std.debug.assert(tree_bytes > 0);
    const budget = tree_bytes -| scaledWorkloads(cap).tree_overhead_reserve_bytes;
    std.debug.assert(budget < tree_bytes);
    return @max(1, budget);
}

pub const Policy = struct {
    memory_reserve: u64,
    process_memory_claim: u64,
    max_slots: u32,

    pub fn slots(policy: Policy, capacity: Capacity, requested: u32) u32 {
        std.debug.assert(requested > 0);
        const cpu_slots: u32 = @intCast(@min(
            capacity.cpu_count,
            std.math.maxInt(u32),
        ));
        return @min(
            requested,
            policy.max_slots,
            cpu_slots,
        );
    }
};

pub const ordinary = Policy{
    .memory_reserve = host_reserve_bytes,
    .process_memory_claim = default_memory_bytes,
    .max_slots = limits.ordinary_max_slots,
};

pub const heavy = Policy{
    .memory_reserve = host_reserve_bytes,
    .process_memory_claim = fallback_memory_bytes,
    .max_slots = limits.heavy_max_slots,
};

fn parseLimits(text: []const u8) !Limits {
    @setEvalBranchQuota(10_000);
    var ordinary_max_slots: ?u32 = null;
    var heavy_max_slots: ?u32 = null;
    var max_cpu_tokens: ?u32 = null;
    var resource_fds: ?u32 = null;
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        const setting = (try parseTomlSetting(line)) orelse continue;
        if (std.mem.eql(u8, setting.name, "ordinary_max_slots"))
            try setLimit(&ordinary_max_slots, setting.value)
        else if (std.mem.eql(u8, setting.name, "heavy_max_slots"))
            try setLimit(&heavy_max_slots, setting.value)
        else if (std.mem.eql(u8, setting.name, "max_cpu_tokens"))
            try setLimit(&max_cpu_tokens, setting.value)
        else if (std.mem.eql(u8, setting.name, "max_resource_fds"))
            try setLimit(&resource_fds, setting.value)
        else
            return error.UnknownSetting;
    }
    return .{
        .ordinary_max_slots = ordinary_max_slots orelse return error.MissingSetting,
        .heavy_max_slots = heavy_max_slots orelse return error.MissingSetting,
        .max_cpu_tokens = max_cpu_tokens orelse return error.MissingSetting,
        .max_resource_fds = resource_fds orelse return error.MissingSetting,
    };
}

fn setLimit(slot: *?u32, text: []const u8) !void {
    if (slot.* != null) return error.DuplicateSetting;
    const value = std.fmt.parseUnsigned(u32, text, 10) catch
        return error.InvalidValue;
    if (value == 0) return error.InvalidValue;
    slot.* = value;
}

pub const Admission = struct {
    cpu_tokens: u32,
    memory_tokens: u32,
    ordinary_cpu_weight: u32,
    heavy_cpu_weight: u32,
    heavy_memory_weight: u32,
};

pub fn treeBudgetBytes(tree_bytes: u64) u64 {
    std.debug.assert(tree_bytes > 0);
    const budget = tree_bytes -| tree_overhead_reserve_bytes;
    std.debug.assert(budget < tree_bytes);
    return @max(1, budget);
}

pub fn reservableBytes(effective_memory_bytes: u64) u64 {
    return effective_memory_bytes -| host_reserve_bytes;
}

pub fn seed(capacity: Capacity) Admission {
    std.debug.assert(capacity.cpu_count > 0);
    const cpu_tokens: u32 = @intCast(@min(capacity.cpu_count, limits.max_cpu_tokens));
    const cpu_weight = @min(build_cpu_claim, cpu_tokens);
    return .{
        .cpu_tokens = cpu_tokens,
        .memory_tokens = limits.ordinary_max_slots,
        .ordinary_cpu_weight = cpu_weight,
        .heavy_cpu_weight = cpu_weight,
        .heavy_memory_weight = 1,
    };
}

pub fn admission(capacity: Capacity) Admission {
    std.debug.assert(capacity.cpu_count > 0);
    const operating = capacity.operating orelse return seed(capacity);
    std.debug.assert(operating.cpu_tokens > 0);
    const cpu_tokens: u32 = @intCast(@min(operating.cpu_tokens, capacity.cpu_count));
    return .{
        .cpu_tokens = cpu_tokens,
        .memory_tokens = operating.memory_tokens,
        .ordinary_cpu_weight = @min(operating.ordinary_cpu_weight, cpu_tokens),
        .heavy_cpu_weight = @min(operating.heavy_cpu_weight, cpu_tokens),
        .heavy_memory_weight = operating.heavy_memory_weight,
    };
}

pub fn host(
    environment: *const std.process.Environ.Map,
    fallback_memory: u64,
) !Capacity {
    const host_cpu = std.Thread.getCpuCount() catch 1;
    const host_memory = std.process.totalSystemMemory() catch fallback_memory;
    return selectEffective(
        environment,
        try select(environment, Capacity.init(host_cpu, host_memory)),
    );
}

pub fn onlineCpuCount() usize {
    const platform = std.Thread.getCpuCount() catch 1;
    if (comptime builtin.os.tag != .linux) return platform;
    var buffer: [max_value_bytes]u8 = undefined;
    const text = readAbsolute(online_cpus_path, &buffer) orelse return platform;
    const online = parseCpuSet(text) orelse return platform;
    return @max(platform, online);
}

pub fn detect(
    host_cpu: usize,
    host_memory: u64,
    cgroups: ?[]const u8,
) Capacity {
    var result = Capacity.init(host_cpu, host_memory);
    if (comptime builtin.os.tag != .linux) {
        result.profile = if (result.memory_bytes <= constrained_threshold_bytes) .toaster else .standard;
        return result;
    }

    const membership = cgroups orelse {
        applyV2(&result, "/sys/fs/cgroup", "");
        applyV2(&result, "/sys/fs/cgroup/unified", "");
        finalize(&result, host_cpu, host_memory);
        return result;
    };
    if (membership.len > max_cgroup_bytes) return result;
    var lines = std.mem.splitScalar(u8, membership, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.splitScalar(u8, line, ':');
        const hierarchy = fields.next() orelse continue;
        const controllers = fields.next() orelse continue;
        const group = fields.next() orelse continue;
        if (std.mem.eql(u8, hierarchy, "0") and controllers.len == 0) {
            applyV2(&result, "/sys/fs/cgroup", group);
            applyV2(&result, "/sys/fs/cgroup/unified", group);
            continue;
        }
        if (controllerListed(controllers, "memory")) {
            applyMemoryV1(&result, "/sys/fs/cgroup/memory", group);
        }
        if (controllerListed(controllers, "cpu")) {
            applyCpuV1(&result, "/sys/fs/cgroup/cpu", group);
            applyCpuV1(&result, "/sys/fs/cgroup/cpu,cpuacct", group);
            applyCpuV1(&result, "/sys/fs/cgroup/cpuacct,cpu", group);
        }
        if (controllerListed(controllers, "cpuset")) {
            applyCpuset(
                &result,
                "/sys/fs/cgroup/cpuset",
                group,
                "cpuset.cpus",
            );
        }
    }
    finalize(&result, host_cpu, host_memory);
    return result;
}

pub fn select(
    environment: *const std.process.Environ.Map,
    detected: Capacity,
) !Capacity {
    var result = detected;
    if (environment.get(cpu_environment)) |value| {
        result.cpu_count = try positive(usize, value);
        result.cpu_limited = false;
    }
    if (environment.get(memory_environment)) |value| {
        const memory_mib = try positive(u64, value);
        result.memory_bytes = std.math.mul(u64, memory_mib, mebibyte) catch
            return error.MemoryOverrideOverflow;
        result.memory_limited = false;
    }
    if (environment.get(memory_profile_environment)) |value| {
        if (parseMemoryProfile(value)) |parsed| {
            result.profile = if (parsed == .toaster or result.memory_bytes <= constrained_threshold_bytes)
                .toaster
            else
                .standard;
        }
    } else {
        result.profile = if (result.memory_bytes <= constrained_threshold_bytes) .toaster else .standard;
    }
    return result;
}

fn selectEffective(
    environment: *const std.process.Environ.Map,
    detected: Capacity,
) !Capacity {
    var result = detected;
    if (environment.get(effective_cpu_environment)) |value| {
        result.cpu_count = try positive(usize, value);
    }
    if (environment.get(effective_memory_environment)) |value| {
        const memory_mib = try positive(u64, value);
        result.memory_bytes = std.math.mul(u64, memory_mib, mebibyte) catch
            return error.MemoryOverrideOverflow;
        if (result.memory_bytes <= constrained_threshold_bytes) result.profile = .toaster;
    }
    if (environment.get(effective_tree_environment)) |value| {
        const tree_mib = try positive(u64, value);
        result.tree_bytes = std.math.mul(u64, tree_mib, mebibyte) catch
            return error.MemoryOverrideOverflow;
    }
    return result;
}

fn positive(comptime T: type, value: []const u8) !T {
    const parsed = std.fmt.parseUnsigned(T, value, 10) catch
        return error.InvalidPositiveInteger;
    return if (parsed == 0) error.InvalidPositiveInteger else parsed;
}

fn finalize(result: *Capacity, host_cpu: usize, host_memory: u64) void {
    result.cpu_limited = result.cpu_count < @max(1, host_cpu);
    result.memory_limited = result.memory_bytes < @max(1, host_memory);
    result.profile = if (result.memory_bytes <= constrained_threshold_bytes) .toaster else .standard;
}

fn applyV2(result: *Capacity, base: []const u8, group: []const u8) void {
    applyMemory(result, base, group, "memory.max");
    applyCpuV2(result, base, group);
    applyCpuset(result, base, group, "cpuset.cpus.effective");
}

fn applyMemoryV1(result: *Capacity, base: []const u8, group: []const u8) void {
    applyMemory(result, base, group, "memory.limit_in_bytes");
}

fn applyMemory(
    result: *Capacity,
    base: []const u8,
    group: []const u8,
    file_name: []const u8,
) void {
    var current = std.mem.trim(u8, group, "/");
    while (true) {
        var path_buffer: [max_path_bytes]u8 = undefined;
        const file_path = hierarchyPath(
            &path_buffer,
            base,
            current,
            file_name,
        ) orelse return;
        var value_buffer: [max_value_bytes]u8 = undefined;
        if (readAbsolute(file_path, &value_buffer)) |value| {
            if (parseMemoryLimit(value)) |limit| {
                result.memory_bytes = @min(result.memory_bytes, limit);
            }
        }
        current = parent(current) orelse break;
    }
}

fn applyCpuV2(result: *Capacity, base: []const u8, group: []const u8) void {
    var current = std.mem.trim(u8, group, "/");
    while (true) {
        var path_buffer: [max_path_bytes]u8 = undefined;
        const file_path = hierarchyPath(
            &path_buffer,
            base,
            current,
            "cpu.max",
        ) orelse return;
        var value_buffer: [max_value_bytes]u8 = undefined;
        if (readAbsolute(file_path, &value_buffer)) |value| {
            if (parseCpuMax(value)) |limit| {
                result.cpu_count = @min(result.cpu_count, limit);
            }
        }
        current = parent(current) orelse break;
    }
}

fn applyCpuV1(result: *Capacity, base: []const u8, group: []const u8) void {
    var current = std.mem.trim(u8, group, "/");
    while (true) {
        var quota_path_buffer: [max_path_bytes]u8 = undefined;
        const quota_path = hierarchyPath(
            &quota_path_buffer,
            base,
            current,
            "cpu.cfs_quota_us",
        ) orelse return;
        var quota_buffer: [max_value_bytes]u8 = undefined;
        const quota_text = readAbsolute(quota_path, &quota_buffer);

        var period_path_buffer: [max_path_bytes]u8 = undefined;
        const period_path = hierarchyPath(
            &period_path_buffer,
            base,
            current,
            "cpu.cfs_period_us",
        ) orelse return;
        var period_buffer: [max_value_bytes]u8 = undefined;
        const period_text = readAbsolute(period_path, &period_buffer);
        if (quota_text != null and period_text != null) {
            if (parseCpuV1(quota_text.?, period_text.?)) |limit| {
                result.cpu_count = @min(result.cpu_count, limit);
            }
        }
        current = parent(current) orelse break;
    }
}

fn applyCpuset(
    result: *Capacity,
    base: []const u8,
    group: []const u8,
    file_name: []const u8,
) void {
    var current = std.mem.trim(u8, group, "/");
    while (true) {
        var path_buffer: [max_path_bytes]u8 = undefined;
        const file_path = hierarchyPath(
            &path_buffer,
            base,
            current,
            file_name,
        ) orelse return;
        var value_buffer: [max_value_bytes]u8 = undefined;
        if (readAbsolute(file_path, &value_buffer)) |value| {
            if (parseCpuSet(value)) |limit| {
                result.cpu_count = @min(result.cpu_count, limit);
                return;
            }
        }
        current = parent(current) orelse break;
    }
}

fn hierarchyPath(
    buffer: []u8,
    base: []const u8,
    group: []const u8,
    file_name: []const u8,
) ?[]const u8 {
    return if (group.len == 0)
        std.fmt.bufPrint(buffer, "{s}/{s}", .{ base, file_name }) catch null
    else
        std.fmt.bufPrint(
            buffer,
            "{s}/{s}/{s}",
            .{ base, group, file_name },
        ) catch null;
}

fn parent(group: []const u8) ?[]const u8 {
    if (group.len == 0) return null;
    const separator = std.mem.lastIndexOfScalar(u8, group, '/') orelse
        return "";
    return group[0..separator];
}

fn readAbsolute(file_path: []const u8, buffer: []u8) ?[]const u8 {
    var file = std.Io.Dir.openFileAbsolute(fs_io, file_path, .{}) catch
        return null;
    defer file.close(fs_io);
    const count = file.readPositionalAll(fs_io, buffer, 0) catch return null;
    if (count == buffer.len) return null;
    return std.mem.trim(u8, buffer[0..count], " \t\r\n");
}

fn controllerListed(controllers: []const u8, expected: []const u8) bool {
    var values = std.mem.splitScalar(u8, controllers, ',');
    while (values.next()) |value| {
        if (std.mem.eql(u8, value, expected)) return true;
    }
    return false;
}

pub fn parseMemoryLimit(text: []const u8) ?u64 {
    const value = std.mem.trim(u8, text, " \t\r\n");
    if (value.len == 0 or std.mem.eql(u8, value, "max")) return null;
    const parsed = std.fmt.parseUnsigned(u64, value, 10) catch return null;
    return if (parsed == 0) null else parsed;
}

pub fn parseCpuMax(text: []const u8) ?usize {
    var values = std.mem.tokenizeAny(u8, text, " \t\r\n");
    const quota = values.next() orelse return null;
    const period = values.next() orelse return null;
    if (values.next() != null or std.mem.eql(u8, quota, "max")) return null;
    const quota_value = std.fmt.parseUnsigned(u64, quota, 10) catch return null;
    const period_value = std.fmt.parseUnsigned(u64, period, 10) catch return null;
    return cpuRatio(quota_value, period_value);
}

pub fn parseCpuV1(quota: []const u8, period: []const u8) ?usize {
    const quota_value = std.fmt.parseInt(i64, quota, 10) catch return null;
    if (quota_value <= 0) return null;
    const period_value = std.fmt.parseUnsigned(u64, period, 10) catch return null;
    return cpuRatio(@intCast(quota_value), period_value);
}

fn cpuRatio(quota: u64, period: u64) ?usize {
    if (quota == 0 or period == 0) return null;
    const count = @max(1, quota / period);
    return @intCast(@min(count, std.math.maxInt(usize)));
}

pub fn parseCpuSet(text: []const u8) ?usize {
    const trimmed = std.mem.trim(u8, text, " \t\r\n");
    if (trimmed.len == 0) return null;
    var count: usize = 0;
    var ranges = std.mem.splitScalar(u8, trimmed, ',');
    while (ranges.next()) |range| {
        const item = std.mem.trim(u8, range, " \t");
        if (item.len == 0) return null;
        const separator = std.mem.indexOfScalar(u8, item, '-');
        const first_text = if (separator) |index| item[0..index] else item;
        const first = std.fmt.parseUnsigned(usize, first_text, 10) catch
            return null;
        const last = if (separator) |index|
            std.fmt.parseUnsigned(usize, item[index + 1 ..], 10) catch
                return null
        else
            first;
        if (last < first) return null;
        count = std.math.add(usize, count, last - first + 1) catch return null;
    }
    return if (count == 0) null else count;
}
