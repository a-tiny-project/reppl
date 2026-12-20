const std = @import("std");

pub const Value = struct {
    name: []const u8,
    value: ?[]const u8,
};

const Class = enum { input, location, administrative };

fn classify(value: std.zig.EnvVar) Class {
    return switch (value) {
        .ZIG_LIB_DIR,
        .ZIG_LIBC,
        .ZIG_IS_DETECTING_LIBC_PATHS,
        .ZIG_IS_AVOIDING_CALLING_ITSELF,
        .NIX_CFLAGS_COMPILE,
        .NIX_CFLAGS_LINK,
        .NIX_LDFLAGS,
        .C_INCLUDE_PATH,
        .CPLUS_INCLUDE_PATH,
        .LIBRARY_PATH,
        .CC,
        .PKG_CONFIG,
        .PROGRAMDATA,
        .HOMEBREW_PREFIX,
        .ZIG_LOCAL_PKG_DIR,
        => .input,
        .ZIG_GLOBAL_CACHE_DIR,
        .ZIG_LOCAL_CACHE_DIR,
        .XDG_CACHE_HOME,
        .LOCALAPPDATA,
        .HOME,
        => .location,
        .ZIG_BUILD_ERROR_STYLE,
        .ZIG_BUILD_MULTILINE_ERRORS,
        .ZIG_BUILD_SUMMARY,
        .ZIG_VERBOSE_LINK,
        .ZIG_VERBOSE_CC,
        .ZIG_VERBOSE_CMD,
        .ZIG_DEBUG_CMD,
        .NO_COLOR,
        .CLICOLOR_FORCE,
        => .administrative,
    };
}

const additional = [_][]const u8{
    "PATH",
    "TINY_STARDUST_BUILD_SESSION_DIR",
    "TINY_STARDUST_REGISTERED_ROOT",
    "TINY_STARDUST_REPOSITORY_ROOT",
};

pub fn hostInput(values: *const std.process.Environ.Map) ?[]const u8 {
    inline for (@typeInfo(std.zig.EnvVar).@"enum".field_names) |name| {
        if (comptime classify(@field(std.zig.EnvVar, name)) == .input) {
            if (values.get(name) != null) return name;
        }
    }
    for (additional) |name| {
        if (std.mem.eql(u8, name, "PATH")) continue;
        if (values.get(name) != null) return name;
    }
    return null;
}

pub const timing_color = "TINY_TIMING_RUNNER_COLOR";

pub const timing_runner = [_][]const u8{
    "TINY_TIMING_RUNNER_FILTER",
    "TINY_TIMING_RUNNER_ALLOW_EMPTY_FILTER",
    "TINY_TIMING_RUNNER_REPEAT",
    "TINY_TIMING_RUNNER_REPORT",
    "TINY_TIMING_RUNNER_PROGRESS",
    "TINY_TIMING_RUNNER_TREE",
    "TINY_TEST_RECYCLER",
};

pub const timing_supervision = [_][]const u8{
    "TINY_TIMING_RUNNER_RECEIPT_DIR",
    "TINY_TIMING_RUNNER_RECEIPT_TOKEN",
    "TINY_TIMING_RUNNER_SHARD_COUNT",
    "TINY_TIMING_RUNNER_SHARD_INDEX",
    "TINY_TIMING_RUNNER_EXTERNAL_SHARD",
    "TINY_TIMING_RUNNER_SHARD_CHILD",
    "TINY_TIMING_RUNNER_SHARD_PORT",
    "TINY_TIMING_RUNNER_SUPERVISED",
    "TINY_TIMING_RUNNER_SUPERVISOR_CHILD",
    "TINY_TIMING_RUNNER_SUPERVISOR_ORDER",
    "TINY_TIMING_RUNNER_DEADLINE_MS",
    "TINY_TIMING_RUNNER_HEARTBEAT_MS",
};

pub const timing_present = "present";

pub const SearchPath = enum {
    verbatim,
    unpinned,
};

pub fn capture(
    allocator: std.mem.Allocator,
    values: *const std.process.Environ.Map,
    search_path: SearchPath,
) ![]const Value {
    var result: std.ArrayList(Value) = .empty;
    inline for (@typeInfo(std.zig.EnvVar).@"enum".field_names) |name| {
        if (comptime classify(@field(std.zig.EnvVar, name)) == .input) {
            try result.append(allocator, .{ .name = name, .value = values.get(name) });
        }
    }
    for (additional) |name| {
        const value = if (search_path == .unpinned and std.mem.eql(u8, name, "PATH"))
            try unpinnedPath(allocator, values)
        else
            values.get(name);
        try result.append(allocator, .{ .name = name, .value = value });
    }
    for ([_][]const u8{timing_color} ++ timing_runner) |name| {
        const value = values.get(name) orelse continue;
        try result.append(allocator, .{ .name = name, .value = value });
    }
    for (timing_supervision) |name| {
        if (values.get(name) == null) continue;
        try result.append(allocator, .{ .name = name, .value = timing_present });
    }
    return result.toOwnedSlice(allocator);
}

pub const tools_generation_variable = "TINY_REPOSITORY_TOOLS_GENERATION";

fn unpinnedPath(
    allocator: std.mem.Allocator,
    values: *const std.process.Environ.Map,
) !?[]const u8 {
    const path = values.get("PATH") orelse return null;
    const named = values.get(tools_generation_variable) orelse return path;
    const generation = std.mem.trimEnd(u8, named, "/");
    if (generation.len == 0) return path;
    var kept: std.ArrayList(u8) = .empty;
    errdefer kept.deinit(allocator);
    try kept.ensureTotalCapacityPrecise(allocator, path.len);
    var first = true;
    var entries = std.mem.splitScalar(u8, path, ':');
    while (entries.next()) |entry| {
        if (generationBin(entry, generation)) continue;
        if (!first) kept.appendAssumeCapacity(':');
        first = false;
        kept.appendSliceAssumeCapacity(entry);
    }
    std.debug.assert(kept.items.len <= path.len);
    return try kept.toOwnedSlice(allocator);
}

fn generationBin(entry: []const u8, generation: []const u8) bool {
    std.debug.assert(generation.len != 0);
    std.debug.assert(generation[generation.len - 1] != '/');
    const trimmed = std.mem.trimEnd(u8, entry, "/");
    return trimmed.len == generation.len + "/bin".len and
        std.mem.startsWith(u8, trimmed, generation) and
        std.mem.endsWith(u8, trimmed, "/bin");
}
