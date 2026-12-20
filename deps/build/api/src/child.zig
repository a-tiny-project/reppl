const std = @import("std");
const builtin = @import("builtin");
const backend = @import("backend.zig");
const capacity = @import("capacity.zig");
const incremental = @import("incremental.zig");
const module = @import("module.zig");
const resource = @import("resource.zig");

const fs_io = std.Options.debug_io;
const transport_artifact_name = "tiny-build-child";
const transport_mode = "promoted-test-filters";
const launcher_transport_mode = "launcher-capability";
const launcher_filter_transport_mode = "launcher-capability-promoted-test-filters";
const launcher_cache_marker = "--tiny-child-cache-dir";
pub const cache_directory_argument = "--cache-dir";
const layout_path_options: std.Build.Step.Run.PathArgOptions = .{
    .make_absolute = true,
};
const cache_lease_protocol = "tiny-cache-lease-v2";
const cache_lease_protocol_environment = "TINY_ZIG_CACHE_LEASE_PROTOCOL";
const cache_lease_launcher_environment = "TINY_ZIG_CACHE_LEASE_LAUNCHER";
const cache_mode_build_root = "build-root";
const max_child_arguments = 256;
const max_test_filters = 32;
const max_transport_arguments = 4 + max_child_arguments + 1 + 2 * max_test_filters;

pub const Layout = struct {
    local_cache_dir: std.Build.LazyPath,
    install_prefix: std.Build.LazyPath,

    pub fn from(build_layout: anytype) Layout {
        return .{
            .local_cache_dir = build_layout.local_cache_dir,
            .install_prefix = build_layout.install_prefix,
        };
    }
};

pub const Arguments = union(enum) {
    fixed: []const []const u8,
    structured: []const Argument,
    passthru,
    promoted_test_filters,
    none,
};

pub const Argument = union(enum) {
    bytes: []const u8,
    file: std.Build.LazyPath,
    path: std.Build.LazyPath,
};

pub const BuildFileOption = union(enum) {
    prefixed: struct {
        prefix: []const u8,
        artifact: std.Build.LazyPath,
    },
    separate: struct {
        name: []const u8,
        artifact: std.Build.LazyPath,
    },
};

pub const Launcher = struct {
    fallback_zig_exe: []const u8,
    package_cache_dir: std.Build.LazyPath,
    scoped_cache_dir: std.Build.LazyPath,
};

/// The steps a child build lists after it ends, as `zig build --summary`
/// names them. `all` lists every step as cached or with its run time.
pub const Summary = enum { all, new, failures, line, none };

pub const Options = struct {
    zig_exe: ?[]const u8 = null,
    launcher: ?Launcher = null,
    cwd: std.Build.LazyPath,
    layout: Layout,
    steps: []const []const u8 = &.{},
    build_options: []const []const u8 = &.{},
    build_file_option: ?BuildFileOption = null,
    arguments: Arguments = .none,
    jobs: ?u32 = null,
    /// Null keeps the build runner's default, which lists only failures.
    summary: ?Summary = null,
    resource_runner: ?resource.Runner = null,
    name: ?[]const u8 = null,
    iteration: ?incremental.Observation = null,
};

pub fn main(init: std.process.Init) u8 {
    return transport(init) catch |err| {
        transportDiagnostic(err);
        return switch (err) {
            error.MissingTransportMode,
            error.UnsupportedTransportMode,
            error.MissingChildCommand,
            error.MissingArgumentSeparator,
            error.MissingTestFilterValue,
            error.EmptyTestFilterValue,
            error.UnsupportedArgument,
            error.TooManyTestFilters,
            error.TooManyChildArguments,
            error.TooManyTransportArguments,
            error.MissingLauncherArguments,
            error.InvalidCacheMarker,
            => 2,
            else => 1,
        };
    };
}

pub fn add(b: *std.Build, options: Options) *std.Build.Step.Run {
    return addCommand(b, options, .one_shot);
}

pub fn watch(b: *std.Build, options: Options) *std.Build.Step.Run {
    return addCommand(b, options, .persistent);
}

pub fn append(
    b: *std.Build,
    run: *std.Build.Step.Run,
    options: Options,
) *std.Build.Step.Run {
    std.debug.assert(options.resource_runner == null);
    std.debug.assert(options.launcher == null);
    switch (options.arguments) {
        .promoted_test_filters => unreachable,
        else => {},
    }
    run.addArg(options.zig_exe orelse b.graph.zig_exe);
    return configureCommand(b, run, options, .one_shot);
}

fn addCommand(
    b: *std.Build,
    options: Options,
    lifetime: incremental.Lifetime,
) *std.Build.Step.Run {
    if (options.launcher != null) {
        std.debug.assert(options.zig_exe == null);
    }
    const zig_exe = options.zig_exe orelse b.graph.zig_exe;
    const promoted_filters = switch (options.arguments) {
        .promoted_test_filters => true,
        else => false,
    };
    const uses_transport = options.launcher != null or promoted_filters;
    const run = if (options.resource_runner) |runner|
        resource.addRun(b, runner)
    else if (uses_transport)
        b.addRunArtifact(
            b.dependency("build_api", .{}).artifact(
                transport_artifact_name,
            ),
        )
    else
        b.addSystemCommand(&.{zig_exe});
    if (uses_transport and options.resource_runner != null) {
        run.addArtifactArg(b.dependency("build_api", .{}).artifact(
            transport_artifact_name,
        ));
    }
    if (options.launcher) |launcher| {
        run.addArg(if (promoted_filters)
            launcher_filter_transport_mode
        else
            launcher_transport_mode);
        run.addArg(launcher.fallback_zig_exe);
        run.addDirectoryArg2(launcher.package_cache_dir, layout_path_options);
        run.addDirectoryArg2(launcher.scoped_cache_dir, layout_path_options);
    } else if (promoted_filters) {
        run.addArg(transport_mode);
        run.addArg(zig_exe);
    } else if (options.resource_runner != null) {
        run.addArg(zig_exe);
    }
    return configureCommand(b, run, options, lifetime);
}

fn configureCommand(
    b: *std.Build,
    run: *std.Build.Step.Run,
    options: Options,
    lifetime: incremental.Lifetime,
) *std.Build.Step.Run {
    run.addArgs(incremental.buildArguments(lifetime));
    if (options.jobs) |jobs| run.addArg(b.fmt("-j{d}", .{jobs}));
    if (options.summary) |summary| run.addArgs(&.{ "--summary", @tagName(summary) });
    if (options.iteration) |observation| {
        run.addArg("iteration-observe");
        incremental.appendObservation(b, run, observation);
    } else {
        run.addArgs(options.steps);
    }
    run.addArgs(options.build_options);
    if (options.build_file_option) |option| {
        appendBuildFileOption(run, option);
    } else if (options.launcher != null) {
        run.addArg("--build-file");
        run.addFileArg2(options.cwd.path(b, "build.zig"), layout_path_options);
    }
    if (options.launcher != null) {
        run.addArg(launcher_cache_marker);
    } else {
        run.addArg(cache_directory_argument);
        run.addDirectoryArg2(options.layout.local_cache_dir, layout_path_options);
    }
    run.addArg("--prefix");
    run.addDirectoryArg2(options.layout.install_prefix, layout_path_options);
    switch (options.arguments) {
        .fixed => |args| if (args.len != 0) {
            run.addArg("--");
            run.addArgs(args);
        },
        .structured => |args| if (args.len != 0) {
            run.addArg("--");
            for (args) |arg| switch (arg) {
                .bytes => |bytes| run.addArg(bytes),
                .file => |path| run.addFileArg(path),
                .path => |path| run.addDirectoryArg2(path, .{}),
            };
        },
        .passthru => {
            run.addArg("--");
            run.addPassthruArgs();
        },
        .promoted_test_filters => {
            run.addArg("--");
            run.addPassthruArgs();
        },
        .none => {},
    }
    run.setCwd(options.cwd);
    run.has_side_effects = true;
    if (options.name) |name| run.setName(name);
    return run;
}

fn appendBuildFileOption(
    run: *std.Build.Step.Run,
    option: BuildFileOption,
) void {
    switch (option) {
        .prefixed => |prefixed| {
            std.debug.assert(prefixed.prefix.len != 0);
            std.debug.assert(std.mem.endsWith(u8, prefixed.prefix, "="));
            run.addPrefixedFileArg(prefixed.prefix, prefixed.artifact);
        },
        .separate => |separate| {
            std.debug.assert(separate.name.len != 0);
            std.debug.assert(!std.mem.endsWith(u8, separate.name, "="));
            run.addArg(separate.name);
            run.addFileArg2(separate.artifact, .{ .make_absolute = true });
        },
    }
}

pub fn addLocalTransport(b: *std.Build) *std.Build.Step.Compile {
    const module_options = module.ModuleOptions.host(b, .small, "");
    return b.addExecutable(.{
        .name = transport_artifact_name,
        .root_module = b.createModule(module_options.createOptionsWithRoot(
            b.path("src/child.zig"),
            &.{},
        )),
        .use_llvm = backend.hostTool(b),
    });
}

pub fn addLocalTests(
    b: *std.Build,
    filters: []const []const u8,
) *std.Build.Step.Compile {
    const module_options = module.ModuleOptions{
        .target = b.graph.host,
        .optimize = .debug,
    };
    return b.addTest(.{
        .name = "tiny-build-child-test",
        .root_module = b.createModule(module_options.createOptionsWithRoot(
            b.path("src/child.zig"),
            &.{},
        )),
        .filters = filters,
        .use_llvm = backend.hostTool(b),
    });
}

fn transport(init: std.process.Init) !u8 {
    const allocator = init.arena.allocator();
    const process_args = try init.minimal.args.toSlice(allocator);
    if (process_args.len == 0) return error.MissingTransportMode;
    if (process_args.len -| 1 > max_transport_arguments) {
        return error.TooManyTransportArguments;
    }
    var argument_storage: [max_transport_arguments][]const u8 = undefined;
    const arguments = argument_storage[0..process_args.len -| 1];
    for (process_args[1..], arguments) |source, *destination| {
        destination.* = source[0..source.len];
    }
    const command = transportCommand(
        allocator,
        init.environ_map,
        arguments,
    ) catch |err| switch (err) {
        error.MissingLeaseLauncher => @panic(cache_lease_protocol ++ " requires " ++
            cache_lease_launcher_environment),
        error.RelativeLeaseLauncher => @panic(cache_lease_launcher_environment ++
            " must be absolute"),
        error.LeaseLauncherTooLong => @panic(cache_lease_launcher_environment ++
            " exceeds std.fs.max_path_bytes"),
        else => return err,
    };
    if (!std.mem.eql(u8, arguments[0], transport_mode) and
        leaseProtocol(init.environ_map) == .unknown)
    {
        std.debug.print(
            "tiny-build-child: " ++ cache_lease_protocol_environment ++
                "={s} is unknown (expected " ++ cache_lease_protocol ++
                "); this build runs without the cache lease\n",
            .{init.environ_map.get(cache_lease_protocol_environment).?},
        );
    }
    @import("invocation/root.zig").forget(init.environ_map);
    var child = try std.process.spawn(init.io, .{
        .argv = command,
        .environ_map = init.environ_map,
        .stdin = .inherit,
        .stdout = .inherit,
        .stderr = .inherit,
    });
    defer child.kill(init.io);
    return relayTermination(try child.wait(init.io));
}

fn transportCommand(
    allocator: std.mem.Allocator,
    environment: *const std.process.Environ.Map,
    arguments: []const []const u8,
) ![]const []const u8 {
    if (arguments.len == 0) return error.MissingTransportMode;
    if (std.mem.eql(u8, arguments[0], transport_mode)) {
        return promotedCommand(allocator, environment, arguments);
    }
    if (std.mem.eql(u8, arguments[0], launcher_transport_mode)) {
        return launcherCommand(
            allocator,
            environment,
            arguments,
            false,
        );
    }
    if (std.mem.eql(u8, arguments[0], launcher_filter_transport_mode)) {
        return launcherCommand(
            allocator,
            environment,
            arguments,
            true,
        );
    }
    return error.UnsupportedTransportMode;
}

const LauncherSelection = struct {
    zig_exe: []const u8,
    cache_dir: []const u8,
};

const LeaseProtocol = enum { absent, unknown, current };

fn leaseProtocol(environment: *const std.process.Environ.Map) LeaseProtocol {
    const protocol = environment.get(cache_lease_protocol_environment) orelse
        return .absent;
    return if (std.mem.eql(u8, protocol, cache_lease_protocol)) .current else .unknown;
}

fn selectLauncher(
    environment: *const std.process.Environ.Map,
    fallback_zig_exe: []const u8,
    package_cache_dir: []const u8,
    scoped_cache_dir: []const u8,
) !LauncherSelection {
    switch (leaseProtocol(environment)) {
        .absent, .unknown => return .{
            .zig_exe = fallback_zig_exe,
            .cache_dir = scoped_cache_dir,
        },
        .current => {},
    }
    const zig_exe = environment.get(cache_lease_launcher_environment) orelse
        return error.MissingLeaseLauncher;
    if (zig_exe.len > std.fs.max_path_bytes) return error.LeaseLauncherTooLong;
    if (!std.fs.path.isAbsolute(zig_exe)) return error.RelativeLeaseLauncher;
    const mode = environment.get("TINY_ZIG_CACHE_MODE");
    return .{
        .zig_exe = zig_exe,
        .cache_dir = if (std.mem.eql(u8, mode orelse "", cache_mode_build_root))
            package_cache_dir
        else
            scoped_cache_dir,
    };
}

fn launcherCommand(
    allocator: std.mem.Allocator,
    environment: *const std.process.Environ.Map,
    arguments: []const []const u8,
    promote_filters: bool,
) ![]const []const u8 {
    if (arguments.len < 5) return error.MissingLauncherArguments;
    const transported = arguments[4..];
    const separator = if (promote_filters)
        findSeparator(transported) orelse return error.MissingArgumentSeparator
    else
        transported.len;
    const child_arguments = transported[0..separator];
    if (child_arguments.len == 0) return error.MissingChildCommand;
    if (child_arguments.len > max_child_arguments) return error.TooManyChildArguments;
    if (countCacheMarkers(child_arguments) != 1) return error.InvalidCacheMarker;
    const runtime_arguments = if (promote_filters)
        transported[separator + 1 ..]
    else
        &.{};
    const filter_count = try countTestFilters(runtime_arguments);
    const inherited_count = countInheritedTestFilters(child_arguments);
    if (inherited_count > max_test_filters - filter_count) return error.TooManyTestFilters;
    const selected = try selectLauncher(
        environment,
        arguments[1],
        arguments[2],
        arguments[3],
    );
    const command = try allocator.alloc(
        []const u8,
        1 + child_arguments.len + 1 + filter_count,
    );
    command[0] = selected.zig_exe;
    var command_index: usize = 1;
    for (child_arguments) |argument| {
        if (std.mem.eql(u8, argument, launcher_cache_marker)) {
            command[command_index] = cache_directory_argument;
            command[command_index + 1] = selected.cache_dir;
            command_index += 2;
        } else {
            command[command_index] = argument;
            command_index += 1;
        }
    }
    var runtime_index: usize = 0;
    while (try nextTestFilter(runtime_arguments, &runtime_index)) |value| {
        command[command_index] = try std.fmt.allocPrint(
            allocator,
            "-Dtest-filter={s}",
            .{value},
        );
        command_index += 1;
    }
    std.debug.assert(command_index == command.len);
    return applyRuntimeResources(
        allocator,
        command,
        environment,
        leaseProtocol(environment) == .current,
    );
}

fn findSeparator(arguments: []const []const u8) ?usize {
    for (arguments, 0..) |argument, index| {
        if (std.mem.eql(u8, argument, "--")) return index;
    }
    return null;
}

fn countCacheMarkers(arguments: []const []const u8) u32 {
    var count: u32 = 0;
    for (arguments) |argument| {
        if (std.mem.eql(u8, argument, launcher_cache_marker)) count += 1;
    }
    return count;
}

fn promotedCommand(
    allocator: std.mem.Allocator,
    environment: *const std.process.Environ.Map,
    arguments: []const []const u8,
) ![]const []const u8 {
    if (arguments.len == 0) return error.MissingTransportMode;
    if (!std.mem.eql(u8, arguments[0], transport_mode)) {
        return error.UnsupportedTransportMode;
    }
    const separator = for (arguments[1..], 1..) |argument, index| {
        if (std.mem.eql(u8, argument, "--")) break index;
    } else return error.MissingArgumentSeparator;
    const child_arguments = arguments[1..separator];
    if (child_arguments.len == 0) return error.MissingChildCommand;
    if (child_arguments.len > max_child_arguments) {
        return error.TooManyChildArguments;
    }
    const runtime_arguments = arguments[separator + 1 ..];
    const filter_count = try countTestFilters(runtime_arguments);
    const inherited_filter_count = countInheritedTestFilters(child_arguments);
    if (inherited_filter_count > max_test_filters - filter_count) {
        return error.TooManyTestFilters;
    }
    const command = try allocator.alloc(
        []const u8,
        child_arguments.len + filter_count,
    );
    @memcpy(command[0..child_arguments.len], child_arguments);
    var command_index = child_arguments.len;
    var runtime_index: usize = 0;
    while (try nextTestFilter(runtime_arguments, &runtime_index)) |value| {
        command[command_index] = try std.fmt.allocPrint(
            allocator,
            "-Dtest-filter={s}",
            .{value},
        );
        command_index += 1;
    }
    std.debug.assert(command_index == command.len);
    return applyRuntimeResources(allocator, command, environment, false);
}

const RuntimeResources = struct {
    cpu_count: ?u32,
    max_rss: ?u64,
};

fn runtimeResources(environment: *const std.process.Environ.Map) RuntimeResources {
    const cpu_count = if (environment.get(capacity.effective_cpu_environment)) |text| blk: {
        const parsed = std.fmt.parseUnsigned(u32, text, 10) catch break :blk null;
        break :blk if (parsed == 0) null else parsed;
    } else null;
    const max_rss = if (environment.get(capacity.effective_tree_environment)) |text| blk: {
        const tree_mib = std.fmt.parseUnsigned(u64, text, 10) catch break :blk null;
        if (tree_mib == 0) break :blk null;
        const tree_bytes = std.math.mul(u64, tree_mib, 1024 * 1024) catch break :blk null;
        const effective_total_bytes = if (environment.get(capacity.effective_memory_environment)) |mem_text| mb: {
            const mem_mib = std.fmt.parseUnsigned(u64, mem_text, 10) catch break :mb null;
            if (mem_mib == 0) break :mb null;
            break :mb std.math.mul(u64, mem_mib, 1024 * 1024) catch null;
        } else null;
        const profile: capacity.MemoryProfile = if (environment.get(capacity.memory_profile_environment)) |profile_text|
            capacity.parseMemoryProfile(profile_text) orelse .standard
        else
            .standard;
        if (effective_total_bytes != null or profile == .toaster) {
            var cap = capacity.Capacity.init(
                cpu_count orelse 1,
                effective_total_bytes orelse capacity.constrained_threshold_bytes,
            );
            if (profile == .toaster or cap.memory_bytes <= capacity.constrained_threshold_bytes) {
                cap.profile = .toaster;
            }
            break :blk capacity.treeBudgetBytesFor(tree_bytes, cap);
        }
        break :blk capacity.treeBudgetBytes(tree_bytes);
    } else null;
    return .{
        .cpu_count = cpu_count,
        .max_rss = max_rss,
    };
}

fn applyRuntimeResources(
    allocator: std.mem.Allocator,
    command: [][]const u8,
    environment: *const std.process.Environ.Map,
    through_lease_launcher: bool,
) ![]const []const u8 {
    if (command.len < 2 or !std.mem.eql(u8, command[1], "build")) return command;
    const resources = runtimeResources(environment);
    if (resources.cpu_count == null and (through_lease_launcher or resources.max_rss == null)) {
        return command;
    }
    var has_jobs = false;
    var has_max_rss = false;
    for (command[2..]) |*argument| {
        if (std.mem.eql(u8, argument.*, "--")) break;
        if (std.mem.eql(u8, argument.*, "--maxrss") or
            std.mem.startsWith(u8, argument.*, "--maxrss="))
        {
            has_max_rss = true;
            continue;
        }
        if (std.mem.cutPrefix(u8, argument.*, "-j")) |digits| {
            has_jobs = true;
            if (resources.cpu_count) |limit| {
                const requested = std.fmt.parseUnsigned(u32, digits, 10) catch continue;
                if (requested > limit) {
                    argument.* = try std.fmt.allocPrint(allocator, "-j{d}", .{limit});
                }
            }
        }
    }
    const inject_jobs = !through_lease_launcher and !has_jobs and resources.cpu_count != null;
    const inject_max_rss = !through_lease_launcher and !has_max_rss and resources.max_rss != null;
    const extra: usize = @as(usize, @intFromBool(inject_jobs)) +
        (@as(usize, @intFromBool(inject_max_rss)) * 2);
    if (extra == 0) return command;
    const expanded = try allocator.alloc([]const u8, command.len + extra);
    expanded[0] = command[0];
    expanded[1] = command[1];
    var cursor: usize = 2;
    if (inject_jobs) {
        expanded[cursor] = try std.fmt.allocPrint(allocator, "-j{d}", .{resources.cpu_count.?});
        cursor += 1;
    }
    if (inject_max_rss) {
        expanded[cursor] = "--maxrss";
        expanded[cursor + 1] = try std.fmt.allocPrint(allocator, "{d}", .{resources.max_rss.?});
        cursor += 2;
    }
    @memcpy(expanded[cursor..], command[2..]);
    return expanded;
}

fn countInheritedTestFilters(arguments: []const []const u8) usize {
    var count: usize = 0;
    for (arguments) |argument| {
        if (std.mem.startsWith(u8, argument, "-Dtest-filter=")) count += 1;
    }
    return count;
}

fn countTestFilters(arguments: []const []const u8) !usize {
    var count: usize = 0;
    var index: usize = 0;
    while (try nextTestFilter(arguments, &index)) |_| {
        count += 1;
        if (count > max_test_filters) return error.TooManyTestFilters;
    }
    return count;
}

fn nextTestFilter(
    arguments: []const []const u8,
    index: *usize,
) !?[]const u8 {
    if (index.* == arguments.len) return null;
    const argument = arguments[index.*];
    index.* += 1;
    const value = if (std.mem.eql(u8, argument, "--test-filter")) blk: {
        if (index.* == arguments.len) return error.MissingTestFilterValue;
        defer index.* += 1;
        break :blk arguments[index.*];
    } else if (std.mem.cutPrefix(u8, argument, "--test-filter=")) |joined| joined else {
        return error.UnsupportedArgument;
    };
    if (value.len == 0) return error.EmptyTestFilterValue;
    return value;
}

fn relayTermination(term: std.process.Child.Term) u8 {
    return switch (term) {
        .exited => |code| code,
        .signal => |signal| blk: {
            if (comptime builtin.os.tag != .windows) {
                std.posix.raise(signal) catch {};
            }
            const code = 128 + @backingInt(signal);
            break :blk @intCast(@min(code, std.math.maxInt(u8)));
        },
        .stopped, .unknown => 1,
    };
}

fn transportDiagnostic(err: anyerror) void {
    var buffer: [512]u8 = undefined;
    var writer = std.Io.File.stderr().writerStreaming(fs_io, &buffer);
    switch (err) {
        error.MissingTestFilterValue, error.EmptyTestFilterValue => writer.interface.writeAll(
            "delegated test filter: --test-filter needs a non-empty value; " ++
                "the child build was not started\n",
        ) catch {},
        error.UnsupportedArgument => writer.interface.writeAll(
            "delegated test filter: only '--test-filter VALUE' and " ++
                "'--test-filter=VALUE' are supported after '--'; " ++
                "the child build was not started\n",
        ) catch {},
        error.TooManyTestFilters => writer.interface.print(
            "delegated test filter: at most {d} filters are supported; " ++
                "the child build was not started\n",
            .{max_test_filters},
        ) catch {},
        else => writer.interface.print(
            "delegated test filter: the child build could not start ({s})\n",
            .{@errorName(err)},
        ) catch {},
    }
    writer.interface.flush() catch {};
}

fn expectCommand(
    expected: []const []const u8,
    actual: []const []const u8,
) !void {
    try std.testing.expectEqual(expected.len, actual.len);
    for (expected, actual) |expected_argument, actual_argument| {
        try std.testing.expectEqualStrings(expected_argument, actual_argument);
    }
}
