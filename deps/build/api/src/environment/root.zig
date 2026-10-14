//! Environment variables for a Run step that a cached configuration does not replay.
//!
//! `std.Build.Step.Run.setEnvironmentVariable` copies the whole configure-time environment
//! into the step, the configuration cache stores the copy, and a hit hands it back. For a
//! host-target step these functions leave the step's environment unset and put a host
//! launcher in front of the command instead. The step stores only the named pairs, as
//! arguments, so its cache key covers those pairs and nothing else the configuring process
//! happened to hold, and a hit replays nothing.
//!
//! A step whose command is an artifact built for another machine keeps the stored
//! environment: Zig chooses its interpreter only when spawning the artifact itself fails.
//! Such a step replays the configure-time environment on a hit, as it did before these
//! functions, and its key covers the whole of it. `assigned` and `iterate` read both forms.
const std = @import("std");
const module = @import("../module.zig");
const launch = @import("launch.zig");

const Run = std.Build.Step.Run;

pub const launcher_artifact_name = "tiny-build-environment";

/// What a step's launcher does to one variable.
pub const Assignment = union(enum) {
    value: []const u8,
    file: std.Build.LazyPath,
    unset,
};

pub const Entry = struct {
    name: []const u8,
    assignment: Assignment,
};

/// Declares the launcher in the build API's own build, where dependents find it by name.
/// It runs once per step, so it is built small with LLVM: on measurement-executor that
/// adds 0.5 ms to a step against 5.3 ms for a debug build, for 6.8 s of compile per cache
/// against 5.5 s.
pub fn addLocalLauncher(b: *std.Build) *std.Build.Step.Compile {
    const module_options = module.ModuleOptions.host(b, .small, "");
    return b.addExecutable(.{
        .name = launcher_artifact_name,
        .root_module = b.createModule(module_options.createOptionsWithRoot(
            b.path("src/environment/launch.zig"),
            &.{},
        )),
        .use_llvm = true,
    });
}

/// Sets `name` to `value` for the step's command.
pub fn set(run: *Run, name: []const u8, value: []const u8) void {
    if (foreign(run)) return run.setEnvironmentVariable(name, value);
    const b = run.step.owner;
    insert(run, name, .{ .bytes = b.graph.dupeString(b.fmt("{s}={s}", .{ name, value })) });
}

/// Sets `name` to the path of `file`, and makes the step depend on what produces it.
pub fn setFile(run: *Run, name: []const u8, file: std.Build.LazyPath) void {
    // A stored map holds strings, and a generated path is not known at configure.
    std.debug.assert(!foreign(run));
    const b = run.step.owner;
    run.addFileArg2(file, .{ .prefix = b.fmt("{s}=", .{name}), .make_absolute = true });
    insert(run, name, run.argv.pop().?);
}

/// Removes `name` from what the step's command inherits.
pub fn unset(run: *Run, name: []const u8) void {
    if (foreign(run)) return run.removeEnvironmentVariable(name);
    const b = run.step.owner;
    const flag = b.fmt("{s}{s}", .{ launch.unset_flag, name });
    insert(run, name, .{ .bytes = b.graph.dupeString(flag) });
}

/// The last assignment the step makes to `name`, or null when it inherits the variable.
pub fn assigned(run: *const Run, name: []const u8) ?Assignment {
    var result: ?Assignment = null;
    var entries = iterate(run);
    while (entries.next()) |entry| {
        if (std.mem.eql(u8, entry.name, name)) result = entry.assignment;
    }
    return result;
}

/// Every assignment the step makes, in the order they take effect: first how a stored
/// environment differs from the configure-time one, then the launcher's arguments.
pub fn iterate(run: *const Run) Iterator {
    const arguments = run.argv.items;
    const configured = &run.step.owner.graph.environ_map;
    return .{
        .arguments = if (launched(run)) arguments[1..separatorIndex(run)] else &.{},
        .stored = run.environ_map,
        .configured = configured,
        .stored_names = if (run.environ_map) |stored| stored.keys() else &.{},
        .stored_values = if (run.environ_map) |stored| stored.values() else &.{},
        .configured_names = if (run.environ_map != null) configured.keys() else &.{},
    };
}

pub const Iterator = struct {
    arguments: []const Run.Arg,
    stored: ?*const std.process.Environ.Map,
    configured: *const std.process.Environ.Map,
    /// A stored pair is an assignment when the configure-time environment lacks it.
    stored_names: []const []const u8,
    stored_values: []const []const u8,
    /// A configure-time variable the stored environment lacks is unset for the command.
    configured_names: []const []const u8,

    pub fn next(iterator: *Iterator) ?Entry {
        while (iterator.stored_names.len > 0) {
            const name = iterator.stored_names[0];
            const value = iterator.stored_values[0];
            iterator.stored_names = iterator.stored_names[1..];
            iterator.stored_values = iterator.stored_values[1..];
            if (iterator.configured.get(name)) |inherited| {
                if (std.mem.eql(u8, inherited, value)) continue;
            }
            return .{ .name = name, .assignment = .{ .value = value } };
        }
        while (iterator.configured_names.len > 0) {
            const name = iterator.configured_names[0];
            iterator.configured_names = iterator.configured_names[1..];
            if (iterator.stored.?.get(name) == null) return .{ .name = name, .assignment = .unset };
        }
        if (iterator.arguments.len == 0) return null;
        defer iterator.arguments = iterator.arguments[1..];
        switch (iterator.arguments[0]) {
            .bytes => |bytes| {
                if (std.mem.startsWith(u8, bytes, launch.unset_flag)) {
                    return .{ .name = bytes[launch.unset_flag.len..], .assignment = .unset };
                }
                const split = std.mem.indexOfScalar(u8, bytes, '=').?;
                return .{
                    .name = bytes[0..split],
                    .assignment = .{ .value = bytes[split + 1 ..] },
                };
            },
            .lazy_path => |file| return .{
                .name = file.prefix[0 .. file.prefix.len - 1],
                .assignment = .{ .file = file.lazy_path },
            },
            else => unreachable,
        }
    }
};

fn insert(run: *Run, name: []const u8, argument: Run.Arg) void {
    std.debug.assert(name.len > 0);
    std.debug.assert(name[0] != '-');
    std.debug.assert(std.mem.indexOfScalar(u8, name, '=') == null);
    // A stored map would replace the environment the launcher edits, and replay on a hit.
    // An empty one, from `clearEnvironment`, holds no configure-time state.
    if (run.environ_map) |stored| std.debug.assert(stored.count() == 0);
    const arena = run.step.owner.graph.arena;
    if (!launched(run)) wrap(run);
    run.argv.insert(arena, separatorIndex(run), argument) catch @panic("OOM");
}

fn wrap(run: *Run) void {
    const b = run.step.owner;
    const arena = b.graph.arena;
    std.debug.assert(run.argv.items.len > 0);
    run.addArtifactArg(launcher(b));
    const artifact = run.argv.pop().?;
    run.argv.insert(arena, 0, .{ .bytes = launch.separator }) catch @panic("OOM");
    run.argv.insert(arena, 0, artifact) catch @panic("OOM");
}

/// Whether the step's command is an artifact built for another machine. Zig chooses an
/// interpreter for one only when spawning the first argument fails. Behind the launcher
/// the spawn succeeds and the launcher's own exec fails, so such a step keeps a stored
/// environment, and with it the replay on a configuration cache hit.
fn foreign(run: *const Run) bool {
    if (run.argv.items.len == 0) return false;
    const artifact = switch (run.argv.items[0]) {
        .artifact => |decorated| decorated.artifact,
        else => return false,
    };
    const target = artifact.rootModuleTarget();
    const host = run.step.owner.graph.host.result;
    return target.cpu.arch != host.cpu.arch or target.os.tag != host.os.tag;
}

fn launched(run: *const Run) bool {
    if (run.argv.items.len == 0) return false;
    return switch (run.argv.items[0]) {
        .artifact => |decorated| std.mem.eql(u8, decorated.artifact.name, launcher_artifact_name),
        else => false,
    };
}

fn separatorIndex(run: *const Run) usize {
    for (run.argv.items[1..], 1..) |argument, index| switch (argument) {
        .bytes => |bytes| if (std.mem.eql(u8, bytes, launch.separator)) return index,
        else => {},
    };
    unreachable;
}

fn launcher(b: *std.Build) *std.Build.Step.Compile {
    // `std.Build.dependency` reads the build runner's package table at compile time. A unit
    // test that builds a graph has no such table, so its builder declares the launcher.
    if (comptime @hasDecl(@import("root"), "dependencies")) return packagedLauncher(b);
    return installedLauncher(b) orelse {
        const declared = addLocalLauncher(b);
        b.installArtifact(declared);
        return declared;
    };
}

fn packagedLauncher(b: *std.Build) *std.Build.Step.Compile {
    for (b.available_deps) |dependency| {
        if (std.mem.eql(u8, dependency[0], "build_api")) {
            return b.dependency("build_api", .{}).artifact(launcher_artifact_name);
        }
    }
    // The build API's own build has no dependency on itself and installs the launcher.
    return installedLauncher(b).?;
}

fn installedLauncher(b: *std.Build) ?*std.Build.Step.Compile {
    for (b.install_tls.step.dependencies.items) |dependency| {
        const install = dependency.cast(std.Build.Step.InstallArtifact) orelse continue;
        if (std.mem.eql(u8, install.artifact.name, launcher_artifact_name)) return install.artifact;
    }
    return null;
}
