const std = @import("std");
const build = @import("../root.zig");
const launch = @import("launch.zig");

const Run = std.Build.Step.Run;

pub const launcher_artifact_name = "tiny-build-environment";

pub const Assignment = union(enum) {
    value: []const u8,
    file: std.Build.LazyPath,
    directory: std.Build.LazyPath,
    unset,
};

pub const Entry = struct {
    name: []const u8,
    assignment: Assignment,
};

pub fn addLocalLauncher(b: *std.Build) *std.Build.Step.Compile {
    const module_options = build.ModuleOptions.host(b, .small, "");
    return b.addExecutable(.{
        .name = launcher_artifact_name,
        .root_module = b.createModule(module_options.createOptionsWithRoot(
            b.path("src/environment/launch.zig"),
            &.{},
        )),
        .use_llvm = build.hostToolBackend(b),
    });
}

pub fn set(run: *Run, name: []const u8, value: []const u8) void {
    if (foreign(run)) return run.setEnvironmentVariable(name, value);
    const b = run.step.owner;
    insert(run, name, .{ .bytes = b.graph.dupeString(b.fmt("{s}={s}", .{ name, value })) });
}

pub fn setFile(run: *Run, name: []const u8, file: std.Build.LazyPath) void {
    std.debug.assert(!foreign(run));
    const b = run.step.owner;
    run.addFileArg2(file, .{ .prefix = b.fmt("{s}=", .{name}), .make_absolute = true });
    insert(run, name, run.argv.pop().?);
}

pub fn setDirectory(run: *Run, name: []const u8, directory: std.Build.LazyPath) void {
    std.debug.assert(!foreign(run));
    const b = run.step.owner;
    run.addDirectoryArg2(directory, .{ .prefix = b.fmt("{s}=", .{name}), .make_absolute = true });
    insert(run, name, run.argv.pop().?);
}

pub fn unset(run: *Run, name: []const u8) void {
    if (foreign(run)) return run.removeEnvironmentVariable(name);
    const b = run.step.owner;
    const flag = b.fmt("{s}{s}", .{ launch.unset_flag, name });
    insert(run, name, .{ .bytes = b.graph.dupeString(flag) });
}

pub fn assigned(run: *const Run, name: []const u8) ?Assignment {
    var result: ?Assignment = null;
    var entries = iterate(run);
    while (entries.next()) |entry| {
        if (std.mem.eql(u8, entry.name, name)) result = entry.assignment;
    }
    return result;
}

pub fn command(run: *const Run) []const Run.Arg {
    if (!launched(run)) return run.argv.items;
    const arguments = run.argv.items;
    const separator = separatorIndex(run);
    std.debug.assert(std.mem.eql(u8, arguments[0].artifact.artifact.name, launcher_artifact_name));
    std.debug.assert(std.mem.eql(u8, arguments[separator].bytes, launch.separator));
    for (arguments[1..separator]) |argument| switch (argument) {
        .bytes => |bytes| std.debug.assert(std.mem.startsWith(u8, bytes, launch.unset_flag) or
            std.mem.indexOfScalar(u8, bytes, '=') != null),
        .lazy_path => |file| std.debug.assert(std.mem.endsWith(u8, file.prefix, "=")),
        .decorated_directory => |directory| std.debug.assert(std.mem.endsWith(u8, directory.prefix, "=")),
        else => unreachable,
    };
    std.debug.assert(separator + 1 < arguments.len);
    return arguments[separator + 1 ..];
}

pub fn isLauncher(step: *std.Build.Step) bool {
    const compile = step.cast(std.Build.Step.Compile) orelse return false;
    return std.mem.eql(u8, compile.name, launcher_artifact_name);
}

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
    stored_names: []const []const u8,
    stored_values: []const []const u8,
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
            .decorated_directory => |directory| return .{
                .name = directory.prefix[0 .. directory.prefix.len - 1],
                .assignment = .{ .directory = directory.lazy_path },
            },
            else => unreachable,
        }
    }
};

fn insert(run: *Run, name: []const u8, argument: Run.Arg) void {
    std.debug.assert(name.len > 0);
    std.debug.assert(name[0] != '-');
    std.debug.assert(std.mem.indexOfScalar(u8, name, '=') == null);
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
    return installedLauncher(b).?;
}

fn installedLauncher(b: *std.Build) ?*std.Build.Step.Compile {
    for (b.install_tls.step.dependencies.items) |dependency| {
        const install = dependency.cast(std.Build.Step.InstallArtifact) orelse continue;
        if (std.mem.eql(u8, install.artifact.name, launcher_artifact_name)) return install.artifact;
    }
    return null;
}
