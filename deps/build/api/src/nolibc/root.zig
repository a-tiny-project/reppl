const std = @import("std");
const own = @import("../own.zig");
const inspect_api = @import("inspect_root.zig");

pub const policy = inspect_api.policy;
pub const name_window_bytes = inspect_api.name_window_bytes;
pub const Checks = inspect_api.Checks;
pub const Kind = inspect_api.Kind;
pub const Finding = inspect_api.Finding;
pub const Refusal = inspect_api.Refusal;
pub const Error = inspect_api.Error;
pub const Report = inspect_api.Report;
pub const inspect = inspect_api.inspect;

pub const NoLibcArtifactPolicy = union(enum) {
    none,
    all,
    artifacts: []const *std.Build.Step.Compile,
};

pub const NoLibcNeededCheck = struct {
    target: std.Build.ResolvedTarget,
    step_name: []const u8,
    description: []const u8,
    label: []const u8,
    artifacts: []const *std.Build.Step.Compile,
    strict_undefined: NoLibcArtifactPolicy = .none,
};

pub const NoLibcNeededAttachment = struct {
    target: std.Build.ResolvedTarget,
    label: []const u8,
    artifacts: []const *std.Build.Step.Compile,
    strict_undefined: NoLibcArtifactPolicy = .none,
};

pub fn addNoLibcNeededCheck(b: *std.Build, options: NoLibcNeededCheck) ?*std.Build.Step {
    if (options.target.result.os.tag != .linux) return null;

    const step = b.step(options.step_name, options.description);
    attachNoLibcNeededCheck(b, step, .{
        .target = options.target,
        .label = options.label,
        .artifacts = options.artifacts,
        .strict_undefined = options.strict_undefined,
    });
    return step;
}

pub fn attachNoLibcNeededCheck(
    b: *std.Build,
    step: *std.Build.Step,
    options: NoLibcNeededAttachment,
) void {
    if (options.target.result.os.tag != .linux) return;

    const tool = inspector(b);
    for (options.artifacts) |artifact| {
        const run = std.Build.Step.Run.create(b, b.fmt("{s} {s}", .{
            options.label,
            artifact.out_filename,
        }));
        run.addFileArg(tool);
        run.addArg(options.label);
        run.addArg(checks(artifact, options.strict_undefined));
        run.addArtifactArg(artifact);
        run.expectExitCode(0);
        step.dependOn(&run.step);
        inline for (.{ "c", "m" }) |library| {
            if (hasSystemLibraryDependency(b.allocator, artifact, library)) {
                const failure = b.addFail(b.fmt(
                    "[{s}] {s} transitively depends on lib{s}",
                    .{ options.label, artifact.out_filename, library },
                ));
                step.dependOn(&failure.step);
            }
        }
    }
}

fn checks(artifact: *std.Build.Step.Compile, strict_undefined: NoLibcArtifactPolicy) []const u8 {
    return switch (strict_undefined) {
        .none => "-",
        .all => "u",
        .artifacts => |artifacts| if (std.mem.indexOfScalar(
            *std.Build.Step.Compile,
            artifacts,
            artifact,
        ) != null) "u" else "-",
    };
}

const inspector_name = "build_api_nolibc_inspect";

fn addInspectorSources(b: *std.Build) *std.Build.Step.WriteFile {
    const sources = b.addWriteFiles();
    _ = sources.add("main.zig", own.bytes(b, "src/nolibc/main.zig"));
    _ = sources.add("inspect_root.zig", own.bytes(b, "src/nolibc/inspect_root.zig"));
    _ = sources.add("inspect.zig", own.bytes(b, "src/nolibc/inspect.zig"));
    _ = sources.add("policy.zig", own.bytes(b, "src/nolibc/policy.zig"));
    return sources;
}

pub fn inspector(b: *std.Build) std.Build.LazyPath {
    if (b.named_lazy_paths.get(inspector_name)) |path| return path;
    const sources = addInspectorSources(b);
    const tool = b.addExecutable(.{
        .name = "nolibc-inspect",
        .root_module = b.createModule(.{
            .root_source_file = sources.getDirectory().path(b, "main.zig"),
            .target = b.graph.host,
            .optimize = .Debug,
        }),
    });
    tool.incremental = false;
    const path = tool.getEmittedBin();
    b.addNamedLazyPath(inspector_name, path);
    return path;
}

pub fn inspectModule(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
) *std.Build.Module {
    const sources = addInspectorSources(b);
    return b.createModule(.{
        .root_source_file = sources.getDirectory().path(b, "inspect_root.zig"),
        .target = target,
        .optimize = optimize,
    });
}

fn hasSystemLibraryDependency(
    allocator: std.mem.Allocator,
    artifact: *std.Build.Step.Compile,
    name: []const u8,
) bool {
    var compiles: std.AutoArrayHashMapUnmanaged(*std.Build.Step.Compile, void) = .empty;
    defer compiles.deinit(allocator);
    var modules: std.AutoArrayHashMapUnmanaged(*std.Build.Module, void) = .empty;
    defer modules.deinit(allocator);

    compiles.put(allocator, artifact, {}) catch @panic("OOM");
    var compile_index: usize = 0;
    var module_index: usize = 0;
    var links_libc = false;
    var links_libcpp = false;

    while (compile_index < compiles.count() or module_index < modules.count()) {
        while (compile_index < compiles.count()) : (compile_index += 1) {
            const compile = compiles.keys()[compile_index];
            modules.put(allocator, compile.root_module, {}) catch @panic("OOM");
        }
        while (module_index < modules.count()) : (module_index += 1) {
            const module = modules.keys()[module_index];
            links_libc = links_libc or (module.link_libc orelse false);
            links_libcpp = links_libcpp or (module.link_libcpp orelse false);
            for (module.import_table.values()) |import| {
                modules.put(allocator, import, {}) catch @panic("OOM");
            }
            for (module.link_objects.items) |object| switch (object) {
                .system_lib => |library| {
                    if (std.mem.eql(u8, library.name, name)) return true;
                },
                .other_step => |compile| {
                    compiles.put(allocator, compile, {}) catch @panic("OOM");
                },
                else => {},
            };
        }
    }

    const target = artifact.rootModuleTarget();
    if (std.zig.target.isLibCLibName(&target, name)) return links_libc;
    if (std.zig.target.isLibCxxLibName(&target, name)) return links_libcpp;
    return false;
}
