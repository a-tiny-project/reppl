const std = @import("std");
const build_api = @import("build_api");

pub const Configuration = struct {
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    test_filters: []const []const u8,
    observe_allocations: bool,
};

pub const Requested = struct {
    alloc_arena: *std.Build.Module,
    pretty: *std.Build.Module,
    pretty_usage: *std.Build.Module,
    build_options: *std.Build.Module,
};

pub fn configure(b: *std.Build) Configuration {
    const target = build_api.standardTargets(b).product;
    const optimize = b.standardOptimizeOption(.{});
    const observe_allocations = b.option(
        bool,
        "observe-allocations",
        "Compile allocator observation into owned Pluck producers",
    ) orelse false;
    return .{
        .target = target,
        .optimize = optimize,
        .test_filters = build_api.focusedTestFilters(b),
        .observe_allocations = observe_allocations,
    };
}

pub fn resolveRequested(b: *std.Build, configuration: Configuration) Requested {
    return resolveRole(
        b,
        configuration.target,
        configuration.optimize,
        configuration.observe_allocations,
    );
}

pub fn resolveFast(b: *std.Build, configuration: Configuration) Requested {
    return resolveRole(
        b,
        configuration.target,
        .fast,
        configuration.observe_allocations,
    );
}

pub fn resolveRole(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    observe_allocations: bool,
) Requested {
    const alloc_arena = arenaDependency(
        b,
        target,
        optimize,
        observe_allocations,
    );
    const pretty_dependency = b.dependency("pretty", .{
        .target = target,
        .optimize = optimize,
    });
    const pretty = pretty_dependency.module("pretty");
    const pretty_usage = pretty_dependency.module("pretty_usage");
    const zon = @import("../build.zig.zon");
    const options = b.addOptions();
    options.addOption([]const u8, "version", zon.version);
    return .{
        .alloc_arena = alloc_arena.module("alloc_arena"),
        .pretty = pretty,
        .pretty_usage = pretty_usage,
        .build_options = options.createModule(),
    };
}

fn arenaDependency(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    observe_allocations: bool,
) *std.Build.Dependency {
    if (!observe_allocations) {
        return b.dependency("alloc_arena", .{
            .target = target,
            .optimize = optimize,
        });
    }
    return b.dependency("alloc_arena", .{
        .target = target,
        .optimize = optimize,
        .@"observe-allocations" = true,
    });
}
