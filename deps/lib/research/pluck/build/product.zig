const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");
const module = @import("module.zig");

pub const Graph = struct {
    pluck: *std.Build.Module,
};

pub fn add(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) Graph {
    const library_module = module.createMainModule(b, options, dependencies);
    const pluck = module.createRootModule(b, options, dependencies);
    build_api.registerModule(b, "pluck", pluck);
    const library = b.addLibrary(.{
        .name = "pluck",
        .root_module = library_module,
        .linkage = .static,
    });
    b.installArtifact(library);
    return .{ .pluck = pluck };
}
