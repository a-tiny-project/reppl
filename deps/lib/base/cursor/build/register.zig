const std = @import("std");
const build_api = @import("build_api");

pub fn build(b: *std.Build) void {
    const target = build_api.standardTargets(b).product;
    const optimize = b.standardOptimizeOption(.{});
    const options = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const filters = build_api.focusedTestFilters(b);

    const cursor = b.addModule("cursor", options.createOptions(b, "src/root.zig", &.{}));
    const library = b.addLibrary(.{
        .linkage = .static,
        .name = "cursor",
        .root_module = cursor,
    });
    b.installArtifact(library);

    const tests = b.addTest(.{
        .root_module = b.createModule(options.createOptions(b, "src/test.zig", &.{})),
        .filters = filters,
    });
    const run = b.addRunArtifact(tests);
    b.step("test", "Run byte cursor tests").dependOn(&run.step);
}
