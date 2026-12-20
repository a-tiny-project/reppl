const std = @import("std");
const build_api = @import("build_api");

pub fn build(b: *std.Build) void {
    const options = build_api.ModuleOptions{
        .target = build_api.standardTargets(b).product,
        .optimize = b.standardOptimizeOption(.{}),
    };
    _ = b.addModule("philox", options.createOptions(b, "src/root.zig", &.{}));
    b.dependOnDirectoryContents(b.path("src"));
    b.root.access(b.graph.io, "src/test.zig", .{}) catch return;
    const tests = b.addTest(.{
        .root_module = b.createModule(options.createOptions(b, "src/test.zig", &.{})),
        .filters = build_api.focusedTestFilters(b),
    });
    b.step(
        "test",
        "Run Philox known-answer and boundary tests",
    ).dependOn(&b.addRunArtifact(tests).step);
}
