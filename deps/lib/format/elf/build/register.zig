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
    const cursor = b.dependency("cursor", .{
        .target = target,
        .optimize = optimize,
    }).module("cursor");

    const imports = [_]std.Build.Module.Import{
        .{ .name = "cursor", .module = cursor },
    };

    const elf = b.addModule("elf", options.createOptions(b, "src/root.zig", &imports));
    const library = b.addLibrary(.{
        .linkage = .static,
        .name = "elf",
        .root_module = elf,
    });
    b.installArtifact(library);

    const tests = b.addTest(.{
        .root_module = b.createModule(options.createOptions(b, "src/test.zig", &imports)),
        .filters = filters,
    });
    const run = b.addRunArtifact(tests);
    b.step("test", "Run ELF64 wire view tests").dependOn(&run.step);
}
