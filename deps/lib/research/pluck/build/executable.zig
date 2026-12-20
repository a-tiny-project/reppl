const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");
const module = @import("module.zig");

pub fn add(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Step.Compile {
    const executable_module = module.createMainModule(b, options, dependencies);
    const executable = b.addExecutable(.{
        .name = "pluck",
        .root_module = executable_module,
    });
    b.installArtifact(executable);

    const run = b.addRunArtifact(executable);
    run.step.dependOn(b.getInstallStep());
    run.addPassthruArgs();
    const step = b.step("run", "Run pluck");
    step.dependOn(&run.step);
    return executable;
}
