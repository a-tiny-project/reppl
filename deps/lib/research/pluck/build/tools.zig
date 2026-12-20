const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");
const module = @import("module.zig");

pub fn add(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) void {
    const bif_to_pluck_module = module.createBifCliModule(b, options, dependencies);
    const bif_to_pluck = b.addExecutable(.{
        .name = "bif2pluck",
        .root_module = bif_to_pluck_module,
    });
    b.installArtifact(bif_to_pluck);
    const run_bif_to_pluck = b.addRunArtifact(bif_to_pluck);
    run_bif_to_pluck.step.dependOn(b.getInstallStep());
    run_bif_to_pluck.addPassthruArgs();
    const bif_to_pluck_step = b.step("bif2pluck", "Run BIF to pluck transpiler");
    bif_to_pluck_step.dependOn(&run_bif_to_pluck.step);

    const infer_module = module.createBifInferModule(b, options, dependencies);
    const infer = b.addExecutable(.{
        .name = "bn_infer",
        .root_module = infer_module,
    });
    b.installArtifact(infer);
}
