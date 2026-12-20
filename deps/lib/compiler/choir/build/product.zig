const std = @import("std");
const build_api = @import("build_api");
const module = @import("module.zig");

pub fn add(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: module.Inputs,
) *std.Build.Module {
    const choir = module.createModule(b, options, inputs);
    build_api.registerModule(b, "choir", choir);
    if (options.target.result.os.tag != .freestanding) {
        const stages = b.addExecutable(.{
            .name = "choir-stages",
            .root_module = b.createModule(options.createOptions(b, "src/tools/stages.zig", &.{
                .{ .name = "choir", .module = choir },
                .{ .name = "pretty", .module = inputs.pretty },
            })),
        });
        b.installArtifact(stages);
    }
    return choir;
}
