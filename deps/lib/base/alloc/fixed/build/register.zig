const std = @import("std");
const configuration = @import("configuration.zig");
const module = @import("module.zig");

pub fn build(b: *std.Build) void {
    const config = configuration.resolve(b);
    const alloc_observe = b.dependency("alloc_observe", .{
        .target = config.policy.target,
        .optimize = config.policy.optimize,
        .enabled = config.observe_allocations,
    }).module("alloc_observe");
    const fixed = module.registered(b, config.policy, alloc_observe);
    const artifact = b.addTest(.{
        .root_module = module.testing(b, config.policy, alloc_observe),
        .filters = config.test_filters,
    });
    const parent = b.step("test", "Run owned fixed-buffer tests");
    parent.dependOn(&b.addRunArtifact(artifact).step);

    const proofs = lake(b, &.{ "-q", "--wfail", "build", "AllocFixed" });
    proofs.setCwd(b.path("proof"));
    const emit = lake(b, &.{ "env", "lean", "--run", "Oracle/Main.lean" });
    emit.setCwd(b.path("proof"));
    emit.step.dependOn(&proofs.step);
    emit.has_side_effects = true;
    const replay = b.createModule(config.policy.createOptions(b, "proof/test.zig", &.{
        .{ .name = "alloc_fixed", .module = fixed },
    }));
    replay.addAnonymousImport("vectors", .{ .root_source_file = emit.captureStdOut(.{}) });
    const oracle = b.addTest(.{ .root_module = replay });
    b.step("oracle", "Replay Lean schedules against Monotonic and Fallback").dependOn(&b.addRunArtifact(oracle).step);
}

fn lake(b: *std.Build, arguments: []const []const u8) *std.Build.Step.Run {
    const run = b.addSystemCommand(&.{"sh"});
    run.addFileArg(b.path("../../../../build/lean/cache"));
    run.addArgs(&.{ "off", "--", "lake" });
    run.addArgs(arguments);
    return run;
}
