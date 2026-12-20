const std = @import("std");
const build_api = @import("build_api");

pub fn linkedTarget(b: *std.Build, selected: std.Build.ResolvedTarget) std.Build.ResolvedTarget {
    if (selected.result.os.tag != .linux) return selected;
    return b.resolveTargetQuery(.{
        .cpu_arch = selected.result.cpu.arch,
        .os_tag = .linux,
        .abi = .gnu,
    });
}

pub fn add(
    b: *std.Build,
    selected: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    fs_test_options: *std.Build.Step.Options,
    test_filters: []const []const u8,
) ?*std.Build.Step {
    if (selected.result.os.tag != .linux) return null;
    const target = linkedTarget(b, selected);
    const options = build_api.ModuleOptions{ .target = target, .optimize = optimize };
    const dependency_options = .{ .target = target, .optimize = optimize };
    const sys_net_wire = b.createModule(options.createOptions(b, "src/net/wire.zig", &.{}));
    var root_options = options.createOptions(b, "src/test/libc.zig", &.{
        .{
            .name = "alloc_observe_channel",
            .module = b.dependency("alloc_observe_channel", dependency_options).module("alloc_observe_channel"),
        },
        .{
            .name = "alloc_phase",
            .module = b.dependency("alloc_phase", dependency_options).module("alloc_phase"),
        },
        .{ .name = "fs_test_options", .module = fs_test_options.createModule() },
        .{ .name = "sys_net_wire", .module = sys_net_wire },
    });
    root_options.link_libc = true;
    const tests = b.addTest(.{
        .name = "sys-libc-test",
        .root_module = b.createModule(root_options),
        .filters = test_filters,
    });
    return &b.addRunArtifact(tests).step;
}
