const std = @import("std");
const build_api = @import("build_api");
const module = @import("module.zig");
const tests = @import("tests.zig");

pub fn build(b: *std.Build) void {
    const config = build_api.resolvePackageConfiguration(b);
    const sys = b.dependency("sys", .{
        .target = config.policy.target,
        .optimize = config.policy.optimize,
    }).module("sys");
    const tripwire = module.registered(b, config.policy, sys);
    _ = build_api.addStaticLibrary(b, .{
        .name = "tripwire",
        .root_module = tripwire,
    });
    tests.unit(b, config.policy, sys, config.test_filters);
}
