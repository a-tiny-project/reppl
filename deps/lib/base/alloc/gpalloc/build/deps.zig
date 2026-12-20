const std = @import("std");
const sys_build = @import("sys");
const build_api = @import("build_api");

pub const Requested = struct {
    sys: *std.Build.Module,
    pretty: *std.Build.Module,
};

pub fn resolveRequested(
    b: *std.Build,
    policy: build_api.ModuleOptions,
) Requested {
    const sys = sys_build.module(b.dependency("sys", .{
        .target = policy.target,
        .optimize = policy.optimize,
    }), policy.target.result);
    const pretty = b.dependency("pretty_core", .{
        .target = policy.target,
        .optimize = policy.optimize,
    }).module("pretty");
    return .{
        .sys = sys,
        .pretty = pretty,
    };
}
