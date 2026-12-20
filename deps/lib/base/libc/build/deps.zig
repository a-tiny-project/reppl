const std = @import("std");
const build_api = @import("build_api");
const sys_build = @import("sys");

pub const Requested = struct {
    sys: ?*std.Build.Module = null,
};

pub fn resolveRequested(
    b: *std.Build,
    policy: build_api.ModuleOptions,
) Requested {
    if (policy.target.result.os.tag == .freestanding) {
        return .{ .sys = null };
    }
    const sys = sys_build.module(b.dependency("sys", .{
        .target = policy.target,
        .optimize = policy.optimize,
    }), policy.target.result);
    return .{ .sys = sys };
}
