const std = @import("std");
const build_api = @import("build_api");

pub fn registered(
    b: *std.Build,
    policy: build_api.ModuleOptions,
    sys: *std.Build.Module,
) *std.Build.Module {
    return b.addModule("tripwire", policy.createOptions(b, "src/root.zig", &.{
        .{ .name = "sys", .module = sys },
    }));
}
