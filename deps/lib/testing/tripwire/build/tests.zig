const std = @import("std");
const build_api = @import("build_api");

pub fn unit(
    b: *std.Build,
    policy: build_api.ModuleOptions,
    sys: *std.Build.Module,
    filters: []const []const u8,
) void {
    const test_module = b.createModule(
        policy.createOptions(b, "src/test.zig", &.{
            .{ .name = "sys", .module = sys },
        }),
    );
    const artifact = b.addTest(.{
        .root_module = test_module,
        .filters = filters,
    });
    const run = b.addRunArtifact(artifact);
    const parent = b.step("test", "Run tripwire tests");
    parent.dependOn(&run.step);
}
