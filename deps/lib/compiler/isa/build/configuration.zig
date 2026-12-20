const std = @import("std");
const build_api = @import("build_api");

pub const Configuration = struct {
    policy: build_api.ModuleOptions,
    filters: []const []const u8,

    pub const memory_ownership = .{
        .{
            .kind = .pointer_field,
            .symbol = "filters: []const []const u8",
            .disposition = .borrowed,
            .borrowed = .{
                .source = .caller,
                .lifetime = "Zig build graph configuration lifetime",
            },
        },
    };
};

pub fn resolve(b: *std.Build) Configuration {
    return .{
        .policy = .{
            .target = build_api.standardTargets(b).product,
            .optimize = b.standardOptimizeOption(.{}),
        },
        .filters = build_api.focusedTestFilters(b),
    };
}
