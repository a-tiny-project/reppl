const std = @import("std");
const build_api = @import("build_api");

pub const Dependencies = struct {
    tldr_image: *std.Build.Module,
};

pub fn registered(b: *std.Build, policy: build_api.ModuleOptions, deps: Dependencies) *std.Build.Module {
    return b.addModule("choir_load", policy.createOptions(b, "src/root.zig", &.{
        .{ .name = "tldr_image", .module = deps.tldr_image },
    }));
}

pub fn testing(b: *std.Build, policy: build_api.ModuleOptions, deps: Dependencies) *std.Build.Module {
    return b.createModule(policy.createOptions(b, "src/test.zig", &.{
        .{ .name = "tldr_image", .module = deps.tldr_image },
    }));
}

pub fn wasmCheck(b: *std.Build, policy: build_api.ModuleOptions, deps: Dependencies) *std.Build.Module {
    return b.createModule(policy.createOptions(b, "src/wasm_check.zig", &.{
        .{ .name = "tldr_image", .module = deps.tldr_image },
    }));
}
