const std = @import("std");
const build_api = @import("build_api");
const module = @import("module.zig");

fn resolveDependencies(b: *std.Build, policy: build_api.ModuleOptions) module.Dependencies {
    return .{
        .tldr_image = b.dependency("tldr_image", .{
            .target = policy.target,
            .optimize = policy.optimize,
        }).module("tldr_image"),
    };
}

pub fn build(b: *std.Build) void {
    const policy = build_api.ModuleOptions{
        .target = build_api.standardTargets(b).product,
        .optimize = b.standardOptimizeOption(.{}),
    };
    const deps = resolveDependencies(b, policy);
    _ = module.registered(b, policy, deps);
    b.dependOnDirectoryContents(b.path("src"));

    const wasm_policy = build_api.ModuleOptions{
        .target = b.resolveTargetQuery(.{
            .cpu_arch = .wasm32,
            .os_tag = .freestanding,
        }),
        .optimize = policy.optimize,
    };
    const wasm_deps = resolveDependencies(b, wasm_policy);
    const wasm_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "choir-load-wasm32",
        .root_module = module.wasmCheck(b, wasm_policy, wasm_deps),
    });
    const wasm_step = b.step("wasm-check", "Compile lib/compiler/choir/load for wasm32-freestanding");
    wasm_step.dependOn(&wasm_lib.step);

    if (policy.target.result.os.tag == .freestanding or policy.target.result.os.tag == .wasi) return;

    b.root.access(b.graph.io, "src/test.zig", .{}) catch return;
    const artifact = b.addTest(.{
        .root_module = module.testing(b, policy, deps),
        .filters = build_api.focusedTestFilters(b),
    });
    const parent = b.step("test", "Run the Choir execution loader tests");
    parent.dependOn(&b.addRunArtifact(artifact).step);
    parent.dependOn(wasm_step);
}
