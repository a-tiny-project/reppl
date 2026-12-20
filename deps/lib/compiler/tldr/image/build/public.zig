const std = @import("std");
const build_api = @import("build_api");
const module = @import("module.zig");

fn resolveDependencies(b: *std.Build, policy: build_api.ModuleOptions) module.Dependencies {
    const options = .{
        .target = policy.target,
        .optimize = policy.optimize,
    };
    return .{
        .alloc_phase = b.dependency("alloc_phase", options).module("alloc_phase"),
        .cursor = b.dependency("cursor", options).module("cursor"),
        .elf = b.dependency("elf", options).module("elf"),
        .isa = b.dependency("isa", options).module("isa"),
        .macho = b.dependency("macho", options).module("macho"),
        .pe = b.dependency("pe", options).module("pe"),
        .sys = if (policy.target.result.os.tag == .freestanding)
            null
        else
            b.dependency("sys", options).module("sys"),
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
        .name = "tldr-image-wasm32",
        .root_module = module.wasmCheck(b, wasm_policy, wasm_deps),
    });
    const wasm_step = b.step("wasm-check", "Compile lib/compiler/tldr/image for wasm32-freestanding");
    wasm_step.dependOn(&wasm_lib.step);

    b.root.access(b.graph.io, "src/test.zig", .{}) catch return;
    const artifact = b.addTest(.{
        .root_module = module.testing(b, policy, deps),
        .filters = build_api.focusedTestFilters(b),
    });
    const parent = b.step("test", "Run the native image loader tests");
    parent.dependOn(&b.addRunArtifact(artifact).step);
    parent.dependOn(wasm_step);
}
