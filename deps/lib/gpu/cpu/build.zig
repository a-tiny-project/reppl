const std = @import("std");
const build_api = @import("build_api");
const tldr_build = @import("tldr");

const Dependencies = struct {
    choir_load: *std.Build.Module,
    gpu_abi: *std.Build.Module,
    gpu_core: *std.Build.Module,
    tldr: *std.Build.Module,
};

fn resolveDependencies(
    b: *std.Build,
    policy: build_api.ModuleOptions,
    tldr_options: tldr_build.DependencyOptions,
) Dependencies {
    return .{
        .choir_load = b.dependency("choir_load", .{
            .target = policy.target,
            .optimize = policy.optimize,
        }).module("choir_load"),
        .gpu_abi = b.dependency("gpu_abi", .{
            .target = policy.target,
            .optimize = policy.optimize,
        }).module("gpu_abi"),
        .gpu_core = b.dependency("gpu_core", .{
            .target = policy.target,
            .optimize = policy.optimize,
        }).module("gpu_core"),
        .tldr = tldr_build.dependency(
            b,
            policy.target,
            policy.optimize,
            tldr_options,
        ).module("tldr"),
    };
}

fn imports(deps: Dependencies) [4]std.Build.Module.Import {
    return .{
        .{ .name = "choir_load", .module = deps.choir_load },
        .{ .name = "gpu_abi", .module = deps.gpu_abi },
        .{ .name = "gpu_core", .module = deps.gpu_core },
        .{ .name = "tldr", .module = deps.tldr },
    };
}

pub fn build(b: *std.Build) void {
    build_api.package(b, buildPackage);
}

fn buildPackage(b: *std.Build) void {
    const policy = build_api.ModuleOptions{
        .target = build_api.standardTargets(b).product,
        .optimize = b.standardOptimizeOption(.{}),
    };
    const tldr_options = tldr_build.dependencyOptions(b);
    const deps = resolveDependencies(b, policy, tldr_options);
    const mod_imports = imports(deps);
    _ = b.addModule("gpu_cpu", policy.createOptions(b, "src/root.zig", &mod_imports));
    b.dependOnDirectoryContents(b.path("src"));

    const wasm_policy = build_api.ModuleOptions{
        .target = b.resolveTargetQuery(.{
            .cpu_arch = .wasm32,
            .os_tag = .freestanding,
        }),
        .optimize = policy.optimize,
    };
    const wasm_deps = resolveDependencies(b, wasm_policy, tldr_options);
    const wasm_imports = imports(wasm_deps);
    const wasm_gpu_cpu = b.createModule(wasm_policy.createOptions(b, "src/root.zig", &wasm_imports));
    const wasm_check_mod = b.createModule(wasm_policy.createOptions(b, "src/wasm.zig", &.{
        .{ .name = "gpu_cpu", .module = wasm_gpu_cpu },
    }));
    const wasm_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "gpu-cpu-wasm32",
        .root_module = wasm_check_mod,
    });
    const wasm_step = b.step("wasm-check", "Compile lib/gpu/cpu for wasm32-freestanding");
    wasm_step.dependOn(&wasm_lib.step);

    if (policy.target.result.os.tag == .freestanding or policy.target.result.os.tag == .wasi) return;

    const test_mod = b.createModule(policy.createOptions(b, "src/test.zig", &mod_imports));
    const tests = b.addTest(.{
        .root_module = test_mod,
        .filters = build_api.focusedTestFilters(b),
    });
    const test_step = b.step("test", "Run lib/gpu/cpu host CPU backend tests");
    test_step.dependOn(&b.addRunArtifact(tests).step);
    test_step.dependOn(wasm_step);
}
