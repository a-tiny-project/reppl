const std = @import("std");
const build_api = @import("build_api");

pub fn webgpuRingHostPath(dep: *std.Build.Dependency) std.Build.LazyPath {
    return dep.path("src/wasm/webgpu_ring_host.mjs");
}

pub fn gpuRingLayoutPath(dep: *std.Build.Dependency) std.Build.LazyPath {
    return dep.path("src/wasm/gpu_ring_layout.mjs");
}

fn createDefaultGatingModule(
    b: *std.Build,
    policy: build_api.ModuleOptions,
) *std.Build.Module {
    const build_options = b.addOptions();
    build_options.addOption(bool, "gpu_tests", false);
    build_options.addOption(bool, "vulkan_tests", false);
    build_options.addOption(bool, "metal_tests", false);
    return b.createModule(policy.createOptions(b, "src/gating.zig", &.{
        .{ .name = "build_options", .module = build_options.createModule() },
    }));
}

pub fn build(b: *std.Build) void {
    build_api.package(b, buildPackage);
}

fn buildPackage(b: *std.Build) void {
    const targets = build_api.standardTargets(b);
    const target = targets.product;
    const optimize = b.standardOptimizeOption(.{});
    const policy = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };

    const gpu_abi_mod = b.dependency("gpu_abi", .{
        .target = target,
        .optimize = optimize,
    }).module("gpu_abi");
    _ = b.addModule("gpu_core", policy.createOptions(b, "src/root.zig", &.{
        .{ .name = "gpu_abi", .module = gpu_abi_mod },
    }));

    const wasm_target = b.resolveTargetQuery(.{
        .cpu_arch = .wasm32,
        .os_tag = .freestanding,
    });
    const wasm_policy = build_api.ModuleOptions{
        .target = wasm_target,
        .optimize = optimize,
    };
    const wasm_abi = b.dependency("gpu_abi", .{
        .target = wasm_target,
        .optimize = optimize,
    }).module("gpu_abi");
    const wasm_gating = createDefaultGatingModule(b, wasm_policy);
    const wasm_core = b.createModule(wasm_policy.createOptions(b, "src/root.zig", &.{
        .{ .name = "gpu_abi", .module = wasm_abi },
    }));
    const wasm_check_mod = b.createModule(wasm_policy.createOptions(b, "src/wasm_check.zig", &.{
        .{ .name = "gpu_core", .module = wasm_core },
        .{ .name = "gpu_abi", .module = wasm_abi },
        .{ .name = "gpu_gating", .module = wasm_gating },
    }));
    const wasm_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "gpu-core-wasm32",
        .root_module = wasm_check_mod,
    });
    const wasm_step = b.step("wasm-check", "Compile lib/gpu/core for wasm32-freestanding");
    wasm_step.dependOn(&wasm_lib.step);

    if (target.result.os.tag == .freestanding or target.result.os.tag == .wasi) return;

    const test_gating = createDefaultGatingModule(b, policy);
    const test_mod = b.createModule(policy.createOptions(b, "src/test.zig", &.{
        .{ .name = "gpu_abi", .module = gpu_abi_mod },
        .{ .name = "gpu_gating", .module = test_gating },
    }));
    const tests = b.addTest(.{
        .root_module = test_mod,
        .filters = build_api.focusedTestFilters(b),
    });
    const emit_ring_layout = b.addExecutable(.{
        .name = "emit-gpu-ring-layout",
        .root_module = b.createModule(policy.createOptions(b, "src/emit_ring_layout.zig", &.{
            .{ .name = "gpu_abi", .module = gpu_abi_mod },
        })),
    });
    const update_ring_layout = b.addUpdateSourceFiles();
    update_ring_layout.addCopyFileToSource(
        b.addRunArtifact(emit_ring_layout).addOutputFileArg("gpu_ring_layout.mjs"),
        "src/wasm/gpu_ring_layout.mjs",
    );
    b.step("ring-layout", "Write src/wasm/gpu_ring_layout.mjs from ring_transport.zig").dependOn(&update_ring_layout.step);

    const ring_host_test = b.addSystemCommand(&.{"node"});
    ring_host_test.addFileArg(b.path("src/wasm/webgpu_ring_host.test.mjs"));
    ring_host_test.addFileInput(b.path("src/wasm/webgpu_ring_host.mjs"));
    ring_host_test.addFileInput(b.path("src/wasm/gpu_ring_layout.mjs"));
    ring_host_test.expectExitCode(0);

    const test_step = b.step("test", "Run lib/gpu/core contract, prepared, recording, WebGPU and JS ring host tests");
    test_step.dependOn(&b.addRunArtifact(tests).step);
    test_step.dependOn(&ring_host_test.step);
    test_step.dependOn(wasm_step);
}
