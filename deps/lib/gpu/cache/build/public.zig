const std = @import("std");
const build_api = @import("build_api");
const sys_build = @import("sys");

pub const DependencyOptions = struct {
    gpu_tests: bool = false,
    vulkan_tests: bool = false,
    metal_tests: bool = false,
};

pub fn dependencyOptions(b: *std.Build) DependencyOptions {
    return .{
        .gpu_tests = b.option(
            bool,
            "gpu-tests",
            "Enable CUDA smoke tests that require an NVIDIA driver and device",
        ) orelse false,
        .vulkan_tests = b.option(
            bool,
            "vulkan-tests",
            "Enable live Vulkan tests that require a loader and a timeline-capable device",
        ) orelse false,
        .metal_tests = b.option(
            bool,
            "metal-tests",
            "Enable live Metal tests that require an Apple Metal runtime",
        ) orelse false,
    };
}

pub fn dependency(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    options: DependencyOptions,
) *std.Build.Dependency {
    return b.dependency("gpu_cache", .{
        .target = target,
        .optimize = optimize,
        .@"gpu-tests" = options.gpu_tests,
        .@"vulkan-tests" = options.vulkan_tests,
        .@"metal-tests" = options.metal_tests,
    });
}

fn resolveHelperTarget(
    b: *std.Build,
    product: std.Build.ResolvedTarget,
) std.Build.ResolvedTarget {
    if (product.query.abi) |abi| {
        if (abi.isGnu()) return product;
    }
    return b.resolveTargetQuery(.{
        .cpu_arch = product.result.cpu.arch,
        .os_tag = .linux,
        .abi = .gnu,
    });
}

fn addPtxCompileExecutable(
    b: *std.Build,
    product: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
) *std.Build.Step.Compile {
    const helper_target = resolveHelperTarget(b, product);
    const helper_policy = build_api.ModuleOptions{
        .target = helper_target,
        .optimize = optimize,
    };
    const helper_sys_dep = b.dependency("sys", .{
        .target = helper_target,
        .optimize = optimize,
    });
    const helper_sys_mod = sys_build.module(helper_sys_dep, helper_target.result);
    const helper_main_mod = b.createModule(helper_policy.createOptions(
        b,
        "src/ptx_compile.zig",
        &.{
            .{ .name = "sys", .module = helper_sys_mod },
        },
    ));
    helper_main_mod.link_libc = true;
    const helper_exe = b.addExecutable(.{
        .name = "tiny-ptx-compile",
        .root_module = helper_main_mod,
    });
    b.addNamedLazyPath("tiny-ptx-compile", helper_exe.getEmittedBin());
    return helper_exe;
}

pub fn build(b: *std.Build) void {
    const targets = build_api.standardTargets(b);
    const target = targets.product;
    const optimize = b.standardOptimizeOption(.{});
    const policy = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const options = dependencyOptions(b);
    const native = target.result.os.tag == .linux or target.result.os.tag == .macos;

    const build_options = b.addOptions();
    build_options.addOption(bool, "gpu_tests", options.gpu_tests);
    const ptx_compile_exe: ?*std.Build.Step.Compile = if (target.result.os.tag == .linux)
        addPtxCompileExecutable(b, target, optimize)
    else
        null;
    const local_ptx_compile_exe = if (targets.sameOsAndArch()) ptx_compile_exe else null;
    if (local_ptx_compile_exe) |exe| {
        build_options.addOptionPath("ptx_compile_path", exe.getEmittedBin());
    } else {
        build_options.addOption([]const u8, "ptx_compile_path", "");
    }
    build_options.addOption([]const u8, "agx_compile_path", "");
    const build_options_mod = build_options.createModule();

    const gpu_abi = b.dependency("gpu_abi", .{
        .target = target,
        .optimize = optimize,
    }).module("gpu_abi");
    const sys_dep = b.dependency("sys", .{
        .target = target,
        .optimize = optimize,
    });
    const sys_mod = sys_build.module(sys_dep, target.result);
    const cache_mod = b.addModule("gpu_cache", policy.createOptions(b, "src/root.zig", &.{
        .{ .name = "build_options", .module = build_options_mod },
        .{ .name = "gpu_abi", .module = gpu_abi },
        .{ .name = "sys", .module = sys_mod },
    }));

    if (ptx_compile_exe) |exe| {
        const install_ptx = b.addInstallArtifact(exe, .{});
        const ptx_step = b.step("ptx-compile", "Install the Linux glibc stateless PTX compiler executable");
        ptx_step.dependOn(&install_ptx.step);
    }

    if (!native) return;

    const gpu_driver_mod = b.dependency("gpu_driver", .{
        .target = target,
        .optimize = optimize,
    }).module("gpu_driver");

    const disk_test_mod = b.createModule(policy.createOptions(b, "src/test.zig", &.{
        .{ .name = "build_options", .module = build_options_mod },
        .{ .name = "gpu_abi", .module = gpu_abi },
        .{ .name = "sys", .module = sys_mod },
    }));
    const disk_tests = b.addTest(.{
        .root_module = disk_test_mod,
        .filters = build_api.focusedTestFilters(b),
    });

    const ptx_test_mod = b.createModule(policy.createOptions(b, "src/ptx_cache/test.zig", &.{
        .{ .name = "build_options", .module = build_options_mod },
        .{ .name = "gpu_cache", .module = cache_mod },
        .{ .name = "gpu_driver", .module = gpu_driver_mod },
    }));
    const ptx_tests = b.addTest(.{
        .root_module = ptx_test_mod,
        .filters = build_api.focusedTestFilters(b),
    });

    const agx_test_mod = b.createModule(policy.createOptions(b, "src/agx_cache/test.zig", &.{
        .{ .name = "gpu_cache", .module = cache_mod },
    }));
    const agx_tests = b.addTest(.{
        .root_module = agx_test_mod,
        .filters = build_api.focusedTestFilters(b),
    });

    const test_step = b.step("test", "Run lib/gpu/cache disk, PTX, and AGX cache tests");
    test_step.dependOn(&b.addRunArtifact(disk_tests).step);
    test_step.dependOn(&b.addRunArtifact(ptx_tests).step);
    test_step.dependOn(&b.addRunArtifact(agx_tests).step);

    const no_libc = build_api.addNoLibcNeededCheck(b, .{
        .target = target,
        .step_name = "no-libc-needed",
        .description = "Check lib/gpu/cache test binaries do not require libc",
        .label = "gpu-cache-no-libc-needed",
        .artifacts = &.{ disk_tests, ptx_tests, agx_tests },
        .strict_undefined = .all,
    });
    if (no_libc) |check| test_step.dependOn(check);
}
