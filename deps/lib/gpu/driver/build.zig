const std = @import("std");
const build_api = @import("build_api");
const sys_build = @import("sys");

fn appleFrameworksAvailable(module: *std.Build.Module) bool {
    return module.owner.graph.host.result.os.tag == .macos or
        module.owner.graph.search_prefixes.items.len > 0;
}

pub fn linkAppleAgx(module: *std.Build.Module, target: std.Target) void {
    if (target.os.tag != .macos or !appleFrameworksAvailable(module)) return;
    const b = module.owner;
    if (b.graph.environ_map.get("SDKROOT")) |sdk| {
        if (std.fs.path.isAbsolute(sdk)) {
            module.addSystemFrameworkPath(.{ .cwd_relative = b.pathJoin(&.{ sdk, "System/Library/Frameworks" }) });
            module.addLibraryPath(.{ .cwd_relative = b.pathJoin(&.{ sdk, "usr/lib" }) });
        }
    }
    module.linkFramework("IOKit", .{});
    module.linkFramework("CoreFoundation", .{});
    module.linkFramework("IOSurface", .{});
}

pub fn linkAppleAgxRuntime(module: *std.Build.Module, target: std.Target) void {
    if (target.os.tag != .macos or !appleFrameworksAvailable(module)) return;
    linkAppleAgx(module, target);
    module.linkFramework("Foundation", .{});
}

pub fn build(b: *std.Build) void {
    build_api.package(b, graph);
}

fn graph(b: *std.Build) void {
    const targets = build_api.standardTargets(b);
    const target = targets.product;
    const optimize = b.standardOptimizeOption(.{});
    const module_options = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const test_filters = build_api.focusedTestFilters(b);

    const gpu_abi = b.dependency("gpu_abi", .{
        .target = target,
        .optimize = optimize,
    }).module("gpu_abi");
    const sys_dep = b.dependency("sys", .{
        .target = target,
        .optimize = optimize,
    });
    const sys_mod = sys_build.module(sys_dep, target.result);
    const driver_mod = b.addModule("gpu_driver", module_options.createOptions(b, "src/root.zig", &.{
        .{ .name = "gpu_abi", .module = gpu_abi },
        .{ .name = "sys", .module = sys_mod },
    }));
    _ = b.addModule("gpu_driver_semantic", module_options.createOptions(b, "src/root.zig", &.{
        .{ .name = "gpu_abi", .module = gpu_abi },
        .{ .name = "sys", .module = sys_dep.module("sys_semantic") },
    }));

    const driver_tests = b.addTest(.{
        .name = "gpu_driver_test",
        .root_module = b.createModule(module_options.createOptions(b, "src/test.zig", &.{
            .{ .name = "gpu_abi", .module = gpu_abi },
            .{ .name = "sys", .module = sys_mod },
        })),
        .filters = test_filters,
    });
    const run_driver_tests = b.addRunArtifact(driver_tests);

    const drm_nvidia_tests = b.addTest(.{
        .name = "gpu_driver_drm_nvidia_test",
        .root_module = b.createModule(module_options.createOptions(b, "src/drm_nvidia_test.zig", &.{
            .{ .name = "sys", .module = sys_mod },
            .{ .name = "gpu_driver", .module = driver_mod },
        })),
        .filters = test_filters,
    });
    const run_drm_nvidia_tests = b.addRunArtifact(drm_nvidia_tests);

    const apple_agx_test_mod = b.createModule(module_options.createOptions(b, "src/agx/live_test.zig", &.{
        .{ .name = "gpu_abi", .module = gpu_abi },
        .{ .name = "sys", .module = sys_mod },
    }));
    linkAppleAgx(apple_agx_test_mod, target.result);
    const apple_agx_tests = b.addTest(.{
        .name = "gpu_driver_apple_agx_test",
        .root_module = apple_agx_test_mod,
        .filters = test_filters,
    });
    const run_apple_agx_tests = b.addRunArtifact(apple_agx_tests);
    run_apple_agx_tests.has_side_effects = true;

    const test_step = b.step("test", "Run lib/gpu/driver NVIDIA RM, Apple AGX, and loader tests");
    test_step.dependOn(&run_driver_tests.step);
    test_step.dependOn(&run_drm_nvidia_tests.step);

    const no_libc_step = build_api.addNoLibcNeededCheck(b, .{
        .target = target,
        .step_name = "no-libc-needed",
        .description = "Check lib/gpu/driver Linux test artifacts do not require libc",
        .label = "gpu-driver-no-libc-needed",
        .artifacts = &.{ driver_tests, drm_nvidia_tests, apple_agx_tests },
        .strict_undefined = .all,
    });
    if (no_libc_step) |step| {
        test_step.dependOn(step);
    }

    const drm_nvidia_step = b.step(
        "drm-nvidia-test",
        "Run live nvidia-drm PRIME DMA-BUF and syncobj tests",
    );
    drm_nvidia_step.dependOn(&run_drm_nvidia_tests.step);

    const apple_agx_test_step = b.step(
        "apple-agx-test",
        "Run Apple AGX direct IOKit compute tests without Metal",
    );
    apple_agx_test_step.dependOn(&run_apple_agx_tests.step);
    if (target.result.os.tag == .macos) {
        const check_no_metal = b.addSystemCommand(&.{
            "/bin/sh",
            "-c",
            "libs=$(/usr/bin/otool -L \"$1\") || exit 1; " ++
                "printf '%s\\n' \"$libs\"; " ++
                "if printf '%s\\n' \"$libs\" | /usr/bin/grep -q Metal; then " ++
                "echo 'apple_agx_test linked Metal.framework' >&2; exit 1; fi",
            "check-agx-no-metal",
        });
        check_no_metal.addFileArg(apple_agx_tests.getEmittedBin());
        apple_agx_test_step.dependOn(&check_no_metal.step);
    }
}
