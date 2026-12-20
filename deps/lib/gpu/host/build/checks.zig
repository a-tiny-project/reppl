const std = @import("std");
const build_api = @import("build_api");
const boundary = @import("boundary.zig");
const public = @import("public.zig");
const sys_build = @import("sys");

pub const Checks = struct {
    test_module: *std.Build.Module,
    test_step: *std.Build.Step,
    no_libc_step: ?*std.Build.Step,
};

pub fn build(b: *std.Build) void {
    const graph = public.add(b);
    if (!graph.native) return;
    _ = add(b, graph);
}

pub fn add(b: *std.Build, graph: public.Graph) Checks {
    const test_mod = public.addHostModule(b, graph.module_options, null, .{
        .root_source_file = "src/test.zig",
        .native = true,
        .imports = graph.imports,
    });
    test_mod.link_libc = graph.module_options.target.result.os.tag == .macos;
    boundary.requireCompilerFreeBoundary(b, test_mod);
    const tests = b.addTest(.{
        .root_module = test_mod,
        .filters = build_api.focusedTestFilters(b),
    });
    const run_tests = b.addRunArtifact(tests);
    const test_step = b.step("test", "Run lib/gpu/host CUDA, Vulkan, Metal, and broker tests");
    test_step.dependOn(&run_tests.step);

    const metal_semantic_step = addAppleMetalSemanticCheck(b);
    test_step.dependOn(metal_semantic_step);

    const no_libc_step = build_api.addNoLibcNeededCheck(b, .{
        .target = graph.module_options.target,
        .step_name = "no-libc-needed",
        .description = "Check the lib/gpu/host test witness does not require libc",
        .label = "gpu-host-no-libc-needed",
        .artifacts = &.{tests},
        .strict_undefined = .all,
    });
    if (no_libc_step) |check| test_step.dependOn(check);

    return .{
        .test_module = test_mod,
        .test_step = test_step,
        .no_libc_step = no_libc_step,
    };
}

fn addAppleMetalSemanticCheck(b: *std.Build) *std.Build.Step {
    const step = b.step(
        "apple-metal-semantic-objects",
        "Compile the Apple Metal runtime probe for aarch64-macos and x86_64-macos",
    );
    const arm64 = addAppleMetalSemanticObject(b, .aarch64);
    const x86_64 = addAppleMetalSemanticObject(b, .x86_64);
    step.dependOn(&arm64.step);
    step.dependOn(&x86_64.step);
    return step;
}

fn addAppleMetalSemanticObject(
    b: *std.Build,
    arch: std.Target.Cpu.Arch,
) *std.Build.Step.Compile {
    const target = b.resolveTargetQuery(.{
        .cpu_arch = arch,
        .os_tag = .macos,
    });
    const module_options = build_api.ModuleOptions{
        .target = target,
        .optimize = .fast,
        .strip = true,
    };
    const sys_dep = b.dependency("sys", .{
        .target = target,
        .optimize = .fast,
    });
    const sys_mod = sys_build.module(sys_dep, target.result);
    const gpu_driver_mod = b.dependency("gpu_driver", .{
        .target = target,
        .optimize = .fast,
    }).module("gpu_driver");
    const semantic_build_options = b.addOptions();
    semantic_build_options.addOption(bool, "gpu_tests", false);
    semantic_build_options.addOption(bool, "vulkan_tests", false);
    semantic_build_options.addOption(bool, "metal_tests", false);
    const gpu_core_dep = b.dependency("gpu_core", .{
        .target = target,
        .optimize = .fast,
    });
    const gating = b.createModule(module_options.createOptionsWithRoot(
        gpu_core_dep.path("src/gating.zig"),
        &.{.{ .name = "build_options", .module = semantic_build_options.createModule() }},
    ));
    const runtime = b.createModule(module_options.createOptions(b, "src/runtime/metal/runtime/root.zig", &.{
        .{ .name = "gpu_driver", .module = gpu_driver_mod },
        .{ .name = "gpu_gating", .module = gating },
        .{ .name = "sys", .module = sys_mod },
    }));
    const probe = b.createModule(module_options.createOptions(b, "src/runtime/metal/probe.zig", &.{
        .{ .name = "gpu_metal_runtime", .module = runtime },
    }));
    return b.addObject(.{
        .name = b.fmt("gpu_metal_semantic_{s}", .{@tagName(arch)}),
        .root_module = probe,
    });
}
