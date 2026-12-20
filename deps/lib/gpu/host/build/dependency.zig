const std = @import("std");

pub const DependencyOptions = struct {
    gpu_tests: bool = false,
    vulkan_tests: bool = false,
    metal_tests: bool = false,
    with_broker: bool = true,
};

pub fn dependencyOptions(b: *std.Build) DependencyOptions {
    return dependencyOptionsWithBroker(b, true);
}

pub fn dependencyOptionsWithBroker(
    b: *std.Build,
    default_with_broker: bool,
) DependencyOptions {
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
        .with_broker = b.option(
            bool,
            "with-broker",
            "Build and stage the Linux glibc tiny-gpu-broker subprocess",
        ) orelse default_with_broker,
    };
}

pub fn dependency(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    options: DependencyOptions,
) *std.Build.Dependency {
    if (options.with_broker) {
        return b.dependency("gpu_host", .{
            .target = target,
            .optimize = optimize,
            .@"gpu-tests" = options.gpu_tests,
            .@"vulkan-tests" = options.vulkan_tests,
            .@"metal-tests" = options.metal_tests,
        });
    }
    return b.dependency("gpu_host", .{
        .target = target,
        .optimize = optimize,
        .@"gpu-tests" = options.gpu_tests,
        .@"vulkan-tests" = options.vulkan_tests,
        .@"metal-tests" = options.metal_tests,
        .@"with-broker" = false,
    });
}
