const std = @import("std");
const alloc_build = @import("alloc");
const gpu_host_build = @import("gpu_host");

pub const DependencyOptions = struct {
    gpu_tests: bool = false,
    vulkan_tests: bool = false,
    metal_tests: bool = false,
    alloc: alloc_build.DependencyOptions,
    observe_allocations: bool = false,
    with_broker: bool = true,
};

pub fn dependencyOptions(b: *std.Build) DependencyOptions {
    return dependencyOptionsWithAlloc(b, alloc_build.dependencyOptions(b));
}

pub fn dependencyOptionsWithAlloc(
    b: *std.Build,
    alloc: alloc_build.DependencyOptions,
) DependencyOptions {
    const gpu_opts = gpu_host_build.dependencyOptions(b);
    return .{
        .gpu_tests = gpu_opts.gpu_tests,
        .vulkan_tests = gpu_opts.vulkan_tests,
        .metal_tests = gpu_opts.metal_tests,
        .alloc = alloc,
        .observe_allocations = b.option(
            bool,
            "observe-allocations",
            "Compile allocator observation into owned dependencies",
        ) orelse false,
        .with_broker = gpu_opts.with_broker,
    };
}

pub fn dependency(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    options: DependencyOptions,
) *std.Build.Dependency {
    if (!options.observe_allocations and options.with_broker) {
        return b.dependency("accy", .{
            .target = target,
            .optimize = optimize,
            .@"gpu-tests" = options.gpu_tests,
            .@"vulkan-tests" = options.vulkan_tests,
            .@"metal-tests" = options.metal_tests,
            .@"test-allocator" = options.alloc.test_allocator_mode,
            .@"allocator-diagnostics" = options.alloc.allocator_diagnostics,
            .@"allocator-phase" = options.alloc.allocator_phase,
        });
    }
    if (options.observe_allocations and options.with_broker) {
        return b.dependency("accy", .{
            .target = target,
            .optimize = optimize,
            .@"gpu-tests" = options.gpu_tests,
            .@"vulkan-tests" = options.vulkan_tests,
            .@"metal-tests" = options.metal_tests,
            .@"test-allocator" = options.alloc.test_allocator_mode,
            .@"allocator-diagnostics" = options.alloc.allocator_diagnostics,
            .@"allocator-phase" = options.alloc.allocator_phase,
            .@"observe-allocations" = true,
        });
    }
    if (!options.observe_allocations) {
        return b.dependency("accy", .{
            .target = target,
            .optimize = optimize,
            .@"gpu-tests" = options.gpu_tests,
            .@"vulkan-tests" = options.vulkan_tests,
            .@"metal-tests" = options.metal_tests,
            .@"test-allocator" = options.alloc.test_allocator_mode,
            .@"allocator-diagnostics" = options.alloc.allocator_diagnostics,
            .@"allocator-phase" = options.alloc.allocator_phase,
            .@"with-broker" = false,
        });
    }
    return b.dependency("accy", .{
        .target = target,
        .optimize = optimize,
        .@"gpu-tests" = options.gpu_tests,
        .@"vulkan-tests" = options.vulkan_tests,
        .@"metal-tests" = options.metal_tests,
        .@"test-allocator" = options.alloc.test_allocator_mode,
        .@"allocator-diagnostics" = options.alloc.allocator_diagnostics,
        .@"allocator-phase" = options.alloc.allocator_phase,
        .@"observe-allocations" = true,
        .@"with-broker" = false,
    });
}
