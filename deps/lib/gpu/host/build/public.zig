const std = @import("std");
const build_api = @import("build_api");
const boundary = @import("boundary.zig");
const dependency_owner = @import("dependency.zig");
const gpu_driver_build = @import("gpu_driver");
const sys_build = @import("sys");

pub const Imports = struct {
    build_options: *std.Build.Module,
    gating: *std.Build.Module,
    gpu_abi: *std.Build.Module,
    gpu_core: *std.Build.Module,
    gpu_cache: ?*std.Build.Module = null,
    pretty: ?*std.Build.Module = null,
    sys: ?*std.Build.Module = null,
    gpu_driver: ?*std.Build.Module = null,
};

pub const ModuleInputs = struct {
    root_source_file: []const u8,
    native: bool,
    imports: Imports,
};

pub const Graph = struct {
    module_options: build_api.ModuleOptions,
    options: dependency_owner.DependencyOptions,
    native: bool,
    imports: Imports,
    gpu_host: *std.Build.Module,
    broker: ?*std.Build.Step.Compile = null,
    agx_compile: ?*std.Build.Step.Compile = null,
};

fn resolveBrokerTarget(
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

fn addBrokerExecutable(
    b: *std.Build,
    product: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
) *std.Build.Step.Compile {
    const broker_target = resolveBrokerTarget(b, product);
    const broker_policy = build_api.ModuleOptions{
        .target = broker_target,
        .optimize = optimize,
    };
    const broker_build_options = b.addOptions();
    broker_build_options.addOption(bool, "gpu_tests", false);
    broker_build_options.addOption(bool, "vulkan_tests", false);
    broker_build_options.addOption(bool, "metal_tests", false);
    broker_build_options.addOption(bool, "native_backend_modules", true);
    broker_build_options.addOption([]const u8, "gpu_broker_path", "");
    broker_build_options.addOption([]const u8, "agx_compile_path", "");
    const broker_build_options_mod = broker_build_options.createModule();

    const broker_sys_dep = b.dependency("sys", .{
        .target = broker_target,
        .optimize = optimize,
    });
    const broker_sys_mod = sys_build.module(broker_sys_dep, broker_target.result);
    const broker_gpu_driver_mod = b.dependency("gpu_driver", .{
        .target = broker_target,
        .optimize = optimize,
    }).module("gpu_driver");
    const broker_abi = b.dependency("gpu_abi", .{
        .target = broker_target,
        .optimize = optimize,
    }).module("gpu_abi");
    const broker_core_dep = b.dependency("gpu_core", .{
        .target = broker_target,
        .optimize = optimize,
    });
    const broker_cache_mod = b.dependency("gpu_cache", .{
        .target = broker_target,
        .optimize = optimize,
    }).module("gpu_cache");
    const broker_pretty = b.dependency("pretty_core", .{
        .target = broker_target,
        .optimize = optimize,
    }).module("pretty");
    const broker_gating = b.createModule(broker_policy.createOptionsWithRoot(
        broker_core_dep.path("src/gating.zig"),
        &.{.{ .name = "build_options", .module = broker_build_options_mod }},
    ));
    const broker_gpu_mod = addHostModule(b, broker_policy, null, .{
        .root_source_file = "src/root.zig",
        .native = true,
        .imports = .{
            .build_options = broker_build_options_mod,
            .gating = broker_gating,
            .gpu_abi = broker_abi,
            .gpu_core = broker_core_dep.module("gpu_core"),
            .gpu_cache = broker_cache_mod,
            .pretty = broker_pretty,
            .sys = broker_sys_mod,
            .gpu_driver = broker_gpu_driver_mod,
        },
    });
    broker_gpu_mod.link_libc = true;

    const broker_main_mod = b.createModule(broker_policy.createOptions(b, "src/broker/main.zig", &.{
        .{ .name = "gpu", .module = broker_gpu_mod },
        .{ .name = "gpu_abi", .module = broker_abi },
        .{ .name = "gpu_core", .module = broker_core_dep.module("gpu_core") },
    }));
    broker_main_mod.link_libc = true;
    const broker_exe = b.addExecutable(.{
        .name = "tiny-gpu-broker",
        .root_module = broker_main_mod,
    });
    b.addNamedLazyPath("tiny-gpu-broker", broker_exe.getEmittedBin());
    return broker_exe;
}

fn addAgxCompileExecutable(
    b: *std.Build,
    product: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
) *std.Build.Step.Compile {
    const helper_policy = build_api.ModuleOptions{
        .target = product,
        .optimize = optimize,
    };
    const helper_core_dep = b.dependency("gpu_core", .{
        .target = product,
        .optimize = optimize,
    });
    const helper_cache_mod = b.dependency("gpu_cache", .{
        .target = product,
        .optimize = optimize,
    }).module("gpu_cache");
    const helper_sys_dep = b.dependency("sys", .{
        .target = product,
        .optimize = optimize,
    });
    const helper_sys_mod = sys_build.module(helper_sys_dep, product.result);
    const helper_gpu_driver_mod = b.dependency("gpu_driver", .{
        .target = product,
        .optimize = optimize,
    }).module("gpu_driver");
    const helper_build_options = b.addOptions();
    helper_build_options.addOption(bool, "gpu_tests", false);
    helper_build_options.addOption(bool, "vulkan_tests", false);
    helper_build_options.addOption(bool, "metal_tests", false);
    const helper_gating = b.createModule(helper_policy.createOptionsWithRoot(
        helper_core_dep.path("src/gating.zig"),
        &.{.{ .name = "build_options", .module = helper_build_options.createModule() }},
    ));
    const helper_metal_runtime = b.createModule(helper_policy.createOptions(b, "src/runtime/metal/runtime/root.zig", &.{
        .{ .name = "gpu_driver", .module = helper_gpu_driver_mod },
        .{ .name = "gpu_gating", .module = helper_gating },
        .{ .name = "sys", .module = helper_sys_mod },
    }));
    const helper_main_mod = b.createModule(helper_policy.createOptions(b, "src/agx_compile/main.zig", &.{
        .{ .name = "gpu_cache", .module = helper_cache_mod },
        .{ .name = "gpu_metal_runtime", .module = helper_metal_runtime },
    }));
    helper_main_mod.link_libc = true;
    sys_build.linkAppleMetal(helper_main_mod, product.result);
    gpu_driver_build.linkAppleAgx(helper_main_mod, product.result);
    const helper_exe = b.addExecutable(.{
        .name = "tiny-agx-compile",
        .root_module = helper_main_mod,
    });
    b.addNamedLazyPath("tiny-agx-compile", helper_exe.getEmittedBin());
    return helper_exe;
}

pub fn addHostModule(
    b: *std.Build,
    policy: build_api.ModuleOptions,
    expose: ?[]const u8,
    inputs: ModuleInputs,
) *std.Build.Module {
    const module_options = policy.createOptions(b, inputs.root_source_file, &.{
        .{ .name = "build_options", .module = inputs.imports.build_options },
        .{ .name = "gpu_gating", .module = inputs.imports.gating },
        .{ .name = "gpu_abi", .module = inputs.imports.gpu_abi },
        .{ .name = "gpu_core", .module = inputs.imports.gpu_core },
    });
    const module = if (expose) |name|
        b.addModule(name, module_options)
    else
        b.createModule(module_options);
    if (inputs.imports.gpu_cache) |cache_mod| {
        module.addImport("gpu_cache", cache_mod);
    }
    if (inputs.imports.pretty) |pretty_mod| {
        module.addImport("pretty", pretty_mod);
    }
    if (inputs.imports.sys) |sys_mod| {
        module.addImport("sys", sys_mod);
    }
    if (inputs.imports.gpu_driver) |gpu_driver_mod| {
        module.addImport("gpu_driver", gpu_driver_mod);
    }
    if (inputs.native) {
        gpu_driver_build.linkAppleAgxRuntime(module, policy.target.result);
    }
    return module;
}

pub fn supportsNativeDriverModules(target: std.Target) bool {
    return target.os.tag == .linux or target.os.tag == .macos;
}

pub fn add(b: *std.Build) Graph {
    const targets = build_api.standardTargets(b);
    const target = targets.product;
    const optimize = b.standardOptimizeOption(.{});
    const module_options = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const options = dependency_owner.dependencyOptions(b);
    const native_drivers = supportsNativeDriverModules(target.result);

    const build_options = b.addOptions();
    build_options.addOption(bool, "gpu_tests", options.gpu_tests);
    build_options.addOption(bool, "vulkan_tests", options.vulkan_tests);
    build_options.addOption(bool, "metal_tests", options.metal_tests);
    build_options.addOption(bool, "native_backend_modules", native_drivers);
    const broker_exe: ?*std.Build.Step.Compile = if (native_drivers and options.with_broker and target.result.os.tag == .linux)
        addBrokerExecutable(b, target, optimize)
    else
        null;
    const local_broker_exe = if (targets.sameOsAndArch()) broker_exe else null;
    if (local_broker_exe) |exe| {
        build_options.addOptionPath("gpu_broker_path", exe.getEmittedBin());
    } else {
        build_options.addOption([]const u8, "gpu_broker_path", "");
    }
    const agx_compile_exe: ?*std.Build.Step.Compile = if (native_drivers and target.result.os.tag == .macos)
        addAgxCompileExecutable(b, target, optimize)
    else
        null;
    if (agx_compile_exe) |exe| {
        build_options.addOptionPath("agx_compile_path", exe.getEmittedBin());
    } else {
        build_options.addOption([]const u8, "agx_compile_path", "");
    }
    const build_options_mod = build_options.createModule();

    const gpu_abi_mod = b.dependency("gpu_abi", .{
        .target = target,
        .optimize = optimize,
    }).module("gpu_abi");
    const gpu_core_dep = b.dependency("gpu_core", .{
        .target = target,
        .optimize = optimize,
    });
    const gpu_core_mod = gpu_core_dep.module("gpu_core");
    const gating_mod = b.addModule("gpu_gating", module_options.createOptionsWithRoot(
        gpu_core_dep.path("src/gating.zig"),
        &.{.{ .name = "build_options", .module = build_options_mod }},
    ));

    const sys_mod: ?*std.Build.Module = if (native_drivers) blk: {
        const sys_dep = b.dependency("sys", .{
            .target = target,
            .optimize = optimize,
        });
        break :blk sys_build.module(sys_dep, target.result);
    } else null;
    const gpu_driver_mod: ?*std.Build.Module = if (native_drivers)
        b.dependency("gpu_driver", .{
            .target = target,
            .optimize = optimize,
        }).module("gpu_driver")
    else
        null;
    const gpu_cache_mod: ?*std.Build.Module = if (native_drivers)
        b.dependency("gpu_cache", .{
            .target = target,
            .optimize = optimize,
            .@"gpu-tests" = options.gpu_tests,
            .@"vulkan-tests" = options.vulkan_tests,
            .@"metal-tests" = options.metal_tests,
        }).module("gpu_cache")
    else
        null;
    const pretty_mod: ?*std.Build.Module = if (native_drivers)
        b.dependency("pretty_core", .{
            .target = target,
            .optimize = optimize,
        }).module("pretty")
    else
        null;

    const imports = Imports{
        .build_options = build_options_mod,
        .gating = gating_mod,
        .gpu_abi = gpu_abi_mod,
        .gpu_core = gpu_core_mod,
        .gpu_cache = gpu_cache_mod,
        .pretty = pretty_mod,
        .sys = sys_mod,
        .gpu_driver = gpu_driver_mod,
    };
    const gpu_host_mod = addHostModule(b, module_options, "gpu_host", .{
        .root_source_file = "src/root.zig",
        .native = native_drivers,
        .imports = imports,
    });
    boundary.requireCompilerFreeBoundary(b, gpu_host_mod);
    return .{
        .module_options = module_options,
        .options = options,
        .native = native_drivers,
        .imports = imports,
        .gpu_host = gpu_host_mod,
        .broker = broker_exe,
        .agx_compile = agx_compile_exe,
    };
}

pub fn build(b: *std.Build) void {
    _ = add(b);
}
