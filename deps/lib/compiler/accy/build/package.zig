const std = @import("std");
const build_api = @import("build_api");
const dependency_owner = @import("dependency.zig");
const gpu_build = @import("gpu_host");
const alloc_build = @import("alloc");

const AccyModuleOptions = struct {
    expose: ?[]const u8 = null,
    root_source_file: []const u8 = "src/root.zig",
    module_options: build_api.ModuleOptions,
    build_options: *std.Build.Module,
    gating: *std.Build.Module,
    choir: *std.Build.Module,
    gpu: *std.Build.Module,
    gpu_cpu: *std.Build.Module,
    philox: *std.Build.Module,
    pretty: *std.Build.Module,
    tldr_image: *std.Build.Module,
    alloc_limit: *std.Build.Module,
    discovery: *std.Build.Module,
    accy_axis: *std.Build.Module,
    accy_plan: *std.Build.Module,
    accy_kernel_model: *std.Build.Module,
    accy_choir: *std.Build.Module,
    tripwire: ?*std.Build.Module = null,
    accy_alloc_check: ?*std.Build.Module = null,
    publication_source: ?*std.Build.Module = null,
};

fn addAccyModule(b: *std.Build, options: AccyModuleOptions) *std.Build.Module {
    const arena = options.choir.import_table.get("alloc_arena") orelse
        @panic("choir module is missing alloc_arena");
    const alloc_phase = options.choir.import_table.get("alloc_phase") orelse
        @panic("choir module is missing alloc_phase");
    const alloc_observe = options.choir.import_table.get("alloc_observe") orelse
        @panic("choir module is missing alloc_observe");
    const choir_load = options.choir.import_table.get("choir_load") orelse
        @panic("choir module is missing choir_load");
    build_api.requireImport(arena, "alloc_observe", alloc_observe);
    const fixed = options.choir.import_table.get("alloc_fixed") orelse
        @panic("choir module is missing alloc_fixed");
    build_api.requireImport(fixed, "alloc_observe", alloc_observe);
    const module_options = options.module_options.createOptions(b, options.root_source_file, &.{
        .{ .name = "test_discovery", .module = options.discovery },
        .{ .name = "accy_axis", .module = options.accy_axis },
        .{ .name = "accy_plan", .module = options.accy_plan },
        .{ .name = "accy_kernel_model", .module = options.accy_kernel_model },
        .{ .name = "accy_choir", .module = options.accy_choir },
        .{ .name = "alloc_arena", .module = arena },
        .{ .name = "alloc_fixed", .module = fixed },
        .{ .name = "alloc_limit", .module = options.alloc_limit },
        .{ .name = "alloc_phase", .module = alloc_phase },
        .{ .name = "build_options", .module = options.build_options },
        .{ .name = "accy_validation_gating", .module = options.gating },
        .{ .name = "choir", .module = options.choir },
        .{ .name = "choir_load", .module = choir_load },
        .{ .name = "gpu_abi", .module = options.choir.import_table.get("gpu_abi").? },
        .{ .name = "gpu", .module = options.gpu },
        .{ .name = "gpu_cpu", .module = options.gpu_cpu },
        .{ .name = "philox", .module = options.philox },
        .{ .name = "pretty", .module = options.pretty },
        .{ .name = "tldr_image", .module = options.tldr_image },
    });
    const module = if (options.expose) |name|
        b.addModule(name, module_options)
    else
        b.createModule(module_options);
    if (options.tripwire) |tripwire| module.addImport("tripwire", tripwire);
    if (options.accy_alloc_check) |alloc_check| module.addImport("accy_alloc_check", alloc_check);
    if (options.publication_source) |source| module.addImport("accy_publication_test_source", source);
    return module;
}

const test_root = "src/test.zig";

fn traceImports(
    accy_mod: *std.Build.Module,
    choir_mod: *std.Build.Module,
) [11]std.Build.Module.Import {
    return .{
        .{ .name = "accy", .module = accy_mod },
        .{ .name = "accy_plan", .module = accy_mod.import_table.get("accy_plan").? },
        .{ .name = "accy_validation_gating", .module = accy_mod.import_table.get("accy_validation_gating").? },
        .{ .name = "alloc_phase", .module = accy_mod.import_table.get("alloc_phase").? },
        .{ .name = "choir", .module = choir_mod },
        .{ .name = "choir_load", .module = choir_mod.import_table.get("choir_load").? },
        .{ .name = "gpu", .module = accy_mod.import_table.get("gpu").? },
        .{ .name = "gpu_abi", .module = accy_mod.import_table.get("gpu_abi").? },
        .{ .name = "gpu_cpu", .module = accy_mod.import_table.get("gpu_cpu").? },
        .{ .name = "philox", .module = accy_mod.import_table.get("philox").? },
        .{ .name = "tldr_image", .module = accy_mod.import_table.get("tldr_image").? },
    };
}

fn wireGpuModules(
    gpu_mod: *std.Build.Module,
    gpu_cpu_mod: *std.Build.Module,
    choir_mod: *std.Build.Module,
    choir_tldr_image: *std.Build.Module,
) void {
    const gpu_abi_mod = choir_mod.import_table.get("gpu_abi") orelse
        @panic("choir module is missing gpu_abi");
    const choir_load_mod = choir_mod.import_table.get("choir_load") orelse
        @panic("choir module is missing choir_load");
    gpu_mod.addImport("gpu_abi", gpu_abi_mod);
    if (gpu_mod.import_table.get("gpu_core")) |gpu_core_mod| {
        gpu_core_mod.addImport("gpu_abi", gpu_abi_mod);
        gpu_cpu_mod.addImport("gpu_core", gpu_core_mod);
    }
    gpu_cpu_mod.addImport("gpu_abi", gpu_abi_mod);
    gpu_cpu_mod.addImport("choir_load", choir_load_mod);
    if (gpu_cpu_mod.import_table.get("tldr")) |tldr_mod| {
        tldr_mod.addImport("tldr_image", choir_tldr_image);
        if (choir_tldr_image.import_table.get("elf")) |elf_mod| tldr_mod.addImport("elf", elf_mod);
        if (choir_tldr_image.import_table.get("macho")) |macho_mod| tldr_mod.addImport("macho", macho_mod);
        if (choir_tldr_image.import_table.get("pe")) |pe_mod| tldr_mod.addImport("pe", pe_mod);
        if (choir_tldr_image.import_table.get("alloc_phase")) |phase_mod| tldr_mod.addImport("alloc_phase", phase_mod);
    }
}

fn addWasmCheck(
    b: *std.Build,
    optimize: std.builtin.OptimizeMode,
    dependency_options: dependency_owner.DependencyOptions,
) *std.Build.Step {
    const wasm_target = b.resolveTargetQuery(.{
        .cpu_arch = .wasm32,
        .os_tag = .freestanding,
    });
    const wasm_policy = build_api.ModuleOptions{
        .target = wasm_target,
        .optimize = optimize,
    };
    const wasm_build_options = b.addOptions();
    wasm_build_options.addOption(bool, "gpu_tests", false);
    wasm_build_options.addOption(bool, "vulkan_tests", false);
    wasm_build_options.addOption(bool, "metal_tests", false);
    const wasm_build_options_mod = wasm_build_options.createModule();

    const wasm_choir = choirDependency(b, wasm_target, optimize, false).module("choir");
    const wasm_tldr_image = wasm_choir.import_table.get("tldr_image") orelse
        @panic("choir module is missing tldr_image");
    var wasm_dep_options = dependency_options;
    wasm_dep_options.gpu_tests = false;
    wasm_dep_options.vulkan_tests = false;
    wasm_dep_options.metal_tests = false;
    wasm_dep_options.observe_allocations = false;
    wasm_dep_options.with_broker = false;
    const wasm_gpu = gpuDependency(b, wasm_target, optimize, wasm_dep_options).module("gpu_host");
    const wasm_gpu_cpu = b.dependency("gpu_cpu", .{
        .target = wasm_target,
        .optimize = optimize,
    }).module("gpu_cpu");
    wireGpuModules(wasm_gpu, wasm_gpu_cpu, wasm_choir, wasm_tldr_image);

    const wasm_pretty = wasm_choir.import_table.get("pretty") orelse
        b.dependency("pretty_core", .{
            .target = wasm_target,
            .optimize = optimize,
        }).module("pretty");
    const wasm_gating = b.createModule(wasm_policy.createOptions(b, "src/validation/gating.zig", &.{
        .{ .name = "build_options", .module = wasm_build_options_mod },
        .{ .name = "gpu_gating", .module = wasm_gpu.import_table.get("gpu_gating").? },
    }));
    const wasm_discovery = b.createModule(wasm_policy.createOptions(b, "src/fixture/discovery.zig", &.{}));
    const wasm_philox = b.dependency("philox", .{ .target = wasm_target, .optimize = optimize }).module("philox");
    const wasm_arena = wasm_choir.import_table.get("alloc_arena").?;
    const wasm_fixed = wasm_choir.import_table.get("alloc_fixed").?;
    const wasm_alloc_phase = wasm_choir.import_table.get("alloc_phase").?;
    const wasm_choir_load = wasm_choir.import_table.get("choir_load").?;
    const wasm_gpu_abi = wasm_choir.import_table.get("gpu_abi").?;
    const wasm_axis = b.createModule(wasm_policy.createOptions(b, "src/axis/root.zig", &.{}));
    const wasm_plan = b.createModule(wasm_policy.createOptions(b, "src/plan/root.zig", &.{}));
    const wasm_kernel_model = b.createModule(wasm_policy.createOptions(b, "src/kernel/model/root.zig", &.{
        .{ .name = "alloc_phase", .module = wasm_alloc_phase },
        .{ .name = "choir", .module = wasm_choir },
        .{ .name = "gpu", .module = wasm_gpu },
        .{ .name = "gpu_abi", .module = wasm_gpu_abi },
    }));
    const wasm_accy_choir = b.createModule(wasm_policy.createOptions(b, "src/choir/root.zig", &.{
        .{ .name = "accy_axis", .module = wasm_axis },
        .{ .name = "accy_kernel_model", .module = wasm_kernel_model },
        .{ .name = "alloc_arena", .module = wasm_arena },
        .{ .name = "alloc_fixed", .module = wasm_fixed },
        .{ .name = "choir", .module = wasm_choir },
        .{ .name = "choir_load", .module = wasm_choir_load },
        .{ .name = "gpu", .module = wasm_gpu },
        .{ .name = "gpu_abi", .module = wasm_gpu_abi },
        .{ .name = "philox", .module = wasm_philox },
    }));
    const wasm_accy = addAccyModule(b, .{
        .module_options = wasm_policy,
        .build_options = wasm_build_options_mod,
        .gating = wasm_gating,
        .choir = wasm_choir,
        .philox = wasm_philox,
        .gpu = wasm_gpu,
        .gpu_cpu = wasm_gpu_cpu,
        .pretty = wasm_pretty,
        .tldr_image = wasm_tldr_image,
        .alloc_limit = alloc_build.dependency(b, wasm_target, optimize, wasm_dep_options.alloc).module("alloc_limit"),
        .discovery = wasm_discovery,
        .accy_axis = wasm_axis,
        .accy_plan = wasm_plan,
        .accy_kernel_model = wasm_kernel_model,
        .accy_choir = wasm_accy_choir,
    });
    const wasm_accy_trace = b.createModule(
        wasm_policy.createOptions(b, "src/front/root.zig", &traceImports(wasm_accy, wasm_choir)),
    );
    const wasm_check_mod = b.createModule(wasm_policy.createOptions(b, "src/wasm_check.zig", &.{
        .{ .name = "accy", .module = wasm_accy },
        .{ .name = "accy_plan", .module = wasm_plan },
        .{ .name = "accy_trace", .module = wasm_accy_trace },
        .{ .name = "accy_validation_gating", .module = wasm_gating },
    }));
    const wasm_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "accy-wasm32",
        .root_module = wasm_check_mod,
    });
    const wasm_step = b.step("wasm-check", "Compile lib/compiler/accy for wasm32-freestanding");
    wasm_step.dependOn(&wasm_lib.step);
    return wasm_step;
}

pub fn build(b: *std.Build) void {
    const targets = build_api.standardTargets(b);
    const target = targets.product;
    const optimize = b.standardOptimizeOption(.{});
    const module_options = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const test_filters = build_api.focusedTestFilters(b);
    const dependency_options = dependency_owner.dependencyOptions(b);
    const native_host = target.result.os.tag == .linux or target.result.os.tag == .macos;

    const accy_build_options = b.addOptions();
    accy_build_options.addOption(bool, "gpu_tests", dependency_options.gpu_tests);
    accy_build_options.addOption(bool, "vulkan_tests", dependency_options.vulkan_tests);
    accy_build_options.addOption(bool, "metal_tests", dependency_options.metal_tests);
    const accy_build_options_mod = accy_build_options.createModule();

    const choir_mod = choirDependency(
        b,
        target,
        optimize,
        dependency_options.observe_allocations,
    ).module("choir");
    const choir_tldr_image = choir_mod.import_table.get("tldr_image") orelse
        @panic("choir module is missing tldr_image");
    const gpu_mod = gpuDependency(b, target, optimize, dependency_options).module("gpu_host");
    const gpu_cpu_mod = b.dependency("gpu_cpu", .{
        .target = target,
        .optimize = optimize,
    }).module("gpu_cpu");
    wireGpuModules(gpu_mod, gpu_cpu_mod, choir_mod, choir_tldr_image);
    const pretty_mod = choir_mod.import_table.get("pretty") orelse
        b.dependency("pretty_core", .{
            .target = target,
            .optimize = optimize,
        }).module("pretty");

    const accy_validation_gating_mod = b.createModule(
        module_options.createOptions(b, "src/validation/gating.zig", &.{
            .{ .name = "build_options", .module = accy_build_options_mod },
            .{ .name = "gpu_gating", .module = gpu_mod.import_table.get("gpu_gating").? },
        }),
    );

    const discovery_mod = b.createModule(module_options.createOptions(
        b,
        "src/fixture/discovery.zig",
        &.{},
    ));
    const philox_mod = b.dependency("philox", .{ .target = target, .optimize = optimize }).module("philox");
    const arena_mod = choir_mod.import_table.get("alloc_arena") orelse
        @panic("choir module is missing alloc_arena");
    const fixed_mod = choir_mod.import_table.get("alloc_fixed") orelse
        @panic("choir module is missing alloc_fixed");
    const alloc_phase_mod = choir_mod.import_table.get("alloc_phase") orelse
        @panic("choir module is missing alloc_phase");
    const choir_load_mod = choir_mod.import_table.get("choir_load") orelse
        @panic("choir module is missing choir_load");
    const gpu_abi_mod = choir_mod.import_table.get("gpu_abi") orelse
        @panic("choir module is missing gpu_abi");
    const accy_axis_mod = b.createModule(module_options.createOptions(
        b,
        "src/axis/root.zig",
        &.{},
    ));
    const accy_plan_mod = b.addModule(
        "accy_plan",
        module_options.createOptions(b, "src/plan/root.zig", &.{}),
    );
    const accy_kernel_model_imports = [_]std.Build.Module.Import{
        .{ .name = "alloc_phase", .module = alloc_phase_mod },
        .{ .name = "choir", .module = choir_mod },
        .{ .name = "gpu", .module = gpu_mod },
        .{ .name = "gpu_abi", .module = gpu_abi_mod },
    };
    const accy_kernel_model_mod = b.createModule(module_options.createOptions(
        b,
        "src/kernel/model/root.zig",
        &accy_kernel_model_imports,
    ));
    const accy_choir_imports = [_]std.Build.Module.Import{
        .{ .name = "accy_axis", .module = accy_axis_mod },
        .{ .name = "accy_kernel_model", .module = accy_kernel_model_mod },
        .{ .name = "alloc_arena", .module = arena_mod },
        .{ .name = "alloc_fixed", .module = fixed_mod },
        .{ .name = "choir", .module = choir_mod },
        .{ .name = "choir_load", .module = choir_load_mod },
        .{ .name = "gpu", .module = gpu_mod },
        .{ .name = "gpu_abi", .module = gpu_abi_mod },
        .{ .name = "philox", .module = philox_mod },
    };
    const accy_choir_mod = b.createModule(module_options.createOptions(
        b,
        "src/choir/root.zig",
        &accy_choir_imports,
    ));

    const accy_options = AccyModuleOptions{
        .module_options = module_options,
        .build_options = accy_build_options_mod,
        .gating = accy_validation_gating_mod,
        .choir = choir_mod,
        .philox = philox_mod,
        .gpu = gpu_mod,
        .gpu_cpu = gpu_cpu_mod,
        .pretty = pretty_mod,
        .tldr_image = choir_tldr_image,
        .alloc_limit = alloc_build.dependency(b, target, optimize, dependency_options.alloc).module("alloc_limit"),
        .discovery = discovery_mod,
        .accy_axis = accy_axis_mod,
        .accy_plan = accy_plan_mod,
        .accy_kernel_model = accy_kernel_model_mod,
        .accy_choir = accy_choir_mod,
    };
    var exposed_options = accy_options;
    exposed_options.expose = "accy";
    const accy_mod = addAccyModule(b, exposed_options);
    const accy_trace_mod = b.addModule(
        "accy_trace",
        module_options.createOptions(b, "src/front/root.zig", &traceImports(accy_mod, choir_mod)),
    );
    const wasm_step = addWasmCheck(b, optimize, dependency_options);
    if (!native_host) return;
    b.dependOnDirectoryContents(b.path(std.fs.path.dirname(test_root).?));
    b.root.access(b.graph.io, test_root, .{}) catch return;

    const tripwire_mod = b.dependency("tripwire", .{ .target = target, .optimize = optimize }).module("tripwire");
    const accy_alloc_check_mod = b.createModule(module_options.createOptions(
        b,
        "src/fixture/alloc_check.zig",
        &.{.{ .name = "tripwire", .module = tripwire_mod }},
    ));
    var accy_test_options = accy_options;
    accy_test_options.root_source_file = test_root;
    accy_test_options.tripwire = tripwire_mod;
    accy_test_options.accy_alloc_check = accy_alloc_check_mod;
    const accy_test_mod = addAccyModule(b, accy_test_options);
    const accy_axis_test_mod = b.createModule(module_options.createOptions(
        b,
        "src/axis/test.zig",
        &.{.{ .name = "test_discovery", .module = discovery_mod }},
    ));
    const accy_axis_tests = b.addTest(.{
        .root_module = accy_axis_test_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(gating_test_compile, optimize),
    });
    const accy_plan_test_mod = b.createModule(module_options.createOptions(
        b,
        "src/plan/test.zig",
        &.{},
    ));
    const accy_plan_tests = b.addTest(.{
        .root_module = accy_plan_test_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(gating_test_compile, optimize),
    });
    const accy_kernel_model_test_mod = b.createModule(module_options.createOptions(
        b,
        "src/kernel/model/test.zig",
        &accy_kernel_model_imports,
    ));
    accy_kernel_model_test_mod.addImport("accy_alloc_check", accy_alloc_check_mod);
    accy_kernel_model_test_mod.addImport("test_discovery", discovery_mod);
    build_api.registerModule(b, "accy-kernel-model-tests", accy_kernel_model_test_mod);
    const accy_kernel_model_tests = b.addTest(.{
        .root_module = accy_kernel_model_test_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(ptx_test_compile, optimize),
    });
    const accy_choir_test_mod = b.createModule(module_options.createOptions(
        b,
        "src/choir/test.zig",
        &accy_choir_imports,
    ));
    accy_choir_test_mod.addImport("accy_alloc_check", accy_alloc_check_mod);
    accy_choir_test_mod.addImport("test_discovery", discovery_mod);
    accy_choir_test_mod.addImport("tripwire", tripwire_mod);
    const accy_choir_tests = b.addTest(.{
        .root_module = accy_choir_test_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(unit_test_compile, optimize),
    });
    var publication_source_options = accy_test_options;
    publication_source_options.root_source_file = "src/publication_source.zig";
    const publication_source_mod = addAccyModule(b, publication_source_options);
    var publication_test_options = accy_test_options;
    publication_test_options.root_source_file = "src/publication_test.zig";
    publication_test_options.publication_source = publication_source_mod;
    const publication_test_mod = addAccyModule(b, publication_test_options);
    build_api.registerModule(b, "accy-publication-tests", publication_test_mod);
    const publication_tests = b.addTest(.{
        .root_module = publication_test_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(unit_test_compile, optimize),
    });
    build_api.registerModule(b, "accy-tests", accy_test_mod);
    const accy_tests = b.addTest(.{
        .root_module = accy_test_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(unit_test_compile, optimize),
    });
    const accy_trace_test_mod = b.createModule(
        module_options.createOptions(b, "src/front/test.zig", &traceImports(accy_mod, choir_mod)),
    );
    accy_trace_test_mod.addImport("test_discovery", accy_mod.import_table.get("test_discovery").?);
    accy_trace_test_mod.addImport("tripwire", tripwire_mod);
    build_api.registerModule(b, "accy-trace-tests", accy_trace_test_mod);
    const accy_trace_tests = b.addTest(.{
        .root_module = accy_trace_test_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(unit_test_compile, optimize),
    });
    const accy_validation_gating_tests = b.addTest(.{
        .root_module = accy_validation_gating_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(gating_test_compile, optimize),
    });

    const accy_validation_ptx_mod = b.createModule(
        module_options.createOptions(b, "src/validation/ptx/root.zig", &.{
            .{ .name = "accy", .module = accy_mod },
            .{ .name = "accy_trace", .module = accy_trace_mod },
            .{ .name = "gpu_abi", .module = choir_mod.import_table.get("gpu_abi").? },
            .{ .name = "gpu", .module = gpu_mod },
            .{ .name = "pretty", .module = pretty_mod },
        }),
    );
    const accy_validation_ptx_test_mod = b.createModule(
        module_options.createOptions(b, "src/validation/ptx/test.zig", &.{
            .{ .name = "accy", .module = accy_mod },
            .{ .name = "accy_trace", .module = accy_trace_mod },
            .{ .name = "gpu_abi", .module = choir_mod.import_table.get("gpu_abi").? },
            .{ .name = "gpu", .module = gpu_mod },
            .{ .name = "pretty", .module = pretty_mod },
        }),
    );
    const accy_validation_ptx_tests = b.addTest(.{
        .root_module = accy_validation_ptx_test_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(ptx_test_compile, optimize),
    });

    const accy_integration_tests_mod = b.addModule(
        "accy-integration-tests",
        module_options.createOptions(b, "src/validation/test.zig", &.{
            .{ .name = "test_discovery", .module = accy_mod.import_table.get("test_discovery").? },
            .{ .name = "accy", .module = accy_mod },
            .{ .name = "gpu", .module = gpu_mod },
            .{ .name = "gpu_cpu", .module = gpu_cpu_mod },
            .{ .name = "accy_validation_gating", .module = accy_validation_gating_mod },
            .{ .name = "accy_validation_ptx", .module = accy_validation_ptx_mod },
            .{ .name = "build_options", .module = accy_build_options_mod },
            .{ .name = "pretty", .module = pretty_mod },
            .{ .name = "choir", .module = choir_mod },
            .{ .name = "choir_load", .module = choir_mod.import_table.get("choir_load").? },
            .{ .name = "gpu_abi", .module = choir_mod.import_table.get("gpu_abi").? },
        }),
    );
    if (gpu_cpu_mod.import_table.get("tldr")) |tldr_mod| accy_integration_tests_mod.addImport("tldr", tldr_mod);
    const accy_integration_tests = b.addTest(.{
        .root_module = accy_integration_tests_mod,
        .filters = test_filters,
        .max_rss = testCompileRss(integration_test_compile, optimize),
    });

    const device_qualification = b.step("device-qualification-compile", "Prepare device qualification without executing a device test");
    device_qualification.dependOn(&b.addInstallArtifact(accy_tests, .{
        .dest_sub_path = "accy-device-partial-test",
    }).step);
    device_qualification.dependOn(&b.addInstallArtifact(accy_trace_tests, .{
        .dest_sub_path = "accy-trace-device-partial-test",
    }).step);
    const unit_run = b.addRunArtifact(accy_tests);
    const unit_step = b.step("test-unit", "Run accy unit and publication tests");
    unit_step.dependOn(&b.addRunArtifact(accy_axis_tests).step);
    unit_step.dependOn(&b.addRunArtifact(accy_plan_tests).step);
    unit_step.dependOn(&b.addRunArtifact(accy_kernel_model_tests).step);
    unit_step.dependOn(&b.addRunArtifact(accy_choir_tests).step);
    unit_step.dependOn(&unit_run.step);
    unit_step.dependOn(&b.addRunArtifact(publication_tests).step);
    b.step("test-plan", "Run freestanding accy_plan tests").dependOn(
        &b.addRunArtifact(accy_plan_tests).step,
    );
    b.step("test-trace", "Run accy_trace's tests, compiling only their root").dependOn(
        &b.addRunArtifact(accy_trace_tests).step,
    );
    const test_step = b.step("test", "Run accy unit and integration tests");
    for ([_]*std.Build.Step.Compile{
        accy_axis_tests,
        accy_plan_tests,
        accy_kernel_model_tests,
        accy_choir_tests,
        accy_tests,
        publication_tests,
        accy_trace_tests,
        accy_validation_gating_tests,
        accy_validation_ptx_tests,
        accy_integration_tests,
    }) |artifact| {
        test_step.dependOn(&b.addRunArtifact(artifact).step);
    }
    if (test_filters.len == 0) {
        test_step.dependOn(wasm_step);
    }
    const operational_no_libc_step = build_api.addNoLibcNeededCheck(b, .{
        .target = target,
        .step_name = "no-libc-needed",
        .description = "Check the Accy native test witness does not require libc",
        .label = "accy-no-libc-needed",
        .artifacts = &.{accy_tests},
        .strict_undefined = .all,
    });
    const test_no_libc_validation_step = build_api.addNoLibcNeededCheck(b, .{
        .target = target,
        .step_name = "test-no-libc-validate",
        .description = "Validate the remaining Accy native test artifacts do not require libc",
        .label = "accy-test-no-libc-validate",
        .artifacts = &.{
            accy_axis_tests,
            accy_plan_tests,
            accy_kernel_model_tests,
            accy_choir_tests,
            publication_tests,
            accy_trace_tests,
            accy_validation_gating_tests,
            accy_validation_ptx_tests,
            accy_integration_tests,
        },
        .strict_undefined = .all,
    });
    if (operational_no_libc_step) |operational_check| {
        const validate_step = b.step(
            "no-libc-validate",
            "Validate Accy native tests do not require libc",
        );
        validate_step.dependOn(operational_check);
        if (test_no_libc_validation_step) |test_check| {
            validate_step.dependOn(test_check);
        }
        test_step.dependOn(validate_step);
    }
    claimTestMemory(b);
}

fn claimTestMemory(b: *std.Build) void {
    const policy = build_api.TestResourcePolicy.init(
        b,
        .auto,
        build_api.defaultTestResourceSlots(b),
        build_api.defaultChildBuildJobs(),
    );
    build_api.applyTestGraphResourcePolicy(policy, b);
}

const TestCompileClaim = std.enums.EnumArray(std.builtin.OptimizeMode, u64);

fn testCompileRss(claim: TestCompileClaim, optimize: std.builtin.OptimizeMode) u64 {
    return claim.get(optimize) * 1024 * 1024;
}

const unit_test_compile: TestCompileClaim = .init(.{
    .debug = 1792,
    .safe = 7168,
    .fast = 7168,
    .small = 1920,
});
const gating_test_compile: TestCompileClaim = .init(.{
    .debug = 256,
    .safe = 512,
    .fast = 512,
    .small = 256,
});
const ptx_test_compile: TestCompileClaim = .init(.{
    .debug = 640,
    .safe = 1664,
    .fast = 1792,
    .small = 768,
});
const integration_test_compile: TestCompileClaim = .init(.{
    .debug = 896,
    .safe = 5760,
    .fast = 6400,
    .small = 1152,
});

fn gpuDependency(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    options: dependency_owner.DependencyOptions,
) *std.Build.Dependency {
    return gpu_build.dependency(b, target, optimize, .{
        .gpu_tests = options.gpu_tests,
        .vulkan_tests = options.vulkan_tests,
        .metal_tests = options.metal_tests,
        .with_broker = options.with_broker,
    });
}

fn choirDependency(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
    observe_allocations: bool,
) *std.Build.Dependency {
    if (!observe_allocations) {
        return b.dependency("choir", .{
            .target = target,
            .optimize = optimize,
        });
    }
    return b.dependency("choir", .{
        .target = target,
        .optimize = optimize,
        .@"observe-allocations" = true,
    });
}
