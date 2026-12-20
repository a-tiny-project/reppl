const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");
const module = @import("module.zig");

pub const Main = struct {
    requested: *std.Build.Step.Run,
    fast: *std.Build.Step.Run,
};

pub fn createMain(
    b: *std.Build,
    requested_policy: build_api.ModuleOptions,
    fast_policy: build_api.ModuleOptions,
    configuration: deps.Configuration,
    requested_dependencies: deps.Requested,
    fast_dependencies: deps.Requested,
) Main {
    const requested_module = module.createTestModule(
        b,
        requested_policy,
        requested_dependencies,
    );
    const requested_tests = b.addTest(.{
        .root_module = requested_module,
        .filters = configuration.test_filters,
    });
    const fast_module = module.createTestModule(
        b,
        fast_policy,
        fast_dependencies,
    );
    const fast_tests = b.addTest(.{
        .root_module = fast_module,
        .filters = configuration.test_filters,
    });
    return .{
        .requested = b.addRunArtifact(requested_tests),
        .fast = b.addRunArtifact(fast_tests),
    };
}

pub fn addWasmCheck(
    b: *std.Build,
    configuration: deps.Configuration,
) *std.Build.Step {
    const wasm_target = b.resolveTargetQuery(.{
        .cpu_arch = .wasm32,
        .os_tag = .freestanding,
    });
    const wasm_options = build_api.ModuleOptions{
        .target = wasm_target,
        .optimize = configuration.optimize,
    };
    const wasm_deps = deps.resolveRole(
        b,
        wasm_target,
        configuration.optimize,
        configuration.observe_allocations,
    );
    const wasm_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "pluck-wasm32",
        .root_module = module.createWasmCheck(b, wasm_options, wasm_deps),
    });
    const wasm_step = b.step("wasm-check", "Compile lib/research/pluck for wasm32-freestanding");
    wasm_step.dependOn(&wasm_lib.step);
    return wasm_step;
}

pub fn add(
    b: *std.Build,
    requested_policy: build_api.ModuleOptions,
    fast_policy: build_api.ModuleOptions,
    configuration: deps.Configuration,
    main: Main,
    examples_step: *std.Build.Step,
    wasm_step: *std.Build.Step,
) void {
    const bif_module = module.createBifTestModule(b, requested_policy);
    const bif_tests = b.addTest(.{
        .root_module = bif_module,
        .filters = configuration.test_filters,
    });
    const run_bif_tests = b.addRunArtifact(bif_tests);

    const fast_bif_module = module.createBifTestModule(b, fast_policy);
    const fast_bif_tests = b.addTest(.{
        .root_module = fast_bif_module,
        .filters = configuration.test_filters,
    });
    const run_fast_bif_tests = b.addRunArtifact(fast_bif_tests);

    const test_step = b.step("test", "Run unit tests (main + BIF)");
    test_step.dependOn(&main.requested.step);
    test_step.dependOn(&run_bif_tests.step);
    if (configuration.test_filters.len == 0) {
        test_step.dependOn(examples_step);
        test_step.dependOn(wasm_step);
    }

    const fast_step = b.step("test-fast", "Run fast unit tests (ReleaseFast, main + BIF)");
    fast_step.dependOn(&main.fast.step);
    fast_step.dependOn(&run_fast_bif_tests.step);

    const all_step = b.step("test-all", "Run all tests");
    all_step.dependOn(&main.requested.step);
    all_step.dependOn(&run_bif_tests.step);
    if (configuration.test_filters.len == 0) {
        all_step.dependOn(examples_step);
        all_step.dependOn(wasm_step);
    }
}
