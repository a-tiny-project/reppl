const std = @import("std");
const build_api = @import("build_api");
const executable = @import("executable.zig");
const deps = @import("deps.zig");
const examples = @import("examples.zig");
const product = @import("product.zig");
const tests = @import("tests.zig");
const package_tools = @import("tools.zig");

pub fn build(b: *std.Build) void {
    const configuration = deps.configure(b);
    const requested_policy = build_api.ModuleOptions{
        .target = configuration.target,
        .optimize = configuration.optimize,
    };
    const fast_policy = build_api.ModuleOptions{
        .target = configuration.target,
        .optimize = .fast,
    };
    const dependencies = deps.resolveRequested(b, configuration);
    const fast_dependencies = deps.resolveFast(b, configuration);
    _ = product.add(b, requested_policy, dependencies);
    const main_tests = tests.createMain(
        b,
        requested_policy,
        fast_policy,
        configuration,
        dependencies,
        fast_dependencies,
    );
    const product_executable = executable.add(b, requested_policy, dependencies);
    const examples_step = examples.add(b, product_executable);
    const wasm_step = tests.addWasmCheck(b, configuration);
    package_tools.add(b, requested_policy, dependencies);
    tests.add(
        b,
        requested_policy,
        fast_policy,
        configuration,
        main_tests,
        examples_step,
        wasm_step,
    );
}
