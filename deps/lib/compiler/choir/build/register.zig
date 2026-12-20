const std = @import("std");
const build_api = @import("build_api");
const module = @import("module.zig");
const public = @import("public.zig");
const runtime = @import("runtime.zig");
const tests = @import("tests.zig");

pub fn build(b: *std.Build) void {
    const graph = public.add(b);
    const configuration = graph.configuration;
    const wasm_step = tests.addWasmCheck(b, graph.policy.optimize);
    const profiling_policy = build_api.ModuleOptions{
        .target = configuration.target,
        .optimize = .fast,
    };
    const profiling_inputs = runtime.resolveRequested(
        b,
        runtime.profilingConfiguration(configuration, profiling_policy),
    );
    const suites = module.createTestSuites(b, graph.policy, graph.inputs);
    var native_execution_policy = graph.policy;
    native_execution_policy.strip = true;
    const native_execution_tests =
        module.createBackendsTestModule(b, native_execution_policy, graph.inputs);
    _ = tests.addUnit(b, configuration, suites, native_execution_tests, wasm_step);
    tests.addEmulatedAarch64(b, configuration, suites.backends);
    tests.addEmulatedRiscv64(b, configuration, suites.backends);
    tests.addRewriteObservations(b, graph.policy, suites.passes);
    tests.addStageValidation(b, profiling_policy, profiling_inputs);
    tests.addStageSpirv(b, graph.policy, graph.inputs);
    tests.addStageMsl(b, graph.policy, graph.inputs);
    tests.addStageCpu(b, graph.policy, graph.inputs);
}
