const std = @import("std");
const build_api = @import("build_api");
const module = @import("module.zig");
const product = @import("product.zig");
const runtime = @import("runtime.zig");
const tests = @import("tests.zig");

pub const Graph = struct {
    configuration: runtime.Configuration,
    policy: build_api.ModuleOptions,
    inputs: module.Inputs,
    choir: *std.Build.Module,
};

pub fn add(b: *std.Build) Graph {
    const configuration = runtime.configure(b);
    const policy = build_api.ModuleOptions{
        .target = configuration.target,
        .optimize = configuration.optimize,
    };
    const inputs = runtime.resolveRequested(b, configuration);
    return .{
        .configuration = configuration,
        .policy = policy,
        .inputs = inputs,
        .choir = product.add(b, policy, inputs),
    };
}

pub fn build(b: *std.Build) void {
    const graph = add(b);
    const wasm_step = tests.addWasmCheck(b, graph.policy.optimize);
    b.dependOnDirectoryContents(b.path(std.fs.path.dirname(module.test_root).?));
    b.root.access(b.graph.io, module.test_root, .{}) catch return;
    const step = b.step("test", "Run Choir unit tests");
    const suites = module.createTestSuites(b, graph.policy, graph.inputs);
    const wasm_qualification = graph.configuration.wasm_node_path.len != 0;
    for (suites.all()) |entry| {
        const is_backends = std.mem.eql(u8, entry.name, "backends");
        if (wasm_qualification and !is_backends) continue;
        const unit = b.addTest(.{
            .name = b.fmt("choir-{s}-test", .{entry.name}),
            .root_module = entry.module,
            .filters = graph.configuration.test_filters,
            .test_runner = if (is_backends and wasm_qualification) .{
                .path = b.path("build/qualification.zig"),
                .mode = .simple,
            } else null,
        });
        unit.step.max_rss = if (graph.policy.optimize == .debug) 3 * 1024 * 1024 * 1024 else 8 * 1024 * 1024 * 1024;
        const run = b.addRunArtifact(unit);
        step.dependOn(&run.step);
    }
    if (!wasm_qualification) {
        step.dependOn(wasm_step);
    }
}
