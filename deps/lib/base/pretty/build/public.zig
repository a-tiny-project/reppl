const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");
const product = @import("product.zig");

pub const Graph = struct {
    configuration: deps.Configuration,
    options: build_api.ModuleOptions,
    dependencies: deps.Runtime,
    pretty: product.Product,
};

pub fn add(b: *std.Build) Graph {
    const configuration = deps.configure(b);
    const module_options = build_api.ModuleOptions{
        .target = configuration.target,
        .optimize = configuration.optimize,
    };
    const dependencies = deps.resolve(b, configuration);
    const pretty = product.addProduct(b, module_options, .{
        .pretty_core = dependencies.pretty_core,
        .sys = dependencies.sys,
    });
    return .{
        .configuration = configuration,
        .options = module_options,
        .dependencies = dependencies,
        .pretty = pretty,
    };
}

pub fn build(b: *std.Build) void {
    addTests(b, add(b));
}

fn addTests(b: *std.Build, graph: Graph) void {
    const core = b.dependency("pretty_core", .{
        .target = graph.configuration.target,
        .optimize = graph.configuration.optimize,
    });
    const core_tests = core.builder.top_level_steps.get("test") orelse
        @panic("pretty_core declares no test step");
    const usage_tests = b.addTest(.{
        .root_module = b.createModule(graph.options.createOptions(
            b,
            "src/test.zig",
            &.{
                .{ .name = "pretty", .module = graph.pretty.pretty },
                .{ .name = "sys", .module = graph.dependencies.sys },
            },
        )),
        .filters = graph.configuration.test_filters,
    });
    const usage_run = b.addRunArtifact(usage_tests);
    usage_run.color = .disable;
    build_api.environment.unset(usage_run, "COLUMNS");
    const test_step = b.step("test", "Run pretty-printer tests");
    test_step.dependOn(&core_tests.step);
    test_step.dependOn(&usage_run.step);
}
