const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");

pub fn createMainModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Module {
    return createPluckModule(b, options, "src/main.zig", dependencies);
}

pub fn createRootModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Module {
    return createPluckModule(b, options, "src/root.zig", dependencies);
}

pub fn createTestModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Module {
    return createPluckModule(b, options, "src/test.zig", dependencies);
}

pub fn createBifCliModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Module {
    return createCliModule(b, options, "src/bif/cli.zig", dependencies);
}

pub fn createBifInferModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Module {
    return createCliModule(b, options, "src/bif/infer.zig", dependencies);
}

pub fn createBifTestModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    return b.createModule(options.createOptions(b, "src/bif/test.zig", &.{}));
}

pub fn createWasmCheck(
    b: *std.Build,
    options: build_api.ModuleOptions,
    dependencies: deps.Requested,
) *std.Build.Module {
    const pluck = b.createModule(options.createOptions(b, "src/root.zig", &.{
        .{ .name = "alloc_arena", .module = dependencies.alloc_arena },
        .{ .name = "pretty", .module = dependencies.pretty },
        .{ .name = "build_options", .module = dependencies.build_options },
    }));
    return b.createModule(options.createOptions(b, "src/wasm_check.zig", &.{
        .{ .name = "pluck", .module = pluck },
    }));
}

fn createPluckModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    source_path: []const u8,
    dependencies: deps.Requested,
) *std.Build.Module {
    return b.createModule(options.createOptions(b, source_path, &.{
        .{ .name = "alloc_arena", .module = dependencies.alloc_arena },
        .{ .name = "pretty", .module = dependencies.pretty },
        .{ .name = "pretty_usage", .module = dependencies.pretty_usage },
        .{ .name = "build_options", .module = dependencies.build_options },
    }));
}

fn createCliModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    source_path: []const u8,
    dependencies: deps.Requested,
) *std.Build.Module {
    return b.createModule(options.createOptions(b, source_path, &.{
        .{ .name = "alloc_arena", .module = dependencies.alloc_arena },
        .{ .name = "pretty", .module = dependencies.pretty },
        .{ .name = "pretty_usage", .module = dependencies.pretty_usage },
    }));
}
