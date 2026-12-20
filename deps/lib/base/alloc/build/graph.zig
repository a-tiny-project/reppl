const std = @import("std");
const build_api = @import("build_api");
const configuration = @import("configuration.zig");
const model = @import("model.zig");
const module = @import("module.zig");
const sys_build = @import("sys");

pub const Resolved = struct {
    alloc: *std.Build.Module,
    alloc_phase: *std.Build.Module,
    locked: *std.Build.Module,
    tests: *std.Build.Module,
    locked_tests: *std.Build.Module,
    limit_tests: *std.Build.Module,
    wasm_tests: *std.Build.Module,
};

pub fn resolve(b: *std.Build, config: configuration.Configuration) Resolved {
    const alloc_phase_dependency = b.dependency("alloc_phase", .{
        .target = config.policy.target,
        .optimize = config.policy.optimize,
    });
    const alloc_phase = alloc_phase_dependency.module("alloc_phase");
    build_api.registerModule(b, "alloc_phase", alloc_phase);

    const build_options = b.addOptions();
    build_options.addOption([]const u8, "test_allocator_mode", config.dependency.test_allocator_mode);
    build_options.addOption([]const u8, "allocator_diagnostics", config.dependency.allocator_diagnostics);
    build_options.addOption([]const u8, "allocator_phase", config.dependency.allocator_phase);

    const sys_dependency = b.dependency("sys", .{
        .target = config.policy.target,
        .optimize = config.policy.optimize,
    });
    const limit_sys = sys_build.module(sys_dependency, config.policy.target.result);
    const limit = b.createModule(config.policy.createOptions(
        b,
        "src/limit/root.zig",
        &.{.{ .name = "sys", .module = limit_sys }},
    ));
    build_api.registerModule(b, "alloc_limit", limit);
    const locked = module.createLockedModule(
        b,
        config.policy,
        limit_sys,
    );
    build_api.registerModule(b, "alloc_locked", locked);

    const deadalloc_dependency = b.dependency("deadalloc", .{
        .target = config.policy.target,
        .optimize = config.policy.optimize,
    });
    const gpalloc_dependency = b.dependency("gpalloc", .{
        .target = config.policy.target,
        .optimize = config.policy.optimize,
    });
    const sys = sys_build.module(sys_dependency, config.policy.target.result);
    const deadalloc = deadalloc_dependency.module("deadalloc");
    const gpalloc = gpalloc_dependency.module("gpalloc");
    build_api.requireImport(deadalloc, "sys", sys);
    build_api.requireImport(gpalloc, "sys", sys);
    const wasm_mod = b.createModule(config.policy.createOptions(
        b,
        "src/wasm_allocator.zig",
        &.{},
    ));
    build_api.registerModule(b, "alloc_wasm", wasm_mod);
    const inputs = model.Inputs{
        .alloc_locked = locked,
        .alloc_limit = limit,
        .alloc_wasm = wasm_mod,
        .alloc_phase = alloc_phase,
        .build_options = build_options.createModule(),
        .deadalloc = deadalloc,
        .gpalloc = gpalloc,
        .sys = sys,
    };
    const alloc = module.createModule(b, config.policy, inputs);
    build_api.registerModule(b, "alloc", alloc);
    return .{
        .alloc = alloc,
        .alloc_phase = alloc_phase,
        .locked = locked,
        .tests = module.createTestModule(b, config.policy, inputs),
        .locked_tests = b.createModule(config.policy.createOptions(
            b,
            "src/locked/allocator.zig",
            &.{.{ .name = "sys", .module = limit_sys }},
        )),
        .limit_tests = b.createModule(config.policy.createOptions(
            b,
            "src/limit/test.zig",
            &.{.{ .name = "alloc_limit", .module = limit }},
        )),
        .wasm_tests = wasm_mod,
    };
}
