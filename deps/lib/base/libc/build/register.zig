const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");
const module = @import("module.zig");
const tests = @import("tests.zig");

pub fn build(b: *std.Build) void {
    const policy = build_api.ModuleOptions{
        .target = build_api.standardTargets(b).product,
        .optimize = b.standardOptimizeOption(.{}),
    };
    const filters = build_api.focusedTestFilters(b);
    const requested = deps.resolveRequested(b, policy);
    const inputs: module.Inputs = .{ .sys = requested.sys };

    const libc_mod = module.createModule(b, policy, inputs);
    const abi_mod = module.createAbiModule(b, policy, inputs);
    const core_mod = module.createCoreModule(b, policy);
    const core_abi_mod = module.createCoreAbiModule(b, policy);
    const prim_mod = module.createPrimitivesModule(b, policy);
    const fenv_mod = module.createFenvModule(b, policy);
    const libm_core_mod = module.createLibmCoreModule(b, policy);
    const crt_mod = module.createCrtModule(b, policy);
    const headers_mod = module.headers(b, policy);

    build_api.registerModule(b, "libc", libc_mod);
    build_api.registerModule(b, "libc_abi", abi_mod);
    build_api.registerModule(b, "libc_core", core_mod);
    build_api.registerModule(b, "libc_core_abi", core_abi_mod);
    build_api.registerModule(b, "libc_primitives", prim_mod);
    build_api.registerModule(b, "libc_fenv", fenv_mod);
    build_api.registerModule(b, "libm_core", libm_core_mod);
    build_api.registerModule(b, "libc_crt", crt_mod);
    build_api.registerModule(b, "libc_headers", headers_mod);

    const static_lib = module.addStaticLibrary(b, policy, inputs);
    b.installArtifact(static_lib);

    const core_lib = module.addCoreStaticLibrary(b, policy);
    const install_core = b.addInstallArtifact(core_lib, .{});
    b.step("core", "Compile the freestanding libc_core static library").dependOn(&install_core.step);

    const crt_obj = module.addCrtObject(b, policy);
    b.addNamedLazyPath("crt1", crt_obj.getEmittedBin());
    const install_crt = b.addInstallFile(crt_obj.getEmittedBin(), "lib/crt1.o");
    b.step("crt", "Compile the standalone C _start entry object").dependOn(&install_crt.step);

    const libc_obj = module.addObject(b, policy, inputs);
    const install_obj = b.addInstallFile(libc_obj.getEmittedBin(), "lib/libc.o");
    b.step("object", "Compile the standalone libc static object").dependOn(&install_obj.step);

    tests.add(b, policy, inputs, filters);
}
