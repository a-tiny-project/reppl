const std = @import("std");
const build_api = @import("build_api");

fn imports(b: *std.Build, options: build_api.ModuleOptions) [1]std.Build.Module.Import {
    const gpu_abi = b.dependency("gpu_abi", .{
        .target = options.target,
        .optimize = options.optimize,
    }).module("gpu_abi");
    return .{.{ .name = "gpu_abi", .module = gpu_abi }};
}

pub fn registered(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    return b.addModule("isa", options.createOptions(b, "src/root.zig", &imports(b, options)));
}

pub fn tests(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    const mod = b.createModule(options.createOptions(b, "src/test.zig", &imports(b, options)));
    mod.addAnonymousImport("fixture_context_amd64", .{
        .root_source_file = b.path("src/asm/fixture/context_amd64.S"),
    });
    mod.addAnonymousImport("fixture_context_arm64", .{
        .root_source_file = b.path("src/asm/fixture/context_arm64.S"),
    });
    mod.addAnonymousImport("fixture_memcpy", .{
        .root_source_file = b.path("src/asm/fixture/memcpy.S"),
    });
    mod.addAnonymousImport("fixture_memset", .{
        .root_source_file = b.path("src/asm/fixture/memset.S"),
    });
    return mod;
}
