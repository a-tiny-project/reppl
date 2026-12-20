const std = @import("std");
const build_api = @import("build_api");

pub const Inputs = struct {
    sys: ?*std.Build.Module = null,
};

pub fn headers(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    const paths = b.addOptions();
    paths.addOptionPathDirectory(
        "include_dir",
        build_api.sourcePath(b, options.source_root, "include"),
    );
    return paths.createModule();
}

pub fn createFreestandingPlatformModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    var create_options = options.createOptions(b, "src/platform_freestanding.zig", &.{});
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createHostPlatformModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    sys_mod: *std.Build.Module,
) *std.Build.Module {
    var create_options = options.createOptions(b, "src/platform_host.zig", &.{
        .{ .name = "sys", .module = sys_mod },
    });
    create_options.link_libc = false;
    return b.createModule(create_options);
}

fn isHosted(options: build_api.ModuleOptions, inputs: Inputs) bool {
    return options.target.result.os.tag != .freestanding and inputs.sys != null;
}

pub fn createCoreModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    const platform = createFreestandingPlatformModule(b, options);
    var create_options = options.createOptions(b, "src/core.zig", &.{
        .{ .name = "libc_platform", .module = platform },
    });
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createCoreAbiModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    const platform = createFreestandingPlatformModule(b, options);
    var create_options = options.createOptions(b, "src/core_static.zig", &.{
        .{ .name = "libc_platform", .module = platform },
    });
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) *std.Build.Module {
    if (!isHosted(options, inputs)) {
        const platform = createFreestandingPlatformModule(b, options);
        var create_options = options.createOptions(b, "src/root.zig", &.{
            .{ .name = "libc_platform", .module = platform },
        });
        create_options.link_libc = false;
        return b.createModule(create_options);
    }
    const sys_mod = inputs.sys.?;
    const platform = createHostPlatformModule(b, options, sys_mod);
    var create_options = options.createOptions(b, "src/root.zig", &.{
        .{ .name = "libc_platform", .module = platform },
        .{ .name = "sys", .module = sys_mod },
    });
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createAbiModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) *std.Build.Module {
    if (!isHosted(options, inputs)) {
        return createCoreAbiModule(b, options);
    }
    const sys_mod = inputs.sys.?;
    const platform = createHostPlatformModule(b, options, sys_mod);
    var create_options = options.createOptions(b, "src/static.zig", &.{
        .{ .name = "libc_platform", .module = platform },
        .{ .name = "sys", .module = sys_mod },
    });
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createCrtModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    const crt_opts = b.addOptions();
    const arch = options.target.result.cpu.arch;
    crt_opts.addOption(bool, "is_x86_64", arch == .x86_64);
    crt_opts.addOption(bool, "is_aarch64", arch == .aarch64);
    var create_options = options.createOptions(b, "src/crt_start.zig", &.{
        .{ .name = "crt_target", .module = crt_opts.createModule() },
    });
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createTestModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) *std.Build.Module {
    const sys_mod = inputs.sys.?;
    const platform = createHostPlatformModule(b, options, sys_mod);
    var create_options = options.createOptions(b, "src/test.zig", &.{
        .{ .name = "libc_platform", .module = platform },
        .{ .name = "sys", .module = sys_mod },
        .{ .name = "libc_headers", .module = headers(b, options) },
    });
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createCoreTestModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    const platform = createFreestandingPlatformModule(b, options);
    var create_options = options.createOptions(b, "src/core_test.zig", &.{
        .{ .name = "libc_platform", .module = platform },
    });
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createPrimitivesModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    var create_options = options.createOptions(b, "src/primitives.zig", &.{});
    create_options.link_libc = false;
    create_options.no_builtin = true;
    return b.createModule(create_options);
}

pub fn createFenvModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    var create_options = options.createOptions(b, "src/fenv.zig", &.{});
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn createLibmCoreModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Module {
    var create_options = options.createOptions(b, "src/libm_core.zig", &.{});
    create_options.link_libc = false;
    return b.createModule(create_options);
}

pub fn addPrimitivesObject(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Step.Compile {
    return b.addObject(.{
        .name = "libc_primitives",
        .root_module = createPrimitivesModule(b, options),
    });
}

pub fn addCoreObject(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Step.Compile {
    return b.addObject(.{
        .name = "libc_core",
        .root_module = createCoreAbiModule(b, options),
    });
}

pub fn addCoreStaticLibrary(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Step.Compile {
    const root_module = b.createModule(.{
        .target = options.target,
        .optimize = options.optimize,
        .link_libc = false,
    });
    root_module.addObject(addCoreObject(b, options));
    root_module.addObject(addPrimitivesObject(b, options));
    return b.addLibrary(.{
        .linkage = .static,
        .name = "libc_core",
        .root_module = root_module,
    });
}

pub fn addStaticLibrary(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) *std.Build.Step.Compile {
    const root_module = b.createModule(.{
        .target = options.target,
        .optimize = options.optimize,
        .link_libc = false,
    });
    root_module.addObject(addObject(b, options, inputs));
    root_module.addObject(addPrimitivesObject(b, options));
    return b.addLibrary(.{
        .linkage = .static,
        .name = "libc",
        .root_module = root_module,
    });
}

pub fn addObject(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) *std.Build.Step.Compile {
    return b.addObject(.{
        .name = "libc",
        .root_module = createAbiModule(b, options, inputs),
    });
}

pub fn addCrtObject(
    b: *std.Build,
    options: build_api.ModuleOptions,
) *std.Build.Step.Compile {
    return b.addObject(.{
        .name = "crt1",
        .root_module = createCrtModule(b, options),
    });
}
