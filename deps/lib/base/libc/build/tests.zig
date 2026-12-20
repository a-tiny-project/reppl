const std = @import("std");
const build_api = @import("build_api");
const module = @import("module.zig");
const sys_build = @import("sys");

fn addFreestandingConsumerCheck(
    b: *std.Build,
    name: []const u8,
    query: std.Target.Query,
    optimize: std.builtin.OptimizeMode,
) *std.Build.Step {
    const target = b.resolveTargetQuery(query);
    const policy = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const core_mod = module.createCoreModule(b, policy);
    const core_lib = module.addCoreStaticLibrary(b, policy);
    const entry_mod = b.createModule(.{
        .root_source_file = b.path("src/freestanding_entry.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = false,
        .stack_check = false,
        .stack_protector = false,
        .imports = &.{
            .{ .name = "libc_core", .module = core_mod },
        },
    });
    entry_mod.addIncludePath(b.path("include"));
    entry_mod.addCSourceFile(.{
        .file = b.path("src/freestanding_consumer.c"),
        .flags = &.{
            "-std=c23",
            "-ffreestanding",
            "-fno-builtin",
            "-fno-stack-protector",
        },
    });
    entry_mod.linkLibrary(core_lib);

    const artifact = b.addExecutable(.{
        .name = name,
        .root_module = entry_mod,
    });
    if (query.cpu_arch == .wasm32) {
        artifact.entry = .disabled;
        entry_mod.export_symbol_names = &.{"_start"};
    } else {
        artifact.entry = .{ .symbol_name = "_start" };
    }
    _ = artifact.getEmittedBin();
    return &artifact.step;
}

pub fn add(
    b: *std.Build,
    policy: build_api.ModuleOptions,
    inputs: module.Inputs,
    filters: []const []const u8,
) void {
    const freestanding_step = b.step(
        "freestanding-check",
        "Compile and link a freestanding C99 consumer against libc_core for x86_64, aarch64, and wasm32",
    );
    freestanding_step.dependOn(addFreestandingConsumerCheck(
        b,
        "libc-freestanding-x86_64",
        .{ .cpu_arch = .x86_64, .os_tag = .freestanding },
        policy.optimize,
    ));
    freestanding_step.dependOn(addFreestandingConsumerCheck(
        b,
        "libc-freestanding-aarch64",
        .{ .cpu_arch = .aarch64, .os_tag = .freestanding },
        policy.optimize,
    ));
    freestanding_step.dependOn(addFreestandingConsumerCheck(
        b,
        "libc-freestanding-wasm32",
        .{ .cpu_arch = .wasm32, .os_tag = .freestanding },
        policy.optimize,
    ));

    const test_step = b.step("test", "Run lib/base/libc parity and runtime tests");
    test_step.dependOn(freestanding_step);

    const core_consumer_mod = b.createModule(.{
        .target = policy.target,
        .optimize = policy.optimize,
        .link_libc = false,
        .stack_check = false,
        .stack_protector = false,
    });
    core_consumer_mod.addIncludePath(b.path("include"));
    core_consumer_mod.addCSourceFile(.{
        .file = b.path("src/freestanding_consumer.c"),
        .flags = &.{
            "-std=c23",
            "-ffreestanding",
            "-fno-builtin",
            "-fno-stack-protector",
        },
    });
    const core_consumer_obj = b.addObject(.{
        .name = "libc_freestanding_consumer",
        .root_module = core_consumer_mod,
    });

    const core_test_mod = module.createCoreTestModule(b, policy);
    if (policy.target.result.os.tag.isDarwin()) {
        core_test_mod.addObject(module.addPrimitivesObject(b, policy));
    } else {
        core_test_mod.linkLibrary(module.addCoreStaticLibrary(b, policy));
    }
    core_test_mod.addObject(core_consumer_obj);
    const core_tests = b.addTest(.{
        .name = "libc-core-tests",
        .root_module = core_test_mod,
        .filters = filters,
    });
    test_step.dependOn(&b.addRunArtifact(core_tests).step);

    if (inputs.sys == null) return;

    const test_mod = module.createTestModule(b, policy, inputs);
    test_mod.addObject(module.addPrimitivesObject(b, policy));
    const unit_tests = b.addTest(.{
        .name = "libc-tests",
        .root_module = test_mod,
        .filters = filters,
    });
    const run = b.addRunArtifact(unit_tests);
    test_step.dependOn(&run.step);

    if (sys_build.addNoLibcNeededCheck(b, .{
        .target = policy.target,
        .step_name = "no-libc-needed",
        .description = "Check the lib/base/libc test binary requires no host libc",
        .label = "libc-no-libc-needed",
        .artifacts = &.{ unit_tests, core_tests },
        .strict_undefined = .all,
    })) |step| {
        test_step.dependOn(step);
    }
}
