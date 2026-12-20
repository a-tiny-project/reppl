const std = @import("std");
const build_api = @import("build_api");
const deps = @import("deps.zig");
const product = @import("product.zig");

const MachoObjectCheck = struct {
    step: *std.Build.Step,
    checker: *std.Build.Step.Compile,
};

pub fn add(
    b: *std.Build,
    configuration: deps.Configuration,
    dependencies: deps.Requested,
    tldr: product.Product,
) void {
    const wasm_target = b.resolveTargetQuery(.{
        .cpu_arch = .wasm32,
        .os_tag = .freestanding,
    });
    const wasm_options = build_api.ModuleOptions{
        .target = wasm_target,
        .optimize = configuration.optimize,
    };
    const wasm_dependencies = deps.resolveRole(
        b,
        configuration,
        wasm_target,
        configuration.optimize,
    );
    const wasm_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "tldr-wasm32",
        .root_module = product.createWasmCheck(b, wasm_options, wasm_dependencies),
    });
    const wasm_elf_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "tldr-elf-wasm32",
        .root_module = product.createElfModule(b, wasm_options, wasm_dependencies.elf),
    });
    const wasm_step = b.step("wasm-check", "Compile lib/compiler/tldr for wasm32-freestanding");
    wasm_step.dependOn(&wasm_lib.step);
    wasm_step.dependOn(&wasm_elf_lib.step);

    const tldr_tests = b.addTest(.{
        .root_module = tldr.tests,
        .filters = configuration.test_filters,
    });
    const run_tldr_tests = b.addRunArtifact(tldr_tests);
    const checker_options = build_api.ModuleOptions{
        .target = configuration.targets.host,
        .optimize = configuration.optimize,
    };
    const checker_dependencies = if (configuration.targets.rolesCoincide())
        dependencies
    else
        deps.resolveRole(
            b,
            configuration,
            checker_options.target,
            checker_options.optimize,
        );
    const checker_tldr = if (configuration.targets.rolesCoincide())
        tldr.tldr
    else
        product.createModule(b, checker_options, checker_dependencies);
    const macho_object_check = addMachoObjectCheck(
        b,
        checker_options,
        checker_tldr,
    );

    const test_step = b.step("test", "Run TLDR linker tests");
    test_step.dependOn(&run_tldr_tests.step);
    test_step.dependOn(macho_object_check.step);
    test_step.dependOn(wasm_step);

    const macho_object_step = b.step("macho-object-check", "Check a compiler-produced arm64 Mach-O object");
    macho_object_step.dependOn(macho_object_check.step);
}

fn addMachoObjectCheck(
    b: *std.Build,
    checker_options: build_api.ModuleOptions,
    tldr: *std.Build.Module,
) MachoObjectCheck {
    const arm_target = b.resolveTargetQuery(.{
        .cpu_arch = .aarch64,
        .os_tag = .macos,
    });
    const probe_options = build_api.ModuleOptions{
        .target = arm_target,
        .optimize = .fast,
        .strip = true,
    };
    const probe_module = b.createModule(probe_options.createOptions(
        b,
        "src/probe/macho/object.zig",
        &.{},
    ));
    const probe = b.addObject(.{
        .name = "tldr_macho_arm64_object",
        .root_module = probe_module,
    });

    const checker_module = b.createModule(checker_options.createOptions(
        b,
        "src/probe/macho/check.zig",
        &.{
            .{ .name = "tldr", .module = tldr },
        },
    ));
    const checker = b.addExecutable(.{
        .name = "tldr_macho_object_check",
        .root_module = checker_module,
    });
    const run_checker = b.addRunArtifact(checker);
    run_checker.addFileArg(probe.getEmittedBin());
    return .{
        .step = &run_checker.step,
        .checker = checker,
    };
}
