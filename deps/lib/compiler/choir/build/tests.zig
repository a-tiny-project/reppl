const std = @import("std");
const build_api = @import("build_api");
const module = @import("module.zig");
const runtime = @import("runtime.zig");

pub const Graph = struct {
    step: *std.Build.Step,
};

pub fn addWasmCheck(
    b: *std.Build,
    optimize: std.builtin.OptimizeMode,
) *std.Build.Step {
    const wasm_target = b.resolveTargetQuery(.{
        .cpu_arch = .wasm32,
        .os_tag = .freestanding,
    });
    const wasm_policy = build_api.ModuleOptions{
        .target = wasm_target,
        .optimize = optimize,
    };
    const wasm_inputs = runtime.resolveRequested(b, .{
        .target = wasm_target,
        .optimize = optimize,
        .test_filters = &.{},
        .observe_allocations = false,
    });
    const wasm_lib = b.addLibrary(.{
        .linkage = .static,
        .name = "choir-wasm32",
        .root_module = module.createWasmCheck(b, wasm_policy, wasm_inputs),
    });
    const wasm_step = b.step("wasm-check", "Compile lib/compiler/choir for wasm32-freestanding");
    wasm_step.dependOn(&wasm_lib.step);
    return wasm_step;
}

fn validSha256Hex(value: []const u8) bool {
    if (value.len != 64) return false;
    for (value) |digit| {
        if (!std.ascii.isHex(digit)) return false;
    }
    return true;
}

pub fn addUnit(
    b: *std.Build,
    configuration: runtime.Configuration,
    suites: module.TestSuites,
    native_execution: *std.Build.Module,
    wasm_step: *std.Build.Step,
) Graph {
    const step = b.step("test", "Run Choir unit tests");
    const ir_step = b.step("test-ir", "Run the tests of the IR, transforms and evaluator, compiling no backend");
    const low_step = b.step("test-low", "Run the tests of the low-level layer");

    const all_suites = suites.all();
    var backends_artifact: *std.Build.Step.Compile = undefined;
    const wasm_qualification = configuration.wasm_node_path.len != 0;

    for (all_suites) |entry| {
        const is_backends = std.mem.eql(u8, entry.name, "backends");
        const compile = b.addTest(.{
            .name = b.fmt("choir-{s}-test", .{entry.name}),
            .root_module = entry.module,
            .filters = configuration.test_filters,
            .test_runner = if (is_backends and wasm_qualification) .{
                .path = b.path("build/qualification.zig"),
                .mode = .simple,
            } else null,
        });
        if (is_backends) {
            backends_artifact = compile;
        }
        const run = b.addRunArtifact(compile);
        if (!wasm_qualification or is_backends) {
            step.dependOn(&run.step);
        }
        if (entry.ir) {
            ir_step.dependOn(&run.step);
        }
        if (std.mem.eql(u8, entry.name, "low")) {
            low_step.dependOn(&run.step);
        }
    }
    if (!wasm_qualification) {
        step.dependOn(wasm_step);
    }

    const installed_unit_tests = b.addInstallArtifact(backends_artifact, .{
        .dest_sub_path = "choir-unit-test",
    });
    b.step("test-compile", "Install filtered unit tests for executable policy inspection").dependOn(
        &installed_unit_tests.step,
    );

    const native_fixture_tests = b.addTest(.{
        .name = "choir_aarch64_native_execution_test",
        .root_module = native_execution,
        .filters = &.{"aarch64 native execution"},
    });
    const native_fixture_compile = b.step(
        "aarch64-native-execution-compile",
        "Install the filtered AArch64 execution test binary without running it",
    );
    const installed_native_fixture = b.addInstallArtifact(native_fixture_tests, .{
        .dest_sub_path = "choir-aarch64-native-execution-test",
    });
    native_fixture_compile.dependOn(&installed_native_fixture.step);

    const run_native_fixture = b.addRunArtifact(native_fixture_tests);
    if (configuration.target.result.os.tag == .macos) {
        const expected_hash = b.option(
            []const u8,
            "native-execution-test-sha256",
            "The raw SHA-256 of the Choir AArch64 native execution test binary that the " ++
                "inspection of this commit recorded; the build is place-independent",
        ) orelse "";
        if (validSha256Hex(expected_hash)) {
            const verify = b.addSystemCommand(&.{
                "/bin/sh",
                "-c",
                "actual=$(/usr/bin/shasum -a 256 \"$1\") || exit 1; " ++
                    "test \"${actual%% *}\" = \"$2\"",
                "check-native-execution-binary",
            });
            verify.addFileArg(native_fixture_tests.getEmittedBin());
            verify.addArg(expected_hash);
            verify.has_side_effects = true;
            run_native_fixture.step.dependOn(&verify.step);
        } else {
            const missing_hash = b.addFail(
                "Mac native execution requires -Dnative-execution-test-sha256=<inspected binary SHA-256>",
            );
            run_native_fixture.step.dependOn(&missing_hash.step);
        }
    }
    const native_fixture_step = b.step(
        "aarch64-native-execution-test",
        "Run the fixed AArch64 native execution witness",
    );
    native_fixture_step.dependOn(&run_native_fixture.step);
    return .{ .step = step };
}

const emulated_aarch64_models = [_][]const u8{ "max", "neoverse-n1" };

pub fn addEmulatedAarch64(
    b: *std.Build,
    configuration: runtime.Configuration,
    backends_test: *std.Build.Module,
) void {
    const qemu = b.option(
        []const u8,
        "qemu-aarch64",
        "The qemu-aarch64 binary the emulated AArch64 Linux gate runs",
    );
    const step = b.step(
        "aarch64-linux-emulated-test",
        "Run Choir's AArch64 Linux witnesses under qemu-aarch64 against the emulated ledger",
    );
    const target = configuration.target.result;
    if (target.cpu.arch != .aarch64 or target.os.tag != .linux) {
        const wrong_target = b.addFail(
            "aarch64-linux-emulated-test needs -Dtarget=aarch64-linux-musl",
        );
        step.dependOn(&wrong_target.step);
        return;
    }
    const path = qemu orelse {
        const missing = b.addFail(
            "aarch64-linux-emulated-test needs " ++
                "-Dqemu-aarch64=<pinned nixpkgs#qemu>/bin/qemu-aarch64",
        );
        step.dependOn(&missing.step);
        return;
    };
    const emulated_tests = b.addTest(.{
        .name = "choir_aarch64_linux_emulated_test",
        .root_module = backends_test,
        .filters = configuration.test_filters,
        .test_runner = .{ .path = b.path("build/emulated/runner.zig"), .mode = .simple },
    });
    var previous: ?*std.Build.Step = null;
    for (emulated_aarch64_models) |model| {
        const run = b.addSystemCommand(&.{ path, "-cpu", model });
        run.addArtifactArg(emulated_tests);
        run.addPrefixedFileArg("--ledger=", b.path("build/emulated/ledger.tsv"));
        run.addArg("--target=aarch64-linux");
        run.addArg(b.fmt("--model={s}", .{model}));
        run.has_side_effects = true;
        if (previous) |earlier| run.step.dependOn(earlier);
        previous = &run.step;
    }
    step.dependOn(previous.?);
}

const emulated_riscv64_models = [_][]const u8{ "rv64", "sifive-u54" };

pub fn addEmulatedRiscv64(
    b: *std.Build,
    configuration: runtime.Configuration,
    backends_test: *std.Build.Module,
) void {
    const qemu = b.option(
        []const u8,
        "qemu-riscv64",
        "The qemu-riscv64 binary the emulated RISC-V 64 Linux gate runs",
    );
    const step = b.step(
        "riscv64-linux-emulated-test",
        "Run Choir's RISC-V 64 Linux witnesses under qemu-riscv64 against the emulated ledger",
    );
    const target = configuration.target.result;
    if (target.cpu.arch != .riscv64 or target.os.tag != .linux) {
        const wrong_target = b.addFail(
            "riscv64-linux-emulated-test needs -Dtarget=riscv64-linux-musl",
        );
        step.dependOn(&wrong_target.step);
        return;
    }
    const path = qemu orelse {
        const missing = b.addFail(
            "riscv64-linux-emulated-test needs " ++
                "-Dqemu-riscv64=<pinned nixpkgs#qemu>/bin/qemu-riscv64",
        );
        step.dependOn(&missing.step);
        return;
    };
    const emulated_tests = b.addTest(.{
        .name = "choir_riscv64_linux_emulated_test",
        .root_module = backends_test,
        .filters = configuration.test_filters,
        .test_runner = .{ .path = b.path("build/emulated/runner.zig"), .mode = .simple },
    });
    var previous: ?*std.Build.Step = null;
    for (emulated_riscv64_models) |model| {
        const run = b.addSystemCommand(&.{ path, "-cpu", model });
        run.addArtifactArg(emulated_tests);
        run.addPrefixedFileArg("--ledger=", b.path("build/emulated/ledger.tsv"));
        run.addArg("--target=riscv64-linux");
        run.addArg(b.fmt("--model={s}", .{model}));
        run.has_side_effects = true;
        if (previous) |earlier| run.step.dependOn(earlier);
        previous = &run.step;
    }
    step.dependOn(previous.?);
}

pub fn addRewriteObservations(
    b: *std.Build,
    options: build_api.ModuleOptions,
    passes_test: *std.Build.Module,
) void {
    const generator = b.addExecutable(.{
        .name = "choir-update-rewrite-observations",
        .root_module = b.createModule(options.createOptions(
            b,
            "build/observations.zig",
            &.{.{ .name = "choir_tests", .module = passes_test }},
        )),
    });
    const run = b.addRunArtifact(generator);
    run.setCwd(b.path("src/passes/observations/fixture"));
    run.has_side_effects = true;
    const step = b.step(
        "update-rewrite-observations",
        "Regenerate the four retained rewrite observations; review their diff",
    );
    step.dependOn(&run.step);
}

pub fn addStageValidation(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: module.Inputs,
) void {
    const spirv_val = b.option(
        []const u8,
        "spirv-val",
        "The spirv-val binary the stage validation gate runs",
    );
    const step = b.step(
        "spirv-val",
        "Validate every emitted stage module and shared compute kernel with spirv-val",
    );
    const path = spirv_val orelse {
        const missing = b.addFail(
            "spirv-val needs -Dspirv-val=<pinned nixpkgs#spirv-tools>/bin/spirv-val",
        );
        step.dependOn(&missing.step);
        return;
    };
    const tool = b.addExecutable(.{
        .name = "choir-spirv-val",
        .root_module = b.createModule(options.createOptions(
            b,
            "src/test/stages.zig",
            &.{
                .{ .name = "choir_tests", .module = module.createBackendsTestModule(b, options, inputs) },
                .{ .name = "pretty", .module = inputs.pretty },
            },
        )),
    });
    const run = b.addRunArtifact(tool);
    run.addArg(path);
    _ = run.addOutputDirectoryArg("spirv");
    run.has_side_effects = true;
    step.dependOn(&run.step);
}

pub fn addStageSpirv(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: module.Inputs,
) void {
    const tool = b.addExecutable(.{
        .name = "choir-stage-spirv",
        .root_module = b.createModule(options.createOptions(
            b,
            "src/test/spirv.zig",
            &.{
                .{ .name = "choir_tests", .module = module.createBackendsTestModule(b, options, inputs) },
                .{ .name = "pretty", .module = inputs.pretty },
            },
        )),
    });
    const run = b.addRunArtifact(tool);
    b.addNamedLazyPath("stage-spirv", run.addOutputDirectoryArg("stage-spirv"));
}

pub fn addStageMsl(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: module.Inputs,
) void {
    const tool = b.addExecutable(.{
        .name = "choir-stage-msl",
        .root_module = b.createModule(options.createOptions(
            b,
            "src/test/msl.zig",
            &.{
                .{ .name = "choir_tests", .module = module.createBackendsTestModule(b, options, inputs) },
                .{ .name = "pretty", .module = inputs.pretty },
            },
        )),
    });
    const run = b.addRunArtifact(tool);
    b.addNamedLazyPath("stage-msl", run.addOutputDirectoryArg("stage-msl"));
}

pub fn addStageCpu(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: module.Inputs,
) void {
    const tool = b.addExecutable(.{
        .name = "choir-stage-cpu",
        .root_module = b.createModule(options.createOptions(
            b,
            "src/test/cpu.zig",
            &.{
                .{ .name = "choir_tests", .module = module.createBackendsTestModule(b, options, inputs) },
                .{ .name = "pretty", .module = inputs.pretty },
            },
        )),
    });
    const run = b.addRunArtifact(tool);
    b.addNamedLazyPath("stage-cpu", run.addOutputDirectoryArg("stage-cpu"));
}
