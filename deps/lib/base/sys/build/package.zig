const std = @import("std");
const build_api = @import("build_api");
const check = @import("check.zig");
const libc = @import("libc.zig");
const fixture = @import("fixture.zig");
const nolibc = @import("nolibc.zig");
const platform = @import("platform.zig");
const public = @import("public.zig");

const linkAppleAudio = platform.linkAppleAudio;
const linkAppleGameController = platform.linkAppleGameController;
const linkAppleProcess = platform.linkAppleProcess;

fn probeSource(b: *std.Build, path: []const u8) std.Build.LazyPath {
    return b.path(b.fmt("src/probe/{s}", .{path}));
}

fn validSha256Hex(value: []const u8) bool {
    if (value.len != 64) return false;
    for (value) |digit| {
        if (!std.ascii.isHex(digit)) return false;
    }
    return true;
}

pub fn build(b: *std.Build) void {
    const graph = public.add(b);
    const targets = graph.targets;
    const module_options = graph.options;
    const target = module_options.target;
    const test_filters = build_api.focusedTestFilters(b);
    const alloc_phase_mod = graph.alloc_phase;
    const channel_mod = graph.channel;
    const sys_mod = graph.sys;
    const sys_net_wire_mod = graph.sys_net_wire;
    const regular_open_child_mod = b.createModule(module_options.createOptions(
        b,
        "src/test/regular.zig",
        &.{.{ .name = "sys", .module = sys_mod }},
    ));
    const regular_open_child = b.addExecutable(.{
        .name = "sys_regular_open_child",
        .root_module = regular_open_child_mod,
    });
    const fs_test_options = b.addOptions();
    fs_test_options.addOptionPath(
        "regular_open_child_path",
        regular_open_child.getEmittedBin(),
    );
    const sys_test_mod = b.createModule(module_options.createOptions(b, "src/test.zig", &.{
        .{ .name = "alloc_observe_channel", .module = channel_mod },
        .{ .name = "alloc_phase", .module = alloc_phase_mod },
        .{ .name = "fs_test_options", .module = fs_test_options.createModule() },
        .{ .name = "sys_net_wire", .module = sys_net_wire_mod },
    }));
    linkAppleGameController(sys_test_mod, target.result);
    linkAppleProcess(sys_test_mod, target.result);
    const sys_tests = b.addTest(.{ .root_module = sys_test_mod, .filters = test_filters });
    const run_sys_tests = b.addRunArtifact(sys_tests);
    const sys_kvm_tests = b.addTest(.{
        .name = "sys_kvm_test",
        .root_module = b.createModule(module_options.createOptions(b, "src/kvm/test.zig", &.{
            .{ .name = "sys", .module = sys_mod },
        })),
        .filters = test_filters,
    });
    const run_sys_kvm_tests = b.addRunArtifact(sys_kvm_tests);
    const sys_audio_test_mod = b.createModule(module_options.createOptions(b, "src/audio/test.zig", &.{
        .{ .name = "alloc_phase", .module = alloc_phase_mod },
        .{ .name = "sys", .module = sys_mod },
    }));
    linkAppleAudio(sys_audio_test_mod, target.result);
    const sys_audio_tests = b.addTest(.{
        .name = "sys_audio_test",
        .root_module = sys_audio_test_mod,
        .filters = test_filters,
    });
    const run_sys_audio_tests = b.addRunArtifact(sys_audio_tests);
    const sys_font_tests = b.addTest(.{
        .name = "sys_font_test",
        .root_module = b.createModule(module_options.createOptions(b, "src/font/test.zig", &.{
            .{ .name = "alloc_phase", .module = alloc_phase_mod },
            .{ .name = "sys", .module = sys_mod },
        })),
        .filters = test_filters,
    });
    const run_sys_font_tests = b.addRunArtifact(sys_font_tests);
    const memory_publication_mod = b.createModule(module_options.createOptions(
        b,
        "src/mem/memory.zig",
        &.{.{ .name = "alloc_observe_channel", .module = channel_mod }},
    ));
    linkAppleProcess(memory_publication_mod, target.result);
    const executable_publication_tests = b.addTest(.{
        .name = "sys_executable_publication_test",
        .root_module = memory_publication_mod,
        .filters = &.{"executable publication"},
    });
    const run_executable_publication_tests = b.addRunArtifact(executable_publication_tests);
    if (target.result.os.tag == .macos) {
        const expected_hash = b.option(
            []const u8,
            "publication-test-sha256",
            "SHA-256 of the inspected Sys publication test binary",
        ) orelse "";
        if (validSha256Hex(expected_hash)) {
            const verify = b.addSystemCommand(&.{
                "/bin/sh",
                "-c",
                "actual=$(/usr/bin/shasum -a 256 \"$1\") || exit 1; " ++
                    "test \"${actual%% *}\" = \"$2\"",
                "check-publication-binary",
            });
            verify.addFileArg(executable_publication_tests.getEmittedBin());
            verify.addArg(expected_hash);
            verify.has_side_effects = true;
            run_executable_publication_tests.step.dependOn(&verify.step);
        } else {
            const missing_hash = b.addFail(
                "Mac Sys publication execution requires -Dpublication-test-sha256=<inspected binary SHA-256>",
            );
            run_executable_publication_tests.step.dependOn(&missing_hash.step);
        }
    }
    const sys_no_libc_test_mod = b.createModule(module_options.createOptions(b, "src/nolibc.zig", &.{
        .{ .name = "alloc_observe_channel", .module = channel_mod },
        .{ .name = "fs_test_options", .module = fs_test_options.createModule() },
        .{ .name = "sys_net_wire", .module = sys_net_wire_mod },
    }));
    const sys_no_libc_tests = b.addTest(.{
        .root_module = sys_no_libc_test_mod,
        .filters = test_filters,
    });
    const run_sys_no_libc_tests = b.addRunArtifact(sys_no_libc_tests);
    const sys_net_wire_tests = b.addTest(.{
        .name = "sys_net_wire_test",
        .root_module = sys_net_wire_mod,
        .filters = test_filters,
    });
    const run_sys_net_wire_tests = b.addRunArtifact(sys_net_wire_tests);
    const run_sys_libc_tests = libc.add(b, target, module_options.optimize, fs_test_options, test_filters);
    var driver_options = module_options;
    driver_options.target = libc.linkedTarget(b, target);
    const driver_sys = if (target.result.os.tag == .linux) createSysModule(b, driver_options) else sys_mod;
    const run_dynamic_probe = fixture.dynamicProbe(b, driver_options, driver_sys);
    const apple_checker = appleAbiChecker(b, targets.host);
    const apple_objc_abi_check = appleAbiCheck(b, apple_checker, "objc");
    const apple_metal_abi_check = appleAbiCheck(b, apple_checker, "metal");
    const process_inspection_check = addProcessInspectionCheck(b, target);
    const run_nolibc_tool_tests = addNoLibcToolTests(b, targets.host, test_filters);

    const platform_check = check.add(b, module_options.optimize);

    const test_step = b.step("test", "Run sys boundary tests");
    test_step.dependOn(&run_sys_tests.step);
    test_step.dependOn(&run_sys_kvm_tests.step);
    test_step.dependOn(&run_sys_audio_tests.step);
    test_step.dependOn(&run_sys_font_tests.step);
    test_step.dependOn(&run_sys_no_libc_tests.step);
    test_step.dependOn(&run_sys_net_wire_tests.step);
    if (run_sys_libc_tests) |run| test_step.dependOn(run);
    test_step.dependOn(run_nolibc_tool_tests);
    if (test_filters.len == 0) {
        test_step.dependOn(&run_dynamic_probe.step);
        test_step.dependOn(apple_objc_abi_check);
        test_step.dependOn(apple_metal_abi_check);
        test_step.dependOn(platform_check);
    }
    if (nolibc.addNoLibcNeededCheck(b, .{
        .target = target,
        .step_name = "no-libc-needed",
        .description = "Check lib/base/sys Linux test and probe artifacts do not require libc",
        .label = "sys-no-libc-needed",
        .artifacts = &.{
            sys_tests,
            sys_kvm_tests,
            sys_audio_tests,
            sys_font_tests,
            sys_no_libc_tests,
            sys_net_wire_tests,
            regular_open_child,
            executable_publication_tests,
        },
        .strict_undefined = .all,
    })) |step| {
        test_step.dependOn(step);
    }

    const executable_publication_step = b.step(
        "executable-publication-test",
        "Run executable publication tests on the selected host",
    );
    executable_publication_step.dependOn(&run_executable_publication_tests.step);

    const executable_publication_compile = b.step(
        "executable-publication-compile",
        "Install the filtered Sys publication test binary without running it",
    );
    const installed_publication_test = b.addInstallArtifact(executable_publication_tests, .{
        .dest_sub_path = "sys-executable-publication-test",
    });
    executable_publication_compile.dependOn(&installed_publication_test.step);

    const dynamic_step = b.step("dynamic-test", "Run sys dynamic loader differential smoke test");
    dynamic_step.dependOn(&run_dynamic_probe.step);

    const apple_objc_abi_step = b.step("apple-objc-abi-check", "Check macOS Objective-C call lowering");
    apple_objc_abi_step.dependOn(apple_objc_abi_check);

    const apple_metal_abi_step = b.step("apple-metal-abi-check", "Check macOS Metal call lowering");
    apple_metal_abi_step.dependOn(apple_metal_abi_check);

    const process_step = b.step(
        "process-inspection-check",
        "Type-check the process inspection backend",
    );
    process_step.dependOn(&process_inspection_check.step);
}

fn addNoLibcToolTests(
    b: *std.Build,
    host: std.Build.ResolvedTarget,
    test_filters: []const []const u8,
) *std.Build.Step {
    const step = b.step("nolibc-inspect-test", "Test the no-libc inspector");
    const arch = if (host.result.os.tag == .linux) host.result.cpu.arch else .x86_64;
    const cc = fixture.linuxCompiler(b, arch);
    const controls = addNoLibcControls(b, cc);
    const paths = b.addOptions();
    inline for (.{ "needed", "undefined", "clean" }, controls) |name, control| {
        paths.addOptionPath(name, control);
    }
    inline for (.{ "operations", "operations_large_file" }, addNoLibcOperations(b, cc)) |name, object| {
        paths.addOptionPath(name, object);
    }
    const tests = b.addTest(.{
        .name = "nolibc_inspect_test",
        .root_module = b.createModule(.{
            .root_source_file = b.path("tools/nolibc/test.zig"),
            .target = host,
            .optimize = .Debug,
            .imports = &.{
                .{ .name = "nolibc_inspect", .module = nolibc.inspectModule(b, host, .Debug) },
                .{ .name = "nolibc_fixture", .module = paths.createModule() },
            },
        }),
        .filters = test_filters,
    });
    step.dependOn(&b.addRunArtifact(tests).step);
    if (test_filters.len == 0) addNoLibcCommandChecks(b, step, controls);
    return step;
}

fn addNoLibcControls(b: *std.Build, cc: std.Build.LazyPath) [3]std.Build.LazyPath {
    var controls: [3]std.Build.LazyPath = undefined;
    inline for (.{
        .{ "needed", &[_][]const u8{"-lc"} },
        .{ "undefined", &[_][]const u8{"-nostdlib"} },
        .{ "clean", &[_][]const u8{"-nostdlib"} },
    }, 0..) |control, index| {
        const compile = std.Build.Step.Run.create(b, "compile " ++ control[0] ++ " control");
        compile.addFileArg(cc);
        compile.addArgs(&.{ "-shared", "-fPIC", "-O2" });
        compile.addArgs(control[1]);
        compile.addArg("-o");
        controls[index] = compile.addOutputFileArg("lib" ++ control[0] ++ ".so");
        compile.addFileArg(b.path("tools/nolibc/fixture/" ++ control[0] ++ ".c"));
    }
    return controls;
}

fn addNoLibcOperations(b: *std.Build, cc: std.Build.LazyPath) [2]std.Build.LazyPath {
    var objects: [2]std.Build.LazyPath = undefined;
    inline for (.{
        .{ "operations", &[_][]const u8{} },
        .{ "operations_large_file", &[_][]const u8{"-D_FILE_OFFSET_BITS=64"} },
    }, 0..) |variant, index| {
        const compile = std.Build.Step.Run.create(b, "compile " ++ variant[0] ++ " control");
        compile.addFileArg(cc);
        compile.addArgs(&.{ "-c", "-O2", "-fno-stack-protector" });
        compile.addArgs(variant[1]);
        compile.addArg("-o");
        objects[index] = compile.addOutputFileArg(variant[0] ++ ".o");
        compile.addFileArg(b.path("tools/nolibc/fixture/operations.c"));
    }
    return objects;
}

fn addNoLibcCommandChecks(
    b: *std.Build,
    step: *std.Build.Step,
    controls: [3]std.Build.LazyPath,
) void {
    const needed, const undefined_symbol, const clean = controls;
    const cases = [_]struct {
        name: []const u8,
        checks: []const u8,
        artifact: ?std.Build.LazyPath,
        exit_code: u8,
        stderr: ?[]const u8,
    }{
        .{
            .name = "needed",
            .checks = "-",
            .artifact = needed,
            .exit_code = 1,
            .stderr = "links forbidden C runtime library: libc.so.6\n",
        },
        .{
            .name = "undefined",
            .checks = "u",
            .artifact = undefined_symbol,
            .exit_code = 1,
            .stderr = "exposes forbidden unresolved C runtime symbol: malloc\n",
        },
        .{
            .name = "undefined",
            .checks = "-",
            .artifact = undefined_symbol,
            .exit_code = 0,
            .stderr = null,
        },
        .{ .name = "clean", .checks = "u", .artifact = clean, .exit_code = 0, .stderr = null },
        .{
            .name = "missing",
            .checks = "-",
            .artifact = null,
            .exit_code = 2,
            .stderr = "cannot be inspected: FileNotFound\n",
        },
        .{ .name = "usage", .checks = "x", .artifact = null, .exit_code = 2, .stderr = "usage: " },
    };
    const tool = nolibc.inspector(b);
    for (cases) |case| {
        const run = std.Build.Step.Run.create(b, b.fmt("nolibc-inspect {s} {s}", .{
            case.checks,
            case.name,
        }));
        run.addFileArg(tool);
        run.addArg("control");
        run.addArg(case.checks);
        if (case.artifact) |artifact| run.addFileArg(artifact) else run.addArg("missing.so");
        run.expectExitCode(case.exit_code);
        if (case.stderr) |stderr| run.expectStdErrMatch(stderr) else run.expectStdErrEqual("");
        step.dependOn(&run.step);
    }
}

fn addProcessInspectionCheck(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
) *std.Build.Step.Compile {
    const module_options = build_api.ModuleOptions{
        .target = target,
        .optimize = .safe,
    };
    const module = b.createModule(module_options.createOptionsWithRoot(
        probeSource(b, "process/inspect.zig"),
        &.{.{ .name = "sys", .module = createSysModule(b, module_options) }},
    ));
    return b.addObject(.{
        .name = "sys_process_inspection_check",
        .root_module = module,
    });
}

fn appleAbiChecker(b: *std.Build, host: std.Build.ResolvedTarget) *std.Build.Step.Compile {
    const options = build_api.ModuleOptions{ .target = host, .optimize = .safe };
    const macho = b.dependency("macho", .{ .target = host, .optimize = options.optimize }).module("macho");
    return b.addExecutable(.{
        .name = "sys_apple_abi_check",
        .root_module = b.createModule(options.createOptionsWithRoot(
            probeSource(b, "apple/check.zig"),
            &.{
                .{ .name = "sys", .module = createSysModule(b, options) },
                .{ .name = "macho", .module = macho },
            },
        )),
    });
}

fn appleAbiCheck(
    b: *std.Build,
    checker: *std.Build.Step.Compile,
    comptime name: []const u8,
) *std.Build.Step {
    const check_abi = b.addRunArtifact(checker);
    check_abi.addArg(name);
    for ([_]std.Target.Cpu.Arch{ .aarch64, .x86_64 }) |arch| {
        const target = b.resolveTargetQuery(.{ .cpu_arch = arch, .os_tag = .macos });
        const options = build_api.ModuleOptions{ .target = target, .optimize = .fast, .strip = true };
        const probe = b.addObject(.{
            .name = b.fmt("sys_apple_" ++ name ++ "_abi_{s}", .{@tagName(arch)}),
            .root_module = b.createModule(options.createOptionsWithRoot(
                probeSource(b, "apple/abi/" ++ name ++ ".zig"),
                &.{.{ .name = "sys", .module = createSysModule(b, options) }},
            )),
        });
        check_abi.addFileArg(probe.getEmittedBin());
    }
    return &check_abi.step;
}

fn createSysModule(
    b: *std.Build,
    module_options: build_api.ModuleOptions,
) *std.Build.Module {
    const channel = b.dependency("alloc_observe_channel", .{
        .target = module_options.target,
        .optimize = module_options.optimize,
    }).module("alloc_observe_channel");
    const sys_net_wire = b.createModule(module_options.createOptions(b, "src/net/wire.zig", &.{}));
    return b.createModule(module_options.createOptions(b, "src/root.zig", &.{
        .{ .name = "alloc_observe_channel", .module = channel },
        .{ .name = "sys_net_wire", .module = sys_net_wire },
    }));
}
