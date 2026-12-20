const std = @import("std");
const build_api = @import("build_api");
const lake_build = @import("lake.zig");

pub fn build(b: *std.Build) void {
    const target = @import("church").options.nativeTarget(b, build_api.standardTargets(b).product);
    const optimize = b.standardOptimizeOption(.{});
    const with_broker = b.option(
        bool,
        "with-broker",
        "Build and stage the Linux glibc tiny-gpu-broker subprocess",
    ) orelse false;
    var settings = .{
        .target = target,
        .optimize = optimize,
        .@"image-sections" = @import("church").options.imageSections(b),
        .@"lean-include" = b.option([]const u8, "lean-include", "Lean's include directory, kept for compatibility; enables pure-Zig Lean FFI exports") orelse "",
        .@"lean-ffi" = b.option(bool, "lean-ffi", "Include the pure-Zig Lean FFI exports") orelse false,
        .@"lean-pic" = b.option(bool, "lean-pic", "Build libreppl_church with PIC for shared-library precompilation") orelse false,
        .@"monte-carlo" = b.option(bool, "monte-carlo", "Run the Monte Carlo tests: frequency checks and long bit-identity loops") orelse false,
        .@"source-cuda" = b.option(bool, "source-cuda", "Run source fixture on physical CUDA") orelse false,
        .@"source-device" = b.option(i32, "source-device", "CUDA device ordinal") orelse 0,
        .@"with-broker" = with_broker,
    };
    const church = b.dependency("church", settings);
    settings.target = b.resolveTargetQuery(.{ .cpu_arch = .wasm64, .os_tag = .wasi });
    settings.optimize = .ReleaseSmall;
    settings.@"lean-include" = "";
    settings.@"lean-ffi" = false;
    settings.@"lean-pic" = false;
    settings.@"with-broker" = false;
    const hosted = b.dependency("church", settings);
    const church_module = church.module("church");
    if (optimize == .safe and target.result.os.tag == .macos) church_module.strip = true;
    const church_library = b.addLibrary(.{
        .linkage = .static,
        .name = "reppl_church",
        .root_module = church_module,
    });
    church_library.bundle_compiler_rt = true;
    if (target.result.os.tag == .linux and optimize == .debug) church_library.bundle_ubsan_rt = true;
    const compile_rss = @import("church").options.compile_rss;
    church_library.step.max_rss = if (optimize == .safe) switch (target.result.os.tag) {
        .macos => 7 << 30,
        .linux => 14 << 30,
        else => compile_rss,
    } else compile_rss;
    const church_step = b.step("church-lib", "Build the native church dialect archive");
    if (target.result.os.tag == .macos) {
        const weak_tool = b.addExecutable(.{
            .name = "macho-weak-header",
            .root_module = b.createModule(.{
                .root_source_file = b.path("build/macho_weak_header.zig"),
                .target = b.graph.host,
                .optimize = .ReleaseSafe,
            }),
        });
        const patch = b.addRunArtifact(weak_tool);
        patch.addFileArg(church_library.getEmittedBin());
        const patched = patch.addOutputFileArg("libreppl_church.a");
        church_step.dependOn(&b.addInstallFileWithDir(patched, .lib, "libreppl_church.a").step);
    } else {
        church_step.dependOn(&b.addInstallArtifact(church_library, .{}).step);
    }
    if (with_broker and target.result.os.tag == .linux) {
        if (church.builder.named_lazy_paths.get("tiny-gpu-broker")) |broker| {
            church_step.dependOn(&b.addInstallBinFile(broker, "tiny-gpu-broker").step);
        }
    }

    if (ships(b, wasm_exporter_root)) addWasmSteps(b, church, hosted, target, optimize);

    const church_tests = if (ships(b, church_test_root))
        addChurchTests(b, church, target)
    else
        null;
    const has_lean_tests = ships(b, lean_test_root) and ships(b, heartbeat_driver);
    const has_choir_tests = ships(b, church_lean_test_root);
    const warnings = if (has_lean_tests or has_choir_tests) lake_build.warningPolicy(b) else .tolerated;
    const lake = if (has_lean_tests) lake_build.register(b, warnings) else null;

    if (church_tests != null or lake != null) {
        const check = b.step("test", "Check the RePPL libraries");
        if (lake) |registered| {
            check.dependOn(&registered.tests.step);
            if (ships(b, session_driver)) {
                check.dependOn(&lake_build.sessionFigure(b, &registered.tests.step).step);
            }
        }
        if (church_tests) |run| check.dependOn(&run.step);
    }
    if (lake) |registered| addLeanChecks(b, registered);
    if (has_choir_tests) addChoirLakeChecks(b, warnings, with_broker);
}

fn addWasmSteps(
    b: *std.Build,
    church: *std.Build.Dependency,
    hosted: *std.Build.Dependency,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
) void {
    const wasm_witness = b.option(bool, "wasm-witness", "Generate native comparison draws for WebAssembly tests") orelse true;
    const module_options = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const church_module = church.module("church");
    const choir_module = church_module.import_table.get("choir").?;
    const wasm_export = b.addExecutable(.{
        .name = "church-wasm",
        .root_module = b.createModule(module_options.createOptions(b, "runtime/wasm/export.zig", &.{
            .{ .name = "church", .module = church_module },
            .{ .name = "choir", .module = choir_module },
        })),
    });
    b.step("church-wasm", "Build the Church WebAssembly exporter")
        .dependOn(&b.addInstallArtifact(wasm_export, .{}).step);
    const emitter = hosted.module("church_emitter");
    const wasm_emit = b.addExecutable(.{
        .name = "church-emit",
        .root_module = b.createModule(.{
            .root_source_file = b.path("runtime/wasm/emit.zig"),
            .target = emitter.resolved_target,
            .optimize = emitter.optimize,
            .imports = &.{.{ .name = "emitter", .module = emitter }},
        }),
    });
    wasm_emit.entry = .disabled;
    wasm_emit.rdynamic = true;
    b.step("church-emit", "Build the Church emitter as a WebAssembly module a page can run")
        .dependOn(&b.addInstallArtifact(wasm_emit, .{}).step);
    const host_step = b.step("church-host", "Build the compiler, mathematics and host calls for a live browser sampler");
    host_step.dependOn(&b.addInstallFile(wasm_emit.getEmittedBin(), "church-host/church-emit.wasm").step);
    host_step.dependOn(&b.addInstallFile(church.namedLazyPath("coremath_wasm"), "church-host/coremath.wasm").step);
    host_step.dependOn(&b.addInstallFile(church.namedLazyPath("compact_wasm"), "church-host/compact.wasm").step);
    for ([_][]const u8{ "host.js", "program-runtime.js", "execution-identity.js" }) |name| {
        host_step.dependOn(&b.addInstallFile(b.path(b.fmt("runtime/wasm/{s}", .{name})), b.fmt("church-host/{s}", .{name})).step);
    }
    const wasm_abi = b.addExecutable(.{
        .name = "church-wasm-abi",
        .root_module = b.createModule(module_options.createOptions(b, "runtime/wasm/abi.zig", &.{
            .{ .name = "church", .module = church_module },
            .{ .name = "choir", .module = choir_module },
        })),
    });
    const export_abi = b.addRunArtifact(wasm_abi);
    const abi_directory = export_abi.addOutputDirectoryArg("abi");
    const abi_step = b.step("wasm-abi", "Export nested data ABI controls and native comparison words");
    abi_step.dependOn(&b.addInstallArtifact(wasm_abi, .{}).step);
    abi_step.dependOn(&b.addInstallDirectory(.{
        .source_dir = abi_directory,
        .install_dir = .prefix,
        .install_subdir = "wasm-abi",
    }).step);
    const coin_imports = lake_build.command(b, ".", .tolerated, &.{
        "build",               "RePPL.Ch.Surface",       "RePPL.Inference.Derive.Command",
        "RePPL.Choir.Deliver", "RePPL.Choir.Experiment", "RePPL.Choir.Lower.Fusion.Default",
    });
    const coin = lake_build.command(b, ".", .tolerated, &.{
        "env", "lean", "--run",
    });
    coin.addFileArg(b.path("runtime/wasm/Coin.lean"));
    coin.step.dependOn(&coin_imports.step);
    coin.has_side_effects = true;
    const coin_bytes = coin.addOutputFileArg("coin.church");
    const export_coin = b.addRunArtifact(wasm_export);
    export_coin.addFileArg(coin_bytes);
    const coin_directory = export_coin.addOutputDirectoryArg("coin");
    if (wasm_witness) export_coin.addArg("--coin-witness");
    const install_coin = b.addInstallDirectory(.{
        .source_dir = coin_directory,
        .install_dir = .prefix,
        .install_subdir = "wasm-coin",
    });
    const coin_step = b.step("wasm-coin", "Compile the Lean coin to WebAssembly and write native comparison draws");
    coin_step.dependOn(&install_coin.step);
    coin_step.dependOn(&b.addInstallFile(coin_bytes, "wasm-coin/coin.church").step);
    coin_step.dependOn(&b.addInstallFile(b.path("runtime/wasm/Coin.lean"), "wasm-coin/model.lean").step);
}

const wasm_exporter_root = "runtime/wasm/export.zig";
const church_test_root = "runtime/native/src/test.zig";
const lean_test_root = "Tests/Infrastructure/Main.lean";
const heartbeat_driver = "dev/tools/Heartbeats/run";
const session_driver = "dev/figures/Session/Main.lean";
const church_lean_test_root = "runtime/church/ChurchTests/Main.lean";

fn ships(b: *std.Build, root: []const u8) bool {
    var directory = std.fs.path.dirname(root);
    while (directory) |present| : (directory = std.fs.path.dirname(present)) {
        b.root.access(b.graph.io, present, .{}) catch continue;
        b.dependOnDirectoryContents(b.path(present));
        break;
    }
    b.root.access(b.graph.io, root, .{}) catch return false;
    return true;
}

fn addChurchTests(
    b: *std.Build,
    church: *std.Build.Dependency,
    target: std.Build.ResolvedTarget,
) *std.Build.Step.Run {
    const run_church_tests = build_api.addChildBuild(b, .{
        .cwd = church.path("."),
        .layout = .{
            .local_cache_dir = std.Build.LazyPath.cache_root,
            .install_prefix = church.path("zig-out"),
        },
        .steps = &.{"test"},
        .build_options = churchTestOptions(b, church),
        .jobs = build_api.defaultTestResourceSlots(b),
    });
    const church_test_step = b.step("church-test", "Check the native church dialect");
    church_test_step.dependOn(&run_church_tests.step);

    const hardened_tests = b.addTest(.{
        .name = "reppl_church_hardened_host_test",
        .root_module = church.module("church_tests"),
        .filters = &.{"a hardened host refuses before runtime allocation"},
    });
    const hardened_step = b.step(
        "church-hardened-host-test",
        "Run the hardened-host refusal in a copy signed with Apple's hardened runtime",
    );
    if (target.result.os.tag == .macos) {
        const hardened = b.addSystemCommand(&.{
            "/bin/sh",
            "-c",
            "cp \"$1\" \"$2\" && /usr/bin/codesign --force --sign - --options runtime \"$2\" && " ++
                "\"$2\" 2>&1 | tee /dev/stderr | grep -q 'a hardened host refuses before runtime allocation...OK'",
            "church-hardened-host-test",
        });
        hardened.addFileArg(hardened_tests.getEmittedBin());
        _ = hardened.addOutputFileArg("reppl-church-hardened-host-test");
        hardened.has_side_effects = true;
        hardened_step.dependOn(&hardened.step);
    } else {
        const mac_only = b.addFail("church-hardened-host-test runs only on macOS");
        hardened_step.dependOn(&mac_only.step);
    }
    return run_church_tests;
}

fn churchTestOptions(b: *std.Build, church: *std.Build.Dependency) []const []const u8 {
    var options: std.ArrayList([]const u8) = .empty;
    for (church.builder.user_input_options.keys(), church.builder.user_input_options.values()) |name, value| {
        switch (value) {
            .flag => options.append(b.allocator, b.fmt("-D{s}", .{name})) catch @panic("OOM"),
            .scalar => |scalar| options.append(b.allocator, b.fmt("-D{s}={s}", .{ name, scalar })) catch @panic("OOM"),
            .list => |list| for (list.items) |scalar| {
                options.append(b.allocator, b.fmt("-D{s}={s}", .{ name, scalar })) catch @panic("OOM");
            },
            else => std.debug.panic("unsupported Church test option: {s}", .{name}),
        }
    }
    for (build_api.focusedTestFilters(b)) |filter| {
        options.append(b.allocator, b.fmt("-Dtest-filter={s}", .{filter})) catch @panic("OOM");
    }
    if (b.user_input_options.get("product-backend")) |backend| {
        options.append(b.allocator, b.fmt("-Dproduct-backend={s}", .{backend.scalar})) catch @panic("OOM");
    }
    return options.toOwnedSlice(b.allocator) catch @panic("OOM");
}

fn addLeanChecks(b: *std.Build, lake: lake_build.Registration) void {
    const closure = b.step("lake-closure", "Build every RePPL test module and the axiom audit");
    closure.dependOn(&lake.closure.step);

    b.step("adev-heartbeats", "Count heartbeats for the fixed eight ADEV sources").dependOn(
        &lake.adev_heartbeats.step,
    );

    const c2c_heartbeats = lake_build.registerC2cHeartbeats(b);
    b.step(
        "adev-c2c-heartbeats-1",
        "Count heartbeats for the first fixed C2c source chunk",
    ).dependOn(&c2c_heartbeats.first.step);
    b.step(
        "adev-c2c-heartbeats-2",
        "Count heartbeats for the second fixed C2c source chunk",
    ).dependOn(&c2c_heartbeats.second.step);
    const third_heartbeats = lake_build.c2cHeartbeatsThird(b);
    b.step(
        "adev-c2c-heartbeats-3",
        "Count heartbeats for the third fixed C2c source chunk",
    ).dependOn(&third_heartbeats.step);
    b.step(
        "adev-c2c-heartbeats-regular",
        "Count heartbeats for the candidate C2c regular fixture",
    ).dependOn(&c2c_heartbeats.regular.step);

    if (ships(b, session_driver)) {
        b.step("session-figure", "Check the session figure against a new capture").dependOn(
            &lake_build.sessionFigure(b, &lake.library.step).step,
        );
    }
}

fn addChoirLakeChecks(b: *std.Build, warnings: lake_build.Warnings, with_broker: bool) void {
    const binding_probe_prepare = b.option(
        bool,
        "choir-binding-probe-prepare",
        "Prepare only Church and the capstone imports for the binding diagnostic",
    ) orelse false;
    const choir_arguments: []const []const u8 = if (binding_probe_prepare)
        if (with_broker)
            &.{ "-R", "-KchurchWithBroker=true", "build", "Church", "Tests.Inference.SMC.Capstone" }
        else
            &.{ "build", "Church", "Tests.Inference.SMC.Capstone" }
    else if (with_broker)
        &.{ "-R", "-KchurchWithBroker=true", "test" }
    else
        &.{"test"};
    const choir_lake_test = lake_build.command(b, "runtime/church", warnings, choir_arguments);
    build_api.environment.set(choir_lake_test, "LEAN_NUM_THREADS", "1");
    b.step("choir-lake-test", "Check the RePPL Choir Lean package").dependOn(
        &choir_lake_test.step,
    );
    const choir_monte_carlo = lake_build.registerChoirMonteCarlo(b, warnings);
    b.step("choir-monte-carlo", "Rebuild and check the Choir Monte Carlo predicates").dependOn(
        &choir_monte_carlo.plain.step,
    );
    b.step(
        "choir-monte-carlo-hoisting",
        "Rebuild and check the Choir Monte Carlo hoisting predicates",
    ).dependOn(
        &choir_monte_carlo.hoisting.step,
    );

    const finite_build = lake_build.command(b, "runtime/church", warnings, &.{
        "build", "churchFiniteDifferential",
    });
    build_api.environment.set(finite_build, "LEAN_NUM_THREADS", "1");
    b.step(
        "choir-finite-differential-build",
        "Build the finite native differential harness",
    ).dependOn(&finite_build.step);
    const finite_run = lake_build.command(b, "runtime/church", warnings, &.{
        "exe", "churchFiniteDifferential", "--seed", "0x4e41544956454649",
    });
    build_api.environment.set(finite_run, "LEAN_NUM_THREADS", "1");
    b.step("choir-finite-differential", "Check the fixed finite differential corpus").dependOn(
        &finite_run.step,
    );
}
