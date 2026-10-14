//! Build the RePPL package: the Lean libraries through Lake, and the native
//! `church` side of the Choir lowering as one static archive that the sibling
//! Lake package under `choir/` links through its `extern_lib`.
//!
//! The sibling's `lake test` drives this graph again for the archive. Its
//! dedicated build step reserves enough resources for that nested request.
//!
//! The shim module sets `sanitize_c = .trap` because Lean links this archive
//! with its own clang, which carries no UBSan runtime. Undefined behaviour in
//! the shim traps rather than calling a handler the link cannot resolve.
//!
//! The archive bundles Zig's compiler-rt for the same reason, one layer down.
//! Choir's `arith` evaluator converts a 128-bit integer to a 16-bit float, and
//! the runtime Lean's clang ships has `__floattidf` but no `__floattihf`, so
//! the link fails on a symbol neither side wrote. Zig has it, and bundling it
//! into the archive keeps the resolution inside the artifact that needs it.
//! The bundled compiler-rt also holds a software `fma` that misrounds, so the
//! lakefile builds the archive for a CPU with the instruction, and coremath's
//! routines, compiled for the archive's CPU, never call it.

const std = @import("std");
const build_api = @import("build_api");
const lake_build = @import("lake.zig");

pub fn build(b: *std.Build) void {
    const target = churchTarget(b, build_api.standardTargets(b).product);
    const optimize = b.standardOptimizeOption(.{});
    const module_options = build_api.ModuleOptions{
        .target = target,
        .optimize = optimize,
    };
    const dependency_options = .{ .target = target, .optimize = optimize };
    const choir_module = b.dependency("choir", dependency_options).module("choir");
    const coremath_module = b.dependency("coremath", dependency_options).module("coremath");
    const church_imports = [_]std.Build.Module.Import{
        .{ .name = "choir", .module = choir_module },
        .{ .name = "coremath", .module = coremath_module },
    };

    const church_module = b.createModule(
        module_options.createOptions(b, "choir/src/root.zig", &church_imports),
    );
    if (b.option([]const u8, "lean-include", "Lean's include directory, for the FFI shim")) |include| {
        church_module.addCSourceFile(.{
            .file = b.path("choir/ffi/church.c"),
            .flags = &.{
                "-std=c11",                             "-Wall",
                "-Wextra",                              "-Werror",
                "-Wno-error=gcc-install-dir-libstdcxx", "-fPIC",
            },
        });
        church_module.addIncludePath(.{ .cwd_relative = include });
        church_module.link_libc = true;
        church_module.pic = true;
        church_module.sanitize_c = .trap;
    }
    const church_library = b.addLibrary(.{
        .linkage = .static,
        .name = "reppl_church",
        .root_module = church_module,
    });
    church_library.bundle_compiler_rt = true;
    const church_step = b.step("church-lib", "Build the native church dialect archive");
    church_step.dependOn(&b.addInstallArtifact(church_library, .{}).step);

    const church_tests = if (ships(b, church_test_root))
        addChurchTests(b, module_options, &church_imports, target)
    else
        null;
    // The Lake checks run the Lean tests through the warning-policy driver and
    // count heartbeats through a development script. A release ships neither.
    const lake = if (ships(b, lean_test_root) and ships(b, heartbeat_driver))
        lake_build.register(b)
    else
        null;
    const cache_test = if (ships(b, cache_driver)) lake_build.cacheTest(b) else null;
    if (cache_test) |run| {
        b.step("cache-test", "Check the Lean cache runner against a recording lake").dependOn(
            &run.step,
        );
    }
    if (church_tests != null or lake != null or cache_test != null) {
        const check = b.step("test", "Check the RePPL libraries");
        if (cache_test) |run| check.dependOn(&run.step);
        if (lake) |registered| {
            check.dependOn(&registered.tests.step);
            // The session check follows the tests, so the lane's peak stays theirs.
            if (ships(b, session_driver)) {
                check.dependOn(&lake_build.sessionFigure(b, &registered.tests.step).step);
            }
        }
        if (church_tests) |run| check.dependOn(&run.step);
    }
    const registered = lake orelse return;
    addLeanChecks(b, registered);
    if (ships(b, church_lean_test_root)) addChoirLakeChecks(b, registered.warnings);
}

/// On x86_64 the native library and its tests require x86-64-v3, where
/// CORE-MATH's routines emit hardware FMA and roundsd instructions. An explicit
/// `-Dtarget` without `-Dcpu`, as the release check passes
/// `-Dtarget=x86_64-linux-musl`, otherwise defaults to baseline x86_64.
fn churchTarget(
    b: *std.Build,
    product: std.Build.ResolvedTarget,
) std.Build.ResolvedTarget {
    if (product.result.cpu.arch == .x86_64 and
        product.query.cpu_model == .determined_by_arch_os and
        !std.Target.x86.featureSetHas(product.result.cpu.features, .fma))
    {
        var query = product.query;
        query.cpu_model = .{ .explicit = &std.Target.x86.cpu.x86_64_v3 };
        return b.resolveTargetQuery(query);
    }
    return product;
}

/// The roots of the development checks. A release strips tests, benchmarks
/// and development drivers, and this graph declares no step whose root the
/// release leaves out, so the shipped graph names only files it carries.
const church_test_root = "choir/src/test.zig";
const lean_test_root = "Tests/Main.lean";
const heartbeat_driver = "dev/Heartbeats.sh";
const session_driver = "dev/Session.lean";
const cache_driver = "dev/Cache.sh";
const church_lean_test_root = "choir/ChurchTests/Main.lean";

/// Whether a development root ships. The configuration depends on the entries
/// of the root's nearest present directory, so adding or removing the root
/// configures the graph again. When no ancestor of a root exists below the
/// build root, the configure cache is poisoned and Zig reconfigures on every
/// run, because Zig 0.17 cannot record the build root itself as a configure
/// input under an absolute `--build-file`, which Lake's archive recipe passes.
fn ships(b: *std.Build, root: []const u8) bool {
    var directory = std.fs.path.dirname(root);
    while (directory) |present| : (directory = std.fs.path.dirname(present)) {
        b.root.access(b.graph.io, present, .{}) catch continue;
        b.dependOnDirectoryContents(b.path(present));
        break;
    } else b.graph.poisonCache();
    b.root.access(b.graph.io, root, .{}) catch return false;
    return true;
}

fn addChurchTests(
    b: *std.Build,
    module_options: build_api.ModuleOptions,
    church_imports: []const std.Build.Module.Import,
    target: std.Build.ResolvedTarget,
) *std.Build.Step.Run {
    const monte_carlo = @import("options.zig").monteCarlo(b);
    const church_test_module = b.createModule(
        module_options.createOptions(b, church_test_root, church_imports),
    );
    church_test_module.addImport("monte_carlo", monte_carlo);
    const church_tests = b.addTest(.{
        .root_module = church_test_module,
        .filters = build_api.focusedTestFilters(b),
    });
    const run_church_tests = b.addRunArtifact(church_tests);
    const church_test_step = b.step("church-test", "Check the native church dialect");
    church_test_step.dependOn(&run_church_tests.step);

    // The engine's executable-memory policy covers no process with Apple's hardened runtime.
    // This signs a copy of the one test that says so with that runtime, runs it, and requires
    // that it ran rather than skipped: the copy's own code-signing flags are what it reads.
    const hardened_tests = b.addTest(.{
        .name = "reppl_church_hardened_host_test",
        .root_module = church_test_module,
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

fn addChoirLakeChecks(b: *std.Build, warnings: lake_build.Warnings) void {
    const binding_probe_prepare = b.option(
        bool,
        "choir-binding-probe-prepare",
        "Prepare only Church and the capstone imports for the binding diagnostic",
    ) orelse false;
    const choir_arguments: []const []const u8 = if (binding_probe_prepare)
        &.{ "build", "Church", "Tests.TemplateCapstone" }
    else
        &.{"test"};
    const choir_lake_test = lake_build.command(b, "choir", warnings, choir_arguments);
    choir_lake_test.setEnvironmentVariable("LEAN_NUM_THREADS", "1");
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

    const finite_build = lake_build.command(b, "choir", warnings, &.{
        "build", "churchFiniteDifferential",
    });
    finite_build.setEnvironmentVariable("LEAN_NUM_THREADS", "1");
    b.step(
        "choir-finite-differential-build",
        "Build the finite native differential harness",
    ).dependOn(&finite_build.step);
    const finite_run = lake_build.command(b, "choir", warnings, &.{
        "exe", "churchFiniteDifferential", "--seed", "0x4e41544956454649",
    });
    finite_run.setEnvironmentVariable("LEAN_NUM_THREADS", "1");
    b.step("choir-finite-differential", "Check the fixed finite differential corpus").dependOn(
        &finite_run.step,
    );
}
