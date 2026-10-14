//! The Lean half of this graph: `lake -q build RePPL`, then `lake -q test`,
//! then a session check that captures the session figure from the built
//! library and compares it with the files on disk. A separate closure gate
//! builds every test module and the axiom audit.
//!
//! Warning-tolerant builds share machine-local artifacts through `build/cache`,
//! on Linux and Darwin. Lake 4.34.1 omits warning logs on fresh cache hits.
//! `-Dlean-warnings=fail` selects a cache-free sweep and Lake's `--wfail`.
//! `dev/Cache.sh` checks the script's leases, detachment, descriptor
//! publication and cancellation against a recording `lake`, with no Lean run.

const std = @import("std");

pub const Warnings = enum { tolerated, fail };

pub const Registration = struct {
    warnings: Warnings,
    library: *std.Build.Step.Run,
    tests: *std.Build.Step.Run,
    closure: *std.Build.Step.Run,
    adev_heartbeats: *std.Build.Step.Run,
};

pub const ChoirMonteCarlo = struct {
    plain: *std.Build.Step.Run,
    hoisting: *std.Build.Step.Run,
};

/// Lake may rebuild the executable's dependencies before running either mode.
pub fn registerChoirMonteCarlo(b: *std.Build, warnings: Warnings) ChoirMonteCarlo {
    const plain = choirMonteCarlo(b, warnings);
    const hoisting = choirMonteCarlo(b, warnings);
    hoisting.addArg("--check-hoisting");
    return .{ .plain = plain, .hoisting = hoisting };
}

fn choirMonteCarlo(b: *std.Build, warnings: Warnings) *std.Build.Step.Run {
    const run = command(b, "choir", warnings, &.{ "exe", "churchMonteCarlo" });
    run.setEnvironmentVariable("LEAN_NUM_THREADS", "1");
    run.has_side_effects = true;
    return run;
}

/// Each fixed source elaborates in its own process, outside its imports.
pub fn adevHeartbeats(b: *std.Build) *std.Build.Step.Run {
    const run = b.addSystemCommand(&.{ "lake", "env", "sh" });
    run.addFileArg(b.path("dev/Heartbeats.sh"));
    run.addArgs(&.{
        "RePPL/Ag/Continuous/ADEV/Dual.lean",
        "RePPL/Ag/Continuous/ADEV/PAP.lean",
        "RePPL/Ag/Continuous/ADEV/Rules.lean",
        "RePPL/Ag/Continuous/ADEV/Sound.lean",
        "RePPL/Ag/Continuous/ADEV/Plan.lean",
        "RePPL/Distributions/Normal/ADEV.lean",
        "Tests/ADEVPlan.lean",
        "Tests/TemplateCapstone.lean",
    });
    run.setCwd(b.path("."));
    run.setEnvironmentVariable("LEAN_NUM_THREADS", "1");
    run.has_side_effects = true;
    return run;
}

/// Captures Linkage's `inference` with `dev/Session.lean` and compares the
/// record and figure with those on disk. The capture imports the library's
/// modules, so it runs after `built`, a step that builds them.
pub fn sessionFigure(b: *std.Build, built: *std.Build.Step) *std.Build.Step.Run {
    const run = b.addSystemCommand(&.{ "lake", "env", "lean", "--run" });
    run.addFileArg(b.path("dev/Session.lean"));
    run.addArgs(&.{
        "RePPL/Examples/Linkage.lean",
        "inference",
        "docs/figures/session.json",
        "docs/figures/session.svg",
        "--check",
    });
    run.setCwd(b.path("."));
    run.setEnvironmentVariable("LEAN_NUM_THREADS", "1");
    run.has_side_effects = true;
    run.step.dependOn(built);
    return run;
}

pub const C2cHeartbeats = struct {
    first: *std.Build.Step.Run,
    second: *std.Build.Step.Run,
    regular: *std.Build.Step.Run,
};

/// The paired chunks share tooling while the regular fixture is candidate-only.
pub fn registerC2cHeartbeats(b: *std.Build) C2cHeartbeats {
    return .{
        .first = fixedHeartbeats(b, &.{
            "RePPL/Ag/Continuous/ADEV/Plan.lean",
            "RePPL/Ag/Continuous/ADEV/Rules.lean",
            "RePPL/Ag/Continuous/ADEV/Sound.lean",
            "RePPL/Ag/Continuous/ADEVSummary.lean",
            "RePPL/Ag/Continuous/Differentiation.lean",
            "RePPL/Ag/Continuous/Parameters.lean",
            "RePPL/Ag/Continuous/Registry.lean",
            "RePPL/Ag/Reflection/Standard.lean",
        }),
        .second = fixedHeartbeats(b, &.{
            "RePPL/Ag/Trace.lean",
            "../../verification/problib/Problib/Analysis/Real/Interchange.lean",
            "../../verification/problib/Problib/Analysis/Real/Leibniz.lean",
            "../../verification/problib/Problib/Analysis/Real/Sided.lean",
            "../../verification/problib/Problib/Inference/" ++
                "Derivative/Continuous/Estimate.lean",
            "../../verification/problib/Problib/Inference/" ++
                "Derivative/Continuous/Interchange.lean",
            "RePPL/Distributions/Normal/ADEV.lean",
            "Tests/TemplateCapstone.lean",
        }),
        .regular = fixedHeartbeats(b, &.{
            "Tests/ADEVTargetRegular.lean",
        }),
    };
}

/// The final common chunk also captures uniform and directional derivation consumers.
pub fn c2cHeartbeatsThird(b: *std.Build) *std.Build.Step.Run {
    return fixedHeartbeats(b, &.{
        "RePPL/Ag/Derive/ADEV.lean",
        "Tests/Positive.lean",
        "RePPL/Axioms.lean",
        "Tests/Axioms.lean",
        "Tests/ADEVUniform.lean",
        "Tests/DirectionalDerive.lean",
    });
}

fn fixedHeartbeats(
    b: *std.Build,
    comptime sources: []const []const u8,
) *std.Build.Step.Run {
    std.debug.assert(sources.len >= 1);
    std.debug.assert(sources.len <= 8);
    const run = b.addSystemCommand(&.{ "lake", "env", "sh" });
    run.addFileArg(b.path("dev/Heartbeats.sh"));
    run.addArgs(sources);
    run.setCwd(b.path("."));
    run.setEnvironmentVariable("LEAN_NUM_THREADS", "1");
    run.has_side_effects = true;
    return run;
}

/// Registers correctness roots and the independent fixed ADEV counter.
pub fn register(b: *std.Build) Registration {
    const warnings = warningPolicy(b);
    const library = command(b, ".", warnings, &.{ "build", "RePPL" });
    const tests = command(b, ".", warnings, &.{"test"});
    tests.step.dependOn(&library.step);
    const closure = command(b, ".", warnings, &.{ "build", "RePPLTests", "RePPLRunTests", "RePPL.Axioms" });
    for ([_]*std.Build.Step.Run{ library, tests, closure }) |run| {
        run.setEnvironmentVariable("LEAN_NUM_THREADS", "4");
    }
    const adev_heartbeats = adevHeartbeats(b);
    return .{
        .warnings = warnings,
        .library = library,
        .tests = tests,
        .closure = closure,
        .adev_heartbeats = adev_heartbeats,
    };
}

fn warningPolicy(b: *std.Build) Warnings {
    return b.option(
        Warnings,
        "lean-warnings",
        "Fail the Lake commands on Lean warnings (fail) or pass them (tolerated)",
    ) orelse .tolerated;
}

/// Runs `build/cache` against a recording `lake` in temporary trees. It
/// starts no Lean process, so it needs no Lake build first.
pub fn cacheTest(b: *std.Build) *std.Build.Step.Run {
    const run = b.addSystemCommand(&.{"sh"});
    run.addFileArg(b.path("dev/Cache.sh"));
    run.addFileInput(b.path("build/cache"));
    run.setCwd(b.path("."));
    run.has_side_effects = true;
    return run;
}

/// Every build entry point carries the same warning/cache policy.
pub fn command(
    b: *std.Build,
    directory: []const u8,
    warnings: Warnings,
    arguments: []const []const u8,
) *std.Build.Step.Run {
    std.debug.assert(directory.len != 0);
    std.debug.assert(arguments.len != 0);
    const run = b.addSystemCommand(&.{"sh"});
    run.addFileArg(b.path("build/cache"));
    run.addArgs(&.{ switch (warnings) {
        .tolerated => "run",
        .fail => "sweep",
    }, "--", "lake", "-q" });
    switch (warnings) {
        .tolerated => {},
        .fail => run.addArg("--wfail"),
    }
    run.addArgs(arguments);
    run.setCwd(b.path(directory));
    return run;
}

fn expectCachedCommand(
    run: *std.Build.Step.Run,
    mode: []const u8,
    arguments: []const []const u8,
) !void {
    try std.testing.expectEqual(6 + arguments.len, run.argv.items.len);
    try std.testing.expectEqualStrings("sh", run.argv.items[0].bytes);
    const script = run.argv.items[1].lazy_path.lazy_path.src_path.sub_path;
    try std.testing.expectEqualStrings("build/cache", script);
    const prefix = [_][]const u8{ mode, "--", "lake", "-q" };
    for (prefix, run.argv.items[2..6]) |expected, actual| {
        try std.testing.expectEqualStrings(expected, actual.bytes);
    }
    for (arguments, run.argv.items[6..]) |expected, actual| {
        try std.testing.expectEqualStrings(expected, actual.bytes);
    }
}
