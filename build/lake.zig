const std = @import("std");
const build_api = @import("build_api");

pub const Warnings = enum { tolerated, fail };

pub const Registration = struct {
    library: *std.Build.Step.Run,
    tests: *std.Build.Step.Run,
    closure: *std.Build.Step.Run,
    adev_heartbeats: *std.Build.Step.Run,
};

pub const ChoirMonteCarlo = struct {
    plain: *std.Build.Step.Run,
    hoisting: *std.Build.Step.Run,
};

pub fn registerChoirMonteCarlo(b: *std.Build, warnings: Warnings) ChoirMonteCarlo {
    const plain = choirMonteCarlo(b, warnings);
    const hoisting = choirMonteCarlo(b, warnings);
    hoisting.addArg("--check-hoisting");
    return .{ .plain = plain, .hoisting = hoisting };
}

fn choirMonteCarlo(b: *std.Build, warnings: Warnings) *std.Build.Step.Run {
    const run = command(b, "runtime/church", warnings, &.{ "exe", "churchMonteCarlo" });
    build_api.environment.set(run, "LEAN_NUM_THREADS", "1");
    run.has_side_effects = true;
    return run;
}

pub fn adevHeartbeats(b: *std.Build) *std.Build.Step.Run {
    const run = leased(b, &.{ "env", "sh" });
    run.addFileArg(b.path("dev/tools/Heartbeats/run"));
    run.addArgs(&.{
        "RePPL/Inference/ADEV/Dual.lean",
        "RePPL/Inference/ADEV/PAP.lean",
        "RePPL/Inference/ADEV/Rules.lean",
        "RePPL/Inference/ADEV/Sound.lean",
        "RePPL/Inference/ADEV/Plan.lean",
        "RePPL/Inference/ADEV/Distributions/Normal.lean",
        "Tests/Inference/ADEV/Plan.lean",
        "Tests/Inference/SMC/Capstone.lean",
    });
    run.setCwd(b.path("."));
    build_api.environment.set(run, "LEAN_NUM_THREADS", "1");
    run.has_side_effects = true;
    return run;
}

pub fn sessionFigure(b: *std.Build, built: *std.Build.Step) *std.Build.Step.Run {
    const run = leased(b, &.{ "env", "lean", "--run" });
    run.addFileArg(b.path("dev/figures/Session/Main.lean"));
    run.addArgs(&.{
        "Examples/Linkage.lean",
        "inference",
        "dev/figures/Session/session.json",
        "dev/figures/Session/session.svg",
        "--check",
    });
    run.setCwd(b.path("."));
    build_api.environment.set(run, "LEAN_NUM_THREADS", "1");
    run.has_side_effects = true;
    run.step.dependOn(built);
    return run;
}

pub const C2cHeartbeats = struct {
    first: *std.Build.Step.Run,
    second: *std.Build.Step.Run,
    regular: *std.Build.Step.Run,
};

pub fn registerC2cHeartbeats(b: *std.Build) C2cHeartbeats {
    return .{
        .first = fixedHeartbeats(b, &.{
            "RePPL/Inference/ADEV/Plan.lean",
            "RePPL/Inference/ADEV/Rules.lean",
            "RePPL/Inference/ADEV/Sound.lean",
            "RePPL/Inference/ADEV/Summary.lean",
            "RePPL/Inference/ADEV/Requests/Directional.lean",
            "RePPL/Inference/ADEV/Requests/Parameters.lean",
            "RePPL/Inference/Density/Registry.lean",
        }),
        .second = fixedHeartbeats(b, &.{
            "RePPL/Inference/Derive/Trace.lean",
            "proofs/probability/Probability/Analysis/Real/Interchange.lean",
            "proofs/probability/Probability/Analysis/Real/Leibniz.lean",
            "proofs/probability/Probability/Analysis/Real/Sided.lean",
            "proofs/probability/Probability/Inference/" ++
                "Derivative/Continuous/Estimate.lean",
            "proofs/probability/Probability/Inference/" ++
                "Derivative/Continuous/Interchange.lean",
            "RePPL/Inference/ADEV/Distributions/Normal.lean",
            "Tests/Inference/SMC/Capstone.lean",
        }),
        .regular = fixedHeartbeats(b, &.{
            "Tests/Inference/ADEV/TargetRegular.lean",
        }),
    };
}

pub fn c2cHeartbeatsThird(b: *std.Build) *std.Build.Step.Run {
    return fixedHeartbeats(b, &.{
        "RePPL/Inference/Derive/ADEV.lean",
        "Tests/Inference/Requests/Derivative/Positive.lean",
        "Tests/Inference/ADEV/Rules/Uniform.lean",
        "Tests/Inference/Derive/Continuous/Directional.lean",
    });
}

fn fixedHeartbeats(
    b: *std.Build,
    comptime sources: []const []const u8,
) *std.Build.Step.Run {
    std.debug.assert(sources.len >= 1);
    std.debug.assert(sources.len <= 8);
    const run = leased(b, &.{ "env", "sh" });
    run.addFileArg(b.path("dev/tools/Heartbeats/run"));
    run.addArgs(sources);
    run.setCwd(b.path("."));
    build_api.environment.set(run, "LEAN_NUM_THREADS", "1");
    run.has_side_effects = true;
    return run;
}

pub fn register(b: *std.Build, warnings: Warnings) Registration {
    const library = command(b, ".", warnings, &.{ "build", "RePPL" });
    const tests = command(b, ".", warnings, &.{"test"});
    tests.step.dependOn(&library.step);
    const closure = command(b, ".", warnings, &.{ "build", "RePPLTests", "RePPLRunTests" });
    for ([_]*std.Build.Step.Run{ library, tests, closure }) |run| {
        build_api.environment.set(run, "LEAN_NUM_THREADS", "4");
    }
    const adev_heartbeats = adevHeartbeats(b);
    return .{
        .library = library,
        .tests = tests,
        .closure = closure,
        .adev_heartbeats = adev_heartbeats,
    };
}

pub fn warningPolicy(b: *std.Build) Warnings {
    return b.option(
        Warnings,
        "lean-warnings",
        "Fail the Lake commands on Lean warnings (fail) or pass them (tolerated)",
    ) orelse .tolerated;
}

const runner: ?[]const u8 = null;

fn lake(b: *std.Build, mode: []const u8) *std.Build.Step.Run {
    const path = runner orelse return b.addSystemCommand(&.{"lake"});
    const run = b.addSystemCommand(&.{"sh"});
    run.addFileArg(b.path(path));
    run.addArgs(&.{ mode, "--", "lake" });
    return run;
}

fn leased(b: *std.Build, arguments: []const []const u8) *std.Build.Step.Run {
    std.debug.assert(arguments.len != 0);
    const run = lake(b, "off");
    run.addArgs(arguments);
    return run;
}

pub fn command(
    b: *std.Build,
    directory: []const u8,
    warnings: Warnings,
    arguments: []const []const u8,
) *std.Build.Step.Run {
    std.debug.assert(directory.len != 0);
    std.debug.assert(arguments.len != 0);
    const run = lake(b, switch (warnings) {
        .tolerated => "run",
        .fail => "sweep",
    });
    run.addArg("-q");
    switch (warnings) {
        .tolerated => {},
        .fail => run.addArg("--wfail"),
    }
    run.addArgs(arguments);
    run.setCwd(b.path(directory));
    return run;
}

const Dependencies = struct {
    steps: [4]*std.Build.Step = undefined,
    len: usize = 0,
};

fn dependencies(run: *std.Build.Step.Run) Dependencies {
    var result: Dependencies = .{};
    for (run.step.dependencies.items) |dependency| {
        if (build_api.environment.isLauncher(dependency)) continue;
        std.debug.assert(result.len < result.steps.len);
        result.steps[result.len] = dependency;
        result.len += 1;
    }
    return result;
}

fn leasedCommand(run: *std.Build.Step.Run) ![]const std.Build.Step.Run.Arg {
    const argv = build_api.environment.command(run);
    try std.testing.expect(argv.len > 5);
    try std.testing.expectEqualStrings("sh", argv[0].bytes);
    try std.testing.expectEqualStrings(runner.?, argv[1].lazy_path.lazy_path.src_path.sub_path);
    for ([_][]const u8{ "off", "--", "lake" }, argv[2..5]) |expected, actual| {
        try std.testing.expectEqualStrings(expected, actual.bytes);
    }
    return argv[5..];
}

fn expectCachedCommand(
    run: *std.Build.Step.Run,
    mode: []const u8,
    arguments: []const []const u8,
) !void {
    const argv = build_api.environment.command(run);
    try std.testing.expectEqual(6 + arguments.len, argv.len);
    try std.testing.expectEqualStrings("sh", argv[0].bytes);
    const script = argv[1].lazy_path.lazy_path.src_path.sub_path;
    try std.testing.expectEqualStrings(runner.?, script);
    const prefix = [_][]const u8{ mode, "--", "lake", "-q" };
    for (prefix, argv[2..6]) |expected, actual| {
        try std.testing.expectEqualStrings(expected, actual.bytes);
    }
    for (arguments, argv[6..]) |expected, actual| {
        try std.testing.expectEqualStrings(expected, actual.bytes);
    }
}
