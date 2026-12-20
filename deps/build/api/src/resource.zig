const std = @import("std");

pub const Class = enum {
    ordinary,
    heavy,
};

pub const Runner = struct {
    launcher: std.Build.LazyPath,
    class: Class,
};

pub fn addRun(b: *std.Build, runner: Runner) *std.Build.Step.Run {
    const run = addReporter(b, runner.launcher);
    run.addArgs(&.{ "run", @tagName(runner.class), "--local", "--" });
    return run;
}

pub fn addReporter(
    b: *std.Build,
    launcher: std.Build.LazyPath,
) *std.Build.Step.Run {
    const run = b.addSystemCommand(&.{"sh"});
    run.addFileArg(launcher);
    return run;
}
