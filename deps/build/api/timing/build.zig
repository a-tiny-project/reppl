const std = @import("std");

const balance = @import("balance.zig");
const command = @import("command.zig");
const options = @import("options.zig");
const environment = @import("../src/environment/root.zig");
const keyed = @import("../src/invocation/root.zig").environment;

pub const receipt_directory_option = options.directory_option;
pub const receipt_token_option = options.token_option;
pub const receipt_directory_environment = options.directory_environment;
pub const receipt_token_environment = options.token_environment;
pub const shard_count_environment = options.shard_count_environment;

pub const TestTimeout = struct {
    milliseconds: u64 = 0,
    exceptions: bool = false,

    pub const qualification_ms: u64 = 120000;
    pub const supportedOn = options.deadlinesSupportedOn;

    pub const Exception = struct {
        name: []const u8,
        milliseconds: u64,
    };

    pub fn read(b: *std.Build) TestTimeout {
        const text = b.option([]const u8, "timing-test-timeout-ms", "Awake deadline for each test including teardown, in milliseconds (0 disables)") orelse "0";
        const required = b.option(bool, "timing-test-timeout-required", "Require the 120000 ms qualification deadline") orelse false;
        const exceptions = b.option(bool, "timing-test-deadline-exceptions", "Give each listed test its own deadline beside the 120000 ms default; refused in a qualification build") orelse false;
        const milliseconds = command.timeoutValue(text) catch |err|
            std.debug.panic("invalid timing-test-timeout-ms: {s}", .{@errorName(err)});
        validate(milliseconds, required, exceptions) catch |err| switch (err) {
            error.RequiredTestTimeout => std.debug.panic("qualification requires timing-test-timeout-ms=120000", .{}),
            error.ExceptionsRequireDefault => std.debug.panic("timing-test-deadline-exceptions requires timing-test-timeout-ms=120000", .{}),
            error.QualificationRefusesExceptions => std.debug.panic("timing-test-timeout-required refuses timing-test-deadline-exceptions: qualification certifies one deadline for every test", .{}),
        };
        return .{ .milliseconds = milliseconds, .exceptions = exceptions };
    }

    pub fn apply(self: TestTimeout, b: *std.Build, run: *std.Build.Step.Run) void {
        std.debug.assert(run.stdio != .zig_test);
        run.addArg(b.fmt("{s}={d}", .{ command.timeout_flag, self.milliseconds }));
    }

    pub fn except(self: TestTimeout, b: *std.Build, run: *std.Build.Step.Run, exception: Exception) void {
        if (!self.exceptions) return;
        std.debug.assert(self.milliseconds == qualification_ms);
        std.debug.assert(exception.milliseconds > self.milliseconds);
        std.debug.assert(exception.milliseconds <= command.deadline_max_ms);
        run.addArg(b.fmt("{s}={d}={s}", .{ command.deadline_flag, exception.milliseconds, exception.name }));
    }

    fn validate(milliseconds: u64, required: bool, exceptions: bool) !void {
        if (required and exceptions) return error.QualificationRefusesExceptions;
        if (required and milliseconds != qualification_ms) return error.RequiredTestTimeout;
        if (exceptions and milliseconds != qualification_ms) return error.ExceptionsRequireDefault;
    }
};

pub fn addFocusedRun(
    b: *std.Build,
    run: *std.Build.Step.Run,
    output_name: []const u8,
) std.Build.LazyPath {
    environment.set(run, options.supervised_environment, "1");
    environment.set(
        run,
        options.supervisor_deadline_environment,
        b.fmt("{d}", .{options.supervised_deadline_ms}),
    );
    environment.set(
        run,
        options.supervisor_heartbeat_environment,
        b.fmt("{d}", .{options.supervised_heartbeat_ms}),
    );
    environment.set(run, "TINY_TIMING_RUNNER_REPORT", "0");
    run.stdio = .inherit;
    run.addArg(command.supervised_receipts_flag);
    return run.addOutputDirectoryArg(output_name);
}

pub const cached_run_path = "/usr/bin:/bin";

const cached_runner_environment = keyed.timing_runner;

const uncached_runner_environment = keyed.timing_supervision;

comptime {
    for ([_][]const u8{
        options.directory_environment,
        options.token_environment,
        options.shard_count_environment,
        options.shard_index_environment,
        options.external_shard_environment,
        options.supervised_environment,
        options.supervisor_child_environment,
        options.supervisor_order_environment,
        options.supervisor_deadline_environment,
        options.supervisor_heartbeat_environment,
    }) |name| {
        for (uncached_runner_environment) |listed| {
            if (std.mem.eql(u8, listed, name)) break;
        } else @compileError(name ++ " is read at configure time but not keyed");
    }
}

pub const CachedRunInput = struct {
    path: []const u8,
    source: std.Build.LazyPath,
};

pub const CachedRunOptions = struct {
    cwd: []const u8,
    inputs: []const CachedRunInput = &.{},
    environment: []const []const u8 = &.{},
    tree: TreeStore = .disk,
};

pub const TreeStore = enum { disk, memory };

pub fn addCachedRun(
    b: *std.Build,
    run: *std.Build.Step.Run,
    run_options: CachedRunOptions,
) ?std.Build.LazyPath {
    std.debug.assert(run.stdio == .infer_from_args);
    for (uncached_runner_environment) |name| {
        if (b.graph.environ_map.get(name) != null) {
            run.has_side_effects = true;
            return null;
        }
    }
    run.clearEnvironment();
    environment.set(run, "PATH", cached_run_path);
    environment.set(
        run,
        keyed.timing_color,
        b.graph.environ_map.get(keyed.timing_color) orelse "0",
    );
    for (cached_runner_environment) |name| copyEnvironment(b, run, name);
    for (run_options.environment) |name| copyEnvironment(b, run, name);
    _ = run.addPrefixedOutputDirectoryArg(command.tree_flag ++ "=", "tree");
    run.addArg(b.fmt("{s}={s}", .{ command.cwd_flag, run_options.cwd }));
    if (run_options.tree == .memory) run.addArg(command.tree_store_flag ++ "=memory");
    for (run_options.inputs) |input| {
        const flag = b.fmt("{s}={s}=", .{ command.input_flag, input.path });
        run.addPrefixedFileArg(flag, input.source);
    }
    return run.captureStdErr(.{ .basename = "report.txt" });
}

fn copyEnvironment(b: *std.Build, run: *std.Build.Step.Run, name: []const u8) void {
    const inherited = b.graph.environ_map.get(name) orelse return;
    environment.set(run, name, inherited);
}

pub const ShardedRunOptions = struct {
    timeout: TestTimeout = .{},
    cached: ?CachedRunOptions,
    shards: u32,
    weights: std.Build.LazyPath,
    shard_rss: usize,
    merge_source: std.Build.LazyPath,
    maximum_binary_bytes: ?u64 = null,
};

pub const ShardedRun = struct {
    shard_runs: []const *std.Build.Step.Run,
    merge_run: *std.Build.Step.Run,
    merge_compile: *std.Build.Step.Compile,
    report: std.Build.LazyPath,
    weights: std.Build.LazyPath,
    shard_reports: []const ?std.Build.LazyPath,
};

pub fn addShardedRun(
    b: *std.Build,
    compile: *std.Build.Step.Compile,
    run_options: ShardedRunOptions,
) ShardedRun {
    std.debug.assert(run_options.shards > 0);
    std.debug.assert(run_options.shards <= balance.max_shards);
    std.debug.assert(run_options.shard_rss > 0);
    const merge = b.addExecutable(.{
        .name = "timing-merge",
        .root_module = b.createModule(.{
            .root_source_file = run_options.merge_source,
            .target = b.graph.host,
            .optimize = .Debug,
        }),
    });
    const merged = b.addRunArtifact(merge);
    merged.setName(b.fmt("merge {s} shards", .{compile.name}));
    merged.step.max_rss = merge_rss;
    merged.addArg("--weights");
    merged.addFileArg(run_options.weights);
    merged.addArg("--report");
    const report = merged.addOutputFileArg("report.txt");
    merged.addArg("--table");
    const table = merged.addOutputFileArg("weights.tsv");
    const shard_reports = b.allocator.alloc(?std.Build.LazyPath, run_options.shards) catch
        @panic("OOM");
    const shard_runs = b.allocator.alloc(*std.Build.Step.Run, run_options.shards) catch @panic("OOM");
    for (shard_reports, shard_runs, 0..) |*shard_report, *shard_run, index| {
        const run = b.addRunArtifact(compile);
        shard_run.* = run;
        run.setName(b.fmt("{s} shard {d}/{d}", .{ compile.name, index + 1, run_options.shards }));
        run_options.timeout.apply(b, run);
        shard_report.* = if (run_options.cached) |cached| addCachedRun(b, run, cached) else null;
        if (run_options.cached == null) {
            run.has_side_effects = true;
            run.expectExitCode(0);
        }
        environment.set(run, options.external_shard_environment, "1");
        environment.set(
            run,
            options.shard_count_environment,
            b.fmt("{d}", .{run_options.shards}),
        );
        environment.set(run, options.shard_index_environment, b.fmt("{d}", .{index}));
        run.addPrefixedFileArg(command.weights_flag ++ "=", run_options.weights);
        if (run_options.maximum_binary_bytes) |bytes| {
            run.addArg(b.fmt("{s}={d}", .{ command.binary_limit_flag, bytes }));
        }
        merged.addFileArg(run.addPrefixedOutputFileArg(command.rows_flag ++ "=", "rows.tsv"));
        run.step.max_rss = run_options.shard_rss;
    }
    return .{ .report = report, .weights = table, .shard_reports = shard_reports, .shard_runs = shard_runs, .merge_run = merged, .merge_compile = merge };
}

const merge_rss: usize = 256 * 1024 * 1024;
