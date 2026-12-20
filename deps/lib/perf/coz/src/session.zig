const std = @import("std");
const sys = @import("sys");

const debug_info = @import("debug.zig");
const profile_file = @import("file.zig");
const profiler = @import("profiler.zig");
const runtime_mod = @import("runtime.zig");
const sampler = @import("sampler.zig");

pub const output_env_var = "TINY_COZ_OUTPUT";
pub const default_output_path = "profile.coz.jsonl";

pub const CliArg = struct {
    output_path: []const u8,
    consumed: usize,
};

pub const SessionOptions = struct {
    sampler_options: sampler.Options = .{},
    install_signal_handler: bool = true,
    start_current_thread: bool = true,
    observe_threads: bool = true,
    start_experiment_worker: bool = true,
    experiment_step_options: profiler.ExperimentStepOptions = .{},
    experiment_duration_ns: ?u64 = null,
    source_scope: debug_info.Scope = .{},
    resolve_sample_locations: bool = true,
};

pub fn parseCliArg(args: []const []const u8, index: usize) ?CliArg {
    if (index >= args.len) return null;
    const arg = args[index];
    if (std.mem.eql(u8, arg, "--coz")) {
        if (index + 1 < args.len and args[index + 1].len != 0 and !std.mem.startsWith(u8, args[index + 1], "-")) {
            return .{
                .output_path = args[index + 1],
                .consumed = 2,
            };
        }
        return .{
            .output_path = default_output_path,
            .consumed = 1,
        };
    }
    const prefix = "--coz=";
    if (std.mem.startsWith(u8, arg, prefix)) {
        const path = arg[prefix.len..];
        return .{
            .output_path = if (path.len != 0) path else default_output_path,
            .consumed = 1,
        };
    }
    return null;
}

pub fn outputPathFromEnv(environ: ?*const std.process.Environ.Map) ?[]const u8 {
    const raw = if (environ) |env|
        env.get(output_env_var)
    else
        sys.env.getConstant(output_env_var);
    const value = raw orelse return null;
    if (value.len == 0) return null;
    return value;
}

pub fn outputPathFromArgsOrEnv(
    args: []const []const u8,
    environ: ?*const std.process.Environ.Map,
) ?[]const u8 {
    var selected: ?[]const u8 = null;
    var index: usize = 0;
    while (index < args.len) {
        if (parseCliArg(args, index)) |parsed| {
            selected = parsed.output_path;
            index += parsed.consumed;
        } else {
            index += 1;
        }
    }
    if (selected != null) return selected;
    return outputPathFromEnv(environ);
}

pub const Session = struct {
    file: profile_file.Writer = .{},
    runtime: runtime_mod.Runtime = .{},
    active: bool = false,

    pub fn startPath(
        self: *Session,
        allocator: std.mem.Allocator,
        path: []const u8,
        options: SessionOptions,
    ) !bool {
        if (self.active) return error.RuntimeAlreadyStarted;
        if (std.fs.path.dirname(path)) |dir| {
            if (dir.len != 0) {
                try sys.fs.cwd().createDirPath(sys.fs.debugIo(), dir);
            }
        }
        try self.file.open(path);
        const started = self.runtime.startIfAvailable(allocator, .{
            .sampler_options = options.sampler_options,
            .install_signal_handler = options.install_signal_handler,
            .start_current_thread = options.start_current_thread,
            .observe_threads = options.observe_threads,
            .profile_writer = self.file.interface(),
            .start_experiment_worker = options.start_experiment_worker,
            .experiment_step_options = options.experiment_step_options,
            .experiment_duration_ns = options.experiment_duration_ns,
            .source_scope = options.source_scope,
            .resolve_sample_locations = options.resolve_sample_locations,
        }) catch |err| {
            self.file.close();
            return err;
        };
        if (!started) {
            self.file.close();
            return false;
        }
        self.active = true;
        return true;
    }

    pub fn startFromEnv(
        self: *Session,
        allocator: std.mem.Allocator,
        environ: ?*const std.process.Environ.Map,
        options: SessionOptions,
    ) !bool {
        const path = outputPathFromEnv(environ) orelse return false;
        return self.startPath(allocator, path, options);
    }

    pub fn startFromArgsOrEnv(
        self: *Session,
        allocator: std.mem.Allocator,
        args: []const []const u8,
        environ: ?*const std.process.Environ.Map,
        options: SessionOptions,
    ) !bool {
        const path = outputPathFromArgsOrEnv(args, environ) orelse return false;
        return self.startPath(allocator, path, options);
    }

    pub fn stop(self: *Session) !void {
        if (!self.active) return;
        self.active = false;
        var first_error: ?anyerror = null;
        self.runtime.stop() catch |err| {
            first_error = err;
        };
        self.file.finish() catch |err| {
            if (first_error == null) first_error = err;
        };
        if (first_error) |err| return err;
    }

    pub fn deinit(self: *Session) void {
        self.stop() catch {};
    }
};
