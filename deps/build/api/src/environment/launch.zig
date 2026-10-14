//! Runs a command with named environment variables set or removed.
//!
//! `launch [NAME=value]... [--unset=NAME]... -- command [argument]...`
//!
//! A Run step that stores an environment map replays the whole configure-time environment
//! on a configuration cache hit. A step that puts this program first stores only the named
//! pairs, as arguments, and inherits everything else from the build that runs it.
const std = @import("std");

pub const separator = "--";
pub const unset_flag = "--unset=";

const usage_status = 2;
const not_executed_status = 126;

pub fn main(init: std.process.Init) u8 {
    const arguments = init.minimal.args.toSlice(init.arena.allocator()) catch
        return fail(init.io, usage_status, "arguments are unavailable", "");
    const command = apply(init.environ_map, arguments[1..]) catch |err| return switch (err) {
        error.OutOfMemory => fail(init.io, usage_status, "out of memory", ""),
        error.MissingCommand => fail(init.io, usage_status, "no command follows", separator),
        error.InvalidAssignment => fail(init.io, usage_status, "an argument is not", "NAME=value"),
    };
    const err = std.process.replace(init.io, .{ .argv = command, .environ_map = init.environ_map });
    return fail(init.io, not_executed_status, @errorName(err), command[0]);
}

/// Applies the leading assignments to `environment` and returns the command after `--`.
pub fn apply(
    environment: *std.process.Environ.Map,
    arguments: []const []const u8,
) error{ OutOfMemory, MissingCommand, InvalidAssignment }![]const []const u8 {
    for (arguments, 0..) |argument, index| {
        if (std.mem.eql(u8, argument, separator)) {
            if (index + 1 == arguments.len) return error.MissingCommand;
            return arguments[index + 1 ..];
        }
        if (std.mem.startsWith(u8, argument, unset_flag)) {
            _ = environment.swapRemove(argument[unset_flag.len..]);
            continue;
        }
        const split = std.mem.indexOfScalar(u8, argument, '=') orelse
            return error.InvalidAssignment;
        if (split == 0 or argument[0] == '-') return error.InvalidAssignment;
        try environment.put(argument[0..split], argument[split + 1 ..]);
    }
    return error.MissingCommand;
}

fn fail(io: std.Io, status: u8, message: []const u8, subject: []const u8) u8 {
    var buffer: [512]u8 = undefined;
    var writer = std.Io.File.stderr().writer(io, &buffer);
    writer.interface.print("build environment launcher: {s} {s}\n", .{ message, subject }) catch {};
    writer.interface.flush() catch {};
    return status;
}
