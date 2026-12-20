const std = @import("std");
const builtin = @import("builtin");
const sys = @import("sys");
const disk_cache = @import("disk_cache.zig");

pub const PipeRunError = error{
    CompilerUnavailable,
    BufferTooSmall,
    ProcessFailed,
};

pub const PipeRunResult = struct {
    exit_code: u8,
    stdout_len: usize,
};

const host_posix = builtin.os.tag == .linux or builtin.os.tag.isDarwin();

pub fn runPipeProcess(
    argv: []const []const u8,
    stdin_bytes: []const u8,
    stdout_buf: ?[]u8,
    stderr_buf: ?[]u8,
    stderr_len: *usize,
) PipeRunError!PipeRunResult {
    stderr_len.* = 0;
    if (comptime !host_posix) return error.CompilerUnavailable;

    var spawn_buf: [65536]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(&spawn_buf);
    var spawn_io = std.Io.Threaded.init(fba.allocator(), .{
        .environ = disk_cache.currentEnviron(),
    });
    defer spawn_io.deinit();
    const io = spawn_io.io();
    var child = std.process.spawn(io, .{
        .argv = argv,
        .stdin = .pipe,
        .stdout = .pipe,
        .stderr = .pipe,
    }) catch return error.CompilerUnavailable;
    var waited = false;
    defer if (!waited) child.kill(io);

    const stdin_fd: sys.fd.Descriptor = child.stdin.?.handle;
    const stdout_fd: sys.fd.Descriptor = child.stdout.?.handle;
    const stderr_fd: sys.fd.Descriptor = child.stderr.?.handle;
    sys.fd.setNonBlocking(stdin_fd) catch return error.ProcessFailed;
    sys.fd.setNonBlocking(stdout_fd) catch return error.ProcessFailed;
    sys.fd.setNonBlocking(stderr_fd) catch return error.ProcessFailed;

    var stdin_open = true;
    var stdout_open = true;
    var stderr_open = true;
    var stdin_off: usize = 0;
    var stdout_off: usize = 0;
    var stdout_overflow = false;
    var stderr_off: usize = 0;
    var drain: [4096]u8 = undefined;

    if (stdin_bytes.len == 0) {
        child.stdin.?.close(io);
        child.stdin = null;
        stdin_open = false;
    }

    while (stdin_open or stdout_open or stderr_open) {
        var pfds: [3]sys.poll.Descriptor = undefined;
        var kinds: [3]u8 = undefined;
        var count: usize = 0;
        if (stdin_open) {
            pfds[count] = .{ .fd = stdin_fd, .events = sys.poll.Event.output, .revents = 0 };
            kinds[count] = 0;
            count += 1;
        }
        if (stdout_open) {
            pfds[count] = .{ .fd = stdout_fd, .events = sys.poll.Event.input, .revents = 0 };
            kinds[count] = 1;
            count += 1;
        }
        if (stderr_open) {
            pfds[count] = .{ .fd = stderr_fd, .events = sys.poll.Event.input, .revents = 0 };
            kinds[count] = 2;
            count += 1;
        }
        _ = sys.poll.wait(pfds[0..count], -1) catch return error.ProcessFailed;

        for (pfds[0..count], kinds[0..count]) |pfd, kind| {
            if (pfd.revents == 0) continue;
            if (kind == 0) {
                const closed_mask = sys.poll.Event.error_condition | sys.poll.Event.hangup | sys.poll.Event.invalid;
                if ((pfd.revents & closed_mask) != 0) {
                    child.stdin.?.close(io);
                    child.stdin = null;
                    stdin_open = false;
                    continue;
                }
                const n = sys.fd.write(stdin_fd, stdin_bytes[stdin_off..]) catch |err| switch (err) {
                    error.WouldBlock => continue,
                    else => {
                        child.stdin.?.close(io);
                        child.stdin = null;
                        stdin_open = false;
                        continue;
                    },
                };
                stdin_off += n;
                if (stdin_off >= stdin_bytes.len) {
                    child.stdin.?.close(io);
                    child.stdin = null;
                    stdin_open = false;
                }
            } else if (kind == 1) {
                if (stdout_buf) |sbuf| {
                    if (!stdout_overflow and stdout_off < sbuf.len) {
                        const n = sys.fd.read(stdout_fd, sbuf[stdout_off..]) catch |err| switch (err) {
                            error.WouldBlock => continue,
                            else => {
                                stdout_open = false;
                                continue;
                            },
                        };
                        if (n == 0) {
                            stdout_open = false;
                        } else {
                            stdout_off += n;
                        }
                    } else {
                        const n = sys.fd.read(stdout_fd, &drain) catch |err| switch (err) {
                            error.WouldBlock => continue,
                            else => {
                                stdout_open = false;
                                continue;
                            },
                        };
                        if (n == 0) {
                            stdout_open = false;
                        } else {
                            stdout_overflow = true;
                        }
                    }
                } else {
                    const n = sys.fd.read(stdout_fd, &drain) catch |err| switch (err) {
                        error.WouldBlock => continue,
                        else => {
                            stdout_open = false;
                            continue;
                        },
                    };
                    if (n == 0) stdout_open = false;
                }
            } else {
                const n = sys.fd.read(stderr_fd, &drain) catch |err| switch (err) {
                    error.WouldBlock => continue,
                    else => {
                        stderr_open = false;
                        continue;
                    },
                };
                if (n == 0) {
                    stderr_open = false;
                } else if (stderr_buf) |ebuf| {
                    if (stderr_off < ebuf.len) {
                        const take = @min(n, ebuf.len - stderr_off);
                        @memcpy(ebuf[stderr_off..][0..take], drain[0..take]);
                        stderr_off += take;
                    }
                }
            }
        }
    }

    const term = child.wait(io) catch return error.ProcessFailed;
    waited = true;
    stderr_len.* = stderr_off;
    const exit_code: u8 = switch (term) {
        .exited => |code| code,
        else => 255,
    };
    if (exit_code == 0 and stdout_overflow) return error.BufferTooSmall;
    return .{
        .exit_code = exit_code,
        .stdout_len = stdout_off,
    };
}
