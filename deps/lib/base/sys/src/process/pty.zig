const std = @import("std");
const builtin = @import("builtin");

const capabilities = @import("../rt/capabilities.zig");
const fd = @import("../fs/fd.zig");
const ioccom = @import("../rt/ioccom.zig");
const signal = @import("signal.zig");
const linux = std.os.linux;
const native_os = builtin.os.tag;
const posix = std.posix;

extern fn posix_openpt(flags: c_int) c_int;

pub const required_capabilities = switch (native_os) {
    .linux => capabilities.noLibc(&.{ .descriptors, .terminal }),
    else => capabilities.host(&.{ .descriptors, .terminal }),
};

pub const Pair = struct {
    master: fd.Descriptor,
    slave: fd.Descriptor,

    pub fn close(self: Pair) void {
        fd.close(self.slave);
        fd.close(self.master);
    }
};

pub fn open() !Pair {
    return switch (native_os) {
        .linux => openLinux(),
        .freebsd => openFreeBsd(),
        .ios, .macos, .tvos, .visionos, .watchos => openDarwin(),
        else => error.UnsupportedPlatform,
    };
}

pub fn isSupported() bool {
    return native_os == .linux or native_os == .freebsd or isDarwin();
}

pub const ProcessId = posix.pid_t;

pub const Program = struct {
    path: [*:0]const u8,
    argv: [*:null]const ?[*:0]const u8,
    envp: [*:null]const ?[*:0]const u8,
    cwd: ?[*:0]const u8 = null,
};

pub const SpawnError = error{
    UnsupportedPlatform,
    SystemResources,
    ForkFailed,
    PipeFailed,
    ProcessFdQuotaExceeded,
    SystemFdQuotaExceeded,
    SessionFailed,
    ControllingTerminalFailed,
    DescriptorFailed,
    DirectoryFailed,
    FileNotFound,
    AccessDenied,
    NotExecutable,
    ExecFailed,
    ReportLost,
};

const Step = enum(u8) { session, terminal, descriptor, directory, exec };

const reset_signals = [_]signal.RawSignal{
    .HUP,  .INT,  .QUIT, .PIPE, .ALRM, .TERM,  .CHLD, .CONT,
    .TSTP, .TTIN, .TTOU, .USR1, .USR2, .WINCH,
};

pub fn spawn(slave: fd.Descriptor, program: Program) SpawnError!ProcessId {
    if (comptime !isSupported()) return error.UnsupportedPlatform;
    const report = fd.pipeWithOptions(.{ .close_on_exec = true }) catch |err| return switch (err) {
        error.ProcessFdQuotaExceeded => error.ProcessFdQuotaExceeded,
        error.SystemFdQuotaExceeded => error.SystemFdQuotaExceeded,
        else => error.PipeFailed,
    };
    var report_open = true;
    defer fd.close(report[0]);
    defer if (report_open) fd.close(report[1]);
    const forked = posix.system.fork();
    switch (posix.errno(forked)) {
        .SUCCESS => {},
        .AGAIN, .NOMEM => return error.SystemResources,
        else => return error.ForkFailed,
    }
    if (forked == 0) child(slave, program, report[1]);
    const pid: ProcessId = @intCast(forked);
    fd.close(report[1]);
    report_open = false;
    var failure: [3]u8 = undefined;
    var received: usize = 0;
    while (received < failure.len) {
        const count = fd.read(report[0], failure[received..]) catch {
            signal.send(pid, .KILL, false) catch {};
            reap(pid);
            return error.ReportLost;
        };
        if (count == 0) break;
        received += count;
    }
    if (received == 0) return pid;
    reap(pid);
    if (received < failure.len) return error.ExecFailed;
    const code = std.mem.readInt(u16, failure[1..3], .little);
    return failureOf(@fromBackingInt(@intCast(failure[0])), code);
}

fn failureOf(step: Step, code: u16) SpawnError {
    const errno: posix.E = @fromBackingInt(@intCast(code));
    return switch (step) {
        .session => error.SessionFailed,
        .terminal => error.ControllingTerminalFailed,
        .descriptor => error.DescriptorFailed,
        .directory => error.DirectoryFailed,
        .exec => switch (errno) {
            .NOENT, .NOTDIR => error.FileNotFound,
            .ACCES, .PERM => error.AccessDenied,
            .NOEXEC => error.NotExecutable,
            .NOMEM => error.SystemResources,
            else => error.ExecFailed,
        },
    };
}

fn reap(pid: ProcessId) void {
    var status: i32 = undefined;
    while (true) {
        const result = posix.system.waitpid(pid, &status, 0);
        if (posix.errno(result) != .INTR) return;
    }
}

fn child(slave: fd.Descriptor, program: Program, report: fd.Descriptor) noreturn {
    signal.unblock(&reset_signals) catch {};
    for (reset_signals) |each| signal.restoreDefault(each);
    closeOnExec();
    const session = posix.system.setsid();
    if (posix.errno(session) != .SUCCESS) fail(report, .session, session);
    const controlling = ioccom.ioctl(slave, terminal_control, 0);
    if (controlling != .SUCCESS) fail(report, .terminal, controlling);
    for ([_]fd.Descriptor{ 0, 1, 2 }) |target| {
        const result = if (slave == target)
            posix.system.fcntl(slave, posix.F.SETFD, @as(usize, 0))
        else
            posix.system.dup2(slave, target);
        if (posix.errno(result) != .SUCCESS) fail(report, .descriptor, result);
    }
    if (program.cwd) |directory| {
        const changed = posix.system.chdir(directory);
        if (posix.errno(changed) != .SUCCESS) fail(report, .directory, changed);
    }
    const executed = posix.system.execve(program.path, program.argv, program.envp);
    fail(report, .exec, executed);
}

fn closeOnExec() void {
    if (native_os == .linux) {
        _ = linux.close_range(3, std.math.maxInt(linux.fd_t), .{ .UNSHARE = false, .CLOEXEC = true });
        return;
    }
    var limit: posix.rlimit = undefined;
    if (posix.errno(posix.system.getrlimit(.NOFILE, &limit)) != .SUCCESS) return;
    const last: fd.Descriptor = @intCast(@min(limit.cur, std.math.maxInt(fd.Descriptor)));
    var candidate: fd.Descriptor = 3;
    while (candidate < last) : (candidate += 1) {
        _ = posix.system.fcntl(candidate, posix.F.SETFD, @as(usize, posix.FD_CLOEXEC));
    }
}

pub fn foreground(master: fd.Descriptor) ?ProcessId {
    var group: ProcessId = 0;
    if (ioccom.ioctl(master, foreground_query, @intFromPtr(&group)) != .SUCCESS or group <= 1) return null;
    return group;
}

const foreground_query: u32 = switch (native_os) {
    .linux => linux.T.IOCGPGRP,
    else => ioccom.read('t', 119, @sizeOf(c_int)),
};

const terminal_control: u32 = switch (native_os) {
    .linux => linux.T.IOCSCTTY,
    else => ioccom.none('t', 97),
};

fn fail(report: fd.Descriptor, step: Step, result: anytype) noreturn {
    const errno: posix.E = if (@TypeOf(result) == posix.E) result else posix.errno(result);
    const code: u16 = @intCast(@backingInt(errno));
    var message: [3]u8 = undefined;
    message[0] = @backingInt(step);
    std.mem.writeInt(u16, message[1..3], code, .little);
    _ = posix.system.write(report, &message, message.len);
    switch (native_os) {
        .linux => linux.exit_group(127),
        else => std.c._exit(127),
    }
}

fn openLinux() !Pair {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;

    const master = try openLinuxMaster();
    errdefer fd.close(master);

    var unlocked: c_int = 0;
    try controlLinux(master, linux.T.IOCSPTLCK, @intFromPtr(&unlocked));

    const flags: u32 = @bitCast(linux.O{
        .ACCMODE = .RDWR,
        .CLOEXEC = true,
        .NOCTTY = true,
    });
    const slave = while (true) {
        const result = linux.ioctl(master, linux.T.IOCGPTPEER, flags);
        switch (linux.errno(result)) {
            .SUCCESS => break @as(fd.Descriptor, @intCast(result)),
            .INTR => continue,
            .MFILE => return error.ProcessFdQuotaExceeded,
            .NFILE => return error.SystemFdQuotaExceeded,
            .NOMEM => return error.SystemResources,
            .ACCES, .PERM => return error.AccessDenied,
            .INVAL, .IO, .NOTTY => return error.InvalidPseudoTerminal,
            else => return error.OpenSlaveFailed,
        }
    };

    return .{ .master = master, .slave = slave };
}

fn openLinuxMaster() !fd.Descriptor {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;

    while (true) {
        const result = linux.open("/dev/ptmx", .{
            .ACCMODE = .RDWR,
            .CLOEXEC = true,
            .NOCTTY = true,
        }, 0);
        switch (linux.errno(result)) {
            .SUCCESS => return @intCast(result),
            .INTR => continue,
            .ACCES, .PERM => return error.AccessDenied,
            .MFILE => return error.ProcessFdQuotaExceeded,
            .NFILE => return error.SystemFdQuotaExceeded,
            .NOMEM => return error.SystemResources,
            .NOENT => return error.FileNotFound,
            else => return error.OpenMasterFailed,
        }
    }
}

fn controlLinux(descriptor: fd.Descriptor, request: u32, argument: usize) !void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;

    while (true) {
        const result = linux.ioctl(descriptor, request, argument);
        switch (linux.errno(result)) {
            .SUCCESS => return,
            .INTR => continue,
            .ACCES, .PERM => return error.AccessDenied,
            .INVAL, .NOTTY => return error.InvalidPseudoTerminal,
            else => return error.ControlFailed,
        }
    }
}

fn openDarwin() !Pair {
    if (comptime !isDarwin()) return error.UnsupportedPlatform;

    const master = try openPosixMaster();
    errdefer fd.close(master);

    try controlPosix(master, ioccom.none('t', 84), 0);
    try controlPosix(master, ioccom.none('t', 82), 0);

    var slave_path: [128]u8 = @splat(0);
    const name_request = ioccom.read('t', 83, slave_path.len);
    try controlPosix(master, name_request, @intFromPtr(&slave_path));
    const path_len = std.mem.indexOfScalar(u8, &slave_path, 0) orelse return error.InvalidSlaveName;
    const slave = try openPosixPath(slave_path[0..path_len :0]);

    return .{ .master = master, .slave = slave };
}

fn openFreeBsd() !Pair {
    if (comptime native_os != .freebsd) return error.UnsupportedPlatform;

    const flags: u32 = @bitCast(posix.O{
        .ACCMODE = .RDWR,
        .CLOEXEC = true,
        .NOCTTY = true,
    });
    const master = while (true) {
        const result = posix_openpt(@bitCast(flags));
        switch (posix.errno(result)) {
            .SUCCESS => break @as(fd.Descriptor, @intCast(result)),
            .INTR => continue,
            .ACCES, .PERM => return error.AccessDenied,
            .MFILE => return error.ProcessFdQuotaExceeded,
            .NFILE => return error.SystemFdQuotaExceeded,
            .NOMEM => return error.SystemResources,
            else => return error.OpenMasterFailed,
        }
    };
    errdefer fd.close(master);

    var number: c_int = undefined;
    try controlPosix(master, 0x4004740f, @intFromPtr(&number));

    var path_buffer: [64]u8 = undefined;
    const slave_path = std.fmt.bufPrintSentinel(&path_buffer, "/dev/pts/{d}", .{number}, 0) catch return error.InvalidSlaveName;
    const slave = try openPosixPath(slave_path);

    return .{ .master = master, .slave = slave };
}

fn openPosixMaster() !fd.Descriptor {
    return openPosixPath("/dev/ptmx");
}

fn openPosixPath(path: [:0]const u8) !fd.Descriptor {
    return posix.openat(posix.AT.FDCWD, path, .{
        .ACCMODE = .RDWR,
        .CLOEXEC = true,
        .NOCTTY = true,
    }, 0) catch |err| switch (err) {
        error.PermissionDenied => error.AccessDenied,
        else => err,
    };
}

fn controlPosix(descriptor: fd.Descriptor, request: u32, argument: usize) !void {
    while (true) {
        switch (ioccom.ioctl(descriptor, request, argument)) {
            .SUCCESS => return,
            .INTR => continue,
            .ACCES, .PERM => return error.AccessDenied,
            .INVAL, .NOTTY => return error.InvalidPseudoTerminal,
            else => return error.ControlFailed,
        }
    }
}

fn isDarwin() bool {
    return switch (native_os) {
        .ios, .macos, .tvos, .visionos, .watchos => true,
        else => false,
    };
}

fn expectCloseOnExec(descriptor: fd.Descriptor) !void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;

    const result = linux.fcntl(descriptor, linux.F.GETFD, 0);
    switch (linux.errno(result)) {
        .SUCCESS => try std.testing.expect(result & linux.FD_CLOEXEC != 0),
        else => return error.FlagQueryFailed,
    }
}
