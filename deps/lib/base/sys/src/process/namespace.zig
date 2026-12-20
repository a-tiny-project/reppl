const std = @import("std");
const builtin = @import("builtin");
const fd = @import("../fs/fd.zig");
const time = @import("../time/time.zig");
const process = @import("control.zig");

const linux = std.os.linux;

pub fn forkContained() !process.ForkResult {
    if (comptime builtin.os.tag != .linux) return error.UnsupportedPlatform;
    if (comptime builtin.cpu.arch != .x86_64 and builtin.cpu.arch != .aarch64) {
        return error.UnsupportedPlatform;
    }
    const uid = linux.getuid();
    const gid = linux.getgid();
    if (uid != linux.geteuid() or gid != linux.getegid()) {
        return error.NamespaceIdentityUnavailable;
    }
    var channel: [2]fd.Descriptor = undefined;
    const channel_result = linux.socketpair(
        linux.AF.UNIX,
        linux.SOCK.SEQPACKET | linux.SOCK.CLOEXEC,
        0,
        &channel,
    );
    if (linux.errno(channel_result) != .SUCCESS) {
        return error.NamespaceChannelFailed;
    }
    defer closeDescriptor(&channel[0]);
    defer closeDescriptor(&channel[1]);
    const flags = linux.CLONE.NEWUSER | linux.CLONE.NEWPID | @backingInt(linux.SIG.CHLD);
    const result = linux.clone2(flags, 0);
    switch (linux.errno(result)) {
        .SUCCESS => {},
        .PERM, .ACCES => return error.NamespacePermissionDenied,
        .AGAIN, .NOMEM, .NOSPC => return error.SystemResources,
        else => return error.NamespaceCreationFailed,
    }
    if (result == 0) {
        closeDescriptor(&channel[0]);
        childReady(channel[1]) catch process.exit(127);
        std.debug.assert(linux.getpid() == 1);
        std.debug.assert(linux.getuid() == uid);
        std.debug.assert(linux.getgid() == gid);
        return .child;
    }
    closeDescriptor(&channel[1]);
    const child: process.ProcessId = @intCast(result);
    std.debug.assert(child > 1);
    errdefer {
        process.forceKillChildId(child);
        _ = process.waitDirect(child) catch {};
    }
    try receiveReady(channel[0]);
    try mapIdentity(child, "uid_map", uid);
    try writeControl(child, "setgroups", "deny");
    try mapIdentity(child, "gid_map", gid);
    try sendReady(channel[0]);
    return .{ .parent = child };
}

pub fn enterBoundDirectory(source: fd.Descriptor, target: [*:0]const u8) !void {
    if (comptime builtin.os.tag != .linux) return error.UnsupportedPlatform;
    std.debug.assert(source >= 0);
    std.debug.assert(target[0] == '/');
    const uid = linux.getuid();
    const gid = linux.getgid();
    if (uid != linux.geteuid() or gid != linux.getegid()) {
        return error.NamespaceIdentityUnavailable;
    }
    if (linux.errno(linux.fchdir(source)) != .SUCCESS) return error.NamespaceDirectoryFailed;
    switch (linux.errno(linux.unshare(linux.CLONE.NEWUSER | linux.CLONE.NEWNS))) {
        .SUCCESS => {},
        .PERM, .ACCES => return error.NamespacePermissionDenied,
        .NOMEM, .NOSPC, .USERS => return error.SystemResources,
        else => return error.NamespaceCreationFailed,
    }
    try mapOwnIdentity("uid_map", uid);
    try writeOwnControl("setgroups", "deny");
    try mapOwnIdentity("gid_map", gid);
    const recursive_private = linux.MS.REC | linux.MS.PRIVATE;
    if (linux.errno(linux.mount(null, "/", null, recursive_private, 0)) != .SUCCESS) {
        return error.NamespaceMountFailed;
    }
    if (linux.errno(linux.mount(".", target, null, linux.MS.BIND | linux.MS.REC, 0)) != .SUCCESS) {
        return error.NamespaceBindFailed;
    }
    if (linux.errno(linux.chdir(target)) != .SUCCESS) return error.NamespaceDirectoryFailed;
}

pub fn leaveNetwork() !void {
    if (comptime builtin.os.tag != .linux) return error.UnsupportedPlatform;
    const uid = linux.getuid();
    const gid = linux.getgid();
    if (uid != linux.geteuid() or gid != linux.getegid()) {
        return error.NamespaceIdentityUnavailable;
    }
    switch (linux.errno(linux.unshare(linux.CLONE.NEWUSER | linux.CLONE.NEWNET))) {
        .SUCCESS => {},
        .PERM, .ACCES => return error.NamespacePermissionDenied,
        .NOMEM, .NOSPC, .USERS => return error.SystemResources,
        else => return error.NamespaceCreationFailed,
    }
    try mapOwnIdentity("uid_map", uid);
    try writeOwnControl("setgroups", "deny");
    try mapOwnIdentity("gid_map", gid);
}

fn mapOwnIdentity(comptime name: []const u8, identity: u32) !void {
    var bytes: [32]u8 = undefined;
    const mapping = try std.fmt.bufPrint(&bytes, "{d} {d} 1\n", .{ identity, identity });
    std.debug.assert(mapping.len <= 24);
    try writeOwnControl(name, mapping);
}

fn writeOwnControl(comptime name: []const u8, bytes: []const u8) !void {
    std.debug.assert(bytes.len > 0);
    std.debug.assert(bytes.len <= 32);
    const descriptor = try fd.openAtZ(std.posix.AT.FDCWD, "/proc/self/" ++ name, .{
        .ACCMODE = .WRONLY,
        .CLOEXEC = true,
    }, 0);
    defer fd.close(descriptor);
    if (try fd.write(descriptor, bytes) != bytes.len) return error.NamespaceMappingFailed;
}

fn childReady(channel: fd.Descriptor) !void {
    std.debug.assert(channel >= 0);
    const death_signal = linux.prctl(
        @backingInt(linux.PR.SET_PDEATHSIG),
        @backingInt(linux.SIG.KILL),
        0,
        0,
        0,
    );
    if (linux.errno(death_signal) != .SUCCESS) {
        return error.NamespaceParentDeathFailed;
    }
    if (linux.errno(linux.prctl(@backingInt(linux.PR.SET_NO_NEW_PRIVS), 1, 0, 0, 0)) != .SUCCESS) {
        return error.NamespacePrivilegesFailed;
    }
    try sendReady(channel);
    try receiveReady(channel);
}

fn receiveReady(descriptor: fd.Descriptor) !void {
    std.debug.assert(descriptor >= 0);
    var marker: [1]u8 = undefined;
    if (try fd.read(descriptor, &marker) != 1 or marker[0] != 1) {
        return error.NamespaceLaunchFailed;
    }
}

fn sendReady(descriptor: fd.Descriptor) !void {
    std.debug.assert(descriptor >= 0);
    const marker = [1]u8{1};
    const sent = linux.sendto(
        descriptor,
        &marker,
        marker.len,
        linux.MSG.NOSIGNAL | linux.MSG.DONTWAIT,
        null,
        0,
    );
    if (sent != 1) {
        return error.NamespaceLaunchFailed;
    }
}

fn mapIdentity(child: process.ProcessId, comptime name: []const u8, identity: u32) !void {
    std.debug.assert(child > 1);
    var bytes: [32]u8 = undefined;
    const mapping = try std.fmt.bufPrint(&bytes, "{d} {d} 1\n", .{ identity, identity });
    std.debug.assert(mapping.len <= 24);
    try writeControl(child, name, mapping);
}

fn writeControl(child: process.ProcessId, comptime name: []const u8, bytes: []const u8) !void {
    std.debug.assert(child > 1);
    std.debug.assert(bytes.len > 0);
    std.debug.assert(bytes.len <= 32);
    var path: [64]u8 = undefined;
    const name_z = try std.fmt.bufPrintSentinel(&path, "/proc/{d}/{s}", .{ child, name }, 0);
    const descriptor = try fd.openAtZ(std.posix.AT.FDCWD, name_z, .{
        .ACCMODE = .WRONLY,
        .CLOEXEC = true,
    }, 0);
    defer fd.close(descriptor);
    if (try fd.write(descriptor, bytes) != bytes.len) return error.NamespaceMappingFailed;
}

fn closeDescriptor(descriptor: *fd.Descriptor) void {
    if (descriptor.* >= 0) fd.close(descriptor.*);
    descriptor.* = -1;
}

fn parentDeathWitness(ready: fd.Descriptor) !void {
    switch (try forkContained()) {
        .parent => |child| {
            fd.close(ready);
            _ = try process.waitDirect(child);
        },
        .child => {
            switch (try process.fork()) {
                .parent => {},
                .child => {
                    if (linux.errno(linux.setsid()) != .SUCCESS) process.exit(91);
                    if (try fd.write(ready, &.{1}) != 1) process.exit(92);
                },
            }
            time.sleepMilliseconds(6000);
            process.exit(0);
        },
    }
}
