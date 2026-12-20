const std = @import("std");
const builtin = @import("builtin");
const sys = @import("sys");
const build_options = @import("build_options");
const disk_cache = @import("gpu_cache").disk_cache;
const protocol = @import("protocol.zig");

pub const Descriptor = i32;
pub const maximum_descriptors: usize = 253;
pub const max_path_bytes = disk_cache.max_path_bytes;

pub const initial_shm_bytes: usize = 16 * 1024 * 1024;
pub const child_socket_fd: Descriptor = 3;

pub const TransportError = error{
    BrokerUnavailable,
    OutOfMemory,
    ProtocolError,
    PeerDisconnected,
};

const threads_supported = !builtin.single_threaded and builtin.os.tag != .freestanding;

pub const SpawnContext = struct {
    io: std.Io,
    allocator: std.mem.Allocator = std.heap.page_allocator,
    dir: ?std.Io.Dir = null,
    environ: std.process.Environ = .empty,
};

const TransportMutex = if (threads_supported) struct {
    inner: std.Io.Mutex = .init,

    fn lock(self: *@This(), io: std.Io) void {
        self.inner.lockUncancelable(io);
    }

    fn unlock(self: *@This(), io: std.Io) void {
        self.inner.unlock(io);
    }
} else struct {
    fn lock(_: *@This(), _: std.Io) void {}

    fn unlock(_: *@This(), _: std.Io) void {}
};

fn pageAlign(size: usize) ?usize {
    const page: usize = std.heap.page_size_min;
    const clamped = @max(size, page);
    return std.mem.alignForward(usize, clamped, page);
}

pub fn closeDescriptor(fd: Descriptor) void {
    if (comptime builtin.os.tag != .linux) return;
    if (fd >= 0) _ = std.os.linux.close(fd);
}

pub fn closeDescriptors(fds: []const Descriptor) void {
    for (fds) |fd| closeDescriptor(fd);
}

pub fn createMemfd(name: [*:0]const u8) error{ OutOfMemory, Unavailable }!Descriptor {
    if (comptime builtin.os.tag != .linux) return error.Unavailable;
    const rc = std.os.linux.memfd_create(name, std.os.linux.MFD.CLOEXEC);
    return switch (std.os.linux.errno(rc)) {
        .SUCCESS => @intCast(rc),
        .NOMEM => error.OutOfMemory,
        else => error.Unavailable,
    };
}

pub fn truncateMemfd(fd: Descriptor, byte_len: usize) error{ OutOfMemory, Unavailable }!void {
    if (comptime builtin.os.tag != .linux) return error.Unavailable;
    const length = std.math.cast(std.os.linux.off_t, byte_len) orelse return error.OutOfMemory;
    while (true) {
        const rc = std.os.linux.ftruncate(fd, length);
        switch (std.os.linux.errno(rc)) {
            .SUCCESS => return,
            .INTR => continue,
            .NOMEM => return error.OutOfMemory,
            else => return error.Unavailable,
        }
    }
}

pub fn mapSharedMemfd(fd: Descriptor, byte_count: usize) error{ OutOfMemory, Unavailable }![]align(std.heap.page_size_min) u8 {
    if (comptime builtin.os.tag != .linux) return error.Unavailable;
    if (byte_count == 0) return error.Unavailable;
    const aligned_len = pageAlign(byte_count) orelse return error.OutOfMemory;
    const rc = std.os.linux.mmap(
        null,
        aligned_len,
        .{ .READ = true, .WRITE = true },
        .{ .TYPE = .SHARED },
        fd,
        0,
    );
    return switch (std.os.linux.errno(rc)) {
        .SUCCESS => blk: {
            const ptr: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(rc);
            break :blk ptr[0..aligned_len];
        },
        .NOMEM => error.OutOfMemory,
        else => error.Unavailable,
    };
}

pub fn unmapShared(mapping: []align(std.heap.page_size_min) const u8) void {
    if (comptime builtin.os.tag != .linux) return;
    if (mapping.len == 0) return;
    _ = std.os.linux.munmap(mapping.ptr, mapping.len);
}

const AncillarySendError = error{
    UnsupportedPlatform,
    EmptyMessage,
    TooManyDescriptors,
    WouldBlock,
    BrokenPipe,
    ConnectionResetByPeer,
    InvalidDescriptor,
    MessageTooLarge,
    SendFailed,
};

const AncillaryReceiveError = error{
    UnsupportedPlatform,
    EmptyBuffer,
    WouldBlock,
    ConnectionResetByPeer,
    DescriptorTruncated,
    MalformedControl,
    ReceiveFailed,
};

const AncillaryReceived = struct {
    byte_count: usize,
    descriptor_count: usize,
};

fn controlAlign(size: usize) usize {
    const alignment = @sizeOf(usize);
    const mask: usize = alignment - 1;
    return (size + mask) & ~mask;
}

fn controlDataOffset() usize {
    return controlAlign(@sizeOf(std.os.linux.cmsghdr));
}

fn controlLength(descriptor_count: usize) usize {
    return controlDataOffset() + descriptor_count * @sizeOf(Descriptor);
}

fn controlSpace(descriptor_count: usize) usize {
    return controlDataOffset() + controlAlign(descriptor_count * @sizeOf(Descriptor));
}

fn ancillarySend(
    socket: Descriptor,
    bytes: []const u8,
    descriptors: []const Descriptor,
) AncillarySendError!usize {
    if (comptime builtin.os.tag != .linux) return error.UnsupportedPlatform;
    const linux = std.os.linux;
    if (bytes.len == 0) return error.EmptyMessage;
    if (descriptors.len > maximum_descriptors) return error.TooManyDescriptors;

    var control: [controlSpace(maximum_descriptors)]u8 align(@alignOf(linux.cmsghdr)) = @splat(0);
    const control_len: usize = if (descriptors.len == 0) 0 else blk: {
        const header: *linux.cmsghdr = @ptrCast(@alignCast(&control));
        header.* = .{
            .len = controlLength(descriptors.len),
            .level = linux.SOL.SOCKET,
            .type = linux.SCM.RIGHTS,
        };
        const fd_bytes = std.mem.sliceAsBytes(descriptors);
        @memcpy(control[controlDataOffset()..][0..fd_bytes.len], fd_bytes);
        break :blk controlSpace(descriptors.len);
    };
    var iovec: std.posix.iovec_const = .{ .base = bytes.ptr, .len = bytes.len };
    const message: linux.msghdr_const = .{
        .name = null,
        .namelen = 0,
        .iov = (&iovec)[0..1],
        .iovlen = 1,
        .control = if (control_len == 0) null else &control,
        .controllen = control_len,
        .flags = 0,
    };

    while (true) {
        const result = linux.sendmsg(socket, &message, linux.MSG.NOSIGNAL);
        switch (linux.errno(result)) {
            .SUCCESS => return @intCast(result),
            .INTR => continue,
            .AGAIN => return error.WouldBlock,
            .PIPE => return error.BrokenPipe,
            .CONNRESET => return error.ConnectionResetByPeer,
            .BADF => return error.InvalidDescriptor,
            .MSGSIZE => return error.MessageTooLarge,
            else => return error.SendFailed,
        }
    }
}

fn ancillaryParseDescriptors(
    control: []align(@alignOf(std.os.linux.cmsghdr)) const u8,
    descriptors: *[maximum_descriptors]Descriptor,
    descriptor_count: *usize,
) AncillaryReceiveError!void {
    const linux = std.os.linux;
    var offset: usize = 0;
    while (offset + @sizeOf(linux.cmsghdr) <= control.len) {
        const header: *const linux.cmsghdr = @ptrCast(@alignCast(control.ptr + offset));
        if (header.len < controlDataOffset() or header.len > control.len - offset) {
            return error.MalformedControl;
        }
        if (header.level == linux.SOL.SOCKET and header.type == linux.SCM.RIGHTS) {
            const data_len = header.len - controlDataOffset();
            if (data_len % @sizeOf(Descriptor) != 0) return error.MalformedControl;
            const count = data_len / @sizeOf(Descriptor);
            if (descriptor_count.* + count > descriptors.len) return error.DescriptorTruncated;
            const source = control[offset + controlDataOffset() ..][0..data_len];
            const destination = descriptors[descriptor_count.*..][0..count];
            @memcpy(std.mem.sliceAsBytes(destination), source);
            descriptor_count.* += count;
        }
        const next = offset + controlAlign(header.len);
        if (next <= offset or next > control.len) return error.MalformedControl;
        offset = next;
    }
}

fn ancillaryReceive(
    socket: Descriptor,
    bytes: []u8,
    descriptors: *[maximum_descriptors]Descriptor,
) AncillaryReceiveError!AncillaryReceived {
    if (comptime builtin.os.tag != .linux) return error.UnsupportedPlatform;
    const linux = std.os.linux;
    if (bytes.len == 0) return error.EmptyBuffer;

    var control: [controlSpace(maximum_descriptors)]u8 align(@alignOf(linux.cmsghdr)) = @splat(0);
    var iovec: std.posix.iovec = .{ .base = bytes.ptr, .len = bytes.len };
    var message: linux.msghdr = .{
        .name = null,
        .namelen = 0,
        .iov = (&iovec)[0..1],
        .iovlen = 1,
        .control = &control,
        .controllen = control.len,
        .flags = 0,
    };

    while (true) {
        const result = linux.recvmsg(socket, &message, linux.MSG.CMSG_CLOEXEC);
        switch (linux.errno(result)) {
            .SUCCESS => {
                var descriptor_count: usize = 0;
                ancillaryParseDescriptors(control[0..message.controllen], descriptors, &descriptor_count) catch |err| {
                    closeDescriptors(descriptors[0..descriptor_count]);
                    return err;
                };
                if (message.flags & linux.MSG.CTRUNC != 0) {
                    closeDescriptors(descriptors[0..descriptor_count]);
                    return error.DescriptorTruncated;
                }
                return .{
                    .byte_count = @intCast(result),
                    .descriptor_count = descriptor_count,
                };
            },
            .INTR => continue,
            .AGAIN => return error.WouldBlock,
            .CONNRESET => return error.ConnectionResetByPeer,
            else => return error.ReceiveFailed,
        }
    }
}

fn pathIsExecutableWith(io: std.Io, dir: ?std.Io.Dir, path: []const u8) bool {
    if (comptime builtin.os.tag != .linux) return false;
    (dir orelse std.Io.Dir.cwd()).access(io, path, .{ .execute = true }) catch return false;
    return true;
}

pub fn resolveBrokerPathWith(ctx: SpawnContext, buf: *[disk_cache.max_path_bytes]u8) ?[]const u8 {
    if (comptime builtin.os.tag != .linux) return null;

    if (disk_cache.getenvFromEnviron(ctx.environ, "TINY_GPU_BROKER")) |override| {
        if (override.len != 0) {
            if (override.len >= buf.len) return null;
            @memcpy(buf[0..override.len], override);
            const path = buf[0..override.len];
            return if (pathIsExecutableWith(ctx.io, ctx.dir, path)) path else null;
        }
    }

    var exe_buf: [disk_cache.max_path_bytes]u8 = undefined;
    if (std.process.executablePath(ctx.io, &exe_buf)) |exe_len| {
        if (std.fs.path.dirname(exe_buf[0..exe_len])) |exe_dir| {
            const suffix = "/tiny-gpu-broker";
            const total = exe_dir.len + suffix.len;
            if (total < buf.len) {
                @memcpy(buf[0..exe_dir.len], exe_dir);
                @memcpy(buf[exe_dir.len..total], suffix);
                const sibling = buf[0..total];
                if (pathIsExecutableWith(ctx.io, ctx.dir, sibling)) return sibling;
            }
        }
    } else |_| {}

    const compiled_path: []const u8 = if (@hasDecl(build_options, "gpu_broker_path"))
        build_options.gpu_broker_path
    else
        "";
    if (compiled_path.len != 0 and compiled_path.len < buf.len) {
        @memcpy(buf[0..compiled_path.len], compiled_path);
        const path = buf[0..compiled_path.len];
        if (pathIsExecutableWith(ctx.io, ctx.dir, path)) return path;
    }

    return null;
}

pub fn resolveBrokerPath(buf: *[disk_cache.max_path_bytes]u8) ?[]const u8 {
    const ctx = disk_cache.defaultIoContext() orelse return null;
    return resolveBrokerPathWith(.{
        .io = ctx.io,
        .dir = ctx.dir,
        .environ = ctx.environ orelse .empty,
    }, buf);
}

pub fn createSeqpacketPair() TransportError![2]Descriptor {
    if (comptime builtin.os.tag != .linux) return error.BrokerUnavailable;
    const linux = std.os.linux;
    var fds: [2]Descriptor = undefined;
    const rc = linux.socketpair(linux.AF.UNIX, linux.SOCK.SEQPACKET | linux.SOCK.CLOEXEC, 0, &fds);
    if (linux.errno(rc) != .SUCCESS) return error.BrokerUnavailable;
    return fds;
}

pub const ClientTransport = struct {
    mutex: TransportMutex = .{},
    io: std.Io,
    socket: Descriptor,
    memfd: Descriptor,
    shm: []align(std.heap.page_size_min) u8,
    child: ?std.process.Child = null,

    pub fn spawnWith(ctx: SpawnContext) TransportError!ClientTransport {
        if (comptime builtin.os.tag != .linux) return error.BrokerUnavailable;
        var path_buf: [disk_cache.max_path_bytes]u8 = undefined;
        const broker_path = resolveBrokerPathWith(ctx, &path_buf) orelse return error.BrokerUnavailable;

        const pair = try createSeqpacketPair();
        const child = startHelper(ctx, broker_path, pair[1]) catch |err| {
            closeDescriptor(pair[0]);
            return err;
        };
        return initConnectedWith(ctx.io, pair[0], child);
    }

    fn startHelper(ctx: SpawnContext, broker_path: []const u8, socket: Descriptor) TransportError!std.process.Child {
        var child_fd = socket;
        defer closeDescriptor(child_fd);
        if (child_fd < child_socket_fd) {
            const dup_rc = std.os.linux.fcntl(child_fd, std.os.linux.F.DUPFD_CLOEXEC, @as(usize, @intCast(child_socket_fd)));
            if (std.os.linux.errno(dup_rc) != .SUCCESS) return error.BrokerUnavailable;
            closeDescriptor(child_fd);
            child_fd = @intCast(dup_rc);
        }

        const has_stderr = if (disk_cache.getenvFromEnviron(ctx.environ, "TINY_GPU_BROKER_STDERR")) |v| v.len != 0 else false;
        const stderr_behavior: std.process.SpawnOptions.StdIo = if (has_stderr) .inherit else .ignore;

        var fd_buf: [16]u8 = undefined;
        const fd_str = std.fmt.bufPrint(&fd_buf, "{d}", .{child_fd}) catch return error.BrokerUnavailable;

        return sys.process.spawnWithAllocator(ctx.io, ctx.allocator, .{
            .argv = &.{ broker_path, "--fd", fd_str },
            .stdin = .ignore,
            .stdout = .ignore,
            .stderr = stderr_behavior,
            .inherit_files = &.{.{
                .handle = child_fd,
                .flags = .{ .nonblocking = false },
            }},
        }) catch |err| switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            else => error.BrokerUnavailable,
        };
    }

    pub fn spawn() TransportError!ClientTransport {
        return spawnWithAllocator(std.heap.page_allocator);
    }

    pub fn spawnWithAllocator(allocator: std.mem.Allocator) TransportError!ClientTransport {
        const ctx = disk_cache.defaultIoContext() orelse return error.BrokerUnavailable;
        return spawnWith(.{
            .io = ctx.io,
            .allocator = allocator,
            .dir = ctx.dir,
            .environ = ctx.environ orelse .empty,
        });
    }

    pub fn initConnected(socket: Descriptor, child: ?std.process.Child) TransportError!ClientTransport {
        const ctx = disk_cache.defaultIoContext() orelse return error.BrokerUnavailable;
        return initConnectedWith(ctx.io, socket, child);
    }

    pub fn initConnectedWith(io: std.Io, socket: Descriptor, child: ?std.process.Child) TransportError!ClientTransport {
        var owned_child = child;
        errdefer {
            closeDescriptor(socket);
            if (comptime builtin.os.tag == .linux) {
                if (owned_child) |*c| {
                    _ = c.wait(io) catch {};
                }
            }
        }

        const memfd = createMemfd("tiny-gpu-broker-shm") catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Unavailable => return error.BrokerUnavailable,
        };
        errdefer closeDescriptor(memfd);

        truncateMemfd(memfd, initial_shm_bytes) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Unavailable => return error.BrokerUnavailable,
        };

        const shm = mapSharedMemfd(memfd, initial_shm_bytes) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Unavailable => return error.BrokerUnavailable,
        };
        errdefer unmapShared(shm);

        var self = ClientTransport{
            .io = io,
            .socket = socket,
            .memfd = memfd,
            .shm = shm,
            .child = owned_child,
        };

        var req = protocol.Request{ .op = @backingInt(protocol.Op.handshake) };
        req.args[0] = protocol.magic;
        req.args[1] = protocol.version;
        req.args[2] = initial_shm_bytes;
        var rx_fds: [maximum_descriptors]Descriptor = undefined;
        var rx_fd_count: usize = 0;
        const resp = self.callUnlocked(req, &.{memfd}, &rx_fds, &rx_fd_count) catch return error.BrokerUnavailable;
        closeDescriptors(rx_fds[0..rx_fd_count]);
        if (resp.status != 0 or resp.values[0] != protocol.magic or resp.values[1] != protocol.version) {
            return error.ProtocolError;
        }
        return self;
    }

    pub fn lock(self: *ClientTransport) void {
        self.mutex.lock(self.io);
    }

    pub fn unlock(self: *ClientTransport) void {
        self.mutex.unlock(self.io);
    }

    pub fn shmSlice(self: *ClientTransport) []u8 {
        return self.shm;
    }

    pub fn ensureShmUnlocked(self: *ClientTransport, min_bytes: usize) TransportError!void {
        if (min_bytes <= self.shm.len) return;
        const doubled = std.math.mul(usize, self.shm.len, 2) catch min_bytes;
        const new_len = pageAlign(@max(min_bytes, doubled)) orelse return error.OutOfMemory;

        truncateMemfd(self.memfd, new_len) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Unavailable => return error.ProtocolError,
        };
        const next_map = mapSharedMemfd(self.memfd, new_len) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Unavailable => return error.ProtocolError,
        };
        unmapShared(self.shm);
        self.shm = next_map;

        var req = protocol.Request{ .op = @backingInt(protocol.Op.remap_shm) };
        req.args[0] = new_len;
        var rx_fds: [maximum_descriptors]Descriptor = undefined;
        var rx_fd_count: usize = 0;
        const resp = try self.callUnlocked(req, &.{}, &rx_fds, &rx_fd_count);
        closeDescriptors(rx_fds[0..rx_fd_count]);
        if (resp.status != 0) return error.ProtocolError;
    }

    pub fn callUnlocked(
        self: *ClientTransport,
        req: protocol.Request,
        tx_fds: []const Descriptor,
        rx_fds: *[maximum_descriptors]Descriptor,
        rx_fd_count: *usize,
    ) TransportError!protocol.Response {
        rx_fd_count.* = 0;
        const sent = ancillarySend(self.socket, std.mem.asBytes(&req), tx_fds) catch |err| switch (err) {
            error.BrokenPipe, error.ConnectionResetByPeer => return error.PeerDisconnected,
            else => return error.ProtocolError,
        };
        if (sent != @sizeOf(protocol.Request)) return error.ProtocolError;

        var resp: protocol.Response = undefined;
        const received = ancillaryReceive(self.socket, std.mem.asBytes(&resp), rx_fds) catch |err| switch (err) {
            error.ConnectionResetByPeer => return error.PeerDisconnected,
            else => return error.ProtocolError,
        };
        rx_fd_count.* = received.descriptor_count;
        if (received.byte_count == 0) {
            closeDescriptors(rx_fds[0..received.descriptor_count]);
            rx_fd_count.* = 0;
            return error.PeerDisconnected;
        }
        if (received.byte_count != @sizeOf(protocol.Response)) {
            closeDescriptors(rx_fds[0..received.descriptor_count]);
            rx_fd_count.* = 0;
            return error.ProtocolError;
        }
        return resp;
    }

    pub fn callSimpleUnlocked(self: *ClientTransport, req: protocol.Request) TransportError!protocol.Response {
        var rx_fds: [maximum_descriptors]Descriptor = undefined;
        var rx_fd_count: usize = 0;
        const resp = try self.callUnlocked(req, &.{}, &rx_fds, &rx_fd_count);
        closeDescriptors(rx_fds[0..rx_fd_count]);
        return resp;
    }

    pub fn deinit(self: *ClientTransport) void {
        const io = self.io;
        self.mutex.lock(io);
        const req = protocol.Request{ .op = @backingInt(protocol.Op.shutdown) };
        _ = self.callSimpleUnlocked(req) catch {};
        closeDescriptor(self.socket);
        unmapShared(self.shm);
        closeDescriptor(self.memfd);
        var maybe_child = self.child;
        self.child = null;
        self.mutex.unlock(io);
        if (comptime builtin.os.tag == .linux) {
            if (maybe_child) |*c| {
                _ = c.wait(io) catch {};
            }
        }
    }
};

pub const ServerTransport = struct {
    socket: Descriptor,
    memfd: Descriptor = -1,
    shm: ?[]align(std.heap.page_size_min) u8 = null,

    pub fn init(socket: Descriptor) ServerTransport {
        return .{ .socket = socket };
    }

    pub fn deinit(self: *ServerTransport) void {
        if (self.shm) |mapping| unmapShared(mapping);
        self.shm = null;
        if (self.memfd >= 0) closeDescriptor(self.memfd);
        self.memfd = -1;
        if (self.socket >= 0) closeDescriptor(self.socket);
        self.socket = -1;
    }

    pub fn shmSlice(self: *ServerTransport) []u8 {
        return self.shm orelse &.{};
    }

    pub fn receiveRequest(
        self: *ServerTransport,
        rx_fds: *[maximum_descriptors]Descriptor,
        rx_fd_count: *usize,
    ) TransportError!?protocol.Request {
        rx_fd_count.* = 0;
        var req: protocol.Request = undefined;
        const received = ancillaryReceive(self.socket, std.mem.asBytes(&req), rx_fds) catch |err| switch (err) {
            error.ConnectionResetByPeer => return null,
            else => return error.ProtocolError,
        };
        rx_fd_count.* = received.descriptor_count;
        if (received.byte_count == 0) {
            closeDescriptors(rx_fds[0..received.descriptor_count]);
            rx_fd_count.* = 0;
            return null;
        }
        if (received.byte_count != @sizeOf(protocol.Request)) {
            closeDescriptors(rx_fds[0..received.descriptor_count]);
            rx_fd_count.* = 0;
            return error.ProtocolError;
        }
        return req;
    }

    pub fn sendResponse(
        self: *ServerTransport,
        resp: protocol.Response,
        tx_fds: []const Descriptor,
    ) TransportError!void {
        const sent = ancillarySend(self.socket, std.mem.asBytes(&resp), tx_fds) catch |err| switch (err) {
            error.BrokenPipe, error.ConnectionResetByPeer => return error.PeerDisconnected,
            else => return error.ProtocolError,
        };
        if (sent != @sizeOf(protocol.Response)) return error.ProtocolError;
    }

    pub fn handleHandshake(
        self: *ServerTransport,
        req: protocol.Request,
        rx_fds: []const Descriptor,
    ) protocol.Response {
        var resp = protocol.Response{};
        if (req.args[0] != protocol.magic or req.args[1] != protocol.version or rx_fds.len != 1) {
            resp.status = @backingInt(protocol.WireError.RuntimeUnavailable);
            return resp;
        }
        const shm_len = std.math.cast(usize, req.args[2]) orelse {
            resp.status = @backingInt(protocol.WireError.OutOfMemory);
            return resp;
        };
        const mapping = mapSharedMemfd(rx_fds[0], shm_len) catch {
            resp.status = @backingInt(protocol.WireError.OutOfMemory);
            return resp;
        };
        if (self.shm) |old| unmapShared(old);
        if (self.memfd >= 0) closeDescriptor(self.memfd);
        self.memfd = rx_fds[0];
        self.shm = mapping;
        resp.values[0] = protocol.magic;
        resp.values[1] = protocol.version;
        return resp;
    }

    pub fn handleRemapShm(self: *ServerTransport, req: protocol.Request) protocol.Response {
        var resp = protocol.Response{};
        if (self.memfd < 0) {
            resp.status = @backingInt(protocol.WireError.RuntimeUnavailable);
            return resp;
        }
        const new_len = std.math.cast(usize, req.args[0]) orelse {
            resp.status = @backingInt(protocol.WireError.OutOfMemory);
            return resp;
        };
        const mapping = mapSharedMemfd(self.memfd, new_len) catch {
            resp.status = @backingInt(protocol.WireError.OutOfMemory);
            return resp;
        };
        if (self.shm) |old| unmapShared(old);
        self.shm = mapping;
        return resp;
    }
};
