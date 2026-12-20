const std = @import("std");
const abi = @import("abi.zig");

pub const Error = abi.Error;
pub const supported = abi.supported;

const kern_success: i32 = 0;
const io_return_success: i32 = 0;
const k_io_main_port_default: u32 = 0;
const k_cf_string_encoding_utf8: u32 = 0x08000100;
const mach_port_right_receive: u32 = 1;
const mach_rcv_msg: u32 = 0x00000002;
const mach_rcv_timeout: u32 = 0x00000100;
const mach_msg_success: i32 = 0;
const mach_rcv_timed_out: i32 = 0x10004003;

const MachMsgEmptyRcv = extern struct {
    msgh_bits: u32 = 0,
    msgh_size: u32 = 0,
    msgh_remote_port: u32 = 0,
    msgh_local_port: u32 = 0,
    msgh_voucher_port: u32 = 0,
    msgh_id: i32 = 0,
    msgh_trailer_type: u32 = 0,
    msgh_trailer_size: u32 = 0,
};

comptime {
    if (@sizeOf(MachMsgEmptyRcv) != 32) @compileError("MachMsgEmptyRcv size");
}

extern fn IOServiceMatching(name: [*:0]const u8) callconv(.c) ?*anyopaque;
extern fn IOServiceGetMatchingService(main_port: u32, matching: ?*anyopaque) callconv(.c) u32;
extern fn IOObjectRelease(object: u32) callconv(.c) i32;
extern fn IOObjectGetClass(object: u32, class_name: [*]u8) callconv(.c) i32;
extern fn IORegistryEntryCreateCFProperty(
    entry: u32,
    key: *const anyopaque,
    allocator: ?*const anyopaque,
    options: u32,
) callconv(.c) ?*const anyopaque;
extern fn IOServiceOpen(service: u32, owning_task: u32, client_type: u32, connect: *u32) callconv(.c) i32;
extern fn IOServiceClose(connect: u32) callconv(.c) i32;
extern fn IOConnectCallMethod(
    connection: u32,
    selector: u32,
    input: ?[*]const u64,
    input_cnt: u32,
    input_struct: ?*const anyopaque,
    input_struct_cnt: usize,
    output: ?[*]u64,
    output_cnt: ?*u32,
    output_struct: ?*anyopaque,
    output_struct_cnt: ?*usize,
) callconv(.c) i32;
extern fn IOConnectCallStructMethod(
    connection: u32,
    selector: u32,
    input_struct: ?*const anyopaque,
    input_struct_cnt: usize,
    output_struct: ?*anyopaque,
    output_struct_cnt: ?*usize,
) callconv(.c) i32;
extern fn IOConnectCallScalarMethod(
    connection: u32,
    selector: u32,
    input: ?[*]const u64,
    input_cnt: u32,
    output: ?[*]u64,
    output_cnt: ?*u32,
) callconv(.c) i32;
extern fn IOConnectSetNotificationPort(connect: u32, notif_type: u32, port: u32, reference: usize) callconv(.c) i32;
extern fn IOConnectTrap1(connect: u32, index: u32, p1: usize) callconv(.c) i32;
extern fn IOConnectTrap4(connect: u32, index: u32, p1: usize, p2: usize, p3: usize, p4: usize) callconv(.c) i32;
extern fn IODataQueueAllocateNotificationPort() callconv(.c) u32;
extern fn IODataQueueDataAvailable(data_queue: *abi.IoDataQueueMemory) callconv(.c) u8;
extern fn IODataQueueDequeue(data_queue: *abi.IoDataQueueMemory, data: *anyopaque, data_size: *u32) callconv(.c) i32;

extern fn CFStringCreateWithCString(
    alloc: ?*const anyopaque,
    c_str: [*:0]const u8,
    encoding: u32,
) callconv(.c) ?*const anyopaque;
extern fn CFGetTypeID(cf: *const anyopaque) callconv(.c) usize;
extern fn CFStringGetTypeID() callconv(.c) usize;
extern fn CFStringGetCString(
    the_string: *const anyopaque,
    buffer: [*]u8,
    buffer_size: isize,
    encoding: u32,
) callconv(.c) u8;
extern fn CFRelease(cf: *const anyopaque) callconv(.c) void;

extern fn mach_port_mod_refs(task: u32, name: u32, right: u32, delta: i32) callconv(.c) i32;
extern fn mach_msg(
    msg: *MachMsgEmptyRcv,
    option: u32,
    send_size: u32,
    rcv_size: u32,
    rcv_name: u32,
    timeout: u32,
    notify: u32,
) callconv(.c) i32;
extern fn sysctlbyname(
    name: [*:0]const u8,
    oldp: ?*anyopaque,
    oldlenp: *usize,
    newp: ?*const anyopaque,
    newlen: usize,
) callconv(.c) i32;
extern fn OSMemoryBarrier() callconv(.c) void;
extern fn clock_gettime_nsec_np(clock_id: c_int) callconv(.c) u64;

const clock_uptime_raw: c_int = 8;

pub inline fn memoryBarrier() void {
    if (comptime supported) {
        OSMemoryBarrier();
    }
}

pub fn monotonicNs() u64 {
    if (comptime !supported) return 0;
    return clock_gettime_nsec_np(clock_uptime_raw);
}

fn readCfStringProperty(service: u32, key: [*:0]const u8, dst: *[64]u8) u8 {
    const cf_key = CFStringCreateWithCString(null, key, k_cf_string_encoding_utf8) orelse return 0;
    defer CFRelease(cf_key);
    const value = IORegistryEntryCreateCFProperty(service, cf_key, null, 0) orelse return 0;
    defer CFRelease(value);
    if (CFGetTypeID(value) != CFStringGetTypeID()) return 0;
    var tmp: [128]u8 = @splat(0);
    if (CFStringGetCString(value, &tmp, tmp.len, k_cf_string_encoding_utf8) == 0) return 0;
    const len = std.mem.indexOfScalar(u8, &tmp, 0) orelse tmp.len;
    const copy = @min(dst.len, len);
    @memcpy(dst[0..copy], tmp[0..copy]);
    return @intCast(copy);
}

fn readBuildVersion(dst: *[64]u8) u8 {
    var tmp: [128]u8 = @splat(0);
    var size: usize = tmp.len;
    if (sysctlbyname("kern.osversion", &tmp, &size, null, 0) != 0) return 0;
    const len = std.mem.indexOfScalar(u8, &tmp, 0) orelse size;
    const copy = @min(dst.len, len);
    @memcpy(dst[0..copy], tmp[0..copy]);
    return @intCast(copy);
}

fn readServiceIdentity(service: u32) abi.DriverIdentity {
    var id: abi.DriverIdentity = .{};
    id.build_len = readBuildVersion(&id.build_buf);
    var class_buf: [128]u8 = @splat(0);
    if (IOObjectGetClass(service, &class_buf) == kern_success) {
        const len = std.mem.indexOfScalar(u8, &class_buf, 0) orelse class_buf.len;
        const copy = @min(id.class_buf.len, len);
        @memcpy(id.class_buf[0..copy], class_buf[0..copy]);
        id.class_len = @intCast(copy);
    }
    id.source_len = readCfStringProperty(service, "IOSourceVersion", &id.source_buf);
    id.device_len = readCfStringProperty(service, "IONameMatched", &id.device_buf);
    return id;
}

pub fn probeIdentity() Error!abi.DriverIdentity {
    if (comptime !supported) return error.UnsupportedPlatform;
    const matching = IOServiceMatching(abi.qualified_class) orelse return error.DeviceAbsent;
    const service = IOServiceGetMatchingService(k_io_main_port_default, matching);
    if (service == 0) return error.DeviceAbsent;
    defer _ = IOObjectRelease(service);
    return readServiceIdentity(service);
}

pub const Connection = struct {
    port: u32 = 0,
    identity: abi.DriverIdentity = .{},

    pub fn openQualified() Error!Connection {
        if (comptime !supported) return error.UnsupportedPlatform;
        const matching = IOServiceMatching(abi.qualified_class) orelse return error.DeviceAbsent;
        const service = IOServiceGetMatchingService(k_io_main_port_default, matching);
        if (service == 0) return error.DeviceAbsent;
        defer _ = IOObjectRelease(service);

        const id = readServiceIdentity(service);
        if (!id.isQualified()) return error.UnsupportedDriver;

        var conn: u32 = 0;
        const status = IOServiceOpen(service, std.c.mach_task_self(), abi.client_type, &conn);
        if (status != kern_success or conn == 0) return error.OpenFailed;
        return .{ .port = conn, .identity = id };
    }

    pub fn close(self: *Connection) void {
        if (comptime !supported) return;
        if (self.port != 0) {
            _ = IOServiceClose(self.port);
            self.port = 0;
        }
    }

    pub fn callStruct(
        self: Connection,
        selector: u32,
        input: ?[]const u8,
        output: []u8,
    ) ?usize {
        if (comptime !supported) return null;
        var out_len: usize = output.len;
        const in_ptr: ?*const anyopaque = if (input) |in| @ptrCast(in.ptr) else null;
        const in_len: usize = if (input) |in| in.len else 0;
        const kr = IOConnectCallStructMethod(
            self.port,
            selector,
            in_ptr,
            in_len,
            @ptrCast(output.ptr),
            &out_len,
        );
        if (kr != kern_success) return null;
        return out_len;
    }

    pub fn callMethodScalarToStruct(
        self: Connection,
        selector: u32,
        scalars: []const u64,
        output: []u8,
    ) ?usize {
        if (comptime !supported) return null;
        var out_len: usize = output.len;
        const kr = IOConnectCallMethod(
            self.port,
            selector,
            scalars.ptr,
            @intCast(scalars.len),
            null,
            0,
            null,
            null,
            @ptrCast(output.ptr),
            &out_len,
        );
        if (kr != kern_success) return null;
        return out_len;
    }

    pub fn callScalar(self: Connection, selector: u32, scalars: []const u64) bool {
        if (comptime !supported) return false;
        const kr = IOConnectCallScalarMethod(
            self.port,
            selector,
            scalars.ptr,
            @intCast(scalars.len),
            null,
            null,
        );
        return kr == kern_success;
    }

    pub fn setNotificationPort(self: Connection, notif_type: u32, port: u32, reference: usize) bool {
        if (comptime !supported) return false;
        return IOConnectSetNotificationPort(self.port, notif_type, port, reference) == kern_success;
    }

    pub fn trap1(self: Connection, index: u32, p1: usize) bool {
        if (comptime !supported) return false;
        return IOConnectTrap1(self.port, index, p1) == kern_success;
    }

    pub fn trap4(self: Connection, index: u32, p1: usize, p2: usize, p3: usize, p4: usize) bool {
        if (comptime !supported) return false;
        return IOConnectTrap4(self.port, index, p1, p2, p3, p4) == kern_success;
    }
};

pub fn allocateNotificationPort() ?u32 {
    if (comptime !supported) return null;
    const p = IODataQueueAllocateNotificationPort();
    return if (p == 0) null else p;
}

pub fn releaseNotificationPort(port: u32) void {
    if (comptime !supported) return;
    if (port != 0) {
        _ = mach_port_mod_refs(std.c.mach_task_self(), port, mach_port_right_receive, -1);
    }
}

pub fn dataQueueAvailable(queue: *abi.IoDataQueueMemory) bool {
    if (comptime !supported) return false;
    return IODataQueueDataAvailable(queue) != 0;
}

pub fn dataQueueDequeue(queue: *abi.IoDataQueueMemory, out: []u8) ?usize {
    if (comptime !supported) return null;
    var size: u32 = @intCast(out.len);
    const kr = IODataQueueDequeue(queue, @ptrCast(out.ptr), &size);
    if (kr != io_return_success) return null;
    return size;
}

pub const WaitStatus = enum {
    signaled,
    timed_out,
    failed,
};

pub fn waitMachNotification(port: u32, timeout_ms: u32) WaitStatus {
    if (comptime !supported) return .failed;
    var msg: MachMsgEmptyRcv = .{};
    const mr = mach_msg(
        &msg,
        mach_rcv_msg | mach_rcv_timeout,
        0,
        @sizeOf(MachMsgEmptyRcv),
        port,
        timeout_ms,
        0,
    );
    if (mr == mach_msg_success) return .signaled;
    if (mr == mach_rcv_timed_out) return .timed_out;
    return .failed;
}
