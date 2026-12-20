const std = @import("std");
const builtin = @import("builtin");
const capabilities = @import("../rt/capabilities.zig");
const dynamic = @import("../dynamic/root.zig");
const block = @import("block.zig");
const dispatch = @import("dispatch.zig");
const xpc = @import("xpc.zig");

pub const required_capabilities = capabilities.host(&.{ .dynamic_loading, .virtualization });

pub const supported = builtin.os.tag == .macos;

pub const framework_path = "/System/Library/Frameworks/vmnet.framework/vmnet";

pub const Mode = enum(u64) {
    host = 1000,
    shared = 1001,
    bridged = 1002,
};

pub const Error = error{
    Failure,
    NoMemory,
    BadArgument,
    SetupIncomplete,
    Denied,
    PacketTooBig,
    BufferExhausted,
    TooManyPackets,
    SharingServiceBusy,
    NotAuthorized,
    Unsupported,
    UnknownResult,
};

pub const OpenError = error{
    UnsupportedPlatform,
    FrameworkMissing,
    SymbolMissing,
};

const Status = u32;

pub fn check(status: Status) Error!void {
    return switch (status) {
        1000 => {},
        1001 => error.Failure,
        1002 => error.NoMemory,
        1003 => error.BadArgument,
        1004 => error.SetupIncomplete,
        1005 => error.Denied,
        1006 => error.PacketTooBig,
        1007 => error.BufferExhausted,
        1008 => error.TooManyPackets,
        1009 => error.SharingServiceBusy,
        1010 => error.NotAuthorized,
        else => error.UnknownResult,
    };
}

pub const Packet = extern struct {
    size: usize,
    iov: [*]std.posix.iovec,
    iov_count: u32,
    flags: u32 = 0,
};

pub const Events = packed struct(u32) {
    packets_available: bool = false,
    reserved: u31 = 0,
};

pub const Event = struct {
    events: Events,
    estimated_packets: u64,
};

pub const Listener = struct {
    context: ?*anyopaque,
    function: *const fn (context: ?*anyopaque, event: Event) void,
};

pub const Subnet = struct {
    start: [4]u8,
    end: [4]u8,
    mask: [4]u8,
};

pub const Description = struct {
    mode: Mode = .shared,
    interface_id: ?[16]u8 = null,
    allocate_mac_address: bool = true,
    mtu: ?u64 = null,
    subnet: ?Subnet = null,
    bridged_interface: ?[:0]const u8 = null,
    segmentation_offload: bool = false,
    checksum_offload: bool = false,
    virtio_header: bool = false,
    isolation: bool = false,
};

pub const Parameters = struct {
    mac_address: ?[6]u8 = null,
    mtu: u64 = 0,
    max_packet_bytes: u64 = 0,
    interface_id: ?[16]u8 = null,
    subnet: ?Subnet = null,
    read_max_packets: u64 = 0,
    write_max_packets: u64 = 0,
};

const Handle = *opaque {};

const StartBlock = block.Literal(*const fn (*const anyopaque, Status, ?xpc.Object) callconv(.c) void);
const CompletionBlock = block.Literal(*const fn (*const anyopaque, Status) callconv(.c) void);
const EventBlock = block.Literal(*const fn (*const anyopaque, u32, ?xpc.Object) callconv(.c) void);

const Functions = struct {
    start_interface: *const fn (xpc.Object, dispatch.Queue, *const anyopaque) callconv(.c) ?Handle,
    stop_interface: *const fn (Handle, dispatch.Queue, *const anyopaque) callconv(.c) Status,
    interface_set_event_callback: *const fn (Handle, u32, ?dispatch.Queue, ?*const anyopaque) callconv(.c) Status,
    read: *const fn (Handle, [*]Packet, *c_int) callconv(.c) Status,
    write: *const fn (Handle, [*]Packet, *c_int) callconv(.c) Status,
};

const Keys = struct {
    operation_mode: [*:0]const u8,
    shared_interface_name: [*:0]const u8,
    mac_address: [*:0]const u8,
    allocate_mac_address: [*:0]const u8,
    mtu: [*:0]const u8,
    max_packet_size: [*:0]const u8,
    interface_id: [*:0]const u8,
    start_address: [*:0]const u8,
    end_address: [*:0]const u8,
    subnet_mask: [*:0]const u8,
    estimated_packets_available: [*:0]const u8,
    enable_tso: [*:0]const u8,
    enable_isolation: [*:0]const u8,
    enable_checksum_offload: ?[*:0]const u8,
    enable_virtio_header: ?[*:0]const u8,
    read_max_packets: ?[*:0]const u8,
    write_max_packets: ?[*:0]const u8,
};

fn resolveFunctions(library: *dynamic.Library) ?Functions {
    var table: Functions = undefined;
    const info = @typeInfo(Functions).@"struct";
    inline for (info.field_names, info.field_types) |name, Field| {
        @field(table, name) = library.lookup(Field, "vmnet_" ++ name) orelse return null;
    }
    return table;
}

fn resolveKeys(library: *dynamic.Library) ?Keys {
    var table: Keys = undefined;
    const info = @typeInfo(Keys).@"struct";
    inline for (info.field_names, info.field_types) |name, Field| {
        const symbol = library.lookup(*const [*:0]const u8, "vmnet_" ++ name ++ "_key");
        @field(table, name) = if (@typeInfo(Field) == .optional)
            if (symbol) |pointer| pointer.* else null
        else
            (symbol orelse return null).*;
    }
    return table;
}

pub const Framework = struct {
    library: dynamic.Library,
    functions: Functions,
    keys: Keys,

    pub fn open() OpenError!Framework {
        if (comptime !supported) return error.UnsupportedPlatform;
        var library = dynamic.Library.open(framework_path) catch return error.FrameworkMissing;
        errdefer library.close();
        return .{
            .library = library,
            .functions = resolveFunctions(&library) orelse return error.SymbolMissing,
            .keys = resolveKeys(&library) orelse return error.SymbolMissing,
        };
    }

    pub fn close(self: *Framework) void {
        self.library.close();
    }

    pub fn start(self: *const Framework, queue: dispatch.Queue, description: Description) Error!Interface {
        const object = try describe(&self.keys, description);
        defer xpc.release(object);
        var pending: Start = .{
            .keys = &self.keys,
            .done = dispatch.semaphore(0) orelse return error.NoMemory,
        };
        defer dispatch.releaseSemaphore(pending.done);
        const literal = StartBlock.init(Start.finish, &pending);
        const handle = self.functions.start_interface(object, queue, &literal) orelse return error.Failure;
        dispatch.wait(pending.done);
        try check(pending.status);
        return .{
            .handle = handle,
            .queue = queue,
            .functions = self.functions,
            .estimated_packets_key = self.keys.estimated_packets_available,
            .parameters = pending.parameters,
        };
    }
};

pub const Interface = struct {
    handle: Handle,
    queue: dispatch.Queue,
    functions: Functions,
    estimated_packets_key: [*:0]const u8,
    parameters: Parameters,
    listener: ?Listener = null,

    pub fn listen(self: *Interface, events: Events, listener: Listener) Error!void {
        self.listener = listener;
        const literal = EventBlock.init(deliver, self);
        try check(self.functions.interface_set_event_callback(self.handle, @bitCast(events), self.queue, &literal));
    }

    pub fn read(self: *const Interface, packets: []Packet) Error!usize {
        var count: c_int = @intCast(packets.len);
        try check(self.functions.read(self.handle, packets.ptr, &count));
        return @intCast(count);
    }

    pub fn write(self: *const Interface, packets: []Packet) Error!usize {
        var count: c_int = @intCast(packets.len);
        try check(self.functions.write(self.handle, packets.ptr, &count));
        return @intCast(count);
    }

    pub fn stop(self: *Interface) Error!void {
        if (self.listener != null) _ = self.functions.interface_set_event_callback(self.handle, 0, null, null);
        var pending: Completion = .{ .done = dispatch.semaphore(0) orelse return error.NoMemory };
        defer dispatch.releaseSemaphore(pending.done);
        const literal = CompletionBlock.init(Completion.finish, &pending);
        try check(self.functions.stop_interface(self.handle, self.queue, &literal));
        dispatch.wait(pending.done);
        try check(pending.status);
    }

    fn deliver(literal: *const anyopaque, events: u32, object: ?xpc.Object) callconv(.c) void {
        const self: *const Interface = @ptrCast(@alignCast(EventBlock.contextOf(literal).?));
        const listener = self.listener orelse return;
        listener.function(listener.context, .{
            .events = @bitCast(events),
            .estimated_packets = if (object) |value| xpc.unsigned(value, self.estimated_packets_key) else 0,
        });
    }
};

const Start = struct {
    keys: *const Keys,
    done: dispatch.Semaphore,
    status: Status = 0,
    parameters: Parameters = .{},

    fn finish(literal: *const anyopaque, status: Status, object: ?xpc.Object) callconv(.c) void {
        const self: *Start = @ptrCast(@alignCast(StartBlock.contextOf(literal).?));
        self.status = status;
        if (object) |value| self.parameters = readParameters(self.keys, value);
        dispatch.signal(self.done);
    }
};

const Completion = struct {
    done: dispatch.Semaphore,
    status: Status = 0,

    fn finish(literal: *const anyopaque, status: Status) callconv(.c) void {
        const self: *Completion = @ptrCast(@alignCast(CompletionBlock.contextOf(literal).?));
        self.status = status;
        dispatch.signal(self.done);
    }
};

fn describe(keys: *const Keys, description: Description) Error!xpc.Object {
    const object = xpc.dictionary() orelse return error.NoMemory;
    errdefer xpc.release(object);
    xpc.setUnsigned(object, keys.operation_mode, @backingInt(description.mode));
    if (description.interface_id) |*id| xpc.setUuid(object, keys.interface_id, id);
    if (!description.allocate_mac_address) xpc.setBool(object, keys.allocate_mac_address, false);
    if (description.mtu) |mtu| xpc.setUnsigned(object, keys.mtu, mtu);
    if (description.subnet) |subnet| {
        var text: [16]u8 = undefined;
        xpc.setString(object, keys.start_address, formatAddress(&text, subnet.start));
        xpc.setString(object, keys.end_address, formatAddress(&text, subnet.end));
        xpc.setString(object, keys.subnet_mask, formatAddress(&text, subnet.mask));
    }
    if (description.bridged_interface) |name| xpc.setString(object, keys.shared_interface_name, name.ptr);
    if (description.segmentation_offload) xpc.setBool(object, keys.enable_tso, true);
    if (description.isolation) xpc.setBool(object, keys.enable_isolation, true);
    if (description.checksum_offload) xpc.setBool(object, keys.enable_checksum_offload orelse return error.Unsupported, true);
    if (description.virtio_header) xpc.setBool(object, keys.enable_virtio_header orelse return error.Unsupported, true);
    return object;
}

fn readParameters(keys: *const Keys, object: xpc.Object) Parameters {
    return .{
        .mac_address = if (xpc.string(object, keys.mac_address)) |text| parseMacAddress(text) else null,
        .mtu = xpc.unsigned(object, keys.mtu),
        .max_packet_bytes = xpc.unsigned(object, keys.max_packet_size),
        .interface_id = xpc.uuid(object, keys.interface_id),
        .subnet = readSubnet(keys, object),
        .read_max_packets = if (keys.read_max_packets) |key| xpc.unsigned(object, key) else 0,
        .write_max_packets = if (keys.write_max_packets) |key| xpc.unsigned(object, key) else 0,
    };
}

fn readSubnet(keys: *const Keys, object: xpc.Object) ?Subnet {
    return .{
        .start = parseAddress(xpc.string(object, keys.start_address) orelse return null) orelse return null,
        .end = parseAddress(xpc.string(object, keys.end_address) orelse return null) orelse return null,
        .mask = parseAddress(xpc.string(object, keys.subnet_mask) orelse return null) orelse return null,
    };
}

pub fn parseMacAddress(text: []const u8) ?[6]u8 {
    var address: [6]u8 = undefined;
    var parts = std.mem.splitScalar(u8, text, ':');
    for (&address) |*octet| {
        const part = parts.next() orelse return null;
        if (part.len == 0 or part.len > 2) return null;
        octet.* = std.fmt.parseInt(u8, part, 16) catch return null;
    }
    return if (parts.next() == null) address else null;
}

pub fn parseAddress(text: []const u8) ?[4]u8 {
    var address: [4]u8 = undefined;
    var parts = std.mem.splitScalar(u8, text, '.');
    for (&address) |*octet| {
        const part = parts.next() orelse return null;
        if (part.len == 0 or part.len > 3) return null;
        octet.* = std.fmt.parseInt(u8, part, 10) catch return null;
    }
    return if (parts.next() == null) address else null;
}

fn formatAddress(buffer: *[16]u8, address: [4]u8) [:0]const u8 {
    return std.mem.printSentinel(buffer, "{d}.{d}.{d}.{d}", .{ address[0], address[1], address[2], address[3] }, 0) catch unreachable;
}
