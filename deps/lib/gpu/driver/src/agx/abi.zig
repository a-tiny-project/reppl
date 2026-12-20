const builtin = @import("builtin");
const std = @import("std");

pub const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;

pub const qualified_build = "25G83";
pub const qualified_class = "AGXAcceleratorG16X";
pub const qualified_source_version = "353.14";
pub const qualified_device = "gpu,t6041";

pub const client_type: u32 = 0x100005;
pub const selector_id_range: u32 = 6;
pub const selector_create_queue: u32 = 7;
pub const selector_release_queue: u32 = 8;
pub const selector_allocate: u32 = 9;
pub const selector_create_shared: u32 = 14;
pub const selector_release_shared: u32 = 15;
pub const selector_create_notification: u32 = 16;
pub const selector_release_notification: u32 = 17;
pub const selector_bind_notification: u32 = 28;
pub const trap_submit: u32 = 0;
pub const trap_free: u32 = 1;

pub const shared_region_bytes: u32 = 16384;
pub const max_in_flight_slots: usize = 4;
pub const max_bindings: usize = 37;
pub const sys_buf_groups: u32 = 35;
pub const sys_buf_tpg: u32 = 36;
pub const max_dispatches: usize = 32;
pub const max_segment_resources: usize = 64;
pub const max_uniform_slots: u32 = 128;

pub const Stamp = u64;

pub const Error = error{
    UnsupportedPlatform,
    DeviceAbsent,
    UnsupportedDriver,
    OpenFailed,
    QueueCreateFailed,
    NotificationCreateFailed,
    SharedCreateFailed,
    IdRangeFailed,
    AllocateFailed,
    FreeFailed,
    SubmitFailed,
    Timeout,
    CompletionError,
    Quarantined,
    InvalidArgument,
    BufferTooSmall,
    OutOfCodeSpace,
    TooManyResources,
    TooManyDispatches,
    MalformedArchive,
    KernelNotFound,
    UnsupportedKernel,
};

pub const DriverIdentity = struct {
    build_buf: [64]u8 = @splat(0),
    build_len: u8 = 0,
    class_buf: [64]u8 = @splat(0),
    class_len: u8 = 0,
    source_buf: [64]u8 = @splat(0),
    source_len: u8 = 0,
    device_buf: [64]u8 = @splat(0),
    device_len: u8 = 0,

    pub fn build(self: *const DriverIdentity) []const u8 {
        return self.build_buf[0..self.build_len];
    }

    pub fn className(self: *const DriverIdentity) []const u8 {
        return self.class_buf[0..self.class_len];
    }

    pub fn sourceVersion(self: *const DriverIdentity) []const u8 {
        return self.source_buf[0..self.source_len];
    }

    pub fn deviceName(self: *const DriverIdentity) []const u8 {
        return self.device_buf[0..self.device_len];
    }

    pub fn isQualified(self: *const DriverIdentity) bool {
        return std.mem.eql(u8, self.build(), qualified_build) and
            std.mem.eql(u8, self.className(), qualified_class) and
            std.mem.eql(u8, self.sourceVersion(), qualified_source_version) and
            std.mem.eql(u8, self.deviceName(), qualified_device);
    }

    pub fn fromSlices(
        build_str: []const u8,
        class_str: []const u8,
        source_str: []const u8,
        device_str: []const u8,
    ) DriverIdentity {
        var id: DriverIdentity = .{};
        id.build_len = copyBounded(&id.build_buf, build_str);
        id.class_len = copyBounded(&id.class_buf, class_str);
        id.source_len = copyBounded(&id.source_buf, source_str);
        id.device_len = copyBounded(&id.device_buf, device_str);
        return id;
    }

    fn copyBounded(dst: *[64]u8, src: []const u8) u8 {
        const n = @min(dst.len, src.len);
        @memcpy(dst[0..n], src[0..n]);
        return @intCast(n);
    }
};

pub const BufferKind = enum {
    code_rx,
    data_rw,
    helper,
    stream,
    arg,
    aux,
    iosurface,
};

pub const QueueCreateRequest = extern struct {
    name: [1024]u8 = @splat(0),
    flags: [4]u32 = .{ 2, 0, std.math.maxInt(u32), 1 },

    pub fn init(label: []const u8) QueueCreateRequest {
        var req: QueueCreateRequest = .{};
        const n = @min(req.name.len - 1, label.len);
        @memcpy(req.name[0..n], label[0..n]);
        return req;
    }
};

pub const QueueCreateResponse = extern struct {
    handle: u32 = 0,
    pad: u32 = 0,
    opaque_id: u64 = 0,
};

pub const NotificationCreateResponse = extern struct {
    cpu_address: u64 = 0,
    handle: u32 = 0,
    pad: u32 = 0,
};

pub const SharedCreateResponse = extern struct {
    cpu_address: u64 = 0,
    size: u32 = 0,
    handle: u32 = 0,
};

pub const AllocateRequest = extern struct {
    words: [13]u64 = @splat(0),

    pub fn forKind(size: u64, kind: BufferKind) AllocateRequest {
        var req: AllocateRequest = .{};
        switch (kind) {
            .code_rx => {
                req.words[1] = 0x100010001;
                req.words[2] = 0x43001000101;
                req.words[11] = 0x1808000000;
            },
            .data_rw, .aux, .iosurface => {
                req.words[1] = 0x100010001;
                req.words[2] = 0x47001000101;
                req.words[11] = 0;
            },
            .helper => {
                req.words[1] = 0x100018000;
                req.words[2] = 0x443001000101;
                req.words[11] = 0x18000000;
            },
            .stream => {
                req.words[1] = 0x100018000;
                req.words[2] = 0x443001000101;
                req.words[11] = 0x4008000000;
            },
            .arg => {
                req.words[1] = 0x10001a980;
                req.words[2] = 0x443001000101;
                req.words[11] = 0x18000000;
            },
        }
        req.words[9] = size;
        return req;
    }

    pub fn forAlias(parent_cpu: u64, parent_size: u64, parent_handle: u32, offset: u64) AllocateRequest {
        var req: AllocateRequest = .{};
        req.words[0] = 0x80;
        req.words[1] = 0x100010001;
        req.words[2] = 0xc3001000101;
        req.words[7] = parent_cpu + offset;
        req.words[8] = parent_cpu;
        req.words[9] = parent_size;
        req.words[10] = parent_handle;
        req.words[11] = 0;
        return req;
    }

    pub fn forIOSurface(surface_id: u32) AllocateRequest {
        var req: AllocateRequest = .{};
        req.words[0] = 0x82;
        req.words[1] = 0x100010001;
        req.words[2] = 0x47001000101;
        req.words[7] = surface_id;
        return req;
    }
};

pub const AllocateResponse = extern struct {
    gpu_address: u64 = 0,
    cpu_address: u64 = 0,
    reserved0: [2]u64 = @splat(0),
    reserved1: u32 = 0,
    handle: u32 = 0,
    reserved2: [5]u64 = @splat(0),
    mapped_size: u64 = 0,
};

pub const SubmissionPacket = extern struct {
    command_shared: u32 = 0,
    segment_shared: u32 = 0,
    reserved0: u64 = 0,
    token0: u64 = 0,
    token1: u64 = 0,
    reserved1: [4]u64 = @splat(0),
};

pub const NotificationRecord = extern struct {
    token: u64 = 0,
    timestamp0: u64 = 0,
    timestamp1: u64 = 0,
    status: u64 = 0,
    reserved: u64 = 0,
};

pub const IoDataQueueMemory = extern struct {
    queue_size: u32,
    head: u32,
    tail: u32,
};

pub const SegmentResource = struct {
    handle: u32,
    access: u32,
    flags: u16,
};

pub const CdmDispatch = extern struct {
    word0: u32,
    word1: u32,
    helper_offset_64: u32,
    word3: u32,
    total_threads: [3]u32,
    threads_per_group: [3]u32,
    barrier: u32,
};

comptime {
    if (@sizeOf(QueueCreateRequest) != 1040) @compileError("QueueCreateRequest size");
    if (@offsetOf(QueueCreateRequest, "flags") != 1024) @compileError("QueueCreateRequest.flags offset");
    if (@sizeOf(QueueCreateResponse) != 16) @compileError("QueueCreateResponse size");
    if (@offsetOf(QueueCreateResponse, "opaque_id") != 8) @compileError("QueueCreateResponse.opaque_id offset");
    if (@sizeOf(NotificationCreateResponse) != 16) @compileError("NotificationCreateResponse size");
    if (@offsetOf(NotificationCreateResponse, "handle") != 8) @compileError("NotificationCreateResponse.handle offset");
    if (@sizeOf(SharedCreateResponse) != 16) @compileError("SharedCreateResponse size");
    if (@offsetOf(SharedCreateResponse, "size") != 8) @compileError("SharedCreateResponse.size offset");
    if (@offsetOf(SharedCreateResponse, "handle") != 12) @compileError("SharedCreateResponse.handle offset");
    if (@sizeOf(AllocateRequest) != 104) @compileError("AllocateRequest size");
    if (@sizeOf(AllocateResponse) != 88) @compileError("AllocateResponse size");
    if (@offsetOf(AllocateResponse, "handle") != 36) @compileError("AllocateResponse.handle offset");
    if (@offsetOf(AllocateResponse, "mapped_size") != 80) @compileError("AllocateResponse.mapped_size offset");
    if (@sizeOf(SubmissionPacket) != 64) @compileError("SubmissionPacket size");
    if (@offsetOf(SubmissionPacket, "token0") != 16) @compileError("SubmissionPacket.token0 offset");
    if (@offsetOf(SubmissionPacket, "token1") != 24) @compileError("SubmissionPacket.token1 offset");
    if (@sizeOf(NotificationRecord) != 40) @compileError("NotificationRecord size");
    if (@offsetOf(NotificationRecord, "status") != 24) @compileError("NotificationRecord.status offset");
    if (@sizeOf(IoDataQueueMemory) != 12) @compileError("IoDataQueueMemory size");
    if (@sizeOf(CdmDispatch) != 44) @compileError("CdmDispatch size");
}
