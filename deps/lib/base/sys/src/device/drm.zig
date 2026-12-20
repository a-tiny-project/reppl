const builtin = @import("builtin");
const std = @import("std");
const time = @import("../time/time.zig");

pub const supported = builtin.os.tag == .linux;

const linux = std.os.linux;

pub const Error = error{
    UnsupportedPlatform,
    OpenFailed,
    AccessDenied,
    DeviceMismatch,
    Unsupported,
    InvalidHandle,
    OutOfMemory,
    Timeout,
    Failed,
};

pub const DeviceNumber = struct {
    major: u32,
    minor: u32,

    pub fn fromRaw(encoded: u64) DeviceNumber {
        return .{
            .major = @intCast(((encoded >> 8) & 0xfff) | ((encoded >> 32) & 0xffff_f000)),
            .minor = @intCast((encoded & 0xff) | ((encoded >> 12) & 0xffff_ff00)),
        };
    }

    pub fn raw(self: DeviceNumber) u64 {
        const major: u64 = self.major;
        const minor: u64 = self.minor;
        return (minor & 0xff) | ((major & 0xfff) << 8) | ((minor & ~@as(u64, 0xff)) << 12) | ((major & ~@as(u64, 0xfff)) << 32);
    }
};

pub const Syncobj = struct {
    handle: u32,
};

pub const GemHandle = struct {
    handle: u32,
};

pub const PrimeExportOptions = struct {
    read_write: bool = true,

    pub fn kernelFlags(self: PrimeExportOptions) u32 {
        var flags: u32 = drm_cloexec;
        if (self.read_write) flags |= drm_rdwr;
        return flags;
    }
};

pub const DriverVersion = struct {
    major: i32 = 0,
    minor: i32 = 0,
    patchlevel: i32 = 0,
    name_buf: [64]u8 = @splat(0),
    name_len: u8 = 0,

    pub fn name(self: *const DriverVersion) []const u8 {
        return self.name_buf[0..self.name_len];
    }

    pub fn isDriver(self: *const DriverVersion, expected: []const u8) bool {
        return std.mem.eql(u8, self.name(), expected);
    }

    pub fn isNvidia(self: *const DriverVersion) bool {
        return self.isDriver(nvidia.driver_name);
    }
};

const ioctl_base: u32 = 'd';
const drm_command_base: u8 = 0x40;
const drm_cloexec: u32 = 0o2000000;
const drm_rdwr: u32 = 2;

fn io(number: u8) u32 {
    return (ioctl_base << 8) | number;
}

fn iow(number: u8, comptime T: type) u32 {
    return (1 << 30) | (@as(u32, @sizeOf(T)) << 16) | (ioctl_base << 8) | number;
}

fn iowr(number: u8, comptime T: type) u32 {
    return (3 << 30) | (@as(u32, @sizeOf(T)) << 16) | (ioctl_base << 8) | number;
}

const DrmVersionRaw = extern struct {
    version_major: i32 = 0,
    version_minor: i32 = 0,
    version_patchlevel: i32 = 0,
    _pad0: u32 = 0,
    name_len: usize = 0,
    name: u64 = 0,
    date_len: usize = 0,
    date: u64 = 0,
    desc_len: usize = 0,
    desc: u64 = 0,
};

const GemCloseRaw = extern struct {
    handle: u32,
    pad: u32 = 0,
};

const PrimeHandleRaw = extern struct {
    handle: u32 = 0,
    flags: u32 = 0,
    fd: i32 = -1,
};

const SyncobjCreate = extern struct {
    handle: u32 = 0,
    flags: u32 = 0,
};

const SyncobjDestroy = extern struct {
    handle: u32,
    pad: u32 = 0,
};

const SyncobjHandle = extern struct {
    handle: u32 = 0,
    flags: u32 = 0,
    fd: i32 = -1,
    pad: u32 = 0,
    point: u64 = 0,
};

const SyncobjTimelineWait = extern struct {
    handles: u64,
    points: u64,
    timeout_nsec: i64,
    count_handles: u32,
    flags: u32,
    first_signaled: u32 = 0,
    pad: u32 = 0,
    deadline_nsec: u64 = 0,
};

const SyncobjTimelineArray = extern struct {
    handles: u64,
    points: u64,
    count_handles: u32,
    flags: u32 = 0,
};

const ioctl_version = iowr(0x00, DrmVersionRaw);
const ioctl_gem_close = iow(0x09, GemCloseRaw);
const ioctl_prime_handle_to_fd = iowr(0x2D, PrimeHandleRaw);
const ioctl_prime_fd_to_handle = iowr(0x2E, PrimeHandleRaw);
const ioctl_syncobj_create = iowr(0xBF, SyncobjCreate);
const ioctl_syncobj_destroy = iowr(0xC0, SyncobjDestroy);
const ioctl_syncobj_handle_to_fd = iowr(0xC1, SyncobjHandle);
const ioctl_syncobj_fd_to_handle = iowr(0xC2, SyncobjHandle);
const ioctl_syncobj_timeline_wait = iowr(0xCA, SyncobjTimelineWait);
const ioctl_syncobj_query = iowr(0xCB, SyncobjTimelineArray);
const ioctl_syncobj_timeline_signal = iowr(0xCD, SyncobjTimelineArray);

const handle_to_fd_export_sync_file: u32 = 1 << 0;
const fd_to_handle_import_sync_file: u32 = 1 << 0;
const syncobj_fd_timeline: u32 = 1 << 1;
const wait_for_submit: u32 = 1 << 1;

pub const RenderNode = struct {
    fd: i32,

    pub fn open(device: DeviceNumber) Error!RenderNode {
        if (comptime !supported) return error.UnsupportedPlatform;
        var path_buffer: [32]u8 = undefined;
        const path = std.fmt.bufPrintSentinel(&path_buffer, "/dev/dri/renderD{d}", .{device.minor}, 0) catch
            return error.OpenFailed;
        const rc = linux.open(path, .{ .ACCMODE = .RDWR, .CLOEXEC = true }, 0);
        const fd: i32 = switch (linux.errno(rc)) {
            .SUCCESS => @intCast(rc),
            .ACCES, .PERM => return error.AccessDenied,
            else => return error.OpenFailed,
        };
        errdefer _ = linux.close(fd);
        var status = std.mem.zeroes(linux.Statx);
        const result = linux.statx(fd, "", linux.AT.EMPTY_PATH, .{ .TYPE = true }, &status);
        if (linux.errno(result) != .SUCCESS) return error.OpenFailed;
        if (status.rdev_major != device.major or status.rdev_minor != device.minor) return error.DeviceMismatch;
        return .{ .fd = fd };
    }

    pub fn openMinor(minor: u32) Error!RenderNode {
        if (comptime !supported) return error.UnsupportedPlatform;
        if (minor < 128) return error.DeviceMismatch;
        var path_buffer: [32]u8 = undefined;
        const path = std.fmt.bufPrintSentinel(&path_buffer, "/dev/dri/renderD{d}", .{minor}, 0) catch
            return error.OpenFailed;
        const rc = linux.open(path, .{ .ACCMODE = .RDWR, .CLOEXEC = true }, 0);
        const fd: i32 = switch (linux.errno(rc)) {
            .SUCCESS => @intCast(rc),
            .ACCES, .PERM => return error.AccessDenied,
            else => return error.OpenFailed,
        };
        errdefer _ = linux.close(fd);
        var status = std.mem.zeroes(linux.Statx);
        const result = linux.statx(fd, "", linux.AT.EMPTY_PATH, .{ .TYPE = true }, &status);
        if (linux.errno(result) != .SUCCESS) return error.OpenFailed;
        if (status.rdev_minor != minor) return error.DeviceMismatch;
        return .{ .fd = fd };
    }

    pub fn close(self: RenderNode) void {
        if (comptime !supported) return;
        _ = linux.close(self.fd);
    }

    pub fn deviceNumber(self: RenderNode) Error!DeviceNumber {
        return deviceFromFd(self.fd);
    }

    pub fn driverVersion(self: RenderNode) Error!DriverVersion {
        var out = DriverVersion{};
        var raw = DrmVersionRaw{
            .name_len = out.name_buf.len,
            .name = @intFromPtr(&out.name_buf[0]),
        };
        try self.call(ioctl_version, &raw);
        out.major = raw.version_major;
        out.minor = raw.version_minor;
        out.patchlevel = raw.version_patchlevel;
        const bounded = @min(raw.name_len, out.name_buf.len);
        const trimmed = std.mem.sliceTo(out.name_buf[0..bounded], 0);
        out.name_len = @intCast(trimmed.len);
        return out;
    }

    pub fn closeGem(self: RenderNode, gem: GemHandle) void {
        var request = GemCloseRaw{ .handle = gem.handle };
        self.call(ioctl_gem_close, &request) catch {};
    }

    pub fn primeHandleToFd(self: RenderNode, gem: GemHandle, options: PrimeExportOptions) Error!i32 {
        var request = PrimeHandleRaw{
            .handle = gem.handle,
            .flags = options.kernelFlags(),
            .fd = -1,
        };
        try self.call(ioctl_prime_handle_to_fd, &request);
        if (request.fd < 0) return error.Failed;
        return request.fd;
    }

    pub fn primeFdToHandle(self: RenderNode, dmabuf_fd: i32) Error!GemHandle {
        if (dmabuf_fd < 0) return error.InvalidHandle;
        var request = PrimeHandleRaw{
            .handle = 0,
            .flags = 0,
            .fd = dmabuf_fd,
        };
        try self.call(ioctl_prime_fd_to_handle, &request);
        if (request.handle == 0) return error.Failed;
        return .{ .handle = request.handle };
    }

    pub fn createSyncobj(self: RenderNode) Error!Syncobj {
        var request = SyncobjCreate{};
        try self.call(ioctl_syncobj_create, &request);
        return .{ .handle = request.handle };
    }

    pub fn destroySyncobj(self: RenderNode, syncobj: Syncobj) void {
        var request = SyncobjDestroy{ .handle = syncobj.handle };
        self.call(ioctl_syncobj_destroy, &request) catch {};
    }

    pub fn exportSyncobj(self: RenderNode, syncobj: Syncobj) Error!i32 {
        var request = SyncobjHandle{ .handle = syncobj.handle };
        try self.call(ioctl_syncobj_handle_to_fd, &request);
        return request.fd;
    }

    pub fn importSyncobj(self: RenderNode, fd: i32) Error!Syncobj {
        var request = SyncobjHandle{ .fd = fd };
        try self.call(ioctl_syncobj_fd_to_handle, &request);
        return .{ .handle = request.handle };
    }

    pub fn exportSyncFile(self: RenderNode, syncobj: Syncobj, point: u64) Error!i32 {
        var request = SyncobjHandle{
            .handle = syncobj.handle,
            .flags = if (point != 0)
                handle_to_fd_export_sync_file | syncobj_fd_timeline
            else
                handle_to_fd_export_sync_file,
            .fd = -1,
            .point = point,
        };
        try self.call(ioctl_syncobj_handle_to_fd, &request);
        if (request.fd < 0) return error.Failed;
        return request.fd;
    }

    pub fn importSyncFile(self: RenderNode, syncobj: Syncobj, point: u64, sync_file: i32) Error!void {
        std.debug.assert(point != 0);
        var request = SyncobjHandle{
            .handle = syncobj.handle,
            .flags = fd_to_handle_import_sync_file | syncobj_fd_timeline,
            .fd = sync_file,
            .point = point,
        };
        try self.call(ioctl_syncobj_fd_to_handle, &request);
    }

    pub fn waitPoint(self: RenderNode, syncobj: Syncobj, point: u64, deadline_ns: i64) Error!void {
        var handle = syncobj.handle;
        var wanted = point;
        var request = SyncobjTimelineWait{
            .handles = @intFromPtr(&handle),
            .points = @intFromPtr(&wanted),
            .timeout_nsec = deadline_ns,
            .count_handles = 1,
            .flags = wait_for_submit,
        };
        try self.call(ioctl_syncobj_timeline_wait, &request);
    }

    pub fn signalledPoint(self: RenderNode, syncobj: Syncobj) Error!u64 {
        var handle = syncobj.handle;
        var point: u64 = 0;
        var request = SyncobjTimelineArray{
            .handles = @intFromPtr(&handle),
            .points = @intFromPtr(&point),
            .count_handles = 1,
        };
        try self.call(ioctl_syncobj_query, &request);
        return point;
    }

    pub fn signalPoint(self: RenderNode, syncobj: Syncobj, point: u64) Error!void {
        var handle = syncobj.handle;
        var signalled = point;
        var request = SyncobjTimelineArray{
            .handles = @intFromPtr(&handle),
            .points = @intFromPtr(&signalled),
            .count_handles = 1,
        };
        try self.call(ioctl_syncobj_timeline_signal, &request);
    }

    fn call(self: RenderNode, request_code: u32, argument: anytype) Error!void {
        return self.callRaw(request_code, @intFromPtr(argument));
    }

    fn callNoArg(self: RenderNode, request_code: u32) Error!void {
        return self.callRaw(request_code, 0);
    }

    fn callRaw(self: RenderNode, request_code: u32, argument: usize) Error!void {
        if (comptime !supported) return error.UnsupportedPlatform;
        while (true) {
            const rc = linux.ioctl(self.fd, request_code, argument);
            return switch (linux.errno(rc)) {
                .SUCCESS => {},
                .INTR, .AGAIN => continue,
                .TIME => error.Timeout,
                .NOENT, .BADF => error.InvalidHandle,
                .NOMEM => error.OutOfMemory,
                .ACCES, .PERM => error.AccessDenied,
                .INVAL, .NOTTY, .OPNOTSUPP => error.Unsupported,
                else => error.Failed,
            };
        }
    }
};

pub const nvidia = struct {
    pub const driver_name: []const u8 = "nvidia-drm";
    pub const linear_modifier: u64 = 0;
    pub const gem_alloc_no_scanout: u32 = 1 << 0;

    pub const DriverBranch = enum(u32) {
        r580 = 580,
        r620 = 620,
    };

    pub const GemObjectType = enum(u32) {
        nvkms = 0,
        user_memory = 1,
        dmabuf = 2,
        semsurf_fence_ctx = 3,
        _,
    };

    pub const FenceContext = struct {
        handle: u32,
    };

    pub const BlockLinearLayout = struct {
        log2_gobs_y: u4,
        pitch_in_blocks: u32,
        generic_memory: bool = true,
    };

    pub const SurfaceLayout = union(enum) {
        pitch,
        block_linear: BlockLinearLayout,
    };

    pub const DevInfo = struct {
        gpu_id: u32 = 0,
        mig_device: u32 = 0,
        primary_index: u32 = 0,
        supports_alloc: bool = false,
        generic_page_kind: u8 = 0,
        page_kind_generation: u8 = 0,
        sector_layout: u8 = 0,
        supports_sync_fd: bool = false,
        supports_semsurf: bool = false,

        pub fn blockLinearModifier(self: DevInfo, log2_block_height: u4) u64 {
            return blockLinearModifierFor(
                self.generic_page_kind,
                self.page_kind_generation,
                self.sector_layout,
                log2_block_height,
            );
        }
    };

    pub const DiscoveredNode = struct {
        node: RenderNode,
        device: DeviceNumber,
        dev_info: DevInfo,
    };

    pub const v580 = struct {
        pub const NvKmsKapiPrivSurfaceParams = extern struct {
            layout: u32 = 1,
            log2_gobs_x: u32 = 0,
            log2_gobs_y: u32 = 0,
            log2_gobs_z: u32 = 0,
            pitch_in_blocks: u32 = 0,
            generic_memory: u8 = 0,
            _pad0: [3]u8 = .{ 0, 0, 0 },
        };

        pub const NvKmsKapiPrivImportMemoryParams = extern struct {
            mem_fd: i32,
            surface_params: NvKmsKapiPrivSurfaceParams = .{},
        };

        pub const NvKmsKapiPrivExportMemoryParams = extern struct {
            mem_fd: i32,
        };

        pub const NvKmsKapiPrivImportSemaphoreSurfaceParams = extern struct {
            h_client: u32,
            h_semaphore_surface: u32,
            semaphore_surface_size: u64,
        };

        pub const GetDevInfoParams = extern struct {
            gpu_id: u32 = 0,
            mig_device: u32 = 0,
            primary_index: u32 = 0,
            supports_alloc: u32 = 0,
            generic_page_kind: u32 = 0,
            page_kind_generation: u32 = 0,
            sector_layout: u32 = 0,
            supports_sync_fd: u32 = 0,
            supports_semsurf: u32 = 0,
        };

        pub const GemImportNvkmsMemoryParams = extern struct {
            mem_size: u64,
            nvkms_params_ptr: u64,
            nvkms_params_size: u64,
            handle: u32 = 0,
            _pad0: u32 = 0,
        };

        pub const GemExportNvkmsMemoryParams = extern struct {
            handle: u32,
            _pad0: u32 = 0,
            nvkms_params_ptr: u64,
            nvkms_params_size: u64,
        };

        pub const GemMapOffsetParams = extern struct {
            handle: u32,
            _pad0: u32 = 0,
            offset: u64 = 0,
        };

        pub const GemAllocNvkmsMemoryParams = extern struct {
            handle: u32 = 0,
            block_linear: u8 = 0,
            compressible: u8 = 0,
            _pad0: u16 = 0,
            memory_size: u64,
            flags: u32 = 0,
            _pad1: u32 = 0,
        };

        pub const GemExportDmabufMemoryParams = extern struct {
            handle: u32,
            _pad0: u32 = 0,
            nvkms_params_ptr: u64,
            nvkms_params_size: u64,
        };

        pub const GemIdentifyObjectParams = extern struct {
            handle: u32,
            object_type: u32 = 0,
        };

        pub const SemsurfFenceCtxCreateParams = extern struct {
            index: u64,
            nvkms_params_ptr: u64,
            nvkms_params_size: u64,
            handle: u32 = 0,
            _pad0: u32 = 0,
        };

        pub const SemsurfFenceCreateParams = extern struct {
            fence_context_handle: u32,
            timeout_value_ms: u32 = 0,
            wait_value: u64,
            fd: i32 = -1,
            _pad0: u32 = 0,
        };

        pub const SemsurfFenceWaitParams = extern struct {
            fence_context_handle: u32,
            fd: i32,
            pre_wait_value: u64 = 0,
            post_wait_value: u64,
        };

        pub const SemsurfFenceAttachParams = extern struct {
            handle: u32,
            fence_context_handle: u32,
            timeout_value_ms: u32 = 0,
            shared: u32 = 0,
            wait_value: u64,
        };

        pub const ioctl_gem_import_nvkms_memory = iowr(drm_command_base + 0x01, GemImportNvkmsMemoryParams);
        pub const ioctl_get_dev_info = iowr(drm_command_base + 0x03, GetDevInfoParams);
        pub const ioctl_fence_supported = io(drm_command_base + 0x04);
        pub const ioctl_gem_export_nvkms_memory = iowr(drm_command_base + 0x09, GemExportNvkmsMemoryParams);
        pub const ioctl_gem_map_offset = iowr(drm_command_base + 0x0A, GemMapOffsetParams);
        pub const ioctl_gem_alloc_nvkms_memory = iowr(drm_command_base + 0x0B, GemAllocNvkmsMemoryParams);
        pub const ioctl_gem_export_dmabuf_memory = iowr(drm_command_base + 0x0D, GemExportDmabufMemoryParams);
        pub const ioctl_gem_identify_object = iowr(drm_command_base + 0x0E, GemIdentifyObjectParams);
        pub const ioctl_dmabuf_supported = io(drm_command_base + 0x0F);
        pub const ioctl_semsurf_fence_ctx_create = iowr(drm_command_base + 0x14, SemsurfFenceCtxCreateParams);
        pub const ioctl_semsurf_fence_create = iowr(drm_command_base + 0x15, SemsurfFenceCreateParams);
        pub const ioctl_semsurf_fence_wait = iow(drm_command_base + 0x16, SemsurfFenceWaitParams);
        pub const ioctl_semsurf_fence_attach = iow(drm_command_base + 0x17, SemsurfFenceAttachParams);
    };

    pub const v620 = struct {
        pub const NvKmsKapiPrivSurfaceParams = extern struct {
            layout: u32 = 1,
            log2_gobs_x: u32 = 0,
            log2_gobs_y: u32 = 0,
            log2_gobs_z: u32 = 0,
            pitch_in_blocks: u32 = 0,
            generic_memory: u8 = 0,
            _pad0: [3]u8 = .{ 0, 0, 0 },
        };

        pub const NvKmsKapiPrivImportMemoryParams = extern struct {
            mem_fd: i32,
            surface_params: NvKmsKapiPrivSurfaceParams = .{},
        };

        pub const NvKmsKapiPrivExportMemoryParams = extern struct {
            mem_fd: i32,
        };

        pub const NvKmsKapiPrivImportSemaphoreSurfaceParams = extern struct {
            h_client: u32,
            h_semaphore_surface: u32,
            semaphore_surface_size: u64,
        };

        pub const GetDevInfoParams = extern struct {
            gpu_id: u32 = 0,
            mig_device: u32 = 0,
            primary_index: u32 = 0,
            supports_alloc: u32 = 0,
            generic_page_kind: u32 = 0,
            page_kind_generation: u32 = 0,
            sector_layout: u32 = 0,
            supports_sync_fd: u32 = 0,
            supports_semsurf: u32 = 0,
        };

        pub const GemImportNvkmsMemoryParams = extern struct {
            mem_size: u64,
            nvkms_params_ptr: u64,
            nvkms_params_size: u64,
            handle: u32 = 0,
            _pad0: u32 = 0,
        };

        pub const GemExportNvkmsMemoryParams = extern struct {
            handle: u32,
            _pad0: u32 = 0,
            nvkms_params_ptr: u64,
            nvkms_params_size: u64,
        };

        pub const GemMapOffsetParams = extern struct {
            handle: u32,
            _pad0: u32 = 0,
            offset: u64 = 0,
        };

        pub const GemAllocNvkmsMemoryParams = extern struct {
            handle: u32 = 0,
            block_linear: u8 = 0,
            compressible: u8 = 0,
            _pad0: u16 = 0,
            memory_size: u64,
            flags: u32 = 0,
            _pad1: u32 = 0,
        };

        pub const GemExportDmabufMemoryParams = extern struct {
            handle: u32,
            _pad0: u32 = 0,
            nvkms_params_ptr: u64,
            nvkms_params_size: u64,
        };

        pub const GemIdentifyObjectParams = extern struct {
            handle: u32,
            object_type: u32 = 0,
        };

        pub const SemsurfFenceCtxCreateParams = extern struct {
            index: u64,
            nvkms_params_ptr: u64,
            nvkms_params_size: u64,
            handle: u32 = 0,
            _pad0: u32 = 0,
        };

        pub const SemsurfFenceCreateParams = extern struct {
            fence_context_handle: u32,
            timeout_value_ms: u32 = 0,
            wait_value: u64,
            fd: i32 = -1,
            _pad0: u32 = 0,
        };

        pub const SemsurfFenceWaitParams = extern struct {
            fence_context_handle: u32,
            fd: i32,
            pre_wait_value: u64 = 0,
            post_wait_value: u64,
        };

        pub const SemsurfFenceAttachParams = extern struct {
            handle: u32,
            fence_context_handle: u32,
            timeout_value_ms: u32 = 0,
            shared: u32 = 0,
            wait_value: u64,
        };

        pub const SemsurfExportToSyncobjPointParams = extern struct {
            fence_context_handle: u32,
            syncobj_handle: u32,
            wait_value: u64,
            syncobj_point: u64,
        };

        pub const SyncobjGetSyncfdParams = extern struct {
            syncobj_handle: u32,
            fd: i32 = -1,
            syncobj_point: u64,
        };

        pub const ioctl_gem_import_nvkms_memory = iowr(drm_command_base + 0x01, GemImportNvkmsMemoryParams);
        pub const ioctl_get_dev_info = iowr(drm_command_base + 0x03, GetDevInfoParams);
        pub const ioctl_fence_supported = io(drm_command_base + 0x04);
        pub const ioctl_gem_export_nvkms_memory = iowr(drm_command_base + 0x09, GemExportNvkmsMemoryParams);
        pub const ioctl_gem_map_offset = iowr(drm_command_base + 0x0A, GemMapOffsetParams);
        pub const ioctl_gem_alloc_nvkms_memory = iowr(drm_command_base + 0x0B, GemAllocNvkmsMemoryParams);
        pub const ioctl_gem_export_dmabuf_memory = iowr(drm_command_base + 0x0D, GemExportDmabufMemoryParams);
        pub const ioctl_gem_identify_object = iowr(drm_command_base + 0x0E, GemIdentifyObjectParams);
        pub const ioctl_dmabuf_supported = io(drm_command_base + 0x0F);
        pub const ioctl_semsurf_fence_ctx_create = iowr(drm_command_base + 0x14, SemsurfFenceCtxCreateParams);
        pub const ioctl_semsurf_fence_create = iowr(drm_command_base + 0x15, SemsurfFenceCreateParams);
        pub const ioctl_semsurf_fence_wait = iow(drm_command_base + 0x16, SemsurfFenceWaitParams);
        pub const ioctl_semsurf_fence_attach = iow(drm_command_base + 0x17, SemsurfFenceAttachParams);
        pub const ioctl_semsurf_export_to_syncobj_point = iow(drm_command_base + 0x1D, SemsurfExportToSyncobjPointParams);
        pub const ioctl_syncobj_get_syncfd = iowr(drm_command_base + 0x1E, SyncobjGetSyncfdParams);
    };

    pub const BranchLayoutSummary = struct {
        branch: DriverBranch,
        get_dev_info_size: usize,
        gem_import_nvkms_size: usize,
        gem_alloc_nvkms_size: usize,
        semsurf_ctx_create_size: usize,
        semsurf_fence_create_size: usize,
        semsurf_fence_wait_size: usize,
        semsurf_fence_attach_size: usize,
        nvkms_import_memory_size: usize,
        nvkms_import_semsurf_size: usize,
        ioctl_get_dev_info: u32,
        ioctl_gem_import_nvkms: u32,
        ioctl_semsurf_ctx_create: u32,
        ioctl_semsurf_fence_create: u32,
        ioctl_semsurf_fence_wait: u32,
        ioctl_semsurf_fence_attach: u32,
        has_direct_syncobj_export: bool,
    };

    pub fn branchLayout(branch: DriverBranch) BranchLayoutSummary {
        return switch (branch) {
            .r580 => .{
                .branch = .r580,
                .get_dev_info_size = @sizeOf(v580.GetDevInfoParams),
                .gem_import_nvkms_size = @sizeOf(v580.GemImportNvkmsMemoryParams),
                .gem_alloc_nvkms_size = @sizeOf(v580.GemAllocNvkmsMemoryParams),
                .semsurf_ctx_create_size = @sizeOf(v580.SemsurfFenceCtxCreateParams),
                .semsurf_fence_create_size = @sizeOf(v580.SemsurfFenceCreateParams),
                .semsurf_fence_wait_size = @sizeOf(v580.SemsurfFenceWaitParams),
                .semsurf_fence_attach_size = @sizeOf(v580.SemsurfFenceAttachParams),
                .nvkms_import_memory_size = @sizeOf(v580.NvKmsKapiPrivImportMemoryParams),
                .nvkms_import_semsurf_size = @sizeOf(v580.NvKmsKapiPrivImportSemaphoreSurfaceParams),
                .ioctl_get_dev_info = v580.ioctl_get_dev_info,
                .ioctl_gem_import_nvkms = v580.ioctl_gem_import_nvkms_memory,
                .ioctl_semsurf_ctx_create = v580.ioctl_semsurf_fence_ctx_create,
                .ioctl_semsurf_fence_create = v580.ioctl_semsurf_fence_create,
                .ioctl_semsurf_fence_wait = v580.ioctl_semsurf_fence_wait,
                .ioctl_semsurf_fence_attach = v580.ioctl_semsurf_fence_attach,
                .has_direct_syncobj_export = false,
            },
            .r620 => .{
                .branch = .r620,
                .get_dev_info_size = @sizeOf(v620.GetDevInfoParams),
                .gem_import_nvkms_size = @sizeOf(v620.GemImportNvkmsMemoryParams),
                .gem_alloc_nvkms_size = @sizeOf(v620.GemAllocNvkmsMemoryParams),
                .semsurf_ctx_create_size = @sizeOf(v620.SemsurfFenceCtxCreateParams),
                .semsurf_fence_create_size = @sizeOf(v620.SemsurfFenceCreateParams),
                .semsurf_fence_wait_size = @sizeOf(v620.SemsurfFenceWaitParams),
                .semsurf_fence_attach_size = @sizeOf(v620.SemsurfFenceAttachParams),
                .nvkms_import_memory_size = @sizeOf(v620.NvKmsKapiPrivImportMemoryParams),
                .nvkms_import_semsurf_size = @sizeOf(v620.NvKmsKapiPrivImportSemaphoreSurfaceParams),
                .ioctl_get_dev_info = v620.ioctl_get_dev_info,
                .ioctl_gem_import_nvkms = v620.ioctl_gem_import_nvkms_memory,
                .ioctl_semsurf_ctx_create = v620.ioctl_semsurf_fence_ctx_create,
                .ioctl_semsurf_fence_create = v620.ioctl_semsurf_fence_create,
                .ioctl_semsurf_fence_wait = v620.ioctl_semsurf_fence_wait,
                .ioctl_semsurf_fence_attach = v620.ioctl_semsurf_fence_attach,
                .has_direct_syncobj_export = true,
            },
        };
    }

    pub fn blockLinearModifierFor(
        page_kind: u8,
        generation: u8,
        sector_layout: u8,
        log2_block_height: u4,
    ) u64 {
        const vendor_nvidia: u64 = 0x03;
        return (vendor_nvidia << 56) |
            0x10 |
            (@as(u64, log2_block_height) & 0xf) |
            ((@as(u64, page_kind) & 0xff) << 12) |
            ((@as(u64, generation) & 0x3) << 20) |
            ((@as(u64, sector_layout) & 0x1) << 22) |
            ((@as(u64, sector_layout) & 0x6) << 25);
    }

    pub fn requireDriver(node: RenderNode) Error!DriverVersion {
        const version = try node.driverVersion();
        if (!version.isNvidia()) return error.DeviceMismatch;
        return version;
    }

    pub fn getDevInfo(node: RenderNode) Error!DevInfo {
        _ = try requireDriver(node);
        var params = v580.GetDevInfoParams{};
        try node.call(v580.ioctl_get_dev_info, &params);
        return .{
            .gpu_id = params.gpu_id,
            .mig_device = params.mig_device,
            .primary_index = params.primary_index,
            .supports_alloc = params.supports_alloc != 0,
            .generic_page_kind = @truncate(params.generic_page_kind),
            .page_kind_generation = @truncate(params.page_kind_generation),
            .sector_layout = @truncate(params.sector_layout),
            .supports_sync_fd = params.supports_sync_fd != 0,
            .supports_semsurf = params.supports_semsurf != 0,
        };
    }

    pub fn openFirst() Error!DiscoveredNode {
        return discoverNode(null);
    }

    pub fn openForGpuId(gpu_id: u32) Error!DiscoveredNode {
        return discoverNode(gpu_id);
    }

    fn discoverNode(wanted_gpu_id: ?u32) Error!DiscoveredNode {
        if (comptime !supported) return error.UnsupportedPlatform;
        var last_error: Error = error.OpenFailed;
        var saw_nvidia = false;
        var minor: u32 = 128;
        while (minor < 144) : (minor += 1) {
            const node = RenderNode.openMinor(minor) catch |err| {
                if (err == error.AccessDenied) last_error = err;
                continue;
            };
            errdefer node.close();
            const dev_info = getDevInfo(node) catch |err| {
                node.close();
                if (err != error.DeviceMismatch) last_error = err;
                continue;
            };
            saw_nvidia = true;
            if (wanted_gpu_id) |expected| {
                if (dev_info.gpu_id != expected) {
                    node.close();
                    continue;
                }
            }
            const device = try node.deviceNumber();
            return .{
                .node = node,
                .device = device,
                .dev_info = dev_info,
            };
        }
        if (saw_nvidia and wanted_gpu_id != null) return error.DeviceMismatch;
        return last_error;
    }

    pub fn fenceSupported(node: RenderNode) Error!bool {
        _ = try requireDriver(node);
        node.callNoArg(v580.ioctl_fence_supported) catch |err| switch (err) {
            error.Unsupported => return false,
            else => return err,
        };
        return true;
    }

    pub fn dmabufSupported(node: RenderNode) Error!bool {
        _ = try requireDriver(node);
        node.callNoArg(v580.ioctl_dmabuf_supported) catch |err| switch (err) {
            error.Unsupported => return false,
            else => return err,
        };
        return true;
    }

    pub fn importNvkmsMemory(
        node: RenderNode,
        mem_fd: i32,
        mem_size: u64,
        layout: SurfaceLayout,
    ) Error!GemHandle {
        if (mem_fd < 0) return error.InvalidHandle;
        if (mem_size == 0) return error.Unsupported;
        var priv = v580.NvKmsKapiPrivImportMemoryParams{
            .mem_fd = mem_fd,
            .surface_params = switch (layout) {
                .pitch => .{ .layout = 1 },
                .block_linear => |bl| .{
                    .layout = 0,
                    .log2_gobs_y = bl.log2_gobs_y,
                    .pitch_in_blocks = bl.pitch_in_blocks,
                    .generic_memory = @intFromBool(bl.generic_memory),
                },
            },
        };
        var params = v580.GemImportNvkmsMemoryParams{
            .mem_size = mem_size,
            .nvkms_params_ptr = @intFromPtr(&priv),
            .nvkms_params_size = @sizeOf(v580.NvKmsKapiPrivImportMemoryParams),
        };
        try node.call(v580.ioctl_gem_import_nvkms_memory, &params);
        if (params.handle == 0) return error.Failed;
        return .{ .handle = params.handle };
    }

    pub fn allocNvkmsMemory(
        node: RenderNode,
        mem_size: u64,
        block_linear: bool,
        compressible: bool,
        no_scanout: bool,
    ) Error!GemHandle {
        if (mem_size == 0) return error.Unsupported;
        var params = v580.GemAllocNvkmsMemoryParams{
            .block_linear = @intFromBool(block_linear),
            .compressible = @intFromBool(compressible),
            .memory_size = mem_size,
            .flags = if (no_scanout) gem_alloc_no_scanout else 0,
        };
        try node.call(v580.ioctl_gem_alloc_nvkms_memory, &params);
        if (params.handle == 0) return error.Failed;
        return .{ .handle = params.handle };
    }

    pub fn exportNvkmsMemory(node: RenderNode, gem: GemHandle, mem_fd: i32) Error!void {
        if (mem_fd < 0) return error.InvalidHandle;
        var priv = v580.NvKmsKapiPrivExportMemoryParams{
            .mem_fd = mem_fd,
        };
        var params = v580.GemExportNvkmsMemoryParams{
            .handle = gem.handle,
            .nvkms_params_ptr = @intFromPtr(&priv),
            .nvkms_params_size = @sizeOf(v580.NvKmsKapiPrivExportMemoryParams),
        };
        try node.call(v580.ioctl_gem_export_nvkms_memory, &params);
    }

    pub fn identifyGemObject(node: RenderNode, gem: GemHandle) Error!GemObjectType {
        var params = v580.GemIdentifyObjectParams{
            .handle = gem.handle,
        };
        try node.call(v580.ioctl_gem_identify_object, &params);
        return @fromBackingInt(@intCast(params.object_type));
    }

    pub fn createSemsurfFenceCtx(
        node: RenderNode,
        index: u64,
        h_client: u32,
        h_semaphore_surface: u32,
        surface_size: u64,
    ) Error!FenceContext {
        if (h_client == 0 or h_semaphore_surface == 0) return error.InvalidHandle;
        if (surface_size == 0) return error.Unsupported;
        var priv = v580.NvKmsKapiPrivImportSemaphoreSurfaceParams{
            .h_client = h_client,
            .h_semaphore_surface = h_semaphore_surface,
            .semaphore_surface_size = surface_size,
        };
        var params = v580.SemsurfFenceCtxCreateParams{
            .index = index,
            .nvkms_params_ptr = @intFromPtr(&priv),
            .nvkms_params_size = @sizeOf(v580.NvKmsKapiPrivImportSemaphoreSurfaceParams),
        };
        try node.call(v580.ioctl_semsurf_fence_ctx_create, &params);
        if (params.handle == 0) return error.Failed;
        return .{ .handle = params.handle };
    }

    pub fn destroySemsurfFenceCtx(node: RenderNode, ctx: FenceContext) void {
        node.closeGem(.{ .handle = ctx.handle });
    }

    pub fn createSemsurfFence(
        node: RenderNode,
        ctx: FenceContext,
        wait_value: u64,
        timeout_ms: u32,
    ) Error!i32 {
        var params = v580.SemsurfFenceCreateParams{
            .fence_context_handle = ctx.handle,
            .timeout_value_ms = timeout_ms,
            .wait_value = wait_value,
            .fd = -1,
        };
        try node.call(v580.ioctl_semsurf_fence_create, &params);
        if (params.fd < 0) return error.Failed;
        return params.fd;
    }

    pub fn waitSemsurfFence(
        node: RenderNode,
        ctx: FenceContext,
        sync_file_fd: i32,
        pre_wait_value: u64,
        post_wait_value: u64,
    ) Error!void {
        if (sync_file_fd < 0) return error.InvalidHandle;
        var params = v580.SemsurfFenceWaitParams{
            .fence_context_handle = ctx.handle,
            .fd = sync_file_fd,
            .pre_wait_value = pre_wait_value,
            .post_wait_value = post_wait_value,
        };
        try node.call(v580.ioctl_semsurf_fence_wait, &params);
    }

    pub fn attachSemsurfFence(
        node: RenderNode,
        gem: GemHandle,
        ctx: FenceContext,
        wait_value: u64,
        timeout_ms: u32,
        shared: bool,
    ) Error!void {
        var params = v580.SemsurfFenceAttachParams{
            .handle = gem.handle,
            .fence_context_handle = ctx.handle,
            .timeout_value_ms = timeout_ms,
            .shared = @intFromBool(shared),
            .wait_value = wait_value,
        };
        try node.call(v580.ioctl_semsurf_fence_attach, &params);
    }

    pub fn exportSemsurfToSyncobjPoint(
        node: RenderNode,
        ctx: FenceContext,
        syncobj: Syncobj,
        wait_value: u64,
        syncobj_point: u64,
    ) Error!void {
        var params = v620.SemsurfExportToSyncobjPointParams{
            .fence_context_handle = ctx.handle,
            .syncobj_handle = syncobj.handle,
            .wait_value = wait_value,
            .syncobj_point = syncobj_point,
        };
        try node.call(v620.ioctl_semsurf_export_to_syncobj_point, &params);
    }

    pub fn syncobjGetSyncFd(node: RenderNode, syncobj: Syncobj, point: u64) Error!i32 {
        var params = v620.SyncobjGetSyncfdParams{
            .syncobj_handle = syncobj.handle,
            .fd = -1,
            .syncobj_point = point,
        };
        try node.call(v620.ioctl_syncobj_get_syncfd, &params);
        if (params.fd < 0) return error.Failed;
        return params.fd;
    }

    comptime {
        std.debug.assert(@sizeOf(v580.NvKmsKapiPrivSurfaceParams) == 24);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivSurfaceParams, "layout") == 0);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivSurfaceParams, "log2_gobs_y") == 8);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivSurfaceParams, "pitch_in_blocks") == 16);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivSurfaceParams, "generic_memory") == 20);
        std.debug.assert(@sizeOf(v580.NvKmsKapiPrivImportMemoryParams) == 28);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivImportMemoryParams, "mem_fd") == 0);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivImportMemoryParams, "surface_params") == 4);
        std.debug.assert(@sizeOf(v580.NvKmsKapiPrivExportMemoryParams) == 4);
        std.debug.assert(@sizeOf(v580.NvKmsKapiPrivImportSemaphoreSurfaceParams) == 16);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivImportSemaphoreSurfaceParams, "h_client") == 0);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivImportSemaphoreSurfaceParams, "h_semaphore_surface") == 4);
        std.debug.assert(@offsetOf(v580.NvKmsKapiPrivImportSemaphoreSurfaceParams, "semaphore_surface_size") == 8);
        std.debug.assert(@sizeOf(v580.GetDevInfoParams) == 36);
        std.debug.assert(@offsetOf(v580.GetDevInfoParams, "gpu_id") == 0);
        std.debug.assert(@offsetOf(v580.GetDevInfoParams, "primary_index") == 8);
        std.debug.assert(@offsetOf(v580.GetDevInfoParams, "supports_alloc") == 12);
        std.debug.assert(@offsetOf(v580.GetDevInfoParams, "generic_page_kind") == 16);
        std.debug.assert(@offsetOf(v580.GetDevInfoParams, "page_kind_generation") == 20);
        std.debug.assert(@offsetOf(v580.GetDevInfoParams, "sector_layout") == 24);
        std.debug.assert(@offsetOf(v580.GetDevInfoParams, "supports_sync_fd") == 28);
        std.debug.assert(@offsetOf(v580.GetDevInfoParams, "supports_semsurf") == 32);
        std.debug.assert(@sizeOf(v580.GemImportNvkmsMemoryParams) == 32);
        std.debug.assert(@offsetOf(v580.GemImportNvkmsMemoryParams, "mem_size") == 0);
        std.debug.assert(@offsetOf(v580.GemImportNvkmsMemoryParams, "nvkms_params_ptr") == 8);
        std.debug.assert(@offsetOf(v580.GemImportNvkmsMemoryParams, "nvkms_params_size") == 16);
        std.debug.assert(@offsetOf(v580.GemImportNvkmsMemoryParams, "handle") == 24);
        std.debug.assert(@sizeOf(v580.GemExportNvkmsMemoryParams) == 24);
        std.debug.assert(@sizeOf(v580.GemMapOffsetParams) == 16);
        std.debug.assert(@sizeOf(v580.GemAllocNvkmsMemoryParams) == 24);
        std.debug.assert(@offsetOf(v580.GemAllocNvkmsMemoryParams, "memory_size") == 8);
        std.debug.assert(@offsetOf(v580.GemAllocNvkmsMemoryParams, "flags") == 16);
        std.debug.assert(@sizeOf(v580.GemExportDmabufMemoryParams) == 24);
        std.debug.assert(@sizeOf(v580.GemIdentifyObjectParams) == 8);
        std.debug.assert(@sizeOf(v580.SemsurfFenceCtxCreateParams) == 32);
        std.debug.assert(@offsetOf(v580.SemsurfFenceCtxCreateParams, "index") == 0);
        std.debug.assert(@offsetOf(v580.SemsurfFenceCtxCreateParams, "nvkms_params_ptr") == 8);
        std.debug.assert(@offsetOf(v580.SemsurfFenceCtxCreateParams, "nvkms_params_size") == 16);
        std.debug.assert(@offsetOf(v580.SemsurfFenceCtxCreateParams, "handle") == 24);
        std.debug.assert(@sizeOf(v580.SemsurfFenceCreateParams) == 24);
        std.debug.assert(@offsetOf(v580.SemsurfFenceCreateParams, "fence_context_handle") == 0);
        std.debug.assert(@offsetOf(v580.SemsurfFenceCreateParams, "timeout_value_ms") == 4);
        std.debug.assert(@offsetOf(v580.SemsurfFenceCreateParams, "wait_value") == 8);
        std.debug.assert(@offsetOf(v580.SemsurfFenceCreateParams, "fd") == 16);
        std.debug.assert(@sizeOf(v580.SemsurfFenceWaitParams) == 24);
        std.debug.assert(@offsetOf(v580.SemsurfFenceWaitParams, "fence_context_handle") == 0);
        std.debug.assert(@offsetOf(v580.SemsurfFenceWaitParams, "fd") == 4);
        std.debug.assert(@offsetOf(v580.SemsurfFenceWaitParams, "pre_wait_value") == 8);
        std.debug.assert(@offsetOf(v580.SemsurfFenceWaitParams, "post_wait_value") == 16);
        std.debug.assert(@sizeOf(v580.SemsurfFenceAttachParams) == 24);
        std.debug.assert(@offsetOf(v580.SemsurfFenceAttachParams, "handle") == 0);
        std.debug.assert(@offsetOf(v580.SemsurfFenceAttachParams, "fence_context_handle") == 4);
        std.debug.assert(@offsetOf(v580.SemsurfFenceAttachParams, "timeout_value_ms") == 8);
        std.debug.assert(@offsetOf(v580.SemsurfFenceAttachParams, "shared") == 12);
        std.debug.assert(@offsetOf(v580.SemsurfFenceAttachParams, "wait_value") == 16);
        std.debug.assert(v580.ioctl_gem_import_nvkms_memory == 0xC0206441);
        std.debug.assert(v580.ioctl_get_dev_info == 0xC0246443);
        std.debug.assert(v580.ioctl_fence_supported == 0x00006444);
        std.debug.assert(v580.ioctl_gem_export_nvkms_memory == 0xC0186449);
        std.debug.assert(v580.ioctl_gem_map_offset == 0xC010644A);
        std.debug.assert(v580.ioctl_gem_alloc_nvkms_memory == 0xC018644B);
        std.debug.assert(v580.ioctl_gem_export_dmabuf_memory == 0xC018644D);
        std.debug.assert(v580.ioctl_gem_identify_object == 0xC008644E);
        std.debug.assert(v580.ioctl_dmabuf_supported == 0x0000644F);
        std.debug.assert(v580.ioctl_semsurf_fence_ctx_create == 0xC0206454);
        std.debug.assert(v580.ioctl_semsurf_fence_create == 0xC0186455);
        std.debug.assert(v580.ioctl_semsurf_fence_wait == 0x40186456);
        std.debug.assert(v580.ioctl_semsurf_fence_attach == 0x40186457);

        std.debug.assert(@sizeOf(v620.NvKmsKapiPrivSurfaceParams) == 24);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivSurfaceParams, "layout") == 0);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivSurfaceParams, "log2_gobs_y") == 8);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivSurfaceParams, "pitch_in_blocks") == 16);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivSurfaceParams, "generic_memory") == 20);
        std.debug.assert(@sizeOf(v620.NvKmsKapiPrivImportMemoryParams) == 28);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivImportMemoryParams, "mem_fd") == 0);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivImportMemoryParams, "surface_params") == 4);
        std.debug.assert(@sizeOf(v620.NvKmsKapiPrivExportMemoryParams) == 4);
        std.debug.assert(@sizeOf(v620.NvKmsKapiPrivImportSemaphoreSurfaceParams) == 16);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivImportSemaphoreSurfaceParams, "h_client") == 0);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivImportSemaphoreSurfaceParams, "h_semaphore_surface") == 4);
        std.debug.assert(@offsetOf(v620.NvKmsKapiPrivImportSemaphoreSurfaceParams, "semaphore_surface_size") == 8);
        std.debug.assert(@sizeOf(v620.GetDevInfoParams) == 36);
        std.debug.assert(@offsetOf(v620.GetDevInfoParams, "gpu_id") == 0);
        std.debug.assert(@offsetOf(v620.GetDevInfoParams, "primary_index") == 8);
        std.debug.assert(@offsetOf(v620.GetDevInfoParams, "supports_alloc") == 12);
        std.debug.assert(@offsetOf(v620.GetDevInfoParams, "generic_page_kind") == 16);
        std.debug.assert(@offsetOf(v620.GetDevInfoParams, "page_kind_generation") == 20);
        std.debug.assert(@offsetOf(v620.GetDevInfoParams, "sector_layout") == 24);
        std.debug.assert(@offsetOf(v620.GetDevInfoParams, "supports_sync_fd") == 28);
        std.debug.assert(@offsetOf(v620.GetDevInfoParams, "supports_semsurf") == 32);
        std.debug.assert(@sizeOf(v620.GemImportNvkmsMemoryParams) == 32);
        std.debug.assert(@offsetOf(v620.GemImportNvkmsMemoryParams, "mem_size") == 0);
        std.debug.assert(@offsetOf(v620.GemImportNvkmsMemoryParams, "nvkms_params_ptr") == 8);
        std.debug.assert(@offsetOf(v620.GemImportNvkmsMemoryParams, "nvkms_params_size") == 16);
        std.debug.assert(@offsetOf(v620.GemImportNvkmsMemoryParams, "handle") == 24);
        std.debug.assert(@sizeOf(v620.GemExportNvkmsMemoryParams) == 24);
        std.debug.assert(@sizeOf(v620.GemMapOffsetParams) == 16);
        std.debug.assert(@sizeOf(v620.GemAllocNvkmsMemoryParams) == 24);
        std.debug.assert(@offsetOf(v620.GemAllocNvkmsMemoryParams, "memory_size") == 8);
        std.debug.assert(@offsetOf(v620.GemAllocNvkmsMemoryParams, "flags") == 16);
        std.debug.assert(@sizeOf(v620.GemExportDmabufMemoryParams) == 24);
        std.debug.assert(@sizeOf(v620.GemIdentifyObjectParams) == 8);
        std.debug.assert(@sizeOf(v620.SemsurfFenceCtxCreateParams) == 32);
        std.debug.assert(@offsetOf(v620.SemsurfFenceCtxCreateParams, "index") == 0);
        std.debug.assert(@offsetOf(v620.SemsurfFenceCtxCreateParams, "nvkms_params_ptr") == 8);
        std.debug.assert(@offsetOf(v620.SemsurfFenceCtxCreateParams, "nvkms_params_size") == 16);
        std.debug.assert(@offsetOf(v620.SemsurfFenceCtxCreateParams, "handle") == 24);
        std.debug.assert(@sizeOf(v620.SemsurfFenceCreateParams) == 24);
        std.debug.assert(@offsetOf(v620.SemsurfFenceCreateParams, "fence_context_handle") == 0);
        std.debug.assert(@offsetOf(v620.SemsurfFenceCreateParams, "timeout_value_ms") == 4);
        std.debug.assert(@offsetOf(v620.SemsurfFenceCreateParams, "wait_value") == 8);
        std.debug.assert(@offsetOf(v620.SemsurfFenceCreateParams, "fd") == 16);
        std.debug.assert(@sizeOf(v620.SemsurfFenceWaitParams) == 24);
        std.debug.assert(@offsetOf(v620.SemsurfFenceWaitParams, "fence_context_handle") == 0);
        std.debug.assert(@offsetOf(v620.SemsurfFenceWaitParams, "fd") == 4);
        std.debug.assert(@offsetOf(v620.SemsurfFenceWaitParams, "pre_wait_value") == 8);
        std.debug.assert(@offsetOf(v620.SemsurfFenceWaitParams, "post_wait_value") == 16);
        std.debug.assert(@sizeOf(v620.SemsurfFenceAttachParams) == 24);
        std.debug.assert(@offsetOf(v620.SemsurfFenceAttachParams, "handle") == 0);
        std.debug.assert(@offsetOf(v620.SemsurfFenceAttachParams, "fence_context_handle") == 4);
        std.debug.assert(@offsetOf(v620.SemsurfFenceAttachParams, "timeout_value_ms") == 8);
        std.debug.assert(@offsetOf(v620.SemsurfFenceAttachParams, "shared") == 12);
        std.debug.assert(@offsetOf(v620.SemsurfFenceAttachParams, "wait_value") == 16);
        std.debug.assert(@sizeOf(v620.SemsurfExportToSyncobjPointParams) == 24);
        std.debug.assert(@offsetOf(v620.SemsurfExportToSyncobjPointParams, "fence_context_handle") == 0);
        std.debug.assert(@offsetOf(v620.SemsurfExportToSyncobjPointParams, "syncobj_handle") == 4);
        std.debug.assert(@offsetOf(v620.SemsurfExportToSyncobjPointParams, "wait_value") == 8);
        std.debug.assert(@offsetOf(v620.SemsurfExportToSyncobjPointParams, "syncobj_point") == 16);
        std.debug.assert(@sizeOf(v620.SyncobjGetSyncfdParams) == 16);
        std.debug.assert(@offsetOf(v620.SyncobjGetSyncfdParams, "syncobj_handle") == 0);
        std.debug.assert(@offsetOf(v620.SyncobjGetSyncfdParams, "fd") == 4);
        std.debug.assert(@offsetOf(v620.SyncobjGetSyncfdParams, "syncobj_point") == 8);
        std.debug.assert(v620.ioctl_gem_import_nvkms_memory == 0xC0206441);
        std.debug.assert(v620.ioctl_get_dev_info == 0xC0246443);
        std.debug.assert(v620.ioctl_fence_supported == 0x00006444);
        std.debug.assert(v620.ioctl_gem_export_nvkms_memory == 0xC0186449);
        std.debug.assert(v620.ioctl_gem_map_offset == 0xC010644A);
        std.debug.assert(v620.ioctl_gem_alloc_nvkms_memory == 0xC018644B);
        std.debug.assert(v620.ioctl_gem_export_dmabuf_memory == 0xC018644D);
        std.debug.assert(v620.ioctl_gem_identify_object == 0xC008644E);
        std.debug.assert(v620.ioctl_dmabuf_supported == 0x0000644F);
        std.debug.assert(v620.ioctl_semsurf_fence_ctx_create == 0xC0206454);
        std.debug.assert(v620.ioctl_semsurf_fence_create == 0xC0186455);
        std.debug.assert(v620.ioctl_semsurf_fence_wait == 0x40186456);
        std.debug.assert(v620.ioctl_semsurf_fence_attach == 0x40186457);
        std.debug.assert(v620.ioctl_semsurf_export_to_syncobj_point == 0x4018645D);
        std.debug.assert(v620.ioctl_syncobj_get_syncfd == 0xC010645E);

        std.debug.assert(blockLinearModifierFor(0x06, 2, 1, 3) == 0x0300_0000_0060_6013);
        std.debug.assert(blockLinearModifierFor(0x06, 2, 1, 4) == 0x0300_0000_0060_6014);
    }
};

comptime {
    if (@sizeOf(usize) == 8) {
        std.debug.assert(@sizeOf(DrmVersionRaw) == 64);
        std.debug.assert(@offsetOf(DrmVersionRaw, "name_len") == 16);
        std.debug.assert(@offsetOf(DrmVersionRaw, "name") == 24);
        std.debug.assert(ioctl_version == 0xC0406400);
    }
    std.debug.assert(@sizeOf(GemCloseRaw) == 8);
    std.debug.assert(@sizeOf(PrimeHandleRaw) == 12);
    std.debug.assert(@offsetOf(PrimeHandleRaw, "handle") == 0);
    std.debug.assert(@offsetOf(PrimeHandleRaw, "flags") == 4);
    std.debug.assert(@offsetOf(PrimeHandleRaw, "fd") == 8);
    std.debug.assert(@sizeOf(SyncobjCreate) == 8);
    std.debug.assert(@sizeOf(SyncobjDestroy) == 8);
    std.debug.assert(@sizeOf(SyncobjHandle) == 24);
    std.debug.assert(@offsetOf(SyncobjHandle, "fd") == 8);
    std.debug.assert(@offsetOf(SyncobjHandle, "point") == 16);
    std.debug.assert(@sizeOf(SyncobjTimelineWait) == 48);
    std.debug.assert(@sizeOf(SyncobjTimelineArray) == 24);
    std.debug.assert(ioctl_gem_close == 0x40086409);
    std.debug.assert(ioctl_prime_handle_to_fd == 0xC00C642D);
    std.debug.assert(ioctl_prime_fd_to_handle == 0xC00C642E);
    std.debug.assert(ioctl_syncobj_create == 0xC00864BF);
    std.debug.assert(ioctl_syncobj_destroy == 0xC00864C0);
    std.debug.assert(ioctl_syncobj_handle_to_fd == 0xC01864C1);
    std.debug.assert(ioctl_syncobj_fd_to_handle == 0xC01864C2);
    std.debug.assert(ioctl_syncobj_timeline_wait == 0xC03064CA);
    std.debug.assert(ioctl_syncobj_query == 0xC01864CB);
    std.debug.assert(ioctl_syncobj_timeline_signal == 0xC01864CD);
}

pub fn deviceFromFd(fd: i32) Error!DeviceNumber {
    if (comptime !supported) return error.UnsupportedPlatform;
    var status = std.mem.zeroes(linux.Statx);
    const result = linux.statx(fd, "", linux.AT.EMPTY_PATH, .{ .TYPE = true }, &status);
    if (linux.errno(result) != .SUCCESS) return error.InvalidHandle;
    if (status.rdev_major == 0 and status.rdev_minor == 0) return error.InvalidHandle;
    if (status.rdev_minor >= 128) {
        return .{ .major = status.rdev_major, .minor = status.rdev_minor };
    }
    return renderNodeForPrimary(status.rdev_major, status.rdev_minor);
}

fn renderNodeForPrimary(major: u32, minor: u32) Error!DeviceNumber {
    var path_buffer: [64]u8 = undefined;
    const path = std.fmt.bufPrintSentinel(&path_buffer, "/sys/dev/char/{d}:{d}/device/drm", .{ major, minor }, 0) catch
        return error.OpenFailed;
    const open_rc = linux.open(path, .{ .ACCMODE = .RDONLY, .DIRECTORY = true, .CLOEXEC = true }, 0);
    const dir_fd: i32 = switch (linux.errno(open_rc)) {
        .SUCCESS => @intCast(open_rc),
        .ACCES, .PERM => return error.AccessDenied,
        else => return error.OpenFailed,
    };
    defer _ = linux.close(dir_fd);
    var buffer: [1024]u8 align(@alignOf(linux.dirent64)) = undefined;
    var attempts: u8 = 0;
    while (attempts < 8) : (attempts += 1) {
        const read_rc = linux.getdents64(dir_fd, &buffer, buffer.len);
        switch (linux.errno(read_rc)) {
            .SUCCESS => {},
            .INTR => continue,
            else => return error.OpenFailed,
        }
        if (read_rc == 0) return error.Unsupported;
        var index: usize = 0;
        while (index < read_rc) {
            const entry: *align(1) const linux.dirent64 = @ptrCast(&buffer[index]);
            const header = @offsetOf(linux.dirent64, "name");
            if (entry.reclen <= header or entry.reclen > read_rc - index) return error.Failed;
            const padded: [*]const u8 = @ptrCast(&entry.name);
            const name = std.mem.sliceTo(padded[0 .. entry.reclen - header], 0);
            if (parseRenderMinor(name)) |render_minor| {
                return .{ .major = major, .minor = render_minor };
            }
            index += entry.reclen;
        }
    }
    return error.Unsupported;
}

fn parseRenderMinor(name: []const u8) ?u32 {
    const suffix = std.mem.cutPrefix(u8, name, "renderD") orelse return null;
    if (suffix.len == 0) return null;
    const minor = std.fmt.parseInt(u32, suffix, 10) catch return null;
    return if (minor >= 128) minor else null;
}

pub fn monotonicNow() i64 {
    return @intCast(time.awakeNanoseconds().?);
}
