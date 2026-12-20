// Portions derived from tinygrad's NVIDIA initialization sequence.
// Copyright (c) 2024, the tiny corp
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
// THE SOFTWARE.

const std = @import("std");
const sys = @import("sys");
const abi = @import("abi.zig");
const linux = @import("linux.zig");
const qmd = @import("qmd.zig");

pub const Error = error{
    UnsupportedPlatform,
    DeviceUnavailable,
    DriverMismatch,
    InvalidDevice,
    UnsupportedArchitecture,
    OutOfMemory,
    AddressSpaceExhausted,
    RmFailed,
    UvmFailed,
    MapFailed,
    ContextPoisoned,
    ForeignProgram,
    InvalidAllocation,
    InvalidProgram,
    UnsupportedLocalMemory,
    InvalidLaunchDimensions,
    InvalidArgumentSize,
    SharedMemoryExceeded,
    ChannelFault,
    CompletionTimeout,
    ClockUnavailable,
};

pub const ErrorDetail = struct {
    operation: []const u8 = "",
    status: u32 = 0,
    os_error: i32 = 0,
};

pub const InitOptions = struct {
    device_ordinal: u32 = 0,
    timeout_ns: u64 = abi.default_timeout_ns,
    allow_unqualified_arch: bool = false,
    driver_version_path: [*:0]const u8 = abi.driver_version_path,
    ctl_path: [*:0]const u8 = abi.device_ctl_path,
    uvm_path: [*:0]const u8 = abi.device_uvm_path,
    uvm_tools_path: [*:0]const u8 = abi.device_uvm_tools_path,
};

pub const ClockCorrelation = struct {
    gpu_ptimer_ns: u64 = 0,
    host_awake_ns: u64 = 0,
    uncertainty_ns: u64 = 0,

    pub fn gpuToHostNs(self: ClockCorrelation, gpu_timestamp_ns: u64) i128 {
        return @as(i128, self.host_awake_ns) +
            (@as(i128, gpu_timestamp_ns) - @as(i128, self.gpu_ptimer_ns));
    }
};

pub const MemoryInfo = struct {
    vram_total_bytes: u64 = 0,
    vram_usable_bytes: u64 = 0,
    vram_heap_bytes: u64 = 0,
    vram_available_bytes: u64 = 0,
    bar1_total_bytes: u64 = 0,
    bar1_available_bytes: u64 = 0,
    bar1_max_contiguous_bytes: u64 = 0,
    l2_cache_bytes: u64 = 0,
};

pub const Telemetry = struct {
    graphics_clock_mhz: u32 = 0,
    sm_clock_mhz: u32 = 0,
    memory_clock_mhz: u32 = 0,
    video_clock_mhz: u32 = 0,
    power_mw: u32 = 0,
    instant_power_mw: u32 = 0,
    power_limit_mw: u32 = 0,
    temperature_c: i32 = 0,
    temperature_fxp24_8: i32 = 0,
    throttle_reason_mask: u32 = 0,
    pstate_mask: u32 = 0,
    gpu_utilization_pct: u32 = 0,
    memory_utilization_pct: u32 = 0,
};

pub const FaultAccessKind = enum {
    unknown,
    read,
    write,
    atomic,
    fetch,
};

pub const UvmFaultRecord = struct {
    valid: bool = false,
    fault_va: u64 = 0,
    access_kind: FaultAccessKind = .unknown,
    fault_type: u8 = 0,
    fatal_reason: u8 = 0,
    client_id: u16 = 0,
    client_type: u8 = 0,
    gpc_or_channel_id: u16 = 0,
    gpu_timestamp_ns: u64 = 0,
};

pub const WaiterRegistration = enum {
    registered,
    already_signaled,
};

pub const SemaphoreSurfaceInfo = struct {
    h_client: abi.NvHandle = 0,
    h_semsurf: abi.NvHandle = 0,
    size: u64 = 0,
    slot_stride: u32 = abi.semaphore_slot_stride,
    supports_64bit: bool = false,
    gpu_address: u64 = 0,
};

pub const DeviceInfo = struct {
    name_buf: [64]u8 = @splat(0),
    name_len: u8 = 0,
    vendor_id: u16 = 0,
    device_id: u16 = 0,
    gpu_id: u32 = 0,
    minor_number: u32 = 0,
    architecture: u32 = 0,
    implementation: u32 = 0,
    arch: abi.Architecture = .ada_89,
    live_qualified: bool = true,
    compute_class: u32 = abi.ada_compute_a,
    gpfifo_class: u32 = abi.ampere_channel_gpfifo_a,
    usermode_class: u32 = abi.turing_usermode_a,
    copy_class: u32 = abi.ampere_dma_copy_b,
    qmd_version: qmd.Version = .v3_0,
    sm_major: u8 = 8,
    sm_minor: u8 = 9,
    sm_version: u32 = 89,
    sass_version: u8 = 0x89,
    driver_branch: linux.DriverBranch = .r580,
    driver_version: linux.DriverVersion = .{ .major = 0, .minor = 0, .patch = 0 },
    shared_memory_per_block: u32 = qmd.default_shared_memory_bytes,
    shared_memory_per_block_optin: u32 = qmd.max_ada_shared_memory_bytes,
    sm_count: u32 = 0,
    tpc_count: u32 = 0,
    max_tpc_slots: u32 = 0,
    sm_per_tpc: u32 = 2,
    max_warps_per_sm: u32 = 48,
    max_threads_per_warp: u32 = 32,
    vram_total_bytes: u64 = 0,
    bar1_total_bytes: u64 = 0,
    l2_cache_bytes: u64 = 0,

    pub fn name(self: *const DeviceInfo) []const u8 {
        return self.name_buf[0..self.name_len];
    }

    pub fn supportsTf32TensorOps(self: *const DeviceInfo) bool {
        return self.sm_major >= 8;
    }

    pub fn dynamicSharedMemoryLimit(self: *const DeviceInfo) u32 {
        return @max(self.shared_memory_per_block, self.shared_memory_per_block_optin);
    }

    pub fn threadsPerTpc(self: *const DeviceInfo) u64 {
        const sm_tpc: u64 = @max(self.sm_per_tpc, 1);
        const warps: u64 = @max(self.max_warps_per_sm, 1);
        const tpw: u64 = @max(self.max_threads_per_warp, 32);
        return sm_tpc * warps * tpw;
    }

    pub fn effectiveTpcSlots(self: *const DeviceInfo) u32 {
        if (self.max_tpc_slots != 0) return self.max_tpc_slots;
        if (self.tpc_count != 0) return self.tpc_count;
        if (self.sm_count != 0) {
            const sm_tpc = @max(self.sm_per_tpc, 1);
            return (self.sm_count + sm_tpc - 1) / sm_tpc;
        }
        return 1;
    }

    pub fn maxSmSlots(self: *const DeviceInfo) u32 {
        const slots = self.effectiveTpcSlots() * @max(self.sm_per_tpc, 1);
        return @max(slots, self.sm_count);
    }
};

pub const MemoryKind = enum {
    device_local,
    system_cached_snooped,
    bar1_vram,
};

pub const MemoryPageSize = enum {
    auto,
    page_4k,
    page_64k,
    page_2m,
};

pub const SurfaceFormat = enum {
    linear,
    block_linear,
};

pub const MemoryOptions = struct {
    kind: MemoryKind = .device_local,
    page_size: MemoryPageSize = .auto,
    surface_format: SurfaceFormat = .linear,
    scanout: bool = false,
    exportable: bool = false,
    contiguous: ?bool = null,
    gpu_cacheable: ?bool = null,
    alignment: u64 = 0,
};

pub const MapGpuOptions = struct {
    map_rm_dma: bool = false,
    cache_snoop: ?bool = null,
};

pub const CpuMapping = struct {
    mapping: []align(std.heap.page_size_min) u8 = &.{},
    byte_size: usize = 0,

    pub fn bytes(self: *const CpuMapping) []u8 {
        return self.mapping[0..self.byte_size];
    }

    pub fn isMapped(self: *const CpuMapping) bool {
        return self.mapping.len != 0;
    }

    pub fn deinit(self: *CpuMapping) void {
        if (self.mapping.len != 0) {
            linux.unmap(self.mapping);
        }
        self.* = .{};
    }
};

pub const PhysicalMemory = struct {
    handle: abi.NvHandle = 0,
    byte_size: usize = 0,
    mapped_size: usize = 0,
    page_size: usize = abi.page_size_4k,
    kind: MemoryKind = .device_local,
    contiguous: bool = false,
    surface_format: SurfaceFormat = .linear,
    scanout: bool = false,
    exportable: bool = false,
    device_id: u64 = 0,

    pub fn isValid(self: *const PhysicalMemory) bool {
        return self.handle != 0;
    }

    pub fn isSystemMemory(self: *const PhysicalMemory) bool {
        return self.kind == .system_cached_snooped;
    }

    pub fn cpuMappable(self: *const PhysicalMemory) bool {
        return self.kind != .device_local;
    }

    pub fn deinit(self: *PhysicalMemory, device: *Device) void {
        if (self.handle != 0) {
            std.debug.assert(self.device_id == device.id);
            device.rmFreeObject(device.device, self.handle);
        }
        self.* = .{};
    }
};

pub const GpuMapping = struct {
    gpu_address: u64 = 0,
    mapped_size: usize = 0,
    memory_handle: abi.NvHandle = 0,
    has_rm_dma: bool = false,
    cache_snoop: bool = false,
    device_id: u64 = 0,

    pub fn isValid(self: *const GpuMapping) bool {
        return self.memory_handle != 0 and self.mapped_size != 0;
    }

    pub fn deinit(self: *GpuMapping, device: *Device) void {
        if (self.isValid()) {
            std.debug.assert(self.device_id == device.id);
            device.unmapGpuRaw(self.memory_handle, self.gpu_address, self.mapped_size, self.has_rm_dma);
        }
        self.* = .{};
    }
};

pub const Vaspace = struct {
    handle: abi.NvHandle = 0,
    registered_uvm: bool = false,
    device_id: u64 = 0,

    pub fn isValid(self: *const Vaspace) bool {
        return self.handle != 0;
    }

    pub fn deinit(self: *Vaspace, device: *Device) void {
        if (self.handle != 0) {
            std.debug.assert(self.device_id == device.id);
            if (self.registered_uvm and device.uvm >= 0) {
                var args = abi.UvmUnregisterGpuVaspaceParams{
                    .gpu_uuid = device.uuid,
                };
                _ = linux.ioctl(device.uvm, abi.uvm_unregister_gpu_vaspace, @intFromPtr(&args));
            }
            device.rmFreeObject(device.device, self.handle);
        }
        self.* = .{};
    }
};

pub const ChannelGroup = struct {
    handle: abi.NvHandle = 0,
    ctxshare_handle: abi.NvHandle = 0,
    vaspace_handle: abi.NvHandle = 0,
    engine_type: u32 = abi.nv2080_engine_type_graphics,
    device_id: u64 = 0,

    pub fn isValid(self: *const ChannelGroup) bool {
        return self.handle != 0;
    }

    pub fn schedule(self: *const ChannelGroup, device: *Device) Error!void {
        std.debug.assert(self.device_id == device.id);
        var params = abi.Nva06cCtrlGpfifoScheduleParams{ .enable = 1 };
        try device.rmControl(self.handle, abi.nva06c_ctrl_cmd_gpfifo_schedule, &params);
    }

    pub fn deinit(self: *ChannelGroup, device: *Device) void {
        if (self.ctxshare_handle != 0) {
            std.debug.assert(self.device_id == device.id);
            device.rmFreeObject(self.handle, self.ctxshare_handle);
        }
        if (self.handle != 0) {
            std.debug.assert(self.device_id == device.id);
            device.rmFreeObject(device.device, self.handle);
        }
        self.* = .{};
    }
};

pub const ChannelConfig = struct {
    notifier_handle: abi.NvHandle,
    queue_memory_handle: abi.NvHandle,
    gpfifo_gpu_address: u64,
    gpfifo_entries: u32 = abi.ring_entries,
    userd_memory_handle: abi.NvHandle,
    userd_offset: u64 = abi.userd_offset,
    engine_type: u32 = abi.nv2080_engine_type_graphics,
    engine_class: ?u32 = null,
    alloc_compute_class: bool = true,
    copy_engine_type: ?u32 = null,
    uvm_base: u64 = abi.uvm_channel_base,
    uvm_length: u64 = abi.uvm_channel_length,
};

pub const Channel = struct {
    handle: abi.NvHandle = 0,
    group_handle: abi.NvHandle = 0,
    engine_handle: abi.NvHandle = 0,
    copy_engine_handle: abi.NvHandle = 0,
    engine_type: u32 = abi.nv2080_engine_type_graphics,
    token: u32 = 0,
    ring: abi.RingState = .{},
    registered_uvm: bool = false,
    device_id: u64 = 0,

    pub fn isValid(self: *const Channel) bool {
        return self.handle != 0;
    }

    pub fn getMmuFaultInfo(self: *const Channel, device: *Device) ?abi.Nv906fCtrlGetMmuFaultInfoParams {
        if (!self.isValid()) return null;
        std.debug.assert(self.device_id == device.id);
        var params: abi.Nv906fCtrlGetMmuFaultInfoParams = .{};
        device.rmControl(self.handle, abi.nv906f_ctrl_cmd_get_mmu_fault_info, &params) catch return null;
        return params;
    }

    pub fn deinit(self: *Channel, device: *Device) void {
        if (self.handle != 0) {
            std.debug.assert(self.device_id == device.id);
            if (self.registered_uvm and device.uvm >= 0) {
                device.uvmUnregisterChannelRaw(self.handle);
            }
            if (self.copy_engine_handle != 0) {
                device.rmFreeObject(self.handle, self.copy_engine_handle);
            }
            if (self.engine_handle != 0) {
                device.rmFreeObject(self.handle, self.engine_handle);
            }
            device.rmFreeObject(self.group_handle, self.handle);
        }
        self.* = .{};
    }
};

pub const OsEvent = struct {
    fd: i32 = -1,
    rm_handle: abi.NvHandle = 0,
    parent_handle: abi.NvHandle = 0,
    device_id: u64 = 0,

    pub fn isValid(self: *const OsEvent) bool {
        return self.fd >= 0;
    }

    pub fn descriptor(self: *const OsEvent) linux.Descriptor {
        return @intCast(self.fd);
    }

    pub fn attach(
        self: *OsEvent,
        device: *Device,
        parent_handle: abi.NvHandle,
        notify_index: u32,
    ) Error!void {
        std.debug.assert(self.device_id == device.id);
        std.debug.assert(self.fd >= 0);
        if (self.rm_handle != 0) {
            device.rmFreeObject(self.parent_handle, self.rm_handle);
            self.rm_handle = 0;
            self.parent_handle = 0;
        }
        const handle = try device.attachOsEvent(self, parent_handle, notify_index);
        self.rm_handle = handle;
        self.parent_handle = parent_handle;
    }

    pub fn drainEvents(self: *const OsEvent) ?abi.NvUnixEvent {
        if (self.fd < 0) return null;
        var last_event: ?abi.NvUnixEvent = null;
        var remaining: u32 = 64;
        while (remaining > 0) : (remaining -= 1) {
            var ev: abi.NvUnixEvent = .{};
            var args = abi.Nvos41Parameters{
                .p_event = @intFromPtr(&ev),
            };
            switch (linux.ioctl(
                self.fd,
                abi.rmIoctlCode(abi.nv_esc_rm_get_event_data, @sizeOf(abi.Nvos41Parameters)),
                @intFromPtr(&args),
            )) {
                .ok => {
                    if (args.status != 0) break;
                    last_event = ev;
                    if (args.more_events == 0) break;
                },
                .err => break,
            }
        }
        return last_event;
    }

    pub fn deinit(self: *OsEvent, device: *Device) void {
        if (self.rm_handle != 0) {
            std.debug.assert(self.device_id == device.id);
            device.rmFreeObject(self.parent_handle, self.rm_handle);
        }
        if (self.fd >= 0) {
            std.debug.assert(self.device_id == device.id);
            if (device.root != 0) {
                var free_args = abi.NvIoctlFreeOsEvent{
                    .h_client = device.root,
                    .h_device = device.device,
                    .fd = @intCast(self.fd),
                };
                _ = linux.ioctl(
                    self.fd,
                    abi.rmIoctlCode(abi.nv_esc_free_os_event, @sizeOf(abi.NvIoctlFreeOsEvent)),
                    @intFromPtr(&free_args),
                );
            }
            linux.closeFd(self.fd);
        }
        self.* = .{};
    }
};

pub const SemaphoreSurface = struct {
    handle: abi.NvHandle = 0,
    mem: PhysicalMemory = .{},
    cpu: CpuMapping = .{},
    gpu: GpuMapping = .{},
    size: u64 = 0,
    slot_stride: u32 = abi.semaphore_slot_stride,
    supports_64bit: bool = false,
    device_id: u64 = 0,

    pub fn isValid(self: *const SemaphoreSurface) bool {
        return self.handle != 0 and self.mem.isValid();
    }

    pub fn info(self: *const SemaphoreSurface, device: *const Device) SemaphoreSurfaceInfo {
        return .{
            .h_client = device.root,
            .h_semsurf = self.handle,
            .size = self.size,
            .slot_stride = self.slot_stride,
            .supports_64bit = self.supports_64bit,
            .gpu_address = self.gpu.gpu_address,
        };
    }

    pub fn slotCount(self: *const SemaphoreSurface) usize {
        if (self.slot_stride == 0) return 0;
        return @intCast(self.size / self.slot_stride);
    }

    pub fn slotGpuAddress(self: *const SemaphoreSurface, slot_index: u32) u64 {
        std.debug.assert(@as(u64, slot_index) * self.slot_stride + @sizeOf(abi.SemaphoreSlot) <= self.size);
        return self.gpu.gpu_address + @as(u64, slot_index) * self.slot_stride;
    }

    pub fn slotPtr(self: *const SemaphoreSurface, slot_index: u32) *volatile abi.SemaphoreSlot {
        const offset: usize = @intCast(@as(u64, slot_index) * self.slot_stride);
        std.debug.assert(offset + @sizeOf(abi.SemaphoreSlot) <= self.cpu.mapping.len);
        return @ptrCast(@alignCast(self.cpu.mapping.ptr + offset));
    }

    pub fn readValue(self: *const SemaphoreSurface, slot_index: u32) u64 {
        return self.slotPtr(slot_index).value;
    }

    pub fn readTimestampNs(self: *const SemaphoreSurface, slot_index: u32) u64 {
        return self.slotPtr(slot_index).timestamp_ns;
    }

    pub fn bindChannel(
        self: *const SemaphoreSurface,
        device: *Device,
        channel_handle: abi.NvHandle,
        engine_type: u32,
    ) Error!void {
        std.debug.assert(self.device_id == device.id);
        var params = buildBindChannelParams(channel_handle, engine_type);
        try device.rmControl(self.handle, abi.nv_semsurf_ctrl_cmd_bind_channel, &params);
    }

    pub fn unbindChannel(
        self: *const SemaphoreSurface,
        device: *Device,
        channel_handle: abi.NvHandle,
        engine_type: u32,
    ) void {
        if (!self.isValid() or channel_handle == 0) return;
        std.debug.assert(self.device_id == device.id);
        var params = buildBindChannelParams(channel_handle, engine_type);
        device.rmControl(self.handle, abi.nv_semsurf_ctrl_cmd_unbind_channel, &params) catch {};
    }

    pub fn registerWaiter(
        self: *const SemaphoreSurface,
        device: *Device,
        slot_index: u32,
        wait_value: u64,
        os_event: *const OsEvent,
    ) Error!WaiterRegistration {
        std.debug.assert(self.device_id == device.id);
        std.debug.assert(os_event.isValid());
        var params = abi.NvSemaphoreSurfaceRegisterWaiterParams{
            .index = slot_index,
            .wait_value = wait_value,
            .new_value = 0,
            .notification_handle = @intCast(os_event.fd),
        };
        var args = abi.Nvos54Parameters{
            .h_client = device.root,
            .h_object = self.handle,
            .cmd = abi.nv_semsurf_ctrl_cmd_register_waiter,
            .params = @intFromPtr(&params),
            .params_size = @sizeOf(abi.NvSemaphoreSurfaceRegisterWaiterParams),
        };
        try device.rmIoctl("semsurf register waiter", abi.nv_esc_rm_control, &args);
        if (args.status == abi.nv_err_already_signalled) return .already_signaled;
        if (args.status != 0) return device.fail("semsurf register waiter", args.status, 0, error.RmFailed);
        return .registered;
    }

    pub fn unregisterWaiter(
        self: *const SemaphoreSurface,
        device: *Device,
        slot_index: u32,
        wait_value: u64,
        os_event: *const OsEvent,
    ) void {
        if (!self.isValid() or !os_event.isValid()) return;
        std.debug.assert(self.device_id == device.id);
        var params = abi.NvSemaphoreSurfaceUnregisterWaiterParams{
            .index = slot_index,
            .wait_value = wait_value,
            .notification_handle = @intCast(os_event.fd),
        };
        var args = abi.Nvos54Parameters{
            .h_client = device.root,
            .h_object = self.handle,
            .cmd = abi.nv_semsurf_ctrl_cmd_unregister_waiter,
            .params = @intFromPtr(&params),
            .params_size = @sizeOf(abi.NvSemaphoreSurfaceUnregisterWaiterParams),
        };
        _ = linux.ioctl(
            device.ctl,
            abi.rmIoctlCode(abi.nv_esc_rm_control, @sizeOf(abi.Nvos54Parameters)),
            @intFromPtr(&args),
        );
    }

    pub fn setValue(self: *const SemaphoreSurface, device: *Device, slot_index: u32, new_value: u64) Error!void {
        std.debug.assert(self.device_id == device.id);
        var params = abi.NvSemaphoreSurfaceSetValueParams{
            .index = slot_index,
            .new_value = new_value,
        };
        try device.rmControl(self.handle, abi.nv_semsurf_ctrl_cmd_set_value, &params);
    }

    pub fn deinit(self: *SemaphoreSurface, device: *Device) void {
        if (self.handle != 0) {
            std.debug.assert(self.device_id == device.id);
            device.rmFreeObject(device.subdevice, self.handle);
        }
        self.gpu.deinit(device);
        self.cpu.deinit();
        self.mem.deinit(device);
        self.* = .{};
    }

    fn buildBindChannelParams(
        channel_handle: abi.NvHandle,
        engine_type: u32,
    ) abi.NvSemaphoreSurfaceBindChannelParams {
        var params = abi.NvSemaphoreSurfaceBindChannelParams{
            .h_channel = channel_handle,
        };
        if (engine_type == abi.nv2080_engine_type_graphics) {
            params.num_notify_indices = 3;
            params.notify_indices[0] = abi.nv2080_notifiers_gr0;
            params.notify_indices[1] = abi.nv2080_notifiers_ce0;
            params.notify_indices[2] = abi.nv2080_notifiers_fifo_event_mthd;
        } else if (engine_type >= abi.nv2080_engine_type_copy0 and engine_type <= abi.nv2080_engine_type_copy9) {
            params.num_notify_indices = 2;
            params.notify_indices[0] = abi.nv2080_notifiers_ce0 + (engine_type - abi.nv2080_engine_type_copy0);
            params.notify_indices[1] = abi.nv2080_notifiers_fifo_event_mthd;
        } else {
            params.num_notify_indices = 1;
            params.notify_indices[0] = abi.nv2080_notifiers_fifo_event_mthd;
        }
        return params;
    }
};

pub const UvmFaultTracker = struct {
    fd: i32 = -1,
    ring_mapping: []align(std.heap.page_size_min) u8 = &.{},
    device_id: u64 = 0,

    pub fn isValid(self: *const UvmFaultTracker) bool {
        return self.fd >= 0 and self.ring_mapping.len >= 2 * abi.page_size_4k;
    }

    pub fn flushAndDrain(self: *UvmFaultTracker) UvmFaultRecord {
        var out: UvmFaultRecord = .{};
        if (!self.isValid()) return out;

        var flush_params: abi.UvmToolsFlushEventsParams = .{};
        _ = linux.ioctl(self.fd, abi.uvm_tools_flush_events, @intFromPtr(&flush_params));
        linux.lfence();

        const ctrl: *volatile abi.UvmToolsEventControlData = @ptrCast(@alignCast(self.ring_mapping.ptr));
        const entries: [*]const abi.UvmEventEntry = @ptrCast(@alignCast(self.ring_mapping.ptr + abi.page_size_4k));
        const queue_mask: u32 = @intCast(abi.uvm_tools_queue_entries - 1);

        var get_idx = ctrl.get_behind & queue_mask;
        const put_idx = ctrl.put_behind & queue_mask;
        var seen_fatal = false;

        while (get_idx != put_idx) {
            const entry = entries[get_idx];
            switch (entry.event_type) {
                abi.uvm_event_type_gpu_fault => {
                    const gf = entry.gpu_fault;
                    if (!seen_fatal) {
                        out.valid = true;
                        out.fault_va = gf.address;
                        out.access_kind = decodeUvmAccessType(gf.access_type);
                        out.fault_type = gf.fault_type;
                    }
                    if (out.client_id == 0) out.client_id = gf.client_id;
                    if (out.client_type == 0) out.client_type = gf.client_type;
                    if (out.gpc_or_channel_id == 0) out.gpc_or_channel_id = gf.gpc_or_channel_id;
                    if (out.gpu_timestamp_ns == 0) out.gpu_timestamp_ns = gf.timestamp_gpu;
                },
                abi.uvm_event_type_fatal_fault => {
                    const ff = entry.fatal_fault;
                    seen_fatal = true;
                    out.valid = true;
                    out.fault_va = ff.address;
                    out.access_kind = decodeUvmAccessType(ff.access_type);
                    out.fault_type = ff.fault_type;
                    out.fatal_reason = ff.reason;
                },
                else => {},
            }
            get_idx = (get_idx + 1) & queue_mask;
        }

        ctrl.get_ahead = get_idx;
        ctrl.get_behind = get_idx;
        return out;
    }

    pub fn deinit(self: *UvmFaultTracker) void {
        if (self.fd >= 0) {
            linux.closeFd(self.fd);
            self.fd = -1;
        }
        if (self.ring_mapping.len != 0) {
            linux.unmap(self.ring_mapping);
            self.ring_mapping = &.{};
        }
        self.* = .{};
    }

    fn decodeUvmAccessType(access_type: u8) FaultAccessKind {
        return switch (access_type) {
            abi.uvm_event_access_read => .read,
            abi.uvm_event_access_write => .write,
            abi.uvm_event_access_atomic => .atomic,
            abi.uvm_event_access_prefetch => .fetch,
            else => .unknown,
        };
    }
};

var next_device_id: std.atomic.Value(u64) = .init(1);

pub const Device = struct {
    id: u64 = 0,
    ctl: i32 = -1,
    uvm: i32 = -1,
    gpu: i32 = -1,
    root: abi.NvHandle = 0,
    device: abi.NvHandle = 0,
    subdevice: abi.NvHandle = 0,
    virtual_memory: abi.NvHandle = 0,
    usermode: abi.NvHandle = 0,
    rusd: abi.NvHandle = 0,
    gpu_id: u32 = 0,
    mmio: CpuMapping = .{},
    rusd_cpu: CpuMapping = .{},
    rusd_poll_mask: u64 = 0,
    rusd_layout: RusdLayout = .none,
    uuid: abi.NvProcessorUuid = .{},
    ctl_path: [*:0]const u8 = abi.device_ctl_path,
    uvm_tools_path: [*:0]const u8 = abi.device_uvm_tools_path,
    gpu_path_buf: [64]u8 = @splat(0),
    branch: linux.DriverBranch = .r580,
    arch_spec: abi.ArchSpec = abi.archSpecFor(.ada_89),
    info: DeviceInfo = .{},
    last_error: ErrorDetail = .{},
    uvm_gpu_registered: bool = false,
    ioctl_count: u64 = 0,

    pub fn init(options: InitOptions) Error!Device {
        var detail: ErrorDetail = .{};
        return initDiagnosed(options, &detail);
    }

    pub fn initDiagnosed(options: InitOptions, detail: *ErrorDetail) Error!Device {
        detail.* = .{};
        if (comptime !linux.supported) return error.UnsupportedPlatform;

        var dev = Device{
            .id = next_device_id.fetchAdd(1, .monotonic),
            .ctl_path = options.ctl_path,
            .uvm_tools_path = options.uvm_tools_path,
        };
        errdefer {
            detail.* = dev.last_error;
            dev.deinit();
        }

        try dev.initialize(options);
        return dev;
    }

    pub fn deinit(self: *Device) void {
        if (self.uvm_gpu_registered and self.uvm >= 0) {
            var unreg = abi.UvmUnregisterGpuParams{
                .gpu_uuid = self.uuid,
            };
            _ = linux.ioctl(self.uvm, abi.uvm_unregister_gpu, @intFromPtr(&unreg));
            self.uvm_gpu_registered = false;
        }
        if (self.uvm >= 0) {
            linux.closeFd(self.uvm);
            self.uvm = -1;
        }
        if (self.rusd_cpu.isMapped()) {
            self.rusd_cpu.deinit();
        }
        if (self.rusd != 0 and self.subdevice != 0 and self.ctl >= 0 and self.root != 0) {
            self.rmFreeObject(self.subdevice, self.rusd);
            self.rusd = 0;
        }
        self.rusd_poll_mask = 0;
        if (self.root != 0 and self.ctl >= 0) {
            var args = abi.Nvos00Parameters{
                .h_root = self.root,
                .h_object_old = self.root,
            };
            _ = linux.ioctl(
                self.ctl,
                abi.rmIoctlCode(abi.nv_esc_rm_free, @sizeOf(abi.Nvos00Parameters)),
                @intFromPtr(&args),
            );
            self.root = 0;
        }
        self.mmio.deinit();
        if (self.gpu >= 0) {
            linux.closeFd(self.gpu);
            self.gpu = -1;
        }
        if (self.ctl >= 0) {
            linux.closeFd(self.ctl);
            self.ctl = -1;
        }
        self.device = 0;
        self.subdevice = 0;
        self.virtual_memory = 0;
        self.usermode = 0;
    }

    pub fn deviceInfo(self: *const Device) DeviceInfo {
        return self.info;
    }

    pub fn lastError(self: *const Device) ErrorDetail {
        return self.last_error;
    }

    pub fn ioctlCount(self: *const Device) u64 {
        return self.ioctl_count;
    }

    pub fn doorbellPtr(self: *const Device) *volatile u32 {
        return @ptrCast(@alignCast(self.mmio.mapping.ptr + abi.nvc361_notify_channel_pending));
    }

    pub fn ringDoorbell(self: *const Device, token: u32) void {
        self.doorbellPtr().* = token;
    }

    pub fn readPtimerNs(self: *const Device) u64 {
        const hi_ptr: *volatile u32 = @ptrCast(@alignCast(self.mmio.mapping.ptr + abi.nvc361_time_1));
        const lo_ptr: *volatile u32 = @ptrCast(@alignCast(self.mmio.mapping.ptr + abi.nvc361_time_0));
        while (true) {
            const hi1 = hi_ptr.*;
            const lo = lo_ptr.*;
            const hi2 = hi_ptr.*;
            if (hi1 == hi2) return (@as(u64, hi1) << 32) | @as(u64, lo);
        }
    }

    pub fn correlateClock(self: *const Device) Error!ClockCorrelation {
        var best: ClockCorrelation = .{ .uncertainty_ns = std.math.maxInt(u64) };
        for (0..3) |_| {
            const t0 = linux.monotonicNs() catch return error.ClockUnavailable;
            const gpu_ns = self.readPtimerNs();
            const t1 = linux.monotonicNs() catch return error.ClockUnavailable;
            const unc = t1 -| t0;
            if (unc < best.uncertainty_ns) {
                best = .{
                    .gpu_ptimer_ns = gpu_ns,
                    .host_awake_ns = t0 + (unc / 2),
                    .uncertainty_ns = unc,
                };
            }
        }
        return best;
    }

    pub fn memoryInfo(self: *Device) Error!MemoryInfo {
        self.last_error = .{};
        var params: abi.Nv2080CtrlFbGetInfoV2Params = .{};
        const indices = [_]u32{
            abi.nv2080_ctrl_fb_info_index_ram_size,
            abi.nv2080_ctrl_fb_info_index_total_ram_size,
            abi.nv2080_ctrl_fb_info_index_usable_ram_size,
            abi.nv2080_ctrl_fb_info_index_heap_size,
            abi.nv2080_ctrl_fb_info_index_heap_free,
            abi.nv2080_ctrl_fb_info_index_bar1_size,
            abi.nv2080_ctrl_fb_info_index_bar1_avail_size,
            abi.nv2080_ctrl_fb_info_index_bar1_max_contiguous_avail_size,
            abi.nv2080_ctrl_fb_info_index_l2cache_size,
        };
        params.fb_info_list_size = indices.len;
        for (indices, 0..) |idx, i| {
            params.fb_info_list[i] = .{ .index = idx, .data = 0 };
        }
        try self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_fb_get_info_v2, &params);
        const ram_kib = params.fb_info_list[0].data;
        const total_ram_kib = params.fb_info_list[1].data;
        const usable_ram_kib = params.fb_info_list[2].data;
        const heap_kib = params.fb_info_list[3].data;
        const heap_free_kib = params.fb_info_list[4].data;
        const bar1_kib = params.fb_info_list[5].data;
        const bar1_avail_kib = params.fb_info_list[6].data;
        const bar1_max_contig_kib = params.fb_info_list[7].data;
        const l2_bytes = params.fb_info_list[8].data;
        const total_kib = if (total_ram_kib != 0) total_ram_kib else ram_kib;
        const usable_kib = if (usable_ram_kib != 0) usable_ram_kib else total_kib;
        return .{
            .vram_total_bytes = @as(u64, total_kib) * 1024,
            .vram_usable_bytes = @as(u64, usable_kib) * 1024,
            .vram_heap_bytes = @as(u64, heap_kib) * 1024,
            .vram_available_bytes = @as(u64, heap_free_kib) * 1024,
            .bar1_total_bytes = @as(u64, bar1_kib) * 1024,
            .bar1_available_bytes = @as(u64, bar1_avail_kib) * 1024,
            .bar1_max_contiguous_bytes = @as(u64, bar1_max_contig_kib) * 1024,
            .l2_cache_bytes = l2_bytes,
        };
    }

    pub fn telemetry(self: *Device) Error!Telemetry {
        self.last_error = .{};
        var out: Telemetry = .{};
        var have_temp = false;
        var have_pstate = false;

        if (self.ensureRusd()) |_| {
            const first_attempt_deadline = (linux.monotonicNs() catch 0) + 350 * std.time.ns_per_ms;
            while (true) {
                const snap = self.readRusdTelemetry();
                out = snap.telemetry;
                have_temp = snap.have_temp;
                have_pstate = snap.have_pstate;
                if (snap.have_clocks and snap.have_temp and snap.have_power) break;
                const now_ns = linux.monotonicNs() catch break;
                if (now_ns >= first_attempt_deadline) break;
                sleepBriefMs(2);
            }
        } else |_| {
            self.last_error = .{};
        }

        if (!have_temp) {
            if (self.queryThermalGpuTempC()) |temp_c| {
                out.temperature_c = temp_c;
                out.temperature_fxp24_8 = temp_c << 8;
                have_temp = true;
            }
        }
        if (!have_pstate) {
            var pstate_params: abi.Nv2080CtrlPerfGetCurrentPstateParams = .{};
            if (self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_perf_get_current_pstate, &pstate_params)) |_| {
                out.pstate_mask = pstate_params.curr_pstate;
            } else |_| {
                self.last_error = .{};
            }
        }
        return out;
    }

    const RusdLayout = enum {
        none,
        r580_v1,
        r580_v2,
        r620,
    };

    const RusdSnapshot = struct {
        telemetry: Telemetry = .{},
        have_clocks: bool = false,
        have_power: bool = false,
        have_temp: bool = false,
        have_pstate: bool = false,
    };

    fn ensureRusd(self: *Device) Error!void {
        const want_mask: u64 = abi.nv00de_rusd_poll_clock |
            abi.nv00de_rusd_poll_perf |
            abi.nv00de_rusd_poll_power |
            abi.nv00de_rusd_poll_thermal;
        if (self.rusd != 0 and self.rusd_cpu.isMapped()) {
            if ((self.rusd_poll_mask & want_mask) != want_mask) {
                var poll_params = abi.Nv00deCtrlRequestDataPollParams{ .polled_data_mask = want_mask };
                try self.rmControl(self.rusd, abi.nv00de_ctrl_cmd_request_data_poll, &poll_params);
                self.rusd_poll_mask = want_mask;
            }
            return;
        }
        var alloc_params = abi.Nv00deAllocParameters{ .polled_data_mask = want_mask };
        const handle = try self.rmAllocate(
            self.subdevice,
            abi.rm_user_shared_data,
            &alloc_params,
            @sizeOf(abi.Nv00deAllocParameters),
        );
        errdefer self.rmFreeObject(self.subdevice, handle);

        var layout: RusdLayout = .none;
        var struct_bytes: usize = 0;
        var slice: []align(std.heap.page_size_min) u8 = &.{};
        switch (self.branch) {
            .r580 => {
                const v2_bytes = @sizeOf(abi.v580.Nv00deSharedDataV2);
                const v2_map_bytes = std.mem.alignForward(usize, v2_bytes, abi.page_size_4k);
                if (self.mapCpuReadOnlyRaw(handle, v2_bytes, v2_map_bytes)) |mapped| {
                    layout = .r580_v2;
                    struct_bytes = v2_bytes;
                    slice = mapped;
                } else |err| {
                    if (self.last_error.status != abi.nv_err_invalid_limit) return err;
                    self.last_error = .{};
                    const v1_bytes = @sizeOf(abi.v580.Nv00deSharedData);
                    const v1_map_bytes = std.mem.alignForward(usize, v1_bytes, abi.page_size_4k);
                    slice = try self.mapCpuReadOnlyRaw(handle, v1_bytes, v1_map_bytes);
                    layout = .r580_v1;
                    struct_bytes = v1_bytes;
                }
            },
            .r620 => {
                struct_bytes = @sizeOf(abi.v620.Nv00deSharedData);
                const map_bytes = std.mem.alignForward(usize, struct_bytes, abi.page_size_4k);
                slice = try self.mapCpuReadOnlyRaw(handle, struct_bytes, map_bytes);
                layout = .r620;
            },
        }
        self.rusd = handle;
        self.rusd_cpu = .{
            .mapping = slice,
            .byte_size = struct_bytes,
        };
        self.rusd_layout = layout;
        self.rusd_poll_mask = want_mask;
    }

    fn readRusdTelemetry(self: *const Device) RusdSnapshot {
        var snap: RusdSnapshot = .{};
        if (!self.rusd_cpu.isMapped()) return snap;
        switch (self.rusd_layout) {
            .none => return snap,
            .r580_v1 => {
                const shared: *const volatile abi.v580.Nv00deSharedData = @ptrCast(@alignCast(self.rusd_cpu.mapping.ptr));
                populate580Clocks(&snap, &shared.clk_public_domain_infos);
                populateCommonRusdTelemetry(&snap, shared);
            },
            .r580_v2 => {
                const shared: *const volatile abi.v580.Nv00deSharedDataV2 = @ptrCast(@alignCast(self.rusd_cpu.mapping.ptr));
                populate580Clocks(&snap, &shared.clk_public_domain_infos);
                populateCommonRusdTelemetry(&snap, shared);
            },
            .r620 => {
                const shared: *const volatile abi.v620.Nv00deSharedData = @ptrCast(@alignCast(self.rusd_cpu.mapping.ptr));
                if (readRusdField(abi.v620.RusdClkPublicDomainInfos, &shared.clk_public_domain_infos)) |clks| {
                    const gfx = clks.info[abi.rusd_clk_public_domain_graphics];
                    const mem = clks.info[abi.rusd_clk_public_domain_memory];
                    const vid = clks.info[abi.rusd_clk_public_domain_video];
                    const sm = clks.info[abi.rusd_clk_public_domain_sm];
                    snap.telemetry.graphics_clock_mhz = if (gfx.actual_clk_khz != 0) gfx.actual_clk_khz / 1000 else gfx.target_clk_mhz;
                    snap.telemetry.memory_clock_mhz = if (mem.actual_clk_khz != 0) mem.actual_clk_khz / 1000 else mem.target_clk_mhz;
                    snap.telemetry.video_clock_mhz = if (vid.actual_clk_khz != 0) vid.actual_clk_khz / 1000 else vid.target_clk_mhz;
                    const sm_mhz = if (sm.actual_clk_khz != 0) sm.actual_clk_khz / 1000 else sm.target_clk_mhz;
                    snap.telemetry.sm_clock_mhz = if (sm_mhz != 0) sm_mhz else snap.telemetry.graphics_clock_mhz;
                    snap.have_clocks = snap.telemetry.graphics_clock_mhz != 0 or snap.telemetry.memory_clock_mhz != 0;
                }
                populateCommonRusdTelemetry(&snap, shared);
            },
        }
        return snap;
    }

    fn populate580Clocks(snap: *RusdSnapshot, clks_ptr: *const volatile abi.v580.RusdClkPublicDomainInfos) void {
        if (readRusdField(abi.v580.RusdClkPublicDomainInfos, clks_ptr)) |clks| {
            snap.telemetry.graphics_clock_mhz = clks.info[abi.rusd_clk_public_domain_graphics].target_clk_mhz;
            snap.telemetry.memory_clock_mhz = clks.info[abi.rusd_clk_public_domain_memory].target_clk_mhz;
            snap.telemetry.video_clock_mhz = clks.info[abi.rusd_clk_public_domain_video].target_clk_mhz;
            const sm = clks.info[abi.rusd_clk_public_domain_sm].target_clk_mhz;
            snap.telemetry.sm_clock_mhz = if (sm != 0) sm else snap.telemetry.graphics_clock_mhz;
            snap.have_clocks = snap.telemetry.graphics_clock_mhz != 0 or snap.telemetry.memory_clock_mhz != 0;
        }
    }

    fn populateCommonRusdTelemetry(snap: *RusdSnapshot, shared: anytype) void {
        if (readRusdField(abi.RusdClkThrottleInfo, &shared.clk_throttle_info)) |throt| {
            snap.telemetry.throttle_reason_mask = throt.reason_mask;
        }
        if (readRusdField(abi.RusdPerfDeviceUtilization, &shared.perf_dev_util)) |util| {
            snap.telemetry.gpu_utilization_pct = util.gpu_percent_busy;
            snap.telemetry.memory_utilization_pct = util.memory_percent_busy;
        }
        if (readRusdField(abi.RusdPerfCurrentPstate, &shared.perf_current_pstate)) |pstate| {
            snap.telemetry.pstate_mask = pstate.current_pstate;
            snap.have_pstate = pstate.current_pstate != 0;
        }
        if (readRusdField(abi.RusdPowerLimits, &shared.power_limit_gpu)) |lim| {
            snap.telemetry.power_limit_mw = if (lim.enforced_mw != 0) lim.enforced_mw else lim.requested_mw;
        }
        if (readRusdField(abi.RusdTemperature, &shared.temperatures[abi.rusd_temperature_type_gpu])) |temp| {
            snap.telemetry.temperature_fxp24_8 = temp.temperature;
            snap.telemetry.temperature_c = temp.temperature >> 8;
            snap.have_temp = true;
        }
        if (readRusdField(abi.RusdAvgPowerUsage, &shared.avg_power_usage)) |avg| {
            if (avg.average_gpu_power_mw != 0) {
                snap.telemetry.power_mw = avg.average_gpu_power_mw;
                snap.have_power = true;
            }
        }
        if (readRusdField(abi.RusdInstPowerUsage, &shared.inst_power_usage)) |inst| {
            snap.telemetry.instant_power_mw = inst.inst_gpu_power_mw;
            if (snap.telemetry.power_mw == 0 and inst.inst_gpu_power_mw != 0) {
                snap.telemetry.power_mw = inst.inst_gpu_power_mw;
                snap.have_power = true;
            }
        }
        if (readRusdField(abi.RusdPowerPolicyStatus, &shared.power_policy_status)) |pol| {
            if (snap.telemetry.power_mw == 0 and pol.tgp_mw != 0) {
                snap.telemetry.power_mw = pol.tgp_mw;
                snap.have_power = true;
            }
        }
    }

    fn queryThermalGpuTempC(self: *Device) ?i32 {
        var params = abi.Nv2080CtrlThermalSystemExecuteV2Params{
            .execute_flags = abi.nv2080_ctrl_thermal_system_execute_flags_ignore_fail,
            .instruction_list_size = 1,
        };
        params.instruction_list[0] = .{
            .opcode = abi.nv2080_ctrl_thermal_system_opcode_get_status_sensor_reading,
        };
        params.instruction_list[0].operands[0] = 0;
        self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_thermal_system_execute_v2, &params) catch {
            self.last_error = .{};
            return null;
        };
        const instr = params.instruction_list[0];
        if (instr.executed == 0 or instr.result != 0) return null;
        return @bitCast(instr.operands[1]);
    }

    fn mapCpuReadOnlyRaw(
        self: *Device,
        handle: abi.NvHandle,
        rm_length: usize,
        map_size: usize,
    ) Error![]align(std.heap.page_size_min) u8 {
        const fd = linux.openDevice(self.ctl_path, false) catch |err| {
            return self.failOpen("open RUSD mapping fd", err);
        };
        defer linux.closeFd(fd);

        var args = abi.Nvos33ParametersWithFd{
            .params = .{
                .h_client = self.root,
                .h_device = self.device,
                .h_memory = handle,
                .length = rm_length,
                .flags = abi.nvos33_flags_access_read_only,
            },
            .fd = fd,
        };
        try self.rmIoctl("RM map RUSD CPU", abi.nv_esc_rm_map_memory, &args);
        if (args.params.status != 0) return self.fail("RM map RUSD CPU", args.params.status, 0, error.RmFailed);
        return sys.memory.mapSharedFile(fd, map_size, .{ .read = true, .write = false }, 0) catch {
            return self.fail("mmap RUSD read-only", 0, 0, error.MapFailed);
        };
    }

    pub fn queryEngines(
        self: *Device,
        out: *[abi.nv2080_ctrl_gpu_get_engines_v2_max_entries]u32,
    ) Error![]const u32 {
        self.last_error = .{};
        var params: abi.Nv2080CtrlGpuGetEnginesV2Params = .{};
        try self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_gpu_get_engines_v2, &params);
        const count: usize = @min(params.engine_count, abi.nv2080_ctrl_gpu_get_engines_v2_max_entries);
        @memcpy(out[0..count], params.engine_list[0..count]);
        return out[0..count];
    }

    pub fn selectAsyncCopyEngine(self: *Device) ?u32 {
        var list: [abi.nv2080_ctrl_gpu_get_engines_v2_max_entries]u32 = undefined;
        const engines = self.queryEngines(&list) catch {
            self.last_error = .{};
            return null;
        };
        var fallback: ?u32 = null;
        for (engines) |eng| {
            if (eng == abi.nv2080_engine_type_copy2) return eng;
            if (fallback == null and eng >= abi.nv2080_engine_type_copy1 and eng <= abi.nv2080_engine_type_copy9) {
                fallback = eng;
            }
        }
        return fallback;
    }

    pub fn selectWakeEngine(self: *Device, exclude_engine: ?u32) ?u32 {
        var list: [abi.nv2080_ctrl_gpu_get_engines_v2_max_entries]u32 = undefined;
        const engines = self.queryEngines(&list) catch {
            self.last_error = .{};
            return null;
        };
        var fallback_async: ?u32 = null;
        var fallback_copy0: ?u32 = null;
        for (engines) |eng| {
            if (exclude_engine) |ex| {
                if (eng == ex) continue;
            }
            if (eng == abi.nv2080_engine_type_copy3) return eng;
            if (fallback_async == null and eng >= abi.nv2080_engine_type_copy1 and eng <= abi.nv2080_engine_type_copy9) {
                fallback_async = eng;
            } else if (fallback_copy0 == null and eng == abi.nv2080_engine_type_copy0) {
                fallback_copy0 = eng;
            }
        }
        return fallback_async orelse fallback_copy0;
    }

    pub fn createSemaphoreSurface(self: *Device, gpu_address: u64, byte_size: usize) Error!SemaphoreSurface {
        self.last_error = .{};
        var layout: abi.Nv2080CtrlFbGetSemaphoreSurfaceLayoutParams = .{};
        try self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_fb_get_semaphore_surface_layout, &layout);
        const stride: u32 = if (layout.size != 0) @intCast(layout.size) else abi.semaphore_slot_stride;
        if (stride != abi.semaphore_slot_stride) {
            return self.fail("unexpected semaphore surface stride", stride, 0, error.RmFailed);
        }
        const supports_64bit = (layout.caps & abi.nv2080_ctrl_fb_semsurf_cap_64bit_semaphores) != 0;

        var mem = try self.allocMemoryWithOptions(byte_size, .{
            .kind = .system_cached_snooped,
            .exportable = true,
            .contiguous = false,
            .gpu_cacheable = false,
        });
        errdefer mem.deinit(self);

        var cpu = try self.mapCpu(&mem);
        errdefer cpu.deinit();
        @memset(cpu.mapping, 0);

        var gpu = try self.mapGpu(&mem, gpu_address);
        errdefer gpu.deinit(self);

        var alloc_params = abi.NvSemaphoreSurfaceAllocParams{
            .h_semaphore_mem = mem.handle,
            .h_max_submitted_mem = if (supports_64bit) 0 else mem.handle,
            .flags = 0,
        };
        const handle = try self.rmAllocate(
            self.subdevice,
            abi.nv_semaphore_surface,
            &alloc_params,
            @sizeOf(abi.NvSemaphoreSurfaceAllocParams),
        );

        return .{
            .handle = handle,
            .mem = mem,
            .cpu = cpu,
            .gpu = gpu,
            .size = mem.mapped_size,
            .slot_stride = stride,
            .supports_64bit = supports_64bit,
            .device_id = self.id,
        };
    }

    pub fn createUvmFaultTracker(self: *Device) Error!UvmFaultTracker {
        self.last_error = .{};
        const tools_fd = linux.openDevice(self.uvm_tools_path, false) catch |err| {
            return self.failOpen("open /dev/nvidia-uvm-tools", err);
        };
        errdefer linux.closeFd(tools_fd);

        const ring_bytes = 2 * abi.page_size_4k;
        const ring_mapping = linux.mapAnonymous(ring_bytes) catch {
            return self.fail("mmap UVM tools fault ring", 0, 0, error.MapFailed);
        };
        errdefer linux.unmap(ring_mapping);
        @memset(ring_mapping, 0);

        var init_params = abi.UvmToolsInitEventTrackerParams{
            .queue_buffer = @intFromPtr(ring_mapping.ptr + abi.page_size_4k),
            .queue_buffer_size = abi.uvm_tools_queue_entries,
            .control_buffer = @intFromPtr(ring_mapping.ptr),
            .processor = self.uuid,
            .all_processors = 0,
            .uvm_fd = @intCast(self.uvm),
        };
        self.ioctl_count += 1;
        switch (linux.ioctl(tools_fd, abi.uvm_tools_init_event_tracker, @intFromPtr(&init_params))) {
            .ok => {},
            .err => |code| return self.fail("UVM_TOOLS_INIT_EVENT_TRACKER", 0, code, error.UvmFailed),
        }
        if (init_params.rm_status != 0) {
            return self.fail("UVM_TOOLS_INIT_EVENT_TRACKER", init_params.rm_status, 0, error.UvmFailed);
        }

        var enable_params = abi.UvmToolsEventQueueEnableEventsParams{
            .event_type_flags = abi.uvm_event_enable_gpu_fault | abi.uvm_event_enable_fatal_fault,
        };
        self.ioctl_count += 1;
        switch (linux.ioctl(tools_fd, abi.uvm_tools_event_queue_enable_events, @intFromPtr(&enable_params))) {
            .ok => {},
            .err => |code| return self.fail("UVM_TOOLS_EVENT_QUEUE_ENABLE_EVENTS", 0, code, error.UvmFailed),
        }
        if (enable_params.rm_status != 0) {
            return self.fail("UVM_TOOLS_EVENT_QUEUE_ENABLE_EVENTS", enable_params.rm_status, 0, error.UvmFailed);
        }

        return .{
            .fd = tools_fd,
            .ring_mapping = ring_mapping,
            .device_id = self.id,
        };
    }

    pub fn createVaspace(self: *Device) Error!Vaspace {
        self.last_error = .{};
        var va_args = abi.NvVaspaceAllocationParameters{
            .va_base = 0x1000,
            .va_size = 0x1_ffff_fb00_0000,
            .flags = abi.nv_vaspace_allocation_flags_enable_page_faulting |
                abi.nv_vaspace_allocation_flags_is_externally_owned,
        };
        const handle = try self.rmAllocate(
            self.device,
            abi.fermi_vaspace_a,
            &va_args,
            @sizeOf(abi.NvVaspaceAllocationParameters),
        );
        errdefer self.rmFreeObject(self.device, handle);

        var uvm_va = abi.UvmRegisterGpuVaspaceParams{
            .gpu_uuid = self.uuid,
            .rm_ctrl_fd = self.ctl,
            .h_client = self.root,
            .h_va_space = handle,
        };
        try self.uvmIoctl("UVM_REGISTER_GPU_VASPACE", abi.uvm_register_gpu_vaspace, &uvm_va);

        return .{
            .handle = handle,
            .registered_uvm = true,
            .device_id = self.id,
        };
    }

    pub fn allocMemory(self: *Device, byte_size: usize, kind: MemoryKind) Error!PhysicalMemory {
        return self.allocMemoryWithOptions(byte_size, .{ .kind = kind });
    }

    pub fn allocMemoryWithOptions(
        self: *Device,
        byte_size: usize,
        options: MemoryOptions,
    ) Error!PhysicalMemory {
        self.last_error = .{};
        if (byte_size == 0) return self.fail("zero allocation", 0, 0, error.InvalidAllocation);

        const is_sysmem = options.kind == .system_cached_snooped;
        const is_scanout = options.scanout;
        if (is_scanout and is_sysmem) {
            return self.fail("scanout requires VRAM", 0, 0, error.InvalidAllocation);
        }

        const is_exportable = options.exportable or is_scanout;
        const is_contiguous = options.contiguous orelse is_scanout;
        const page_bytes: usize = if (is_sysmem)
            abi.page_size_4k
        else if (is_scanout)
            abi.page_size_4k
        else if (is_exportable)
            abi.page_size_64k
        else switch (options.page_size) {
            .auto => if (byte_size >= abi.page_size_2m) abi.page_size_2m else abi.page_size_4k,
            .page_4k => abi.page_size_4k,
            .page_64k => abi.page_size_64k,
            .page_2m => abi.page_size_2m,
        };

        const align_bytes: usize = if (options.alignment != 0) blk: {
            if (options.alignment < abi.page_size_4k or !std.math.isPowerOfTwo(options.alignment)) {
                return self.fail("invalid memory alignment", 0, 0, error.InvalidAllocation);
            }
            const requested_align = std.math.cast(usize, options.alignment) orelse {
                return self.fail("alignment overflow", 0, 0, error.InvalidAllocation);
            };
            break :blk @max(page_bytes, requested_align);
        } else page_bytes;

        const mapped_size = alignForwardUsize(byte_size, align_bytes) orelse {
            return self.fail("allocation overflow", 0, 0, error.InvalidAllocation);
        };

        if (options.kind == .bar1_vram) {
            try self.checkBar1Availability(mapped_size, is_contiguous);
        }

        const gpu_cacheable = options.gpu_cacheable orelse (!is_sysmem and !is_exportable);
        const handle = try self.memoryAllocateWithParams(
            mapped_size,
            align_bytes,
            page_bytes,
            options.kind,
            options.surface_format,
            is_scanout,
            is_exportable,
            is_contiguous,
            gpu_cacheable,
        );

        return .{
            .handle = handle,
            .byte_size = byte_size,
            .mapped_size = mapped_size,
            .page_size = page_bytes,
            .kind = options.kind,
            .contiguous = is_contiguous,
            .surface_format = options.surface_format,
            .scanout = is_scanout,
            .exportable = is_exportable,
            .device_id = self.id,
        };
    }

    pub fn mapCpu(self: *Device, mem: *const PhysicalMemory) Error!CpuMapping {
        std.debug.assert(mem.device_id == self.id);
        std.debug.assert(mem.isValid());
        self.last_error = .{};
        if (!mem.cpuMappable()) {
            return self.fail("device_local memory is not CPU-mappable", 0, 0, error.InvalidAllocation);
        }
        if (mem.kind == .bar1_vram) {
            try self.checkBar1Availability(mem.mapped_size, mem.contiguous);
        }
        const slice = try self.mapCpuFloatingRaw(mem.handle, mem.mapped_size, mem.isSystemMemory());
        return .{
            .mapping = slice,
            .byte_size = mem.byte_size,
        };
    }

    pub fn mapGpu(self: *Device, mem: *const PhysicalMemory, gpu_address: u64) Error!GpuMapping {
        return self.mapGpuWithOptions(mem, gpu_address, .{
            .map_rm_dma = mem.isSystemMemory(),
            .cache_snoop = mem.isSystemMemory(),
        });
    }

    pub fn mapGpuWithOptions(
        self: *Device,
        mem: *const PhysicalMemory,
        gpu_address: u64,
        options: MapGpuOptions,
    ) Error!GpuMapping {
        std.debug.assert(mem.device_id == self.id);
        std.debug.assert(mem.isValid());
        self.last_error = .{};
        const align_mask = @as(u64, mem.page_size) - 1;
        if (gpu_address == 0 or (gpu_address & align_mask) != 0) {
            return self.fail("unaligned GPU VA", 0, 0, error.InvalidAllocation);
        }
        const cache_snoop = options.cache_snoop orelse mem.isSystemMemory();
        try self.mapGpuRaw(mem.handle, gpu_address, mem.mapped_size, mem.page_size, options.map_rm_dma, cache_snoop);
        return .{
            .gpu_address = gpu_address,
            .mapped_size = mem.mapped_size,
            .memory_handle = mem.handle,
            .has_rm_dma = options.map_rm_dma,
            .cache_snoop = cache_snoop,
            .device_id = self.id,
        };
    }

    pub fn exportObjectToFd(self: *Device, mem: *const PhysicalMemory) Error!linux.Descriptor {
        std.debug.assert(mem.device_id == self.id);
        std.debug.assert(mem.isValid());
        self.last_error = .{};

        const export_fd = linux.openDevice(self.ctl_path, false) catch |err| {
            return self.failOpen("open /dev/nvidiactl for RM export", err);
        };
        errdefer linux.closeFd(export_fd);

        var params = abi.Nv0000CtrlOsUnixExportObjectToFdParams{
            .object = .{
                .type = abi.nv0000_ctrl_os_unix_export_object_type_rm,
                .rm_object = .{
                    .h_device = self.device,
                    .h_parent = self.device,
                    .h_object = mem.handle,
                },
            },
            .fd = export_fd,
            .flags = 0,
        };
        try self.rmControl(self.root, abi.nv0000_ctrl_cmd_os_unix_export_object_to_fd, &params);
        return @intCast(export_fd);
    }

    pub fn createChannelGroup(self: *Device, vaspace: *const Vaspace, engine_type: u32) Error!ChannelGroup {
        std.debug.assert(vaspace.device_id == self.id);
        std.debug.assert(vaspace.isValid());
        self.last_error = .{};

        const is_graphics = engine_type == abi.nv2080_engine_type_graphics;
        const group_va_space: abi.NvHandle = if (is_graphics) 0 else vaspace.handle;

        const group_handle = switch (self.branch) {
            .r580 => blk: {
                var group_args = abi.v580.NvChannelGroupAllocationParameters{
                    .h_va_space = group_va_space,
                    .engine_type = engine_type,
                };
                break :blk try self.rmAllocate(
                    self.device,
                    abi.kepler_channel_group_a,
                    &group_args,
                    @sizeOf(abi.v580.NvChannelGroupAllocationParameters),
                );
            },
            .r620 => blk: {
                var group_args = abi.v620.NvChannelGroupAllocationParameters{
                    .h_va_space = group_va_space,
                    .engine_type = engine_type,
                };
                break :blk try self.rmAllocate(
                    self.device,
                    abi.kepler_channel_group_a,
                    &group_args,
                    @sizeOf(abi.v620.NvChannelGroupAllocationParameters),
                );
            },
        };
        errdefer self.rmFreeObject(self.device, group_handle);

        var share_handle: abi.NvHandle = 0;
        if (is_graphics) {
            share_handle = switch (self.branch) {
                .r580 => blk: {
                    var share_args = abi.v580.NvCtxshareAllocationParameters{
                        .h_va_space = vaspace.handle,
                        .flags = abi.nv_ctxshare_allocation_flags_subcontext_async,
                    };
                    break :blk try self.rmAllocate(
                        group_handle,
                        abi.fermi_context_share_a,
                        &share_args,
                        @sizeOf(abi.v580.NvCtxshareAllocationParameters),
                    );
                },
                .r620 => blk: {
                    var share_args = abi.v620.NvCtxshareAllocationParameters{
                        .h_va_space = vaspace.handle,
                        .flags = abi.nv_ctxshare_allocation_flags_subcontext_async,
                    };
                    break :blk try self.rmAllocate(
                        group_handle,
                        abi.fermi_context_share_a,
                        &share_args,
                        @sizeOf(abi.v620.NvCtxshareAllocationParameters),
                    );
                },
            };
        }

        return .{
            .handle = group_handle,
            .ctxshare_handle = share_handle,
            .vaspace_handle = vaspace.handle,
            .engine_type = engine_type,
            .device_id = self.id,
        };
    }

    pub fn createChannel(self: *Device, group: *const ChannelGroup, config: ChannelConfig) Error!Channel {
        std.debug.assert(group.device_id == self.id);
        std.debug.assert(group.isValid());
        self.last_error = .{};

        const channel_handle = switch (self.branch) {
            .r580 => blk: {
                var args = abi.v580.NvChannelGpfifoAllocationParameters{
                    .h_object_error = config.notifier_handle,
                    .h_object_buffer = config.queue_memory_handle,
                    .gp_fifo_offset = config.gpfifo_gpu_address,
                    .gp_fifo_entries = config.gpfifo_entries,
                    .h_context_share = group.ctxshare_handle,
                    .engine_type = config.engine_type,
                };
                args.h_userd_memory[0] = config.userd_memory_handle;
                args.userd_offset[0] = config.userd_offset;
                break :blk try self.rmAllocate(
                    group.handle,
                    self.arch_spec.gpfifo_class,
                    &args,
                    @sizeOf(abi.v580.NvChannelGpfifoAllocationParameters),
                );
            },
            .r620 => blk: {
                var args = abi.v620.NvChannelGpfifoAllocationParameters{
                    .h_object_error = config.notifier_handle,
                    .h_object_buffer = config.queue_memory_handle,
                    .gp_fifo_offset = config.gpfifo_gpu_address,
                    .gp_fifo_entries = config.gpfifo_entries,
                    .h_context_share = group.ctxshare_handle,
                    .engine_type = config.engine_type,
                };
                args.h_userd_memory[0] = config.userd_memory_handle;
                args.userd_offset[0] = config.userd_offset;
                break :blk try self.rmAllocate(
                    group.handle,
                    self.arch_spec.gpfifo_class,
                    &args,
                    @sizeOf(abi.v620.NvChannelGpfifoAllocationParameters),
                );
            },
        };
        errdefer self.rmFreeObject(group.handle, channel_handle);

        var engine_handle: abi.NvHandle = 0;
        if (config.alloc_compute_class) {
            const engine_class = config.engine_class orelse self.arch_spec.compute_class;
            engine_handle = try self.rmAllocate(channel_handle, engine_class, null, 0);
        }
        errdefer if (engine_handle != 0) self.rmFreeObject(channel_handle, engine_handle);

        var copy_engine_handle: abi.NvHandle = 0;
        if (config.copy_engine_type) |ce_engine| {
            var ce_params = abi.Nvb0b5AllocationParameters{
                .version = 1,
                .engine_type = ce_engine,
            };
            copy_engine_handle = try self.rmAllocate(
                channel_handle,
                self.arch_spec.copy_class,
                &ce_params,
                @sizeOf(abi.Nvb0b5AllocationParameters),
            );
        }
        errdefer if (copy_engine_handle != 0) self.rmFreeObject(channel_handle, copy_engine_handle);

        var reg_channel = abi.UvmRegisterChannelParams{
            .gpu_uuid = self.uuid,
            .rm_ctrl_fd = self.ctl,
            .h_client = self.root,
            .h_channel = channel_handle,
            .base = config.uvm_base,
            .length = config.uvm_length,
        };
        try self.uvmIoctl("UVM_REGISTER_CHANNEL", abi.uvm_register_channel, &reg_channel);
        errdefer self.uvmUnregisterChannelRaw(channel_handle);

        var token_params = abi.Nvc36fCtrlCmdGpfifoGetWorkSubmitTokenParams{};
        try self.rmControl(channel_handle, abi.nvc36f_ctrl_cmd_gpfifo_get_work_submit_token, &token_params);

        return .{
            .handle = channel_handle,
            .group_handle = group.handle,
            .engine_handle = engine_handle,
            .copy_engine_handle = copy_engine_handle,
            .engine_type = config.engine_type,
            .token = token_params.work_submit_token,
            .ring = .{},
            .registered_uvm = true,
            .device_id = self.id,
        };
    }

    pub fn createOsEvent(self: *Device) Error!OsEvent {
        self.last_error = .{};
        const fd = linux.openDevice(self.ctl_path, false) catch |err| {
            return self.failOpen("open os event fd", err);
        };
        errdefer linux.closeFd(fd);

        var reg = abi.NvIoctlRegisterFd{ .ctl_fd = self.ctl };
        self.ioctl_count += 1;
        switch (linux.ioctl(
            fd,
            abi.rmIoctlCode(abi.nv_esc_register_fd, @sizeOf(abi.NvIoctlRegisterFd)),
            @intFromPtr(&reg),
        )) {
            .ok => {},
            .err => |code| return self.fail("NV_ESC_REGISTER_FD os event", 0, code, error.RmFailed),
        }

        var args = abi.NvIoctlAllocOsEvent{
            .h_client = self.root,
            .h_device = self.device,
            .fd = @intCast(fd),
        };
        self.ioctl_count += 1;
        switch (linux.ioctl(
            fd,
            abi.rmIoctlCode(abi.nv_esc_alloc_os_event, @sizeOf(abi.NvIoctlAllocOsEvent)),
            @intFromPtr(&args),
        )) {
            .ok => {},
            .err => |code| return self.fail("NV_ESC_ALLOC_OS_EVENT", 0, code, error.RmFailed),
        }
        if (args.status != 0) {
            return self.fail("NV_ESC_ALLOC_OS_EVENT", args.status, 0, error.RmFailed);
        }

        return .{
            .fd = fd,
            .rm_handle = 0,
            .parent_handle = 0,
            .device_id = self.id,
        };
    }

    pub fn attachOsEvent(
        self: *Device,
        os_event: *const OsEvent,
        parent_handle: abi.NvHandle,
        notify_index: u32,
    ) Error!abi.NvHandle {
        std.debug.assert(os_event.device_id == self.id);
        std.debug.assert(os_event.isValid());
        var params = abi.Nv0005AllocParameters{
            .h_parent_client = self.root,
            .h_src_resource = parent_handle,
            .h_class = abi.nv01_event_os_event,
            .notify_index = notify_index,
            .data = @intCast(os_event.fd),
        };
        return self.rmAllocate(
            parent_handle,
            abi.nv01_event_os_event,
            &params,
            @sizeOf(abi.Nv0005AllocParameters),
        );
    }

    fn initialize(self: *Device, options: InitOptions) Error!void {
        var version_buf: [64]u8 = undefined;
        const version_raw = linux.readSmallFile(options.driver_version_path, &version_buf) catch |err| {
            return self.failOpen("read driver version", err);
        };
        const driver_version = linux.parseDriverVersion(version_raw) catch {
            return self.fail("unsupported driver version", 0, 0, error.DriverMismatch);
        };
        const branch = linux.driverBranch(driver_version) catch {
            return self.fail("unsupported NVIDIA driver branch", driver_version.major, 0, error.DriverMismatch);
        };
        self.branch = branch;
        self.info.driver_branch = branch;
        self.info.driver_version = driver_version;

        self.ctl = linux.openDevice(options.ctl_path, false) catch |err| {
            return self.failOpen("open /dev/nvidiactl", err);
        };
        self.uvm = linux.openDevice(options.uvm_path, false) catch |err| {
            return self.failOpen("open /dev/nvidia-uvm", err);
        };

        self.root = try self.rmAllocate(0, abi.nv01_root_client, null, 0);

        var uvm_init: abi.UvmInitializeParams = .{};
        try self.uvmIoctl("UVM_INITIALIZE", abi.uvm_initialize, &uvm_init);

        var cards: [64]abi.NvIoctlCardInfo = @splat(.{});
        try self.rmIoctl("NV_ESC_CARD_INFO", abi.nv_esc_card_info, &cards);

        var matched_count: u32 = 0;
        var selected_card: ?abi.NvIoctlCardInfo = null;
        for (cards) |card| {
            if (card.valid != 0 and card.pci_info.vendor_id == abi.nvidia_pci_vendor_id) {
                if (matched_count == options.device_ordinal) selected_card = card;
                matched_count += 1;
            }
        }
        if (matched_count == 0) return self.fail("no NVIDIA GPU found", 0, 0, error.DeviceUnavailable);
        const card = selected_card orelse return self.fail("invalid GPU ordinal", options.device_ordinal, 0, error.InvalidDevice);

        self.gpu_id = card.gpu_id;
        self.info.gpu_id = card.gpu_id;
        self.info.vendor_id = card.pci_info.vendor_id;
        self.info.device_id = card.pci_info.device_id;
        self.info.minor_number = card.minor_number;

        const path_slice = std.fmt.bufPrint(self.gpu_path_buf[0 .. self.gpu_path_buf.len - 1], "/dev/nvidia{d}", .{card.minor_number}) catch {
            return self.fail("format GPU path", card.minor_number, 0, error.InvalidDevice);
        };
        self.gpu_path_buf[path_slice.len] = 0;
        const path_z: [*:0]const u8 = @ptrCast(self.gpu_path_buf[0 .. path_slice.len + 1].ptr);
        self.gpu = linux.openDevice(path_z, false) catch |err| {
            return self.failOpen("open /dev/nvidiaN", err);
        };

        var registration = abi.NvIoctlRegisterFd{ .ctl_fd = self.ctl };
        self.ioctl_count += 1;
        switch (linux.ioctl(
            self.gpu,
            abi.rmIoctlCode(abi.nv_esc_register_fd, @sizeOf(abi.NvIoctlRegisterFd)),
            @intFromPtr(&registration),
        )) {
            .ok => {},
            .err => |code| return self.fail("register GPU fd", 0, code, error.RmFailed),
        }

        var id_info = abi.Nv0000CtrlGpuGetIdInfoV2Params{ .gpu_id = card.gpu_id };
        try self.rmControl(self.root, abi.nv0000_ctrl_cmd_gpu_get_id_info_v2, &id_info);

        var device_args = abi.Nv0080AllocParameters{
            .device_id = id_info.device_instance,
            .h_client_share = self.root,
            .va_mode = abi.nv_device_allocation_vamode_optional_multiple_vaspaces,
        };
        self.device = try self.rmAllocate(self.root, abi.nv01_device_0, &device_args, @sizeOf(abi.Nv0080AllocParameters));

        var subdevice_args = abi.Nv2080AllocParameters{};
        self.subdevice = try self.rmAllocate(self.device, abi.nv20_subdevice_0, &subdevice_args, @sizeOf(abi.Nv2080AllocParameters));

        var arch_info: abi.Nv2080CtrlMcGetArchInfoParams = .{};
        try self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_mc_get_arch_info, &arch_info);
        self.info.architecture = arch_info.architecture;
        self.info.implementation = arch_info.implementation;

        const spec = abi.selectArchSpec(
            arch_info.architecture,
            arch_info.implementation,
            options.allow_unqualified_arch,
        ) catch {
            return self.fail("unsupported or unqualified GPU architecture", arch_info.architecture, 0, error.UnsupportedArchitecture);
        };
        self.arch_spec = spec;
        self.info.arch = spec.arch;
        self.info.live_qualified = spec.live_qualified;
        self.info.compute_class = spec.compute_class;
        self.info.gpfifo_class = spec.gpfifo_class;
        self.info.usermode_class = spec.usermode_class;
        self.info.copy_class = spec.copy_class;
        self.info.qmd_version = spec.qmd_version;
        self.info.sm_major = spec.sm_major;
        self.info.sm_minor = spec.sm_minor;
        self.info.sm_version = spec.sm_version;
        self.info.sass_version = spec.sass_version;
        self.info.shared_memory_per_block = spec.default_shared_memory_bytes;
        self.info.shared_memory_per_block_optin = spec.max_shared_memory_bytes;

        self.queryDeviceName();
        self.queryGrInfo();
        if (self.memoryInfo()) |mem_info| {
            self.info.vram_total_bytes = mem_info.vram_total_bytes;
            self.info.bar1_total_bytes = mem_info.bar1_total_bytes;
            self.info.l2_cache_bytes = mem_info.l2_cache_bytes;
        } else |_| {
            self.last_error = .{};
        }

        var virtual_args = abi.NvMemoryVirtualAllocationParams{ .limit = 0x1_ffff_ffff_ffff };
        self.virtual_memory = try self.rmAllocate(self.device, abi.nv01_memory_virtual, &virtual_args, @sizeOf(abi.NvMemoryVirtualAllocationParams));

        self.usermode = try self.rmAllocate(self.subdevice, self.arch_spec.usermode_class, null, 0);
        const mmio_slice = try self.mapCpuFloatingRaw(self.usermode, abi.mmio_size, false);
        self.mmio = .{
            .mapping = mmio_slice,
            .byte_size = abi.mmio_size,
        };

        var gid = abi.Nv2080CtrlGpuGetGidInfoParams{
            .flags = abi.nv2080_gpu_cmd_gpu_get_gid_flags_format_binary,
            .length = 16,
        };
        try self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_gpu_get_gid_info, &gid);
        @memcpy(&self.uuid.uuid, gid.data[0..16]);

        var uvm_gpu = abi.UvmRegisterGpuParams{
            .gpu_uuid = self.uuid,
            .rm_ctrl_fd = -1,
        };
        try self.uvmIoctl("UVM_REGISTER_GPU", abi.uvm_register_gpu, &uvm_gpu);
        self.uvm_gpu_registered = true;
    }

    fn checkBar1Availability(self: *Device, mapped_size: usize, contiguous: bool) Error!void {
        const mem_info = try self.memoryInfo();
        if (mem_info.bar1_total_bytes == 0 or mapped_size > mem_info.bar1_available_bytes) {
            return self.fail("BAR1 VRAM capacity exceeded", 0, 0, error.OutOfMemory);
        }
        if (contiguous and mem_info.bar1_max_contiguous_bytes != 0 and mapped_size > mem_info.bar1_max_contiguous_bytes) {
            return self.fail("BAR1 contiguous VRAM capacity exceeded", 0, 0, error.OutOfMemory);
        }
    }

    fn queryDeviceName(self: *Device) void {
        const ascii_opt: ?[]const u8 = switch (self.branch) {
            .r580 => blk: {
                var params = abi.v580.Nv2080CtrlGpuGetNameStringParams{
                    .gpu_name_string_flags = abi.nv2080_ctrl_gpu_get_name_string_flags_type_ascii,
                };
                if (self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_gpu_get_name_string, &params)) |_| {
                    const len = std.mem.indexOfScalar(u8, &params.ascii, 0) orelse params.ascii.len;
                    if (len != 0) {
                        @memcpy(self.info.name_buf[0..len], params.ascii[0..len]);
                        self.info.name_len = @intCast(len);
                        break :blk self.info.name_buf[0..len];
                    }
                } else |_| {}
                break :blk null;
            },
            .r620 => blk: {
                var params = abi.v620.Nv2080CtrlGpuGetNameStringParams{
                    .gpu_name_string_flags = abi.nv2080_ctrl_gpu_get_name_string_flags_type_ascii,
                };
                if (self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_gpu_get_name_string, &params)) |_| {
                    const len = std.mem.indexOfScalar(u8, &params.ascii, 0) orelse params.ascii.len;
                    if (len != 0) {
                        @memcpy(self.info.name_buf[0..len], params.ascii[0..len]);
                        self.info.name_len = @intCast(len);
                        break :blk self.info.name_buf[0..len];
                    }
                } else |_| {}
                break :blk null;
            },
        };
        if (ascii_opt != null) return;
        const fallback = self.arch_spec.fallback_name;
        @memcpy(self.info.name_buf[0..fallback.len], fallback);
        self.info.name_len = @intCast(fallback.len);
        self.last_error = .{};
    }

    fn queryGrInfo(self: *Device) void {
        var items = [_]abi.Nv2080CtrlGrInfo{
            .{ .index = abi.nv2080_ctrl_gr_info_index_shader_pipe_count },
            .{ .index = abi.nv2080_ctrl_gr_info_index_thread_stack_scaling_factor },
            .{ .index = abi.nv2080_ctrl_gr_info_index_shader_pipe_sub_count },
            .{ .index = abi.nv2080_ctrl_gr_info_index_max_warps_per_sm },
            .{ .index = abi.nv2080_ctrl_gr_info_index_max_threads_per_warp },
            .{ .index = abi.nv2080_ctrl_gr_info_index_litter_num_gpcs },
            .{ .index = abi.nv2080_ctrl_gr_info_index_litter_num_tpc_per_gpc },
            .{ .index = abi.nv2080_ctrl_gr_info_index_litter_num_sm_per_tpc },
        };
        var params = abi.Nv2080CtrlGrGetInfoParams{
            .gr_info_list_size = items.len,
            .gr_info_list = @intFromPtr(&items[0]),
        };
        if (self.rmControl(self.subdevice, abi.nv2080_ctrl_cmd_gr_get_info, &params)) |_| {
            const gpc_count = items[0].data;
            const scaling_sms = items[1].data;
            const tpc_count = items[2].data;
            const max_warps = items[3].data;
            const threads_per_warp = items[4].data;
            const litter_gpcs = items[5].data;
            const litter_tpc_per_gpc = items[6].data;
            const litter_sm_per_tpc = items[7].data;

            if (litter_sm_per_tpc != 0) self.info.sm_per_tpc = litter_sm_per_tpc;
            if (max_warps != 0) self.info.max_warps_per_sm = max_warps;
            if (threads_per_warp != 0) self.info.max_threads_per_warp = threads_per_warp;
            self.info.tpc_count = tpc_count;
            if (litter_gpcs != 0 and litter_tpc_per_gpc != 0) {
                self.info.max_tpc_slots = @max(litter_gpcs * litter_tpc_per_gpc, tpc_count);
            } else {
                self.info.max_tpc_slots = tpc_count;
            }
            if (scaling_sms != 0) {
                self.info.sm_count = scaling_sms;
            } else if (tpc_count != 0) {
                self.info.sm_count = tpc_count * self.info.sm_per_tpc;
            } else {
                self.info.sm_count = gpc_count;
            }
        } else |_| {
            self.last_error = .{};
        }
    }

    fn memoryAllocateWithParams(
        self: *Device,
        size: usize,
        alignment: usize,
        page_bytes: usize,
        kind: MemoryKind,
        surface_format: SurfaceFormat,
        scanout: bool,
        exportable: bool,
        contiguous: bool,
        gpu_cacheable: bool,
    ) Error!abi.NvHandle {
        const is_sysmem = kind == .system_cached_snooped;
        const phys_def: u32 = if (contiguous)
            abi.nvos32_attr_physicality_contiguous_def
        else
            abi.nvos32_attr_physicality_noncontiguous_def;

        const cache_def: u32 = if (gpu_cacheable)
            abi.nvos32_attr2_gpu_cacheable_yes << 2
        else
            abi.nvos32_attr2_gpu_cacheable_no << 2;

        if (is_sysmem) {
            var args = abi.NvMemoryAllocationParams{
                .owner = self.root,
                .type = if (exportable) abi.nvos32_type_image else abi.nvos32_type_notifier,
                .flags = abi.nvos32_alloc_flags_map_not_required |
                    abi.nvos32_alloc_flags_memory_handle_provided |
                    abi.nvos32_alloc_flags_alignment_force |
                    abi.nvos32_alloc_flags_ignore_bank_placement,
                .attr = abi.nvos32_attr_location_pci_def |
                    phys_def |
                    abi.nvos32_attr_coherency_cached_def,
                .attr2 = cache_def | abi.nvos32_attr2_zbc_prefer_no_zbc,
                .format = 6,
                .size = size,
                .alignment = alignment,
                .limit = size - 1,
            };
            return self.rmAllocate(
                self.device,
                abi.nv01_memory_system,
                &args,
                @sizeOf(abi.NvMemoryAllocationParams),
            );
        }

        const format_def: u32 = switch (surface_format) {
            .linear => abi.nvos32_attr_format_pitch,
            .block_linear => abi.nvos32_attr_format_block_linear,
        };

        var flags: u32 = abi.nvos32_alloc_flags_map_not_required |
            abi.nvos32_alloc_flags_memory_handle_provided |
            abi.nvos32_alloc_flags_alignment_force;

        var attr: u32 = format_def | abi.nvos32_attr_location_vidmem | phys_def;
        var attr2: u32 = cache_def | abi.nvos32_attr2_zbc_prefer_no_zbc;
        var alloc_type: u32 = abi.nvos32_type_image;

        if (scanout) {
            alloc_type = abi.nvos32_type_primary;
            flags |= abi.nvos32_alloc_flags_force_mem_grows_up;
            attr2 |= abi.nvos32_attr2_iso_yes_def;
        } else if (exportable) {
            flags |= abi.nvos32_alloc_flags_no_scanout;
            if (surface_format == .linear) {
                flags |= abi.nvos32_alloc_flags_force_mem_grows_up;
            }
        } else {
            flags |= abi.nvos32_alloc_flags_ignore_bank_placement | abi.nvos32_alloc_flags_persistent_vidmem;
            switch (page_bytes) {
                abi.page_size_2m => {
                    attr |= abi.nvos32_attr_page_size_huge;
                    attr2 |= abi.nvos32_attr2_page_size_huge_2mb_def;
                },
                abi.page_size_64k => {
                    attr |= abi.nvos32_attr_page_size_big;
                },
                else => {
                    attr |= abi.nvos32_attr_page_size_4kb;
                },
            }
        }

        var args = abi.NvMemoryAllocationParams{
            .owner = self.root,
            .type = alloc_type,
            .flags = flags,
            .attr = attr,
            .attr2 = attr2,
            .format = 6,
            .size = size,
            .alignment = alignment,
            .limit = size - 1,
        };
        return self.rmAllocate(
            self.device,
            abi.nv01_memory_user,
            &args,
            @sizeOf(abi.NvMemoryAllocationParams),
        );
    }

    fn openMapFd(self: *Device, handle: abi.NvHandle, size: usize, system_mem: bool) Error!i32 {
        const path: [*:0]const u8 = if (system_mem) self.ctl_path else @ptrCast(&self.gpu_path_buf);
        const fd = linux.openDevice(path, false) catch |err| {
            return self.failOpen("open mapping fd", err);
        };
        errdefer linux.closeFd(fd);

        if (!system_mem) {
            var reg = abi.NvIoctlRegisterFd{ .ctl_fd = self.ctl };
            self.ioctl_count += 1;
            switch (linux.ioctl(
                fd,
                abi.rmIoctlCode(abi.nv_esc_register_fd, @sizeOf(abi.NvIoctlRegisterFd)),
                @intFromPtr(&reg),
            )) {
                .ok => {},
                .err => |code| return self.fail("register mapping fd", 0, code, error.RmFailed),
            }
        }

        var args = abi.Nvos33ParametersWithFd{
            .params = .{
                .h_client = self.root,
                .h_device = self.device,
                .h_memory = handle,
                .length = size,
                .flags = if (system_mem) 0 else abi.nvos33_flags_caching_type_writecombined << 23,
            },
            .fd = fd,
        };
        try self.rmIoctl("RM map CPU", abi.nv_esc_rm_map_memory, &args);
        if (args.params.status != 0) return self.fail("RM map CPU", args.params.status, 0, error.RmFailed);
        return fd;
    }

    fn mapCpuFloatingRaw(
        self: *Device,
        handle: abi.NvHandle,
        size: usize,
        system_mem: bool,
    ) Error![]align(std.heap.page_size_min) u8 {
        const fd = try self.openMapFd(handle, size, system_mem);
        defer linux.closeFd(fd);
        return linux.mapShared(fd, size) catch {
            return self.fail("mmap floating", 0, 0, error.MapFailed);
        };
    }

    fn mapGpuRaw(
        self: *Device,
        handle: abi.NvHandle,
        address: u64,
        size: usize,
        page_bytes: usize,
        map_rm_dma: bool,
        cache_snoop: bool,
    ) Error!void {
        var range = abi.UvmCreateExternalRangeParams{
            .base = address,
            .length = size,
        };
        try self.uvmIoctl("UVM_CREATE_EXTERNAL_RANGE", abi.uvm_create_external_range, &range);
        errdefer self.uvmFreeRaw(address, size);

        if (map_rm_dma) {
            const page_flag: u32 = switch (page_bytes) {
                abi.page_size_4k => abi.nvos46_flags_page_size_4kb,
                abi.page_size_64k => abi.nvos46_flags_page_size_big,
                else => abi.nvos46_flags_page_size_default,
            };
            const snoop_flag: u32 = if (cache_snoop)
                abi.nvos46_flags_cache_snoop_enable
            else
                abi.nvos46_flags_cache_snoop_disable;
            var dma = abi.Nvos46Parameters{
                .h_client = self.root,
                .h_device = self.device,
                .h_dma = self.virtual_memory,
                .h_memory = handle,
                .length = size,
                .dma_offset = address,
                .flags = (page_flag << 8) |
                    (snoop_flag << 4) |
                    (abi.nvos46_flags_dma_offset_fixed_true << 15),
            };
            try self.rmIoctl("RM map GPU", abi.nv_esc_rm_map_memory_dma, &dma);
            if (dma.status != 0 or dma.dma_offset != address) {
                return self.fail("RM map GPU", dma.status, 0, error.RmFailed);
            }
        }
        errdefer if (map_rm_dma) {
            var unmap_dma = abi.Nvos47Parameters{
                .h_client = self.root,
                .h_device = self.device,
                .h_dma = self.virtual_memory,
                .h_memory = handle,
                .dma_offset = address,
            };
            _ = linux.ioctl(
                self.ctl,
                abi.rmIoctlCode(abi.nv_esc_rm_unmap_memory_dma, @sizeOf(abi.Nvos47Parameters)),
                @intFromPtr(&unmap_dma),
            );
        };

        var mapping: abi.UvmMapExternalAllocationParams = .{
            .base = address,
            .length = size,
            .gpu_attributes_count = 1,
            .rm_ctrl_fd = self.ctl,
            .h_client = self.root,
            .h_memory = handle,
        };
        mapping.per_gpu_attributes[0] = .{
            .gpu_uuid = self.uuid,
            .gpu_mapping_type = abi.uvm_gpu_mapping_type_read_write_atomic,
        };
        try self.uvmIoctl("UVM_MAP_EXTERNAL_ALLOCATION", abi.uvm_map_external_allocation, &mapping);
    }

    pub fn unmapGpuRaw(self: *Device, handle: abi.NvHandle, address: u64, size: usize, has_rm_dma: bool) void {
        if (self.uvm >= 0) {
            self.uvmFreeRaw(address, size);
        }
        if (has_rm_dma and self.ctl >= 0 and self.root != 0 and self.virtual_memory != 0) {
            var unmap_dma = abi.Nvos47Parameters{
                .h_client = self.root,
                .h_device = self.device,
                .h_dma = self.virtual_memory,
                .h_memory = handle,
                .dma_offset = address,
            };
            _ = linux.ioctl(
                self.ctl,
                abi.rmIoctlCode(abi.nv_esc_rm_unmap_memory_dma, @sizeOf(abi.Nvos47Parameters)),
                @intFromPtr(&unmap_dma),
            );
        }
    }

    fn uvmFreeRaw(self: *Device, address: u64, size: usize) void {
        if (self.uvm < 0) return;
        switch (self.branch) {
            .r580 => {
                var free_range = abi.v580.UvmFreeParams{ .base = address, .length = size };
                _ = linux.ioctl(self.uvm, abi.uvm_free, @intFromPtr(&free_range));
            },
            .r620 => {
                var free_range = abi.v620.UvmFreeParams{ .base = address };
                _ = linux.ioctl(self.uvm, abi.uvm_free, @intFromPtr(&free_range));
            },
        }
    }

    fn uvmUnregisterChannelRaw(self: *Device, channel_handle: abi.NvHandle) void {
        if (self.uvm < 0) return;
        switch (self.branch) {
            .r580 => {
                var args = abi.v580.UvmUnregisterChannelParams{
                    .gpu_uuid = self.uuid,
                    .h_client = self.root,
                    .h_channel = channel_handle,
                };
                _ = linux.ioctl(self.uvm, abi.uvm_unregister_channel, @intFromPtr(&args));
            },
            .r620 => {
                var args = abi.v620.UvmUnregisterChannelParams{
                    .h_client = self.root,
                    .h_channel = channel_handle,
                };
                _ = linux.ioctl(self.uvm, abi.uvm_unregister_channel, @intFromPtr(&args));
            },
        }
    }

    pub fn rmFreeObject(self: *Device, parent: abi.NvHandle, handle: abi.NvHandle) void {
        if (self.ctl < 0 or self.root == 0 or handle == 0) return;
        var args = abi.Nvos00Parameters{
            .h_root = self.root,
            .h_object_parent = parent,
            .h_object_old = handle,
        };
        _ = linux.ioctl(
            self.ctl,
            abi.rmIoctlCode(abi.nv_esc_rm_free, @sizeOf(abi.Nvos00Parameters)),
            @intFromPtr(&args),
        );
    }

    pub fn rmIoctl(self: *Device, op: []const u8, request: u8, params: anytype) Error!void {
        const T = @typeInfo(@TypeOf(params)).pointer.child;
        self.ioctl_count += 1;
        switch (linux.ioctl(self.ctl, abi.rmIoctlCode(request, @sizeOf(T)), @intFromPtr(params))) {
            .ok => {},
            .err => |code| return self.fail(op, 0, code, error.RmFailed),
        }
    }

    pub fn rmAllocate(
        self: *Device,
        parent: abi.NvHandle,
        class_id: u32,
        params: ?*anyopaque,
        params_size: u32,
    ) Error!abi.NvHandle {
        var args = abi.Nvos21Parameters{
            .h_root = self.root,
            .h_object_parent = parent,
            .h_class = class_id,
            .p_alloc_parms = if (params) |p| @intFromPtr(p) else 0,
            .params_size = params_size,
        };
        try self.rmIoctl("RM allocate", abi.nv_esc_rm_alloc, &args);
        if (args.status != 0) return self.fail("RM allocate", args.status, 0, error.RmFailed);
        return args.h_object_new;
    }

    pub fn rmControl(self: *Device, object: abi.NvHandle, cmd: u32, params: anytype) Error!void {
        const T = @typeInfo(@TypeOf(params)).pointer.child;
        var args = abi.Nvos54Parameters{
            .h_client = self.root,
            .h_object = object,
            .cmd = cmd,
            .params = @intFromPtr(params),
            .params_size = @sizeOf(T),
        };
        try self.rmIoctl("RM control", abi.nv_esc_rm_control, &args);
        if (args.status != 0) return self.fail("RM control", args.status, 0, error.RmFailed);
    }

    pub fn uvmIoctl(self: *Device, op: []const u8, request: u32, params: anytype) Error!void {
        self.ioctl_count += 1;
        switch (linux.ioctl(self.uvm, request, @intFromPtr(params))) {
            .ok => {},
            .err => |code| return self.fail(op, 0, code, error.UvmFailed),
        }
        if (params.rm_status != 0) return self.fail(op, params.rm_status, 0, error.UvmFailed);
    }

    pub fn failOpen(self: *Device, op: []const u8, err: linux.OpenError) Error {
        return switch (err) {
            error.Unavailable, error.PermissionDenied, error.OpenFailed => self.fail(op, 0, 0, error.DeviceUnavailable),
        };
    }

    pub fn fail(self: *Device, op: []const u8, status: u32, os_error: i32, err: Error) Error {
        self.last_error = .{
            .operation = op,
            .status = status,
            .os_error = os_error,
        };
        return err;
    }
};

fn alignForwardUsize(value: usize, alignment: usize) ?usize {
    const mask = alignment - 1;
    const sum = std.math.add(usize, value, mask) catch return null;
    return sum & ~mask;
}

fn readRusdField(comptime T: type, src: *const volatile T) ?T {
    var attempt: u32 = 0;
    while (attempt < 16) : (attempt += 1) {
        const seq0 = src.last_modified_timestamp;
        linux.lfence();
        if (!abi.rusdSeqDataValid(seq0)) {
            if (seq0 == abi.rusd_timestamp_invalid) return null;
            linux.pause();
            continue;
        }
        var copy: T = undefined;
        const dst_bytes = std.mem.asBytes(&copy);
        const src_bytes: [*]const volatile u8 = @ptrCast(src);
        for (dst_bytes, 0..) |*b, idx| {
            b.* = src_bytes[idx];
        }
        linux.lfence();
        const seq1 = src.last_modified_timestamp;
        if (seq0 == seq1) return copy;
    }
    return null;
}

fn sleepBriefMs(ms: u32) void {
    if (comptime !linux.supported) return;
    const ts = std.os.linux.timespec{
        .sec = 0,
        .nsec = @as(isize, ms) * std.time.ns_per_ms,
    };
    _ = std.os.linux.nanosleep(&ts, null);
}
