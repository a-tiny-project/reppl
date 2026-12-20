const std = @import("std");
const gpu_abi = @import("gpu_abi");
const gpu_core = @import("gpu_core");
const contract = gpu_core.contract;
const dmabuf_mod = @import("../vulkan/dmabuf.zig");
const vulkan_mod = @import("../vulkan/root.zig");

pub const magic: u32 = 0x5447_5042;
pub const version: u32 = 2;
pub const cuda_staging_slot_count: usize = 8;
pub const cuda_staging_slot_bytes: usize = 2 * 1024 * 1024;
pub const cuda_staging_total_bytes: usize = cuda_staging_slot_count * cuda_staging_slot_bytes;

pub const Op = enum(u32) {
    handshake = 1,
    remap_shm = 2,
    shutdown = 3,
    enumerate_devices = 4,

    vk_init = 100,
    vk_deinit = 101,
    vk_query_capabilities = 102,
    vk_load_artifact = 103,
    vk_allocate_buffer = 104,
    vk_write_buffer = 105,
    vk_read_buffer = 106,
    vk_create_stream = 107,
    vk_create_event = 108,
    vk_launch = 109,
    vk_record_sequence = 110,
    vk_submit_sequence = 111,
    vk_synchronize = 112,
    vk_query_event = 113,
    vk_record_event = 114,
    vk_elapsed_event_ns = 115,
    vk_destroy_object = 116,
    vk_allocate_texture = 117,
    vk_destroy_texture = 118,
    vk_write_texture = 119,
    vk_read_texture = 120,
    vk_load_render_artifact = 121,
    vk_create_render_bindings = 122,
    vk_render = 123,
    vk_record_render_bundle = 124,
    vk_submit_render_bundle = 125,
    vk_placement = 126,
    vk_record_floor = 127,
    vk_dmabuf_render_node = 128,
    vk_dmabuf_color_modifiers = 129,
    vk_create_dmabuf_target = 130,
    vk_destroy_dmabuf_target = 131,
    vk_dmabuf_next_index = 132,
    vk_dmabuf_signalled_point = 133,
    vk_begin_dmabuf_frame = 134,
    vk_submit_dmabuf_frame = 135,
    vk_submit_dmabuf_buffer_copy = 136,
    vk_reclaim_dmabuf_frame = 137,
    vk_abandon_dmabuf_frame = 138,
    vk_dmabuf_bridge_floor = 139,
    vk_create_dmabuf_surface = 140,
    vk_destroy_surface = 141,
    vk_dmabuf_surface_next_index = 142,
    vk_dmabuf_surface_last_frame = 143,
    vk_reclaim_dmabuf_surface_frame = 144,
    vk_acquire_surface_frame = 145,
    vk_write_surface_frame = 146,
    vk_read_surface_frame = 147,
    vk_present_surface_frame = 148,

    cu_init = 200,
    cu_deinit = 201,
    cu_query_capabilities = 202,
    cu_load_artifact = 203,
    cu_validate_loaded_artifact = 204,
    cu_query_body_resources = 205,
    cu_allocate_buffer = 206,
    cu_write_buffer = 207,
    cu_fill_buffer = 208,
    cu_read_buffer = 209,
    cu_create_stream = 210,
    cu_create_event = 211,
    cu_launch = 212,
    cu_record_sequence = 213,
    cu_submit_sequence = 214,
    cu_synchronize = 215,
    cu_query_event = 216,
    cu_query_stream = 217,
    cu_record_event = 218,
    cu_elapsed_event_ns = 219,
    cu_destroy_object = 220,
    cu_direct_launch = 221,
    cu_direct_fill = 222,
    cu_direct_write = 223,
    cu_direct_complete = 224,
    cu_wait_events = 225,
    cu_init_staging = 226,
    cu_write_buffer_staged = 227,
    cu_wait_staging_slot = 228,
};

pub const Request = extern struct {
    op: u32 = 0,
    flags: u32 = 0,
    payload_len: u64 = 0,
    args: [14]u64 = @splat(0),
};

pub const Response = extern struct {
    status: u32 = 0,
    extra: u32 = 0,
    payload_len: u64 = 0,
    values: [14]u64 = @splat(0),
};

comptime {
    std.debug.assert(@sizeOf(Request) == 128);
    std.debug.assert(@sizeOf(Response) == 128);
}

pub const WireError = enum(u32) {
    ok = 0,

    RequirementFactsIncomplete = 1,
    RequirementUndischarged = 2,
    RecipeBudgetExceeded = 3,
    WorkOverflow = 4,
    BodyAdmissionRefused = 5,
    ArithmeticShiftUnsupported = 6,
    UnsupportedOperation = 7,
    InvalidArtifact = 8,
    CapabilityMismatch = 9,
    CompilationFailed = 10,
    OutOfMemory = 11,

    Overflow = 12,
    UnsupportedPreparedBackend = 13,
    UnsupportedCapability = 14,
    UnsupportedLane = 15,
    ForeignState = 16,
    StaleObject = 17,
    WrongObjectKind = 18,
    ClosedState = 19,
    IdentityExhausted = 20,
    CapacityExceeded = 21,
    InvocationBusy = 22,
    UnadmittedObject = 23,
    SnapshotBusy = 24,
    StaleSnapshot = 25,
    StaleInvocation = 26,
    RuntimePoisoned = 27,
    ReleaseUnknown = 28,
    ResultNotDelivered = 29,
    ResultAlreadyDelivered = 30,
    UnsupportedArtifactFormat = 31,
    ArtifactIdentityMismatch = 32,
    InvalidBuffer = 33,
    StorageBindingLimitUnavailable = 34,
    StorageBindingSpanUnsupported = 35,
    BufferSpanOutOfBounds = 36,
    ViewAddressUnsupported = 37,
    ReadBufferDestinationTooSmall = 38,
    InvalidSurface = 39,
    InvalidTexture = 40,
    InvalidSurfaceFrame = 41,
    InvalidRenderArtifact = 42,
    SurfaceAlreadyAcquired = 43,
    SurfaceFrameExpired = 44,
    InvalidStream = 45,
    InvalidEvent = 46,
    LaunchArgumentMismatch = 47,
    KernelArgumentLimitExceeded = 48,
    ArtifactArchitectureMismatch = 49,
    SequenceCapacityExceeded = 50,
    RecordingCapacityExceeded = 51,
    LaunchFailed = 52,
    LoadedCodeCapacityExceeded = 53,
    RenderArgumentMismatch = 54,
    PushConstantRangeExceeded = 55,
    RenderFailed = 56,
    ResultMismatch = 57,
    RuntimeUnavailable = 58,
    DeviceLost = 59,
    MissingPayloadDeinit = 60,

    NoDmabufDevice = 61,
    DeviceMismatch = 62,
    NoSharedModifier = 63,
    RenderNodeUnavailable = 64,
    Timeout = 65,

    CudaDriverNotFound = 100,
    CudaSymbolMissing = 101,
    CudaNotInitialized = 102,
    CudaDeinitialized = 103,
    CudaOutOfMemory = 104,
    CudaInvalidValue = 105,
    CudaInvalidContext = 106,
    CudaInvalidImage = 107,
    CudaInvalidHandle = 108,
    CudaInvalidPtx = 109,
    CudaUnsupportedPtxVersion = 110,
    CudaJitCompilerNotFound = 111,
    CudaLaunchFailed = 112,
    CudaLaunchOutOfResources = 113,
    CudaLaunchTimeout = 114,
    CudaLaunchIncompatibleTexturing = 115,
    CudaNoDevice = 116,
    CudaInvalidDevice = 117,
    CudaNoBinaryForGpu = 118,
    CudaIllegalAddress = 119,
    CudaNotSupported = 120,
    CudaSharedObjectSymbolNotFound = 121,
    CudaSharedObjectInitFailed = 122,
    CudaUnknown = 123,
    CudaStreamPoisoned = 124,
};

pub fn wireErrorFromDmabuf(err: vulkan_mod.DmabufError) u32 {
    return @backingInt(switch (err) {
        error.RequirementFactsIncomplete => WireError.RequirementFactsIncomplete,
        error.RequirementUndischarged => WireError.RequirementUndischarged,
        error.RecipeBudgetExceeded => WireError.RecipeBudgetExceeded,
        error.WorkOverflow => WireError.WorkOverflow,
        error.BodyAdmissionRefused => WireError.BodyAdmissionRefused,
        error.ArithmeticShiftUnsupported => WireError.ArithmeticShiftUnsupported,
        error.UnsupportedOperation => WireError.UnsupportedOperation,
        error.InvalidArtifact => WireError.InvalidArtifact,
        error.CapabilityMismatch => WireError.CapabilityMismatch,
        error.CompilationFailed => WireError.CompilationFailed,
        error.OutOfMemory => WireError.OutOfMemory,
        error.Overflow => WireError.Overflow,
        error.UnsupportedPreparedBackend => WireError.UnsupportedPreparedBackend,
        error.UnsupportedCapability => WireError.UnsupportedCapability,
        error.UnsupportedLane => WireError.UnsupportedLane,
        error.ForeignState => WireError.ForeignState,
        error.StaleObject => WireError.StaleObject,
        error.WrongObjectKind => WireError.WrongObjectKind,
        error.ClosedState => WireError.ClosedState,
        error.IdentityExhausted => WireError.IdentityExhausted,
        error.CapacityExceeded => WireError.CapacityExceeded,
        error.InvocationBusy => WireError.InvocationBusy,
        error.UnadmittedObject => WireError.UnadmittedObject,
        error.SnapshotBusy => WireError.SnapshotBusy,
        error.StaleSnapshot => WireError.StaleSnapshot,
        error.StaleInvocation => WireError.StaleInvocation,
        error.RuntimePoisoned => WireError.RuntimePoisoned,
        error.ReleaseUnknown => WireError.ReleaseUnknown,
        error.ResultNotDelivered => WireError.ResultNotDelivered,
        error.ResultAlreadyDelivered => WireError.ResultAlreadyDelivered,
        error.UnsupportedArtifactFormat => WireError.UnsupportedArtifactFormat,
        error.ArtifactIdentityMismatch => WireError.ArtifactIdentityMismatch,
        error.InvalidBuffer => WireError.InvalidBuffer,
        error.StorageBindingLimitUnavailable => WireError.StorageBindingLimitUnavailable,
        error.StorageBindingSpanUnsupported => WireError.StorageBindingSpanUnsupported,
        error.BufferSpanOutOfBounds => WireError.BufferSpanOutOfBounds,
        error.ViewAddressUnsupported => WireError.ViewAddressUnsupported,
        error.ReadBufferDestinationTooSmall => WireError.ReadBufferDestinationTooSmall,
        error.InvalidSurface => WireError.InvalidSurface,
        error.InvalidTexture => WireError.InvalidTexture,
        error.InvalidSurfaceFrame => WireError.InvalidSurfaceFrame,
        error.InvalidRenderArtifact => WireError.InvalidRenderArtifact,
        error.SurfaceAlreadyAcquired => WireError.SurfaceAlreadyAcquired,
        error.SurfaceFrameExpired => WireError.SurfaceFrameExpired,
        error.InvalidStream => WireError.InvalidStream,
        error.InvalidEvent => WireError.InvalidEvent,
        error.LaunchArgumentMismatch => WireError.LaunchArgumentMismatch,
        error.KernelArgumentLimitExceeded => WireError.KernelArgumentLimitExceeded,
        error.ArtifactArchitectureMismatch => WireError.ArtifactArchitectureMismatch,
        error.SequenceCapacityExceeded => WireError.SequenceCapacityExceeded,
        error.RecordingCapacityExceeded => WireError.RecordingCapacityExceeded,
        error.LaunchFailed => WireError.LaunchFailed,
        error.LoadedCodeCapacityExceeded => WireError.LoadedCodeCapacityExceeded,
        error.RenderArgumentMismatch => WireError.RenderArgumentMismatch,
        error.PushConstantRangeExceeded => WireError.PushConstantRangeExceeded,
        error.RenderFailed => WireError.RenderFailed,
        error.ResultMismatch => WireError.ResultMismatch,
        error.RuntimeUnavailable => WireError.RuntimeUnavailable,
        error.DeviceLost => WireError.DeviceLost,
        error.MissingPayloadDeinit => WireError.MissingPayloadDeinit,
        error.NoDmabufDevice => WireError.NoDmabufDevice,
        error.DeviceMismatch => WireError.DeviceMismatch,
        error.NoSharedModifier => WireError.NoSharedModifier,
        error.RenderNodeUnavailable => WireError.RenderNodeUnavailable,
        error.Timeout => WireError.Timeout,
    });
}

pub fn wireErrorFromBackend(err: contract.BackendError) u32 {
    return wireErrorFromDmabuf(err);
}

pub fn wireErrorFromAny(err: anyerror) u32 {
    const name = @errorName(err);
    inline for (
        @typeInfo(WireError).@"enum".field_names,
        @typeInfo(WireError).@"enum".field_values,
    ) |field_name, field_value| {
        if (field_value != 0 and std.mem.eql(u8, name, field_name)) {
            return @intCast(field_value);
        }
    }
    return @backingInt(WireError.LaunchFailed);
}

pub fn dmabufErrorFromWire(code: u32) vulkan_mod.DmabufError!void {
    if (code == 0) return;
    const tag = std.enums.fromInt(WireError, code) orelse return error.RuntimeUnavailable;
    return switch (tag) {
        .ok => {},
        .RequirementFactsIncomplete => error.RequirementFactsIncomplete,
        .RequirementUndischarged => error.RequirementUndischarged,
        .RecipeBudgetExceeded => error.RecipeBudgetExceeded,
        .WorkOverflow => error.WorkOverflow,
        .BodyAdmissionRefused => error.BodyAdmissionRefused,
        .ArithmeticShiftUnsupported => error.ArithmeticShiftUnsupported,
        .UnsupportedOperation => error.UnsupportedOperation,
        .InvalidArtifact => error.InvalidArtifact,
        .CapabilityMismatch => error.CapabilityMismatch,
        .CompilationFailed => error.CompilationFailed,
        .OutOfMemory => error.OutOfMemory,
        .Overflow => error.Overflow,
        .UnsupportedPreparedBackend => error.UnsupportedPreparedBackend,
        .UnsupportedCapability => error.UnsupportedCapability,
        .UnsupportedLane => error.UnsupportedLane,
        .ForeignState => error.ForeignState,
        .StaleObject => error.StaleObject,
        .WrongObjectKind => error.WrongObjectKind,
        .ClosedState => error.ClosedState,
        .IdentityExhausted => error.IdentityExhausted,
        .CapacityExceeded => error.CapacityExceeded,
        .InvocationBusy => error.InvocationBusy,
        .UnadmittedObject => error.UnadmittedObject,
        .SnapshotBusy => error.SnapshotBusy,
        .StaleSnapshot => error.StaleSnapshot,
        .StaleInvocation => error.StaleInvocation,
        .RuntimePoisoned => error.RuntimePoisoned,
        .ReleaseUnknown => error.ReleaseUnknown,
        .ResultNotDelivered => error.ResultNotDelivered,
        .ResultAlreadyDelivered => error.ResultAlreadyDelivered,
        .UnsupportedArtifactFormat => error.UnsupportedArtifactFormat,
        .ArtifactIdentityMismatch => error.ArtifactIdentityMismatch,
        .InvalidBuffer => error.InvalidBuffer,
        .StorageBindingLimitUnavailable => error.StorageBindingLimitUnavailable,
        .StorageBindingSpanUnsupported => error.StorageBindingSpanUnsupported,
        .BufferSpanOutOfBounds => error.BufferSpanOutOfBounds,
        .ViewAddressUnsupported => error.ViewAddressUnsupported,
        .ReadBufferDestinationTooSmall => error.ReadBufferDestinationTooSmall,
        .InvalidSurface => error.InvalidSurface,
        .InvalidTexture => error.InvalidTexture,
        .InvalidSurfaceFrame => error.InvalidSurfaceFrame,
        .InvalidRenderArtifact => error.InvalidRenderArtifact,
        .SurfaceAlreadyAcquired => error.SurfaceAlreadyAcquired,
        .SurfaceFrameExpired => error.SurfaceFrameExpired,
        .InvalidStream => error.InvalidStream,
        .InvalidEvent => error.InvalidEvent,
        .LaunchArgumentMismatch => error.LaunchArgumentMismatch,
        .KernelArgumentLimitExceeded => error.KernelArgumentLimitExceeded,
        .ArtifactArchitectureMismatch => error.ArtifactArchitectureMismatch,
        .SequenceCapacityExceeded => error.SequenceCapacityExceeded,
        .RecordingCapacityExceeded => error.RecordingCapacityExceeded,
        .LaunchFailed => error.LaunchFailed,
        .LoadedCodeCapacityExceeded => error.LoadedCodeCapacityExceeded,
        .RenderArgumentMismatch => error.RenderArgumentMismatch,
        .PushConstantRangeExceeded => error.PushConstantRangeExceeded,
        .RenderFailed => error.RenderFailed,
        .ResultMismatch => error.ResultMismatch,
        .RuntimeUnavailable => error.RuntimeUnavailable,
        .DeviceLost => error.DeviceLost,
        .MissingPayloadDeinit => error.MissingPayloadDeinit,
        .NoDmabufDevice => error.NoDmabufDevice,
        .DeviceMismatch => error.DeviceMismatch,
        .NoSharedModifier => error.NoSharedModifier,
        .RenderNodeUnavailable => error.RenderNodeUnavailable,
        .Timeout => error.Timeout,
        else => error.RuntimeUnavailable,
    };
}

pub fn backendErrorFromWire(code: u32) contract.BackendError!void {
    dmabufErrorFromWire(code) catch |err| switch (err) {
        error.NoDmabufDevice,
        error.DeviceMismatch,
        error.NoSharedModifier,
        => return error.CapabilityMismatch,
        error.RenderNodeUnavailable => return error.RuntimeUnavailable,
        error.Timeout => return error.SurfaceFrameExpired,
        else => |backend_err| return backend_err,
    };
}

pub fn anyErrorFromWire(code: u32) ?anyerror {
    if (code == 0) return null;
    const tag = std.enums.fromInt(WireError, code) orelse return error.RuntimeUnavailable;
    return switch (tag) {
        .ok => null,
        .CudaDriverNotFound => error.CudaDriverNotFound,
        .CudaSymbolMissing => error.CudaSymbolMissing,
        .CudaNotInitialized => error.CudaNotInitialized,
        .CudaDeinitialized => error.CudaDeinitialized,
        .CudaOutOfMemory => error.CudaOutOfMemory,
        .CudaInvalidValue => error.CudaInvalidValue,
        .CudaInvalidContext => error.CudaInvalidContext,
        .CudaInvalidImage => error.CudaInvalidImage,
        .CudaInvalidHandle => error.CudaInvalidHandle,
        .CudaInvalidPtx => error.CudaInvalidPtx,
        .CudaUnsupportedPtxVersion => error.CudaUnsupportedPtxVersion,
        .CudaJitCompilerNotFound => error.CudaJitCompilerNotFound,
        .CudaLaunchFailed => error.CudaLaunchFailed,
        .CudaLaunchOutOfResources => error.CudaLaunchOutOfResources,
        .CudaLaunchTimeout => error.CudaLaunchTimeout,
        .CudaLaunchIncompatibleTexturing => error.CudaLaunchIncompatibleTexturing,
        .CudaNoDevice => error.CudaNoDevice,
        .CudaInvalidDevice => error.CudaInvalidDevice,
        .CudaNoBinaryForGpu => error.CudaNoBinaryForGpu,
        .CudaIllegalAddress => error.CudaIllegalAddress,
        .CudaNotSupported => error.CudaNotSupported,
        .CudaSharedObjectSymbolNotFound => error.CudaSharedObjectSymbolNotFound,
        .CudaSharedObjectInitFailed => error.CudaSharedObjectInitFailed,
        .CudaUnknown => error.CudaUnknown,
        .CudaStreamPoisoned => error.CudaStreamPoisoned,
        else => blk: {
            dmabufErrorFromWire(code) catch |err| break :blk err;
            break :blk null;
        },
    };
}

pub const DiagnosticTag = enum(u32) {
    none = 0,
    DriverUnavailable = 1,
    SymbolMissing = 2,
    TimelineSemaphoreUnavailable = 3,
    DeviceLost = 4,
    OutOfHostMemory = 5,
    OutOfDeviceMemory = 6,
    InitializationFailed = 7,
    MemoryMapFailed = 8,
    LayerNotPresent = 9,
    ExtensionNotPresent = 10,
    FeatureNotPresent = 11,
    IncompatibleDriver = 12,
    TooManyObjects = 13,
    FormatNotSupported = 14,
    FragmentedPool = 15,
    OutOfPoolMemory = 16,
    VulkanUnknown = 17,
    SurfaceLost = 18,
    SurfaceOutOfDate = 19,
    NativeWindowInUse = 20,
    NoDevice = 21,
    InvalidDevice = 22,
    StreamPoisoned = 23,
    OutOfMemory = 24,
    RuntimeUnavailable = 25,
    BrokerUnavailable = 26,
};

pub fn diagnosticFromName(name: []const u8) u32 {
    inline for (
        @typeInfo(DiagnosticTag).@"enum".field_names,
        @typeInfo(DiagnosticTag).@"enum".field_values,
    ) |field_name, field_value| {
        if (std.mem.eql(u8, name, field_name)) return @intCast(field_value);
    }
    return @backingInt(DiagnosticTag.VulkanUnknown);
}

pub fn diagnosticText(code: u32) []const u8 {
    const tag = std.enums.fromInt(DiagnosticTag, code) orelse return "VulkanUnknown";
    return @tagName(tag);
}

pub const CodecError = error{
    BufferTooSmall,
    MalformedPayload,
};

pub const ShmWriter = struct {
    buf: []u8,
    pos: usize = 0,

    pub fn init(buf: []u8) ShmWriter {
        return .{ .buf = buf };
    }

    pub fn written(self: *const ShmWriter) usize {
        return self.pos;
    }

    pub fn writeInt(self: *ShmWriter, comptime T: type, value: T) CodecError!void {
        const size = @sizeOf(T);
        if (self.pos + size > self.buf.len) return error.BufferTooSmall;
        std.mem.writeInt(T, self.buf[self.pos..][0..size], value, .little);
        self.pos += size;
    }

    pub fn writeBool(self: *ShmWriter, value: bool) CodecError!void {
        return self.writeInt(u8, if (value) 1 else 0);
    }

    pub fn writeFloat(self: *ShmWriter, comptime T: type, value: T) CodecError!void {
        const Int = switch (T) {
            f32 => u32,
            f64 => u64,
            else => @compileError("unsupported float type"),
        };
        return self.writeInt(Int, @bitCast(value));
    }

    pub fn writeRaw(self: *ShmWriter, bytes: []const u8) CodecError!void {
        if (self.pos + bytes.len > self.buf.len) return error.BufferTooSmall;
        @memcpy(self.buf[self.pos..][0..bytes.len], bytes);
        self.pos += bytes.len;
    }

    pub fn writeBytes(self: *ShmWriter, bytes: []const u8) CodecError!void {
        try self.writeInt(u64, bytes.len);
        try self.writeRaw(bytes);
    }

    pub fn writeOptU32(self: *ShmWriter, value: ?u32) CodecError!void {
        try self.writeBool(value != null);
        try self.writeInt(u32, value orelse 0);
    }

    pub fn writeOptU64(self: *ShmWriter, value: ?u64) CodecError!void {
        try self.writeBool(value != null);
        try self.writeInt(u64, value orelse 0);
    }

    pub fn writeOptBytes(self: *ShmWriter, value: ?[]const u8) CodecError!void {
        try self.writeBool(value != null);
        if (value) |bytes| try self.writeBytes(bytes);
    }

    pub fn writePod(self: *ShmWriter, value: anytype) CodecError!void {
        const bytes = std.mem.asBytes(&value);
        try self.writeRaw(bytes);
    }
};

pub const ShmReader = struct {
    buf: []const u8,
    pos: usize = 0,

    pub fn init(buf: []const u8) ShmReader {
        return .{ .buf = buf };
    }

    pub fn readInt(self: *ShmReader, comptime T: type) CodecError!T {
        const size = @sizeOf(T);
        if (self.pos + size > self.buf.len) return error.MalformedPayload;
        const value = std.mem.readInt(T, self.buf[self.pos..][0..size], .little);
        self.pos += size;
        return value;
    }

    pub fn readBool(self: *ShmReader) CodecError!bool {
        return (try self.readInt(u8)) != 0;
    }

    pub fn readFloat(self: *ShmReader, comptime T: type) CodecError!T {
        const Int = switch (T) {
            f32 => u32,
            f64 => u64,
            else => @compileError("unsupported float type"),
        };
        return @bitCast(try self.readInt(Int));
    }

    pub fn readRaw(self: *ShmReader, len: usize) CodecError![]const u8 {
        if (len > self.buf.len - self.pos) return error.MalformedPayload;
        const slice = self.buf[self.pos..][0..len];
        self.pos += len;
        return slice;
    }

    pub fn readBytes(self: *ShmReader) CodecError![]const u8 {
        const len_u64 = try self.readInt(u64);
        const len = std.math.cast(usize, len_u64) orelse return error.MalformedPayload;
        return self.readRaw(len);
    }

    pub fn readOptU32(self: *ShmReader) CodecError!?u32 {
        const present = try self.readBool();
        const value = try self.readInt(u32);
        return if (present) value else null;
    }

    pub fn readOptU64(self: *ShmReader) CodecError!?u64 {
        const present = try self.readBool();
        const value = try self.readInt(u64);
        return if (present) value else null;
    }

    pub fn readOptBytes(self: *ShmReader) CodecError!?[]const u8 {
        if (!(try self.readBool())) return null;
        return try self.readBytes();
    }

    pub fn readPod(self: *ShmReader, comptime T: type) CodecError!T {
        const slice = try self.readRaw(@sizeOf(T));
        var out: T = undefined;
        @memcpy(std.mem.asBytes(&out), slice);
        return out;
    }

    pub fn readEnum(self: *ShmReader, comptime E: type) CodecError!E {
        const Tag = @typeInfo(E).@"enum".tag_type;
        const Wire = if (@bitSizeOf(Tag) <= 8) u8 else if (@bitSizeOf(Tag) <= 16) u16 else u32;
        const raw = try self.readInt(Wire);
        const casted = std.math.cast(Tag, raw) orelse return error.MalformedPayload;
        return std.enums.fromInt(E, casted) orelse return error.MalformedPayload;
    }
};

pub fn encodeCapabilities(w: *ShmWriter, caps: contract.BackendCapabilities) CodecError!void {
    try w.writeInt(u8, @backingInt(caps.identity.backend));
    try w.writeInt(u8, @backingInt(caps.identity.family));
    try w.writeBytes(caps.identity.name);
    try w.writeOptU32(caps.identity.vendor_id);
    try w.writeOptU32(caps.identity.device_id);
    try w.writeOptBytes(caps.identity.driver_version);

    try w.writeOptU64(caps.memory.global_bytes);
    try w.writeOptU64(caps.memory.max_allocation_bytes);
    try w.writeOptU64(caps.memory.max_storage_binding_bytes);
    try w.writeOptU32(caps.memory.shared_memory_per_threadgroup_bytes);
    try w.writeOptU64(caps.memory.constant_memory_bytes);
    try w.writeInt(u32, caps.memory.min_buffer_alignment);
    try w.writeBool(caps.memory.unified_memory);
    try w.writeBool(caps.memory.host_visible_device_memory);

    try w.writeBool(caps.subgroup.supported);
    try w.writeInt(u32, caps.subgroup.size_min);
    try w.writeInt(u32, caps.subgroup.size_max);
    try w.writeBool(caps.subgroup.shuffle);
    try w.writeBool(caps.subgroup.ballot);
    try w.writeBool(caps.subgroup.vote);
    try w.writeBool(caps.subgroup.arithmetic);
    try w.writeBool(caps.subgroup.scan);

    try w.writeBool(caps.float_controls.denorm_preserve.f16);
    try w.writeBool(caps.float_controls.denorm_preserve.f32);
    try w.writeBool(caps.float_controls.denorm_preserve.f64);
    try w.writeBool(caps.float_controls.signed_zero_inf_nan_preserve.f16);
    try w.writeBool(caps.float_controls.signed_zero_inf_nan_preserve.f32);
    try w.writeBool(caps.float_controls.signed_zero_inf_nan_preserve.f64);
    try w.writeBool(caps.float_controls.rounding_rte.f16);
    try w.writeBool(caps.float_controls.rounding_rte.f32);
    try w.writeBool(caps.float_controls.rounding_rte.f64);
    try w.writeOptU32(if (caps.float_controls.denorm_behavior_independence) |v| @backingInt(v) else null);

    try w.writeInt(u32, caps.threadgroup.max_threads);
    for (caps.threadgroup.max_blocks) |v| try w.writeInt(u32, v);
    for (caps.threadgroup.max_threads_per_dim) |v| try w.writeInt(u32, v);
    for (caps.threadgroup.max_grid_per_dim) |v| try w.writeInt(u32, v);
    try w.writeInt(u32, caps.threadgroup.shared_memory_bytes);

    try w.writeInt(u64, caps.dtypes.bits);

    try w.writeBool(caps.layouts.row_major);
    try w.writeBool(caps.layouts.column_major);
    try w.writeBool(caps.layouts.compact_strides);
    try w.writeBool(caps.layouts.arbitrary_strides);
    try w.writeBool(caps.layouts.broadcast_strides);
    try w.writeBool(caps.layouts.tiled);
    try w.writeBool(caps.layouts.vectorized);
    try w.writeBool(caps.layouts.opaque_backend_layouts);

    try w.writeBool(caps.runtime.driver_loaded);
    try w.writeBool(caps.runtime.device_context);
    try w.writeBool(caps.runtime.streams);
    try w.writeBool(caps.runtime.events);
    try w.writeBool(caps.runtime.stream_writes);
    try w.writeBool(caps.runtime.timeline_events);
    try w.writeBool(caps.runtime.host_pinned_memory);
    try w.writeBool(caps.runtime.external_allocator);

    try w.writeInt(u16, caps.features.toBits());
    try w.writeInt(u64, caps.artifact_formats.bits);

    try w.writeBool(caps.textures.supported);
    try w.writeInt(u64, caps.textures.formats.bits);
    try encodeTextureUsage(w, caps.textures.usages);
    try encodeTextureExtent(w, caps.textures.max_extent);
    try w.writeInt(u32, caps.textures.max_sample_count);
    try w.writeInt(u32, caps.textures.max_mip_levels);

    try w.writeBool(caps.surfaces.supported);
    try w.writeInt(u64, caps.surfaces.platforms.bits);
    try w.writeInt(u64, caps.surfaces.formats.bits);
    try w.writeInt(u64, caps.surfaces.color_spaces.bits);
    try w.writeInt(u64, caps.surfaces.present_modes.bits);
    try encodeTextureUsage(w, caps.surfaces.usages);
    try w.writeInt(u32, caps.surfaces.max_extent.width);
    try w.writeInt(u32, caps.surfaces.max_extent.height);
    try w.writeInt(u32, caps.surfaces.max_frames_in_flight);

    try w.writeBool(caps.raster.supported);
    try w.writeInt(u64, caps.raster.artifact_formats.bits);
    try w.writeInt(u64, caps.raster.target_formats.bits);
    try w.writeInt(u64, caps.raster.depth_formats.bits);
    try w.writeInt(u64, caps.raster.blend_modes.bits);
    try w.writeInt(u64, caps.raster.topologies.bits);
    try w.writeInt(u64, caps.raster.vertex_formats.bits);
    try w.writeInt(u64, caps.raster.binding_kinds.bits);
    try w.writeInt(u64, caps.raster.index_formats.bits);
    try w.writeInt(u32, caps.raster.max_vertex_buffers);
    try w.writeInt(u32, caps.raster.max_vertex_attributes);
    try w.writeInt(u32, caps.raster.max_bindings);
    try w.writeBool(caps.raster.instancing);
    try w.writeInt(u32, caps.raster.max_push_constant_bytes);
    try w.writeBool(caps.raster.depth_bias);
    try w.writeBool(caps.raster.depth_bias_clamp);
    try w.writeInt(u8, caps.raster.max_anisotropy);
    try w.writeBool(caps.raster.mip_lod_bias);
    try w.writeOptU32(if (caps.cuda_sm) |sm| @as(u32, sm) else null);
    try w.writeOptU32(if (caps.metal_family) |family| @as(u32, @backingInt(family)) else null);
}

pub fn decodeCapabilities(
    r: *ShmReader,
    name_buf: *[256]u8,
    driver_buf: *[128]u8,
) CodecError!contract.BackendCapabilities {
    const kind = try r.readEnum(contract.BackendKind);
    const family = try r.readEnum(contract.DeviceFamily);
    const raw_name = try r.readBytes();
    const name_len = @min(raw_name.len, name_buf.len);
    @memcpy(name_buf[0..name_len], raw_name[0..name_len]);
    const vendor_id = try r.readOptU32();
    const device_id = try r.readOptU32();
    const raw_driver = try r.readOptBytes();
    const driver_version: ?[]const u8 = if (raw_driver) |bytes| blk: {
        const len = @min(bytes.len, driver_buf.len);
        @memcpy(driver_buf[0..len], bytes[0..len]);
        break :blk driver_buf[0..len];
    } else null;

    var caps = contract.BackendCapabilities{
        .identity = .{
            .backend = kind,
            .family = family,
            .name = name_buf[0..name_len],
            .vendor_id = vendor_id,
            .device_id = device_id,
            .driver_version = driver_version,
        },
        .memory = .{
            .global_bytes = try r.readOptU64(),
            .max_allocation_bytes = try r.readOptU64(),
            .max_storage_binding_bytes = try r.readOptU64(),
            .shared_memory_per_threadgroup_bytes = try r.readOptU32(),
            .constant_memory_bytes = try r.readOptU64(),
            .min_buffer_alignment = try r.readInt(u32),
            .unified_memory = try r.readBool(),
            .host_visible_device_memory = try r.readBool(),
        },
        .subgroup = .{
            .supported = try r.readBool(),
            .size_min = try r.readInt(u32),
            .size_max = try r.readInt(u32),
            .shuffle = try r.readBool(),
            .ballot = try r.readBool(),
            .vote = try r.readBool(),
            .arithmetic = try r.readBool(),
            .scan = try r.readBool(),
        },
        .float_controls = .{
            .denorm_preserve = .{
                .f16 = try r.readBool(),
                .f32 = try r.readBool(),
                .f64 = try r.readBool(),
            },
            .signed_zero_inf_nan_preserve = .{
                .f16 = try r.readBool(),
                .f32 = try r.readBool(),
                .f64 = try r.readBool(),
            },
            .rounding_rte = .{
                .f16 = try r.readBool(),
                .f32 = try r.readBool(),
                .f64 = try r.readBool(),
            },
            .denorm_behavior_independence = if (try r.readOptU32()) |v|
                std.enums.fromInt(gpu_abi.FloatControlIndependence, v) orelse return error.MalformedPayload
            else
                null,
        },
    };
    caps.threadgroup.max_threads = try r.readInt(u32);
    for (&caps.threadgroup.max_blocks) |*v| v.* = try r.readInt(u32);
    for (&caps.threadgroup.max_threads_per_dim) |*v| v.* = try r.readInt(u32);
    for (&caps.threadgroup.max_grid_per_dim) |*v| v.* = try r.readInt(u32);
    caps.threadgroup.shared_memory_bytes = try r.readInt(u32);

    caps.dtypes = .{ .bits = try r.readInt(u64) };
    caps.layouts = .{
        .row_major = try r.readBool(),
        .column_major = try r.readBool(),
        .compact_strides = try r.readBool(),
        .arbitrary_strides = try r.readBool(),
        .broadcast_strides = try r.readBool(),
        .tiled = try r.readBool(),
        .vectorized = try r.readBool(),
        .opaque_backend_layouts = try r.readBool(),
    };
    caps.runtime = .{
        .driver_loaded = try r.readBool(),
        .device_context = try r.readBool(),
        .streams = try r.readBool(),
        .events = try r.readBool(),
        .stream_writes = try r.readBool(),
        .timeline_events = try r.readBool(),
        .host_pinned_memory = try r.readBool(),
        .external_allocator = try r.readBool(),
    };
    caps.features = gpu_abi.Features.fromBits(try r.readInt(u16));
    caps.artifact_formats = .{ .bits = try r.readInt(u64) };

    caps.textures = .{
        .supported = try r.readBool(),
        .formats = .{ .bits = try r.readInt(u64) },
        .usages = try decodeTextureUsage(r),
        .max_extent = try decodeTextureExtent(r),
        .max_sample_count = try r.readInt(u32),
        .max_mip_levels = try r.readInt(u32),
    };
    caps.surfaces = .{
        .supported = try r.readBool(),
        .platforms = .{ .bits = try r.readInt(u64) },
        .formats = .{ .bits = try r.readInt(u64) },
        .color_spaces = .{ .bits = try r.readInt(u64) },
        .present_modes = .{ .bits = try r.readInt(u64) },
        .usages = try decodeTextureUsage(r),
        .max_extent = .{
            .width = try r.readInt(u32),
            .height = try r.readInt(u32),
        },
        .max_frames_in_flight = try r.readInt(u32),
    };
    caps.raster = .{
        .supported = try r.readBool(),
        .artifact_formats = .{ .bits = try r.readInt(u64) },
        .target_formats = .{ .bits = try r.readInt(u64) },
        .depth_formats = .{ .bits = try r.readInt(u64) },
        .blend_modes = .{ .bits = try r.readInt(u64) },
        .topologies = .{ .bits = try r.readInt(u64) },
        .vertex_formats = .{ .bits = try r.readInt(u64) },
        .binding_kinds = .{ .bits = try r.readInt(u64) },
        .index_formats = .{ .bits = try r.readInt(u64) },
        .max_vertex_buffers = try r.readInt(u32),
        .max_vertex_attributes = try r.readInt(u32),
        .max_bindings = try r.readInt(u32),
        .instancing = try r.readBool(),
        .max_push_constant_bytes = try r.readInt(u32),
        .depth_bias = try r.readBool(),
        .depth_bias_clamp = try r.readBool(),
        .max_anisotropy = try r.readInt(u8),
        .mip_lod_bias = try r.readBool(),
    };
    caps.cuda_sm = if (try r.readOptU32()) |sm|
        std.math.cast(u8, sm) orelse return error.MalformedPayload
    else
        null;
    caps.metal_family = if (try r.readOptU32()) |raw| blk: {
        const tag = std.math.cast(u8, raw) orelse return error.MalformedPayload;
        break :blk std.enums.fromInt(gpu_abi.MetalGpuFamily, tag) orelse return error.MalformedPayload;
    } else null;
    return caps;
}

pub fn encodeInterface(w: *ShmWriter, iface: gpu_abi.Interface) CodecError!void {
    try w.writeInt(u16, iface.features.toBits());
    try w.writeBool(iface.subgroup.supported);
    try w.writeInt(u32, iface.subgroup.size_min);
    try w.writeInt(u32, iface.subgroup.size_max);
    try w.writeBool(iface.subgroup.shuffle);
    try w.writeBool(iface.subgroup.ballot);
    try w.writeBool(iface.subgroup.vote);
    try w.writeBool(iface.subgroup.arithmetic);
    try w.writeBool(iface.subgroup.scan);
    try w.writeInt(u8, iface.push_constants.count);
    try w.writeInt(u8, iface.push_constants.byte_size);
    try w.writeRaw(&iface.push_constants.offsets);
    try w.writeRaw(&iface.push_constants.sizes);
}

pub fn decodeInterface(r: *ShmReader) CodecError!gpu_abi.Interface {
    var iface = gpu_abi.Interface{
        .features = gpu_abi.Features.fromBits(try r.readInt(u16)),
        .subgroup = .{
            .supported = try r.readBool(),
            .size_min = try r.readInt(u32),
            .size_max = try r.readInt(u32),
            .shuffle = try r.readBool(),
            .ballot = try r.readBool(),
            .vote = try r.readBool(),
            .arithmetic = try r.readBool(),
            .scan = try r.readBool(),
        },
        .push_constants = .{
            .count = try r.readInt(u8),
            .byte_size = try r.readInt(u8),
        },
    };
    @memcpy(&iface.push_constants.offsets, try r.readRaw(iface.push_constants.offsets.len));
    @memcpy(&iface.push_constants.sizes, try r.readRaw(iface.push_constants.sizes.len));
    return iface;
}

pub fn encodeTextureUsage(w: *ShmWriter, usage: contract.TextureUsage) CodecError!void {
    var bits: u8 = 0;
    if (usage.copy_src) bits |= 1 << 0;
    if (usage.copy_dst) bits |= 1 << 1;
    if (usage.sampled) bits |= 1 << 2;
    if (usage.storage) bits |= 1 << 3;
    if (usage.color_attachment) bits |= 1 << 4;
    if (usage.depth_attachment) bits |= 1 << 5;
    if (usage.present) bits |= 1 << 6;
    try w.writeInt(u8, bits);
}

pub fn decodeTextureUsage(r: *ShmReader) CodecError!contract.TextureUsage {
    const bits = try r.readInt(u8);
    return .{
        .copy_src = bits & (1 << 0) != 0,
        .copy_dst = bits & (1 << 1) != 0,
        .sampled = bits & (1 << 2) != 0,
        .storage = bits & (1 << 3) != 0,
        .color_attachment = bits & (1 << 4) != 0,
        .depth_attachment = bits & (1 << 5) != 0,
        .present = bits & (1 << 6) != 0,
    };
}

pub fn encodeTextureExtent(w: *ShmWriter, extent: contract.TextureExtent) CodecError!void {
    try w.writeInt(u32, extent.width);
    try w.writeInt(u32, extent.height);
    try w.writeInt(u32, extent.depth);
}

pub fn decodeTextureExtent(r: *ShmReader) CodecError!contract.TextureExtent {
    return .{
        .width = try r.readInt(u32),
        .height = try r.readInt(u32),
        .depth = try r.readInt(u32),
    };
}

pub fn encodeBufferHandle(w: *ShmWriter, handle: contract.BufferHandle) CodecError!void {
    try w.writeInt(u64, handle.id);
    try w.writeInt(u8, @backingInt(handle.backend));
    try w.writeInt(u64, handle.byte_size);
    try w.writeInt(u8, @backingInt(handle.ownership));
}

pub fn decodeBufferHandle(r: *ShmReader) CodecError!contract.BufferHandle {
    const id = try r.readInt(u64);
    const kind = try r.readEnum(contract.BackendKind);
    const byte_size = std.math.cast(usize, try r.readInt(u64)) orelse return error.MalformedPayload;
    const ownership = try r.readEnum(contract.BufferOwnership);
    return .{
        .id = id,
        .backend = kind,
        .byte_size = byte_size,
        .ownership = ownership,
    };
}

pub fn encodeTextureHandle(w: *ShmWriter, handle: contract.TextureHandle) CodecError!void {
    try w.writeInt(u64, handle.id);
    try w.writeInt(u8, @backingInt(handle.backend));
    try encodeTextureExtent(w, handle.extent);
    try w.writeInt(u8, @backingInt(handle.format));
    try encodeTextureUsage(w, handle.usage);
    try w.writeInt(u32, handle.sample_count);
    try w.writeInt(u8, @backingInt(handle.ownership));
    try w.writeInt(u32, handle.mip_levels);
}

pub fn decodeTextureHandle(r: *ShmReader) CodecError!contract.TextureHandle {
    return .{
        .id = try r.readInt(u64),
        .backend = try r.readEnum(contract.BackendKind),
        .extent = try decodeTextureExtent(r),
        .format = try r.readEnum(contract.TextureFormat),
        .usage = try decodeTextureUsage(r),
        .sample_count = try r.readInt(u32),
        .ownership = try r.readEnum(contract.TextureOwnership),
        .mip_levels = try r.readInt(u32),
    };
}

pub fn encodeTextureView(w: *ShmWriter, view: contract.TextureView) CodecError!void {
    try encodeTextureHandle(w, view.texture);
    try w.writeInt(u8, @backingInt(view.format));
    try w.writeInt(u32, view.base_mip_level);
    try w.writeInt(u32, view.mip_level_count);
    try w.writeInt(u32, view.base_array_layer);
    try w.writeInt(u32, view.array_layer_count);
}

pub fn decodeTextureView(r: *ShmReader) CodecError!contract.TextureView {
    return .{
        .texture = try decodeTextureHandle(r),
        .format = try r.readEnum(contract.TextureFormat),
        .base_mip_level = try r.readInt(u32),
        .mip_level_count = try r.readInt(u32),
        .base_array_layer = try r.readInt(u32),
        .array_layer_count = try r.readInt(u32),
    };
}

pub fn encodeSurfaceHandle(w: *ShmWriter, handle: contract.SurfaceHandle) CodecError!void {
    try w.writeInt(u64, handle.id);
    try w.writeInt(u8, @backingInt(handle.backend));
    try w.writeInt(u8, @backingInt(handle.platform));
    try w.writeInt(u32, handle.extent.width);
    try w.writeInt(u32, handle.extent.height);
    try w.writeInt(u8, @backingInt(handle.format));
    try w.writeInt(u8, @backingInt(handle.color_space));
    try w.writeInt(u8, @backingInt(handle.present_mode));
    try w.writeInt(u64, handle.generation);
}

pub fn decodeSurfaceHandle(r: *ShmReader) CodecError!contract.SurfaceHandle {
    return .{
        .id = try r.readInt(u64),
        .backend = try r.readEnum(contract.BackendKind),
        .platform = try r.readEnum(contract.SurfacePlatformKind),
        .extent = .{
            .width = try r.readInt(u32),
            .height = try r.readInt(u32),
        },
        .format = try r.readEnum(contract.TextureFormat),
        .color_space = try r.readEnum(contract.ColorSpace),
        .present_mode = try r.readEnum(contract.PresentMode),
        .generation = try r.readInt(u64),
    };
}

pub fn encodeSurfaceFrame(w: *ShmWriter, frame: contract.SurfaceFrame) CodecError!void {
    try w.writeInt(u64, frame.id);
    try w.writeInt(u8, @backingInt(frame.backend));
    try encodeSurfaceHandle(w, frame.surface);
    try encodeTextureHandle(w, frame.texture);
    try encodeTextureView(w, frame.view);
    try w.writeInt(u32, frame.index);
    try w.writeInt(u64, frame.generation);
    try w.writeInt(u64, frame.token);
}

pub fn decodeSurfaceFrame(r: *ShmReader) CodecError!contract.SurfaceFrame {
    return .{
        .id = try r.readInt(u64),
        .backend = try r.readEnum(contract.BackendKind),
        .surface = try decodeSurfaceHandle(r),
        .texture = try decodeTextureHandle(r),
        .view = try decodeTextureView(r),
        .index = try r.readInt(u32),
        .generation = try r.readInt(u64),
        .token = try r.readInt(u64),
    };
}

pub fn encodeRenderDepthState(w: *ShmWriter, depth: ?contract.RenderDepthState) CodecError!void {
    try w.writeBool(depth != null);
    if (depth) |d| {
        try w.writeInt(u8, @backingInt(d.format));
        try w.writeInt(u8, @backingInt(d.compare));
        try w.writeBool(d.write);
        try w.writeFloat(f32, d.bias.constant);
        try w.writeFloat(f32, d.bias.slope);
        try w.writeFloat(f32, d.bias.clamp);
    }
}

pub fn decodeRenderDepthState(r: *ShmReader) CodecError!?contract.RenderDepthState {
    if (!(try r.readBool())) return null;
    return .{
        .format = try r.readEnum(contract.TextureFormat),
        .compare = try r.readEnum(contract.RenderCompare),
        .write = try r.readBool(),
        .bias = .{
            .constant = try r.readFloat(f32),
            .slope = try r.readFloat(f32),
            .clamp = try r.readFloat(f32),
        },
    };
}

pub fn encodeLoadedRenderArtifact(w: *ShmWriter, loaded: contract.LoadedRenderArtifact) CodecError!void {
    try w.writeInt(u64, loaded.id);
    try w.writeInt(u8, @backingInt(loaded.backend));
    try w.writeInt(u8, @backingInt(loaded.format));
    try w.writeInt(u8, @backingInt(loaded.target_format));
    try encodeRenderDepthState(w, loaded.depth);
    try w.writeInt(u32, loaded.vertex_buffer_count);
    try w.writeInt(u32, loaded.binding_count);
    try w.writeInt(u32, loaded.push_constant_bytes);
}

pub fn decodeLoadedRenderArtifact(r: *ShmReader) CodecError!contract.LoadedRenderArtifact {
    return .{
        .id = try r.readInt(u64),
        .backend = try r.readEnum(contract.BackendKind),
        .format = try r.readEnum(contract.RenderArtifactFormat),
        .target_format = try r.readEnum(contract.TextureFormat),
        .depth = try decodeRenderDepthState(r),
        .vertex_buffer_count = try r.readInt(u32),
        .binding_count = try r.readInt(u32),
        .push_constant_bytes = try r.readInt(u32),
    };
}

pub fn encodeScalarArgument(w: *ShmWriter, scalar: gpu_abi.ScalarArgument) CodecError!void {
    switch (scalar) {
        .i32 => |v| {
            try w.writeInt(u8, 0);
            try w.writeInt(i32, v);
        },
        .u32 => |v| {
            try w.writeInt(u8, 1);
            try w.writeInt(u32, v);
        },
        .i64 => |v| {
            try w.writeInt(u8, 2);
            try w.writeInt(i64, v);
        },
        .u64 => |v| {
            try w.writeInt(u8, 3);
            try w.writeInt(u64, v);
        },
        .f32 => |v| {
            try w.writeInt(u8, 4);
            try w.writeFloat(f32, v);
        },
        .f64 => |v| {
            try w.writeInt(u8, 5);
            try w.writeFloat(f64, v);
        },
    }
}

pub fn decodeScalarArgument(r: *ShmReader) CodecError!gpu_abi.ScalarArgument {
    return switch (try r.readInt(u8)) {
        0 => .{ .i32 = try r.readInt(i32) },
        1 => .{ .u32 = try r.readInt(u32) },
        2 => .{ .i64 = try r.readInt(i64) },
        3 => .{ .u64 = try r.readInt(u64) },
        4 => .{ .f32 = try r.readFloat(f32) },
        5 => .{ .f64 = try r.readFloat(f64) },
        else => error.MalformedPayload,
    };
}

pub fn encodeGeometry(w: *ShmWriter, geom: gpu_abi.LaunchGeometry) CodecError!void {
    for (geom.grid) |v| try w.writeInt(u32, v);
    for (geom.threadgroup) |v| try w.writeInt(u32, v);
    try w.writeInt(u32, geom.dynamic_shared_memory_bytes);
}

pub fn decodeGeometry(r: *ShmReader) CodecError!gpu_abi.LaunchGeometry {
    return .{
        .grid = .{ try r.readInt(u32), try r.readInt(u32), try r.readInt(u32) },
        .threadgroup = .{ try r.readInt(u32), try r.readInt(u32), try r.readInt(u32) },
        .dynamic_shared_memory_bytes = try r.readInt(u32),
    };
}

pub fn encodeLaunchBody(w: *ShmWriter, request: contract.LaunchRequest) CodecError!void {
    try w.writeInt(u8, @backingInt(request.artifact.backend));
    try w.writeInt(u8, @backingInt(request.artifact.format));
    try w.writeBool(request.loaded_artifact != null);
    if (request.loaded_artifact) |loaded| {
        try w.writeInt(u64, loaded.id);
        try w.writeInt(u8, @backingInt(loaded.backend));
        try w.writeInt(u8, @backingInt(loaded.format));
    }
    try w.writeInt(u32, @intCast(request.buffers.len));
    for (request.buffers) |binding| {
        try encodeBufferHandle(w, binding.handle);
        try w.writeInt(u8, @backingInt(binding.access));
        try w.writeInt(u8, @backingInt(binding.ownership));
        try w.writeInt(u64, binding.byte_size);
    }
    try w.writeInt(u32, @intCast(request.scalar_arguments.len));
    for (request.scalar_arguments) |scalar| try encodeScalarArgument(w, scalar);
    try w.writeBool(request.argument_order != null);
    if (request.argument_order) |order| {
        try w.writeInt(u32, @intCast(order.len));
        for (order) |entry| {
            try w.writeInt(u32, entry.argument_index);
            switch (entry.bank) {
                .buffer => |idx| {
                    try w.writeInt(u8, 0);
                    try w.writeInt(u32, idx);
                },
                .scalar => |idx| {
                    try w.writeInt(u8, 1);
                    try w.writeInt(u32, idx);
                },
            }
        }
    }
    try encodeGeometry(w, request.geometry);
    try w.writeBool(request.stream != null);
    if (request.stream) |stream| {
        try w.writeInt(u64, stream.id);
        try w.writeInt(u8, @backingInt(stream.backend));
    }
    try w.writeInt(u32, @intCast(request.wait_events.len));
    for (request.wait_events) |ev| {
        try w.writeInt(u64, ev.id);
        try w.writeInt(u8, @backingInt(ev.backend));
    }
    try w.writeBool(request.signal_event != null);
    if (request.signal_event) |ev| {
        try w.writeInt(u64, ev.id);
        try w.writeInt(u8, @backingInt(ev.backend));
    }
}

pub const DecodedLaunch = struct {
    artifact_backend: contract.BackendKind,
    artifact_format: gpu_abi.ArtifactFormat,
    loaded_artifact: ?contract.LoadedArtifact,
    buffers: []contract.BufferBinding,
    scalars: []gpu_abi.ScalarArgument,
    argument_order: ?[]gpu_core.PhysicalArgument,
    geometry: gpu_abi.LaunchGeometry,
    stream: ?contract.StreamHandle,
    wait_events: []contract.EventHandle,
    signal_event: ?contract.EventHandle,
};

pub fn decodeLaunchBody(r: *ShmReader, arena: std.mem.Allocator) (CodecError || error{OutOfMemory})!DecodedLaunch {
    const artifact_backend = try r.readEnum(contract.BackendKind);
    const artifact_format = try r.readEnum(gpu_abi.ArtifactFormat);
    const loaded_artifact: ?contract.LoadedArtifact = if (try r.readBool()) .{
        .id = try r.readInt(u64),
        .backend = try r.readEnum(contract.BackendKind),
        .format = try r.readEnum(gpu_abi.ArtifactFormat),
    } else null;

    const buf_count = try r.readInt(u32);
    const buffers = try arena.alloc(contract.BufferBinding, buf_count);
    for (buffers) |*b| {
        b.* = .{
            .handle = try decodeBufferHandle(r),
            .access = try r.readEnum(contract.BufferAccess),
            .ownership = try r.readEnum(contract.BufferOwnership),
            .byte_size = std.math.cast(usize, try r.readInt(u64)) orelse return error.MalformedPayload,
        };
    }

    const scalar_count = try r.readInt(u32);
    const scalars = try arena.alloc(gpu_abi.ScalarArgument, scalar_count);
    for (scalars) |*s| s.* = try decodeScalarArgument(r);

    const argument_order: ?[]gpu_core.PhysicalArgument = if (try r.readBool()) blk: {
        const order_count = try r.readInt(u32);
        const order = try arena.alloc(gpu_core.PhysicalArgument, order_count);
        for (order) |*entry| {
            const arg_idx = try r.readInt(u32);
            const bank_tag = try r.readInt(u8);
            const bank_idx = try r.readInt(u32);
            entry.* = .{
                .argument_index = arg_idx,
                .bank = switch (bank_tag) {
                    0 => .{ .buffer = bank_idx },
                    1 => .{ .scalar = bank_idx },
                    else => return error.MalformedPayload,
                },
            };
        }
        break :blk order;
    } else null;

    const geometry = try decodeGeometry(r);
    const stream: ?contract.StreamHandle = if (try r.readBool()) .{
        .id = try r.readInt(u64),
        .backend = try r.readEnum(contract.BackendKind),
    } else null;
    const wait_count = try r.readInt(u32);
    const wait_events = try arena.alloc(contract.EventHandle, wait_count);
    for (wait_events) |*ev| {
        ev.* = .{
            .id = try r.readInt(u64),
            .backend = try r.readEnum(contract.BackendKind),
        };
    }
    const signal_event: ?contract.EventHandle = if (try r.readBool()) .{
        .id = try r.readInt(u64),
        .backend = try r.readEnum(contract.BackendKind),
    } else null;

    return .{
        .artifact_backend = artifact_backend,
        .artifact_format = artifact_format,
        .loaded_artifact = loaded_artifact,
        .buffers = buffers,
        .scalars = scalars,
        .argument_order = argument_order,
        .geometry = geometry,
        .stream = stream,
        .wait_events = wait_events,
        .signal_event = signal_event,
    };
}

pub fn encodeRenderPass(w: *ShmWriter, pass: contract.RenderPass) CodecError!void {
    try encodeTextureView(w, pass.color.view);
    switch (pass.color.load) {
        .load => try w.writeInt(u8, 0),
        .clear => |c| {
            try w.writeInt(u8, 1);
            try w.writeFloat(f32, c.r);
            try w.writeFloat(f32, c.g);
            try w.writeFloat(f32, c.b);
            try w.writeFloat(f32, c.a);
        },
    }
    try w.writeBool(pass.depth != null);
    if (pass.depth) |depth| {
        try encodeTextureView(w, depth.view);
        switch (depth.load) {
            .load => try w.writeInt(u8, 0),
            .clear => |v| {
                try w.writeInt(u8, 1);
                try w.writeFloat(f32, v);
            },
        }
    }
    try w.writeFloat(f32, pass.viewport.x);
    try w.writeFloat(f32, pass.viewport.y);
    try w.writeFloat(f32, pass.viewport.width);
    try w.writeFloat(f32, pass.viewport.height);
    try w.writeFloat(f32, pass.viewport.min_depth);
    try w.writeFloat(f32, pass.viewport.max_depth);

    try w.writeInt(u32, pass.scissor.x);
    try w.writeInt(u32, pass.scissor.y);
    try w.writeInt(u32, pass.scissor.width);
    try w.writeInt(u32, pass.scissor.height);

    try w.writeInt(u32, @intCast(pass.draws.len));
    for (pass.draws) |draw| {
        try encodeLoadedRenderArtifact(w, draw.pipeline);
        try w.writeBool(draw.bindings != null);
        if (draw.bindings) |b| {
            try w.writeInt(u64, b.id);
            try w.writeInt(u8, @backingInt(b.backend));
            try w.writeInt(u64, b.pipeline);
        }
        try w.writeInt(u32, @intCast(draw.vertex_buffers.len));
        for (draw.vertex_buffers) |vb| {
            try encodeBufferHandle(w, vb.buffer);
            try w.writeInt(u64, vb.offset);
        }
        try w.writeBool(draw.index_buffer != null);
        if (draw.index_buffer) |ib| {
            try encodeBufferHandle(w, ib.buffer);
            try w.writeInt(u64, ib.offset);
        }
        try w.writeInt(u32, draw.range.first_vertex);
        try w.writeInt(u32, draw.range.vertex_count);
        try w.writeInt(u32, draw.range.first_index);
        try w.writeInt(u32, draw.range.index_count);
        try w.writeInt(i32, draw.range.base_vertex);
        try w.writeInt(u32, draw.range.first_instance);
        try w.writeInt(u32, draw.range.instance_count);
        try w.writeInt(u8, @backingInt(draw.range.index_format));
        try w.writeBytes(draw.push_constants);
    }
}

pub fn decodeRenderPass(r: *ShmReader, arena: std.mem.Allocator) (CodecError || error{OutOfMemory})!contract.RenderPass {
    const color_view = try decodeTextureView(r);
    const color_load: contract.RenderColorLoad = switch (try r.readInt(u8)) {
        0 => .load,
        1 => .{ .clear = .{
            .r = try r.readFloat(f32),
            .g = try r.readFloat(f32),
            .b = try r.readFloat(f32),
            .a = try r.readFloat(f32),
        } },
        else => return error.MalformedPayload,
    };
    const depth: ?contract.RenderDepthAttachment = if (try r.readBool()) .{
        .view = try decodeTextureView(r),
        .load = switch (try r.readInt(u8)) {
            0 => .load,
            1 => .{ .clear = try r.readFloat(f32) },
            else => return error.MalformedPayload,
        },
    } else null;
    const viewport = contract.RenderViewport{
        .x = try r.readFloat(f32),
        .y = try r.readFloat(f32),
        .width = try r.readFloat(f32),
        .height = try r.readFloat(f32),
        .min_depth = try r.readFloat(f32),
        .max_depth = try r.readFloat(f32),
    };
    const scissor = contract.RenderScissor{
        .x = try r.readInt(u32),
        .y = try r.readInt(u32),
        .width = try r.readInt(u32),
        .height = try r.readInt(u32),
    };
    const draw_count = try r.readInt(u32);
    const draws = try arena.alloc(contract.RenderDraw, draw_count);
    for (draws) |*draw| {
        const pipeline = try decodeLoadedRenderArtifact(r);
        const bindings: ?contract.RenderBindings = if (try r.readBool()) .{
            .id = try r.readInt(u64),
            .backend = try r.readEnum(contract.BackendKind),
            .pipeline = try r.readInt(u64),
        } else null;
        const vb_count = try r.readInt(u32);
        const vbs = try arena.alloc(contract.RenderBufferRange, vb_count);
        for (vbs) |*vb| {
            vb.* = .{
                .buffer = try decodeBufferHandle(r),
                .offset = try r.readInt(u64),
            };
        }
        const index_buffer: ?contract.RenderBufferRange = if (try r.readBool()) .{
            .buffer = try decodeBufferHandle(r),
            .offset = try r.readInt(u64),
        } else null;
        const range = contract.RenderDrawRange{
            .first_vertex = try r.readInt(u32),
            .vertex_count = try r.readInt(u32),
            .first_index = try r.readInt(u32),
            .index_count = try r.readInt(u32),
            .base_vertex = try r.readInt(i32),
            .first_instance = try r.readInt(u32),
            .instance_count = try r.readInt(u32),
            .index_format = try r.readEnum(contract.RenderIndexFormat),
        };
        const push_constants = try r.readBytes();
        draw.* = .{
            .pipeline = pipeline,
            .bindings = bindings,
            .vertex_buffers = vbs,
            .index_buffer = index_buffer,
            .range = range,
            .push_constants = push_constants,
        };
    }
    return .{
        .color = .{ .view = color_view, .load = color_load },
        .depth = depth,
        .viewport = viewport,
        .scissor = scissor,
        .draws = draws,
    };
}

pub fn renderPassByteBound(pass: contract.RenderPass) usize {
    var total: usize = 512;
    for (pass.draws) |draw| {
        total += 256 + draw.vertex_buffers.len * 48 + draw.push_constants.len;
    }
    return total;
}

pub fn encodeDmabufFrame(w: *ShmWriter, frame: vulkan_mod.DmabufFrame) CodecError!void {
    try w.writeInt(u32, frame.index);
    try encodeTextureHandle(w, frame.texture);
    try w.writeInt(u64, frame.acquire_point);
    try w.writeInt(u64, frame.release_point);
}

pub fn decodeDmabufFrame(r: *ShmReader) CodecError!vulkan_mod.DmabufFrame {
    return .{
        .index = try r.readInt(u32),
        .texture = try decodeTextureHandle(r),
        .acquire_point = try r.readInt(u64),
        .release_point = try r.readInt(u64),
    };
}

pub fn encodeDmabufDesc(w: *ShmWriter, dmabuf: dmabuf_mod.Dmabuf) CodecError!void {
    try w.writeInt(u64, dmabuf.modifier);
    try w.writeInt(u32, dmabuf.plane_count);
    for (dmabuf.planes) |plane| {
        try w.writeInt(u32, plane.offset);
        try w.writeInt(u32, plane.stride);
    }
}

pub fn decodeDmabufDesc(r: *ShmReader, fd: i32) CodecError!dmabuf_mod.Dmabuf {
    const modifier = try r.readInt(u64);
    const plane_count = try r.readInt(u32);
    var planes: [dmabuf_mod.max_planes]dmabuf_mod.Plane = undefined;
    for (&planes) |*plane| {
        plane.* = .{
            .offset = try r.readInt(u32),
            .stride = try r.readInt(u32),
        };
    }
    return .{
        .fd = fd,
        .modifier = modifier,
        .planes = planes,
        .plane_count = plane_count,
    };
}

pub fn encodePlacement(w: *ShmWriter, placement: vulkan_mod.Placement) CodecError!void {
    try w.writeInt(u32, placement.queue_family);
    try w.writeBool(placement.graphics);
    try w.writeInt(u64, placement.buffer_image_granularity);
    try w.writeInt(u32, placement.image_memory.type_index);
    try w.writeInt(u32, placement.image_memory.property_flags);
    try w.writeInt(u64, placement.image_memory.heap_bytes);
    try w.writeInt(u32, placement.buffer_memory.type_index);
    try w.writeInt(u32, placement.buffer_memory.property_flags);
    try w.writeInt(u64, placement.buffer_memory.heap_bytes);
}

pub fn decodePlacement(r: *ShmReader) CodecError!vulkan_mod.Placement {
    return .{
        .queue_family = try r.readInt(u32),
        .graphics = try r.readBool(),
        .buffer_image_granularity = try r.readInt(u64),
        .image_memory = .{
            .type_index = try r.readInt(u32),
            .property_flags = try r.readInt(u32),
            .heap_bytes = try r.readInt(u64),
        },
        .buffer_memory = .{
            .type_index = try r.readInt(u32),
            .property_flags = try r.readInt(u32),
            .heap_bytes = try r.readInt(u64),
        },
    };
}

pub fn encodeBodyResources(w: *ShmWriter, res: gpu_core.body.Resources) CodecError!void {
    try w.writeBytes(res.profile.name);
    try w.writeInt(u8, @backingInt(res.profile.target));
    try w.writeOptU32(res.profile.cuda_sm);
    try w.writeOptU32(res.profile.driver_version);
    try w.writeOptU32(res.registers_per_thread);
    try w.writeOptU64(res.local_bytes_per_thread);
    try w.writeOptU64(res.stack_bytes_per_thread);
    try w.writeOptU64(res.spill_load_bytes);
    try w.writeOptU64(res.spill_store_bytes);
    try w.writeOptU64(res.static_shared_bytes);
    try w.writeOptU64(res.max_dynamic_shared_bytes);
    try w.writeOptU64(res.constant_bytes);
    try w.writeOptU64(res.code_bytes);
    try w.writeOptU32(res.max_threads_per_block);
    try w.writeOptU32(res.threads_per_block);
    try w.writeOptU32(res.active_blocks_per_multiprocessor);
}

pub fn decodeBodyResources(r: *ShmReader, name_buf: *[256]u8) CodecError!gpu_core.body.Resources {
    const raw_name = try r.readBytes();
    const len = @min(raw_name.len, name_buf.len);
    @memcpy(name_buf[0..len], raw_name[0..len]);
    const target_tag = try r.readInt(u8);
    const target: @FieldType(gpu_core.body.Profile, "target") = switch (target_tag) {
        0 => .cpu,
        1 => .cuda,
        else => return error.MalformedPayload,
    };
    return .{
        .profile = .{
            .name = name_buf[0..len],
            .target = target,
            .cuda_sm = try r.readOptU32(),
            .driver_version = try r.readOptU32(),
        },
        .registers_per_thread = try r.readOptU32(),
        .local_bytes_per_thread = try r.readOptU64(),
        .stack_bytes_per_thread = try r.readOptU64(),
        .spill_load_bytes = try r.readOptU64(),
        .spill_store_bytes = try r.readOptU64(),
        .static_shared_bytes = try r.readOptU64(),
        .max_dynamic_shared_bytes = try r.readOptU64(),
        .constant_bytes = try r.readOptU64(),
        .code_bytes = try r.readOptU64(),
        .max_threads_per_block = try r.readOptU32(),
        .threads_per_block = try r.readOptU32(),
        .active_blocks_per_multiprocessor = try r.readOptU32(),
    };
}

pub fn encodeDeviceDescriptor(w: *ShmWriter, desc: gpu_abi.DeviceDescriptor) CodecError!void {
    try w.writeInt(u8, @backingInt(desc.backend_kind));
    try w.writeInt(u32, desc.ordinal);
    try w.writeInt(u8, @backingInt(desc.target_profile.backend_kind));
    try w.writeInt(u8, @backingInt(desc.target_profile.artifact_format));
    try w.writeInt(u8, @backingInt(desc.target_profile.math_tier));
    try w.writeInt(u64, desc.target_profile.dtype_bits);
    try w.writeInt(u64, desc.target_profile.feature_bits);
    try w.writeBool(desc.target_profile.subgroup.supported);
    try w.writeInt(u32, desc.target_profile.subgroup.size_min);
    try w.writeInt(u32, desc.target_profile.subgroup.size_max);
    try w.writeBool(desc.target_profile.subgroup.shuffle);
    try w.writeBool(desc.target_profile.subgroup.ballot);
    try w.writeBool(desc.target_profile.subgroup.vote);
    try w.writeBool(desc.target_profile.subgroup.arithmetic);
    try w.writeBool(desc.target_profile.subgroup.scan);
    try w.writeInt(u32, desc.target_profile.threadgroup.max_threads);
    for (desc.target_profile.threadgroup.max_blocks) |v| try w.writeInt(u32, v);
    for (desc.target_profile.threadgroup.max_threads_per_dim) |v| try w.writeInt(u32, v);
    for (desc.target_profile.threadgroup.max_grid_per_dim) |v| try w.writeInt(u32, v);
    try w.writeInt(u32, desc.target_profile.threadgroup.shared_memory_bytes);
    try w.writeInt(u8, desc.target_profile.cuda_sm);
    try w.writeInt(u8, @backingInt(desc.target_profile.metal_family));
    try w.writeInt(u8, @backingInt(desc.memory_kind));
    try w.writeInt(u64, desc.total_memory_bytes);
    try w.writeOptU64(desc.available_memory_bytes);
    try w.writeBool(desc.direct_submission);
    try w.writeBytes(desc.name());
}

pub fn decodeDeviceDescriptor(r: *ShmReader) CodecError!gpu_abi.DeviceDescriptor {
    const backend_kind = try r.readEnum(gpu_abi.BackendKind);
    const ordinal = try r.readInt(u32);
    const profile: gpu_abi.TargetProfile = .{
        .backend_kind = try r.readEnum(gpu_abi.BackendKind),
        .artifact_format = try r.readEnum(gpu_abi.ArtifactFormat),
        .math_tier = try r.readEnum(gpu_abi.MathTier),
        .dtype_bits = try r.readInt(u64),
        .feature_bits = try r.readInt(u64),
        .subgroup = .{
            .supported = try r.readBool(),
            .size_min = try r.readInt(u32),
            .size_max = try r.readInt(u32),
            .shuffle = try r.readBool(),
            .ballot = try r.readBool(),
            .vote = try r.readBool(),
            .arithmetic = try r.readBool(),
            .scan = try r.readBool(),
        },
        .threadgroup = .{
            .max_threads = try r.readInt(u32),
            .max_blocks = .{ try r.readInt(u32), try r.readInt(u32), try r.readInt(u32) },
            .max_threads_per_dim = .{ try r.readInt(u32), try r.readInt(u32), try r.readInt(u32) },
            .max_grid_per_dim = .{ try r.readInt(u32), try r.readInt(u32), try r.readInt(u32) },
            .shared_memory_bytes = try r.readInt(u32),
        },
        .cuda_sm = try r.readInt(u8),
        .metal_family = try r.readEnum(gpu_abi.MetalGpuFamily),
    };
    const memory_kind = try r.readEnum(gpu_abi.DeviceMemoryKind);
    const total_memory_bytes = try r.readInt(u64);
    const available_memory_bytes = try r.readOptU64();
    const direct_submission = try r.readBool();
    const raw_name = try r.readBytes();
    const desc: gpu_abi.DeviceDescriptor = .{
        .backend_kind = backend_kind,
        .ordinal = ordinal,
        .target_profile = profile,
        .memory_kind = memory_kind,
        .total_memory_bytes = total_memory_bytes,
        .available_memory_bytes = available_memory_bytes,
        .direct_submission = direct_submission,
        .device_name = gpu_abi.DeviceName.initSanitized(raw_name),
    };
    desc.validate() catch return error.MalformedPayload;
    return desc;
}
