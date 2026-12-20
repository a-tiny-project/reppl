const std = @import("std");
const gpu_abi = @import("gpu_abi");

const Allocator = std.mem.Allocator;
const ArtifactFormat = gpu_abi.ArtifactFormat;
const ArtifactFormatSet = gpu_abi.ArtifactFormatSet;
const DType = gpu_abi.DType;
const DTypeSet = gpu_abi.DTypeSet;
const FloatControlFacts = gpu_abi.FloatControlFacts;
const SubgroupFacts = gpu_abi.SubgroupFacts;
const ThreadgroupFacts = gpu_abi.ThreadgroupFacts;

pub const BackendError = gpu_abi.Error || error{
    Overflow,
    UnsupportedPreparedBackend,
    UnsupportedCapability,
    UnsupportedLane,
    ForeignState,
    StaleObject,
    WrongObjectKind,
    ClosedState,
    IdentityExhausted,
    CapacityExceeded,
    InvocationBusy,
    UnadmittedObject,
    SnapshotBusy,
    StaleSnapshot,
    StaleInvocation,
    RuntimePoisoned,
    ReleaseUnknown,
    ResultNotDelivered,
    ResultAlreadyDelivered,
    UnsupportedOperation,
    UnsupportedArtifactFormat,
    CapabilityMismatch,
    CompilationFailed,
    InvalidArtifact,
    ArtifactIdentityMismatch,
    InvalidBuffer,
    StorageBindingLimitUnavailable,
    StorageBindingSpanUnsupported,
    BufferSpanOutOfBounds,
    ViewAddressUnsupported,
    ReadBufferDestinationTooSmall,
    InvalidSurface,
    InvalidTexture,
    InvalidSurfaceFrame,
    InvalidRenderArtifact,
    SurfaceAlreadyAcquired,
    SurfaceFrameExpired,
    InvalidStream,
    InvalidEvent,
    LaunchArgumentMismatch,
    KernelArgumentLimitExceeded,
    ArtifactArchitectureMismatch,
    SequenceCapacityExceeded,
    RecordingCapacityExceeded,
    LaunchFailed,
    LoadedCodeCapacityExceeded,
    RenderArgumentMismatch,
    PushConstantRangeExceeded,
    RenderFailed,
    ResultMismatch,
    RuntimeUnavailable,
    DeviceLost,
    MissingPayloadDeinit,
    OutOfMemory,
};

pub const BackendKind = gpu_abi.BackendKind;

pub const DeviceFamily = enum(u8) {
    nvidia_cuda = 0,
    vulkan = 1,
    apple_metal = 2,
    external = 3,
    webgpu = 4,
    native_cpu = 5,
    webassembly = 6,
};

pub fn familyForBackendKind(kind: BackendKind) DeviceFamily {
    return switch (kind) {
        .cuda => .nvidia_cuda,
        .vulkan => .vulkan,
        .metal => .apple_metal,
        .external => .external,
        .webgpu => .webgpu,
        .cpu => .native_cpu,
        .wasm => .webassembly,
    };
}

pub const PayloadOwnership = enum {
    borrowed,
    owned,
};

pub const BufferOwnership = enum {
    host,
    backend,
    borrowed_external,
};

pub const BufferAccess = enum {
    read_only,
    write_only,
    read_write,
};

pub const TextureOwnership = enum {
    backend,
    acquired_surface,
    borrowed_external,
};

pub const TextureFormat = enum(u8) {
    rgba8_unorm = 0,
    bgra8_unorm = 1,
    rgba8_srgb = 2,
    bgra8_srgb = 3,
    depth32_float = 4,
    rgba16_float = 5,

    pub fn texelBytes(self: TextureFormat) u32 {
        return switch (self) {
            .rgba8_unorm, .bgra8_unorm, .rgba8_srgb, .bgra8_srgb, .depth32_float => 4,
            .rgba16_float => 8,
        };
    }

    pub fn isDepth(self: TextureFormat) bool {
        return self == .depth32_float;
    }
};

pub const ColorSpace = enum(u8) {
    srgb = 0,
    linear = 1,
};

pub const PresentMode = enum(u8) {
    fifo = 0,
    mailbox = 1,
    immediate = 2,
};

pub const SurfaceAlphaMode = enum(u8) {
    solid = 0,
    premultiplied = 1,
    postmultiplied = 2,
    inherit = 3,
};

pub const SurfacePlatformKind = enum(u8) {
    x11 = 0,
    cocoa = 1,
    webgpu_canvas = 2,
    headless = 3,
    external = 4,
};

pub const X11Surface = struct {
    display: usize,
    window: u64,
    visual_id: u32 = 0,
    depth: u8 = 0,
};

pub const CocoaSurface = struct {
    app: usize = 0,
    window: usize = 0,
    layer: usize,
};

pub const WebGpuCanvasSurface = struct {
    context: usize,
    canvas_id: u64 = 0,
};

pub const HeadlessSurface = struct {
    token: u64 = 0,
};

pub const ExternalSurface = struct {
    ptr: *anyopaque,
    type_id: []const u8,
};

pub const SurfacePlatform = union(SurfacePlatformKind) {
    x11: X11Surface,
    cocoa: CocoaSurface,
    webgpu_canvas: WebGpuCanvasSurface,
    headless: HeadlessSurface,
    external: ExternalSurface,

    pub fn kind(self: SurfacePlatform) SurfacePlatformKind {
        return switch (self) {
            .x11 => .x11,
            .cocoa => .cocoa,
            .webgpu_canvas => .webgpu_canvas,
            .headless => .headless,
            .external => .external,
        };
    }
};

pub const SurfaceExtent = struct {
    width: u32 = 0,
    height: u32 = 0,

    pub fn valid(self: SurfaceExtent) bool {
        return self.width != 0 and self.height != 0;
    }
};

pub const TextureExtent = struct {
    width: u32 = 0,
    height: u32 = 0,
    depth: u32 = 1,

    pub fn valid(self: TextureExtent) bool {
        return self.width != 0 and self.height != 0 and self.depth != 0;
    }

    pub fn mip(self: TextureExtent, level: u32) TextureExtent {
        std.debug.assert(self.valid());
        std.debug.assert(level < 32);
        const shift: u5 = @intCast(level);
        return .{
            .width = @max(1, self.width >> shift),
            .height = @max(1, self.height >> shift),
            .depth = @max(1, self.depth >> shift),
        };
    }

    pub fn mipLevels(self: TextureExtent) u32 {
        std.debug.assert(self.valid());
        const largest = @max(self.width, self.height, self.depth);
        return 32 - @clz(largest);
    }
};

pub const TextureUsage = struct {
    copy_src: bool = false,
    copy_dst: bool = false,
    sampled: bool = false,
    storage: bool = false,
    color_attachment: bool = false,
    depth_attachment: bool = false,
    present: bool = false,

    pub fn any(self: TextureUsage) bool {
        return self.copy_src or self.copy_dst or self.sampled or self.storage or
            self.color_attachment or self.depth_attachment or self.present;
    }

    pub fn containsAll(self: TextureUsage, required: TextureUsage) bool {
        if (required.copy_src and !self.copy_src) return false;
        if (required.copy_dst and !self.copy_dst) return false;
        if (required.sampled and !self.sampled) return false;
        if (required.storage and !self.storage) return false;
        if (required.color_attachment and !self.color_attachment) return false;
        if (required.depth_attachment and !self.depth_attachment) return false;
        if (required.present and !self.present) return false;
        return true;
    }
};

pub const RenderArtifactFormat = enum(u8) {
    vulkan_spirv = 0,
    metal_msl = 1,
    metal_metallib = 2,
    webgpu_wgsl = 3,
    external = 4,
    cpu_object = 5,
};

pub const RenderBlendMode = enum(u8) {
    replace = 0,
    alpha_premultiplied = 1,
    alpha_straight = 2,
    additive = 3,
};

pub const RenderCullMode = enum(u8) {
    none = 0,
    back = 1,
    front = 2,
};

pub const RenderPrimitiveTopology = enum(u8) {
    triangle_list = 0,
    triangle_strip = 1,
    line_list = 2,
    line_strip = 3,
};

pub const RenderVertexStepMode = enum(u8) {
    vertex = 0,
    instance = 1,
};

pub const RenderVertexFormat = enum(u8) {
    float32 = 0,
    float32x2 = 1,
    float32x3 = 2,
    float32x4 = 3,
    uint32 = 4,
    uint32x2 = 5,
    uint32x4 = 6,
};

pub const RenderBindingKind = enum(u8) {
    uniform_buffer = 0,
    storage_buffer = 1,
    sampled_texture = 2,
    storage_texture = 3,
};

pub const RenderIndexFormat = enum(u8) {
    none = 0,
    u16 = 1,
    u32 = 2,
};

pub const RenderVertexAttribute = struct {
    location: u32,
    format: RenderVertexFormat,
    offset: u32,
};

pub const RenderVertexBufferLayout = struct {
    binding: u32,
    stride: u32,
    step_mode: RenderVertexStepMode = .vertex,
    attribute_start: u32,
    attribute_count: u32,
};

pub const RenderBindingDesc = struct {
    group: u32 = 0,
    binding: u32,
    kind: RenderBindingKind,
    access: BufferAccess = .read_only,
};

pub const RenderViewport = struct {
    x: f32 = 0,
    y: f32 = 0,
    width: f32,
    height: f32,
    min_depth: f32 = 0,
    max_depth: f32 = 1,

    pub fn valid(self: RenderViewport) bool {
        if (!std.math.isFinite(self.x) or !std.math.isFinite(self.y)) return false;
        if (!std.math.isFinite(self.width) or !std.math.isFinite(self.height)) return false;
        if (!std.math.isFinite(self.min_depth) or !std.math.isFinite(self.max_depth)) return false;
        if (self.width <= 0 or self.height <= 0) return false;
        if (self.min_depth < 0 or self.max_depth > 1 or self.min_depth > self.max_depth) return false;
        return true;
    }
};

pub const RenderScissor = struct {
    x: u32 = 0,
    y: u32 = 0,
    width: u32,
    height: u32,

    pub fn valid(self: RenderScissor) bool {
        return self.width != 0 and self.height != 0;
    }
};

pub const RenderDrawRange = struct {
    first_vertex: u32 = 0,
    vertex_count: u32 = 0,
    first_index: u32 = 0,
    index_count: u32 = 0,
    base_vertex: i32 = 0,
    first_instance: u32 = 0,
    instance_count: u32 = 1,
    index_format: RenderIndexFormat = .none,

    pub fn valid(self: RenderDrawRange) bool {
        if (self.instance_count == 0) return false;
        const indexed = self.index_count != 0 or self.index_format != .none;
        if (indexed) return self.index_count != 0 and self.index_format != .none and self.vertex_count == 0;
        return self.vertex_count != 0;
    }
};

pub const RenderCompare = enum(u8) {
    never = 0,
    less = 1,
    equal = 2,
    less_equal = 3,
    greater = 4,
    not_equal = 5,
    greater_equal = 6,
    always = 7,
};

pub const RenderDepthState = struct {
    format: TextureFormat = .depth32_float,
    compare: RenderCompare = .less,
    write: bool = true,
    bias: RenderDepthBias = .{},
};

pub const RenderDepthBias = struct {
    constant: f32 = 0,
    slope: f32 = 0,
    clamp: f32 = 0,

    pub fn valid(self: RenderDepthBias) bool {
        if (!std.math.isFinite(self.constant)) return false;
        if (!std.math.isFinite(self.slope)) return false;
        return std.math.isFinite(self.clamp);
    }

    pub fn enabled(self: RenderDepthBias) bool {
        return self.constant != 0 or self.slope != 0;
    }
};

pub const RenderFilter = enum(u8) {
    nearest = 0,
    linear = 1,
};

pub const RenderAddressMode = enum(u8) {
    clamp_to_edge = 0,
    repeat = 1,
};

pub const RenderMipFilter = enum(u8) {
    none = 0,
    nearest = 1,
    linear = 2,
};

pub const RenderSampler = struct {
    filter: RenderFilter = .nearest,
    address: RenderAddressMode = .clamp_to_edge,
    mip_filter: RenderMipFilter = .none,
    max_anisotropy: u8 = 1,
    lod_bias: f32 = 0,
};

pub const RenderSampledTexture = struct {
    texture: TextureHandle,
    sampler: RenderSampler = .{},
};

pub const RenderResource = union(RenderBindingKind) {
    uniform_buffer: BufferHandle,
    storage_buffer: BufferHandle,
    sampled_texture: RenderSampledTexture,
    storage_texture: TextureHandle,
};

pub const RenderBindingsRequest = struct {
    artifact: *const RenderArtifact,
    pipeline: LoadedRenderArtifact,
    resources: []const RenderResource,
};

pub const RenderBindings = struct {
    id: BackendObjectId,
    backend: BackendKind,
    pipeline: BackendObjectId,
};

pub const RenderColorLoad = union(enum) {
    load,
    clear: SurfaceClearColor,
};

pub const RenderDepthLoad = union(enum) {
    load,
    clear: f32,
};

pub const RenderColorAttachment = struct {
    view: TextureView,
    load: RenderColorLoad = .load,
};

pub const RenderDepthAttachment = struct {
    view: TextureView,
    load: RenderDepthLoad = .{ .clear = 1 },
};

pub const RenderBufferRange = struct {
    buffer: BufferHandle,
    offset: u64 = 0,
};

pub const RenderDraw = struct {
    pipeline: LoadedRenderArtifact,
    bindings: ?RenderBindings = null,
    vertex_buffers: []const RenderBufferRange = &.{},
    index_buffer: ?RenderBufferRange = null,
    range: RenderDrawRange,
    push_constants: []const u8 = &.{},
};

pub const RenderPass = struct {
    color: RenderColorAttachment,
    depth: ?RenderDepthAttachment = null,
    viewport: RenderViewport,
    scissor: RenderScissor,
    draws: []const RenderDraw,
    diagnostic_id: ?[]const u8 = null,
};

pub const RenderBundle = struct {
    id: BackendObjectId,
    backend: BackendKind,
    draw_count: u32,
};

pub const SyncScope = enum {
    default_stream,
    stream,
    event,
    device,
};

pub const BackendObjectId = u64;

pub const TextureFormatSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const TextureFormat) TextureFormatSet {
        var set: TextureFormatSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *TextureFormatSet, value: TextureFormat) void {
        self.bits |= bitForTextureFormat(value);
    }

    pub fn contains(self: TextureFormatSet, value: TextureFormat) bool {
        return (self.bits & bitForTextureFormat(value)) != 0;
    }
};

pub const PresentModeSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const PresentMode) PresentModeSet {
        var set: PresentModeSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *PresentModeSet, value: PresentMode) void {
        self.bits |= bitForPresentMode(value);
    }

    pub fn contains(self: PresentModeSet, value: PresentMode) bool {
        return (self.bits & bitForPresentMode(value)) != 0;
    }
};

pub const ColorSpaceSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const ColorSpace) ColorSpaceSet {
        var set: ColorSpaceSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *ColorSpaceSet, value: ColorSpace) void {
        self.bits |= bitForColorSpace(value);
    }

    pub fn contains(self: ColorSpaceSet, value: ColorSpace) bool {
        return (self.bits & bitForColorSpace(value)) != 0;
    }
};

pub const SurfacePlatformSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const SurfacePlatformKind) SurfacePlatformSet {
        var set: SurfacePlatformSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *SurfacePlatformSet, value: SurfacePlatformKind) void {
        self.bits |= bitForSurfacePlatformKind(value);
    }

    pub fn contains(self: SurfacePlatformSet, value: SurfacePlatformKind) bool {
        return (self.bits & bitForSurfacePlatformKind(value)) != 0;
    }
};

pub const RenderArtifactFormatSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const RenderArtifactFormat) RenderArtifactFormatSet {
        var set: RenderArtifactFormatSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *RenderArtifactFormatSet, value: RenderArtifactFormat) void {
        self.bits |= bitForRenderArtifactFormat(value);
    }

    pub fn contains(self: RenderArtifactFormatSet, value: RenderArtifactFormat) bool {
        return (self.bits & bitForRenderArtifactFormat(value)) != 0;
    }
};

pub const RenderBlendModeSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const RenderBlendMode) RenderBlendModeSet {
        var set: RenderBlendModeSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *RenderBlendModeSet, value: RenderBlendMode) void {
        self.bits |= bitForRenderBlendMode(value);
    }

    pub fn contains(self: RenderBlendModeSet, value: RenderBlendMode) bool {
        return (self.bits & bitForRenderBlendMode(value)) != 0;
    }
};

pub const RenderPrimitiveTopologySet = struct {
    bits: u64 = 0,

    pub fn init(values: []const RenderPrimitiveTopology) RenderPrimitiveTopologySet {
        var set: RenderPrimitiveTopologySet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *RenderPrimitiveTopologySet, value: RenderPrimitiveTopology) void {
        self.bits |= bitForRenderPrimitiveTopology(value);
    }

    pub fn contains(self: RenderPrimitiveTopologySet, value: RenderPrimitiveTopology) bool {
        return (self.bits & bitForRenderPrimitiveTopology(value)) != 0;
    }
};

pub const RenderVertexFormatSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const RenderVertexFormat) RenderVertexFormatSet {
        var set: RenderVertexFormatSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *RenderVertexFormatSet, value: RenderVertexFormat) void {
        self.bits |= bitForRenderVertexFormat(value);
    }

    pub fn contains(self: RenderVertexFormatSet, value: RenderVertexFormat) bool {
        return (self.bits & bitForRenderVertexFormat(value)) != 0;
    }
};

pub const RenderBindingKindSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const RenderBindingKind) RenderBindingKindSet {
        var set: RenderBindingKindSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *RenderBindingKindSet, value: RenderBindingKind) void {
        self.bits |= bitForRenderBindingKind(value);
    }

    pub fn contains(self: RenderBindingKindSet, value: RenderBindingKind) bool {
        return (self.bits & bitForRenderBindingKind(value)) != 0;
    }
};

pub const RenderIndexFormatSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const RenderIndexFormat) RenderIndexFormatSet {
        var set: RenderIndexFormatSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *RenderIndexFormatSet, value: RenderIndexFormat) void {
        self.bits |= bitForRenderIndexFormat(value);
    }

    pub fn contains(self: RenderIndexFormatSet, value: RenderIndexFormat) bool {
        return (self.bits & bitForRenderIndexFormat(value)) != 0;
    }
};

pub const DeviceIdentity = struct {
    backend: BackendKind,
    family: DeviceFamily,
    name: []const u8 = "unknown",
    vendor_id: ?u32 = null,
    device_id: ?u32 = null,
    driver_version: ?[]const u8 = null,
};

pub const MemoryLimits = struct {
    global_bytes: ?u64 = null,
    max_allocation_bytes: ?u64 = null,
    max_storage_binding_bytes: ?u64 = null,
    shared_memory_per_threadgroup_bytes: ?u32 = null,
    constant_memory_bytes: ?u64 = null,
    min_buffer_alignment: u32 = 1,
    unified_memory: bool = false,
    host_visible_device_memory: bool = false,
};

pub const LayoutFeatures = struct {
    row_major: bool = true,
    column_major: bool = false,
    compact_strides: bool = true,
    arbitrary_strides: bool = false,
    broadcast_strides: bool = false,
    tiled: bool = false,
    vectorized: bool = false,
    opaque_backend_layouts: bool = false,
};

pub const RuntimeRequirements = struct {
    driver_loaded: bool = false,
    device_context: bool = false,
    streams: bool = false,
    events: bool = false,
    stream_writes: bool = false,
    timeline_events: bool = false,
    host_pinned_memory: bool = false,
    external_allocator: bool = false,

    pub fn containsAll(self: RuntimeRequirements, required: RuntimeRequirements) bool {
        if (required.driver_loaded and !self.driver_loaded) return false;
        if (required.device_context and !self.device_context) return false;
        if (required.streams and !self.streams) return false;
        if (required.events and !self.events) return false;
        if (required.stream_writes and !self.stream_writes) return false;
        if (required.timeline_events and !self.timeline_events) return false;
        if (required.host_pinned_memory and !self.host_pinned_memory) return false;
        if (required.external_allocator and !self.external_allocator) return false;
        return true;
    }
};

pub const TextureCapabilities = struct {
    supported: bool = false,
    formats: TextureFormatSet = .{},
    usages: TextureUsage = .{},
    max_extent: TextureExtent = .{},
    max_sample_count: u32 = 1,
    max_mip_levels: u32 = 1,

    pub fn supportsFormat(self: TextureCapabilities, format: TextureFormat) bool {
        return self.formats.contains(format);
    }

    pub fn supportsUsage(self: TextureCapabilities, usage: TextureUsage) bool {
        return self.usages.containsAll(usage);
    }

    pub fn supportsExtent(self: TextureCapabilities, extent: TextureExtent) bool {
        if (!extent.valid()) return false;
        if (self.max_extent.width != 0 and extent.width > self.max_extent.width) return false;
        if (self.max_extent.height != 0 and extent.height > self.max_extent.height) return false;
        if (self.max_extent.depth != 0 and extent.depth > self.max_extent.depth) return false;
        return true;
    }
};

pub const SurfaceCapabilities = struct {
    supported: bool = false,
    platforms: SurfacePlatformSet = .{},
    formats: TextureFormatSet = .{},
    color_spaces: ColorSpaceSet = .{},
    present_modes: PresentModeSet = .{},
    usages: TextureUsage = .{},
    max_extent: SurfaceExtent = .{},
    max_frames_in_flight: u32 = 0,

    pub fn supportsPlatform(self: SurfaceCapabilities, platform: SurfacePlatform) bool {
        return self.platforms.contains(platform.kind());
    }

    pub fn supportsFormat(self: SurfaceCapabilities, format: TextureFormat) bool {
        return self.formats.contains(format);
    }

    pub fn supportsColorSpace(self: SurfaceCapabilities, color_space: ColorSpace) bool {
        return self.color_spaces.contains(color_space);
    }

    pub fn supportsPresentMode(self: SurfaceCapabilities, present_mode: PresentMode) bool {
        return self.present_modes.contains(present_mode);
    }

    pub fn supportsUsage(self: SurfaceCapabilities, usage: TextureUsage) bool {
        return self.usages.containsAll(usage);
    }

    pub fn supportsExtent(self: SurfaceCapabilities, extent: SurfaceExtent) bool {
        if (!extent.valid()) return false;
        if (self.max_extent.width != 0 and extent.width > self.max_extent.width) return false;
        if (self.max_extent.height != 0 and extent.height > self.max_extent.height) return false;
        return true;
    }
};

pub const RasterCapabilities = struct {
    supported: bool = false,
    artifact_formats: RenderArtifactFormatSet = .{},
    target_formats: TextureFormatSet = .{},
    depth_formats: TextureFormatSet = .{},
    blend_modes: RenderBlendModeSet = .{},
    topologies: RenderPrimitiveTopologySet = .{},
    vertex_formats: RenderVertexFormatSet = .{},
    binding_kinds: RenderBindingKindSet = .{},
    index_formats: RenderIndexFormatSet = .{},
    max_vertex_buffers: u32 = 0,
    max_vertex_attributes: u32 = 0,
    max_bindings: u32 = 0,
    instancing: bool = false,
    max_push_constant_bytes: u32 = 0,
    depth_bias: bool = false,
    depth_bias_clamp: bool = false,
    max_anisotropy: u8 = 1,
    mip_lod_bias: bool = false,

    pub fn validateSampler(self: RasterCapabilities, sampled: RenderSampledTexture) BackendError!void {
        if (!sampled.texture.usage.sampled) return error.InvalidTexture;
        const sampler = sampled.sampler;
        if (sampler.max_anisotropy == 0 or !std.math.isFinite(sampler.lod_bias)) return error.RenderArgumentMismatch;
        if (sampler.max_anisotropy > self.max_anisotropy) return error.CapabilityMismatch;
        if (sampler.lod_bias != 0 and !self.mip_lod_bias) return error.CapabilityMismatch;
    }

    pub fn supportsArtifactFormat(self: RasterCapabilities, format: RenderArtifactFormat) bool {
        return self.artifact_formats.contains(format);
    }

    pub fn supportsTargetFormat(self: RasterCapabilities, format: TextureFormat) bool {
        return self.target_formats.contains(format);
    }

    pub fn supportsDepthFormat(self: RasterCapabilities, format: TextureFormat) bool {
        return self.depth_formats.contains(format);
    }

    pub fn supportsBlendMode(self: RasterCapabilities, blend_mode: RenderBlendMode) bool {
        return self.blend_modes.contains(blend_mode);
    }

    pub fn supportsTopology(self: RasterCapabilities, topology: RenderPrimitiveTopology) bool {
        return self.topologies.contains(topology);
    }

    pub fn supportsVertexFormat(self: RasterCapabilities, format: RenderVertexFormat) bool {
        return self.vertex_formats.contains(format);
    }

    pub fn supportsBindingKind(self: RasterCapabilities, kind: RenderBindingKind) bool {
        return self.binding_kinds.contains(kind);
    }

    pub fn supportsIndexFormat(self: RasterCapabilities, format: RenderIndexFormat) bool {
        return self.index_formats.contains(format);
    }
};

pub const BackendCapabilities = struct {
    identity: DeviceIdentity,
    memory: MemoryLimits = .{},
    subgroup: SubgroupFacts = .{},
    float_controls: FloatControlFacts = .{},
    threadgroup: ThreadgroupFacts = .{},
    dtypes: DTypeSet = .{},
    layouts: LayoutFeatures = .{},
    runtime: RuntimeRequirements = .{},
    features: gpu_abi.Features = .{},
    artifact_formats: ArtifactFormatSet = .{},
    textures: TextureCapabilities = .{},
    surfaces: SurfaceCapabilities = .{},
    raster: RasterCapabilities = .{},
    cuda_sm: ?u8 = null,
    metal_family: ?gpu_abi.MetalGpuFamily = null,

    pub fn supportsDType(self: BackendCapabilities, value: DType) bool {
        return self.dtypes.contains(value);
    }

    pub fn supportsArtifactFormat(self: BackendCapabilities, format: ArtifactFormat) bool {
        return self.artifact_formats.contains(format);
    }

    pub fn supportsTextureFormat(self: BackendCapabilities, format: TextureFormat) bool {
        return self.textures.supportsFormat(format);
    }

    pub fn supportsSurfaceFormat(self: BackendCapabilities, format: TextureFormat) bool {
        return self.surfaces.supportsFormat(format);
    }

    pub fn supportsRenderArtifactFormat(self: BackendCapabilities, format: RenderArtifactFormat) bool {
        return self.raster.supportsArtifactFormat(format);
    }

    pub fn supportsFeatures(self: BackendCapabilities, required: gpu_abi.Features) bool {
        return self.features.containsAll(required);
    }

    pub fn supportsSubgroup(self: BackendCapabilities, required: gpu_abi.SubgroupRequirements) bool {
        return self.subgroup.satisfies(required);
    }

    pub fn supportsRuntime(self: BackendCapabilities, required: RuntimeRequirements) bool {
        return self.runtime.containsAll(required);
    }

    pub fn validateCompileRequest(self: BackendCapabilities, request: CompileRequest) BackendError!void {
        if (!self.supportsArtifactFormat(request.requested_format)) return error.UnsupportedArtifactFormat;
        if (!self.dtypes.containsAll(request.required_dtypes)) return error.CapabilityMismatch;
        if (!self.supportsFeatures(request.required_features)) return error.CapabilityMismatch;
        if (!self.supportsSubgroup(request.required_subgroup)) return error.CapabilityMismatch;
    }

    pub fn validateRuntimeRequirements(self: BackendCapabilities, required: RuntimeRequirements) BackendError!void {
        if (!self.supportsRuntime(required)) return error.CapabilityMismatch;
    }

    pub fn validateBufferAllocation(self: BackendCapabilities, request: BufferAllocation) BackendError!void {
        if (request.byte_size == 0) return error.InvalidBuffer;
        if (request.alignment == 0) return error.InvalidBuffer;
        if ((request.alignment & (request.alignment - 1)) != 0) return error.InvalidBuffer;
        if (request.alignment < self.memory.min_buffer_alignment) return error.CapabilityMismatch;

        const byte_size = std.math.cast(u64, request.byte_size) orelse return error.CapabilityMismatch;
        if (self.memory.max_allocation_bytes) |limit| {
            if (byte_size > limit) return error.CapabilityMismatch;
        }
        if (self.memory.global_bytes) |limit| {
            if (byte_size > limit) return error.CapabilityMismatch;
        }
        if (request.dtype) |dtype| {
            if (!self.supportsDType(dtype)) return error.CapabilityMismatch;
            if (request.element_count) |count| {
                const required_bytes = std.math.mul(u64, count, dtype.sizeOf()) catch return error.CapabilityMismatch;
                if (required_bytes > byte_size) return error.InvalidBuffer;
            }
        }
    }

    pub fn validateTextureAllocation(self: BackendCapabilities, request: TextureAllocation) BackendError!void {
        if (!request.extent.valid()) return error.InvalidTexture;
        if (!request.usage.any()) return error.InvalidTexture;
        if (request.sample_count == 0) return error.InvalidTexture;
        if (!self.textures.supported) return error.CapabilityMismatch;
        if (!self.textures.supportsFormat(request.format)) return error.CapabilityMismatch;
        if (!self.textures.supportsUsage(request.usage)) return error.CapabilityMismatch;
        if (!self.textures.supportsExtent(request.extent)) return error.CapabilityMismatch;
        if (request.sample_count > self.textures.max_sample_count) return error.CapabilityMismatch;
        if (request.mip_levels == 0 or request.mip_levels > request.extent.mipLevels()) return error.InvalidTexture;
        if (request.mip_levels > 1 and (request.sample_count > 1 or request.usage.color_attachment or
            request.usage.depth_attachment or request.usage.present)) return error.InvalidTexture;
        if (request.mip_levels > self.textures.max_mip_levels) return error.CapabilityMismatch;
    }

    pub fn validateSurfaceCreation(self: BackendCapabilities, request: SurfaceCreationRequest) BackendError!void {
        if (!request.extent.valid()) return error.InvalidSurface;
        if (!request.usage.any() or !request.usage.present) return error.InvalidSurface;
        if (request.max_frames_in_flight == 0) return error.InvalidSurface;
        if (!self.surfaces.supported) return error.CapabilityMismatch;
        if (!self.surfaces.supportsPlatform(request.platform)) return error.CapabilityMismatch;
        if (!self.surfaces.supportsFormat(request.format)) return error.CapabilityMismatch;
        if (!self.surfaces.supportsColorSpace(request.color_space)) return error.CapabilityMismatch;
        if (!self.surfaces.supportsPresentMode(request.present_mode)) return error.CapabilityMismatch;
        if (!self.surfaces.supportsUsage(request.usage)) return error.CapabilityMismatch;
        if (!self.surfaces.supportsExtent(request.extent)) return error.CapabilityMismatch;
        if (request.max_frames_in_flight > self.surfaces.max_frames_in_flight) return error.CapabilityMismatch;
    }

    pub fn validateRenderPipelineDesc(self: BackendCapabilities, desc: RenderPipelineDesc) BackendError!void {
        if (desc.vertex_entry_name.len == 0 or desc.fragment_entry_name.len == 0) return error.InvalidRenderArtifact;
        if (!self.raster.supported) return error.CapabilityMismatch;
        if (!self.raster.supportsArtifactFormat(desc.format)) return error.CapabilityMismatch;
        if (desc.target_format.isDepth()) return error.InvalidRenderArtifact;
        if (!self.raster.supportsTargetFormat(desc.target_format)) return error.CapabilityMismatch;
        if (desc.depth) |depth| {
            if (!depth.format.isDepth()) return error.InvalidRenderArtifact;
            if (!self.raster.supportsDepthFormat(depth.format)) return error.CapabilityMismatch;
            if (!depth.bias.valid()) return error.InvalidRenderArtifact;
            if (depth.bias.enabled() and !self.raster.depth_bias) return error.CapabilityMismatch;
            if (depth.bias.clamp != 0 and !self.raster.depth_bias_clamp) return error.CapabilityMismatch;
        }
        if (desc.push_constant_bytes % 4 != 0) return error.InvalidRenderArtifact;
        if (desc.push_constant_bytes > self.raster.max_push_constant_bytes) return error.CapabilityMismatch;
        if (desc.push_extent > desc.push_constant_bytes) return error.PushConstantRangeExceeded;
        if (!self.raster.supportsBlendMode(desc.blend_mode)) return error.CapabilityMismatch;
        if (!self.raster.supportsTopology(desc.topology)) return error.CapabilityMismatch;
        if (desc.vertex_layouts.len > self.raster.max_vertex_buffers) return error.CapabilityMismatch;
        if (desc.vertex_attributes.len > self.raster.max_vertex_attributes) return error.CapabilityMismatch;
        if (desc.bindings.len > self.raster.max_bindings) return error.CapabilityMismatch;

        for (desc.vertex_layouts) |layout| {
            if (layout.stride == 0) return error.InvalidRenderArtifact;
            if (layout.step_mode == .instance and !self.raster.instancing) return error.CapabilityMismatch;
            const start: usize = @intCast(layout.attribute_start);
            const count: usize = @intCast(layout.attribute_count);
            if (count == 0) return error.InvalidRenderArtifact;
            if (start > desc.vertex_attributes.len or count > desc.vertex_attributes.len - start) return error.InvalidRenderArtifact;
            for (desc.vertex_attributes[start..][0..count]) |attribute| {
                if (!self.raster.supportsVertexFormat(attribute.format)) return error.CapabilityMismatch;
                const size = renderVertexFormatByteSize(attribute.format);
                if (attribute.offset > layout.stride or size > layout.stride - attribute.offset) return error.InvalidRenderArtifact;
            }
        }

        for (desc.bindings) |binding| {
            if (!self.raster.supportsBindingKind(binding.kind)) return error.CapabilityMismatch;
        }
    }

    pub fn validateRenderPass(self: BackendCapabilities, pass: RenderPass) BackendError!void {
        if (!self.raster.supported) return error.CapabilityMismatch;
        if (!pass.viewport.valid()) return error.RenderArgumentMismatch;
        if (!pass.scissor.valid()) return error.RenderArgumentMismatch;
        const color = pass.color.view;
        if (color.texture.format != color.format) return error.InvalidTexture;
        if (!color.texture.usage.color_attachment) return error.InvalidTexture;
        if (!self.raster.supportsTargetFormat(color.format)) return error.CapabilityMismatch;
        switch (pass.color.load) {
            .load => {},
            .clear => |clear| if (!clear.valid()) return error.RenderArgumentMismatch,
        }
        const extent = color.texture.extent;
        if (!scissorWithin(pass.scissor, extent)) return error.RenderArgumentMismatch;
        if (pass.depth) |depth| {
            if (depth.view.texture.format != depth.view.format) return error.InvalidTexture;
            if (!depth.view.texture.usage.depth_attachment) return error.InvalidTexture;
            if (!self.raster.supportsDepthFormat(depth.view.format)) return error.CapabilityMismatch;
            if (!sameTextureExtent(depth.view.texture.extent, extent)) return error.RenderArgumentMismatch;
            switch (depth.load) {
                .load => {},
                .clear => |clear| if (!(clear >= 0 and clear <= 1)) return error.RenderArgumentMismatch,
            }
        }
        for (pass.draws) |draw| try self.validateRenderDraw(pass, draw);
    }

    fn validateRenderDraw(self: BackendCapabilities, pass: RenderPass, draw: RenderDraw) BackendError!void {
        const pipeline = draw.pipeline;
        if (!draw.range.valid()) return error.RenderArgumentMismatch;
        if (pipeline.target_format != pass.color.view.format) return error.RenderArgumentMismatch;
        if ((pipeline.depth == null) != (pass.depth == null)) return error.RenderArgumentMismatch;
        if (pipeline.depth) |depth| {
            if (depth.format != pass.depth.?.view.format) return error.RenderArgumentMismatch;
        }
        if (draw.vertex_buffers.len != pipeline.vertex_buffer_count) return error.RenderArgumentMismatch;
        if ((pipeline.binding_count == 0) != (draw.bindings == null)) return error.RenderArgumentMismatch;
        if (draw.bindings) |bindings| {
            if (bindings.pipeline != pipeline.id) return error.RenderArgumentMismatch;
        }
        const range = draw.range;
        if (range.instance_count > 1 and !self.raster.instancing) return error.CapabilityMismatch;
        if (range.index_format != .none and !self.raster.supportsIndexFormat(range.index_format)) {
            return error.CapabilityMismatch;
        }
        if ((range.index_count != 0) != (draw.index_buffer != null)) return error.RenderArgumentMismatch;
        if (draw.push_constants.len != pipeline.push_constant_bytes) return error.RenderArgumentMismatch;
    }

    pub fn validateRenderBindings(self: BackendCapabilities, request: RenderBindingsRequest) BackendError!void {
        if (!self.raster.supported) return error.CapabilityMismatch;
        const bindings = request.artifact.bindings;
        if (request.pipeline.binding_count != bindings.len) return error.RenderArgumentMismatch;
        if (request.resources.len != bindings.len) return error.RenderArgumentMismatch;
        for (bindings, request.resources) |binding, resource| {
            if (std.meta.activeTag(resource) != binding.kind) return error.RenderArgumentMismatch;
            if (!self.raster.supportsBindingKind(binding.kind)) return error.CapabilityMismatch;
            switch (resource) {
                .uniform_buffer, .storage_buffer => {},
                .sampled_texture => |sampled| try self.raster.validateSampler(sampled),
                .storage_texture => |texture| if (!texture.usage.storage) return error.InvalidTexture,
            }
        }
    }

    pub fn validateTextureTransfer(texture: TextureHandle, level: u32, byte_count: usize, usage: TextureUsage) BackendError!void {
        if (!texture.usage.containsAll(usage)) return error.InvalidTexture;
        if (level >= texture.mip_levels) return error.InvalidTexture;
        if (byte_count != try textureByteSize(texture, level)) return error.InvalidTexture;
    }

    pub fn validateLaunchRuntime(self: BackendCapabilities, request: LaunchRequest) BackendError!void {
        if (request.stream != null) try self.validateRuntimeRequirements(.{ .streams = true });
        if (request.wait_events.len != 0 or request.signal_event != null) try self.validateRuntimeRequirements(.{ .events = true });
    }

    pub fn validateStorageBindings(self: BackendCapabilities, bindings: []const BufferBinding, failure: ?*StorageBindingFailure) BackendError!void {
        if (failure) |detail| detail.* = .{};
        for (bindings, 0..) |binding, index| {
            if (failure) |detail| detail.* = .{
                .binding_index = index,
                .requested_bytes = binding.byte_size,
                .allocation_bytes = binding.handle.byte_size,
                .limit_bytes = self.memory.max_storage_binding_bytes,
            };
            if (binding.byte_size == 0 or binding.byte_size > binding.handle.byte_size) {
                return error.BufferSpanOutOfBounds;
            }
            const limit = self.memory.max_storage_binding_bytes orelse
                return error.StorageBindingLimitUnavailable;
            if (binding.byte_size > limit) return error.StorageBindingSpanUnsupported;
            if (self.identity.backend == .webgpu and binding.byte_size % 4 != 0) {
                return error.InvalidBuffer;
            }
        }
        if (failure) |detail| detail.* = .{};
    }

    pub fn validateSubmitRuntime(
        self: BackendCapabilities,
        stream: ?StreamHandle,
        wait_events: []const EventHandle,
        signal_event: ?EventHandle,
    ) BackendError!void {
        if (stream != null) try self.validateRuntimeRequirements(.{ .streams = true });
        if (wait_events.len != 0 or signal_event != null) try self.validateRuntimeRequirements(.{ .events = true });
    }

    pub fn validateSyncRuntime(self: BackendCapabilities, request: SyncRequest) BackendError!void {
        switch (request.scope) {
            .default_stream, .device => {},
            .stream => try self.validateRuntimeRequirements(.{ .streams = true }),
            .event => try self.validateRuntimeRequirements(.{ .events = true }),
        }
    }

    pub fn validateLaunchGeometry(self: BackendCapabilities, geometry: gpu_abi.LaunchGeometry) BackendError!void {
        return gpu_abi.validateLaunchGeometry(self.threadgroup, self.features, geometry);
    }

    pub fn defaultArtifactFormat(self: BackendCapabilities, backend_kind: BackendKind) ?ArtifactFormat {
        if (backend_kind == .cuda) {
            if (self.cuda_sm) |sm| return gpu_abi.defaultCudaArtifactFormat(sm);
            if (self.supportsArtifactFormat(.cuda_cubin)) return .cuda_cubin;
            if (self.supportsArtifactFormat(.cuda_ptx)) return .cuda_ptx;
            return gpu_abi.defaultArtifactFormat(.cuda);
        }
        if (backend_kind == .metal) {
            if (self.metal_family) |family| return gpu_abi.defaultMetalArtifactFormat(family);
            if (self.supportsArtifactFormat(.metal_agx)) return .metal_agx;
            if (self.supportsArtifactFormat(.metal_msl)) return .metal_msl;
            return gpu_abi.defaultArtifactFormat(.metal);
        }
        return gpu_abi.defaultArtifactFormat(backend_kind);
    }

    pub fn defaultTargetProfile(
        self: BackendCapabilities,
        math_tier: gpu_abi.MathTier,
    ) BackendError!gpu_abi.TargetProfile {
        return self.defaultTargetProfileFor(self.identity.backend, math_tier);
    }

    pub fn defaultTargetProfileFor(
        self: BackendCapabilities,
        backend_kind: BackendKind,
        math_tier: gpu_abi.MathTier,
    ) BackendError!gpu_abi.TargetProfile {
        const format = self.defaultArtifactFormat(backend_kind) orelse return error.UnsupportedOperation;
        return self.targetProfileFor(backend_kind, format, math_tier);
    }

    pub fn targetProfile(
        self: BackendCapabilities,
        format: ArtifactFormat,
        math_tier: gpu_abi.MathTier,
    ) BackendError!gpu_abi.TargetProfile {
        return self.targetProfileFor(self.identity.backend, format, math_tier);
    }

    pub fn targetProfileFor(
        self: BackendCapabilities,
        backend_kind: BackendKind,
        format: ArtifactFormat,
        math_tier: gpu_abi.MathTier,
    ) BackendError!gpu_abi.TargetProfile {
        if (!self.supportsArtifactFormat(format)) return error.UnsupportedArtifactFormat;
        if (!gpu_abi.TargetProfile.supportsMathTier(backend_kind, format, self.features, math_tier)) {
            return error.CapabilityMismatch;
        }
        return .{
            .backend_kind = backend_kind,
            .artifact_format = format,
            .math_tier = math_tier,
            .dtype_bits = self.dtypes.bits,
            .feature_bits = self.features.toBits(),
            .subgroup = self.subgroup,
            .threadgroup = self.threadgroup,
            .cuda_sm = self.cuda_sm orelse gpu_abi.default_cuda_sm,
            .metal_family = self.metal_family orelse gpu_abi.default_metal_family,
        };
    }

    pub fn supportsTargetProfile(self: BackendCapabilities, profile: gpu_abi.TargetProfile) bool {
        if (profile.artifact_format == .cuda_cubin) {
            if (self.cuda_sm) |sm| {
                if (sm != profile.cuda_sm) return false;
            }
        }
        if (profile.artifact_format == .metal_agx) {
            if (self.metal_family) |family| {
                if (family != profile.metal_family) return false;
            }
        }
        return self.supportsArtifactFormat(profile.artifact_format) and
            self.dtypes.containsAll(profile.dtypes()) and
            (self.features.toBits() & profile.feature_bits) == profile.feature_bits and
            gpu_abi.TargetProfile.supportsMathTier(
                profile.backend_kind,
                profile.artifact_format,
                self.features,
                profile.math_tier,
            );
    }
};

pub const ArtifactPayload = union(enum) {
    none,
    bytes: []const u8,
    words_u32: []const u32,
    text: []const u8,
    external: ExternalPayload,

    pub fn asBytes(payload: ArtifactPayload) ?[]const u8 {
        return switch (payload) {
            .bytes, .text => |bytes| bytes,
            .words_u32 => |words| std.mem.sliceAsBytes(words),
            .none, .external => null,
        };
    }
};

pub const ExternalPayload = struct {
    ptr: *anyopaque,
    type_id: []const u8,
    deinit_fn: ?*const fn (Allocator, *anyopaque) void = null,
};

var payload_identity_sequence = std.atomic.Value(u64).init(1);

fn nextPayloadIdentity() u64 {
    return payload_identity_sequence.fetchAdd(1, .monotonic);
}

pub const KernelArtifactDesc = struct {
    backend: BackendKind,
    format: ArtifactFormat,
    entry_name: []const u8,
    argument_count: u32,
    scalar_argument_count: u32 = 0,
    diagnostic_id: ?[]const u8 = null,
    interface: gpu_abi.Interface = .{},
};

pub const KernelArtifact = struct {
    allocator: Allocator,
    backend: BackendKind,
    format: ArtifactFormat,
    entry_name: []const u8,
    argument_count: u32,
    scalar_argument_count: u32 = 0,
    diagnostic_id: ?[]const u8 = null,
    interface: gpu_abi.Interface = .{},
    payload: ArtifactPayload = .none,
    payload_ownership: PayloadOwnership = .borrowed,
    payload_identity: u64 = 0,

    pub fn init(allocator: Allocator, desc: KernelArtifactDesc) Allocator.Error!KernelArtifact {
        const entry_name = try dupeString(allocator, desc.entry_name);
        errdefer freeString(allocator, entry_name);

        return .{
            .allocator = allocator,
            .backend = desc.backend,
            .format = desc.format,
            .entry_name = entry_name,
            .argument_count = desc.argument_count,
            .scalar_argument_count = desc.scalar_argument_count,
            .diagnostic_id = try dupeOpt(allocator, desc.diagnostic_id),
            .interface = desc.interface,
        };
    }

    pub fn fromManifest(allocator: Allocator, manifest: gpu_abi.ArtifactManifest) BackendError!KernelArtifact {
        try manifest.validate();
        var artifact = KernelArtifact.init(allocator, .{
            .backend = manifest.backend,
            .format = manifest.format,
            .entry_name = manifest.entry_name,
            .argument_count = manifest.argument_count,
            .scalar_argument_count = manifest.scalar_argument_count,
            .diagnostic_id = manifest.diagnostic_id,
            .interface = manifest.interface,
        }) catch return error.OutOfMemory;
        errdefer artifact.deinit();
        switch (manifest.format) {
            .cuda_ptx, .metal_msl, .webgpu_wgsl => switch (manifest.payload) {
                .text => |text| try artifact.setOwnedText(text),
                .bytes => |bytes| try artifact.setOwnedText(bytes),
                .words_u32, .none => return error.UnsupportedArtifactFormat,
            },
            .vulkan_spirv => switch (manifest.payload) {
                .words_u32 => |words| try artifact.setOwnedWords(words),
                .bytes, .text, .none => return error.UnsupportedArtifactFormat,
            },
            .cuda_cubin, .metal_metallib, .metal_agx, .cpu_machine_code, .cpu_object, .webassembly_module => switch (manifest.payload) {
                .bytes => |bytes| try artifact.setOwnedBytes(bytes),
                .words_u32, .text, .none => return error.UnsupportedArtifactFormat,
            },
            .external => return error.UnsupportedArtifactFormat,
        }
        return artifact;
    }

    pub fn bufferArgumentCount(self: *const KernelArtifact) BackendError!u32 {
        if (self.scalar_argument_count > self.argument_count) return error.InvalidArtifact;
        return self.argument_count - self.scalar_argument_count;
    }

    pub fn deinit(self: *KernelArtifact) void {
        self.clearPayload();
        freeString(self.allocator, self.entry_name);
        freeOpt(self.allocator, self.diagnostic_id);
        self.* = undefined;
    }

    pub fn setBorrowedBytes(self: *KernelArtifact, bytes: []const u8) void {
        self.clearPayload();
        self.payload = .{ .bytes = bytes };
        self.payload_ownership = .borrowed;
        self.payload_identity = nextPayloadIdentity();
    }

    pub fn setOwnedBytes(self: *KernelArtifact, bytes: []const u8) BackendError!void {
        const owned = self.allocator.dupe(u8, bytes) catch return error.OutOfMemory;
        self.clearPayload();
        self.payload = .{ .bytes = owned };
        self.payload_ownership = .owned;
        self.payload_identity = nextPayloadIdentity();
    }

    pub fn setBorrowedWords(self: *KernelArtifact, words: []const u32) void {
        self.clearPayload();
        self.payload = .{ .words_u32 = words };
        self.payload_ownership = .borrowed;
        self.payload_identity = nextPayloadIdentity();
    }

    pub fn setOwnedWords(self: *KernelArtifact, words: []const u32) BackendError!void {
        const owned = self.allocator.dupe(u32, words) catch return error.OutOfMemory;
        self.clearPayload();
        self.payload = .{ .words_u32 = owned };
        self.payload_ownership = .owned;
        self.payload_identity = nextPayloadIdentity();
    }

    pub fn setBorrowedText(self: *KernelArtifact, text: []const u8) void {
        self.clearPayload();
        self.payload = .{ .text = text };
        self.payload_ownership = .borrowed;
        self.payload_identity = nextPayloadIdentity();
    }

    pub fn setOwnedText(self: *KernelArtifact, text: []const u8) BackendError!void {
        const owned = self.allocator.dupe(u8, text) catch return error.OutOfMemory;
        self.clearPayload();
        self.payload = .{ .text = owned };
        self.payload_ownership = .owned;
        self.payload_identity = nextPayloadIdentity();
    }

    pub fn setExternalPayload(self: *KernelArtifact, payload: ExternalPayload, ownership: PayloadOwnership) BackendError!void {
        if (ownership == .owned and payload.deinit_fn == null) return error.MissingPayloadDeinit;
        self.clearPayload();
        self.payload = .{ .external = payload };
        self.payload_ownership = ownership;
        self.payload_identity = nextPayloadIdentity();
    }

    fn clearPayload(self: *KernelArtifact) void {
        if (self.payload_ownership == .owned) {
            switch (self.payload) {
                .bytes => |bytes| freeString(self.allocator, bytes),
                .words_u32 => |words| self.allocator.free(@constCast(words)),
                .text => |text| freeString(self.allocator, text),
                .external => |payload| if (payload.deinit_fn) |deinit_fn| deinit_fn(self.allocator, payload.ptr),
                .none => {},
            }
        }
        self.payload = .none;
        self.payload_ownership = .borrowed;
        self.payload_identity = 0;
    }
};

pub const LoadedArtifact = struct {
    id: BackendObjectId,
    backend: BackendKind,
    format: ArtifactFormat,
};

pub const RenderPipelineDesc = struct {
    format: RenderArtifactFormat,
    vertex_entry_name: []const u8,
    fragment_entry_name: []const u8,
    target_format: TextureFormat,
    blend_mode: RenderBlendMode = .replace,
    cull: RenderCullMode = .none,
    topology: RenderPrimitiveTopology = .triangle_list,
    depth: ?RenderDepthState = null,
    vertex_layouts: []const RenderVertexBufferLayout = &.{},
    vertex_attributes: []const RenderVertexAttribute = &.{},
    bindings: []const RenderBindingDesc = &.{},
    push_constant_bytes: u32 = 0,
    push_extent: u32,
    diagnostic_id: ?[]const u8 = null,
    payload: CompilePayload = .none,
};

pub const RenderArtifactDesc = struct {
    backend: BackendKind,
    pipeline: RenderPipelineDesc,
};

pub const RenderArtifact = struct {
    allocator: Allocator,
    backend: BackendKind,
    format: RenderArtifactFormat,
    vertex_entry_name: []const u8,
    fragment_entry_name: []const u8,
    target_format: TextureFormat,
    blend_mode: RenderBlendMode,
    cull: RenderCullMode = .none,
    topology: RenderPrimitiveTopology,
    depth: ?RenderDepthState,
    vertex_layouts: []const RenderVertexBufferLayout,
    vertex_attributes: []const RenderVertexAttribute,
    bindings: []const RenderBindingDesc,
    push_constant_bytes: u32 = 0,
    push_extent: u32 = 0,
    diagnostic_id: ?[]const u8 = null,
    payload: ArtifactPayload = .none,
    payload_ownership: PayloadOwnership = .borrowed,

    pub fn init(allocator: Allocator, desc: RenderArtifactDesc) Allocator.Error!RenderArtifact {
        const vertex_entry_name = try dupeString(allocator, desc.pipeline.vertex_entry_name);
        errdefer freeString(allocator, vertex_entry_name);
        const fragment_entry_name = try dupeString(allocator, desc.pipeline.fragment_entry_name);
        errdefer freeString(allocator, fragment_entry_name);
        const vertex_layouts = try allocator.dupe(RenderVertexBufferLayout, desc.pipeline.vertex_layouts);
        errdefer allocator.free(vertex_layouts);
        const vertex_attributes = try allocator.dupe(RenderVertexAttribute, desc.pipeline.vertex_attributes);
        errdefer allocator.free(vertex_attributes);
        const bindings = try allocator.dupe(RenderBindingDesc, desc.pipeline.bindings);
        errdefer allocator.free(bindings);

        return .{
            .allocator = allocator,
            .backend = desc.backend,
            .format = desc.pipeline.format,
            .vertex_entry_name = vertex_entry_name,
            .fragment_entry_name = fragment_entry_name,
            .target_format = desc.pipeline.target_format,
            .blend_mode = desc.pipeline.blend_mode,
            .cull = desc.pipeline.cull,
            .topology = desc.pipeline.topology,
            .depth = desc.pipeline.depth,
            .vertex_layouts = vertex_layouts,
            .vertex_attributes = vertex_attributes,
            .bindings = bindings,
            .push_constant_bytes = desc.pipeline.push_constant_bytes,
            .push_extent = desc.pipeline.push_extent,
            .diagnostic_id = try dupeOpt(allocator, desc.pipeline.diagnostic_id),
        };
    }

    pub fn deinit(self: *RenderArtifact) void {
        self.clearPayload();
        freeString(self.allocator, self.vertex_entry_name);
        freeString(self.allocator, self.fragment_entry_name);
        self.allocator.free(@constCast(self.vertex_layouts));
        self.allocator.free(@constCast(self.vertex_attributes));
        self.allocator.free(@constCast(self.bindings));
        freeOpt(self.allocator, self.diagnostic_id);
        self.* = undefined;
    }

    pub fn setBorrowedBytes(self: *RenderArtifact, bytes: []const u8) void {
        self.clearPayload();
        self.payload = .{ .bytes = bytes };
        self.payload_ownership = .borrowed;
    }

    pub fn setOwnedBytes(self: *RenderArtifact, bytes: []const u8) BackendError!void {
        const owned = self.allocator.dupe(u8, bytes) catch return error.OutOfMemory;
        self.clearPayload();
        self.payload = .{ .bytes = owned };
        self.payload_ownership = .owned;
    }

    pub fn setBorrowedWords(self: *RenderArtifact, words: []const u32) void {
        self.clearPayload();
        self.payload = .{ .words_u32 = words };
        self.payload_ownership = .borrowed;
    }

    pub fn setOwnedWords(self: *RenderArtifact, words: []const u32) BackendError!void {
        const owned = self.allocator.dupe(u32, words) catch return error.OutOfMemory;
        self.clearPayload();
        self.payload = .{ .words_u32 = owned };
        self.payload_ownership = .owned;
    }

    pub fn setBorrowedText(self: *RenderArtifact, text: []const u8) void {
        self.clearPayload();
        self.payload = .{ .text = text };
        self.payload_ownership = .borrowed;
    }

    pub fn setOwnedText(self: *RenderArtifact, text: []const u8) BackendError!void {
        const owned = self.allocator.dupe(u8, text) catch return error.OutOfMemory;
        self.clearPayload();
        self.payload = .{ .text = owned };
        self.payload_ownership = .owned;
    }

    pub fn setExternalPayload(self: *RenderArtifact, payload: ExternalPayload, ownership: PayloadOwnership) BackendError!void {
        if (ownership == .owned and payload.deinit_fn == null) return error.MissingPayloadDeinit;
        self.clearPayload();
        self.payload = .{ .external = payload };
        self.payload_ownership = ownership;
    }

    fn clearPayload(self: *RenderArtifact) void {
        if (self.payload_ownership == .owned) {
            switch (self.payload) {
                .bytes => |bytes| freeString(self.allocator, bytes),
                .words_u32 => |words| self.allocator.free(@constCast(words)),
                .text => |text| freeString(self.allocator, text),
                .external => |payload| if (payload.deinit_fn) |deinit_fn| deinit_fn(self.allocator, payload.ptr),
                .none => {},
            }
        }
        self.payload = .none;
        self.payload_ownership = .borrowed;
    }
};

pub const LoadedRenderArtifact = struct {
    id: BackendObjectId,
    backend: BackendKind,
    format: RenderArtifactFormat,
    target_format: TextureFormat,
    depth: ?RenderDepthState = null,
    vertex_buffer_count: u32 = 0,
    binding_count: u32 = 0,
    push_constant_bytes: u32 = 0,

    pub fn describing(artifact: *const RenderArtifact, id: BackendObjectId) LoadedRenderArtifact {
        return .{
            .id = id,
            .backend = artifact.backend,
            .format = artifact.format,
            .target_format = artifact.target_format,
            .depth = artifact.depth,
            .vertex_buffer_count = @intCast(artifact.vertex_layouts.len),
            .binding_count = @intCast(artifact.bindings.len),
            .push_constant_bytes = artifact.push_constant_bytes,
        };
    }
};

pub const BufferHandle = struct {
    id: BackendObjectId,
    backend: BackendKind,
    byte_size: usize,
    ownership: BufferOwnership,
};

pub const StreamHandle = struct {
    id: BackendObjectId,
    backend: BackendKind,
};

pub const EventHandle = struct {
    id: BackendObjectId,
    backend: BackendKind,
};

pub const SurfaceHandle = struct {
    id: BackendObjectId,
    backend: BackendKind,
    platform: SurfacePlatformKind,
    extent: SurfaceExtent,
    format: TextureFormat,
    color_space: ColorSpace = .srgb,
    present_mode: PresentMode = .fifo,
    generation: u64 = 1,
};

pub const TextureHandle = struct {
    id: BackendObjectId,
    backend: BackendKind,
    extent: TextureExtent,
    format: TextureFormat,
    usage: TextureUsage,
    sample_count: u32 = 1,
    ownership: TextureOwnership = .backend,
    mip_levels: u32 = 1,
};

pub const TextureView = struct {
    texture: TextureHandle,
    format: TextureFormat,
    base_mip_level: u32 = 0,
    mip_level_count: u32 = 1,
    base_array_layer: u32 = 0,
    array_layer_count: u32 = 1,
};

pub const SurfaceFrame = struct {
    id: BackendObjectId,
    backend: BackendKind,
    surface: SurfaceHandle,
    texture: TextureHandle,
    view: TextureView,
    index: u32 = 0,
    generation: u64 = 1,
    token: u64 = 0,
};

pub const BufferMemory = enum {
    device,
    upload,
};

pub const BufferAllocation = struct {
    byte_size: usize,
    alignment: u32 = 1,
    dtype: ?DType = null,
    element_count: ?u64 = null,
    memory: BufferMemory = .device,
};

pub const BufferImport = struct {
    bytes: []u8,
    alignment: u32 = 1,
    dtype: ?DType = null,
    element_count: ?u64 = null,
};

pub const TextureAllocation = struct {
    extent: TextureExtent,
    format: TextureFormat,
    usage: TextureUsage,
    sample_count: u32 = 1,
    mip_levels: u32 = 1,
};

pub const SurfaceCreationRequest = struct {
    platform: SurfacePlatform,
    extent: SurfaceExtent,
    format: TextureFormat,
    color_space: ColorSpace = .srgb,
    present_mode: PresentMode = .fifo,
    alpha_mode: SurfaceAlphaMode = .solid,
    usage: TextureUsage = .{ .present = true, .copy_dst = true },
    max_frames_in_flight: u32 = 2,
};

pub const SurfaceFrameAcquireRequest = struct {
    surface: SurfaceHandle,
};

pub const PresentRequest = struct {
    surface: SurfaceHandle,
    frame: SurfaceFrame,
    wait_events: []const EventHandle = &.{},
    signal_event: ?EventHandle = null,
};

pub const SurfaceClearColor = struct {
    r: f32 = 0,
    g: f32 = 0,
    b: f32 = 0,
    a: f32 = 1,

    pub fn valid(self: SurfaceClearColor) bool {
        return std.math.isFinite(self.r) and
            std.math.isFinite(self.g) and
            std.math.isFinite(self.b) and
            std.math.isFinite(self.a);
    }
};

pub const SurfaceFrameWriteOp = union(enum) {
    clear: SurfaceClearColor,
    copy_buffer: BufferHandle,
};

pub const SurfaceFrameWriteRequest = struct {
    surface: SurfaceHandle,
    frame: SurfaceFrame,
    operations: []const SurfaceFrameWriteOp,
    wait_events: []const EventHandle = &.{},
    signal_event: ?EventHandle = null,
};

pub const SurfaceFrameReadRequest = struct {
    surface: SurfaceHandle,
    frame: SurfaceFrame,
    buffer: BufferHandle,
};

pub const StreamAllocation = struct {
    non_blocking: bool = false,
};

pub const EventAllocation = struct {};

pub const BufferBinding = struct {
    handle: BufferHandle,
    access: BufferAccess,
    ownership: BufferOwnership,
    byte_size: usize,
};

pub const BufferWriteRequest = struct {
    handle: BufferHandle,
    bytes: []const u8,
    stream: ?StreamHandle = null,
};

pub const BufferFillRequest = struct {
    handle: BufferHandle,
    pattern: u32,
    stream: ?StreamHandle = null,
    byte_size: ?usize = null,

    pub fn byteSize(self: BufferFillRequest) BackendError!usize {
        const size = self.byte_size orelse self.handle.byte_size;
        if (size == 0 or size > self.handle.byte_size or size % @sizeOf(u32) != 0) return error.InvalidBuffer;
        return size;
    }
};

pub const BufferReadRequest = struct {
    handle: BufferHandle,
    byte_offset: usize = 0,
    bytes: []u8,

    pub fn validate(self: BufferReadRequest, allocation_bytes: usize) BackendError!void {
        if (self.handle.byte_size != allocation_bytes or
            self.byte_offset > allocation_bytes or
            self.bytes.len > allocation_bytes - self.byte_offset)
        {
            return error.BufferSpanOutOfBounds;
        }
    }
};

pub const LaunchRequest = struct {
    artifact: *const KernelArtifact,
    loaded_artifact: ?LoadedArtifact = null,
    buffers: []const BufferBinding,
    scalar_arguments: []const gpu_abi.ScalarArgument = &.{},
    argument_order: ?[]const @import("root.zig").PhysicalArgument = null,
    binding_revision: u64 = 0,
    geometry: gpu_abi.LaunchGeometry,
    stream: ?StreamHandle = null,
    wait_events: []const EventHandle = &.{},
    signal_event: ?EventHandle = null,
    diagnostic_id: ?[]const u8 = null,
    binding_failure: ?*StorageBindingFailure = null,
    parallel_host_loop: bool = false,
};

pub const StorageBindingFailure = struct {
    binding_index: ?usize = null,
    requested_bytes: u64 = 0,
    allocation_bytes: u64 = 0,
    limit_bytes: ?u64 = null,
};

pub const max_sequence_scalar_bytes: usize = gpu_abi.max_push_constant_bytes;

pub const max_launch_arguments: usize = 32;

pub const SequenceCapacity = struct {
    dispatches: u32,
    arguments: u32,
};

pub const SequenceRequirements = struct {
    record_bytes: usize,
    retained_bytes: usize,

    pub fn totalBytes(self: SequenceRequirements) error{Overflow}!usize {
        return std.math.add(usize, self.record_bytes, self.retained_bytes);
    }
};

pub fn refuseSequenceBytes(
    request: SequenceRecordRequest,
    requirements: *const fn (SequenceCapacity) error{Overflow}!SequenceRequirements,
) BackendError {
    const bytes = (requirements(request.capacity) catch unreachable).totalBytes() catch unreachable;
    if (request.failure) |failure| failure.* = .{
        .stage = .record,
        .limit_name = "sequence_bytes",
        .requested = bytes,
        .bytes = bytes,
    };
    return error.OutOfMemory;
}

pub fn refuseRecordReservation(
    request: SequenceRecordRequest,
    requirements: *const fn (SequenceCapacity) error{Overflow}!SequenceRequirements,
    reservation: []const u8,
    err: BackendError,
) BackendError {
    if (err != error.OutOfMemory) return err;
    const bytes = (requirements(request.capacity) catch unreachable).totalBytes() catch unreachable;
    if (request.failure) |failure| failure.* = .{
        .stage = .record,
        .limit_name = reservation,
        .requested = 1,
        .bytes = bytes,
    };
    return error.OutOfMemory;
}

pub const SequenceDispatch = struct {
    launch: LaunchRequest,
    name: []const u8,
};

pub const SequenceFailure = struct {
    stage: Stage = .validate,
    dispatch_index: ?usize = null,
    dispatch_name: ?[]const u8 = null,
    limit_name: ?[]const u8 = null,
    limit: usize = 0,
    used: usize = 0,
    requested: usize = 0,
    bytes: usize = 0,

    pub const Stage = enum { validate, record, submit };
};

pub const SequenceRecordRequest = struct {
    capacity: SequenceCapacity,
    dispatches: []const SequenceDispatch,
    failure: ?*SequenceFailure = null,
};

pub const SequenceHandle = struct {
    id: BackendObjectId,
    backend: BackendKind,
};

pub const SequenceScalarPatch = struct {
    dispatch_index: u32,
    scalar_index: u32,
    value: gpu_abi.ScalarArgument,
};

pub const SequenceSubmitRequest = struct {
    sequence: SequenceHandle,
    stream: ?StreamHandle = null,
    wait_events: []const EventHandle = &.{},
    signal_event: ?EventHandle = null,
    scalar_patches: []const SequenceScalarPatch = &.{},
    failure: ?*SequenceFailure = null,
};

pub const RenderRequest = struct {
    pass: RenderPass,
    stream: ?StreamHandle = null,
    wait_events: []const EventHandle = &.{},
    signal_event: ?EventHandle = null,
};

pub const RenderBundleSubmit = struct {
    bundle: RenderBundle,
    stream: ?StreamHandle = null,
    wait_events: []const EventHandle = &.{},
    signal_event: ?EventHandle = null,
};

pub const TextureWriteRequest = struct {
    texture: TextureHandle,
    bytes: []const u8,
    mip_level: u32 = 0,
};

pub const TextureReadRequest = struct {
    texture: TextureHandle,
    bytes: []u8,
    mip_level: u32 = 0,
};

pub const CompileRequest = struct {
    kernel_name: []const u8,
    requested_format: ArtifactFormat,
    argument_count: u32 = 0,
    scalar_argument_count: u32 = 0,
    required_dtypes: DTypeSet = .{},
    required_features: gpu_abi.Features = .{},
    required_subgroup: gpu_abi.SubgroupRequirements = .{},
    push_constants: gpu_abi.PushConstants = .{},
    diagnostic_id: ?[]const u8 = null,
    payload: CompilePayload = .none,
};

pub const CompilePayload = gpu_abi.CompilePayload;

pub const SyncRequest = struct {
    scope: SyncScope,
    stream: ?StreamHandle = null,
    event: ?EventHandle = null,

    pub fn valid(self: SyncRequest) bool {
        return switch (self.scope) {
            .default_stream, .device => self.stream == null and self.event == null,
            .stream => self.stream != null and self.event == null,
            .event => self.stream == null and self.event != null,
        };
    }
};

pub const EventQueryRequest = struct {
    event: EventHandle,
};

pub const StreamQueryRequest = struct {
    stream: StreamHandle,
};

pub const EventRecordRequest = struct {
    stream: StreamHandle,
    event: EventHandle,
};

pub const StreamWaitRequest = struct {
    stream: StreamHandle,
    wait_events: []const EventHandle = &.{},
};

pub const EventElapsedRequest = struct {
    start: EventHandle,
    end: EventHandle,
};

pub const ArtifactLoadFailure = struct { artifact_sm: u32, device_sm: u32 };

pub const prepared_call_storage_bytes: usize = 8192;
pub const prepared_call_storage_align: usize = 16;

pub const PreparedCallVTable = struct {
    launch: *const fn (*anyopaque) BackendError!void,
    bind_scalars: *const fn (*anyopaque, usize, []const gpu_abi.ScalarArgument) BackendError!void,
    set_parallel_host_loop: *const fn (*anyopaque, bool) void,
};

pub const PreparedCallSlot = struct {
    storage: [prepared_call_storage_bytes]u8 align(prepared_call_storage_align) = undefined,
    vtable: ?*const PreparedCallVTable = null,

    pub fn isActive(self: *const PreparedCallSlot) bool {
        return self.vtable != null;
    }

    pub fn ptr(self: *PreparedCallSlot) *anyopaque {
        return @ptrCast(&self.storage);
    }

    pub fn launch(self: *PreparedCallSlot) BackendError!void {
        const vt = self.vtable orelse return error.UnsupportedOperation;
        return vt.launch(self.ptr());
    }

    pub fn bindScalars(
        self: *PreparedCallSlot,
        offset: usize,
        values: []const gpu_abi.ScalarArgument,
    ) BackendError!void {
        const vt = self.vtable orelse return;
        return vt.bind_scalars(self.ptr(), offset, values);
    }

    pub fn setParallelHostLoop(self: *PreparedCallSlot, enabled: bool) void {
        const vt = self.vtable orelse return;
        vt.set_parallel_host_loop(self.ptr(), enabled);
    }
};

pub const BackendVTable = struct {
    direct_adapter: ?*const fn (*anyopaque) @import("root.zig").direct.Adapter = null,
    physical_argument_order: bool = false,
    prepare_call: ?*const fn (
        *anyopaque,
        LoadedArtifact,
        []const BufferBinding,
        []const gpu_abi.ScalarArgument,
        ?[]const @import("root.zig").PhysicalArgument,
        *PreparedCallSlot,
    ) BackendError!bool = null,
    query_capabilities: *const fn (*anyopaque) BackendError!BackendCapabilities,
    create_artifact: ?*const fn (*anyopaque, CompileRequest) BackendError!KernelArtifact = null,
    query_body_resources: ?*const fn (*anyopaque, LoadedArtifact, gpu_abi.LaunchGeometry) BackendError!gpu_abi.body.Resources = null,
    reserve_artifact_loads: ?*const fn (*anyopaque, usize) BackendError!void = null,
    artifact_body_load_refusal: ?*const fn (*anyopaque) ?gpu_abi.body.Refusal = null,
    load_artifact: ?*const fn (*anyopaque, *const KernelArtifact) BackendError!LoadedArtifact = null,
    validate_loaded_artifact: ?*const fn (*anyopaque, *const KernelArtifact, LoadedArtifact) BackendError!void = null,
    artifact_load_failure: ?*const fn (*anyopaque) ?ArtifactLoadFailure = null,
    create_render_artifact: ?*const fn (*anyopaque, RenderPipelineDesc) BackendError!RenderArtifact = null,
    load_render_artifact: ?*const fn (*anyopaque, *const RenderArtifact) BackendError!LoadedRenderArtifact = null,
    allocate_buffer: ?*const fn (*anyopaque, BufferAllocation) BackendError!BufferHandle = null,
    import_buffer: ?*const fn (*anyopaque, BufferImport) BackendError!BufferHandle = null,
    reserve_buffer_import: ?*const fn (*anyopaque, BufferAllocation) BackendError!BufferHandle = null,
    rebind_buffer_import: ?*const fn (*anyopaque, BufferHandle, []u8) BackendError!void = null,
    allocate_texture: ?*const fn (*anyopaque, TextureAllocation) BackendError!TextureHandle = null,
    create_surface: ?*const fn (*anyopaque, SurfaceCreationRequest) BackendError!SurfaceHandle = null,
    destroy_surface: ?*const fn (*anyopaque, SurfaceHandle) BackendError!void = null,
    destroy_texture: ?*const fn (*anyopaque, TextureHandle) BackendError!void = null,
    acquire_surface_frame: ?*const fn (*anyopaque, SurfaceFrameAcquireRequest) BackendError!SurfaceFrame = null,
    present_surface_frame: ?*const fn (*anyopaque, PresentRequest) BackendError!void = null,
    write_surface_frame: ?*const fn (*anyopaque, SurfaceFrameWriteRequest) BackendError!void = null,
    read_surface_frame: ?*const fn (*anyopaque, SurfaceFrameReadRequest) BackendError!void = null,
    create_stream: ?*const fn (*anyopaque, StreamAllocation) BackendError!StreamHandle = null,
    create_event: ?*const fn (*anyopaque, EventAllocation) BackendError!EventHandle = null,
    write_buffer: ?*const fn (*anyopaque, BufferWriteRequest) BackendError!void = null,
    fill_buffer: ?*const fn (*anyopaque, BufferFillRequest) BackendError!void = null,
    read_buffer: ?*const fn (*anyopaque, BufferReadRequest) BackendError!void = null,
    launch: ?*const fn (*anyopaque, LaunchRequest) BackendError!void = null,
    sequence_requirements: ?*const fn (SequenceCapacity) error{Overflow}!SequenceRequirements = null,
    record_sequence: ?*const fn (*anyopaque, SequenceRecordRequest) BackendError!SequenceHandle = null,
    submit_sequence: ?*const fn (*anyopaque, SequenceSubmitRequest) BackendError!void = null,
    render: ?*const fn (*anyopaque, RenderRequest) BackendError!void = null,
    create_render_bindings: ?*const fn (*anyopaque, RenderBindingsRequest) BackendError!RenderBindings = null,
    record_render_bundle: ?*const fn (*anyopaque, RenderPass) BackendError!RenderBundle = null,
    submit_render_bundle: ?*const fn (*anyopaque, RenderBundleSubmit) BackendError!void = null,
    write_texture: ?*const fn (*anyopaque, TextureWriteRequest) BackendError!void = null,
    read_texture: ?*const fn (*anyopaque, TextureReadRequest) BackendError!void = null,
    synchronize: ?*const fn (*anyopaque, SyncRequest) BackendError!void = null,
    query_event: ?*const fn (*anyopaque, EventQueryRequest) BackendError!bool = null,
    query_stream: ?*const fn (*anyopaque, StreamQueryRequest) BackendError!bool = null,
    record_event: ?*const fn (*anyopaque, EventRecordRequest) BackendError!void = null,
    wait_events: ?*const fn (*anyopaque, StreamWaitRequest) BackendError!void = null,
    elapsed_event_ns: ?*const fn (*anyopaque, EventElapsedRequest) BackendError!u64 = null,
    destroy_object: ?*const fn (*anyopaque, BackendObjectId) void = null,
    deinit: ?*const fn (*anyopaque, Allocator) void = null,
};

pub const BackendHandle = struct {
    ptr: *anyopaque,
    vtable: *const BackendVTable,
    kind: ?BackendKind = null,

    pub fn backendKind(self: BackendHandle) ?BackendKind {
        return self.kind;
    }

    pub fn queryCapabilities(self: BackendHandle) BackendError!BackendCapabilities {
        return self.vtable.query_capabilities(self.ptr);
    }

    pub fn createArtifact(self: BackendHandle, request: CompileRequest) BackendError!KernelArtifact {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateCompileRequest(request);

        const create = self.vtable.create_artifact orelse return error.UnsupportedOperation;
        var artifact = try create(self.ptr, request);
        artifact.interface = .{
            .features = request.required_features,
            .subgroup = request.required_subgroup,
            .push_constants = request.push_constants,
        };
        return artifact;
    }

    pub fn loadArtifact(self: BackendHandle, artifact: *const KernelArtifact) BackendError!LoadedArtifact {
        return self.loadArtifactDiagnosed(artifact, null);
    }

    pub fn loadArtifactDiagnosed(self: BackendHandle, artifact: *const KernelArtifact, refusal: ?*gpu_abi.Refusal) BackendError!LoadedArtifact {
        if (refusal) |slot| slot.* = .{};
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectArtifactBackend(artifact);
        if (!artifact.interface.push_constants.valid()) return error.InvalidArtifact;
        const caps = try self.queryCapabilities();
        if (!caps.supportsFeatures(artifact.interface.features)) return error.CapabilityMismatch;
        if (!caps.supportsSubgroup(artifact.interface.subgroup)) return error.CapabilityMismatch;
        if (artifact.backend == .vulkan and artifact.format == .vulkan_spirv) {
            const words = switch (artifact.payload) {
                .words_u32 => |words| words,
                else => return error.InvalidArtifact,
            };
            try gpu_abi.requireSpirvFloatControls(words, caps.float_controls, refusal);
        }
        const load = self.vtable.load_artifact orelse return error.UnsupportedOperation;
        return load(self.ptr, artifact);
    }

    pub fn validateLoadedArtifact(self: BackendHandle, artifact: *const KernelArtifact, loaded: LoadedArtifact) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectArtifactBackend(artifact);
        try self.expectLoadedArtifactBackend(loaded);
        if (loaded.backend != artifact.backend or loaded.format != artifact.format) {
            return error.ArtifactIdentityMismatch;
        }
        if (self.vtable.validate_loaded_artifact) |validate| try validate(self.ptr, artifact, loaded);
    }

    pub fn reserveArtifactLoads(self: BackendHandle, count: usize) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const reserve = self.vtable.reserve_artifact_loads orelse return;
        try reserve(self.ptr, count);
    }

    pub fn artifactBodyLoadRefusal(self: BackendHandle) ?gpu_abi.body.Refusal {
        const read = self.vtable.artifact_body_load_refusal orelse return null;
        return read(self.ptr);
    }

    pub fn queryBodyResources(self: BackendHandle, loaded: LoadedArtifact, geometry: gpu_abi.LaunchGeometry) BackendError!gpu_abi.body.Resources {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectLoadedArtifactBackend(loaded);
        const query = self.vtable.query_body_resources orelse return error.UnsupportedOperation;
        return query(self.ptr, loaded, geometry);
    }

    pub fn artifactLoadFailure(self: BackendHandle) ?ArtifactLoadFailure {
        const read = self.vtable.artifact_load_failure orelse return null;
        return read(self.ptr);
    }

    pub fn createRenderArtifact(self: BackendHandle, desc: RenderPipelineDesc) BackendError!RenderArtifact {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateRenderPipelineDesc(desc);

        const create = self.vtable.create_render_artifact orelse return error.UnsupportedOperation;
        var artifact = try create(self.ptr, desc);
        errdefer artifact.deinit();
        try self.expectRenderArtifactBackend(&artifact);
        if (artifact.format != desc.format) return error.InvalidRenderArtifact;
        if (artifact.target_format != desc.target_format) return error.InvalidRenderArtifact;
        if (artifact.blend_mode != desc.blend_mode) return error.InvalidRenderArtifact;
        if (artifact.cull != desc.cull) return error.InvalidRenderArtifact;
        if (artifact.topology != desc.topology) return error.InvalidRenderArtifact;
        return artifact;
    }

    pub fn loadRenderArtifact(self: BackendHandle, artifact: *const RenderArtifact) BackendError!LoadedRenderArtifact {
        return self.loadRenderArtifactDiagnosed(artifact, null);
    }

    pub fn loadRenderArtifactDiagnosed(self: BackendHandle, artifact: *const RenderArtifact, refusal: ?*gpu_abi.Refusal) BackendError!LoadedRenderArtifact {
        if (refusal) |slot| slot.* = .{};
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectRenderArtifactBackend(artifact);
        if (artifact.push_extent > artifact.push_constant_bytes) return error.PushConstantRangeExceeded;
        if (artifact.format == .vulkan_spirv) {
            const caps = try self.queryCapabilities();
            const words = switch (artifact.payload) {
                .words_u32 => |words| words,
                else => return error.InvalidRenderArtifact,
            };
            try gpu_abi.requireSpirvFloatControls(words, caps.float_controls, refusal);
        }
        const load = self.vtable.load_render_artifact orelse return error.UnsupportedOperation;
        const loaded = try load(self.ptr, artifact);
        try self.expectLoadedRenderArtifactBackend(loaded);
        const expected = LoadedRenderArtifact.describing(artifact, loaded.id);
        if (!std.meta.eql(loaded, expected)) return error.InvalidRenderArtifact;
        return loaded;
    }

    pub fn createRenderBindings(self: BackendHandle, request: RenderBindingsRequest) BackendError!RenderBindings {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectRenderArtifactBackend(request.artifact);
        try self.expectLoadedRenderArtifactBackend(request.pipeline);
        for (request.resources) |resource| switch (resource) {
            .uniform_buffer, .storage_buffer => |buffer| try self.expectBufferBackend(buffer),
            .sampled_texture => |sampled| try self.expectTextureBackend(sampled.texture),
            .storage_texture => |texture| try self.expectTextureBackend(texture),
        };
        const caps = try self.queryCapabilities();
        try caps.validateRenderBindings(request);
        const create = self.vtable.create_render_bindings orelse return error.UnsupportedOperation;
        const bindings = try create(self.ptr, request);
        if (self.kind) |kind| {
            if (bindings.backend != kind) return error.CapabilityMismatch;
        }
        if (bindings.pipeline != request.pipeline.id) return error.InvalidRenderArtifact;
        return bindings;
    }

    pub fn allocateBuffer(self: BackendHandle, request: BufferAllocation) BackendError!BufferHandle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateBufferAllocation(request);
        const allocate = self.vtable.allocate_buffer orelse return error.UnsupportedOperation;
        const handle = try allocate(self.ptr, request);
        try self.expectBufferBackend(handle);
        if (handle.byte_size < request.byte_size) return error.InvalidBuffer;
        return handle;
    }

    pub fn importBuffer(self: BackendHandle, request: BufferImport) BackendError!BufferHandle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateBufferAllocation(.{
            .byte_size = request.bytes.len,
            .alignment = request.alignment,
            .dtype = request.dtype,
            .element_count = request.element_count,
        });
        std.debug.assert(std.math.isPowerOfTwo(request.alignment));
        if (!std.mem.isAligned(@intFromPtr(request.bytes.ptr), request.alignment)) {
            return error.InvalidBuffer;
        }
        const import_fn = self.vtable.import_buffer orelse return error.UnsupportedOperation;
        const handle = try import_fn(self.ptr, request);
        try self.expectBufferBackend(handle);
        if (handle.ownership != .borrowed_external) return error.InvalidBuffer;
        if (handle.byte_size != request.bytes.len) return error.InvalidBuffer;
        return handle;
    }

    pub fn reserveBufferImport(self: BackendHandle, request: BufferAllocation) BackendError!BufferHandle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateBufferAllocation(request);
        const reserve = self.vtable.reserve_buffer_import orelse return error.UnsupportedOperation;
        const handle = try reserve(self.ptr, request);
        try self.expectBufferBackend(handle);
        if (handle.ownership != .borrowed_external or handle.byte_size != request.byte_size) return error.InvalidBuffer;
        return handle;
    }

    pub fn rebindBufferImport(self: BackendHandle, handle: BufferHandle, bytes: []u8) BackendError!void {
        try self.expectBufferBackend(handle);
        if (handle.ownership != .borrowed_external or handle.byte_size != bytes.len) return error.InvalidBuffer;
        const rebind = self.vtable.rebind_buffer_import orelse return error.UnsupportedOperation;
        try rebind(self.ptr, handle, bytes);
    }

    pub fn allocateTexture(self: BackendHandle, request: TextureAllocation) BackendError!TextureHandle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateTextureAllocation(request);
        const allocate = self.vtable.allocate_texture orelse return error.UnsupportedOperation;
        const handle = try allocate(self.ptr, request);
        try self.expectTextureBackend(handle);
        if (!sameTextureExtent(handle.extent, request.extent)) return error.InvalidTexture;
        if (handle.format != request.format) return error.InvalidTexture;
        if (!handle.usage.containsAll(request.usage)) return error.InvalidTexture;
        if (handle.sample_count != request.sample_count) return error.InvalidTexture;
        if (handle.mip_levels != request.mip_levels) return error.InvalidTexture;
        return handle;
    }

    pub fn createSurface(self: BackendHandle, request: SurfaceCreationRequest) BackendError!SurfaceHandle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateSurfaceCreation(request);
        const create = self.vtable.create_surface orelse return error.UnsupportedOperation;
        const handle = try create(self.ptr, request);
        try self.expectSurfaceBackend(handle);
        if (handle.platform != request.platform.kind()) return error.InvalidSurface;
        if (!caps.surfaces.supportsExtent(handle.extent)) return error.InvalidSurface;
        if (handle.format != request.format) return error.InvalidSurface;
        if (handle.color_space != request.color_space) return error.InvalidSurface;
        if (handle.present_mode != request.present_mode) return error.InvalidSurface;
        return handle;
    }

    pub fn destroySurface(self: BackendHandle, surface: SurfaceHandle) BackendError!void {
        try self.expectSurfaceBackend(surface);
        const destroy = self.vtable.destroy_surface orelse return error.UnsupportedOperation;
        return destroy(self.ptr, surface);
    }

    pub fn destroyTexture(self: BackendHandle, texture: TextureHandle) BackendError!void {
        try self.expectTextureBackend(texture);
        const destroy = self.vtable.destroy_texture orelse return error.UnsupportedOperation;
        return destroy(self.ptr, texture);
    }

    pub fn acquireSurfaceFrame(self: BackendHandle, request: SurfaceFrameAcquireRequest) BackendError!SurfaceFrame {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectSurfaceBackend(request.surface);
        const acquire = self.vtable.acquire_surface_frame orelse return error.UnsupportedOperation;
        const frame = try acquire(self.ptr, request);
        try self.expectSurfaceFrameBackend(frame);
        try expectFrameMatchesSurface(frame, request.surface);
        return frame;
    }

    pub fn presentSurfaceFrame(self: BackendHandle, request: PresentRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectSurfaceBackend(request.surface);
        try self.expectSurfaceFrameBackend(request.frame);
        try expectFrameMatchesSurface(request.frame, request.surface);
        for (request.wait_events) |event| try self.expectEventBackend(event);
        if (request.signal_event) |event| try self.expectEventBackend(event);
        const present = self.vtable.present_surface_frame orelse return error.UnsupportedOperation;
        return present(self.ptr, request);
    }

    pub fn writeSurfaceFrame(self: BackendHandle, request: SurfaceFrameWriteRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectSurfaceBackend(request.surface);
        try self.expectSurfaceFrameBackend(request.frame);
        try expectFrameMatchesSurface(request.frame, request.surface);
        try expectSurfaceFrameWriteRequest(request);
        for (request.operations) |op| switch (op) {
            .clear => {},
            .copy_buffer => |buffer| try self.expectBufferBackend(buffer),
        };
        for (request.wait_events) |event| try self.expectEventBackend(event);
        if (request.signal_event) |event| try self.expectEventBackend(event);
        const write = self.vtable.write_surface_frame orelse return error.UnsupportedOperation;
        return write(self.ptr, request);
    }

    pub fn readSurfaceFrame(self: BackendHandle, request: SurfaceFrameReadRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.readAdmission();
        try self.expectSurfaceBackend(request.surface);
        try self.expectSurfaceFrameBackend(request.frame);
        try expectFrameMatchesSurface(request.frame, request.surface);
        try self.expectBufferBackend(request.buffer);
        if (!request.frame.texture.usage.copy_src) return error.InvalidTexture;
        if (request.buffer.byte_size < try textureByteSize(request.frame.texture, 0)) return error.InvalidBuffer;
        const read = self.vtable.read_surface_frame orelse return error.UnsupportedOperation;
        return read(self.ptr, request);
    }

    pub fn createStream(self: BackendHandle, request: StreamAllocation) BackendError!StreamHandle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateRuntimeRequirements(.{ .streams = true });
        const create = self.vtable.create_stream orelse return error.UnsupportedOperation;
        return create(self.ptr, request);
    }

    pub fn createEvent(self: BackendHandle, request: EventAllocation) BackendError!EventHandle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        const caps = try self.queryCapabilities();
        try caps.validateRuntimeRequirements(.{ .events = true });
        const create = self.vtable.create_event orelse return error.UnsupportedOperation;
        return create(self.ptr, request);
    }

    pub fn writeBuffer(self: BackendHandle, request: BufferWriteRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectBufferBackend(request.handle);
        if (request.stream) |stream| try self.expectStreamBackend(stream);
        const write = self.vtable.write_buffer orelse return error.UnsupportedOperation;
        return write(self.ptr, request);
    }

    pub fn fillBuffer(self: BackendHandle, request: BufferFillRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectBufferBackend(request.handle);
        _ = try request.byteSize();
        if (request.stream) |stream| try self.expectStreamBackend(stream);
        const fill = self.vtable.fill_buffer orelse return error.UnsupportedOperation;
        return fill(self.ptr, request);
    }

    pub fn readBuffer(self: BackendHandle, request: BufferReadRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.readAdmission();
        try self.expectBufferBackend(request.handle);
        try request.validate(request.handle.byte_size);
        const read = self.vtable.read_buffer orelse return error.UnsupportedOperation;
        return read(self.ptr, request);
    }

    pub fn validateLaunch(self: BackendHandle, request: LaunchRequest) BackendError!void {
        try self.validateLaunchWith(try self.queryCapabilities(), request);
    }

    pub fn validateLaunchWith(self: BackendHandle, caps: BackendCapabilities, request: LaunchRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectLaunchBackends(request);
        try expectLaunchArgumentCount(request);
        try caps.validateLaunchGeometry(request.geometry);
        try caps.validateLaunchRuntime(request);
        try caps.validateStorageBindings(request.buffers, request.binding_failure);
        if (self.vtable.launch == null) return error.UnsupportedOperation;
    }

    pub fn launch(self: BackendHandle, request: LaunchRequest) BackendError!void {
        try self.launchWith(try self.queryCapabilities(), request);
    }

    pub fn launchWith(self: BackendHandle, caps: BackendCapabilities, request: LaunchRequest) BackendError!void {
        try self.validateLaunchWith(caps, request);
        return self.vtable.launch.?(self.ptr, request);
    }

    pub fn sequenceRequirements(self: BackendHandle, capacity: SequenceCapacity) BackendError!SequenceRequirements {
        const requirements = self.vtable.sequence_requirements orelse
            return error.UnsupportedOperation;
        const result = requirements(capacity) catch return error.SequenceCapacityExceeded;
        _ = result.totalBytes() catch return error.SequenceCapacityExceeded;
        return result;
    }

    pub fn recordSequence(self: BackendHandle, request: SequenceRecordRequest) BackendError!SequenceHandle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        if (request.failure) |failure| failure.* = .{};
        const capacity = request.capacity;
        const requirements = self.sequenceRequirements(capacity) catch |err| {
            if (err == error.SequenceCapacityExceeded) if (request.failure) |failure| {
                failure.limit_name = "sequence_bytes";
                failure.requested = std.math.maxInt(usize);
                failure.bytes = std.math.maxInt(usize);
            };
            return err;
        };
        const bytes = requirements.totalBytes() catch unreachable;
        if (request.dispatches.len > capacity.dispatches) {
            if (request.failure) |failure| failure.* = .{
                .limit_name = "sequence_dispatches",
                .limit = capacity.dispatches,
                .requested = request.dispatches.len,
                .bytes = bytes,
            };
            return error.SequenceCapacityExceeded;
        }
        if (request.dispatches.len == 0) return error.LaunchArgumentMismatch;
        var arguments_used: usize = 0;
        for (request.dispatches, 0..) |dispatch, index| {
            const launch_request = dispatch.launch;
            if (request.failure) |failure| failure.* = .{
                .dispatch_index = index,
                .dispatch_name = dispatch.name,
            };
            if (launch_request.stream != null or launch_request.wait_events.len != 0 or
                launch_request.signal_event != null) return error.LaunchArgumentMismatch;
            if (dispatch.name.len == 0) return error.LaunchArgumentMismatch;
            const arguments = std.math.add(usize, launch_request.buffers.len, launch_request.scalar_arguments.len) catch
                return error.LaunchArgumentMismatch;
            if (arguments > capacity.arguments - arguments_used) {
                if (request.failure) |failure| {
                    failure.limit_name = "sequence_arguments";
                    failure.limit = capacity.arguments;
                    failure.used = arguments_used;
                    failure.requested = arguments;
                    failure.bytes = bytes;
                }
                return error.SequenceCapacityExceeded;
            }
            arguments_used += arguments;
            var scalar_bytes: usize = 0;
            for (launch_request.scalar_arguments) |scalar| scalar_bytes += switch (scalar) {
                .i32, .u32, .f32 => 4,
                .i64, .u64, .f64 => 8,
            };
            if (scalar_bytes > max_sequence_scalar_bytes) {
                if (request.failure) |failure| {
                    failure.limit_name = "max_sequence_scalar_bytes";
                    failure.limit = max_sequence_scalar_bytes;
                    failure.requested = scalar_bytes;
                }
                return error.SequenceCapacityExceeded;
            }
        }
        const caps = try self.queryCapabilities();
        for (request.dispatches, 0..) |dispatch, index| {
            if (request.failure) |failure| failure.* = .{
                .dispatch_index = index,
                .dispatch_name = dispatch.name,
            };
            try self.expectLaunchBackends(dispatch.launch);
            try expectLaunchArgumentCount(dispatch.launch);
            try caps.validateLaunchGeometry(dispatch.launch.geometry);
            try caps.validateStorageBindings(dispatch.launch.buffers, dispatch.launch.binding_failure);
        }
        if (request.failure) |failure| failure.* = .{ .stage = .record };
        const record = self.vtable.record_sequence orelse return error.UnsupportedOperation;
        const sequence = record(self.ptr, request) catch |err| {
            if (err == error.OutOfMemory) if (request.failure) |failure| if (failure.limit_name == null) {
                failure.stage = .record;
                failure.limit_name = "state_reservation";
                failure.bytes = bytes;
            };
            return err;
        };
        if (self.kind) |kind| if (sequence.backend != kind) return error.CapabilityMismatch;
        if (request.failure) |failure| failure.* = .{};
        return sequence;
    }

    pub fn submitSequence(self: BackendHandle, request: SequenceSubmitRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        if (request.failure) |failure| failure.* = .{ .stage = .submit };
        if (self.kind) |kind| if (request.sequence.backend != kind) return error.InvalidArtifact;
        try self.expectSubmitBackends(request.stream, request.wait_events, request.signal_event);
        const caps = try self.queryCapabilities();
        try caps.validateSubmitRuntime(request.stream, request.wait_events, request.signal_event);
        const submit = self.vtable.submit_sequence orelse return error.UnsupportedOperation;
        try submit(self.ptr, request);
        if (request.failure) |failure| failure.* = .{};
    }

    pub fn render(self: BackendHandle, request: RenderRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectRenderPassBackends(request.pass);
        try self.expectSubmitBackends(request.stream, request.wait_events, request.signal_event);
        const caps = try self.queryCapabilities();
        try caps.validateRenderPass(request.pass);
        try caps.validateSubmitRuntime(request.stream, request.wait_events, request.signal_event);

        const render_fn = self.vtable.render orelse return error.UnsupportedOperation;
        return render_fn(self.ptr, request);
    }

    pub fn recordRenderBundle(self: BackendHandle, pass: RenderPass) BackendError!RenderBundle {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectRenderPassBackends(pass);
        const caps = try self.queryCapabilities();
        try caps.validateRenderPass(pass);
        const record = self.vtable.record_render_bundle orelse return error.UnsupportedOperation;
        const bundle = try record(self.ptr, pass);
        if (self.kind) |kind| {
            if (bundle.backend != kind) return error.CapabilityMismatch;
        }
        if (bundle.draw_count != pass.draws.len) return error.RenderFailed;
        return bundle;
    }

    pub fn submitRenderBundle(self: BackendHandle, request: RenderBundleSubmit) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        if (self.kind) |kind| {
            if (request.bundle.backend != kind) return error.RenderArgumentMismatch;
        }
        try self.expectSubmitBackends(request.stream, request.wait_events, request.signal_event);
        const caps = try self.queryCapabilities();
        try caps.validateSubmitRuntime(request.stream, request.wait_events, request.signal_event);
        const submit = self.vtable.submit_render_bundle orelse return error.UnsupportedOperation;
        return submit(self.ptr, request);
    }

    pub fn writeTexture(self: BackendHandle, request: TextureWriteRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectTextureBackend(request.texture);
        try BackendCapabilities.validateTextureTransfer(request.texture, request.mip_level, request.bytes.len, .{ .copy_dst = true });
        const write = self.vtable.write_texture orelse return error.UnsupportedOperation;
        return write(self.ptr, request);
    }

    pub fn readTexture(self: BackendHandle, request: TextureReadRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.readAdmission();
        try self.expectTextureBackend(request.texture);
        try BackendCapabilities.validateTextureTransfer(request.texture, request.mip_level, request.bytes.len, .{ .copy_src = true });
        const read = self.vtable.read_texture orelse return error.UnsupportedOperation;
        return read(self.ptr, request);
    }

    pub fn synchronize(self: BackendHandle, request: SyncRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.readAdmission();
        if (!request.valid()) return error.UnsupportedOperation;
        try self.expectSyncBackends(request);
        const caps = try self.queryCapabilities();
        try caps.validateSyncRuntime(request);
        const sync = self.vtable.synchronize orelse return error.UnsupportedOperation;
        return sync(self.ptr, request);
    }

    pub fn queryEvent(self: BackendHandle, request: EventQueryRequest) BackendError!bool {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.readAdmission();
        try self.expectEventBackend(request.event);
        const caps = try self.queryCapabilities();
        try caps.validateRuntimeRequirements(.{ .events = true });
        const query = self.vtable.query_event orelse return error.UnsupportedOperation;
        return query(self.ptr, request);
    }

    pub fn queryStream(self: BackendHandle, request: StreamQueryRequest) BackendError!bool {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.readAdmission();
        try self.expectStreamBackend(request.stream);
        const caps = try self.queryCapabilities();
        try caps.validateRuntimeRequirements(.{ .streams = true });
        const query = self.vtable.query_stream orelse return error.UnsupportedOperation;
        return query(self.ptr, request);
    }

    pub fn recordEvent(self: BackendHandle, request: EventRecordRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectStreamBackend(request.stream);
        try self.expectEventBackend(request.event);
        const caps = try self.queryCapabilities();
        try caps.validateRuntimeRequirements(.{ .streams = true, .events = true });
        const record = self.vtable.record_event orelse return error.UnsupportedOperation;
        return record(self.ptr, request);
    }

    pub fn waitEvents(self: BackendHandle, request: StreamWaitRequest) BackendError!void {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.rawAdmission();
        try self.expectStreamBackend(request.stream);
        for (request.wait_events) |event| try self.expectEventBackend(event);
        const caps = try self.queryCapabilities();
        try caps.validateRuntimeRequirements(.{ .streams = true, .events = request.wait_events.len != 0 });
        const wait = self.vtable.wait_events orelse return error.UnsupportedOperation;
        if (request.wait_events.len == 0) return;
        return wait(self.ptr, request);
    }

    pub fn elapsedEventNs(self: BackendHandle, request: EventElapsedRequest) BackendError!u64 {
        if (self.vtable.direct_adapter) |get| try get(self.ptr).guard.readAdmission();
        try self.expectEventBackend(request.start);
        try self.expectEventBackend(request.end);
        const caps = try self.queryCapabilities();
        try caps.validateRuntimeRequirements(.{ .events = true });
        const elapsed = self.vtable.elapsed_event_ns orelse return error.UnsupportedOperation;
        return elapsed(self.ptr, request);
    }

    pub fn destroyObject(self: BackendHandle, id: BackendObjectId) void {
        if (self.vtable.destroy_object) |destroy| destroy(self.ptr, id);
    }

    pub fn deinit(self: BackendHandle, allocator: Allocator) void {
        if (self.vtable.deinit) |deinit_fn| deinit_fn(self.ptr, allocator);
    }

    fn expectArtifactBackend(self: BackendHandle, artifact: *const KernelArtifact) BackendError!void {
        const kind = self.kind orelse return;
        if (artifact.backend != kind) return error.CapabilityMismatch;
    }

    fn expectLoadedArtifactBackend(self: BackendHandle, loaded: LoadedArtifact) BackendError!void {
        const kind = self.kind orelse return;
        if (loaded.backend != kind) return error.InvalidArtifact;
    }

    fn expectRenderArtifactBackend(self: BackendHandle, artifact: *const RenderArtifact) BackendError!void {
        const kind = self.kind orelse return;
        if (artifact.backend != kind) return error.CapabilityMismatch;
    }

    fn expectLoadedRenderArtifactBackend(self: BackendHandle, loaded: LoadedRenderArtifact) BackendError!void {
        const kind = self.kind orelse return;
        if (loaded.backend != kind) return error.InvalidRenderArtifact;
    }

    fn expectBufferBackend(self: BackendHandle, handle: BufferHandle) BackendError!void {
        const kind = self.kind orelse return;
        if (handle.backend != kind) return error.InvalidBuffer;
    }

    fn expectSurfaceBackend(self: BackendHandle, handle: SurfaceHandle) BackendError!void {
        const kind = self.kind orelse return;
        if (handle.backend != kind) return error.InvalidSurface;
    }

    fn expectTextureBackend(self: BackendHandle, handle: TextureHandle) BackendError!void {
        const kind = self.kind orelse return;
        if (handle.backend != kind) return error.InvalidTexture;
    }

    fn expectTextureViewBackend(self: BackendHandle, view: TextureView) BackendError!void {
        try self.expectTextureBackend(view.texture);
    }

    fn expectSurfaceFrameBackend(self: BackendHandle, frame: SurfaceFrame) BackendError!void {
        const kind = self.kind orelse return;
        if (frame.backend != kind) return error.InvalidSurfaceFrame;
        try self.expectSurfaceBackend(frame.surface);
        try self.expectTextureBackend(frame.texture);
        try self.expectTextureViewBackend(frame.view);
    }

    fn expectStreamBackend(self: BackendHandle, handle: StreamHandle) BackendError!void {
        const kind = self.kind orelse return;
        if (handle.backend != kind) return error.InvalidStream;
    }

    fn expectEventBackend(self: BackendHandle, handle: EventHandle) BackendError!void {
        const kind = self.kind orelse return;
        if (handle.backend != kind) return error.InvalidEvent;
    }

    fn expectLaunchBackends(self: BackendHandle, request: LaunchRequest) BackendError!void {
        try self.expectArtifactBackend(request.artifact);
        if (request.loaded_artifact) |loaded| {
            try self.expectLoadedArtifactBackend(loaded);
            if (loaded.backend != request.artifact.backend or loaded.format != request.artifact.format) {
                return error.ArtifactIdentityMismatch;
            }
        }
        for (request.buffers) |binding| {
            try self.expectBufferBackend(binding.handle);
        }
        if (request.stream) |stream| try self.expectStreamBackend(stream);
        for (request.wait_events) |event| try self.expectEventBackend(event);
        if (request.signal_event) |event| try self.expectEventBackend(event);
        if (request.argument_order != null) {
            const layout = try @import("root.zig").arguments.Layout.init(
                request.buffers.len,
                request.scalar_arguments.len,
                request.argument_order,
            );
            if (!layout.is_default and !self.vtable.physical_argument_order) return error.UnsupportedOperation;
        }
    }

    fn expectRenderPassBackends(self: BackendHandle, pass: RenderPass) BackendError!void {
        try self.expectTextureViewBackend(pass.color.view);
        if (pass.depth) |depth| try self.expectTextureViewBackend(depth.view);
        for (pass.draws) |draw| {
            try self.expectLoadedRenderArtifactBackend(draw.pipeline);
            if (draw.bindings) |bindings| {
                if (self.kind) |kind| {
                    if (bindings.backend != kind) return error.RenderArgumentMismatch;
                }
            }
            for (draw.vertex_buffers) |range| try self.expectBufferBackend(range.buffer);
            if (draw.index_buffer) |range| try self.expectBufferBackend(range.buffer);
        }
    }

    fn expectSubmitBackends(
        self: BackendHandle,
        stream: ?StreamHandle,
        wait_events: []const EventHandle,
        signal_event: ?EventHandle,
    ) BackendError!void {
        if (stream) |handle| try self.expectStreamBackend(handle);
        for (wait_events) |event| try self.expectEventBackend(event);
        if (signal_event) |event| try self.expectEventBackend(event);
    }

    fn expectLaunchArgumentCount(request: LaunchRequest) BackendError!void {
        const actual = std.math.add(usize, request.buffers.len, request.scalar_arguments.len) catch
            return error.LaunchArgumentMismatch;
        const expected: usize = @intCast(request.artifact.argument_count);
        if (actual != expected) return error.LaunchArgumentMismatch;
    }

    fn expectSyncBackends(self: BackendHandle, request: SyncRequest) BackendError!void {
        switch (request.scope) {
            .default_stream, .device => {},
            .stream => if (request.stream) |stream| try self.expectStreamBackend(stream),
            .event => if (request.event) |event| try self.expectEventBackend(event),
        }
    }
};

fn sameSurfaceExtent(a: SurfaceExtent, b: SurfaceExtent) bool {
    return a.width == b.width and a.height == b.height;
}

fn scissorWithin(scissor: RenderScissor, extent: TextureExtent) bool {
    const right = @as(u64, scissor.x) + scissor.width;
    const bottom = @as(u64, scissor.y) + scissor.height;
    return right <= extent.width and bottom <= extent.height;
}

fn sameTextureExtent(a: TextureExtent, b: TextureExtent) bool {
    return a.width == b.width and a.height == b.height and a.depth == b.depth;
}

fn expectFrameMatchesSurface(frame: SurfaceFrame, surface: SurfaceHandle) BackendError!void {
    if (frame.surface.id != surface.id) return error.InvalidSurfaceFrame;
    if (frame.surface.backend != surface.backend) return error.InvalidSurfaceFrame;
    if (frame.surface.generation != surface.generation) return error.SurfaceFrameExpired;
    if (frame.generation != surface.generation) return error.SurfaceFrameExpired;
    if (!sameSurfaceExtent(frame.surface.extent, surface.extent)) return error.SurfaceFrameExpired;
    if (frame.surface.format != surface.format) return error.SurfaceFrameExpired;
    if (frame.texture.backend != surface.backend) return error.InvalidTexture;
    if (frame.texture.format != surface.format) return error.InvalidTexture;
    if (frame.view.texture.id != frame.texture.id) return error.InvalidTexture;
    if (frame.view.format != frame.texture.format) return error.InvalidTexture;
}

fn expectSurfaceFrameWriteRequest(request: SurfaceFrameWriteRequest) BackendError!void {
    if (request.operations.len == 0) return error.InvalidSurfaceFrame;
    if (!request.frame.texture.usage.copy_dst) return error.InvalidTexture;
    const required_bytes = try textureByteSize(request.frame.texture, 0);
    for (request.operations) |op| switch (op) {
        .clear => |color| if (!color.valid()) return error.InvalidSurfaceFrame,
        .copy_buffer => |buffer| if (buffer.byte_size < required_bytes) return error.InvalidBuffer,
    };
}

fn textureByteSize(texture: TextureHandle, level: u32) BackendError!usize {
    if (!texture.extent.valid()) return error.InvalidTexture;
    if (level >= texture.mip_levels) return error.InvalidTexture;
    const extent = texture.extent.mip(level);
    const width: usize = @intCast(extent.width);
    const height: usize = @intCast(extent.height);
    const depth: usize = @intCast(extent.depth);
    const wh = std.math.mul(usize, width, height) catch return error.InvalidTexture;
    const pixels = std.math.mul(usize, wh, depth) catch return error.InvalidTexture;
    return std.math.mul(usize, pixels, texture.format.texelBytes()) catch return error.InvalidTexture;
}

fn bitForTextureFormat(value: TextureFormat) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForPresentMode(value: PresentMode) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForColorSpace(value: ColorSpace) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForSurfacePlatformKind(value: SurfacePlatformKind) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForRenderArtifactFormat(value: RenderArtifactFormat) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForRenderBlendMode(value: RenderBlendMode) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForRenderPrimitiveTopology(value: RenderPrimitiveTopology) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForRenderVertexFormat(value: RenderVertexFormat) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForRenderBindingKind(value: RenderBindingKind) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn bitForRenderIndexFormat(value: RenderIndexFormat) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

fn renderVertexFormatByteSize(format: RenderVertexFormat) u32 {
    return switch (format) {
        .float32, .uint32 => 4,
        .float32x2, .uint32x2 => 8,
        .float32x3 => 12,
        .float32x4, .uint32x4 => 16,
    };
}

fn dupeOpt(allocator: Allocator, value: ?[]const u8) Allocator.Error!?[]const u8 {
    return if (value) |actual| try dupeString(allocator, actual) else null;
}

fn freeOpt(allocator: Allocator, value: ?[]const u8) void {
    if (value) |actual| freeString(allocator, actual);
}

fn dupeString(allocator: Allocator, value: []const u8) Allocator.Error![]const u8 {
    return try allocator.dupe(u8, value);
}

fn freeString(allocator: Allocator, value: []const u8) void {
    allocator.free(@constCast(value));
}
