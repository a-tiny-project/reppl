const std = @import("std");
const sys = @import("sys");
const driver_mod = @import("gpu_driver").vulkan;
const memory_mod = @import("memory.zig");
const observation = @import("observation.zig");
const cache_mod = @import("cache.zig");
const stream_mod = @import("stream.zig");

pub const Error = driver_mod.Error;
pub const MemoryPreference = memory_mod.Preference;

const Driver = driver_mod.Driver;
const VkInstance = driver_mod.VkInstance;
const VkPhysicalDevice = driver_mod.VkPhysicalDevice;
const VkDevice = driver_mod.VkDevice;
const VkQueue = driver_mod.VkQueue;
const VkQueryPool = driver_mod.VkQueryPool;
const VkPhysicalDeviceMemoryProperties = driver_mod.VkPhysicalDeviceMemoryProperties;
const Stream = stream_mod.Stream;
const Event = stream_mod.Event;

const log = std.log.scoped(.vulkan_runtime);

pub const VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SHADER_FLOAT16_INT8_FEATURES: driver_mod.VkStructureType = 1000082000;

pub const VkPhysicalDeviceShaderFloat16Int8Features = extern struct {
    sType: driver_mod.VkStructureType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SHADER_FLOAT16_INT8_FEATURES,
    pNext: ?*anyopaque = null,
    shaderFloat16: driver_mod.VkBool32 = driver_mod.VK_FALSE,
    shaderInt8: driver_mod.VkBool32 = driver_mod.VK_FALSE,
};

pub const NarrowFeatureStructSupport = struct {
    shader_f16_i8: bool,
    storage8: bool,
    storage16: bool,
};

pub const NarrowFeatureStructs = struct {
    shader_f16_i8: VkPhysicalDeviceShaderFloat16Int8Features,
    storage16: driver_mod.VkPhysicalDevice16BitStorageFeatures,
    storage8: driver_mod.VkPhysicalDevice8BitStorageFeatures,

    pub fn init() NarrowFeatureStructs {
        return .{
            .shader_f16_i8 = .{
                .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SHADER_FLOAT16_INT8_FEATURES,
                .pNext = null,
                .shaderFloat16 = driver_mod.VK_FALSE,
                .shaderInt8 = driver_mod.VK_FALSE,
            },
            .storage16 = .{
                .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_16BIT_STORAGE_FEATURES,
                .pNext = null,
                .storageBuffer16BitAccess = driver_mod.VK_FALSE,
                .uniformAndStorageBuffer16BitAccess = driver_mod.VK_FALSE,
                .storagePushConstant16 = driver_mod.VK_FALSE,
                .storageInputOutput16 = driver_mod.VK_FALSE,
            },
            .storage8 = .{
                .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_8BIT_STORAGE_FEATURES,
                .pNext = null,
                .storageBuffer8BitAccess = driver_mod.VK_FALSE,
                .uniformAndStorageBuffer8BitAccess = driver_mod.VK_FALSE,
                .storagePushConstant8 = driver_mod.VK_FALSE,
            },
        };
    }

    pub fn chain(self: *NarrowFeatureStructs, support: NarrowFeatureStructSupport) ?*anyopaque {
        var next: ?*anyopaque = null;
        if (support.storage8) {
            self.storage8.pNext = next;
            next = @ptrCast(&self.storage8);
        }
        if (support.storage16) {
            self.storage16.pNext = next;
            next = @ptrCast(&self.storage16);
        }
        if (support.shader_f16_i8) {
            self.shader_f16_i8.pNext = next;
            next = @ptrCast(&self.shader_f16_i8);
        }
        return next;
    }
};

pub const Device = struct {
    _physical: VkPhysicalDevice,
    _api_version: u32 = 0,
    _queue_family_index: u32 = 0,
    _graphics: bool = false,
    _render_node: ?sys.drm.DeviceNumber = null,
    _name_buf: [driver_mod.VK_MAX_PHYSICAL_DEVICE_NAME_SIZE]u8 = @as([driver_mod.VK_MAX_PHYSICAL_DEVICE_NAME_SIZE]u8, @splat(0)),
    _name_len: usize = 0,

    pub fn name(self: *const Device) []const u8 {
        return self._name_buf[0..self._name_len];
    }

    pub fn apiVersion(self: *const Device) u32 {
        return self._api_version;
    }

    pub fn queueFamilyIndex(self: *const Device) u32 {
        return self._queue_family_index;
    }

    pub fn graphics(self: *const Device) bool {
        return self._graphics;
    }

    pub fn dmabufRenderNode(self: *const Device) ?sys.drm.DeviceNumber {
        return self._render_node;
    }
};

const dmabuf_extensions = [_][*:0]const u8{
    driver_mod.VK_EXT_IMAGE_DRM_FORMAT_MODIFIER_EXTENSION_NAME,
    driver_mod.VK_KHR_EXTERNAL_MEMORY_FD_EXTENSION_NAME,
    driver_mod.VK_EXT_EXTERNAL_MEMORY_DMA_BUF_EXTENSION_NAME,
    driver_mod.VK_KHR_EXTERNAL_SEMAPHORE_FD_EXTENSION_NAME,
    driver_mod.VK_EXT_QUEUE_FAMILY_FOREIGN_EXTENSION_NAME,
    driver_mod.VK_EXT_PHYSICAL_DEVICE_DRM_EXTENSION_NAME,
};

fn renderNode(drv: *const Driver, allocator: std.mem.Allocator, phys: VkPhysicalDevice) Error!?sys.drm.DeviceNumber {
    for (dmabuf_extensions) |extension| {
        if (!try deviceHasExtension(drv, allocator, phys, std.mem.span(extension))) return null;
    }
    var drm_properties = driver_mod.VkPhysicalDeviceDrmPropertiesEXT{};
    var properties = driver_mod.VkPhysicalDeviceProperties2{
        .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
        .pNext = @ptrCast(&drm_properties),
        .properties = undefined,
    };
    drv.vkGetPhysicalDeviceProperties2(phys, &properties);
    if (drm_properties.hasRender != driver_mod.VK_TRUE) return null;
    return .{ .major = @intCast(drm_properties.renderMajor), .minor = @intCast(drm_properties.renderMinor) };
}

pub const Runtime = struct {
    observer: ?*observation.AllocationObservation = null,
    allocator: std.mem.Allocator,
    device: Device,
    _driver: Driver,
    _instance: VkInstance,
    _physical_device: VkPhysicalDevice,
    _logical_device: VkDevice,
    _queue: VkQueue,
    _memory: memory_mod.Pool,
    _timestamp_period_ns: f32,
    _max_storage_binding_bytes: u64,
    _depth_bias_clamp: bool = false,
    _sampler_anisotropy: bool = false,
    _queue_timestamp_valid_bits: u32,
    _default_stream_cached: ?*Stream,
    _live_streams: std.AutoHashMapUnmanaged(*Stream, void),
    _shader_cache: cache_mod.ShaderModuleCache,
    _pipeline_layout_cache: cache_mod.PipelineLayoutCache,

    pub const Caps = struct {
        max_storage_binding_bytes: u64 = 0,
        shader_float16: bool,
        shader_float64: bool,
        shader_int8: bool,
        shader_int16: bool,
        shader_int64: bool,
        storage_buffer8: bool,
        storage_buffer16: bool,
        subgroup_size: u32,
        subgroup_supported_stages: driver_mod.VkShaderStageFlags = 0,
        subgroup_supported_operations: driver_mod.VkSubgroupFeatureFlags = 0,
        vendor_id: u32,
        vendor_name: []const u8,
    };

    pub const InitOptions = struct {
        application_name: ?[*:0]const u8 = null,
        observer: ?*observation.AllocationObservation = null,
    };

    pub fn init(allocator: std.mem.Allocator, device_ordinal: i32) Error!Runtime {
        return initWith(allocator, device_ordinal, .{});
    }

    pub fn initWith(allocator: std.mem.Allocator, device_ordinal: i32, options: InitOptions) Error!Runtime {
        const observer = options.observer;
        var drv = try Driver.open(allocator);
        errdefer drv.close();

        const app_info = driver_mod.VkApplicationInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_APPLICATION_INFO,
            .pNext = null,
            .pApplicationName = options.application_name,
            .applicationVersion = 0,
            .pEngineName = "gpu",
            .engineVersion = 0,
            .apiVersion = driver_mod.VK_API_VERSION_1_3,
        };
        const instance_ci = driver_mod.VkInstanceCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .pApplicationInfo = &app_info,
            .enabledLayerCount = 0,
            .ppEnabledLayerNames = null,
            .enabledExtensionCount = 0,
            .ppEnabledExtensionNames = null,
        };
        var instance: VkInstance = null;
        try observation.result(observer, .instance, 0, drv.fromResult(drv.vkCreateInstance(&instance_ci, null, &instance)));
        errdefer if (destroyInstanceSafe(&drv, instance)) observation.release(observer, .instance, 0, true);

        try drv.loadInstanceFunctions(instance);

        var phys_count: u32 = 0;
        try drv.fromResult(drv.vkEnumeratePhysicalDevices(instance, &phys_count, null));
        if (phys_count == 0) return Error.NoDevice;
        if (device_ordinal < 0 or @as(u32, @intCast(device_ordinal)) >= phys_count) {
            return Error.InvalidDevice;
        }

        const phys_devs = allocator.alloc(VkPhysicalDevice, phys_count) catch return Error.OutOfHostMemory;
        defer allocator.free(phys_devs);
        try drv.fromResult(drv.vkEnumeratePhysicalDevices(instance, &phys_count, phys_devs.ptr));

        const selected_phys = phys_devs[@as(usize, @intCast(device_ordinal))];

        var props: driver_mod.VkPhysicalDeviceProperties = undefined;
        drv.vkGetPhysicalDeviceProperties(selected_phys, &props);
        if (props.apiVersion < driver_mod.VK_API_VERSION_1_3) return Error.IncompatibleDriver;

        const has_timeline_ext = try deviceHasExtension(
            &drv,
            allocator,
            selected_phys,
            driver_mod.VK_KHR_TIMELINE_SEMAPHORE_EXTENSION_NAME,
        );
        const has_core_11 = props.apiVersion >= driver_mod.VK_API_VERSION_1_1;
        const has_core_12 = props.apiVersion >= driver_mod.VK_API_VERSION_1_2;
        if (!has_timeline_ext and !has_core_12) {
            log.warn(
                "physical device apiVersion {d} lacks VK_KHR_timeline_semaphore and < 1.2 core",
                .{props.apiVersion},
            );
            return Error.TimelineSemaphoreUnavailable;
        }

        const narrow_support = try queryNarrowFeatureStructSupport(
            &drv,
            allocator,
            selected_phys,
            props.apiVersion,
        );
        var available_narrow = NarrowFeatureStructs.init();
        const query_narrow_chain = available_narrow.chain(narrow_support);
        var timeline_features = driver_mod.VkPhysicalDeviceTimelineSemaphoreFeatures{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_TIMELINE_SEMAPHORE_FEATURES,
            .pNext = query_narrow_chain,
            .timelineSemaphore = driver_mod.VK_FALSE,
        };
        var core13_features = driver_mod.VkPhysicalDeviceVulkan13Features{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES,
            .pNext = @ptrCast(&timeline_features),
        };
        var features2 = driver_mod.VkPhysicalDeviceFeatures2{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2,
            .pNext = @ptrCast(&core13_features),
            .features = std.mem.zeroes(driver_mod.VkPhysicalDeviceFeatures),
        };
        drv.vkGetPhysicalDeviceFeatures2(selected_phys, &features2);
        if (timeline_features.timelineSemaphore != driver_mod.VK_TRUE) {
            log.warn("physical device advertises timeline extension/core but feature is VK_FALSE", .{});
            return Error.TimelineSemaphoreUnavailable;
        }
        if (core13_features.synchronization2 != driver_mod.VK_TRUE or
            core13_features.dynamicRendering != driver_mod.VK_TRUE)
        {
            log.warn("physical device reports Vulkan 1.3 without synchronization2 or dynamicRendering", .{});
            return Error.FeatureNotPresent;
        }

        const queue_selection = try selectQueueFamily(&drv, allocator, selected_phys);

        const queue_priority: f32 = 1.0;
        const queue_ci = driver_mod.VkDeviceQueueCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .queueFamilyIndex = queue_selection.index,
            .queueCount = 1,
            .pQueuePriorities = @ptrCast(&queue_priority),
        };

        var enable_timeline = driver_mod.VkPhysicalDeviceTimelineSemaphoreFeatures{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_TIMELINE_SEMAPHORE_FEATURES,
            .pNext = null,
            .timelineSemaphore = driver_mod.VK_TRUE,
        };
        var enable_features = std.mem.zeroes(driver_mod.VkPhysicalDeviceFeatures);
        enable_features.shaderInt16 = features2.features.shaderInt16;
        enable_features.shaderFloat64 = features2.features.shaderFloat64;
        enable_features.shaderInt64 = features2.features.shaderInt64;
        enable_features.depthBiasClamp = features2.features.depthBiasClamp;
        enable_features.samplerAnisotropy = features2.features.samplerAnisotropy;
        var enable_narrow = NarrowFeatureStructs.init();
        enable_narrow.shader_f16_i8.shaderFloat16 = available_narrow.shader_f16_i8.shaderFloat16;
        enable_narrow.shader_f16_i8.shaderInt8 = available_narrow.shader_f16_i8.shaderInt8;
        enable_narrow.storage16.storageBuffer16BitAccess = available_narrow.storage16.storageBuffer16BitAccess;
        enable_narrow.storage8.storageBuffer8BitAccess = available_narrow.storage8.storageBuffer8BitAccess;
        const enable_narrow_support = NarrowFeatureStructSupport{
            .shader_f16_i8 = has_core_12 or (narrow_support.shader_f16_i8 and (enable_narrow.shader_f16_i8.shaderFloat16 == driver_mod.VK_TRUE or enable_narrow.shader_f16_i8.shaderInt8 == driver_mod.VK_TRUE)),
            .storage8 = has_core_12 or (narrow_support.storage8 and enable_narrow.storage8.storageBuffer8BitAccess == driver_mod.VK_TRUE),
            .storage16 = has_core_11 or (narrow_support.storage16 and enable_narrow.storage16.storageBuffer16BitAccess == driver_mod.VK_TRUE),
        };
        var enable_core13 = driver_mod.VkPhysicalDeviceVulkan13Features{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES,
            .pNext = enable_narrow.chain(enable_narrow_support),
            .synchronization2 = driver_mod.VK_TRUE,
            .dynamicRendering = driver_mod.VK_TRUE,
        };
        enable_timeline.pNext = @ptrCast(&enable_core13);
        const wants_ext = !has_core_12 and has_timeline_ext;
        const render_node = try renderNode(&drv, allocator, selected_phys);
        var ext_names: [4 + dmabuf_extensions.len][*:0]const u8 = undefined;
        var ext_count: usize = 0;
        if (wants_ext) {
            ext_names[ext_count] = driver_mod.VK_KHR_TIMELINE_SEMAPHORE_EXTENSION_NAME;
            ext_count += 1;
        }
        if (!has_core_12 and enable_narrow_support.shader_f16_i8) {
            ext_names[ext_count] = driver_mod.VK_KHR_SHADER_FLOAT16_INT8_EXTENSION_NAME;
            ext_count += 1;
        }
        if (!has_core_12 and enable_narrow_support.storage8) {
            ext_names[ext_count] = driver_mod.VK_KHR_8BIT_STORAGE_EXTENSION_NAME;
            ext_count += 1;
        }
        if (!has_core_11 and enable_narrow_support.storage16) {
            ext_names[ext_count] = driver_mod.VK_KHR_16BIT_STORAGE_EXTENSION_NAME;
            ext_count += 1;
        }
        if (render_node != null) {
            @memcpy(ext_names[ext_count..][0..dmabuf_extensions.len], &dmabuf_extensions);
            ext_count += dmabuf_extensions.len;
        }

        const device_ci = driver_mod.VkDeviceCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
            .pNext = @ptrCast(&enable_timeline),
            .flags = 0,
            .queueCreateInfoCount = 1,
            .pQueueCreateInfos = @ptrCast(&queue_ci),
            .enabledLayerCount = 0,
            .ppEnabledLayerNames = null,
            .enabledExtensionCount = @intCast(ext_count),
            .ppEnabledExtensionNames = @ptrCast(&ext_names),
            .pEnabledFeatures = @ptrCast(&enable_features),
        };
        var logical: VkDevice = null;
        try observation.result(observer, .device, 0, drv.fromResult(drv.vkCreateDevice(selected_phys, &device_ci, null, &logical)));
        errdefer if (destroyDeviceSafe(&drv, logical)) observation.release(observer, .device, 0, true);

        try drv.loadDeviceFunctions(logical);
        if (render_node != null) try drv.loadDmabufFunctions(logical);

        var queue: VkQueue = null;
        drv.vkGetDeviceQueue(logical, queue_selection.index, 0, &queue);

        var memory_properties: VkPhysicalDeviceMemoryProperties = undefined;
        drv.vkGetPhysicalDeviceMemoryProperties(selected_phys, &memory_properties);
        if (!memory_mod.hostVisibleMemoryAvailable(memory_properties)) {
            log.warn("physical device exposes no HOST_VISIBLE memory type", .{});
            return Error.InitializationFailed;
        }

        var dev = Device{
            ._physical = selected_phys,
            ._api_version = props.apiVersion,
            ._queue_family_index = queue_selection.index,
            ._graphics = queue_selection.graphics,
            ._render_node = render_node,
        };
        const name_raw = std.mem.sliceTo(props.deviceName[0..], 0);
        const name_copy_len = @min(name_raw.len, dev._name_buf.len);
        @memcpy(dev._name_buf[0..name_copy_len], name_raw[0..name_copy_len]);
        dev._name_len = name_copy_len;

        return .{
            .allocator = allocator,
            .device = dev,
            ._driver = drv,
            ._instance = instance,
            ._physical_device = selected_phys,
            ._logical_device = logical,
            ._queue = queue,
            ._memory = blk: {
                var pool = memory_mod.Pool.init(allocator, memory_properties, props.limits.nonCoherentAtomSize);
                pool.observer = observer;
                break :blk pool;
            },
            .observer = observer,
            ._timestamp_period_ns = props.limits.timestampPeriod,
            ._max_storage_binding_bytes = props.limits.maxStorageBufferRange,
            ._depth_bias_clamp = enable_features.depthBiasClamp == driver_mod.VK_TRUE,
            ._sampler_anisotropy = enable_features.samplerAnisotropy == driver_mod.VK_TRUE,
            ._queue_timestamp_valid_bits = queue_selection.timestamp_valid_bits,
            ._default_stream_cached = null,
            ._live_streams = .{},
            ._shader_cache = .{},
            ._pipeline_layout_cache = .{},
        };
    }

    pub fn deinit(self: *Runtime) void {
        if (self._live_streams.count() != 0) {
            std.debug.panic(
                "vulkan.Runtime.deinit: {d} caller-created stream(s) still live",
                .{self._live_streams.count()},
            );
        }
        self._live_streams.deinit(self.allocator);
        if (self._default_stream_cached) |s| {
            stream_mod.releaseStreamResources(self, s);
            self.allocator.destroy(s);
        }
        self._shader_cache.deinit(self);
        self._pipeline_layout_cache.deinit(self);
        self._memory.deinit(&self._driver, self._logical_device);
        if (destroyDeviceSafe(&self._driver, self._logical_device)) observation.release(self.observer, .device, 0, false);
        if (destroyInstanceSafe(&self._driver, self._instance)) observation.release(self.observer, .instance, 0, false);
        self._driver.close();
        self.* = undefined;
    }

    pub fn synchronize(self: *Runtime) Error!void {
        try self._driver.fromResult(self._driver.vkDeviceWaitIdle(self._logical_device));
    }

    pub fn defaultStream(self: *Runtime) Error!*Stream {
        if (self._default_stream_cached) |s| return s;
        const s = self.allocator.create(Stream) catch return Error.OutOfHostMemory;
        errdefer self.allocator.destroy(s);
        s.* = .{
            ._runtime = self,
            ._command_pool = null,
            ._semaphore = null,
            .counter = 0,
            .is_default = true,
            .poisoned = false,
            ._descriptor_pool = null,
        };
        try stream_mod.createStreamResources(self, s);
        self._default_stream_cached = s;
        return s;
    }

    pub fn createStream(self: *Runtime) Error!*Stream {
        const stream = self.allocator.create(Stream) catch return Error.OutOfHostMemory;
        errdefer self.allocator.destroy(stream);

        stream.* = .{
            ._runtime = self,
            ._command_pool = null,
            ._semaphore = null,
            .counter = 0,
            .is_default = false,
            .poisoned = false,
            ._descriptor_pool = null,
        };
        try stream_mod.createStreamResources(self, stream);
        errdefer stream_mod.releaseStreamResources(self, stream);

        self._live_streams.put(self.allocator, stream, {}) catch return Error.OutOfHostMemory;
        return stream;
    }

    pub fn destroyStream(self: *Runtime, stream: *Stream) void {
        std.debug.assert(!stream.is_default);
        if (self._live_streams.remove(stream)) {
            stream_mod.releaseStreamResources(self, stream);
            self.allocator.destroy(stream);
        } else {
            std.debug.panic("vulkan.Runtime.destroyStream: unknown stream {*}", .{stream});
        }
    }

    pub fn createEvent(self: *Runtime) Error!*Event {
        const event = self.allocator.create(Event) catch return Error.OutOfHostMemory;
        errdefer self.allocator.destroy(event);
        var query_pool: VkQueryPool = 0;
        if (self._queue_timestamp_valid_bits != 0 and self._timestamp_period_ns > 0) {
            const query_ci = driver_mod.VkQueryPoolCreateInfo{
                .sType = driver_mod.VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
                .pNext = null,
                .flags = 0,
                .queryType = driver_mod.VK_QUERY_TYPE_TIMESTAMP,
                .queryCount = 1,
                .pipelineStatistics = 0,
            };
            try observation.result(self.observer, .query_pool, 0, self._driver.fromResult(self._driver.vkCreateQueryPool(
                self._logical_device,
                &query_ci,
                null,
                &query_pool,
            )));
        }
        event.* = .{
            ._runtime = self,
            ._semaphore = null,
            ._query_pool = query_pool,
            .value = 0,
            .recorded = false,
            .timestamp_recorded = false,
        };
        return event;
    }

    pub fn destroyEvent(self: *Runtime, event: *Event) void {
        if (event._query_pool != 0) {
            self._driver.vkDestroyQueryPool(self._logical_device, event._query_pool, null);
            observation.release(self.observer, .query_pool, 0, false);
        }
        self.allocator.destroy(event);
    }

    pub fn queryCapabilities(self: *Runtime) Error!Caps {
        const drv = &self._driver;
        const feature_support = try queryNarrowFeatureStructSupport(
            drv,
            self.allocator,
            self._physical_device,
            self.device.apiVersion(),
        );
        var narrow_features = NarrowFeatureStructs.init();
        var features2 = driver_mod.VkPhysicalDeviceFeatures2{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2,
            .pNext = narrow_features.chain(feature_support),
            .features = std.mem.zeroes(driver_mod.VkPhysicalDeviceFeatures),
        };
        drv.vkGetPhysicalDeviceFeatures2(self._physical_device, &features2);

        var subgroup_props = driver_mod.VkPhysicalDeviceSubgroupProperties{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES,
            .pNext = null,
            .subgroupSize = 0,
            .supportedStages = 0,
            .supportedOperations = 0,
            .quadOperationsInAllStages = driver_mod.VK_FALSE,
        };
        var props = driver_mod.VkPhysicalDeviceProperties2{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
            .pNext = @ptrCast(&subgroup_props),
            .properties = undefined,
        };
        drv.vkGetPhysicalDeviceProperties2(self._physical_device, &props);

        return .{
            .max_storage_binding_bytes = props.properties.limits.maxStorageBufferRange,
            .shader_float16 = narrow_features.shader_f16_i8.shaderFloat16 == driver_mod.VK_TRUE,
            .shader_float64 = features2.features.shaderFloat64 == driver_mod.VK_TRUE,
            .shader_int8 = narrow_features.shader_f16_i8.shaderInt8 == driver_mod.VK_TRUE,
            .shader_int16 = features2.features.shaderInt16 == driver_mod.VK_TRUE,
            .shader_int64 = features2.features.shaderInt64 == driver_mod.VK_TRUE,
            .storage_buffer8 = narrow_features.storage8.storageBuffer8BitAccess == driver_mod.VK_TRUE,
            .storage_buffer16 = narrow_features.storage16.storageBuffer16BitAccess == driver_mod.VK_TRUE,
            .subgroup_size = subgroup_props.subgroupSize,
            .subgroup_supported_stages = subgroup_props.supportedStages,
            .subgroup_supported_operations = subgroup_props.supportedOperations,
            .vendor_id = props.properties.vendorID,
            .vendor_name = self.device.name(),
        };
    }

    pub fn hostSignalStream(self: *Runtime, stream: *Stream, value: u64) Error!void {
        const signal_info = driver_mod.VkSemaphoreSignalInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_SEMAPHORE_SIGNAL_INFO,
            .pNext = null,
            .semaphore = stream._semaphore,
            .value = value,
        };
        try self._driver.fromResult(self._driver.vkSignalSemaphore(self._logical_device, &signal_info));
    }
};

pub fn queryNarrowFeatureStructSupport(
    drv: *const Driver,
    allocator: std.mem.Allocator,
    phys: VkPhysicalDevice,
    api_version: u32,
) Error!NarrowFeatureStructSupport {
    const has_core_11 = api_version >= driver_mod.VK_API_VERSION_1_1;
    const has_core_12 = api_version >= driver_mod.VK_API_VERSION_1_2;
    return .{
        .shader_f16_i8 = has_core_12 or try deviceHasExtension(
            drv,
            allocator,
            phys,
            driver_mod.VK_KHR_SHADER_FLOAT16_INT8_EXTENSION_NAME,
        ),
        .storage8 = has_core_12 or try deviceHasExtension(
            drv,
            allocator,
            phys,
            driver_mod.VK_KHR_8BIT_STORAGE_EXTENSION_NAME,
        ),
        .storage16 = has_core_11 or try deviceHasExtension(
            drv,
            allocator,
            phys,
            driver_mod.VK_KHR_16BIT_STORAGE_EXTENSION_NAME,
        ),
    };
}

pub fn requireFp16(caps: Runtime.Caps) error{Fp16Unavailable}!void {
    if (!caps.shader_float16) return error.Fp16Unavailable;
}

pub fn deviceHasExtension(
    drv: *const Driver,
    allocator: std.mem.Allocator,
    phys: VkPhysicalDevice,
    name: []const u8,
) Error!bool {
    var count: u32 = 0;
    try drv.fromResult(drv.vkEnumerateDeviceExtensionProperties(phys, null, &count, null));
    if (count == 0) return false;

    const exts = allocator.alloc(driver_mod.VkExtensionProperties, count) catch return Error.OutOfHostMemory;
    defer allocator.free(exts);
    try drv.fromResult(drv.vkEnumerateDeviceExtensionProperties(phys, null, &count, exts.ptr));

    for (exts) |*ext| {
        if (std.mem.eql(u8, ext.name(), name)) {
            return true;
        }
    }
    return false;
}

const QueueFamilySelection = struct {
    index: u32,
    timestamp_valid_bits: u32,
    graphics: bool,
};

fn selectQueueFamily(
    drv: *const Driver,
    allocator: std.mem.Allocator,
    phys: VkPhysicalDevice,
) Error!QueueFamilySelection {
    var count: u32 = 0;
    drv.vkGetPhysicalDeviceQueueFamilyProperties(phys, &count, null);
    if (count == 0) return Error.NoDevice;

    const qfams = allocator.alloc(driver_mod.VkQueueFamilyProperties, count) catch return Error.OutOfHostMemory;
    defer allocator.free(qfams);
    drv.vkGetPhysicalDeviceQueueFamilyProperties(phys, &count, qfams.ptr);

    const both = driver_mod.VK_QUEUE_COMPUTE_BIT | driver_mod.VK_QUEUE_GRAPHICS_BIT;
    var compute_only: ?QueueFamilySelection = null;
    for (qfams, 0..) |*qf, i| {
        if (qf.queueCount == 0) continue;
        if ((qf.queueFlags & both) == both) {
            return .{
                .index = @intCast(i),
                .timestamp_valid_bits = qf.timestampValidBits,
                .graphics = true,
            };
        }
        if ((qf.queueFlags & driver_mod.VK_QUEUE_COMPUTE_BIT) != 0 and compute_only == null) {
            compute_only = .{
                .index = @intCast(i),
                .timestamp_valid_bits = qf.timestampValidBits,
                .graphics = false,
            };
        }
    }
    return compute_only orelse Error.NoDevice;
}

pub fn destroyInstanceSafe(drv: *Driver, instance: VkInstance) bool {
    if (instance == null) return false;
    drv.loadInstanceFunctions(instance) catch |err| {
        log.warn("vulkan: late-load of phase-2 fns for destroy failed: {s}", .{@errorName(err)});
        return false;
    };
    drv.vkDestroyInstance(instance, null);
    return true;
}

fn destroyDeviceSafe(drv: *Driver, device: VkDevice) bool {
    if (device == null) return false;
    drv.loadDeviceFunctions(device) catch |err| {
        log.warn("vulkan: late-load of phase-3 fns for destroy failed: {s}", .{@errorName(err)});
        return false;
    };
    drv.vkDestroyDevice(device, null);
    return true;
}
