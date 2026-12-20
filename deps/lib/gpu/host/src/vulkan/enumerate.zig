const std = @import("std");
const builtin = @import("builtin");
const gpu_abi = @import("gpu_abi");
const driver_mod = @import("gpu_driver").vulkan;
const gpu_core = @import("gpu_core");
const broker_mod = @import("../broker/root.zig");
const device_mod = @import("device.zig");
const capabilities = @import("capabilities.zig");

const vk_memory_heap_device_local_bit: u32 = 1;
const vk_physical_device_type_integrated_gpu: u32 = 1;
const vk_physical_device_type_discrete_gpu: u32 = 2;
const vk_physical_device_type_virtual_gpu: u32 = 3;
const vk_physical_device_type_cpu: u32 = 4;

fn memoryKindFromVulkan(device_type: u32, mem_props: driver_mod.VkPhysicalDeviceMemoryProperties) gpu_abi.DeviceMemoryKind {
    return switch (device_type) {
        vk_physical_device_type_integrated_gpu => .unified,
        vk_physical_device_type_discrete_gpu, vk_physical_device_type_virtual_gpu => .discrete,
        vk_physical_device_type_cpu => .host_shared,
        else => blk: {
            const count = @min(@as(usize, mem_props.memoryHeapCount), mem_props.memoryHeaps.len);
            for (mem_props.memoryHeaps[0..count]) |heap| {
                if ((heap.flags & vk_memory_heap_device_local_bit) != 0) break :blk .discrete;
            }
            break :blk .host_shared;
        },
    };
}

fn totalMemoryBytesFromVulkan(mem_props: driver_mod.VkPhysicalDeviceMemoryProperties) u64 {
    const count = @min(@as(usize, mem_props.memoryHeapCount), mem_props.memoryHeaps.len);
    var device_local_total: u64 = 0;
    var all_total: u64 = 0;
    for (mem_props.memoryHeaps[0..count]) |heap| {
        all_total +|= heap.size;
        if ((heap.flags & vk_memory_heap_device_local_bit) != 0) {
            device_local_total +|= heap.size;
        }
    }
    return if (device_local_total != 0) device_local_total else all_total;
}

fn hasVulkanComputeQueue(drv: *const driver_mod.Driver, phys: driver_mod.VkPhysicalDevice) bool {
    var count: u32 = 0;
    drv.vkGetPhysicalDeviceQueueFamilyProperties(phys, &count, null);
    if (count == 0) return false;
    var families: [32]driver_mod.VkQueueFamilyProperties = undefined;
    var capped: u32 = @min(count, @as(u32, families.len));
    drv.vkGetPhysicalDeviceQueueFamilyProperties(phys, &capped, &families);
    for (families[0..capped]) |family| {
        if (family.queueCount > 0 and (family.queueFlags & driver_mod.VK_QUEUE_COMPUTE_BIT) != 0) {
            return true;
        }
    }
    return false;
}

pub fn enumerateNativeDevices(out: []gpu_abi.DeviceDescriptor) gpu_core.enumerate.DeviceEnumeration {
    if (comptime !builtin.link_libc) return .{};

    var empty: [0]u8 = .{};
    var fixed = std.heap.FixedBufferAllocator.init(&empty);
    var drv = driver_mod.Driver.open(fixed.allocator()) catch return .{};
    defer drv.close();

    const app_info = driver_mod.VkApplicationInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_APPLICATION_INFO,
        .pNext = null,
        .pApplicationName = "tiny-gpu-probe",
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
    var instance: driver_mod.VkInstance = null;
    if (drv.vkCreateInstance(&instance_ci, null, &instance) != .success or instance == null) {
        return .{};
    }
    defer _ = device_mod.destroyInstanceSafe(&drv, instance);

    drv.loadInstanceFunctions(instance) catch return .{};

    var phys_count: u32 = 0;
    if (drv.vkEnumeratePhysicalDevices(instance, &phys_count, null) != .success or phys_count == 0) {
        return .{};
    }

    var phys_devs: [gpu_core.enumerate.max_enumerated_devices]driver_mod.VkPhysicalDevice = undefined;
    var capped: u32 = @min(phys_count, @as(u32, phys_devs.len));
    const enum_res = drv.vkEnumeratePhysicalDevices(instance, &capped, &phys_devs);
    if (enum_res != .success and enum_res != .incomplete) return .{};

    var result: gpu_core.enumerate.DeviceEnumeration = .{};
    for (phys_devs[0..capped], 0..) |phys, idx| {
        var base_props: driver_mod.VkPhysicalDeviceProperties = undefined;
        drv.vkGetPhysicalDeviceProperties(phys, &base_props);
        if (base_props.apiVersion < driver_mod.VK_API_VERSION_1_3) continue;
        if (!hasVulkanComputeQueue(&drv, phys)) continue;

        var narrow = device_mod.NarrowFeatureStructs.init();
        var timeline_features = driver_mod.VkPhysicalDeviceTimelineSemaphoreFeatures{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_TIMELINE_SEMAPHORE_FEATURES,
            .pNext = narrow.chain(.{ .shader_f16_i8 = true, .storage8 = true, .storage16 = true }),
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
        drv.vkGetPhysicalDeviceFeatures2(phys, &features2);

        if (timeline_features.timelineSemaphore != driver_mod.VK_TRUE) continue;
        if (core13_features.synchronization2 != driver_mod.VK_TRUE or
            core13_features.dynamicRendering != driver_mod.VK_TRUE) continue;

        var subgroup_props = driver_mod.VkPhysicalDeviceSubgroupProperties{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES,
            .pNext = null,
            .subgroupSize = 0,
            .supportedStages = 0,
            .supportedOperations = 0,
            .quadOperationsInAllStages = driver_mod.VK_FALSE,
        };
        var props2 = driver_mod.VkPhysicalDeviceProperties2{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
            .pNext = @ptrCast(&subgroup_props),
            .properties = undefined,
        };
        drv.vkGetPhysicalDeviceProperties2(phys, &props2);

        var mem_props: driver_mod.VkPhysicalDeviceMemoryProperties = undefined;
        drv.vkGetPhysicalDeviceMemoryProperties(phys, &mem_props);

        const raw_name_len = std.mem.indexOfScalar(u8, &props2.properties.deviceName, 0) orelse props2.properties.deviceName.len;
        const raw_name = props2.properties.deviceName[0..raw_name_len];
        const runtime_caps: device_mod.Runtime.Caps = .{
            .max_storage_binding_bytes = props2.properties.limits.maxStorageBufferRange,
            .shader_float16 = narrow.shader_f16_i8.shaderFloat16 == driver_mod.VK_TRUE,
            .shader_float64 = features2.features.shaderFloat64 == driver_mod.VK_TRUE,
            .shader_int8 = narrow.shader_f16_i8.shaderInt8 == driver_mod.VK_TRUE,
            .shader_int16 = features2.features.shaderInt16 == driver_mod.VK_TRUE,
            .shader_int64 = features2.features.shaderInt64 == driver_mod.VK_TRUE,
            .storage_buffer8 = narrow.storage8.storageBuffer8BitAccess == driver_mod.VK_TRUE,
            .storage_buffer16 = narrow.storage16.storageBuffer16BitAccess == driver_mod.VK_TRUE,
            .subgroup_size = subgroup_props.subgroupSize,
            .subgroup_supported_stages = subgroup_props.supportedStages,
            .subgroup_supported_operations = subgroup_props.supportedOperations,
            .vendor_id = props2.properties.vendorID,
            .vendor_name = raw_name,
        };
        const caps = capabilities.capabilitiesFrom(runtime_caps, true);
        const profile = caps.defaultTargetProfile(.exact) catch gpu_abi.TargetProfile.offline(.vulkan, .vulkan_spirv);
        const device_name = if (raw_name.len != 0)
            gpu_abi.DeviceName.initSanitized(raw_name)
        else
            gpu_abi.DeviceName.init("vulkan");

        if (result.written < out.len) {
            out[result.written] = .{
                .backend_kind = .vulkan,
                .ordinal = @intCast(idx),
                .target_profile = profile,
                .memory_kind = memoryKindFromVulkan(props2.properties.deviceType, mem_props),
                .total_memory_bytes = totalMemoryBytesFromVulkan(mem_props),
                .available_memory_bytes = null,
                .direct_submission = false,
                .device_name = device_name,
            };
            result.written += 1;
        }
        result.total += 1;
    }

    return result;
}

pub fn enumerateDevicesWithBroker(
    allow_broker: bool,
    out: []gpu_abi.DeviceDescriptor,
) gpu_core.enumerate.DeviceEnumeration {
    if (comptime builtin.link_libc) {
        return enumerateNativeDevices(out);
    }
    if (allow_broker and comptime builtin.os.tag == .linux) {
        return broker_mod.enumerateDevicesFiltered(.{ .cuda = false, .vulkan = true }, out);
    }
    return .{};
}

pub fn enumerateDevices(out: []gpu_abi.DeviceDescriptor) gpu_core.enumerate.DeviceEnumeration {
    return enumerateDevicesWithBroker(true, out);
}
