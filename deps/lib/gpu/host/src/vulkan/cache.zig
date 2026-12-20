const std = @import("std");
const driver_mod = @import("gpu_driver").vulkan;
const observation = @import("observation.zig");
const device_mod = @import("device.zig");
const stream_mod = @import("stream.zig");

const Error = driver_mod.Error;
const Runtime = device_mod.Runtime;
const VkShaderModule = driver_mod.VkShaderModule;
const VkDescriptorSetLayout = driver_mod.VkDescriptorSetLayout;
const VkPipelineLayout = driver_mod.VkPipelineLayout;

pub const ShaderModuleCache = struct {
    map: std.AutoHashMapUnmanaged([32]u8, VkShaderModule) = .{},

    pub fn populateCache(
        self: *ShaderModuleCache,
        rt: *Runtime,
        spirv_words: []const u32,
    ) Error!VkShaderModule {
        const bytes = std.mem.sliceAsBytes(spirv_words);
        var digest: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
        if (self.map.get(digest)) |existing| return existing;

        const ci = driver_mod.VkShaderModuleCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .codeSize = bytes.len,
            .pCode = spirv_words.ptr,
        };
        var handle: VkShaderModule = null;
        try observation.result(rt.observer, .shader, 0, rt._driver.fromResult(rt._driver.vkCreateShaderModule(
            rt._logical_device,
            &ci,
            null,
            &handle,
        )));
        errdefer {
            rt._driver.vkDestroyShaderModule(rt._logical_device, handle, null);
            observation.release(rt.observer, .shader, 0, true);
        }

        self.map.put(rt.allocator, digest, handle) catch return Error.OutOfHostMemory;
        return handle;
    }

    pub fn deinit(self: *ShaderModuleCache, rt: *Runtime) void {
        var it = self.map.iterator();
        while (it.next()) |entry| {
            rt._driver.vkDestroyShaderModule(rt._logical_device, entry.value_ptr.*, null);
            observation.release(rt.observer, .shader, 0, false);
        }
        self.map.deinit(rt.allocator);
    }
};

pub const PipelineLayoutCache = struct {
    map: std.AutoHashMapUnmanaged(u64, Entry) = .{},

    pub const Key = struct {
        num_buffers: u32,
        push_constant_size: u32,

        fn packed64(self: Key) u64 {
            return (@as(u64, self.num_buffers) << 32) | @as(u64, self.push_constant_size);
        }
    };

    pub const Entry = struct {
        set_layout: VkDescriptorSetLayout,
        pipeline_layout: VkPipelineLayout,
    };

    pub fn getOrCreate(
        self: *PipelineLayoutCache,
        rt: *Runtime,
        key: Key,
    ) Error!Entry {
        if (key.num_buffers > stream_mod.max_buffers_per_set) return Error.InitializationFailed;
        const packed_key = key.packed64();
        if (self.map.get(packed_key)) |existing| return existing;

        var bindings: [stream_mod.max_buffers_per_set]driver_mod.VkDescriptorSetLayoutBinding = undefined;
        var i: u32 = 0;
        while (i < key.num_buffers) : (i += 1) {
            bindings[i] = .{
                .binding = i,
                .descriptorType = driver_mod.VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                .descriptorCount = 1,
                .stageFlags = driver_mod.VK_SHADER_STAGE_COMPUTE_BIT,
                .pImmutableSamplers = null,
            };
        }
        const dsl_ci = driver_mod.VkDescriptorSetLayoutCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .bindingCount = key.num_buffers,
            .pBindings = if (key.num_buffers == 0) null else @ptrCast(&bindings),
        };
        var set_layout: VkDescriptorSetLayout = null;
        try observation.result(rt.observer, .descriptor_layout, 0, rt._driver.fromResult(rt._driver.vkCreateDescriptorSetLayout(
            rt._logical_device,
            &dsl_ci,
            null,
            &set_layout,
        )));
        errdefer {
            rt._driver.vkDestroyDescriptorSetLayout(rt._logical_device, set_layout, null);
            observation.release(rt.observer, .descriptor_layout, 0, true);
        }

        const push_range = driver_mod.VkPushConstantRange{
            .stageFlags = driver_mod.VK_SHADER_STAGE_COMPUTE_BIT,
            .offset = 0,
            .size = key.push_constant_size,
        };
        const pl_ci = driver_mod.VkPipelineLayoutCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .setLayoutCount = 1,
            .pSetLayouts = @ptrCast(&set_layout),
            .pushConstantRangeCount = if (key.push_constant_size == 0) 0 else 1,
            .pPushConstantRanges = if (key.push_constant_size == 0) null else @ptrCast(&push_range),
        };
        var pipeline_layout: VkPipelineLayout = null;
        try observation.result(rt.observer, .pipeline_layout, 0, rt._driver.fromResult(rt._driver.vkCreatePipelineLayout(
            rt._logical_device,
            &pl_ci,
            null,
            &pipeline_layout,
        )));
        errdefer {
            rt._driver.vkDestroyPipelineLayout(rt._logical_device, pipeline_layout, null);
            observation.release(rt.observer, .pipeline_layout, 0, true);
        }

        const entry: Entry = .{
            .set_layout = set_layout,
            .pipeline_layout = pipeline_layout,
        };
        self.map.put(rt.allocator, packed_key, entry) catch return Error.OutOfHostMemory;
        return entry;
    }

    pub fn deinit(self: *PipelineLayoutCache, rt: *Runtime) void {
        var it = self.map.iterator();
        while (it.next()) |kv| {
            rt._driver.vkDestroyPipelineLayout(rt._logical_device, kv.value_ptr.pipeline_layout, null);
            observation.release(rt.observer, .pipeline_layout, 0, false);
            rt._driver.vkDestroyDescriptorSetLayout(rt._logical_device, kv.value_ptr.set_layout, null);
            observation.release(rt.observer, .descriptor_layout, 0, false);
        }
        self.map.deinit(rt.allocator);
    }
};
