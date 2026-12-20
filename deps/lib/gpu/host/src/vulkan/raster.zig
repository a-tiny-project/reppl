const std = @import("std");
const driver_mod = @import("gpu_driver").vulkan;
const device_mod = @import("device.zig");
const stream_mod = @import("stream.zig");
const image_mod = @import("image.zig");

pub const Error = driver_mod.Error;
pub const Image = image_mod.Image;
pub const ImageDesc = image_mod.ImageDesc;
pub const Backing = image_mod.Backing;
pub const recordBarrier = image_mod.recordBarrier;
pub const subresourceRange = image_mod.subresourceRange;
pub const levelRange = image_mod.levelRange;

const Driver = driver_mod.Driver;
const Runtime = device_mod.Runtime;
const Stream = stream_mod.Stream;
const Event = stream_mod.Event;

const VkBuffer = driver_mod.VkBuffer;
const VkCommandBuffer = driver_mod.VkCommandBuffer;
const VkCommandPool = driver_mod.VkCommandPool;
const VkDescriptorPool = driver_mod.VkDescriptorPool;
const VkDescriptorSet = driver_mod.VkDescriptorSet;
const VkDescriptorSetLayout = driver_mod.VkDescriptorSetLayout;
const VkDescriptorSetLayoutBinding = driver_mod.VkDescriptorSetLayoutBinding;
const VkFormat = driver_mod.VkFormat;
const VkImage = driver_mod.VkImage;
const VkImageAspectFlags = driver_mod.VkImageAspectFlags;
const VkImageLayout = driver_mod.VkImageLayout;
const VkImageView = driver_mod.VkImageView;
const VkPipeline = driver_mod.VkPipeline;
const VkPipelineLayout = driver_mod.VkPipelineLayout;
const VkSampler = driver_mod.VkSampler;

pub const max_wait_events: usize = 32;
pub const max_descriptors: u32 = 16;
pub const max_vertex_buffers: u32 = 8;
pub const max_vertex_attributes: u32 = 16;
pub const max_push_constant_bytes: u32 = 128;

const sets_per_pool: u32 = 256;

const descriptor_types = [_]driver_mod.VkDescriptorType{
    driver_mod.VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER,
    driver_mod.VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER,
    driver_mod.VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
};

pub const SamplerKey = struct {
    filter: driver_mod.VkFilter,
    address: driver_mod.VkSamplerAddressMode,
    mipmap: driver_mod.VkSamplerMipmapMode = driver_mod.VK_SAMPLER_MIPMAP_MODE_NEAREST,
    max_lod: f32 = 0,
    anisotropy: u8 = 1,
    lod_bias: f32 = 0,
};

const max_samplers = 16;
pub const max_anisotropy = 16;

const DescriptorPool = struct {
    pool: VkDescriptorPool,
    live: u32,
};

pub const Raster = struct {
    runtime: *Runtime,
    command_pool: VkCommandPool,
    descriptor_pools: std.ArrayListUnmanaged(DescriptorPool) = .empty,
    sampler_keys: [max_samplers]SamplerKey = undefined,
    samplers: [max_samplers]VkSampler = undefined,
    sampler_count: usize = 0,
    buffer_image_granularity: u64,
    max_image_extent: u32,
    max_anisotropy: u8,
    max_lod_bias: f32,
    max_vertex_buffers: u32,
    max_vertex_attributes: u32,
    max_push_constant_bytes: u32,
    pending: bool = false,

    pub fn init(runtime: *Runtime) Error!Raster {
        if (!runtime.device.graphics()) return Error.FeatureNotPresent;
        const drv = &runtime._driver;
        var props: driver_mod.VkPhysicalDeviceProperties = undefined;
        drv.vkGetPhysicalDeviceProperties(runtime._physical_device, &props);
        const pool_ci = driver_mod.VkCommandPoolCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
            .pNext = null,
            .flags = driver_mod.VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
            .queueFamilyIndex = runtime.device.queueFamilyIndex(),
        };
        var pool: VkCommandPool = null;
        try drv.fromResult(drv.vkCreateCommandPool(runtime._logical_device, &pool_ci, null, &pool));
        return .{
            .runtime = runtime,
            .command_pool = pool,
            .buffer_image_granularity = @max(props.limits.bufferImageGranularity, 1),
            .max_image_extent = props.limits.maxImageDimension2D,
            .max_anisotropy = if (runtime._sampler_anisotropy)
                @intFromFloat(std.math.clamp(@floor(props.limits.maxSamplerAnisotropy), 1, max_anisotropy))
            else
                1,
            .max_lod_bias = props.limits.maxSamplerLodBias,
            .max_vertex_buffers = @min(props.limits.maxVertexInputBindings, max_vertex_buffers),
            .max_vertex_attributes = @min(props.limits.maxVertexInputAttributes, max_vertex_attributes),
            .max_push_constant_bytes = @min(props.limits.maxPushConstantsSize, max_push_constant_bytes),
        };
    }

    pub fn deinit(self: *Raster) void {
        self.idle();
        const rt = self.runtime;
        const drv = &rt._driver;
        for (self.descriptor_pools.items) |entry| {
            std.debug.assert(entry.live == 0);
            drv.vkDestroyDescriptorPool(rt._logical_device, entry.pool, null);
        }
        self.descriptor_pools.deinit(rt.allocator);
        for (self.samplers[0..self.sampler_count]) |handle| {
            drv.vkDestroySampler(rt._logical_device, handle, null);
        }
        drv.vkDestroyCommandPool(rt._logical_device, self.command_pool, null);
        self.* = undefined;
    }

    pub fn idle(self: *Raster) void {
        if (!self.pending) return;
        self.runtime.synchronize() catch |err| {
            std.log.scoped(.vulkan_raster).warn("device wait before destroy failed: {s}", .{@errorName(err)});
            return;
        };
        self.pending = false;
    }

    pub fn formatFeatures(self: *const Raster, format: VkFormat) driver_mod.VkFormatFeatureFlags {
        var props: driver_mod.VkFormatProperties = undefined;
        self.runtime._driver.vkGetPhysicalDeviceFormatProperties(self.runtime._physical_device, format, &props);
        return props.optimalTilingFeatures;
    }

    pub fn sampler(self: *Raster, key: SamplerKey) Error!VkSampler {
        for (self.sampler_keys[0..self.sampler_count], self.samplers[0..self.sampler_count]) |existing, handle| {
            if (std.meta.eql(existing, key)) return handle;
        }
        if (self.sampler_count == max_samplers) return Error.TooManyObjects;
        const ci = driver_mod.VkSamplerCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .magFilter = key.filter,
            .minFilter = key.filter,
            .mipmapMode = key.mipmap,
            .addressModeU = key.address,
            .addressModeV = key.address,
            .addressModeW = key.address,
            .mipLodBias = std.math.clamp(key.lod_bias, -self.max_lod_bias, self.max_lod_bias),
            .anisotropyEnable = if (key.anisotropy > 1) driver_mod.VK_TRUE else driver_mod.VK_FALSE,
            .maxAnisotropy = @floatFromInt(key.anisotropy),
            .compareEnable = driver_mod.VK_FALSE,
            .compareOp = driver_mod.VK_COMPARE_OP_ALWAYS,
            .minLod = 0,
            .maxLod = key.max_lod,
            .borderColor = driver_mod.VK_BORDER_COLOR_FLOAT_TRANSPARENT_BLACK,
            .unnormalizedCoordinates = driver_mod.VK_FALSE,
        };
        var handle: VkSampler = 0;
        const rt = self.runtime;
        try rt._driver.fromResult(rt._driver.vkCreateSampler(rt._logical_device, &ci, null, &handle));
        self.sampler_keys[self.sampler_count] = key;
        self.samplers[self.sampler_count] = handle;
        self.sampler_count += 1;
        return handle;
    }

    pub fn allocateBundle(self: *Raster) Error!VkCommandBuffer {
        const rt = self.runtime;
        const info = driver_mod.VkCommandBufferAllocateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
            .pNext = null,
            .commandPool = self.command_pool,
            .level = driver_mod.VK_COMMAND_BUFFER_LEVEL_PRIMARY,
            .commandBufferCount = 1,
        };
        var cb: VkCommandBuffer = null;
        try rt._driver.fromResult(rt._driver.vkAllocateCommandBuffers(rt._logical_device, &info, @ptrCast(&cb)));
        return cb;
    }

    pub fn freeBundle(self: *Raster, cb: VkCommandBuffer) void {
        self.idle();
        self.discardBundle(cb);
    }

    pub fn discardBundle(self: *Raster, cb: VkCommandBuffer) void {
        const rt = self.runtime;
        var handle = cb;
        rt._driver.vkFreeCommandBuffers(rt._logical_device, self.command_pool, 1, @ptrCast(&handle));
    }

    fn allocateSet(self: *Raster, layout: VkDescriptorSetLayout) Error!BindingSet {
        const rt = self.runtime;
        const drv = &rt._driver;
        var index: usize = 0;
        while (index <= self.descriptor_pools.items.len) : (index += 1) {
            if (index == self.descriptor_pools.items.len) try self.addDescriptorPool();
            const entry = &self.descriptor_pools.items[index];
            if (entry.live == sets_per_pool) continue;
            var set_layout = layout;
            const info = driver_mod.VkDescriptorSetAllocateInfo{
                .sType = driver_mod.VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
                .pNext = null,
                .descriptorPool = entry.pool,
                .descriptorSetCount = 1,
                .pSetLayouts = @ptrCast(&set_layout),
            };
            var set: VkDescriptorSet = null;
            drv.fromResult(drv.vkAllocateDescriptorSets(rt._logical_device, &info, @ptrCast(&set))) catch |err| switch (err) {
                error.FragmentedPool, error.OutOfPoolMemory => continue,
                else => return err,
            };
            entry.live += 1;
            return .{ .set = set, .pool_index = @intCast(index) };
        }
        unreachable;
    }

    fn addDescriptorPool(self: *Raster) Error!void {
        const rt = self.runtime;
        var sizes: [descriptor_types.len]driver_mod.VkDescriptorPoolSize = undefined;
        for (&sizes, descriptor_types) |*size, kind| {
            size.* = .{ .type = kind, .descriptorCount = sets_per_pool * max_descriptors };
        }
        const ci = driver_mod.VkDescriptorPoolCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
            .pNext = null,
            .flags = driver_mod.VK_DESCRIPTOR_POOL_CREATE_FREE_DESCRIPTOR_SET_BIT,
            .maxSets = sets_per_pool,
            .poolSizeCount = sizes.len,
            .pPoolSizes = &sizes,
        };
        var pool: VkDescriptorPool = null;
        try rt._driver.fromResult(rt._driver.vkCreateDescriptorPool(rt._logical_device, &ci, null, &pool));
        errdefer rt._driver.vkDestroyDescriptorPool(rt._logical_device, pool, null);
        self.descriptor_pools.append(rt.allocator, .{ .pool = pool, .live = 0 }) catch return Error.OutOfHostMemory;
    }
};

pub const Blend = enum {
    replace,
    alpha_premultiplied,
    alpha_straight,
    additive,
};

pub fn blendState(blend: Blend) driver_mod.VkPipelineColorBlendAttachmentState {
    const one = driver_mod.VK_BLEND_FACTOR_ONE;
    const inverse_alpha = driver_mod.VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA;
    const color_factors: [2]driver_mod.VkBlendFactor, const alpha_factors: [2]driver_mod.VkBlendFactor = switch (blend) {
        .replace => .{ .{ one, driver_mod.VK_BLEND_FACTOR_ZERO }, .{ one, driver_mod.VK_BLEND_FACTOR_ZERO } },
        .alpha_premultiplied => .{ .{ one, inverse_alpha }, .{ one, inverse_alpha } },
        .alpha_straight => .{ .{ driver_mod.VK_BLEND_FACTOR_SRC_ALPHA, inverse_alpha }, .{ one, inverse_alpha } },
        .additive => .{ .{ one, one }, .{ one, one } },
    };
    return .{
        .blendEnable = if (blend == .replace) driver_mod.VK_FALSE else driver_mod.VK_TRUE,
        .srcColorBlendFactor = color_factors[0],
        .dstColorBlendFactor = color_factors[1],
        .colorBlendOp = driver_mod.VK_BLEND_OP_ADD,
        .srcAlphaBlendFactor = alpha_factors[0],
        .dstAlphaBlendFactor = alpha_factors[1],
        .alphaBlendOp = driver_mod.VK_BLEND_OP_ADD,
        .colorWriteMask = driver_mod.VK_COLOR_COMPONENT_R_BIT | driver_mod.VK_COLOR_COMPONENT_G_BIT |
            driver_mod.VK_COLOR_COMPONENT_B_BIT | driver_mod.VK_COLOR_COMPONENT_A_BIT,
    };
}

pub const DepthTest = struct {
    format: VkFormat,
    compare: driver_mod.VkCompareOp,
    write: bool,
    bias_constant: f32 = 0,
    bias_slope: f32 = 0,
    bias_clamp: f32 = 0,

    fn biased(self: DepthTest) bool {
        return self.bias_constant != 0 or self.bias_slope != 0;
    }
};

pub const push_constant_stages = driver_mod.VK_SHADER_STAGE_VERTEX_BIT | driver_mod.VK_SHADER_STAGE_FRAGMENT_BIT;

pub const PipelineDesc = struct {
    words: []const u32,
    vertex_entry: [*:0]const u8,
    fragment_entry: [*:0]const u8,
    color_format: VkFormat,
    depth: ?DepthTest,
    blend: Blend,
    cull: driver_mod.VkCullModeFlags = driver_mod.VK_CULL_MODE_NONE,
    topology: driver_mod.VkPrimitiveTopology,
    vertex_bindings: []const driver_mod.VkVertexInputBindingDescription,
    vertex_attributes: []const driver_mod.VkVertexInputAttributeDescription,
    descriptors: []const VkDescriptorSetLayoutBinding,
    push_constant_bytes: u32 = 0,
};

pub const Pipeline = struct {
    pipeline: VkPipeline,
    layout: VkPipelineLayout,
    set_layout: VkDescriptorSetLayout,

    pub fn create(raster: *Raster, desc: PipelineDesc) Error!Pipeline {
        if (desc.descriptors.len > max_descriptors) return Error.InitializationFailed;
        if (desc.vertex_bindings.len > raster.max_vertex_buffers) return Error.InitializationFailed;
        if (desc.vertex_attributes.len > raster.max_vertex_attributes) return Error.InitializationFailed;
        const rt = raster.runtime;
        const drv = &rt._driver;
        const module = try rt._shader_cache.populateCache(rt, desc.words);

        const set_ci = driver_mod.VkDescriptorSetLayoutCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .bindingCount = @intCast(desc.descriptors.len),
            .pBindings = if (desc.descriptors.len == 0) null else desc.descriptors.ptr,
        };
        var set_layout: VkDescriptorSetLayout = null;
        try drv.fromResult(drv.vkCreateDescriptorSetLayout(rt._logical_device, &set_ci, null, &set_layout));
        errdefer drv.vkDestroyDescriptorSetLayout(rt._logical_device, set_layout, null);

        std.debug.assert(desc.push_constant_bytes % 4 == 0);
        const push_range = driver_mod.VkPushConstantRange{
            .stageFlags = push_constant_stages,
            .offset = 0,
            .size = desc.push_constant_bytes,
        };
        const pushes = desc.push_constant_bytes != 0;
        const layout_ci = driver_mod.VkPipelineLayoutCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .setLayoutCount = 1,
            .pSetLayouts = @ptrCast(&set_layout),
            .pushConstantRangeCount = if (pushes) 1 else 0,
            .pPushConstantRanges = if (pushes) @ptrCast(&push_range) else null,
        };
        var layout: VkPipelineLayout = null;
        try drv.fromResult(drv.vkCreatePipelineLayout(rt._logical_device, &layout_ci, null, &layout));
        errdefer drv.vkDestroyPipelineLayout(rt._logical_device, layout, null);

        const stages = [2]driver_mod.VkPipelineShaderStageCreateInfo{
            .{
                .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                .pNext = null,
                .flags = 0,
                .stage = driver_mod.VK_SHADER_STAGE_VERTEX_BIT,
                .module = module,
                .pName = desc.vertex_entry,
                .pSpecializationInfo = null,
            },
            .{
                .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                .pNext = null,
                .flags = 0,
                .stage = driver_mod.VK_SHADER_STAGE_FRAGMENT_BIT,
                .module = module,
                .pName = desc.fragment_entry,
                .pSpecializationInfo = null,
            },
        };
        const vertex_input = driver_mod.VkPipelineVertexInputStateCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_VERTEX_INPUT_STATE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .vertexBindingDescriptionCount = @intCast(desc.vertex_bindings.len),
            .pVertexBindingDescriptions = if (desc.vertex_bindings.len == 0) null else desc.vertex_bindings.ptr,
            .vertexAttributeDescriptionCount = @intCast(desc.vertex_attributes.len),
            .pVertexAttributeDescriptions = if (desc.vertex_attributes.len == 0) null else desc.vertex_attributes.ptr,
        };
        const input_assembly = driver_mod.VkPipelineInputAssemblyStateCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_INPUT_ASSEMBLY_STATE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .topology = desc.topology,
            .primitiveRestartEnable = driver_mod.VK_FALSE,
        };
        const viewport = driver_mod.VkPipelineViewportStateCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_VIEWPORT_STATE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .viewportCount = 1,
            .pViewports = null,
            .scissorCount = 1,
            .pScissors = null,
        };
        const depth_test: DepthTest = desc.depth orelse .{
            .format = driver_mod.VK_FORMAT_UNDEFINED,
            .compare = driver_mod.VK_COMPARE_OP_ALWAYS,
            .write = false,
        };
        const rasterization = driver_mod.VkPipelineRasterizationStateCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_RASTERIZATION_STATE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .depthClampEnable = driver_mod.VK_FALSE,
            .rasterizerDiscardEnable = driver_mod.VK_FALSE,
            .polygonMode = driver_mod.VK_POLYGON_MODE_FILL,
            .cullMode = desc.cull,
            .frontFace = driver_mod.VK_FRONT_FACE_COUNTER_CLOCKWISE,
            .depthBiasEnable = if (depth_test.biased()) driver_mod.VK_TRUE else driver_mod.VK_FALSE,
            .depthBiasConstantFactor = depth_test.bias_constant,
            .depthBiasClamp = depth_test.bias_clamp,
            .depthBiasSlopeFactor = depth_test.bias_slope,
            .lineWidth = 1,
        };
        const multisample = driver_mod.VkPipelineMultisampleStateCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_MULTISAMPLE_STATE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .rasterizationSamples = driver_mod.VK_SAMPLE_COUNT_1_BIT,
            .sampleShadingEnable = driver_mod.VK_FALSE,
            .minSampleShading = 0,
            .pSampleMask = null,
            .alphaToCoverageEnable = driver_mod.VK_FALSE,
            .alphaToOneEnable = driver_mod.VK_FALSE,
        };
        const depth_stencil = if (desc.depth) |depth| driver_mod.VkPipelineDepthStencilStateCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_DEPTH_STENCIL_STATE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .depthTestEnable = driver_mod.VK_TRUE,
            .depthWriteEnable = if (depth.write) driver_mod.VK_TRUE else driver_mod.VK_FALSE,
            .depthCompareOp = depth.compare,
            .depthBoundsTestEnable = driver_mod.VK_FALSE,
            .stencilTestEnable = driver_mod.VK_FALSE,
            .front = .{},
            .back = .{},
            .minDepthBounds = 0,
            .maxDepthBounds = 1,
        } else null;
        const attachment = blendState(desc.blend);
        const color_blend = driver_mod.VkPipelineColorBlendStateCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_COLOR_BLEND_STATE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .logicOpEnable = driver_mod.VK_FALSE,
            .logicOp = 0,
            .attachmentCount = 1,
            .pAttachments = @ptrCast(&attachment),
            .blendConstants = .{ 0, 0, 0, 0 },
        };
        const dynamic_states = [_]driver_mod.VkDynamicState{
            driver_mod.VK_DYNAMIC_STATE_VIEWPORT,
            driver_mod.VK_DYNAMIC_STATE_SCISSOR,
        };
        const dynamic = driver_mod.VkPipelineDynamicStateCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_DYNAMIC_STATE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .dynamicStateCount = dynamic_states.len,
            .pDynamicStates = &dynamic_states,
        };
        var color_format = desc.color_format;
        const rendering = driver_mod.VkPipelineRenderingCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_PIPELINE_RENDERING_CREATE_INFO,
            .pNext = null,
            .viewMask = 0,
            .colorAttachmentCount = 1,
            .pColorAttachmentFormats = @ptrCast(&color_format),
            .depthAttachmentFormat = if (desc.depth) |depth| depth.format else driver_mod.VK_FORMAT_UNDEFINED,
            .stencilAttachmentFormat = driver_mod.VK_FORMAT_UNDEFINED,
        };
        const ci = driver_mod.VkGraphicsPipelineCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_GRAPHICS_PIPELINE_CREATE_INFO,
            .pNext = @ptrCast(&rendering),
            .flags = 0,
            .stageCount = stages.len,
            .pStages = &stages,
            .pVertexInputState = &vertex_input,
            .pInputAssemblyState = &input_assembly,
            .pTessellationState = null,
            .pViewportState = &viewport,
            .pRasterizationState = &rasterization,
            .pMultisampleState = &multisample,
            .pDepthStencilState = if (depth_stencil) |*state| state else null,
            .pColorBlendState = &color_blend,
            .pDynamicState = &dynamic,
            .layout = layout,
            .renderPass = 0,
            .subpass = 0,
            .basePipelineHandle = null,
            .basePipelineIndex = -1,
        };
        var pipeline: VkPipeline = null;
        try drv.fromResult(drv.vkCreateGraphicsPipelines(rt._logical_device, null, 1, @ptrCast(&ci), null, @ptrCast(&pipeline)));
        return .{ .pipeline = pipeline, .layout = layout, .set_layout = set_layout };
    }

    pub fn destroy(self: *Pipeline, raster: *Raster) void {
        raster.idle();
        const rt = raster.runtime;
        rt._driver.vkDestroyPipeline(rt._logical_device, self.pipeline, null);
        rt._driver.vkDestroyPipelineLayout(rt._logical_device, self.layout, null);
        rt._driver.vkDestroyDescriptorSetLayout(rt._logical_device, self.set_layout, null);
        self.* = undefined;
    }
};

pub const Descriptor = struct {
    binding: u32,
    resource: union(enum) {
        buffer: struct { buffer: VkBuffer, kind: driver_mod.VkDescriptorType },
        image: struct { view: VkImageView, layout: VkImageLayout, sampler: VkSampler },
    },
};

pub const BindingSet = struct {
    set: VkDescriptorSet,
    pool_index: u32,

    pub fn create(raster: *Raster, pipeline: *const Pipeline, descriptors: []const Descriptor) Error!BindingSet {
        if (descriptors.len > max_descriptors) return Error.InitializationFailed;
        var created = try raster.allocateSet(pipeline.set_layout);
        errdefer created.destroy(raster);
        var buffers: [max_descriptors]driver_mod.VkDescriptorBufferInfo = undefined;
        var images: [max_descriptors]driver_mod.VkDescriptorImageInfo = undefined;
        var writes: [max_descriptors]driver_mod.VkWriteDescriptorSet = undefined;
        for (descriptors, 0..) |descriptor, index| {
            writes[index] = .{
                .sType = driver_mod.VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                .pNext = null,
                .dstSet = created.set,
                .dstBinding = descriptor.binding,
                .dstArrayElement = 0,
                .descriptorCount = 1,
                .descriptorType = undefined,
                .pImageInfo = null,
                .pBufferInfo = null,
                .pTexelBufferView = null,
            };
            switch (descriptor.resource) {
                .buffer => |buffer| {
                    buffers[index] = .{ .buffer = buffer.buffer, .offset = 0, .range = driver_mod.VK_WHOLE_SIZE };
                    writes[index].descriptorType = buffer.kind;
                    writes[index].pBufferInfo = @ptrCast(&buffers[index]);
                },
                .image => |image| {
                    images[index] = .{ .sampler = image.sampler, .imageView = image.view, .imageLayout = image.layout };
                    writes[index].descriptorType = driver_mod.VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER;
                    writes[index].pImageInfo = @ptrCast(&images[index]);
                },
            }
        }
        const rt = raster.runtime;
        rt._driver.vkUpdateDescriptorSets(rt._logical_device, @intCast(descriptors.len), @ptrCast(&writes), 0, null);
        return created;
    }

    pub fn destroy(self: *BindingSet, raster: *Raster) void {
        raster.idle();
        const rt = raster.runtime;
        const entry = &raster.descriptor_pools.items[self.pool_index];
        std.debug.assert(entry.live != 0);
        var set = self.set;
        _ = rt._driver.vkFreeDescriptorSets(rt._logical_device, entry.pool, 1, @ptrCast(&set));
        entry.live -= 1;
        self.* = undefined;
    }
};

pub const Attachment = struct {
    image: VkImage,
    view: VkImageView,
    aspect: VkImageAspectFlags,
    width: u32,
    height: u32,
    before: VkImageLayout,
    after: VkImageLayout,
    clear: ?driver_mod.VkClearValue,
};

pub const Targets = struct {
    color: Attachment,
    depth: ?Attachment,
    viewport: driver_mod.VkViewport,
    scissor: driver_mod.VkRect2D,
};

const color_layout = driver_mod.VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL;
const depth_layout = driver_mod.VK_IMAGE_LAYOUT_DEPTH_ATTACHMENT_OPTIMAL;

pub fn beginPass(drv: *const Driver, cb: VkCommandBuffer, targets: Targets) void {
    var barriers: [2]driver_mod.VkImageMemoryBarrier = undefined;
    var count: usize = 0;
    const color = targets.color;
    if (color.before != color_layout) {
        barriers[count] = image_mod.layoutBarrier(color.image, color.aspect, color.before, color_layout);
        count += 1;
    }
    if (targets.depth) |depth| if (depth.before != depth_layout) {
        barriers[count] = image_mod.layoutBarrier(depth.image, depth.aspect, depth.before, depth_layout);
        count += 1;
    };
    image_mod.recordBarrier(drv, cb, barriers[0..count]);

    const color_info = attachmentInfo(targets.color, color_layout);
    const depth_info = if (targets.depth) |depth| attachmentInfo(depth, depth_layout) else undefined;
    const info = driver_mod.VkRenderingInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_RENDERING_INFO,
        .pNext = null,
        .flags = 0,
        .renderArea = .{ .offset = .{ .x = 0, .y = 0 }, .extent = .{ .width = color.width, .height = color.height } },
        .layerCount = 1,
        .viewMask = 0,
        .colorAttachmentCount = 1,
        .pColorAttachments = @ptrCast(&color_info),
        .pDepthAttachment = if (targets.depth != null) &depth_info else null,
        .pStencilAttachment = null,
    };
    drv.vkCmdBeginRendering(cb, &info);
    drv.vkCmdSetViewport(cb, 0, 1, @ptrCast(&targets.viewport));
    drv.vkCmdSetScissor(cb, 0, 1, @ptrCast(&targets.scissor));
}

pub fn endPass(drv: *const Driver, cb: VkCommandBuffer, targets: Targets) void {
    drv.vkCmdEndRendering(cb);
    var barriers: [2]driver_mod.VkImageMemoryBarrier = undefined;
    var count: usize = 0;
    const color = targets.color;
    if (color.after != color_layout) {
        barriers[count] = image_mod.layoutBarrier(color.image, color.aspect, color_layout, color.after);
        count += 1;
    }
    if (targets.depth) |depth| if (depth.after != depth_layout) {
        barriers[count] = image_mod.layoutBarrier(depth.image, depth.aspect, depth_layout, depth.after);
        count += 1;
    };
    image_mod.recordBarrier(drv, cb, barriers[0..count]);
}

fn attachmentInfo(attachment: Attachment, layout: VkImageLayout) driver_mod.VkRenderingAttachmentInfo {
    return .{
        .sType = driver_mod.VK_STRUCTURE_TYPE_RENDERING_ATTACHMENT_INFO,
        .pNext = null,
        .imageView = attachment.view,
        .imageLayout = layout,
        .resolveMode = driver_mod.VK_RESOLVE_MODE_NONE,
        .resolveImageView = 0,
        .resolveImageLayout = driver_mod.VK_IMAGE_LAYOUT_UNDEFINED,
        .loadOp = if (attachment.clear != null) driver_mod.VK_ATTACHMENT_LOAD_OP_CLEAR else driver_mod.VK_ATTACHMENT_LOAD_OP_LOAD,
        .storeOp = driver_mod.VK_ATTACHMENT_STORE_OP_STORE,
        .clearValue = attachment.clear orelse std.mem.zeroes(driver_mod.VkClearValue),
    };
}

pub fn beginStreamPass(stream: *Stream) Error!VkCommandBuffer {
    return image_mod.beginOneShot(stream);
}

pub fn beginBundle(raster: *Raster) Error!VkCommandBuffer {
    const cb = try raster.allocateBundle();
    errdefer raster.discardBundle(cb);
    try image_mod.beginCommandBuffer(&raster.runtime._driver, cb, driver_mod.VK_COMMAND_BUFFER_USAGE_SIMULTANEOUS_USE_BIT);
    return cb;
}

pub const Submission = struct {
    stream: *Stream,
    cb: VkCommandBuffer,
    wait_events: []const *Event,
    signal_event: ?*Event,
    retire: bool,
    signal_semaphore: ?driver_mod.VkSemaphore = null,
    wait_semaphore: ?driver_mod.VkSemaphore = null,
};

pub fn submit(raster: *Raster, submission: Submission) Error!void {
    const stream = submission.stream;
    if (stream.poisoned) return Error.StreamPoisoned;
    if (submission.wait_events.len > max_wait_events) return Error.InitializationFailed;
    const rt = raster.runtime;
    const drv = &rt._driver;
    var waits: [max_wait_events + 2]driver_mod.VkSemaphoreSubmitInfo = undefined;
    waits[0] = stream_mod.semaphoreInfo(stream._semaphore, stream.counter);
    for (submission.wait_events, 1..) |event, index| {
        if (!event.recorded) return Error.InitializationFailed;
        waits[index] = stream_mod.semaphoreInfo(event._semaphore, event.value);
    }
    var wait_count: usize = 1 + submission.wait_events.len;
    if (submission.wait_semaphore) |semaphore| {
        waits[wait_count] = stream_mod.semaphoreInfo(semaphore, 0);
        wait_count += 1;
    }
    const signal_value = stream.counter + 1;
    var signals = [2]driver_mod.VkSemaphoreSubmitInfo{ stream_mod.semaphoreInfo(stream._semaphore, signal_value), undefined };
    if (submission.signal_semaphore) |semaphore| signals[1] = stream_mod.semaphoreInfo(semaphore, 0);
    const command = driver_mod.VkCommandBufferSubmitInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO,
        .pNext = null,
        .commandBuffer = submission.cb,
        .deviceMask = 0,
    };
    const info = driver_mod.VkSubmitInfo2{
        .sType = driver_mod.VK_STRUCTURE_TYPE_SUBMIT_INFO_2,
        .pNext = null,
        .flags = 0,
        .waitSemaphoreInfoCount = @intCast(wait_count),
        .pWaitSemaphoreInfos = @ptrCast(&waits),
        .commandBufferInfoCount = 1,
        .pCommandBufferInfos = @ptrCast(&command),
        .signalSemaphoreInfoCount = if (submission.signal_semaphore != null) 2 else 1,
        .pSignalSemaphoreInfos = @ptrCast(&signals),
    };
    drv.fromResult(drv.vkQueueSubmit2(rt._queue, 1, @ptrCast(&info), null)) catch |err| {
        stream.poisoned = true;
        return err;
    };
    raster.pending = true;
    if (submission.retire) stream_mod.retireStreamCommandBuffer(stream, submission.cb, signal_value);
    stream.counter = signal_value;
    if (submission.signal_event) |event| {
        event._semaphore = stream._semaphore;
        event.value = signal_value;
        event.recorded = true;
    }
}
