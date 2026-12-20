const std = @import("std");
const gpu_abi = @import("gpu_abi");
const vk = @import("gpu_driver").vulkan;
const contract = @import("gpu_core").contract;
const device_mod = @import("device.zig");
const stream_mod = @import("stream.zig");
const launch = @import("launch.zig");

pub const Error = vk.Error;
pub const max_recorded_scalars: usize = contract.max_launch_arguments;

pub const Dispatch = struct {
    kernel: *launch.Kernel,
    buffers: []const launch.StorageBinding,
    push_constants: []const u8,
    push_layout: gpu_abi.PushConstants = .{},
    scalar_tags: []const std.meta.Tag(gpu_abi.ScalarArgument) = &.{},
    grid: [3]u32,
    threadgroup: [3]u32,
};

pub const RecordedDispatch = struct {
    pipeline: vk.VkPipeline,
    pipeline_layout: vk.VkPipelineLayout,
    descriptor_set: vk.VkDescriptorSet,
    grid: [3]u32,
    push_size: u8,
    scalar_count: u8,
    push_constants: [gpu_abi.max_push_constant_bytes]u8,
    scalar_offsets: [max_recorded_scalars]u8,
    scalar_sizes: [max_recorded_scalars]u8,
    scalar_tags: [max_recorded_scalars]std.meta.Tag(gpu_abi.ScalarArgument),
};

pub const Sequence = struct {
    rt: *device_mod.Runtime,
    command_pool: vk.VkCommandPool,
    descriptor_pool: vk.VkDescriptorPool,
    command_buffer: vk.VkCommandBuffer,
    recorded_alloc: ?std.mem.Allocator = null,
    recorded_backing: []RecordedDispatch = &.{},
    recorded_count: usize = 0,
    last_semaphore: vk.VkSemaphore = null,
    last_value: u64 = 0,

    pub fn record(rt: *device_mod.Runtime, dispatches: []const Dispatch, failed_index: *?usize) Error!Sequence {
        return recordWithStorage(rt, dispatches, null, &.{}, failed_index);
    }

    pub fn recordWithStorage(
        rt: *device_mod.Runtime,
        dispatches: []const Dispatch,
        recorded_alloc: ?std.mem.Allocator,
        recorded_backing: []RecordedDispatch,
        failed_index: *?usize,
    ) Error!Sequence {
        failed_index.* = null;
        std.debug.assert(dispatches.len > 0);
        if (recorded_backing.len != 0) std.debug.assert(recorded_backing.len >= dispatches.len);
        const drv = &rt._driver;
        const set_count = std.math.cast(u32, dispatches.len) orelse return error.InitializationFailed;
        var descriptor_count: u32 = 0;
        for (dispatches) |dispatch| {
            const buffers = std.math.cast(u32, dispatch.buffers.len) orelse return error.InitializationFailed;
            descriptor_count = std.math.add(u32, descriptor_count, buffers) catch return error.InitializationFailed;
            for (dispatch.buffers) |binding| _ = try binding.descriptor(rt._max_storage_binding_bytes);
        }
        const pool_info = vk.VkCommandPoolCreateInfo{
            .sType = vk.VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
            .pNext = null,
            .flags = vk.VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
            .queueFamilyIndex = rt.device.queueFamilyIndex(),
        };
        var command_pool: vk.VkCommandPool = null;
        try drv.fromResult(drv.vkCreateCommandPool(rt._logical_device, &pool_info, null, &command_pool));
        errdefer drv.vkDestroyCommandPool(rt._logical_device, command_pool, null);
        const pool_size = [_]vk.VkDescriptorPoolSize{.{
            .type = vk.VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = @max(descriptor_count, 1),
        }};
        const descriptor_info = vk.VkDescriptorPoolCreateInfo{
            .sType = vk.VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .maxSets = set_count,
            .poolSizeCount = 1,
            .pPoolSizes = &pool_size,
        };
        var descriptor_pool: vk.VkDescriptorPool = null;
        try drv.fromResult(drv.vkCreateDescriptorPool(rt._logical_device, &descriptor_info, null, &descriptor_pool));
        errdefer drv.vkDestroyDescriptorPool(rt._logical_device, descriptor_pool, null);
        const allocate_info = vk.VkCommandBufferAllocateInfo{
            .sType = vk.VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
            .pNext = null,
            .commandPool = command_pool,
            .level = vk.VK_COMMAND_BUFFER_LEVEL_PRIMARY,
            .commandBufferCount = 1,
        };
        var cb: vk.VkCommandBuffer = null;
        try drv.fromResult(drv.vkAllocateCommandBuffers(rt._logical_device, &allocate_info, @ptrCast(&cb)));
        const begin_info = vk.VkCommandBufferBeginInfo{
            .sType = vk.VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
            .pNext = null,
            .flags = vk.VK_COMMAND_BUFFER_USAGE_SIMULTANEOUS_USE_BIT,
            .pInheritanceInfo = null,
        };
        try drv.fromResult(drv.vkBeginCommandBuffer(cb, &begin_info));
        for (dispatches, 0..) |dispatch, index| {
            failed_index.* = index;
            if (dispatch.buffers.len != dispatch.kernel.num_buffers or
                dispatch.push_constants.len > dispatch.kernel.push_constant_size or
                dispatch.push_constants.len % 4 != 0) return error.InitializationFailed;
            if (index != 0) {
                const barrier = vk.VkMemoryBarrier{
                    .srcAccessMask = vk.VK_ACCESS_SHADER_WRITE_BIT,
                    .dstAccessMask = vk.VK_ACCESS_SHADER_READ_BIT | vk.VK_ACCESS_SHADER_WRITE_BIT,
                };
                drv.vkCmdPipelineBarrier(
                    cb,
                    vk.VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                    vk.VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                    0,
                    1,
                    @ptrCast(&barrier),
                    0,
                    null,
                    0,
                    null,
                );
            }
            const pipeline = try dispatch.kernel.pipelineForWorkgroup(dispatch.threadgroup);
            var layout = dispatch.kernel._set_layout;
            const set_info = vk.VkDescriptorSetAllocateInfo{
                .sType = vk.VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
                .pNext = null,
                .descriptorPool = descriptor_pool,
                .descriptorSetCount = 1,
                .pSetLayouts = @ptrCast(&layout),
            };
            var set: vk.VkDescriptorSet = null;
            try drv.fromResult(drv.vkAllocateDescriptorSets(rt._logical_device, &set_info, @ptrCast(&set)));
            var infos: [stream_mod.max_buffers_per_set]vk.VkDescriptorBufferInfo = undefined;
            var writes: [stream_mod.max_buffers_per_set]vk.VkWriteDescriptorSet = undefined;
            for (dispatch.buffers, 0..) |binding, i| {
                infos[i] = try binding.descriptor(rt._max_storage_binding_bytes);
                writes[i] = .{
                    .sType = vk.VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                    .pNext = null,
                    .dstSet = set,
                    .dstBinding = @intCast(i),
                    .dstArrayElement = 0,
                    .descriptorCount = 1,
                    .descriptorType = vk.VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                    .pImageInfo = null,
                    .pBufferInfo = @ptrCast(&infos[i]),
                    .pTexelBufferView = null,
                };
            }
            drv.vkUpdateDescriptorSets(rt._logical_device, @intCast(dispatch.buffers.len), @ptrCast(&writes), 0, null);
            drv.vkCmdBindPipeline(cb, vk.VK_PIPELINE_BIND_POINT_COMPUTE, pipeline);
            drv.vkCmdBindDescriptorSets(cb, vk.VK_PIPELINE_BIND_POINT_COMPUTE, dispatch.kernel._pipeline_layout, 0, 1, @ptrCast(&set), 0, null);
            if (dispatch.push_constants.len != 0) drv.vkCmdPushConstants(
                cb,
                dispatch.kernel._pipeline_layout,
                vk.VK_SHADER_STAGE_COMPUTE_BIT,
                0,
                @intCast(dispatch.push_constants.len),
                @ptrCast(dispatch.push_constants.ptr),
            );
            drv.vkCmdDispatch(cb, dispatch.grid[0], dispatch.grid[1], dispatch.grid[2]);

            if (recorded_backing.len != 0) {
                var rec = RecordedDispatch{
                    .pipeline = pipeline,
                    .pipeline_layout = dispatch.kernel._pipeline_layout,
                    .descriptor_set = set,
                    .grid = dispatch.grid,
                    .push_size = @intCast(dispatch.push_constants.len),
                    .scalar_count = @intCast(dispatch.scalar_tags.len),
                    .push_constants = @splat(0),
                    .scalar_offsets = @splat(0),
                    .scalar_sizes = @splat(0),
                    .scalar_tags = undefined,
                };
                if (dispatch.push_constants.len != 0) {
                    @memcpy(rec.push_constants[0..dispatch.push_constants.len], dispatch.push_constants);
                }
                for (dispatch.scalar_tags, 0..) |tag, si| {
                    if (si >= max_recorded_scalars) return error.InitializationFailed;
                    const member = dispatch.push_layout.member(@intCast(si));
                    rec.scalar_offsets[si] = @intCast(member.offset);
                    rec.scalar_sizes[si] = @intCast(member.byte_size);
                    rec.scalar_tags[si] = tag;
                }
                recorded_backing[index] = rec;
            }
        }
        failed_index.* = null;
        try drv.fromResult(drv.vkEndCommandBuffer(cb));
        return .{
            .rt = rt,
            .command_pool = command_pool,
            .descriptor_pool = descriptor_pool,
            .command_buffer = cb,
            .recorded_alloc = recorded_alloc,
            .recorded_backing = recorded_backing,
            .recorded_count = if (recorded_backing.len != 0) dispatches.len else 0,
        };
    }

    pub fn validateAndPatch(
        self: *Sequence,
        patches: []const contract.SequenceScalarPatch,
        failed_dispatch: ?*usize,
    ) (Error || error{LaunchArgumentMismatch})!void {
        if (patches.len == 0) return;
        const recorded = self.recorded_backing[0..self.recorded_count];
        for (patches) |patch| {
            if (patch.dispatch_index >= recorded.len) {
                if (failed_dispatch) |out| out.* = patch.dispatch_index;
                return error.LaunchArgumentMismatch;
            }
            const d = &recorded[patch.dispatch_index];
            if (patch.scalar_index >= d.scalar_count or
                std.meta.activeTag(patch.value) != d.scalar_tags[patch.scalar_index] or
                patch.value.byteSize() != d.scalar_sizes[patch.scalar_index])
            {
                if (failed_dispatch) |out| out.* = patch.dispatch_index;
                return error.LaunchArgumentMismatch;
            }
        }
        const drv = &self.rt._driver;
        if (self.last_semaphore != null and self.last_value != 0) {
            var sem = self.last_semaphore;
            var val = self.last_value;
            const wait_info = vk.VkSemaphoreWaitInfo{
                .sType = vk.VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO,
                .pNext = null,
                .flags = 0,
                .semaphoreCount = 1,
                .pSemaphores = @ptrCast(&sem),
                .pValues = @ptrCast(&val),
            };
            try drv.fromResult(drv.vkWaitSemaphores(self.rt._logical_device, &wait_info, std.math.maxInt(u64)));
        }
        for (patches) |patch| {
            const d = &recorded[patch.dispatch_index];
            const off: usize = d.scalar_offsets[patch.scalar_index];
            const bytes = d.push_constants[off..];
            switch (patch.value) {
                .i32 => |v| std.mem.writeInt(i32, bytes[0..4], v, .little),
                .u32 => |v| std.mem.writeInt(u32, bytes[0..4], v, .little),
                .f32 => |v| std.mem.writeInt(u32, bytes[0..4], @bitCast(v), .little),
                .i64 => |v| std.mem.writeInt(i64, bytes[0..8], v, .little),
                .u64 => |v| std.mem.writeInt(u64, bytes[0..8], v, .little),
                .f64 => |v| std.mem.writeInt(u64, bytes[0..8], @bitCast(v), .little),
            }
        }
        try drv.fromResult(drv.vkResetCommandBuffer(self.command_buffer, 0));
        const begin_info = vk.VkCommandBufferBeginInfo{
            .sType = vk.VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
            .pNext = null,
            .flags = vk.VK_COMMAND_BUFFER_USAGE_SIMULTANEOUS_USE_BIT,
            .pInheritanceInfo = null,
        };
        try drv.fromResult(drv.vkBeginCommandBuffer(self.command_buffer, &begin_info));
        for (recorded, 0..) |*d, index| {
            if (index != 0) {
                const barrier = vk.VkMemoryBarrier{
                    .srcAccessMask = vk.VK_ACCESS_SHADER_WRITE_BIT,
                    .dstAccessMask = vk.VK_ACCESS_SHADER_READ_BIT | vk.VK_ACCESS_SHADER_WRITE_BIT,
                };
                drv.vkCmdPipelineBarrier(
                    self.command_buffer,
                    vk.VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                    vk.VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                    0,
                    1,
                    @ptrCast(&barrier),
                    0,
                    null,
                    0,
                    null,
                );
            }
            drv.vkCmdBindPipeline(self.command_buffer, vk.VK_PIPELINE_BIND_POINT_COMPUTE, d.pipeline);
            var set = d.descriptor_set;
            drv.vkCmdBindDescriptorSets(self.command_buffer, vk.VK_PIPELINE_BIND_POINT_COMPUTE, d.pipeline_layout, 0, 1, @ptrCast(&set), 0, null);
            if (d.push_size != 0) drv.vkCmdPushConstants(
                self.command_buffer,
                d.pipeline_layout,
                vk.VK_SHADER_STAGE_COMPUTE_BIT,
                0,
                d.push_size,
                @ptrCast(&d.push_constants),
            );
            drv.vkCmdDispatch(self.command_buffer, d.grid[0], d.grid[1], d.grid[2]);
        }
        try drv.fromResult(drv.vkEndCommandBuffer(self.command_buffer));
    }

    pub fn submit(self: *Sequence, stream: *stream_mod.Stream, waits: []const *stream_mod.Event, signal: ?*stream_mod.Event) Error!void {
        if (stream.poisoned) return error.StreamPoisoned;
        if (waits.len > launch.max_wait_events) return error.InitializationFailed;
        const drv = &self.rt._driver;
        var wait_infos: [launch.max_wait_events + 1]vk.VkSemaphoreSubmitInfo = undefined;
        wait_infos[0] = stream_mod.semaphoreInfo(stream._semaphore, stream.counter);
        for (waits, 1..) |event, index| {
            if (!event.recorded) return error.InitializationFailed;
            wait_infos[index] = stream_mod.semaphoreInfo(event._semaphore, event.value);
        }
        const next = stream.counter + 1;
        const signal_info = stream_mod.semaphoreInfo(stream._semaphore, next);
        const cb_info = vk.VkCommandBufferSubmitInfo{
            .sType = vk.VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO,
            .pNext = null,
            .commandBuffer = self.command_buffer,
            .deviceMask = 0,
        };
        const submit_info = vk.VkSubmitInfo2{
            .sType = vk.VK_STRUCTURE_TYPE_SUBMIT_INFO_2,
            .pNext = null,
            .flags = 0,
            .waitSemaphoreInfoCount = @intCast(waits.len + 1),
            .pWaitSemaphoreInfos = @ptrCast(&wait_infos),
            .commandBufferInfoCount = 1,
            .pCommandBufferInfos = @ptrCast(&cb_info),
            .signalSemaphoreInfoCount = 1,
            .pSignalSemaphoreInfos = @ptrCast(&signal_info),
        };
        drv.fromResult(drv.vkQueueSubmit2(self.rt._queue, 1, @ptrCast(&submit_info), null)) catch |err| {
            stream.poisoned = true;
            return err;
        };
        stream.counter = next;
        self.last_semaphore = stream._semaphore;
        self.last_value = next;
        if (signal) |event| {
            event._semaphore = stream._semaphore;
            event.value = next;
            event.recorded = true;
        }
    }

    pub fn deinit(self: *Sequence) void {
        const drv = &self.rt._driver;
        drv.fromResult(drv.vkDeviceWaitIdle(self.rt._logical_device)) catch @panic("Vulkan sequence destruction requires completion");
        drv.vkDestroyDescriptorPool(self.rt._logical_device, self.descriptor_pool, null);
        drv.vkDestroyCommandPool(self.rt._logical_device, self.command_pool, null);
        if (self.recorded_alloc) |allocator| {
            if (self.recorded_backing.len != 0) allocator.free(self.recorded_backing);
        }
        self.* = undefined;
    }
};
