const std = @import("std");
const driver_mod = @import("gpu_driver").vulkan;
const memory_mod = @import("memory.zig");
const observation = @import("observation.zig");
const device_mod = @import("device.zig");
const stream_mod = @import("stream.zig");

const Driver = driver_mod.Driver;
const Error = driver_mod.Error;
const Runtime = device_mod.Runtime;
const VkBuffer = driver_mod.VkBuffer;
const VkCommandBuffer = driver_mod.VkCommandBuffer;
const VkMemoryRequirements = driver_mod.VkMemoryRequirements;
const VkBufferMemoryBarrier = driver_mod.VkBufferMemoryBarrier;
const VkBufferCopy = driver_mod.VkBufferCopy;
const VkImage = driver_mod.VkImage;
const VkImageLayout = driver_mod.VkImageLayout;
const VkImageMemoryBarrier = driver_mod.VkImageMemoryBarrier;
const VkImageSubresourceRange = driver_mod.VkImageSubresourceRange;
const VkExtent2D = driver_mod.VkExtent2D;

pub const MemoryPreference = memory_mod.Preference;

pub const ClearColor = struct {
    r: f32,
    g: f32,
    b: f32,
    a: f32,
};

pub const SurfaceWriteOp = union(enum) {
    clear: ClearColor,
    copy_buffer: *DeviceBuffer,
};

pub const max_surface_wait_events: usize = 32;

pub const device_buffer_usage: driver_mod.VkBufferUsageFlags = driver_mod.VK_BUFFER_USAGE_STORAGE_BUFFER_BIT |
    driver_mod.VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
    driver_mod.VK_BUFFER_USAGE_TRANSFER_DST_BIT |
    driver_mod.VK_BUFFER_USAGE_VERTEX_BUFFER_BIT |
    driver_mod.VK_BUFFER_USAGE_INDEX_BUFFER_BIT |
    driver_mod.VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT;

pub fn transitionImage(
    drv: *const Driver,
    cb: VkCommandBuffer,
    image: VkImage,
    old_layout: VkImageLayout,
    new_layout: VkImageLayout,
    src_access: driver_mod.VkAccessFlags,
    dst_access: driver_mod.VkAccessFlags,
    src_stage: driver_mod.VkPipelineStageFlags,
    dst_stage: driver_mod.VkPipelineStageFlags,
) void {
    var barrier = VkImageMemoryBarrier{
        .sType = driver_mod.VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER,
        .pNext = null,
        .srcAccessMask = src_access,
        .dstAccessMask = dst_access,
        .oldLayout = old_layout,
        .newLayout = new_layout,
        .srcQueueFamilyIndex = driver_mod.VK_QUEUE_FAMILY_IGNORED,
        .dstQueueFamilyIndex = driver_mod.VK_QUEUE_FAMILY_IGNORED,
        .image = image,
        .subresourceRange = colorRange(),
    };
    drv.vkCmdPipelineBarrier(
        cb,
        src_stage,
        dst_stage,
        0,
        0,
        null,
        0,
        null,
        1,
        @ptrCast(&barrier),
    );
}

pub fn colorRange() VkImageSubresourceRange {
    return .{
        .aspectMask = driver_mod.VK_IMAGE_ASPECT_COLOR_BIT,
        .baseMipLevel = 0,
        .levelCount = 1,
        .baseArrayLayer = 0,
        .layerCount = 1,
    };
}

pub fn surfacePixelBytes(extent: VkExtent2D) !usize {
    const width: usize = @intCast(extent.width);
    const height: usize = @intCast(extent.height);
    const pixels = try std.math.mul(usize, width, height);
    return std.math.mul(usize, pixels, 4);
}

pub const TransferBuffer = struct {
    bytes: usize,
    runtime: *Runtime,
    buffer: VkBuffer,
    allocation: memory_mod.Allocation,

    pub fn init(runtime: *Runtime, bytes: usize) Error!TransferBuffer {
        const buffer_ci = driver_mod.VkBufferCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .size = bytes,
            .usage = driver_mod.VK_BUFFER_USAGE_TRANSFER_SRC_BIT |
                driver_mod.VK_BUFFER_USAGE_TRANSFER_DST_BIT,
            .sharingMode = driver_mod.VK_SHARING_MODE_EXCLUSIVE,
            .queueFamilyIndexCount = 0,
            .pQueueFamilyIndices = null,
        };
        var buffer: VkBuffer = null;
        try observation.result(runtime.observer, .transfer_buffer, bytes, runtime._driver.fromResult(runtime._driver.vkCreateBuffer(
            runtime._logical_device,
            &buffer_ci,
            null,
            &buffer,
        )));
        errdefer {
            runtime._driver.vkDestroyBuffer(runtime._logical_device, buffer, null);
            observation.release(runtime.observer, .transfer_buffer, bytes, true);
        }

        var requirements: VkMemoryRequirements = undefined;
        runtime._driver.vkGetBufferMemoryRequirements(runtime._logical_device, buffer, &requirements);
        const allocation = try runtime._memory.allocate(
            &runtime._driver,
            runtime._logical_device,
            requirements,
            .host,
        );
        errdefer runtime._memory.release(allocation);
        try runtime._driver.fromResult(runtime._driver.vkBindBufferMemory(
            runtime._logical_device,
            buffer,
            runtime._memory.deviceMemory(allocation),
            allocation.offset,
        ));
        if (runtime._memory.mapped(allocation) == null) return Error.MemoryMapFailed;
        return .{ .bytes = bytes, .runtime = runtime, .buffer = buffer, .allocation = allocation };
    }

    pub fn deinit(self: *TransferBuffer) void {
        self.runtime._driver.vkDestroyBuffer(self.runtime._logical_device, self.buffer, null);
        observation.release(self.runtime.observer, .transfer_buffer, self.bytes, false);
        self.runtime._memory.release(self.allocation);
        self.* = undefined;
    }
};

const TransferDirection = enum {
    upload,
    download,
};

fn recordBufferBarrier(
    driver: *const Driver,
    command_buffer: VkCommandBuffer,
    buffer: VkBuffer,
    size: u64,
    src_access: driver_mod.VkAccessFlags,
    dst_access: driver_mod.VkAccessFlags,
    src_stage: driver_mod.VkPipelineStageFlags,
    dst_stage: driver_mod.VkPipelineStageFlags,
) void {
    const barrier = VkBufferMemoryBarrier{
        .sType = driver_mod.VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER,
        .pNext = null,
        .srcAccessMask = src_access,
        .dstAccessMask = dst_access,
        .srcQueueFamilyIndex = driver_mod.VK_QUEUE_FAMILY_IGNORED,
        .dstQueueFamilyIndex = driver_mod.VK_QUEUE_FAMILY_IGNORED,
        .buffer = buffer,
        .offset = 0,
        .size = size,
    };
    driver.vkCmdPipelineBarrier(
        command_buffer,
        src_stage,
        dst_stage,
        0,
        0,
        null,
        1,
        @ptrCast(&barrier),
        0,
        null,
    );
}

pub fn recordHostReadBarrier(driver: *const Driver, command_buffer: VkCommandBuffer) void {
    const memory = driver_mod.VkMemoryBarrier{
        .srcAccessMask = driver_mod.VK_ACCESS_MEMORY_WRITE_BIT,
        .dstAccessMask = driver_mod.VK_ACCESS_HOST_READ_BIT,
    };
    driver.vkCmdPipelineBarrier(
        command_buffer,
        driver_mod.VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,
        driver_mod.VK_PIPELINE_STAGE_HOST_BIT,
        0,
        1,
        @ptrCast(&memory),
        0,
        null,
        0,
        null,
    );
}

fn awaitHostReads(runtime: *Runtime) Error!void {
    const stream = try runtime.defaultStream();
    if (stream.poisoned) return Error.StreamPoisoned;
    errdefer stream.poisoned = true;
    const command_buffer = try stream_mod.acquireStreamCommandBuffer(stream);
    const begin_info = driver_mod.VkCommandBufferBeginInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .pNext = null,
        .flags = driver_mod.VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
        .pInheritanceInfo = null,
    };
    try runtime._driver.fromResult(runtime._driver.vkBeginCommandBuffer(command_buffer, &begin_info));
    recordHostReadBarrier(&runtime._driver, command_buffer);
    try runtime._driver.fromResult(runtime._driver.vkEndCommandBuffer(command_buffer));
    try stream_mod.submitStreamCommandBuffer(stream, command_buffer);
    try stream.synchronize();
}

fn transferDeviceBuffer(
    target: *DeviceBuffer,
    staging: *const TransferBuffer,
    bytes: usize,
    direction: TransferDirection,
) Error!void {
    const runtime = target._runtime;
    const stream = try runtime.defaultStream();
    errdefer stream.poisoned = true;
    const command_buffer = try stream_mod.acquireStreamCommandBuffer(stream);
    const begin_info = driver_mod.VkCommandBufferBeginInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .pNext = null,
        .flags = driver_mod.VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
        .pInheritanceInfo = null,
    };
    try runtime._driver.fromResult(runtime._driver.vkBeginCommandBuffer(command_buffer, &begin_info));

    const shader_access = driver_mod.VK_ACCESS_SHADER_READ_BIT |
        driver_mod.VK_ACCESS_SHADER_WRITE_BIT;
    switch (direction) {
        .upload => recordBufferBarrier(
            &runtime._driver,
            command_buffer,
            target._buffer,
            bytes,
            shader_access,
            driver_mod.VK_ACCESS_TRANSFER_WRITE_BIT,
            driver_mod.VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
            driver_mod.VK_PIPELINE_STAGE_TRANSFER_BIT,
        ),
        .download => recordBufferBarrier(
            &runtime._driver,
            command_buffer,
            target._buffer,
            bytes,
            driver_mod.VK_ACCESS_SHADER_WRITE_BIT,
            driver_mod.VK_ACCESS_TRANSFER_READ_BIT,
            driver_mod.VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
            driver_mod.VK_PIPELINE_STAGE_TRANSFER_BIT,
        ),
    }
    const copy = VkBufferCopy{ .srcOffset = 0, .dstOffset = 0, .size = bytes };
    runtime._driver.vkCmdCopyBuffer(
        command_buffer,
        if (direction == .upload) staging.buffer else target._buffer,
        if (direction == .upload) target._buffer else staging.buffer,
        1,
        @ptrCast(&copy),
    );
    switch (direction) {
        .upload => recordBufferBarrier(
            &runtime._driver,
            command_buffer,
            target._buffer,
            bytes,
            driver_mod.VK_ACCESS_TRANSFER_WRITE_BIT,
            shader_access,
            driver_mod.VK_PIPELINE_STAGE_TRANSFER_BIT,
            driver_mod.VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
        ),
        .download => recordBufferBarrier(
            &runtime._driver,
            command_buffer,
            target._buffer,
            bytes,
            driver_mod.VK_ACCESS_TRANSFER_READ_BIT,
            shader_access,
            driver_mod.VK_PIPELINE_STAGE_TRANSFER_BIT,
            driver_mod.VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
        ),
    }
    if (direction == .download) recordHostReadBarrier(&runtime._driver, command_buffer);
    try runtime._driver.fromResult(runtime._driver.vkEndCommandBuffer(command_buffer));
    try stream_mod.submitStreamCommandBuffer(stream, command_buffer);
    try stream.synchronize();
}

pub const DeviceBuffer = struct {
    _runtime: *Runtime,
    _buffer: VkBuffer,
    _allocation: memory_mod.Allocation,
    size: usize,

    pub fn alloc(runtime: *Runtime, bytes: usize) Error!DeviceBuffer {
        return allocIn(runtime, bytes, .device);
    }

    pub fn allocIn(runtime: *Runtime, bytes: usize, preference: MemoryPreference) Error!DeviceBuffer {
        if (bytes == 0) return Error.InitializationFailed;
        const buffer_ci = driver_mod.VkBufferCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .size = bytes,
            .usage = device_buffer_usage,
            .sharingMode = driver_mod.VK_SHARING_MODE_EXCLUSIVE,
            .queueFamilyIndexCount = 0,
            .pQueueFamilyIndices = null,
        };
        var buffer: VkBuffer = null;
        try observation.result(runtime.observer, .buffer, bytes, runtime._driver.fromResult(runtime._driver.vkCreateBuffer(
            runtime._logical_device,
            &buffer_ci,
            null,
            &buffer,
        )));
        errdefer {
            runtime._driver.vkDestroyBuffer(runtime._logical_device, buffer, null);
            observation.release(runtime.observer, .buffer, bytes, true);
        }

        var requirements: VkMemoryRequirements = undefined;
        runtime._driver.vkGetBufferMemoryRequirements(runtime._logical_device, buffer, &requirements);
        const allocation = try runtime._memory.allocate(
            &runtime._driver,
            runtime._logical_device,
            requirements,
            preference,
        );
        errdefer runtime._memory.release(allocation);
        try runtime._driver.fromResult(runtime._driver.vkBindBufferMemory(
            runtime._logical_device,
            buffer,
            runtime._memory.deviceMemory(allocation),
            allocation.offset,
        ));
        return .{
            ._runtime = runtime,
            ._buffer = buffer,
            ._allocation = allocation,
            .size = bytes,
        };
    }

    pub fn deinit(self: *DeviceBuffer) void {
        self._runtime._driver.vkDestroyBuffer(self._runtime._logical_device, self._buffer, null);
        observation.release(self._runtime.observer, .buffer, self.size, false);
        self._runtime._memory.release(self._allocation);
        self.* = undefined;
    }

    pub fn copyFromHost(self: *DeviceBuffer, host: []const u8) Error!void {
        if (host.len > self.size) return Error.InitializationFailed;
        if (host.len == 0) {
            observation.noop(self._runtime.observer, true);
            return;
        }
        const route: observation.Route = if (self._runtime._memory.mapped(self._allocation) != null) .mapped_upload else .staged_upload;
        observation.transferAttempt(self._runtime.observer, route, host.len);
        errdefer observation.transferFailure(self._runtime.observer, route);
        if (self._runtime._memory.mapped(self._allocation)) |mapped| {
            @memcpy(mapped[0..host.len], host);
            try self._runtime._memory.flush(&self._runtime._driver, self._runtime._logical_device, .{
                .block_index = self._allocation.block_index,
                .offset = self._allocation.offset,
                .size = host.len,
            });
            observation.transferComplete(self._runtime.observer, route, host.len);
            return;
        }
        var staging = try TransferBuffer.init(self._runtime, host.len);
        defer staging.deinit();
        const mapped = self._runtime._memory.mapped(staging.allocation) orelse return Error.MemoryMapFailed;
        @memcpy(mapped[0..host.len], host);
        try self._runtime._memory.flush(&self._runtime._driver, self._runtime._logical_device, staging.allocation);
        try transferDeviceBuffer(self, &staging, host.len, .upload);
        observation.transferComplete(self._runtime.observer, route, host.len);
    }

    pub fn copyToHost(self: *DeviceBuffer, host: []u8) Error!void {
        if (host.len < self.size) return Error.InitializationFailed;
        if (self.size == 0) {
            observation.noop(self._runtime.observer, false);
            return;
        }
        const route: observation.Route = if (self._runtime._memory.mapped(self._allocation) != null) .mapped_download else .staged_download;
        observation.transferAttempt(self._runtime.observer, route, self.size);
        errdefer observation.transferFailure(self._runtime.observer, route);
        if (self._runtime._memory.mapped(self._allocation)) |mapped| {
            try awaitHostReads(self._runtime);
            try self._runtime._memory.invalidate(&self._runtime._driver, self._runtime._logical_device, self._allocation);
            @memcpy(host[0..self.size], mapped[0..self.size]);
            observation.transferComplete(self._runtime.observer, route, self.size);
            return;
        }
        var staging = try TransferBuffer.init(self._runtime, self.size);
        defer staging.deinit();
        try transferDeviceBuffer(self, &staging, self.size, .download);
        try self._runtime._memory.invalidate(&self._runtime._driver, self._runtime._logical_device, staging.allocation);
        const mapped = self._runtime._memory.mapped(staging.allocation) orelse return Error.MemoryMapFailed;
        @memcpy(host[0..self.size], mapped[0..self.size]);
        observation.transferComplete(self._runtime.observer, route, self.size);
    }
};
