const std = @import("std");
const driver_mod = @import("gpu_driver").vulkan;
const memory_mod = @import("memory.zig");
const stream_mod = @import("stream.zig");
const buffer_mod = @import("buffer.zig");
const raster_mod = @import("raster.zig");

const Driver = driver_mod.Driver;
const Error = driver_mod.Error;
const Stream = stream_mod.Stream;
const Raster = raster_mod.Raster;
const Attachment = raster_mod.Attachment;

const VkBuffer = driver_mod.VkBuffer;
const VkCommandBuffer = driver_mod.VkCommandBuffer;
const VkFormat = driver_mod.VkFormat;
const VkImage = driver_mod.VkImage;
const VkImageAspectFlags = driver_mod.VkImageAspectFlags;
const VkImageLayout = driver_mod.VkImageLayout;
const VkImageUsageFlags = driver_mod.VkImageUsageFlags;
const VkImageView = driver_mod.VkImageView;

const all_access = driver_mod.VK_ACCESS_MEMORY_READ_BIT | driver_mod.VK_ACCESS_MEMORY_WRITE_BIT;

pub fn homeLayout(usage: VkImageUsageFlags) VkImageLayout {
    if (usage & driver_mod.VK_IMAGE_USAGE_SAMPLED_BIT != 0) return driver_mod.VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL;
    if (usage & driver_mod.VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT != 0) return driver_mod.VK_IMAGE_LAYOUT_DEPTH_ATTACHMENT_OPTIMAL;
    if (usage & driver_mod.VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT != 0) return driver_mod.VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL;
    return driver_mod.VK_IMAGE_LAYOUT_GENERAL;
}

pub const ImageDesc = struct {
    width: u32,
    height: u32,
    format: VkFormat,
    usage: VkImageUsageFlags,
    aspect: VkImageAspectFlags,
    texel_bytes: u32,
    mip_levels: u32 = 1,
};

pub const Backing = union(enum) {
    pooled: memory_mod.Allocation,
    dedicated: driver_mod.VkDeviceMemory,
};

pub const Image = struct {
    image: VkImage,
    view: VkImageView,
    backing: Backing,
    width: u32,
    height: u32,
    format: VkFormat,
    aspect: VkImageAspectFlags,
    texel_bytes: u32,
    home: VkImageLayout,
    levels: u32,

    pub fn create(raster: *Raster, desc: ImageDesc) Error!Image {
        std.debug.assert(desc.texel_bytes != 0);
        if (desc.width == 0 or desc.height == 0) return Error.InitializationFailed;
        if (desc.width > raster.max_image_extent or desc.height > raster.max_image_extent) return Error.InitializationFailed;
        const rt = raster.runtime;
        const drv = &rt._driver;
        const ci = driver_mod.VkImageCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .imageType = driver_mod.VK_IMAGE_TYPE_2D,
            .format = desc.format,
            .extent = .{ .width = desc.width, .height = desc.height, .depth = 1 },
            .mipLevels = desc.mip_levels,
            .arrayLayers = 1,
            .samples = driver_mod.VK_SAMPLE_COUNT_1_BIT,
            .tiling = driver_mod.VK_IMAGE_TILING_OPTIMAL,
            .usage = desc.usage,
            .sharingMode = driver_mod.VK_SHARING_MODE_EXCLUSIVE,
            .queueFamilyIndexCount = 0,
            .pQueueFamilyIndices = null,
            .initialLayout = driver_mod.VK_IMAGE_LAYOUT_UNDEFINED,
        };
        var image: VkImage = 0;
        try drv.fromResult(drv.vkCreateImage(rt._logical_device, &ci, null, &image));
        errdefer drv.vkDestroyImage(rt._logical_device, image, null);

        var requirements: driver_mod.VkMemoryRequirements = undefined;
        drv.vkGetImageMemoryRequirements(rt._logical_device, image, &requirements);
        const allocation = try rt._memory.allocate(drv, rt._logical_device, granular(requirements, raster.buffer_image_granularity), .device);
        errdefer rt._memory.release(allocation);
        try drv.fromResult(drv.vkBindImageMemory(
            rt._logical_device,
            image,
            rt._memory.deviceMemory(allocation),
            allocation.offset,
        ));

        const view_ci = driver_mod.VkImageViewCreateInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO,
            .pNext = null,
            .flags = 0,
            .image = image,
            .viewType = driver_mod.VK_IMAGE_VIEW_TYPE_2D,
            .format = desc.format,
            .components = .{},
            .subresourceRange = levelRange(desc.aspect, desc.mip_levels),
        };
        var view: VkImageView = 0;
        try drv.fromResult(drv.vkCreateImageView(rt._logical_device, &view_ci, null, &view));
        errdefer drv.vkDestroyImageView(rt._logical_device, view, null);

        const created = Image{
            .image = image,
            .view = view,
            .backing = .{ .pooled = allocation },
            .width = desc.width,
            .height = desc.height,
            .format = desc.format,
            .aspect = desc.aspect,
            .texel_bytes = desc.texel_bytes,
            .home = homeLayout(desc.usage),
            .levels = desc.mip_levels,
        };
        const stream = try rt.defaultStream();
        const cb = try beginOneShot(stream);
        recordBarrier(drv, cb, &.{created.transition(driver_mod.VK_IMAGE_LAYOUT_UNDEFINED, created.home)});
        try finishOneShot(stream, cb);
        return created;
    }

    pub fn destroy(self: *Image, raster: *Raster) void {
        raster.idle();
        const rt = raster.runtime;
        rt._driver.vkDestroyImageView(rt._logical_device, self.view, null);
        rt._driver.vkDestroyImage(rt._logical_device, self.image, null);
        switch (self.backing) {
            .pooled => |allocation| rt._memory.release(allocation),
            .dedicated => |memory| rt._driver.vkFreeMemory(rt._logical_device, memory, null),
        }
        self.* = undefined;
    }

    pub fn levelExtent(self: *const Image, level: u32) [2]u32 {
        std.debug.assert(level < self.levels);
        const shift: u5 = @intCast(level);
        return .{ @max(1, self.width >> shift), @max(1, self.height >> shift) };
    }

    pub fn byteSize(self: *const Image, level: u32) usize {
        const extent = self.levelExtent(level);
        return @as(usize, extent[0]) * @as(usize, extent[1]) * @as(usize, self.texel_bytes);
    }

    pub fn write(self: *const Image, raster: *Raster, bytes: []const u8, level: u32) Error!void {
        if (level >= self.levels) return Error.InitializationFailed;
        if (bytes.len != self.byteSize(level)) return Error.InitializationFailed;
        const rt = raster.runtime;
        var staging = try buffer_mod.TransferBuffer.init(rt, bytes.len);
        defer staging.deinit();
        const mapped = rt._memory.mapped(staging.allocation) orelse return Error.MemoryMapFailed;
        @memcpy(mapped[0..bytes.len], bytes);
        try rt._memory.flush(&rt._driver, rt._logical_device, staging.allocation);
        try self.copy(raster, staging.buffer, .upload, level);
    }

    pub fn read(self: *const Image, raster: *Raster, bytes: []u8, level: u32) Error!void {
        if (level >= self.levels) return Error.InitializationFailed;
        if (bytes.len != self.byteSize(level)) return Error.InitializationFailed;
        const rt = raster.runtime;
        var staging = try buffer_mod.TransferBuffer.init(rt, bytes.len);
        defer staging.deinit();
        try self.copy(raster, staging.buffer, .download, level);
        try rt._memory.invalidate(&rt._driver, rt._logical_device, staging.allocation);
        const mapped = rt._memory.mapped(staging.allocation) orelse return Error.MemoryMapFailed;
        @memcpy(bytes, mapped[0..bytes.len]);
    }

    fn copy(
        self: *const Image,
        raster: *Raster,
        buffer: VkBuffer,
        direction: enum { upload, download },
        level: u32,
    ) Error!void {
        const extent = self.levelExtent(level);
        const rt = raster.runtime;
        const drv = &rt._driver;
        const stream = try rt.defaultStream();
        const cb = try beginOneShot(stream);
        const transfer_layout = switch (direction) {
            .upload => driver_mod.VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
            .download => driver_mod.VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
        };
        recordBarrier(drv, cb, &.{self.transition(self.home, transfer_layout)});
        const region = driver_mod.VkBufferImageCopy{
            .bufferOffset = 0,
            .bufferRowLength = 0,
            .bufferImageHeight = 0,
            .imageSubresource = .{ .aspectMask = self.aspect, .mipLevel = level, .baseArrayLayer = 0, .layerCount = 1 },
            .imageOffset = .{ .x = 0, .y = 0, .z = 0 },
            .imageExtent = .{ .width = extent[0], .height = extent[1], .depth = 1 },
        };
        switch (direction) {
            .upload => drv.vkCmdCopyBufferToImage(cb, buffer, self.image, transfer_layout, 1, @ptrCast(&region)),
            .download => drv.vkCmdCopyImageToBuffer(cb, self.image, transfer_layout, buffer, 1, @ptrCast(&region)),
        }
        recordBarrier(drv, cb, &.{self.transition(transfer_layout, self.home)});
        try finishOneShot(stream, cb);
    }

    pub fn transition(self: *const Image, old: VkImageLayout, new: VkImageLayout) driver_mod.VkImageMemoryBarrier {
        var barrier = layoutBarrier(self.image, self.aspect, old, new);
        barrier.subresourceRange = levelRange(self.aspect, self.levels);
        return barrier;
    }

    pub fn attachment(self: *const Image, clear: ?driver_mod.VkClearValue) Attachment {
        return .{
            .image = self.image,
            .view = self.view,
            .aspect = self.aspect,
            .width = self.width,
            .height = self.height,
            .before = self.home,
            .after = self.home,
            .clear = clear,
        };
    }
};

pub fn layoutBarrier(image: VkImage, aspect: VkImageAspectFlags, old: VkImageLayout, new: VkImageLayout) driver_mod.VkImageMemoryBarrier {
    return .{
        .sType = driver_mod.VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER,
        .pNext = null,
        .srcAccessMask = driver_mod.VK_ACCESS_MEMORY_WRITE_BIT,
        .dstAccessMask = all_access,
        .oldLayout = old,
        .newLayout = new,
        .srcQueueFamilyIndex = driver_mod.VK_QUEUE_FAMILY_IGNORED,
        .dstQueueFamilyIndex = driver_mod.VK_QUEUE_FAMILY_IGNORED,
        .image = image,
        .subresourceRange = subresourceRange(aspect),
    };
}

pub fn subresourceRange(aspect: VkImageAspectFlags) driver_mod.VkImageSubresourceRange {
    return levelRange(aspect, 1);
}

pub fn levelRange(aspect: VkImageAspectFlags, levels: u32) driver_mod.VkImageSubresourceRange {
    std.debug.assert(levels >= 1);
    return .{ .aspectMask = aspect, .baseMipLevel = 0, .levelCount = levels, .baseArrayLayer = 0, .layerCount = 1 };
}

pub fn granular(requirements: driver_mod.VkMemoryRequirements, granularity: u64) driver_mod.VkMemoryRequirements {
    std.debug.assert(granularity != 0);
    return .{
        .size = std.mem.alignForward(u64, requirements.size, granularity),
        .alignment = @max(requirements.alignment, granularity),
        .memoryTypeBits = requirements.memoryTypeBits,
    };
}

pub fn recordBarrier(drv: *const Driver, cb: VkCommandBuffer, images: []const driver_mod.VkImageMemoryBarrier) void {
    const memory = driver_mod.VkMemoryBarrier{
        .srcAccessMask = driver_mod.VK_ACCESS_MEMORY_WRITE_BIT,
        .dstAccessMask = all_access,
    };
    drv.vkCmdPipelineBarrier(
        cb,
        driver_mod.VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,
        driver_mod.VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,
        0,
        1,
        @ptrCast(&memory),
        0,
        null,
        @intCast(images.len),
        if (images.len == 0) null else images.ptr,
    );
}

pub fn beginOneShot(stream: *Stream) Error!VkCommandBuffer {
    if (stream.poisoned) return Error.StreamPoisoned;
    const cb = try stream_mod.acquireStreamCommandBuffer(stream);
    try beginCommandBuffer(&stream._runtime._driver, cb, driver_mod.VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT);
    return cb;
}

fn finishOneShot(stream: *Stream, cb: VkCommandBuffer) Error!void {
    errdefer stream.poisoned = true;
    const drv = &stream._runtime._driver;
    buffer_mod.recordHostReadBarrier(drv, cb);
    try drv.fromResult(drv.vkEndCommandBuffer(cb));
    try stream_mod.submitStreamCommandBuffer(stream, cb);
    try stream.synchronize();
}

pub fn beginCommandBuffer(drv: *const Driver, cb: VkCommandBuffer, flags: driver_mod.VkCommandBufferUsageFlags) Error!void {
    const info = driver_mod.VkCommandBufferBeginInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .pNext = null,
        .flags = flags,
        .pInheritanceInfo = null,
    };
    try drv.fromResult(drv.vkBeginCommandBuffer(cb, &info));
}
