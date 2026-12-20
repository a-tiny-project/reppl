const std = @import("std");
const driver_mod = @import("gpu_driver").vulkan;
const observation = @import("observation.zig");
const device_mod = @import("device.zig");

const Error = driver_mod.Error;
const Runtime = device_mod.Runtime;
const VkCommandPool = driver_mod.VkCommandPool;
const VkCommandBuffer = driver_mod.VkCommandBuffer;
const VkSemaphore = driver_mod.VkSemaphore;
const VkQueryPool = driver_mod.VkQueryPool;
const VkDescriptorSet = driver_mod.VkDescriptorSet;
const VkDescriptorSetLayout = driver_mod.VkDescriptorSetLayout;
const VkDescriptorPool = driver_mod.VkDescriptorPool;

pub const max_descriptor_sets_per_stream: u32 = 1024;
pub const max_buffers_per_set: u32 = 64;
pub const max_retired_command_buffers: usize = 64;
pub const max_retired_descriptor_sets: usize = 64;
pub const pipeline_stage_2_all_commands: u64 = 0x10000;

pub fn semaphoreInfo(semaphore: VkSemaphore, value: u64) driver_mod.VkSemaphoreSubmitInfo {
    return .{
        .sType = driver_mod.VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO,
        .pNext = null,
        .semaphore = semaphore,
        .value = value,
        .stageMask = pipeline_stage_2_all_commands,
        .deviceIndex = 0,
    };
}

const RetiredCommandBuffer = struct {
    command_buffer: VkCommandBuffer,
    ready_value: u64,
};

const RetiredDescriptorSet = struct {
    descriptor_set: VkDescriptorSet,
    layout: VkDescriptorSetLayout,
    ready_value: u64,
};

pub const Stream = struct {
    _runtime: *Runtime,
    _command_pool: VkCommandPool,
    _semaphore: VkSemaphore,
    counter: u64,
    is_default: bool,
    poisoned: bool,
    _descriptor_pool: VkDescriptorPool = null,
    _retired_command_buffers: [max_retired_command_buffers]RetiredCommandBuffer = undefined,
    _observed_command_buffers: u64 = 0,
    _observed_descriptor_sets: u64 = 0,
    _retired_command_buffer_count: usize = 0,
    _retired_descriptor_sets: [max_retired_descriptor_sets]RetiredDescriptorSet = undefined,
    _retired_descriptor_set_count: usize = 0,

    pub fn synchronize(self: *Stream) Error!void {
        if (self.poisoned) return Error.StreamPoisoned;
        var sem_handle = self._semaphore;
        var target = self.counter;
        const wait_info = driver_mod.VkSemaphoreWaitInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO,
            .pNext = null,
            .flags = 0,
            .semaphoreCount = 1,
            .pSemaphores = @ptrCast(&sem_handle),
            .pValues = @ptrCast(&target),
        };
        self._runtime._driver.fromResult(self._runtime._driver.vkWaitSemaphores(
            self._runtime._logical_device,
            &wait_info,
            driver_mod.VK_WHOLE_TIMEOUT,
        )) catch |err| {
            self.poisoned = true;
            return err;
        };
    }

    pub fn query(self: *Stream) Error!bool {
        if (self.poisoned) return Error.StreamPoisoned;
        var value: u64 = 0;
        self._runtime._driver.fromResult(self._runtime._driver.vkGetSemaphoreCounterValue(
            self._runtime._logical_device,
            self._semaphore,
            &value,
        )) catch |err| {
            self.poisoned = true;
            return err;
        };
        return value >= self.counter;
    }
};

fn streamCompletedValue(stream: *Stream) Error!u64 {
    const rt = stream._runtime;
    const drv = &rt._driver;
    var completed: u64 = 0;
    try drv.fromResult(drv.vkGetSemaphoreCounterValue(
        rt._logical_device,
        stream._semaphore,
        &completed,
    ));
    return completed;
}

pub fn createStreamResources(rt: *Runtime, stream: *Stream) Error!void {
    const pool_ci = driver_mod.VkCommandPoolCreateInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .pNext = null,
        .flags = driver_mod.VK_COMMAND_POOL_CREATE_TRANSIENT_BIT |
            driver_mod.VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
        .queueFamilyIndex = rt.device.queueFamilyIndex(),
    };
    var pool: VkCommandPool = null;
    try observation.result(rt.observer, .command_pool, 0, rt._driver.fromResult(rt._driver.vkCreateCommandPool(
        rt._logical_device,
        &pool_ci,
        null,
        &pool,
    )));
    errdefer {
        rt._driver.vkDestroyCommandPool(rt._logical_device, pool, null);
        observation.release(rt.observer, .command_pool, 0, true);
    }

    const timeline_info = driver_mod.VkSemaphoreTypeCreateInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO,
        .pNext = null,
        .semaphoreType = driver_mod.VK_SEMAPHORE_TYPE_TIMELINE,
        .initialValue = 0,
    };
    const sem_ci = driver_mod.VkSemaphoreCreateInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO,
        .pNext = @ptrCast(&timeline_info),
        .flags = 0,
    };
    var sem: VkSemaphore = null;
    try observation.result(rt.observer, .semaphore, 0, rt._driver.fromResult(rt._driver.vkCreateSemaphore(
        rt._logical_device,
        &sem_ci,
        null,
        &sem,
    )));

    stream._command_pool = pool;
    stream._semaphore = sem;
}

pub fn releaseStreamResources(rt: *Runtime, stream: *Stream) void {
    if (stream._descriptor_pool != null) {
        rt._driver.vkDestroyDescriptorPool(rt._logical_device, stream._descriptor_pool, null);
        observation.release(rt.observer, .descriptor_pool, 0, false);
        stream._descriptor_pool = null;
        while (stream._observed_descriptor_sets != 0) : (stream._observed_descriptor_sets -= 1) observation.release(rt.observer, .descriptor_set, 0, false);
        stream._retired_descriptor_set_count = 0;
    }
    stream._retired_command_buffer_count = 0;
    if (stream._semaphore != null) {
        rt._driver.vkDestroySemaphore(rt._logical_device, stream._semaphore, null);
        observation.release(rt.observer, .semaphore, 0, false);
        stream._semaphore = null;
    }
    if (stream._command_pool != null) {
        rt._driver.vkDestroyCommandPool(rt._logical_device, stream._command_pool, null);
        observation.release(rt.observer, .command_pool, 0, false);
        while (stream._observed_command_buffers != 0) : (stream._observed_command_buffers -= 1) observation.release(rt.observer, .command_buffer, 0, false);
        stream._command_pool = null;
    }
}

pub fn ensureDescriptorPool(stream: *Stream) Error!void {
    if (stream._descriptor_pool != null) return;
    const pool_sizes = [_]driver_mod.VkDescriptorPoolSize{.{
        .type = driver_mod.VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
        .descriptorCount = max_descriptor_sets_per_stream * max_buffers_per_set,
    }};
    const ci = driver_mod.VkDescriptorPoolCreateInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .pNext = null,
        .flags = 0,
        .maxSets = max_descriptor_sets_per_stream,
        .poolSizeCount = pool_sizes.len,
        .pPoolSizes = @ptrCast(&pool_sizes),
    };
    var pool: VkDescriptorPool = null;
    try observation.result(stream._runtime.observer, .descriptor_pool, 0, stream._runtime._driver.fromResult(stream._runtime._driver.vkCreateDescriptorPool(
        stream._runtime._logical_device,
        &ci,
        null,
        &pool,
    )));
    stream._descriptor_pool = pool;
}

pub fn acquireStreamCommandBuffer(stream: *Stream) Error!VkCommandBuffer {
    const rt = stream._runtime;
    const drv = &rt._driver;
    if (stream._retired_command_buffer_count != 0) {
        const completed = try streamCompletedValue(stream);
        var i: usize = 0;
        while (i < stream._retired_command_buffer_count) {
            const retired = stream._retired_command_buffers[i];
            if (retired.ready_value <= completed) {
                stream._retired_command_buffer_count -= 1;
                if (i != stream._retired_command_buffer_count) {
                    stream._retired_command_buffers[i] =
                        stream._retired_command_buffers[stream._retired_command_buffer_count];
                }
                try drv.fromResult(drv.vkResetCommandBuffer(retired.command_buffer, 0));
                return retired.command_buffer;
            }
            i += 1;
        }
    }

    if (stream._retired_command_buffer_count == stream._retired_command_buffers.len) {
        try stream.synchronize();
        stream._retired_command_buffer_count -= 1;
        const retired = stream._retired_command_buffers[stream._retired_command_buffer_count];
        try drv.fromResult(drv.vkResetCommandBuffer(retired.command_buffer, 0));
        return retired.command_buffer;
    }

    var cb: VkCommandBuffer = null;
    const cb_alloc_info = driver_mod.VkCommandBufferAllocateInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .pNext = null,
        .commandPool = stream._command_pool,
        .level = driver_mod.VK_COMMAND_BUFFER_LEVEL_PRIMARY,
        .commandBufferCount = 1,
    };
    try observation.result(rt.observer, .command_buffer, 0, drv.fromResult(drv.vkAllocateCommandBuffers(rt._logical_device, &cb_alloc_info, @ptrCast(&cb))));
    if (rt.observer) |o| o.add(&stream._observed_command_buffers, 1);
    return cb;
}

pub fn retireStreamCommandBuffer(stream: *Stream, command_buffer: VkCommandBuffer, ready_value: u64) void {
    std.debug.assert(stream._retired_command_buffer_count < stream._retired_command_buffers.len);
    stream._retired_command_buffers[stream._retired_command_buffer_count] = .{
        .command_buffer = command_buffer,
        .ready_value = ready_value,
    };
    stream._retired_command_buffer_count += 1;
}

pub fn acquireStreamDescriptorSet(stream: *Stream, layout: VkDescriptorSetLayout) Error!VkDescriptorSet {
    try ensureDescriptorPool(stream);
    const rt = stream._runtime;
    const drv = &rt._driver;

    if (stream._retired_descriptor_set_count != 0) {
        const completed = try streamCompletedValue(stream);
        var i: usize = 0;
        while (i < stream._retired_descriptor_set_count) {
            const retired = stream._retired_descriptor_sets[i];
            if (retired.layout == layout and retired.ready_value <= completed) {
                stream._retired_descriptor_set_count -= 1;
                if (i != stream._retired_descriptor_set_count) {
                    stream._retired_descriptor_sets[i] =
                        stream._retired_descriptor_sets[stream._retired_descriptor_set_count];
                }
                return retired.descriptor_set;
            }
            i += 1;
        }
    }

    if (stream._retired_descriptor_set_count == stream._retired_descriptor_sets.len) {
        try stream.synchronize();
        try drv.fromResult(drv.vkResetDescriptorPool(rt._logical_device, stream._descriptor_pool, 0));
        while (stream._observed_descriptor_sets != 0) : (stream._observed_descriptor_sets -= 1) observation.release(rt.observer, .descriptor_set, 0, false);
        stream._retired_descriptor_set_count = 0;
    }

    var ds: VkDescriptorSet = null;
    var set_layout_local = layout;
    const ds_alloc_info = driver_mod.VkDescriptorSetAllocateInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .pNext = null,
        .descriptorPool = stream._descriptor_pool,
        .descriptorSetCount = 1,
        .pSetLayouts = @ptrCast(&set_layout_local),
    };
    try observation.result(rt.observer, .descriptor_set, 0, drv.fromResult(drv.vkAllocateDescriptorSets(rt._logical_device, &ds_alloc_info, @ptrCast(&ds))));
    if (rt.observer) |o| o.add(&stream._observed_descriptor_sets, 1);
    return ds;
}

pub fn retireStreamDescriptorSet(
    stream: *Stream,
    descriptor_set: VkDescriptorSet,
    layout: VkDescriptorSetLayout,
    ready_value: u64,
) void {
    std.debug.assert(stream._retired_descriptor_set_count < stream._retired_descriptor_sets.len);
    stream._retired_descriptor_sets[stream._retired_descriptor_set_count] = .{
        .descriptor_set = descriptor_set,
        .layout = layout,
        .ready_value = ready_value,
    };
    stream._retired_descriptor_set_count += 1;
}

pub fn submitStreamCommandBuffer(stream: *Stream, command_buffer: VkCommandBuffer) Error!void {
    const runtime = stream._runtime;
    const driver = &runtime._driver;
    const wait_info = semaphoreInfo(stream._semaphore, stream.counter);
    const signal_value = stream.counter + 1;
    const signal_info = semaphoreInfo(stream._semaphore, signal_value);
    const command_info = driver_mod.VkCommandBufferSubmitInfo{
        .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO,
        .pNext = null,
        .commandBuffer = command_buffer,
        .deviceMask = 0,
    };
    const submit = driver_mod.VkSubmitInfo2{
        .sType = driver_mod.VK_STRUCTURE_TYPE_SUBMIT_INFO_2,
        .pNext = null,
        .flags = 0,
        .waitSemaphoreInfoCount = 1,
        .pWaitSemaphoreInfos = @ptrCast(&wait_info),
        .commandBufferInfoCount = 1,
        .pCommandBufferInfos = @ptrCast(&command_info),
        .signalSemaphoreInfoCount = 1,
        .pSignalSemaphoreInfos = @ptrCast(&signal_info),
    };
    try driver.fromResult(driver.vkQueueSubmit2(runtime._queue, 1, @ptrCast(&submit), null));
    retireStreamCommandBuffer(stream, command_buffer, signal_value);
    stream.counter = signal_value;
}

pub const Event = struct {
    _runtime: *Runtime,
    _semaphore: VkSemaphore,
    _query_pool: VkQueryPool,
    value: u64,
    recorded: bool,
    timestamp_recorded: bool,

    pub fn record(self: *Event, stream: *Stream) Error!void {
        if (stream.poisoned) return Error.StreamPoisoned;
        if (self._query_pool == 0) {
            self._semaphore = stream._semaphore;
            self.value = stream.counter;
            self.recorded = true;
            self.timestamp_recorded = false;
            return;
        }

        errdefer stream.poisoned = true;
        const rt = self._runtime;
        const drv = &rt._driver;

        const cb = try acquireStreamCommandBuffer(stream);

        const begin_info = driver_mod.VkCommandBufferBeginInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
            .pNext = null,
            .flags = driver_mod.VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT,
            .pInheritanceInfo = null,
        };
        try drv.fromResult(drv.vkBeginCommandBuffer(cb, &begin_info));
        drv.vkCmdResetQueryPool(cb, self._query_pool, 0, 1);
        drv.vkCmdWriteTimestamp(cb, driver_mod.VK_PIPELINE_STAGE_ALL_COMMANDS_BIT, self._query_pool, 0);
        try drv.fromResult(drv.vkEndCommandBuffer(cb));

        try submitStreamCommandBuffer(stream, cb);
        self._semaphore = stream._semaphore;
        self.value = stream.counter;
        self.recorded = true;
        self.timestamp_recorded = true;
    }

    pub fn synchronize(self: *Event) Error!void {
        var sem_handle = self._semaphore;
        var target = self.value;
        const wait_info = driver_mod.VkSemaphoreWaitInfo{
            .sType = driver_mod.VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO,
            .pNext = null,
            .flags = 0,
            .semaphoreCount = 1,
            .pSemaphores = @ptrCast(&sem_handle),
            .pValues = @ptrCast(&target),
        };
        try self._runtime._driver.fromResult(self._runtime._driver.vkWaitSemaphores(
            self._runtime._logical_device,
            &wait_info,
            driver_mod.VK_WHOLE_TIMEOUT,
        ));
    }

    pub fn query(self: *Event) Error!bool {
        var value: u64 = 0;
        try self._runtime._driver.fromResult(self._runtime._driver.vkGetSemaphoreCounterValue(
            self._runtime._logical_device,
            self._semaphore,
            &value,
        ));
        return value >= self.value;
    }

    pub fn elapsedNs(self: *Event, start: *Event) Error!u64 {
        if (!self.recorded or !start.recorded) return Error.InitializationFailed;
        if (!self.timestamp_recorded or !start.timestamp_recorded) return Error.FeatureNotPresent;
        const start_ticks = try start.timestampTicks();
        const end_ticks = try self.timestampTicks();
        const valid_bits = self._runtime._queue_timestamp_valid_bits;
        if (valid_bits == 0 or self._runtime._timestamp_period_ns <= 0) return Error.FeatureNotPresent;

        const delta_ticks = if (valid_bits >= 64)
            end_ticks -% start_ticks
        else blk: {
            const mask = (@as(u64, 1) << @intCast(valid_bits)) - 1;
            break :blk (end_ticks -% start_ticks) & mask;
        };
        const elapsed_float = @as(f64, @floatFromInt(delta_ticks)) * @as(f64, self._runtime._timestamp_period_ns);
        if (!std.math.isFinite(elapsed_float) or elapsed_float > @as(f64, @floatFromInt(std.math.maxInt(u64)))) return Error.VulkanUnknown;
        return @intFromFloat(@round(elapsed_float));
    }

    fn timestampTicks(self: *Event) Error!u64 {
        var value: u64 = 0;
        try self._runtime._driver.fromResult(self._runtime._driver.vkGetQueryPoolResults(
            self._runtime._logical_device,
            self._query_pool,
            0,
            1,
            @sizeOf(u64),
            @ptrCast(&value),
            @sizeOf(u64),
            driver_mod.VK_QUERY_RESULT_64_BIT,
        ));
        return value;
    }
};
