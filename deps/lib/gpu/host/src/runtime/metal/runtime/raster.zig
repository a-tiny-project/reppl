const std = @import("std");
const sys = @import("sys");

const runtime = @import("root.zig");
const Runtime = @import("device.zig").Runtime;
const LibrarySource = @import("device.zig").LibrarySource;
const object_mod = @import("object.zig");
const Allocator = std.mem.Allocator;
const foundation = sys.apple.foundation;
const metal = sys.apple.metal;
const objc = sys.apple.objc;

const native_available = metal.available;

pub const max_in_flight: usize = 3;
pub const max_drawable_slots: usize = 3;
pub const damage_history_depth: usize = 6;
pub const max_frame_rects: usize = 32;
pub const max_resolved_rects: usize = 64;
const max_presented_slots: usize = 16;

pub const DirtyRect = struct {
    x: u32,
    y: u32,
    width: u32,
    height: u32,

    pub fn clamped(self: DirtyRect, extent_w: u32, extent_h: u32) ?DirtyRect {
        if (self.width == 0 or self.height == 0) return null;
        if (self.x >= extent_w or self.y >= extent_h) return null;
        const w = @min(self.width, extent_w - self.x);
        const h = @min(self.height, extent_h - self.y);
        if (w == 0 or h == 0) return null;
        return .{ .x = self.x, .y = self.y, .width = w, .height = h };
    }

    pub fn contains(self: DirtyRect, other: DirtyRect) bool {
        return other.x >= self.x and
            other.y >= self.y and
            @as(u64, other.x) + other.width <= @as(u64, self.x) + self.width and
            @as(u64, other.y) + other.height <= @as(u64, self.y) + self.height;
    }

    pub fn pixelCount(self: DirtyRect) u64 {
        return @as(u64, self.width) * @as(u64, self.height);
    }
};

pub const FrameDamage = struct {
    full_frame: bool = true,
    count: u32 = 0,
    rects: [max_frame_rects]DirtyRect = undefined,
};

pub const DrawableSlot = struct {
    backing_key: usize = 0,
    last_serial: u64 = 0,
};

pub const ResolvedDamage = struct {
    full_frame: bool = false,
    count: u32 = 0,
    rects: [max_resolved_rects]DirtyRect = undefined,

    pub fn slice(self: *const ResolvedDamage) []const DirtyRect {
        return self.rects[0..self.count];
    }

    pub fn totalPixels(self: *const ResolvedDamage) u64 {
        var total: u64 = 0;
        for (self.slice()) |rect| total += rect.pixelCount();
        return total;
    }
};

pub const DamageHistory = struct {
    width: u32 = 0,
    height: u32 = 0,
    serial: u64 = 0,
    frames: [damage_history_depth]FrameDamage = @splat(.{}),
    drawables: [max_drawable_slots]DrawableSlot = @splat(.{}),

    pub fn reset(self: *DamageHistory, width: u32, height: u32) void {
        self.* = .{
            .width = width,
            .height = height,
        };
    }

    fn pushFrame(
        self: *DamageHistory,
        regions: []const DirtyRect,
        extra_regions: []const DirtyRect,
        force_full: bool,
    ) void {
        var current = FrameDamage{ .full_frame = false, .count = 0 };
        if (force_full or self.width == 0 or self.height == 0) {
            current.full_frame = true;
        } else {
            for ([_][]const DirtyRect{ regions, extra_regions }) |list| {
                if (current.full_frame) break;
                for (list) |raw| {
                    const rect = raw.clamped(self.width, self.height) orelse continue;
                    if (rect.x == 0 and rect.y == 0 and rect.width == self.width and rect.height == self.height) {
                        current.full_frame = true;
                        current.count = 0;
                        break;
                    }
                    if (!addUniqueRect(&current.rects, &current.count, rect)) {
                        current.full_frame = true;
                        current.count = 0;
                        break;
                    }
                }
            }
        }

        self.serial += 1;
        self.frames[self.serial % damage_history_depth] = current;
    }

    pub fn recordUnpresented(
        self: *DamageHistory,
        regions: []const DirtyRect,
        extra_regions: []const DirtyRect,
        force_full: bool,
    ) void {
        self.pushFrame(regions, extra_regions, force_full);
    }

    pub fn recordAndResolve(
        self: *DamageHistory,
        backing_key: usize,
        regions: []const DirtyRect,
        extra_regions: []const DirtyRect,
        force_full: bool,
    ) ResolvedDamage {
        self.pushFrame(regions, extra_regions, force_full);

        const full_rect = DirtyRect{ .x = 0, .y = 0, .width = self.width, .height = self.height };
        var full_result = ResolvedDamage{ .full_frame = true, .count = 0 };
        if (self.width > 0 and self.height > 0) {
            full_result.rects[0] = full_rect;
            full_result.count = 1;
        }

        if (backing_key == 0) return full_result;

        var slot_index: ?usize = null;
        var oldest_index: usize = 0;
        for (self.drawables, 0..) |slot, i| {
            if (slot.backing_key == backing_key) {
                slot_index = i;
                break;
            }
            if (slot.last_serial < self.drawables[oldest_index].last_serial) {
                oldest_index = i;
            }
        }
        const chosen = slot_index orelse blk: {
            self.drawables[oldest_index] = .{
                .backing_key = backing_key,
                .last_serial = 0,
            };
            break :blk oldest_index;
        };

        const last_serial = self.drawables[chosen].last_serial;
        self.drawables[chosen].last_serial = self.serial;

        if (last_serial == 0 or self.serial - last_serial > damage_history_depth) {
            return full_result;
        }

        var resolved = ResolvedDamage{};
        var s = last_serial + 1;
        while (s <= self.serial) : (s += 1) {
            const entry = self.frames[s % damage_history_depth];
            if (entry.full_frame) return full_result;
            for (entry.rects[0..entry.count]) |rect| {
                if (!addUniqueRect(&resolved.rects, &resolved.count, rect)) {
                    return full_result;
                }
            }
        }
        return resolved;
    }
};

fn addUniqueRect(dest: anytype, count: *u32, candidate: DirtyRect) bool {
    var i: usize = 0;
    while (i < count.*) {
        if (dest[i].contains(candidate)) return true;
        if (candidate.contains(dest[i])) {
            count.* -= 1;
            dest[i] = dest[count.*];
            continue;
        }
        i += 1;
    }
    if (count.* >= dest.len) return false;
    dest[count.*] = candidate;
    count.* += 1;
    return true;
}

pub const PresentedCallback = struct {
    context: *anyopaque,
    token: u64 = 0,
    complete: *const fn (context: *anyopaque, token: u64, presented_time_s: f64, refresh_ns: u32) void,
};

pub const PresentationStats = struct {
    presented_count: u64 = 0,
    last_presented_time_s: f64 = 0,
    last_refresh_ns: u32 = 0,
    last_blitted_pixels: u64 = 0,
    last_blitted_regions: u32 = 0,
    full_blit_count: u64 = 0,
    partial_blit_count: u64 = 0,
    ring_waits: u64 = 0,
};

const PresentedSlot = struct {
    shared: *PresentedShared = undefined,
    in_use: bool = false,
    token: u64 = 0,
    callback: ?PresentedCallback = null,
};

pub const PresentedShared = struct {
    allocator: Allocator,
    mutex: sys.thread.Mutex = .{},
    callback_mutex: sys.thread.Mutex = .{},
    refs: std.atomic.Value(u32) = .init(1),
    active: bool = true,
    presented_count: u64 = 0,
    last_presented_time_s: f64 = 0,
    last_refresh_ns: u32 = 0,
    slots: [max_presented_slots]PresentedSlot = @splat(.{}),

    pub fn create(allocator: Allocator) runtime.Error!*PresentedShared {
        const self = allocator.create(PresentedShared) catch return error.OutOfMemory;
        self.* = .{ .allocator = allocator };
        for (&self.slots) |*slot| slot.shared = self;
        return self;
    }

    pub fn release(self: *PresentedShared) void {
        if (self.refs.fetchSub(1, .acq_rel) == 1) {
            const allocator = self.allocator;
            allocator.destroy(self);
        }
    }

    fn reserveSlot(self: *PresentedShared, callback: ?PresentedCallback) ?*PresentedSlot {
        self.mutex.lock();
        defer self.mutex.unlock();
        if (!self.active) return null;
        for (&self.slots) |*slot| {
            if (!slot.in_use) {
                slot.in_use = true;
                slot.token = if (callback) |cb| cb.token else 0;
                slot.callback = callback;
                _ = self.refs.fetchAdd(1, .acq_rel);
                return slot;
            }
        }
        return null;
    }

    fn cancelSlot(self: *PresentedShared, slot: *PresentedSlot) void {
        self.mutex.lock();
        slot.in_use = false;
        slot.callback = null;
        slot.token = 0;
        self.mutex.unlock();
        self.release();
    }

    pub fn attach(self: *PresentedShared, drawable: metal.Drawable, callback: ?PresentedCallback) void {
        if (comptime !native_available) return;
        const slot = self.reserveSlot(callback) orelse return;
        const block = metal.DrawablePresentedBlock.init(onPresented, slot);
        if (!metal.addDrawablePresentedHandler(drawable, &block)) {
            self.cancelSlot(slot);
        }
    }

    fn completeSlot(slot: *PresentedSlot, presented_time: f64) void {
        const self = slot.shared;
        self.callback_mutex.lock();
        self.mutex.lock();
        var refresh_ns: u32 = 0;
        if (presented_time > 0) {
            if (self.last_presented_time_s > 0 and presented_time > self.last_presented_time_s) {
                const delta = presented_time - self.last_presented_time_s;
                if (delta >= 0.002 and delta <= 0.045) {
                    refresh_ns = @intFromFloat(@round(delta * @as(f64, std.time.ns_per_s)));
                    self.last_refresh_ns = refresh_ns;
                }
            }
            self.last_presented_time_s = presented_time;
        }
        self.presented_count += 1;
        const active = self.active;
        const callback = slot.callback;
        const token = slot.token;
        slot.in_use = false;
        slot.callback = null;
        slot.token = 0;
        self.mutex.unlock();

        if (active) {
            if (callback) |cb| {
                cb.complete(cb.context, token, presented_time, refresh_ns);
            }
        }
        self.callback_mutex.unlock();

        self.release();
    }

    fn onPresented(block_ptr: *const anyopaque, drawable: metal.Drawable) callconv(.c) void {
        const slot: *PresentedSlot = @ptrCast(@alignCast(metal.DrawablePresentedBlock.contextOf(block_ptr).?));
        const presented_time = if (comptime native_available) metal.drawablePresentedTime(drawable) else 0;
        completeSlot(slot, presented_time);
    }

    pub fn deactivate(self: *PresentedShared) void {
        self.mutex.lock();
        self.active = false;
        for (&self.slots) |*slot| {
            slot.callback = null;
        }
        self.mutex.unlock();
        self.callback_mutex.lock();
        self.callback_mutex.unlock();
    }

    pub fn drainPendingBounded(self: *PresentedShared, max_wait_ms: u64) void {
        if (self.refs.load(.acquire) <= 1) return;
        const start = sys.time.awakeNow() catch {
            var spins: u64 = 0;
            while (self.refs.load(.acquire) > 1 and spins < max_wait_ms) : (spins += 1) {
                sys.time.sleepMilliseconds(1);
            }
            return;
        };
        const deadline = start.deadlineAfter(.fromMilliseconds(max_wait_ms));
        while (self.refs.load(.acquire) > 1) {
            const now = sys.time.awakeNow() catch break;
            if (now.reached(deadline)) break;
            sys.time.sleepMilliseconds(1);
        }
    }

    pub fn snapshot(self: *PresentedShared) struct { count: u64, time_s: f64, refresh_ns: u32 } {
        self.mutex.lock();
        defer self.mutex.unlock();
        return .{
            .count = self.presented_count,
            .time_s = self.last_presented_time_s,
            .refresh_ns = self.last_refresh_ns,
        };
    }
};

pub const Texture = struct {
    texture: metal.Texture,
    size: metal.Size,
    texel_bytes: u32,
    levels: u32 = 1,

    pub fn create(
        rt: *Runtime,
        format: metal.PixelFormat,
        width: u32,
        height: u32,
        texel_bytes: u32,
        usage: metal.TextureUsage,
        levels: u32,
    ) runtime.Error!Texture {
        if (comptime !native_available) return error.UnsupportedPlatform;
        std.debug.assert(levels >= 1);
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const texture = if (levels == 1)
            metal.newTexture2D(rt.device, format, width, height, usage, .private) orelse return error.OutOfMemory
        else
            metal.newTexture2DLevels(rt.device, format, width, height, levels, usage, .private) orelse
                return error.OutOfMemory;
        return .{
            .texture = texture,
            .size = .{ .width = width, .height = height, .depth = 1 },
            .texel_bytes = texel_bytes,
            .levels = levels,
        };
    }

    pub fn levelSize(self: *const Texture, level: u32) metal.Size {
        std.debug.assert(level < self.levels);
        const shift: u6 = @intCast(level);
        return .{ .width = @max(1, self.size.width >> shift), .height = @max(1, self.size.height >> shift), .depth = 1 };
    }

    pub fn deinit(self: *Texture) void {
        if (comptime !native_available) return;
        objc.release(self.texture);
        self.* = undefined;
    }
};

pub const Transfer = union(enum) {
    write: []const u8,
    read: []u8,
};

pub fn transferTexture(
    rt: *Runtime,
    texture: metal.Texture,
    size: metal.Size,
    level: u32,
    texel_bytes: u32,
    transfer: Transfer,
) runtime.Error!void {
    if (comptime !native_available) return error.UnsupportedPlatform;
    const bytes_per_row = size.width * texel_bytes;
    const byte_count: usize = @intCast(bytes_per_row * size.height);
    const length = switch (transfer) {
        .write => |bytes| bytes.len,
        .read => |bytes| bytes.len,
    };
    if (length != byte_count) return error.InvalidBuffer;
    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    const staging = metal.newBuffer(rt.device, byte_count) orelse return error.OutOfMemory;
    defer objc.release(staging);
    const contents: [*]u8 = @ptrCast(metal.bufferContents(staging) orelse return error.RuntimeUnavailable);
    switch (transfer) {
        .write => |bytes| @memcpy(contents[0..byte_count], bytes),
        .read => {},
    }
    var submission = try Submission.begin(rt, null, &.{});
    const blit = metal.blitCommandEncoder(submission.command_buffer) orelse return error.LaunchFailed;
    switch (transfer) {
        .write => metal.copyBufferToTextureLevel(blit, staging, bytes_per_row, texture, size, level),
        .read => metal.copyTextureLevelToBuffer(blit, texture, size, level, staging, bytes_per_row),
    }
    metal.endBlitEncoding(blit);
    try submission.finish(null);
    try submission.stream.synchronize();
    switch (transfer) {
        .write => {},
        .read => |bytes| @memcpy(bytes, contents[0..byte_count]),
    }
}

pub const VertexLayout = struct {
    buffer_index: u32,
    stride: u32,
    per_instance: bool,
};

pub const VertexAttribute = struct {
    location: u32,
    format: metal.VertexFormat,
    offset: u32,
    buffer_index: u32,
};

pub const PipelineDesc = struct {
    library: LibrarySource,
    vertex_entry: []const u8,
    fragment_entry: []const u8,
    color_format: metal.PixelFormat,
    blend: ?metal.Blend,
    depth_format: ?metal.PixelFormat,
    layouts: []const VertexLayout,
    attributes: []const VertexAttribute,
    indirect: bool,
};

pub fn createPipelineState(rt: *Runtime, desc: PipelineDesc) runtime.Error!metal.RenderPipelineState {
    if (comptime !native_available) return error.UnsupportedPlatform;
    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    const library = try rt.newLibrary(desc.library);
    defer objc.release(library);
    const vertex = try libraryFunction(library, desc.vertex_entry);
    defer objc.release(vertex);
    const fragment = try libraryFunction(library, desc.fragment_entry);
    defer objc.release(fragment);
    const vertex_descriptor = if (desc.layouts.len == 0) null else metal.vertexDescriptor() orelse
        return error.RuntimeUnavailable;
    if (vertex_descriptor) |descriptor| {
        for (desc.layouts) |layout| {
            metal.setVertexLayout(descriptor, layout.buffer_index, layout.stride, if (layout.per_instance) .per_instance else .per_vertex);
        }
        for (desc.attributes) |attribute| {
            metal.setVertexAttribute(descriptor, attribute.location, attribute.format, attribute.offset, attribute.buffer_index);
        }
    }
    var build_error: ?foundation.Error = null;
    return metal.newRenderPipelineState(rt.device, .{
        .vertex = vertex,
        .fragment = fragment,
        .vertex_descriptor = vertex_descriptor,
        .color_format = desc.color_format,
        .blend = desc.blend,
        .depth_format = desc.depth_format,
        .indirect = desc.indirect,
    }, &build_error) orelse {
        rt.recordCompileError(build_error);
        return error.CompilationFailed;
    };
}

fn libraryFunction(library: metal.Library, name: []const u8) runtime.Error!metal.Function {
    const name_string = foundation.stringFromBytes(name) orelse return error.InvalidArtifact;
    defer objc.release(name_string);
    return metal.newFunction(library, name_string) orelse error.InvalidArtifact;
}

pub fn createDepthState(rt: *Runtime, compare: metal.CompareFunction, write: bool) runtime.Error!metal.DepthStencilState {
    if (comptime !native_available) return error.UnsupportedPlatform;
    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    return metal.newDepthStencilState(rt.device, compare, write) orelse error.OutOfMemory;
}

pub fn createIndirectCommands(rt: *Runtime, count: u32) runtime.Error!metal.IndirectCommandBuffer {
    if (comptime !native_available) return error.UnsupportedPlatform;
    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    return metal.newIndirectCommandBuffer(rt.device, count) orelse error.OutOfMemory;
}

pub fn createSharedBuffer(rt: *Runtime, byte_size: usize) runtime.Error!metal.Buffer {
    if (comptime !native_available) return error.UnsupportedPlatform;
    var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
    defer pool.deinit();
    return metal.newBuffer(rt.device, byte_size) orelse error.OutOfMemory;
}

pub const Submission = struct {
    rt: *Runtime,
    stream: *runtime.Stream,
    command_buffer: metal.CommandBuffer,

    pub fn begin(rt: *Runtime, stream: ?*runtime.Stream, waits: []const *runtime.Event) runtime.Error!Submission {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const actual = stream orelse try rt.defaultStream();
        if (actual.failed) return error.LaunchFailed;
        for (waits) |event| if (!event.recorded) return error.InvalidEvent;
        const command_buffer = metal.commandBuffer(actual.command_queue) orelse return error.LaunchFailed;
        for (waits) |event| metal.encodeWaitForEvent(command_buffer, event.event, event.value);
        return .{ .rt = rt, .stream = actual, .command_buffer = command_buffer };
    }

    pub fn finish(self: *Submission, signal: ?*runtime.Event) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const signal_value = if (signal) |event| try event.reserveSignal() else 0;
        if (signal) |event| metal.encodeSignalEvent(self.command_buffer, event.event, signal_value);
        self.rt.observeCommandBuffer(self.command_buffer);
        metal.commit(self.command_buffer);
        self.stream.replaceLastCommandBuffer(self.command_buffer);
        if (signal) |event| {
            event.value = signal_value;
            event.recorded = true;
            event.replaceCommandBuffer(self.command_buffer);
        }
    }
};

const RingSlot = struct {
    signal_value: u64 = 0,
    command_buffer: ?metal.CommandBuffer = null,
};

pub const Surface = struct {
    layer: metal.Layer,
    parent: objc.Id,
    window: ?objc.Id = null,
    width: u32,
    height: u32,
    max_drawables: u32,
    display_sync: bool,
    presents_with_transaction: bool = false,
    ring_event: metal.SharedEvent,
    ring_slots: [max_in_flight]RingSlot = @splat(.{}),
    next_ring_slot: u32 = 0,
    next_signal_value: u64 = 1,
    damage_history: DamageHistory = .{},
    presented: *PresentedShared,
    last_blitted_pixels: u64 = 0,
    last_blitted_regions: u32 = 0,
    full_blit_count: u64 = 0,
    partial_blit_count: u64 = 0,
    ring_waits: u64 = 0,

    pub fn create(
        rt: *Runtime,
        parent: objc.Id,
        window: ?objc.Id,
        format: metal.PixelFormat,
        width: u32,
        height: u32,
        max_drawables: u32,
        display_sync: bool,
    ) runtime.Error!Surface {
        if (comptime !native_available) return error.UnsupportedPlatform;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const clamped_drawables: u32 = std.math.clamp(max_drawables, 2, @as(u32, max_in_flight));
        const layer = metal.newLayer(rt.device, format, clamped_drawables, display_sync) orelse return error.SurfaceUnavailable;
        errdefer objc.release(layer);
        const ring_event = metal.newSharedEvent(rt.device) orelse return error.RuntimeUnavailable;
        errdefer objc.release(ring_event);
        metal.setSignaledValue(ring_event, 0);
        const presented = try PresentedShared.create(sys.allocator.observerControlAllocator());
        errdefer presented.release();
        metal.attachLayer(layer, parent, width, height);
        var history: DamageHistory = .{};
        history.reset(width, height);
        return .{
            .layer = layer,
            .parent = parent,
            .window = window,
            .width = width,
            .height = height,
            .max_drawables = clamped_drawables,
            .display_sync = display_sync,
            .ring_event = ring_event,
            .damage_history = history,
            .presented = presented,
        };
    }

    pub fn deinit(self: *Surface) void {
        if (comptime !native_available) return;
        for (&self.ring_slots) |*slot| {
            if (slot.command_buffer) |command_buffer| {
                metal.waitUntilCompleted(command_buffer);
                objc.release(command_buffer);
                slot.command_buffer = null;
                slot.signal_value = 0;
            }
        }
        metal.detachLayer(self.layer);
        objc.release(self.layer);
        self.presented.deactivate();
        self.presented.drainPendingBounded(200);
        self.presented.release();
        objc.release(self.ring_event);
        self.* = undefined;
    }

    pub fn reconfigure(
        self: *Surface,
        parent_override: ?objc.Id,
        width: u32,
        height: u32,
        display_sync: bool,
        live_resize: ?bool,
    ) bool {
        const extent_changed = width != self.width or height != self.height;
        if (parent_override) |parent| self.parent = parent;
        self.width = width;
        self.height = height;
        self.display_sync = display_sync;
        if (comptime native_available) {
            var pool = foundation.AutoreleasePool.init();
            defer if (pool) |*p| p.deinit();
            metal.reconfigureLayer(self.layer, self.parent, width, height, display_sync);
            const sync = live_resize orelse self.queryWindowLiveResize();
            self.setPresentsWithTransaction(sync);
        }
        if (extent_changed) {
            self.damage_history.reset(width, height);
        }
        return extent_changed;
    }

    pub fn queryWindowLiveResize(self: *const Surface) bool {
        if (comptime !native_available) return false;
        const window = self.window orelse return false;
        return metal.windowInLiveResize(window);
    }

    pub fn setPresentsWithTransaction(self: *Surface, enabled: bool) void {
        if (self.presents_with_transaction == enabled) return;
        self.presents_with_transaction = enabled;
        if (comptime native_available) {
            metal.setPresentsWithTransaction(self.layer, enabled);
        }
    }

    pub fn waitForNextRingSlot(self: *Surface) runtime.Error!u32 {
        if (comptime !native_available) return error.UnsupportedPlatform;
        const count = @min(@as(usize, self.max_drawables), max_in_flight);
        const slot_idx: u32 = @intCast(self.next_ring_slot % count);
        try self.waitRingSlot(slot_idx, false);
        return slot_idx;
    }

    pub fn waitIdle(self: *Surface) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        var first_err: ?runtime.Error = null;
        for (0..max_in_flight) |i| {
            self.waitRingSlot(@intCast(i), true) catch |err| {
                if (first_err == null) first_err = err;
            };
        }
        if (first_err) |err| return err;
    }

    fn waitRingSlot(self: *Surface, slot_idx: u32, wait_completed: bool) runtime.Error!void {
        const slot = &self.ring_slots[slot_idx];
        const failed_early = if (slot.command_buffer) |cb|
            metal.commandBufferStatus(cb) == .failed
        else
            false;
        var waited_completed = false;
        if (!failed_early and slot.signal_value != 0 and metal.signaledValue(self.ring_event) < slot.signal_value) {
            self.ring_waits += 1;
            if (!metal.waitUntilSignaledValue(self.ring_event, slot.signal_value, 2000)) {
                if (slot.command_buffer) |command_buffer| {
                    metal.waitUntilCompleted(command_buffer);
                    waited_completed = true;
                }
            }
        }
        if (slot.command_buffer) |command_buffer| {
            if (wait_completed and !waited_completed) {
                metal.waitUntilCompleted(command_buffer);
                waited_completed = true;
            }
            const status = metal.commandBufferStatus(command_buffer);
            const result: runtime.Error!void = if (status == .failed)
                object_mod.commandBufferResult(command_buffer)
            else if (waited_completed and status != .completed)
                object_mod.commandBufferResult(command_buffer)
            else {};
            objc.release(command_buffer);
            slot.command_buffer = null;
            slot.signal_value = 0;
            try result;
        } else {
            slot.signal_value = 0;
        }
    }

    pub fn reserveRingSignal(self: *Surface) runtime.Error!u64 {
        const value = self.next_signal_value;
        self.next_signal_value = std.math.add(u64, self.next_signal_value, 1) catch return error.InvalidEvent;
        return value;
    }

    pub fn recordRingSlot(self: *Surface, slot_idx: u32, command_buffer: metal.CommandBuffer, signal_value: u64) void {
        const count = @min(@as(usize, self.max_drawables), max_in_flight);
        const retained = objc.retain(command_buffer);
        if (self.ring_slots[slot_idx].command_buffer) |previous| objc.release(previous);
        self.ring_slots[slot_idx] = .{
            .signal_value = signal_value,
            .command_buffer = retained,
        };
        self.next_ring_slot = @intCast((slot_idx + 1) % count);
    }

    pub fn acquire(self: *Surface) runtime.Error!Frame {
        if (comptime !native_available) return error.UnsupportedPlatform;
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const drawable = metal.nextDrawable(self.layer) orelse return error.FrameUnavailable;
        const texture = metal.drawableTexture(drawable) orelse return error.FrameUnavailable;
        return .{
            .drawable = objc.retain(drawable),
            .texture = objc.retain(texture),
            .backing_key = metal.textureBackingKey(texture),
        };
    }

    pub fn commitPresented(
        self: *Surface,
        rt: *Runtime,
        stream: *runtime.Stream,
        command_buffer: metal.CommandBuffer,
        frame: *Frame,
        slot_idx: u32,
        sync_present: bool,
        callback: ?PresentedCallback,
        extra_signals: []const *runtime.Event,
    ) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        var extra_values: [8]u64 = undefined;
        if (extra_signals.len > extra_values.len) return error.InvalidEvent;
        const ring_signal = try self.reserveRingSignal();
        for (extra_signals, 0..) |event, i| {
            extra_values[i] = try event.reserveSignal();
        }
        metal.encodeSignalEvent(command_buffer, self.ring_event, ring_signal);
        for (extra_signals, 0..) |event, i| {
            metal.encodeSignalEvent(command_buffer, event.event, extra_values[i]);
        }
        self.presented.attach(frame.drawable, callback);
        rt.observeCommandBuffer(command_buffer);
        sys.thread.observe.begin("gpu.commit");
        defer sys.thread.observe.end("gpu.commit");
        if (sync_present) {
            metal.commit(command_buffer);
            metal.waitUntilScheduled(command_buffer);
            metal.presentDrawableSync(frame.drawable);
        } else {
            metal.presentDrawable(command_buffer, frame.drawable);
            metal.commit(command_buffer);
        }
        self.recordRingSlot(slot_idx, command_buffer, ring_signal);
        stream.replaceLastCommandBuffer(command_buffer);
        for (extra_signals, 0..) |event, i| {
            event.value = extra_values[i];
            event.recorded = true;
            event.replaceCommandBuffer(command_buffer);
        }
    }

    pub fn present(self: *Surface, rt: *Runtime, frame: *Frame, waits: []const *runtime.Event) runtime.Error!void {
        if (comptime !native_available) return error.UnsupportedPlatform;
        defer frame.release();
        var pool = foundation.AutoreleasePool.init() orelse return error.RuntimeUnavailable;
        defer pool.deinit();
        const slot_idx = try self.waitForNextRingSlot();
        const submission = try Submission.begin(rt, null, waits);
        try self.commitPresented(
            rt,
            submission.stream,
            submission.command_buffer,
            frame,
            slot_idx,
            self.presents_with_transaction,
            null,
            &.{},
        );
    }

    pub fn recordBlitStats(self: *Surface, resolved: *const ResolvedDamage) void {
        self.last_blitted_pixels = resolved.totalPixels();
        self.last_blitted_regions = resolved.count;
        if (resolved.full_frame) {
            self.full_blit_count += 1;
        } else {
            self.partial_blit_count += 1;
        }
    }

    pub fn stats(self: *const Surface) PresentationStats {
        const snap = self.presented.snapshot();
        return .{
            .presented_count = snap.count,
            .last_presented_time_s = snap.time_s,
            .last_refresh_ns = snap.refresh_ns,
            .last_blitted_pixels = self.last_blitted_pixels,
            .last_blitted_regions = self.last_blitted_regions,
            .full_blit_count = self.full_blit_count,
            .partial_blit_count = self.partial_blit_count,
            .ring_waits = self.ring_waits,
        };
    }
};

pub const Frame = struct {
    drawable: metal.Drawable,
    texture: metal.Texture,
    backing_key: usize = 0,

    pub fn release(self: *Frame) void {
        if (comptime !native_available) return;
        objc.release(self.texture);
        objc.release(self.drawable);
        self.* = undefined;
    }
};
