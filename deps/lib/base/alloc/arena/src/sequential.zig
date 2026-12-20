const std = @import("std");
const observe = @import("alloc_observe");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

pub const SequentialScope = if (observe.enabled)
    ObservedSequentialScope
else
    UnobservedSequentialScope;

const UnobservedSequentialScope = struct {
    child: Allocator,
    first: ?*Node = null,

    const Self = @This();

    pub fn init(child: Allocator) Self {
        return .{ .child = child };
    }

    pub fn allocator(self: *Self) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    pub fn deinit(self: *Self) void {
        var current = self.first;
        while (current) |node| {
            current = node.next;
            self.child.rawFree(
                node.allocatedSlice(),
                .of(Node),
                @returnAddress(),
            );
        }
        self.first = null;
    }

    pub fn queryCapacity(self: *const Self) usize {
        var capacity: usize = 0;
        var current = self.first;
        while (current) |node| : (current = node.next) {
            capacity = std.math.add(
                usize,
                capacity,
                node.buffer().len,
            ) catch return std.math.maxInt(usize);
        }
        return capacity;
    }

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        std.debug.assert(len > 0);
        var previous_buffer_len: usize = 0;
        if (self.first) |node| {
            previous_buffer_len = node.buffer().len;
            if (self.allocateFromNode(
                node,
                len,
                alignment,
                return_address,
            )) |result| return result;
        }
        return self.allocateNode(
            len,
            alignment,
            return_address,
            previous_buffer_len,
        );
    }

    fn allocateFromNode(
        self: *Self,
        node: *Node,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const buffer = node.buffer();
        const index = alignedIndex(
            buffer.ptr,
            node.end_index,
            alignment,
        ) orelse return null;
        const end = std.math.add(usize, index, len) catch return null;
        if (end <= buffer.len) {
            node.end_index = end;
            return buffer[index..end].ptr;
        }
        const size = std.math.add(usize, @sizeOf(Node), end) catch
            return null;
        const allocated = node.allocatedSlice();
        if (preferredNodeSize(buffer.len, len, alignment)) |preferred_size| {
            std.debug.assert(preferred_size >= size);
            if (preferred_size != size and self.child.rawResize(
                allocated,
                .of(Node),
                preferred_size,
                return_address,
            )) {
                node.size = preferred_size;
                node.end_index = end;
                return node.buffer()[index..end].ptr;
            }
        }
        if (!self.child.rawResize(
            allocated,
            .of(Node),
            size,
            return_address,
        )) return null;
        node.size = size;
        node.end_index = end;
        return node.buffer()[index..end].ptr;
    }

    fn allocateNode(
        self: *Self,
        len: usize,
        alignment: Alignment,
        return_address: usize,
        previous_buffer_len: usize,
    ) ?[*]u8 {
        const alignment_bytes = alignment.toByteUnits();
        const slack = if (alignment_bytes <= @alignOf(Node))
            0
        else
            alignment_bytes - 1;
        const payload = std.math.add(usize, len, slack) catch return null;
        const exact_size = std.math.add(usize, @sizeOf(Node), payload) catch
            return null;
        var raw = self.child.rawAlloc(
            exact_size,
            .of(Node),
            return_address,
        ) orelse return null;
        var size = exact_size;
        if (preferredNodeSize(
            previous_buffer_len,
            len,
            alignment,
        )) |preferred_size| {
            std.debug.assert(preferred_size >= exact_size);
            if (preferred_size != exact_size) {
                if (self.child.rawRemap(
                    raw[0..exact_size],
                    .of(Node),
                    preferred_size,
                    return_address,
                )) |preferred| {
                    raw = preferred;
                    size = preferred_size;
                }
            }
        }
        const node: *Node = @ptrCast(@alignCast(raw));
        node.* = .{
            .size = size,
            .end_index = 0,
            .next = self.first,
        };
        const buffer = node.buffer();
        const index = alignedIndex(buffer.ptr, 0, alignment) orelse {
            self.child.rawFree(
                node.allocatedSlice(),
                .of(Node),
                return_address,
            );
            return null;
        };
        const end = std.math.add(usize, index, len) catch {
            self.child.rawFree(
                node.allocatedSlice(),
                .of(Node),
                return_address,
            );
            return null;
        };
        std.debug.assert(end <= buffer.len);
        node.end_index = end;
        self.first = node;
        return buffer[index..end].ptr;
    }

    fn rawResize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        const self: *Self = @ptrCast(@alignCast(context));
        _ = alignment;
        _ = return_address;
        std.debug.assert(memory.len > 0);
        std.debug.assert(new_len > 0);
        const node = self.first orelse return false;
        const buffer = node.buffer();
        if (buffer.ptr + node.end_index != memory.ptr + memory.len) {
            return new_len <= memory.len;
        }
        if (new_len <= memory.len) {
            node.end_index -= memory.len - new_len;
            return true;
        }
        const extra = new_len - memory.len;
        if (extra > buffer.len - node.end_index) return false;
        node.end_index += extra;
        return true;
    }

    fn rawRemap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        return if (rawResize(
            context,
            memory,
            alignment,
            new_len,
            return_address,
        )) memory.ptr else null;
    }

    fn rawFree(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        const self: *Self = @ptrCast(@alignCast(context));
        _ = alignment;
        _ = return_address;
        std.debug.assert(memory.len > 0);
        const node = self.first orelse return;
        const buffer = node.buffer();
        if (buffer.ptr + node.end_index != memory.ptr + memory.len) return;
        node.end_index -= memory.len;
    }

    const vtable: Allocator.VTable = .{
        .alloc = rawAlloc,
        .resize = rawResize,
        .remap = rawRemap,
        .free = rawFree,
    };
};

fn preferredNodeSize(
    previous_buffer_len: usize,
    len: usize,
    alignment: Alignment,
) ?usize {
    const minimum_with_alignment = std.math.add(
        usize,
        @sizeOf(Node),
        alignment.toByteUnits(),
    ) catch return null;
    const minimum_size = std.math.add(
        usize,
        minimum_with_alignment,
        len,
    ) catch return null;
    const accumulated_size = std.math.add(
        usize,
        previous_buffer_len,
        minimum_size,
    ) catch return null;
    const biased_size = std.math.add(
        usize,
        accumulated_size,
        16,
    ) catch return null;
    const grown_size = std.math.add(
        usize,
        biased_size,
        biased_size / 2,
    ) catch return null;
    return std.math.add(
        usize,
        grown_size,
        grown_size & 1,
    ) catch null;
}

const Node = struct {
    size: usize,
    end_index: usize,
    next: ?*Node,

    fn allocatedSlice(self: *Node) []u8 {
        return @as([*]u8, @ptrCast(self))[0..self.size];
    }

    fn buffer(self: *Node) []u8 {
        return self.allocatedSlice()[@sizeOf(Node)..];
    }

    comptime {
        std.debug.assert(@sizeOf(Node) == 3 * @sizeOf(usize));
    }
};

fn alignedIndex(
    buffer: [*]u8,
    end_index: usize,
    alignment: Alignment,
) ?usize {
    const base = @intFromPtr(buffer);
    const address = std.math.add(usize, base, end_index) catch return null;
    const aligned = alignment.forward(address);
    if (aligned < address) return null;
    return aligned - base;
}

const ObservedSequentialScope = struct {
    inner: UnobservedSequentialScope,
    producer_id: u64,

    const Self = @This();

    pub fn init(child: Allocator) Self {
        return .{
            .inner = .init(child),
            .producer_id = observe.producerId(),
        };
    }

    pub fn allocator(self: *Self) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    pub fn deinit(self: *Self) void {
        var span = observe.beginLifecycle(
            self.identity(),
            .end,
            .deinit,
            @returnAddress(),
        );
        self.inner.deinit();
        span.finish(.{ .succeeded = true });
    }

    pub fn queryCapacity(self: *const Self) usize {
        return self.inner.queryCapacity();
    }

    fn rawAlloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        var span = observe.beginOwned(
            self.identity(),
            .alloc,
            0,
            0,
            len,
            alignment.toByteUnits(),
            return_address,
        );
        const result = self.inner.allocator().rawAlloc(
            len,
            alignment,
            return_address,
        );
        span.finish(.{
            .address = if (result) |pointer| @intFromPtr(pointer) else 0,
            .succeeded = result != null,
        });
        return result;
    }

    fn rawResize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        const self: *Self = @ptrCast(@alignCast(context));
        var span = observe.beginOwned(
            self.identity(),
            .resize,
            @intFromPtr(memory.ptr),
            memory.len,
            new_len,
            alignment.toByteUnits(),
            return_address,
        );
        const succeeded = self.inner.allocator().rawResize(
            memory,
            alignment,
            new_len,
            return_address,
        );
        span.finish(.{
            .address = if (succeeded) @intFromPtr(memory.ptr) else 0,
            .succeeded = succeeded,
        });
        return succeeded;
    }

    fn rawRemap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        const self: *Self = @ptrCast(@alignCast(context));
        var span = observe.beginOwned(
            self.identity(),
            .remap,
            @intFromPtr(memory.ptr),
            memory.len,
            new_len,
            alignment.toByteUnits(),
            return_address,
        );
        const result = self.inner.allocator().rawRemap(
            memory,
            alignment,
            new_len,
            return_address,
        );
        span.finish(.{
            .address = if (result) |pointer| @intFromPtr(pointer) else 0,
            .succeeded = result != null,
        });
        return result;
    }

    fn rawFree(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        const self: *Self = @ptrCast(@alignCast(context));
        var span = observe.beginOwned(
            self.identity(),
            .free,
            @intFromPtr(memory.ptr),
            memory.len,
            0,
            alignment.toByteUnits(),
            return_address,
        );
        self.inner.allocator().rawFree(
            memory,
            alignment,
            return_address,
        );
        span.finish(.{
            .address = @intFromPtr(memory.ptr),
            .succeeded = true,
        });
    }

    const vtable: Allocator.VTable = .{
        .alloc = rawAlloc,
        .resize = rawResize,
        .remap = rawRemap,
        .free = rawFree,
    };

    fn identity(self: *const Self) observe.Identity {
        return observe.Identity.movable(
            self.producer_id,
            .arena,
            0,
        );
    }
};
