const std = @import("std");
const alloc_arena = @import("alloc_arena");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

pub const Scratch = struct {
    gpa: Allocator,
    blocks: std.ArrayList([]align(block_alignment) u8) = .empty,
    used: usize = 0,
    top: usize = 0,
    slack: usize = 0,
    entered: usize = 0,
    mark: Mark = .{ .blocks = 0, .top = 0 },

    const block_alignment = 16;
    const least = 4096;

    const Mark = struct { blocks: usize, top: usize };

    pub fn init(gpa: Allocator) Scratch {
        return .{ .gpa = gpa };
    }

    pub fn deinit(self: *Scratch) void {
        self.freeBlocks();
        self.blocks.deinit(self.gpa);
        self.* = undefined;
    }

    const held: Allocator.VTable = .{ .alloc = alloc, .resize = resize, .remap = remap, .free = free };
    const passing: Allocator.VTable = .{ .alloc = allocWorking, .resize = resizeWorking, .remap = remapWorking, .free = freeWorking };

    pub fn allocator(self: *Scratch) Allocator {
        return .{ .ptr = self, .vtable = &held };
    }

    pub fn working(self: *Scratch) Allocator {
        return .{ .ptr = self, .vtable = &passing };
    }

    pub fn of(gpa: Allocator) ?*Scratch {
        return if (gpa.vtable == &held or gpa.vtable == &passing) @ptrCast(@alignCast(gpa.ptr)) else null;
    }

    pub fn enter(self: *Scratch) void {
        if (self.entered == 0) self.mark = .{ .blocks = self.blocks.items.len, .top = self.top };
        self.entered += 1;
    }

    pub fn leave(self: *Scratch) void {
        self.entered -= 1;
        if (self.entered != 0) return;
        self.top = if (self.blocks.items.len == self.mark.blocks) self.mark.top else self.current().len;
    }

    pub fn capacity(self: *const Scratch) usize {
        var total: usize = 0;
        for (self.blocks.items) |block| total += block.len;
        return total;
    }

    pub fn reached(self: *const Scratch) usize {
        return self.capacity() - self.slack;
    }

    fn allocateBlock(self: *Scratch, size: usize) Allocator.Error![]align(block_alignment) u8 {
        const memory = self.gpa.rawAlloc(size, .fromByteUnits(block_alignment), @returnAddress()) orelse return error.OutOfMemory;
        return @alignCast(memory[0..size]);
    }

    fn freeBlocks(self: *Scratch) void {
        while (self.blocks.pop()) |block| self.gpa.rawFree(block, .fromByteUnits(block_alignment), @returnAddress());
    }

    pub fn reserve(self: *Scratch, bytes: usize) Allocator.Error!void {
        std.debug.assert(self.used == 0 and self.entered == 0);
        if (self.blocks.items.len == 1 and self.blocks.items[0].len >= bytes) return;
        if (bytes == 0) return;
        try self.blocks.ensureTotalCapacity(self.gpa, 1);
        self.release();
        self.blocks.appendAssumeCapacity(try self.allocateBlock(bytes));
        self.top = bytes;
        self.slack = bytes;
    }

    pub fn release(self: *Scratch) void {
        std.debug.assert(self.used == 0 and self.entered == 0);
        self.freeBlocks();
        self.top = 0;
        self.slack = 0;
    }

    pub fn reset(self: *Scratch) void {
        std.debug.assert(self.entered == 0);
        self.used = 0;
        if (self.blocks.items.len > 1) self.reserve(self.capacity()) catch {};
        self.slack = self.top;
    }

    pub fn resetWithin(self: *Scratch, limit: usize) void {
        std.debug.assert(self.entered == 0);
        self.used = 0;
        if (self.capacity() > limit) {
            self.release();
            return;
        }
        if (self.blocks.items.len > 1) self.reserve(self.capacity()) catch {};
        self.slack = self.top;
    }

    fn current(self: *const Scratch) []u8 {
        return self.blocks.items[self.blocks.items.len - 1];
    }

    fn open(self: *Scratch, room: usize) ?[]u8 {
        const size = @max(least, room, self.capacity());
        self.blocks.ensureUnusedCapacity(self.gpa, 1) catch return null;
        const next = self.allocateBlock(size) catch return null;
        self.blocks.appendAssumeCapacity(next);
        self.used = 0;
        self.top = size;
        self.slack = size;
        return next;
    }

    fn took(self: *Scratch) void {
        self.slack = @min(self.slack, self.top - self.used);
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, _: usize) ?[*]u8 {
        const self: *Scratch = @ptrCast(@alignCast(ctx));
        if (self.blocks.items.len != 0) {
            const block = self.current();
            const at = alignment.forward(@intFromPtr(block.ptr) + self.used) - @intFromPtr(block.ptr);
            if (at <= self.top and len <= self.top - at) {
                self.used = at + len;
                self.took();
                return block.ptr + at;
            }
        }
        const next = self.open(len + alignment.toByteUnits()) orelse return null;
        const start = alignment.forward(@intFromPtr(next.ptr)) - @intFromPtr(next.ptr);
        self.used = start + len;
        self.took();
        return next.ptr + start;
    }

    fn last(self: *const Scratch, memory: []u8) bool {
        if (self.blocks.items.len == 0) return false;
        const block = self.current();
        return @intFromPtr(memory.ptr) >= @intFromPtr(block.ptr) and memory.ptr + memory.len == block.ptr + self.used;
    }

    fn resize(ctx: *anyopaque, memory: []u8, _: Alignment, new_len: usize, _: usize) bool {
        const self: *Scratch = @ptrCast(@alignCast(ctx));
        if (new_len <= memory.len) {
            if (self.last(memory)) self.used -= memory.len - new_len;
            return true;
        }
        if (!self.last(memory)) return false;
        if (new_len - memory.len > self.top - self.used) return false;
        self.used += new_len - memory.len;
        self.took();
        return true;
    }

    fn remap(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) ?[*]u8 {
        return if (resize(ctx, memory, alignment, new_len, ra)) memory.ptr else null;
    }

    fn free(ctx: *anyopaque, memory: []u8, _: Alignment, _: usize) void {
        const self: *Scratch = @ptrCast(@alignCast(ctx));
        if (self.last(memory)) self.used -= memory.len;
    }

    fn below(self: *const Scratch, end: usize, len: usize, alignment: Alignment) ?usize {
        if (len > end) return null;
        const base = @intFromPtr(self.current().ptr);
        const at = alignment.backward(base + end - len);
        return if (at >= base + self.used) at - base else null;
    }

    fn allocWorking(ctx: *anyopaque, len: usize, alignment: Alignment, _: usize) ?[*]u8 {
        const self: *Scratch = @ptrCast(@alignCast(ctx));
        if (self.blocks.items.len != 0) {
            if (self.below(self.top, len, alignment)) |at| {
                self.top = at;
                self.took();
                return self.current().ptr + at;
            }
        }
        const next = self.open(len + alignment.toByteUnits()) orelse return null;
        self.top = self.below(next.len, len, alignment).?;
        self.took();
        return next.ptr + self.top;
    }

    fn lowest(self: *const Scratch, memory: []u8) bool {
        if (self.blocks.items.len == 0) return false;
        const block = self.current();
        return self.top < block.len and memory.ptr == block.ptr + self.top;
    }

    fn resizeWorking(_: *anyopaque, memory: []u8, _: Alignment, new_len: usize, _: usize) bool {
        return new_len <= memory.len;
    }

    fn remapWorking(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, _: usize) ?[*]u8 {
        const self: *Scratch = @ptrCast(@alignCast(ctx));
        if (new_len <= memory.len) return memory.ptr;
        if (!self.lowest(memory)) return null;
        const at = self.below(self.top + memory.len, new_len, alignment) orelse return null;
        const moved = self.current().ptr + at;
        std.mem.copyForwards(u8, moved[0..memory.len], memory);
        self.top = at;
        self.took();
        return moved;
    }

    fn freeWorking(ctx: *anyopaque, memory: []u8, _: Alignment, _: usize) void {
        const self: *Scratch = @ptrCast(@alignCast(ctx));
        if (self.lowest(memory)) self.top += memory.len;
    }
};

pub const Working = struct {
    under: Allocator,
    own: ?alloc_arena.Arena,

    pub fn init(gpa: Allocator) Working {
        if (Scratch.of(gpa)) |scratch| {
            scratch.enter();
            return .{ .under = gpa, .own = null };
        }
        return .{ .under = gpa, .own = .init(gpa) };
    }

    pub fn deinit(self: *Working) void {
        if (self.own) |own| own.deinit() else Scratch.of(self.under).?.leave();
        self.* = undefined;
    }

    pub fn allocator(self: *Working) Allocator {
        return if (self.own) |*own| own.allocator() else Scratch.of(self.under).?.working();
    }
};
