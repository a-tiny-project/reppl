const std = @import("std");

pub const Limits = struct {
    bytes: usize = 32 * 1024 * 1024,
    external_bytes: usize = 0,
    external_alignment: std.mem.Alignment = .@"1",
};

pub const Capacity = struct {
    bytes: usize,
    pool_bytes: usize,
    metadata_bytes: usize,
    metadata_reservation: usize,

    pub fn derive(limits: Limits) !Capacity {
        _ = std.math.add(usize, limits.bytes, @sizeOf(Owner) + @alignOf(Owner)) catch return error.WorkOverflow;
        const metadata = try overhead(limits);
        if (limits.bytes < metadata.reservation) return error.WorkExhausted;
        return .{
            .bytes = limits.bytes,
            .pool_bytes = limits.bytes - metadata.reservation,
            .metadata_bytes = metadata.bytes,
            .metadata_reservation = metadata.reservation,
        };
    }
    pub fn overhead(limits: Limits) !struct { bytes: usize, reservation: usize } {
        const bytes = std.math.add(usize, @sizeOf(Owner), limits.external_bytes) catch return error.WorkOverflow;
        const reservation = std.math.add(usize, bytes, @alignOf(Owner) - 1 + limits.external_alignment.toByteUnits() - 1 + 63) catch return error.WorkOverflow;
        return .{ .bytes = bytes, .reservation = reservation };
    }
};

pub const Term = enum { retained, transient };

pub const Measurement = struct {
    artifact_bytes: usize = 0,
    artifact_reservation: usize = 0,
    peak_transient_bytes: usize = 0,
    peak_transient_reservation: usize = 0,
    peak_combined_reservation: usize = 0,
};

pub const Refusal = struct {
    reservation: usize,
    quota: usize,
    actual_allocation: usize,
    request: usize,
    reason: enum { quota, contiguous } = .quota,
    term: Term = .retained,
    retained_reservation: usize = 0,
    transient_reservation: usize = 0,
};

pub const Owner = struct {
    backing: std.mem.Allocator,
    capacity: Capacity,
    storage: []align(64) u8,
    retained: Facade = undefined,
    transient: Facade = undefined,
    retained_reservation: usize = 0,
    transient_reservation: usize = 0,
    transient_bytes: usize = 0,
    body_peak_bytes: usize = 0,
    body_peak_reservation: usize = 0,
    body_peak_combined: usize = 0,
    in_flight: bool = false,
    live: usize = 0,
    reservation: usize = 0,
    peak: usize = 0,
    peak_reservation: usize = 0,
    refusal: ?Refusal = null,
    mutex: std.atomic.Mutex = .unlocked,
    const Facade = struct { owner: *Owner, term: Term };

    const none = std.math.maxInt(usize);
    const Block = struct { size: usize, previous: usize = none, next: usize = none, requested: usize = 0, term: Term = .retained };

    pub fn create(backing: std.mem.Allocator, limits: Limits) !*Owner {
        const capacity = try Capacity.derive(limits);
        const self = try backing.create(Owner);
        errdefer backing.destroy(self);
        const storage = try backing.alignedAlloc(u8, .@"64", capacity.pool_bytes);
        self.* = .{ .backing = backing, .capacity = capacity, .storage = storage, .live = capacity.metadata_bytes, .reservation = capacity.metadata_reservation, .retained_reservation = capacity.metadata_reservation, .peak = capacity.metadata_bytes, .peak_reservation = capacity.metadata_reservation };
        self.retained = .{ .owner = self, .term = .retained };
        self.transient = .{ .owner = self, .term = .transient };
        if (storage.len >= @sizeOf(Block)) self.block(0).* = .{ .size = storage.len };
        return self;
    }

    pub fn destroy(self: *Owner) void {
        std.debug.assert(self.live == self.capacity.metadata_bytes and self.reservation == self.capacity.metadata_reservation);
        const backing = self.backing;
        backing.free(self.storage);
        backing.destroy(self);
    }

    pub fn allocator(self: *Owner) std.mem.Allocator {
        return facadeAllocator(&self.retained);
    }

    pub fn bodyAllocator(self: *Owner) std.mem.Allocator {
        return facadeAllocator(&self.transient);
    }

    fn facadeAllocator(facade: *Facade) std.mem.Allocator {
        return .{ .ptr = facade, .vtable = &.{ .alloc = allocate, .resize = resize, .remap = remap, .free = free } };
    }

    pub fn beginBody(self: *Owner) void {
        std.debug.assert(!self.in_flight);
        self.in_flight = true;
        self.body_peak_bytes = self.transient_bytes;
        self.body_peak_reservation = self.transient_reservation;
        self.body_peak_combined = self.reservation;
    }

    pub fn cancelBody(self: *Owner) void {
        std.debug.assert(self.transient_reservation == 0);
        self.in_flight = false;
    }

    pub fn finishBody(self: *Owner) Measurement {
        std.debug.assert(self.in_flight);
        const artifact_bytes = self.transient_bytes;
        const artifact_reservation = self.transient_reservation;
        const result: Measurement = .{ .artifact_bytes = artifact_bytes, .artifact_reservation = artifact_reservation, .peak_transient_bytes = self.body_peak_bytes, .peak_transient_reservation = self.body_peak_reservation, .peak_combined_reservation = self.body_peak_combined };
        var at: usize = 0;
        while (at != none and self.storage.len >= @sizeOf(Block)) {
            const current = self.block(at);
            current.term = .retained;
            at = current.next;
        }
        self.retained_reservation += artifact_reservation;
        self.transient_reservation = 0;
        self.transient_bytes = 0;
        self.in_flight = false;
        return result;
    }

    fn measure(self: *Owner) void {
        if (!self.in_flight) return;
        self.body_peak_bytes = @max(self.body_peak_bytes, self.transient_bytes);
        self.body_peak_reservation = @max(self.body_peak_reservation, self.transient_reservation);
        self.body_peak_combined = @max(self.body_peak_combined, self.reservation);
    }

    fn block(self: *Owner, offset: usize) *Block {
        return @ptrCast(@alignCast(self.storage.ptr + offset));
    }

    fn offsetOf(memory: []u8) usize {
        const tag: *const usize = @ptrFromInt(@intFromPtr(memory.ptr) - @sizeOf(usize));
        return tag.*;
    }

    fn deny(self: *Owner, len: usize, term: Term, reason: @FieldType(Refusal, "reason")) void {
        self.refusal = .{ .reservation = self.reservation, .quota = self.capacity.bytes, .actual_allocation = self.live, .request = len, .reason = reason, .term = term, .retained_reservation = self.retained_reservation, .transient_reservation = self.transient_reservation };
    }

    fn allocate(ptr: *anyopaque, len: usize, alignment: std.mem.Alignment, _: usize) ?[*]u8 {
        const facade: *Facade = @ptrCast(@alignCast(ptr));
        const self = facade.owner;
        while (!self.mutex.tryLock()) std.atomic.spinLoopHint();
        defer self.mutex.unlock();
        while (true) {
            const prefix = @sizeOf(Block) + @sizeOf(usize);
            const smallest = std.math.add(usize, len, prefix) catch {
                self.deny(len, facade.term, .quota);
                return null;
            };
            if (smallest > self.capacity.bytes - self.reservation) {
                self.deny(len, facade.term, .quota);
                return null;
            }
            var at: usize = 0;
            while (at != none and self.storage.len >= @sizeOf(Block)) {
                const current = self.block(at);
                if (current.requested == 0) {
                    const start = @intFromPtr(self.storage.ptr) + at;
                    const data = std.mem.alignForward(usize, start + prefix, @max(@alignOf(usize), alignment.toByteUnits()));
                    const available = current.size - @min(current.size, data - start);
                    if (len <= available) {
                        const used = std.mem.alignForward(usize, data - start + len, @alignOf(Block));
                        if (used <= current.size and current.size - used >= prefix + @alignOf(Block)) {
                            const next = at + used;
                            self.block(next).* = .{ .size = current.size - used, .previous = at, .next = current.next };
                            if (current.next != none) self.block(current.next).previous = next;
                            current.next = next;
                            current.size = used;
                        }
                        const tag: *usize = @ptrFromInt(data - @sizeOf(usize));
                        tag.* = at;
                        current.requested = len;
                        current.term = facade.term;
                        switch (facade.term) {
                            .retained => self.retained_reservation += current.size,
                            .transient => {
                                self.transient_reservation += current.size;
                                self.transient_bytes += len;
                            },
                        }
                        self.live += len;
                        self.reservation += current.size;
                        self.peak = @max(self.peak, self.live);
                        self.peak_reservation = @max(self.peak_reservation, self.reservation);
                        self.measure();
                        return @ptrFromInt(data);
                    }
                }
                at = current.next;
            }
            self.deny(len, facade.term, .contiguous);
            return null;
        }
    }

    fn resize(ptr: *anyopaque, memory: []u8, _: std.mem.Alignment, new_len: usize, _: usize) bool {
        const facade: *Facade = @ptrCast(@alignCast(ptr));
        const self = facade.owner;
        while (!self.mutex.tryLock()) std.atomic.spinLoopHint();
        defer self.mutex.unlock();
        if (new_len == 0) return false;
        const at = offsetOf(memory);
        const current = self.block(at);
        const offset = @intFromPtr(memory.ptr) - @intFromPtr(self.storage.ptr) - at;
        if (new_len > current.size - offset) return false;
        self.live = self.live - memory.len + new_len;
        if (current.term == .transient) self.transient_bytes = self.transient_bytes - memory.len + new_len;
        current.requested = new_len;
        self.peak = @max(self.peak, self.live);
        self.measure();
        return true;
    }

    fn remap(ptr: *anyopaque, memory: []u8, alignment: std.mem.Alignment, new_len: usize, ra: usize) ?[*]u8 {
        return if (resize(ptr, memory, alignment, new_len, ra)) memory.ptr else null;
    }

    fn free(ptr: *anyopaque, memory: []u8, _: std.mem.Alignment, _: usize) void {
        const facade: *Facade = @ptrCast(@alignCast(ptr));
        const self = facade.owner;
        while (!self.mutex.tryLock()) std.atomic.spinLoopHint();
        defer self.mutex.unlock();
        self.releaseBlock(offsetOf(memory));
    }

    fn releaseBlock(self: *Owner, at: usize) void {
        var current = self.block(at);
        self.live -= current.requested;
        self.reservation -= current.size;
        switch (current.term) {
            .retained => self.retained_reservation -= current.size,
            .transient => {
                self.transient_reservation -= current.size;
                self.transient_bytes -= current.requested;
            },
        }
        current.requested = 0;
        if (current.next != none) {
            const next = self.block(current.next);
            if (next.requested == 0) {
                current.size += next.size;
                current.next = next.next;
                if (next.next != none) self.block(next.next).previous = at;
            }
        }
        if (current.previous != none) {
            const previous = self.block(current.previous);
            if (previous.requested == 0) {
                previous.size += current.size;
                previous.next = current.next;
                if (current.next != none) self.block(current.next).previous = current.previous;
            }
        }
    }
};
