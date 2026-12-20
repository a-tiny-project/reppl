const std = @import("std");

pub const page_bytes: u64 = 65536;
pub const pages_max: u32 = 65536;
pub const offset_max: u64 = std.math.maxInt(u32);

pub const Dimension = enum { none, memory_pages, constant_bytes, address_space };
pub const Refusal = struct {
    dimension: Dimension = .none,
    limit: u64 = 0,
    used: u64 = 0,
    request: u64 = 0,

    pub fn reject(
        self: *Refusal,
        dimension: Dimension,
        limit: u64,
        used: u64,
        request: u64,
    ) error{InvalidMemory} {
        self.* = .{ .dimension = dimension, .limit = limit, .used = used, .request = request };
        return error.InvalidMemory;
    }
};

pub const Import = struct {
    module: []const u8,
    name: []const u8,
    minimum: u32,
    maximum: u32,
    constant_offset: u32,
    constant_bytes: u32,
    zeroed: Zeroed,

    pub const Zeroed = enum { by_importer };

    pub fn check(self: Import, refusal: *Refusal) error{InvalidMemory}!void {
        refusal.* = .{};
        if (self.minimum > self.maximum) {
            return refusal.reject(.memory_pages, self.maximum, 0, self.minimum);
        }
        if (self.maximum > pages_max) {
            return refusal.reject(.memory_pages, pages_max, 0, self.maximum);
        }
        const end = @as(u64, self.constant_offset) + self.constant_bytes;
        if (end > offset_max) {
            return refusal.reject(
                .address_space,
                offset_max,
                self.constant_offset,
                self.constant_bytes,
            );
        }
        const available = @as(u64, self.minimum) * page_bytes;
        if (end > available) {
            return refusal.reject(
                .constant_bytes,
                available,
                self.constant_offset,
                self.constant_bytes,
            );
        }
    }

    pub fn checkExtent(self: Import, end: u32, refusal: *Refusal) error{InvalidMemory}!void {
        std.debug.assert(end >= self.constant_offset);
        const required = end - self.constant_offset;
        if (required > self.constant_bytes) {
            return refusal.reject(.constant_bytes, self.constant_bytes, 0, required);
        }
    }
};
