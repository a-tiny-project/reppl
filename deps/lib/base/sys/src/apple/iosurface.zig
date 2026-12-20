const std = @import("std");
const builtin = @import("builtin");
const objc = @import("objc.zig");
const foundation = @import("foundation.zig");

pub const Surface = *opaque {};

pub const pixel_format_bgra: u32 = 0x42475241;

extern fn IOSurfaceCreate(properties: *anyopaque) ?Surface;
extern fn IOSurfaceLock(surface: Surface, options: u32, seed: ?*u32) i32;
extern fn IOSurfaceUnlock(surface: Surface, options: u32, seed: ?*u32) i32;
extern fn IOSurfaceGetBaseAddress(surface: Surface) ?[*]u8;
extern fn IOSurfaceGetBytesPerRow(surface: Surface) usize;
extern fn IOSurfaceGetBytesPerElement(surface: Surface) usize;
extern fn IOSurfaceGetAllocSize(surface: Surface) usize;
extern fn IOSurfaceGetID(surface: Surface) u32;
extern fn IOSurfaceGetWidth(surface: Surface) usize;
extern fn IOSurfaceGetHeight(surface: Surface) usize;
extern fn IOSurfaceIsInUse(surface: Surface) u8;
extern fn IOSurfaceIncrementUseCount(surface: Surface) void;
extern fn IOSurfaceDecrementUseCount(surface: Surface) void;
extern fn IOSurfaceSetValue(surface: Surface, key: *anyopaque, value: *anyopaque) void;
extern fn CFRelease(value: *const anyopaque) void;
extern fn CFRetain(value: *const anyopaque) *const anyopaque;
extern fn CFStringCreateWithCString(alloc: ?*const anyopaque, c_str: [*:0]const u8, encoding: u32) ?*const anyopaque;
extern fn CFNumberCreate(alloc: ?*const anyopaque, kind: isize, value_ptr: *const anyopaque) ?*const anyopaque;
extern fn CFDictionaryCreate(
    alloc: ?*const anyopaque,
    keys: [*]const ?*const anyopaque,
    values: [*]const ?*const anyopaque,
    num_values: isize,
    key_callbacks: ?*const anyopaque,
    value_callbacks: ?*const anyopaque,
) ?*anyopaque;
extern const kCFTypeDictionaryKeyCallBacks: anyopaque;
extern const kCFTypeDictionaryValueCallBacks: anyopaque;

const k_cf_string_encoding_utf8: u32 = 0x08000100;
const k_cf_number_s_int32_type: isize = 3;

pub const Mapped = struct {
    base: [*]u8,
    row_bytes: usize,
};

pub fn createBgraCoreFoundation(width: u32, height: u32) ?Surface {
    if (comptime builtin.os.tag != .macos) return null;
    if (width == 0 or height == 0) return null;
    const key_names = [4][*:0]const u8{
        "IOSurfaceWidth",
        "IOSurfaceHeight",
        "IOSurfaceBytesPerElement",
        "IOSurfacePixelFormat",
    };
    const raw_vals = [4]i32{
        @intCast(width),
        @intCast(height),
        4,
        @bitCast(pixel_format_bgra),
    };
    var keys: [4]?*const anyopaque = @splat(null);
    var vals: [4]?*const anyopaque = @splat(null);
    defer {
        for (keys) |maybe_k| if (maybe_k) |k| CFRelease(k);
        for (vals) |maybe_v| if (maybe_v) |v| CFRelease(v);
    }
    for (0..4) |i| {
        keys[i] = CFStringCreateWithCString(null, key_names[i], k_cf_string_encoding_utf8) orelse return null;
        vals[i] = CFNumberCreate(null, k_cf_number_s_int32_type, @ptrCast(&raw_vals[i])) orelse return null;
    }
    const dict = CFDictionaryCreate(
        null,
        &keys,
        &vals,
        4,
        &kCFTypeDictionaryKeyCallBacks,
        &kCFTypeDictionaryValueCallBacks,
    ) orelse return null;
    defer CFRelease(dict);
    return IOSurfaceCreate(dict);
}

pub fn createBgra(width: u32, height: u32, color_space_name: []const u8) ?Surface {
    var pool = foundation.AutoreleasePool.init() orelse return null;
    defer pool.deinit();
    const dictionary_class = objc.class("NSMutableDictionary") orelse return null;
    const number_class = objc.class("NSNumber") orelse return null;
    const properties = objc.send(?objc.Id, dictionary_class, objc.selector("dictionary"), .{}) orelse return null;
    const entries = [_]struct { []const u8, u32 }{
        .{ "IOSurfaceWidth", width },
        .{ "IOSurfaceHeight", height },
        .{ "IOSurfaceBytesPerElement", 4 },
        .{ "IOSurfacePixelFormat", pixel_format_bgra },
    };
    for (entries) |entry| {
        const key = foundation.stringFromBytes(entry[0]) orelse return null;
        defer objc.release(key);
        const value = objc.send(?objc.Id, number_class, objc.selector("numberWithUnsignedInt:"), .{entry[1]}) orelse return null;
        objc.send(void, properties, objc.selector("setObject:forKey:"), .{ value, key });
    }
    const surface = IOSurfaceCreate(@ptrCast(properties)) orelse return null;
    const space_key = foundation.stringFromBytes("IOSurfaceColorSpace") orelse return surface;
    defer objc.release(space_key);
    const space_name = foundation.stringFromBytes(color_space_name) orelse return surface;
    defer objc.release(space_name);
    IOSurfaceSetValue(surface, @ptrCast(space_key), @ptrCast(space_name));
    return surface;
}

pub fn retain(surface: Surface) Surface {
    return @ptrCast(CFRetain(surface));
}

pub fn release(surface: Surface) void {
    CFRelease(surface);
}

pub fn id(surface: Surface) u32 {
    return IOSurfaceGetID(surface);
}

pub fn allocSize(surface: Surface) usize {
    return IOSurfaceGetAllocSize(surface);
}

pub fn bytesPerRow(surface: Surface) usize {
    return IOSurfaceGetBytesPerRow(surface);
}

pub fn bytesPerElement(surface: Surface) usize {
    return IOSurfaceGetBytesPerElement(surface);
}

pub fn baseAddress(surface: Surface) ?[*]u8 {
    return IOSurfaceGetBaseAddress(surface);
}

pub fn lock(surface: Surface) ?Mapped {
    if (IOSurfaceLock(surface, 0, null) != 0) return null;
    const base = IOSurfaceGetBaseAddress(surface) orelse {
        _ = IOSurfaceUnlock(surface, 0, null);
        return null;
    };
    return .{ .base = base, .row_bytes = IOSurfaceGetBytesPerRow(surface) };
}

pub fn unlock(surface: Surface) void {
    _ = IOSurfaceUnlock(surface, 0, null);
}

pub fn inUse(surface: Surface) bool {
    return IOSurfaceIsInUse(surface) != 0;
}

pub fn hold(surface: Surface) void {
    IOSurfaceIncrementUseCount(surface);
}

pub fn letGo(surface: Surface) void {
    IOSurfaceDecrementUseCount(surface);
}

pub fn size(surface: Surface) [2]usize {
    return .{ IOSurfaceGetWidth(surface), IOSurfaceGetHeight(surface) };
}

pub fn copyRgbaAsBgra(target: []u8, source: []const u8) void {
    std.debug.assert(target.len == source.len and source.len % 4 == 0);
    const lanes = 16;
    const Block = @Vector(lanes * 4, u8);
    const order = comptime blk: {
        var mask: [lanes * 4]i32 = undefined;
        for (0..lanes) |pixel| {
            mask[pixel * 4 + 0] = pixel * 4 + 2;
            mask[pixel * 4 + 1] = pixel * 4 + 1;
            mask[pixel * 4 + 2] = pixel * 4 + 0;
            mask[pixel * 4 + 3] = pixel * 4 + 3;
        }
        break :blk mask;
    };
    var at: usize = 0;
    while (at + lanes * 4 <= source.len) : (at += lanes * 4) {
        const block: Block = source[at..][0 .. lanes * 4].*;
        target[at..][0 .. lanes * 4].* = @shuffle(u8, block, undefined, order);
    }
    while (at < source.len) : (at += 4) {
        target[at + 0] = source[at + 2];
        target[at + 1] = source[at + 1];
        target[at + 2] = source[at + 0];
        target[at + 3] = source[at + 3];
    }
}
