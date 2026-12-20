const std = @import("std");

pub const Policy = struct {
    unwritten_fields: []const []const u8,
    unwritten_field_bytes_min: usize,
    poisoned_bytes_max: usize,

    pub const Problem = enum {
        unsupported_layout,
        no_unwritten_fields,
        zero_minimum,
        unknown_field,
        duplicate_field,
        small_field,
        poisoned_remainder,
    };

    pub fn check(comptime self: Policy, comptime T: type) ?Problem {
        if (@typeInfo(T) != .@"struct") return .unsupported_layout;
        if (@typeInfo(T).@"struct".layout == .@"packed") return .unsupported_layout;
        for (@typeInfo(T).@"struct".field_attrs) |attributes| {
            if (attributes.@"comptime") return .unsupported_layout;
        }
        if (self.unwritten_fields.len == 0) return .no_unwritten_fields;
        if (self.unwritten_field_bytes_min == 0) return .zero_minimum;
        var reserved: usize = 0;
        for (self.unwritten_fields, 0..) |name, index| {
            if (!@hasField(T, name)) return .unknown_field;
            for (self.unwritten_fields[0..index]) |earlier| {
                if (std.mem.eql(u8, earlier, name)) return .duplicate_field;
            }
            const bytes = @sizeOf(@FieldType(T, name));
            if (bytes < self.unwritten_field_bytes_min) return .small_field;
            reserved += bytes;
        }
        if (@sizeOf(T) - reserved > self.poisoned_bytes_max) return .poisoned_remainder;
        return null;
    }
};

pub fn Object(comptime T: type, comptime policy: Policy) type {
    if (policy.check(T)) |problem|
        @compileError("invalid object reservation policy: " ++ @tagName(problem));
    return struct {
        pub const storage_bytes = @sizeOf(T);
        pub const reserved_field_bytes = reserved: {
            var total: usize = 0;
            for (policy.unwritten_fields) |name| total += @sizeOf(@FieldType(T, name));
            break :reserved total;
        };
        pub const poisoned_bytes_bound = storage_bytes - reserved_field_bytes;

        pub fn allocate(allocator: std.mem.Allocator) std.mem.Allocator.Error!*T {
            const bytes = allocator.rawAlloc(storage_bytes, .of(T), @returnAddress()) orelse
                return error.OutOfMemory;
            preferBasePages(bytes[0..storage_bytes]);
            const object: *T = @ptrCast(@alignCast(bytes));
            begin(object);
            return object;
        }

        pub fn release(allocator: std.mem.Allocator, object: *T) void {
            end(object);
            const bytes: [*]u8 = @ptrCast(object);
            allocator.rawFree(bytes[0..storage_bytes], .of(T), @returnAddress());
        }

        pub fn begin(object: *T) void {
            poison(object);
        }

        pub fn end(object: *T) void {
            poison(object);
        }

        fn poison(object: *T) void {
            inline for (comptime std.meta.fieldNames(T)) |name| {
                if (comptime !isUnwritten(name)) @field(object, name) = undefined;
            }
        }

        fn isUnwritten(comptime name: []const u8) bool {
            for (policy.unwritten_fields) |unwritten| {
                if (std.mem.eql(u8, unwritten, name)) return true;
            }
            return false;
        }
    };
}

pub fn slice(
    allocator: std.mem.Allocator,
    comptime T: type,
    comptime alignment: ?std.mem.Alignment,
    count: usize,
) std.mem.Allocator.Error![]align(if (alignment) |chosen| chosen.toByteUnits() else @alignOf(T)) T {
    const chosen: std.mem.Alignment = alignment orelse comptime .of(T);
    const Many = [*]align(chosen.toByteUnits()) T;
    const bytes = std.math.mul(usize, @sizeOf(T), count) catch return error.OutOfMemory;
    if (bytes == 0) {
        const address = comptime chosen.backward(std.math.maxInt(usize));
        return @as(Many, @ptrFromInt(address))[0..count];
    }
    const memory = allocator.rawAlloc(bytes, chosen, @returnAddress()) orelse
        return error.OutOfMemory;
    preferBasePages(memory[0..bytes]);
    return @as(Many, @ptrCast(@alignCast(memory)))[0..count];
}

fn preferBasePages(storage: []u8) void {
    if (comptime @import("builtin").os.tag != .linux) return;
    if (storage.len < 2 * 1024 * 1024) return;
    const page = std.heap.pageSize();
    const base = @intFromPtr(storage.ptr);
    const start = std.mem.alignForward(usize, base, page);
    const end = std.mem.alignBackward(usize, base + storage.len, page);
    if (start < end) _ = std.os.linux.madvise(@ptrFromInt(start), end - start, std.os.linux.MADV.NOHUGEPAGE);
}

pub const page_allocator: std.mem.Allocator = if (@import("builtin").os.tag == .linux) .{
    .ptr = undefined,
    .vtable = &sparse_pages,
} else std.heap.page_allocator;

const sparse_pages: std.mem.Allocator.VTable = .{
    .alloc = allocatePages,
    .resize = resizePages,
    .remap = remapPages,
    .free = std.heap.PageAllocator.vtable.free,
};

fn adviseMapping(memory: [*]u8, length: usize) void {
    const full = std.mem.alignForward(usize, length, std.heap.pageSize());
    preferBasePages(memory[0..full]);
}

fn allocatePages(context: *anyopaque, length: usize, alignment: std.mem.Alignment, address: usize) ?[*]u8 {
    const memory = std.heap.PageAllocator.vtable.alloc(context, length, alignment, address) orelse return null;
    adviseMapping(memory, length);
    return memory;
}

fn resizePages(context: *anyopaque, old: []u8, alignment: std.mem.Alignment, length: usize, address: usize) bool {
    if (!std.heap.PageAllocator.vtable.resize(context, old, alignment, length, address)) return false;
    if (length > old.len) adviseMapping(old.ptr, length);
    return true;
}

fn remapPages(context: *anyopaque, old: []u8, alignment: std.mem.Alignment, length: usize, address: usize) ?[*]u8 {
    const memory = std.heap.PageAllocator.vtable.remap(context, old, alignment, length, address) orelse return null;
    if (length > old.len) adviseMapping(memory, length);
    return memory;
}

pub fn create(allocator: std.mem.Allocator, comptime T: type) std.mem.Allocator.Error!*T {
    return &(try slice(allocator, T, null, 1))[0];
}

pub fn destroy(allocator: std.mem.Allocator, object: anytype) void {
    const T = @typeInfo(@TypeOf(object)).pointer.child;
    const storage: []T = @as([*]T, @ptrCast(object))[0..1];
    release(allocator, storage);
}

pub fn release(allocator: std.mem.Allocator, storage: anytype) void {
    const info = @typeInfo(@TypeOf(storage)).pointer;
    comptime std.debug.assert(info.size == .slice and info.sentinel_ptr == null);
    const bytes: []u8 = @ptrCast(@constCast(storage));
    if (bytes.len == 0) return;
    const alignment: std.mem.Alignment = .fromByteUnits(info.attrs.@"align" orelse @alignOf(info.child));
    allocator.rawFree(bytes, alignment, @returnAddress());
}

pub fn releaseCold(allocator: std.mem.Allocator, storage: anytype) void {
    if (storage.len != 0) _ = clearPages(std.mem.sliceAsBytes(storage));
    release(allocator, storage);
}

pub const clear_span = std.heap.page_size_min;

const Pages = struct { start: usize, end: usize };

fn wholePages(storage: []const u8) ?Pages {
    if (storage.len < 8 * std.heap.page_size_min) return null;
    const page = std.heap.pageSize();
    if (storage.len < 4 * page) return null;
    const base = @intFromPtr(storage.ptr);
    const start = std.mem.alignForward(usize, base, page) - base;
    const len = std.mem.alignBackward(usize, storage.len - start, page);
    return if (len >= 4 * page) .{ .start = start, .end = start + len } else null;
}

const mach = struct {
    extern "c" fn mach_vm_allocate(task: u32, address: *u64, size: u64, flags: c_int) c_int;
    extern "c" fn mach_vm_copy(task: u32, source: u64, size: u64, destination: u64) c_int;
    extern "c" fn mach_vm_deallocate(task: u32, address: u64, size: u64) c_int;

    fn zero(storage: []u8) bool {
        const task = std.c.mach_task_self();
        var empty: u64 = 0;
        if (mach_vm_allocate(task, &empty, storage.len, 1) != 0) return false;
        defer {
            const result = mach_vm_deallocate(task, empty, storage.len);
            std.debug.assert(result == 0);
        }
        return mach_vm_copy(task, empty, storage.len, @intFromPtr(storage.ptr)) == 0;
    }
};

fn clearPages(storage: []u8) ?Pages {
    const os = @import("builtin").os.tag;
    if (!os.isDarwin() and (os != .linux or storage.len < 1024 * 1024)) return null;
    const pages = wholePages(storage) orelse return null;
    const middle = storage[pages.start..pages.end];
    const cleared = if (os.isDarwin()) mach.zero(middle) else linuxZero(middle);
    return if (cleared) pages else null;
}

pub fn clear(storage: []u8) void {
    const pages = clearPages(storage) orelse return clearBytes(storage);
    clearBytes(storage[0..pages.start]);
    clearBytes(storage[pages.end..]);
}

fn linuxZero(storage: []u8) bool {
    const linux = std.os.linux;
    return linux.madvise(storage.ptr, storage.len, linux.MADV.FREE) == 0 and
        linux.madvise(storage.ptr, storage.len, linux.MADV.DONTNEED) == 0;
}

fn clearBytes(storage: []u8) void {
    var rest = storage;
    while (rest.len != 0) {
        const span = rest[0..firstSpan(rest)];
        if (!zeroed(span)) @memset(span, 0);
        rest = rest[span.len..];
    }
}

pub fn copy(destination: []u8, source: []const u8) void {
    std.debug.assert(destination.len == source.len);
    if (comptime @import("builtin").os.tag.isDarwin()) {
        if (wholePages(destination)) |pages| {
            const from = @intFromPtr(source.ptr) + pages.start;
            const to = @intFromPtr(destination.ptr) + pages.start;
            if (std.mem.isAligned(from, std.heap.pageSize()) and
                mach.mach_vm_copy(std.c.mach_task_self(), from, pages.end - pages.start, to) == 0)
            {
                copyBytes(destination[0..pages.start], source[0..pages.start]);
                copyBytes(destination[pages.end..], source[pages.end..]);
                return;
            }
        }
    }
    copyBytes(destination, source);
}

fn copyBytes(destination: []u8, source: []const u8) void {
    var offset: usize = 0;
    while (offset < destination.len) {
        const size = firstSpan(destination[offset..]);
        const dst = destination[offset..][0..size];
        const src = source[offset..][0..size];
        if (!std.mem.eql(u8, dst, src)) @memcpy(dst, src);
        offset += size;
    }
}

fn firstSpan(bytes: []const u8) usize {
    return @min(bytes.len, clear_span - (@intFromPtr(bytes.ptr) % clear_span));
}

fn zeroed(span: []const u8) bool {
    const word = @sizeOf(usize);
    const address = @intFromPtr(span.ptr);
    const head = @min(span.len, std.mem.alignForward(usize, address, word) - address);
    for (span[0..head]) |byte| if (byte != 0) return false;
    const body = span[head..];
    const aligned: []align(word) const u8 = @alignCast(body[0 .. body.len - body.len % word]);
    var words = std.mem.bytesAsSlice(usize, aligned);
    const Block = @Vector(8, usize);
    while (words.len >= 8) : (words = words[8..]) {
        const block: Block = words[0..8].*;
        if (@reduce(.Or, block) != 0) return false;
    }
    for (words) |value| if (value != 0) return false;
    for (body[aligned.len..]) |byte| if (byte != 0) return false;
    return true;
}
