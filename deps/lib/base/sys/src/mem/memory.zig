const std = @import("std");
const builtin = @import("builtin");
const capabilities = @import("../rt/capabilities.zig");
const observe_mod = @import("observer.zig");

pub const required_capabilities = capabilities.noLibc(&.{.memory_mapping});
pub const observe = observe_mod;

pub const MapError = error{
    AccessDenied,
    OutOfMemory,
    PermissionDenied,
    UnsupportedPlatform,
    MapFailed,
};

pub const ProtectError = error{
    AccessDenied,
    InvalidMapping,
    OutOfMemory,
    PermissionDenied,
    UnsupportedPlatform,
    ProtectFailed,
};

pub const DiscardError = error{
    AccessDenied,
    OutOfMemory,
    PermissionDenied,
    UnsupportedPlatform,
    DiscardFailed,
};

pub const DecommitError = MapError || ProtectError;

pub const Protection = struct {
    read: bool = false,
    write: bool = false,
    execute: bool = false,
};

pub const ExecutablePolicy = enum {
    unverified,
    linux,
    macos_non_hardened,
    unsupported_hardened,
};

pub const PublicationError = MapError || ProtectError || error{
    InvalidExecutableExtent,
    InvalidPublication,
    InvalidPatch,
    UnsupportedPublicationPolicy,
    PublicationFailed,
};

pub const ExecutablePatch = struct {
    offset: usize,
    bytes: [8]u8,
    len: u8,
};

pub const ExecutablePiece = struct {
    offset: usize,
    bytes: []const u8,
};

pub const ExecutableExtent = struct {
    code_bytes: usize,
    data_bytes: usize = 0,
};

pub const ExecutableMapping = struct {
    mapping: []align(std.heap.page_size_min) u8,
    data: []align(std.heap.page_size_min) u8,
    used: usize,
    policy: ExecutablePolicy,
    phase: Phase = .building,

    const Phase = enum { building, writing, callable, failed, closed };
    const Self = @This();

    pub fn init(extent: ExecutableExtent, policy: ExecutablePolicy) PublicationError!Self {
        try validateExecutablePolicy(policy);
        const used = extent.code_bytes;
        if (used == 0) return error.InvalidExecutableExtent;
        const code_aligned = pageAlign(used) orelse return error.InvalidExecutableExtent;
        const data_aligned = if (extent.data_bytes == 0)
            0
        else
            pageAlign(extent.data_bytes) orelse return error.InvalidExecutableExtent;
        if (comptime appleJit()) {
            const mapping = try mapJit(code_aligned);
            errdefer unmap(mapping);
            const data: []align(std.heap.page_size_min) u8 = if (data_aligned == 0)
                &.{}
            else
                try mapAnonymous(data_aligned, .{ .read = true, .write = true });
            return .{ .mapping = mapping, .data = data, .used = used, .policy = policy };
        }
        const total = std.math.add(usize, code_aligned, data_aligned) catch return error.InvalidExecutableExtent;
        const whole = try mapAnonymous(total, .{ .read = true, .write = true });
        return .{
            .mapping = whole[0..code_aligned],
            .data = @alignCast(whole[code_aligned..]),
            .used = used,
            .policy = policy,
        };
    }

    pub fn reservationAddress(self: *const Self) usize {
        std.debug.assert(self.phase == .building);
        return @intFromPtr(self.mapping.ptr);
    }

    pub fn mappedBytes(self: *const Self) usize {
        std.debug.assert(self.phase != .closed);
        return self.mapping.len + self.data.len;
    }

    pub fn callableAddress(self: *const Self) PublicationError!usize {
        if (self.phase != .callable) return error.InvalidPublication;
        return @intFromPtr(self.mapping.ptr);
    }

    pub fn publish(self: *Self, pieces: []const ExecutablePiece, patches: []const ExecutablePatch) PublicationError!void {
        return self.publishThrough(invalidateExecutable, pieces, patches);
    }

    fn publishThrough(
        self: *Self,
        comptime synchronize: @TypeOf(invalidateExecutable),
        pieces: []const ExecutablePiece,
        patches: []const ExecutablePatch,
    ) PublicationError!void {
        if (self.phase != .building) return error.InvalidPublication;
        var context = PublicationContext{
            .owner = self,
            .address = @intFromPtr(self.mapping.ptr),
            .mapped_len = self.mapping.len,
            .pieces = pieces,
            .patches = patches,
        };
        try validatePublication(&context, .building);
        self.phase = .writing;
        errdefer self.phase = .failed;
        const status = if (comptime appleJit() and macosCallbackAvailable()) blk: {
            std.mem.doNotOptimizeAway(&AppleJitAllowlist.callbacks);
            break :blk pthread_jit_write_with_callback_np(writeExecutable, &context);
        } else if (comptime appleJit())
            return error.UnsupportedPublicationPolicy
        else
            writeExecutable(&context);
        if (status != 0) return error.PublicationFailed;
        if (comptime !appleJit()) {
            try protect(self.mapping, .{ .read = true, .execute = true });
        }
        synchronize(self.mapping.ptr, self.used) catch return error.PublicationFailed;
        self.phase = .callable;
    }

    pub fn deinit(self: *Self) void {
        std.debug.assert(self.phase != .closed and self.phase != .writing);
        if (comptime appleJit()) {
            unmap(self.mapping);
            if (self.data.len != 0) unmap(self.data);
        } else {
            const whole: []align(std.heap.page_size_min) u8 = self.mapping.ptr[0 .. self.mapping.len + self.data.len];
            unmap(whole);
        }
        self.phase = .closed;
    }
};

const PublicationContext = struct {
    owner: *ExecutableMapping,
    address: usize,
    mapped_len: usize,
    pieces: []const ExecutablePiece,
    patches: []const ExecutablePatch,
};

pub fn validateExecutablePolicy(policy: ExecutablePolicy) error{UnsupportedPublicationPolicy}!void {
    switch (policy) {
        .linux => if (builtin.os.tag != .linux or
            (builtin.cpu.arch != .x86_64 and builtin.cpu.arch != .aarch64 and builtin.cpu.arch != .riscv64))
            return error.UnsupportedPublicationPolicy,
        .macos_non_hardened => {
            if (builtin.os.tag != .macos) return error.UnsupportedPublicationPolicy;
            switch (builtin.cpu.arch) {
                .aarch64 => if (!macosCallbackAvailable()) return error.UnsupportedPublicationPolicy,
                .x86_64 => {},
                else => return error.UnsupportedPublicationPolicy,
            }
        },
        .unverified, .unsupported_hardened => return error.UnsupportedPublicationPolicy,
    }
}

fn appleJit() bool {
    return builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
}

const host_policy: ExecutablePolicy = if (builtin.os.tag == .linux) .linux else .macos_non_hardened;

fn hostPublishes() bool {
    validateExecutablePolicy(host_policy) catch return false;
    return true;
}

fn macosCallbackAvailable() bool {
    if (comptime builtin.os.tag == .macos) {
        return builtin.os.version_range.semver.min.order(.{ .major = 11, .minor = 4, .patch = 0 }) != .lt;
    }
    return false;
}

fn nonoverlapping(address: usize, size: usize, other: usize, other_size: usize) bool {
    if (size == 0 or other_size == 0) return true;
    const end = std.math.add(usize, address, size) catch return false;
    const other_end = std.math.add(usize, other, other_size) catch return false;
    return end <= other or other_end <= address;
}

fn validatePublication(context: *const PublicationContext, phase: ExecutableMapping.Phase) PublicationError!void {
    const owner = context.owner;
    validateExecutablePolicy(owner.policy) catch return error.InvalidPublication;
    if (owner.phase != phase or context.address != @intFromPtr(owner.mapping.ptr) or
        context.mapped_len != owner.mapping.len or owner.used == 0 or
        owner.used > owner.mapping.len)
        return error.InvalidPublication;
    if (!nonoverlapping(context.address, context.mapped_len, @intFromPtr(context.pieces.ptr), std.mem.sliceAsBytes(context.pieces).len) or
        !nonoverlapping(context.address, context.mapped_len, @intFromPtr(context.patches.ptr), std.mem.sliceAsBytes(context.patches).len))
        return error.InvalidPublication;
    var end: usize = 0;
    for (context.pieces) |piece| {
        if (piece.offset < end or piece.offset > owner.used or piece.bytes.len > owner.used - piece.offset)
            return error.InvalidPublication;
        if (!nonoverlapping(context.address, context.mapped_len, @intFromPtr(piece.bytes.ptr), piece.bytes.len))
            return error.InvalidPublication;
        end = piece.offset + piece.bytes.len;
    }
    for (context.patches) |patch| {
        if (patch.len == 0 or patch.len > 8 or patch.offset > owner.used or
            patch.len > owner.used - patch.offset) return error.InvalidPatch;
    }
}

fn writeExecutable(raw: ?*anyopaque) callconv(.c) c_int {
    const context: *PublicationContext = @ptrCast(@alignCast(raw orelse return 1));
    validatePublication(context, .writing) catch return 1;
    const target = context.owner.mapping[0..context.owner.used];
    var end: usize = 0;
    for (context.pieces) |piece| {
        @memset(target[end..piece.offset], 0);
        @memcpy(target[piece.offset..][0..piece.bytes.len], piece.bytes);
        end = piece.offset + piece.bytes.len;
    }
    @memset(target[end..], 0);
    for (context.patches) |patch| {
        @memcpy(target[patch.offset..][0..patch.len], patch.bytes[0..patch.len]);
    }
    return 0;
}

extern "c" fn pthread_jit_write_with_callback_np(
    callback: *const fn (?*anyopaque) callconv(.c) c_int,
    context: ?*anyopaque,
) c_int;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;

const AppleJitAllowlist = struct {
    const callbacks: [2]?*const fn (?*anyopaque) callconv(.c) c_int align(@alignOf(usize)) linksection("__DATA_CONST,__pth_jit_func") = .{ writeExecutable, null };
};

fn mapJit(aligned: usize) MapError![]align(std.heap.page_size_min) u8 {
    if (comptime builtin.os.tag == .macos) {
        var flags: std.posix.MAP = .{ .TYPE = .PRIVATE, .ANONYMOUS = true };
        flags.JIT = true;
        const mapping = std.posix.mmap(null, aligned, .{ .READ = true, .WRITE = true, .EXEC = true }, flags, -1, 0) catch |err| {
            recordMap(.anonymous, 0, aligned, @returnAddress(), false);
            return mapErrorFromMMap(err);
        };
        recordMap(.anonymous, @intFromPtr(mapping.ptr), mapping.len, @returnAddress(), true);
        return mapping;
    } else unreachable;
}

const SynchronizationError = error{CacheSynchronizationFailed};

fn invalidateExecutable(address: [*]u8, used: usize) SynchronizationError!void {
    if (builtin.os.tag == .macos) {
        sys_icache_invalidate(@ptrCast(address), used);
    } else if (builtin.os.tag == .linux and builtin.cpu.arch == .aarch64) {
        invalidateAarch64(address, used);
    } else if (comptime builtin.os.tag == .linux and builtin.cpu.arch == .riscv64) {
        const first = @intFromPtr(address);
        const end = std.math.add(usize, first, used) catch return error.CacheSynchronizationFailed;
        try checkRiscvFlush(std.os.linux.syscall3(.riscv_flush_icache, first, end, 0));
    }
}

fn checkRiscvFlush(status: usize) SynchronizationError!void {
    if (status != 0) return error.CacheSynchronizationFailed;
}

fn invalidateAarch64(address: [*]u8, used: usize) void {
    if (comptime builtin.cpu.arch == .aarch64) {
        const ctr = asm volatile ("mrs %[value], ctr_el0"
            : [value] "=r" (-> usize),
        );
        const data_line: usize = @as(usize, 4) << @as(u6, @intCast((ctr >> 16) & 15));
        const instruction_line: usize = @as(usize, 4) << @as(u6, @intCast(ctr & 15));
        const first = @intFromPtr(address);
        const end = first + used;
        var cursor = first & ~(data_line - 1);
        while (cursor < end) : (cursor += data_line) {
            asm volatile ("dc cvau, %[line]"
                :
                : [line] "r" (cursor),
                : .{ .memory = true });
        }
        asm volatile ("dsb ish" ::: .{ .memory = true });
        cursor = first & ~(instruction_line - 1);
        while (cursor < end) : (cursor += instruction_line) {
            asm volatile ("ic ivau, %[line]"
                :
                : [line] "r" (cursor),
                : .{ .memory = true });
        }
        asm volatile ("dsb ish" ::: .{ .memory = true });
        asm volatile ("isb" ::: .{ .memory = true });
    } else unreachable;
}

var page_allocator_context: u8 = 0;

pub const page_allocator: std.mem.Allocator = .{
    .ptr = &page_allocator_context,
    .vtable = &page_allocator_vtable,
};

const page_allocator_vtable: std.mem.Allocator.VTable = .{
    .alloc = pageAllocatorAlloc,
    .resize = pageAllocatorResize,
    .remap = pageAllocatorRemap,
    .free = pageAllocatorFree,
};

fn pageAllocatorAlloc(
    _: *anyopaque,
    len: usize,
    alignment: std.mem.Alignment,
    _: usize,
) ?[*]u8 {
    const page_size = pageSize();
    const aligned_len = pageAlign(len) orelse return null;
    const alignment_bytes = alignment.toByteUnits();
    if (alignment_bytes <= page_size) {
        const mapping = mapAnonymous(
            aligned_len,
            .{ .read = true, .write = true },
        ) catch return null;
        return mapping.ptr;
    }
    const mapping_len = std.math.add(
        usize,
        aligned_len,
        alignment_bytes,
    ) catch return null;
    const mapping = mapAnonymous(
        mapping_len,
        .{ .read = true, .write = true },
    ) catch return null;
    const base_address = @intFromPtr(mapping.ptr);
    const aligned_address = std.mem.alignForward(
        usize,
        base_address,
        alignment_bytes,
    );
    const prefix_len = aligned_address - base_address;
    if (prefix_len != 0) unmap(mapping[0..prefix_len]);
    const allocation_end = aligned_address + aligned_len;
    const mapping_end = base_address + mapping.len;
    if (allocation_end < mapping_end) {
        const suffix: [*]align(std.heap.page_size_min) u8 =
            @ptrFromInt(allocation_end);
        unmap(suffix[0 .. mapping_end - allocation_end]);
    }
    return @ptrFromInt(aligned_address);
}

fn pageAllocatorResize(
    _: *anyopaque,
    memory: []u8,
    _: std.mem.Alignment,
    new_len: usize,
    _: usize,
) bool {
    const old_aligned_len = pageAlign(memory.len) orelse return false;
    const new_aligned_len = pageAlign(new_len) orelse return false;
    if (new_aligned_len > old_aligned_len) return false;
    if (new_aligned_len < old_aligned_len) {
        const suffix: [*]align(std.heap.page_size_min) u8 = @ptrCast(
            @alignCast(memory.ptr + new_aligned_len),
        );
        unmap(suffix[0 .. old_aligned_len - new_aligned_len]);
    }
    return true;
}

fn pageAllocatorRemap(
    context: *anyopaque,
    memory: []u8,
    alignment: std.mem.Alignment,
    new_len: usize,
    return_address: usize,
) ?[*]u8 {
    if (!pageAllocatorResize(
        context,
        memory,
        alignment,
        new_len,
        return_address,
    )) return null;
    return memory.ptr;
}

fn pageAllocatorFree(
    _: *anyopaque,
    memory: []u8,
    _: std.mem.Alignment,
    _: usize,
) void {
    const aligned_len = pageAlign(memory.len) orelse unreachable;
    const mapping: [*]align(std.heap.page_size_min) u8 =
        @ptrCast(@alignCast(memory.ptr));
    unmap(mapping[0..aligned_len]);
}

const Placement = union(enum) {
    anywhere,
    vacant: Address,
    replace: Address,

    const Address = [*]align(std.heap.page_size_min) u8;

    fn address(self: Placement) ?Address {
        return switch (self) {
            .anywhere => null,
            .vacant, .replace => |value| value,
        };
    }

    fn flags(self: Placement, initial: anytype) MapError!@TypeOf(initial) {
        var result = initial;
        switch (self) {
            .anywhere => {},
            .vacant => {
                if (comptime @hasField(@TypeOf(initial), "FIXED_NOREPLACE")) result.FIXED_NOREPLACE = true;
            },
            .replace => {
                if (comptime !@hasField(@TypeOf(initial), "FIXED")) return error.UnsupportedPlatform;
                result.FIXED = true;
            },
        }
        return result;
    }
};

const MappingOptions = struct {
    shared: bool = false,
    no_reserve: bool = false,
    placement: Placement = .anywhere,
};

const FileMappingOptions = struct {
    placement: Placement = .anywhere,
    offset: usize = 0,
};

const PageSizeCache = struct {
    var value: std.atomic.Value(usize) = .init(0);
};

pub fn pageSize() usize {
    if (comptime builtin.os.tag != .linux) return std.heap.pageSize();
    if (std.heap.page_size_min == std.heap.page_size_max) return std.heap.page_size_min;

    const cached = PageSizeCache.value.load(.unordered);
    if (cached != 0) return cached;
    const detected = detectLinuxPageSize();
    PageSizeCache.value.store(detected, .unordered);
    return detected;
}

const LinuxPageAlignmentProbe = struct {
    base_address: usize,

    fn alignment(self: @This(), candidate: usize) PageAlignment {
        const address: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(self.base_address + candidate);
        const result = std.os.linux.mprotect(address, std.heap.page_size_min, .{});
        return switch (std.os.linux.errno(result)) {
            .SUCCESS => .aligned,
            .INVAL => .unaligned,
            else => .failed,
        };
    }
};

fn detectLinuxPageSize() usize {
    if (comptime builtin.os.tag != .linux) return std.heap.page_size_max;

    const linux = std.os.linux;
    const probe_len = std.heap.page_size_max * 2;
    const mapped = linux.mmap(
        null,
        probe_len,
        .{},
        .{ .TYPE = .PRIVATE, .ANONYMOUS = true },
        -1,
        0,
    );
    if (linux.errno(mapped) != .SUCCESS) return std.heap.page_size_max;
    const base: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(mapped);
    defer _ = linux.munmap(base, probe_len);

    return detectPageSize(
        std.heap.page_size_min,
        std.heap.page_size_max,
        LinuxPageAlignmentProbe{ .base_address = mapped },
    );
}

const PageAlignment = enum {
    aligned,
    unaligned,
    failed,
};

fn detectPageSize(minimum: usize, maximum: usize, probe: anytype) usize {
    var candidate = minimum;
    while (candidate < maximum) : (candidate *= 2) {
        switch (probe.alignment(candidate)) {
            .aligned => return candidate,
            .unaligned => {},
            .failed => return maximum,
        }
    }
    return maximum;
}

const PageAlignmentProbeFixture = struct {
    expected: usize,
    fail: bool = false,

    fn alignment(self: @This(), candidate: usize) PageAlignment {
        if (self.fail) return .failed;
        return if (candidate < self.expected) .unaligned else .aligned;
    }
};

pub fn pageAlign(byte_count: usize) ?usize {
    return alignForward(usize, byte_count, pageSize());
}

pub fn alignForward(comptime T: type, value: T, alignment: T) ?T {
    std.debug.assert(std.math.isPowerOfTwo(alignment));
    const mask = alignment - 1;
    const bumped = std.math.add(T, value, mask) catch return null;
    return bumped & ~mask;
}

pub fn protectionSupported() bool {
    return switch (builtin.os.tag) {
        .linux, .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => true,
        else => false,
    };
}

const Linear = struct {
    const Range = struct {
        begin: usize,
        end: usize,

        fn of(mapping: []const u8) Range {
            return .{ .begin = @intFromPtr(mapping.ptr), .end = @intFromPtr(mapping.ptr) + mapping.len };
        }

        fn holds(range: Range, other: Range) bool {
            return range.begin <= other.begin and other.end <= range.end;
        }

        fn meets(range: Range, other: Range) bool {
            return range.begin < other.end and other.begin < range.end;
        }
    };

    const List = struct {
        items: [32]Range = undefined,
        len: usize = 0,

        fn add(list: *List, range: Range) MapError!void {
            if (list.len == list.items.len) return error.OutOfMemory;
            list.items[list.len] = range;
            list.len += 1;
        }

        fn slice(list: *const List) []const Range {
            return list.items[0..list.len];
        }
    };

    var reserved: List = .{};
    var placed: List = .{};
    const Source = struct {
        range: Range,
        descriptor: std.posix.fd_t,
        offset: u64,
        closing: bool = false,
    };

    const Paging = struct {
        window: Range,
        shift: std.math.Log2Int(usize),
        unit: std.math.Log2Int(usize),
        lazy: bool,
        present: []u8,
        scratch: []u8,
        sources: [8]Source = undefined,
        count: usize = 0,

        fn source(state: *Paging, address: usize) ?*Source {
            for (state.sources[0..state.count]) |*held| {
                if (held.range.begin <= address and address < held.range.end) return held;
            }
            return null;
        }

        fn fault(state: *Paging, address: usize) void {
            const held = state.source(address) orelse {
                state.present[(address - state.window.begin) >> state.shift] = 1;
                return;
            };
            const size = @as(usize, 1) << state.unit;
            const length = held.range.end - held.range.begin;
            const position = held.offset + (address - held.range.begin);
            const first = @max(position & ~(@as(u64, size) - 1), held.offset);
            const last = @min((position & ~(@as(u64, size) - 1)) + size, held.offset + length);
            const begin = held.range.begin + @as(usize, @intCast(first - held.offset));
            const end = held.range.begin + @as(usize, @intCast(last - held.offset));
            const wanted = end - begin;
            var filled: usize = 0;
            while (filled < wanted) {
                const vector: std.os.wasi.iovec_t = .{ .base = state.scratch.ptr + filled, .len = wanted - filled };
                var moved: usize = 0;
                if (std.os.wasi.fd_pread(held.descriptor, @ptrCast(&vector), 1, first + filled, &moved) != .SUCCESS) @panic("a mapped file could not be read");
                if (moved == 0) break;
                filled += moved;
            }
            @memset(state.scratch[filled..wanted], 0);
            const granule = @as(usize, 1) << state.shift;
            var at = begin;
            while (at < end) : (at += granule) {
                const mark = &state.present[(at - state.window.begin) >> state.shift];
                if (mark.* != 0) continue;
                mark.* = 1;
                const target: [*]u8 = @ptrFromInt(at);
                @memcpy(target[0..granule], state.scratch[at - begin ..][0..granule]);
            }
        }

        fn cover(state: *Paging, address: usize, length: usize) void {
            if (length == 0 or address < state.window.begin or address >= state.window.end) return;
            const granule = @as(usize, 1) << state.shift;
            var at = address & ~(granule - 1);
            const end = @min(address + length, state.window.end);
            while (at < end) : (at += granule) {
                if (state.present[(at - state.window.begin) >> state.shift] == 0) state.fault(at);
            }
        }

        fn supply(state: *Paging, address: usize, bytes: []const u8) void {
            const granule = @as(usize, 1) << state.shift;
            const first = (address - state.window.begin) >> state.shift;
            const marks = state.present[first .. first + (bytes.len >> state.shift)];
            var at: usize = 0;
            while (at < marks.len) {
                if (marks[at] != 0) {
                    at += 1;
                    continue;
                }
                const begin = at;
                while (at < marks.len and marks[at] == 0) : (at += 1) {}
                @memset(marks[begin..at], 1);
                const target: [*]u8 = @ptrFromInt(address + begin * granule);
                @memcpy(target[0 .. (at - begin) * granule], bytes[begin * granule .. at * granule]);
            }
        }

        fn forget(state: *Paging, range: Range) void {
            for (state.sources[0..state.count], 0..) |held, index| {
                if (held.range.begin != range.begin or held.range.end != range.end) continue;
                if (held.closing) _ = std.os.wasi.fd_close(held.descriptor);
                state.count -= 1;
                state.sources[index] = state.sources[state.count];
                @memset(state.present[(range.begin - state.window.begin) >> state.shift .. (range.end - state.window.begin) >> state.shift], 0);
                return;
            }
        }
    };

    var paging: ?Paging = null;

    fn touch(address: usize) callconv(.c) void {
        const state = &(paging orelse return);
        state.fault(address);
    }

    fn touchRange(address: usize, length: usize) callconv(.c) void {
        const state = &(paging orelse return);
        state.cover(address, length);
    }

    fn extent() usize {
        return @wasmMemorySize(0) * std.wasm.page_size;
    }

    var frontier: usize = 0;
    var limit: usize = 0;

    fn edge() usize {
        return if (limit == extent()) frontier else extent();
    }

    fn pages(bytes: usize) usize {
        return (bytes + std.wasm.page_size - 1) / std.wasm.page_size;
    }

    const Growth = extern struct {
        count: u64 = 0,
        copied: u64 = 0,
        frontier: u64 = 0,
    };

    var growth: Growth = .{};

    const floor: usize = if (@sizeOf(usize) == 8) 1 << 30 else 64 << 20;

    fn reservedBelow(below: usize) usize {
        var total: usize = 0;
        for (reserved.slice()) |range| {
            if (range.begin >= below) continue;
            total += @min(range.end, below) - range.begin;
        }
        return total;
    }

    fn grow(to: usize) MapError!void {
        const current = extent();
        if (to <= current) return;
        const ahead = @max(current - reservedBelow(current), floor);
        if (@wasmMemoryGrow(0, pages(to - current) + pages(ahead)) < 0 and @wasmMemoryGrow(0, pages(to - current)) < 0) return error.OutOfMemory;
        growth.count += 1;
        growth.copied += current;
    }

    const Free = struct {
        next: ?*Free,
        length: usize,
    };

    var free: ?*Free = null;

    fn reuse(length: usize) ?[*]align(std.heap.page_size_min) u8 {
        const wanted = std.mem.alignForward(usize, length, std.heap.page_size_min);
        var link = &free;
        while (link.*) |block| : (link = &block.next) {
            if (block.length < wanted) continue;
            if (block.length == wanted) {
                link.* = block.next;
            } else {
                const rest: *Free = @ptrFromInt(@intFromPtr(block) + wanted);
                rest.* = .{ .next = block.next, .length = block.length - wanted };
                link.* = rest;
            }
            const bytes: [*]align(std.heap.page_size_min) u8 = @ptrCast(@alignCast(block));
            @memset(bytes[0..wanted], 0);
            return bytes;
        }
        return null;
    }

    fn place(length: usize, address: ?[*]align(std.heap.page_size_min) u8, reserve: bool) MapError![]align(std.heap.page_size_min) u8 {
        const fixed = address orelse {
            if (reuse(length)) |bytes| return bytes[0..length];
            var begin = std.mem.alignForward(usize, frontier, std.heap.page_size_min);
            if (begin + length > limit) {
                begin = std.mem.alignForward(usize, edge(), std.heap.page_size_min);
                try grow(begin + length);
                limit = extent();
            }
            frontier = begin + length;
            growth.frontier = @max(growth.frontier, frontier);
            const fresh: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(begin);
            return fresh[0..length];
        };
        const range: Range = .{ .begin = @intFromPtr(fixed), .end = @intFromPtr(fixed) + length };
        const window = for (reserved.slice()) |held| {
            if (held.holds(range)) break true;
        } else false;
        if (reserve or !window) {
            if (range.begin < edge()) return error.MapFailed;
            if (reserve) try reserved.add(range);
            try grow(range.end);
            frontier = range.end;
            limit = extent();
            return fixed[0..length];
        }
        for (placed.slice()) |taken| if (taken.meets(range)) return error.MapFailed;
        try placed.add(range);
        return fixed[0..length];
    }

    fn load(descriptor: std.posix.fd_t, length: usize, options: FileMappingOptions) MapError![]align(std.heap.page_size_min) u8 {
        const mapping = try place(length, options.placement.address(), false);
        if (paging) |*state| {
            const range: Range = .of(mapping);
            if (state.lazy and state.window.holds(range)) {
                if (state.count == state.sources.len) {
                    release(mapping);
                    return error.OutOfMemory;
                }
                state.sources[state.count] = .{ .range = range, .descriptor = descriptor, .offset = options.offset };
                state.count += 1;
                return mapping;
            }
        }
        var filled: usize = 0;
        while (filled < length) {
            const vector: std.os.wasi.iovec_t = .{ .base = mapping.ptr + filled, .len = length - filled };
            var count: usize = 0;
            if (std.os.wasi.fd_pread(descriptor, @ptrCast(&vector), 1, options.offset + filled, &count) != .SUCCESS) {
                release(mapping);
                return error.MapFailed;
            }
            if (count == 0) break;
            filled += count;
        }
        @memset(mapping[filled..], 0);
        return mapping;
    }

    fn release(mapping: []align(std.heap.page_size_min) u8) void {
        const range: Range = .of(mapping);
        if (paging) |*state| state.forget(range);
        for (placed.slice(), 0..) |taken, index| {
            if (taken.begin != range.begin or taken.end != range.end) continue;
            placed.len -= 1;
            placed.items[index] = placed.items[placed.len];
            return;
        }
        for (reserved.slice()) |held| if (held.meets(range)) return;
        const length = std.mem.alignForward(usize, mapping.len, std.heap.page_size_min);
        if (length == 0) return;
        const block: *Free = @ptrCast(mapping.ptr);
        block.* = .{ .next = free, .length = length };
        free = block;
    }
};

comptime {
    if (builtin.os.tag == .wasi) {
        @export(&Linear.touch, .{ .name = "tiny_window_touch" });
        @export(&Linear.touchRange, .{ .name = "tiny_window_touch_range" });
        @export(&Linear.growth, .{ .name = "tiny_memory_growth" });
    }
}

pub const WindowPaging = struct {
    shift: std.math.Log2Int(usize),
    unit: std.math.Log2Int(usize),
    lazy: bool,
};

pub fn pageWindow(window: []align(std.heap.page_size_min) u8, options: WindowPaging) MapError!void {
    if (comptime builtin.os.tag != .wasi) return error.UnsupportedPlatform;
    const end: [*]align(std.heap.page_size_min) u8 = @alignCast(window.ptr + window.len);
    const present = try Linear.place((pageAlign(window.len >> options.shift) orelse return error.OutOfMemory) + pageSize(), end, true);
    const scratch = try Linear.place(pageAlign(@as(usize, 1) << options.unit) orelse return error.OutOfMemory, null, false);
    Linear.paging = .{ .window = .of(window), .shift = options.shift, .unit = options.unit, .lazy = options.lazy, .present = present, .scratch = scratch };
}

pub const WindowAccess = struct {
    base: usize,
    span: usize,
    shift: std.math.Log2Int(usize),
    present: usize,
    touch: *const fn (address: usize) callconv(.c) void,
    touch_range: *const fn (address: usize, length: usize) callconv(.c) void,
};

pub fn windowAccess() ?WindowAccess {
    if (comptime builtin.os.tag != .wasi) return null;
    const state = &(Linear.paging orelse return null);
    return .{
        .base = state.window.begin,
        .span = state.window.end - state.window.begin,
        .shift = state.shift,
        .present = @intFromPtr(state.present.ptr),
        .touch = &Linear.touch,
        .touch_range = &Linear.touchRange,
    };
}

pub fn pagedWindow() ?[]const u8 {
    if (comptime builtin.os.tag != .wasi) return null;
    const state = &(Linear.paging orelse return null);
    return state.present[0 .. (state.window.end - state.window.begin) >> state.shift];
}

pub fn supplyWindow(address: usize, bytes: []const u8) void {
    if (comptime builtin.os.tag != .wasi) return;
    const state = &(Linear.paging orelse return);
    if (!state.lazy or address < state.window.begin or state.window.end - address < bytes.len) return;
    state.supply(address, bytes);
}

pub fn holdsDescriptor(descriptor: std.posix.fd_t) bool {
    if (comptime builtin.os.tag != .wasi) return false;
    const state = &(Linear.paging orelse return false);
    var held = false;
    for (state.sources[0..state.count]) |*source| {
        if (source.descriptor != descriptor) continue;
        source.closing = true;
        held = true;
    }
    return held;
}

pub fn anonymousMappingSupported() bool {
    return switch (builtin.os.tag) {
        .linux, .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => true,
        else => false,
    };
}

pub fn mapAnonymous(byte_count: usize, protection: Protection) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    const aligned_len = pageAlign(@max(byte_count, 1)) orelse {
        recordMap(.anonymous, 0, byte_count, return_address, false);
        return error.OutOfMemory;
    };
    const mapping = mapAnonymousWithOptions(
        aligned_len,
        protection,
        .{},
    ) catch |err| {
        recordMap(.anonymous, 0, aligned_len, return_address, false);
        return err;
    };
    recordMap(
        .anonymous,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
    return mapping;
}

pub fn mapAnonymousNoReserve(
    byte_count: usize,
    protection: Protection,
) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    const aligned_len = pageAlign(@max(byte_count, 1)) orelse {
        recordMap(.anonymous, 0, byte_count, return_address, false);
        return error.OutOfMemory;
    };
    const mapping = mapAnonymousWithOptions(
        aligned_len,
        protection,
        .{ .no_reserve = true },
    ) catch |err| {
        recordMap(.anonymous, 0, aligned_len, return_address, false);
        return err;
    };
    recordMap(
        .anonymous,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
    return mapping;
}

pub fn mapSharedAnonymous(byte_count: usize, protection: Protection) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    const aligned_len = pageAlign(@max(byte_count, 1)) orelse {
        recordMap(.anonymous, 0, byte_count, return_address, false);
        return error.OutOfMemory;
    };
    const mapping = mapAnonymousWithOptions(
        aligned_len,
        protection,
        .{ .shared = true },
    ) catch |err| {
        recordMap(.anonymous, 0, aligned_len, return_address, false);
        return err;
    };
    recordMap(
        .anonymous,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
    return mapping;
}

pub fn reserveAddressSpace(byte_count: usize) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    const aligned_len = pageAlign(@max(byte_count, 1)) orelse {
        recordMap(.reserve, 0, byte_count, return_address, false);
        return error.OutOfMemory;
    };
    const mapping = mapAnonymousWithOptions(
        aligned_len,
        .{},
        .{ .no_reserve = true },
    ) catch |err| {
        recordMap(.reserve, 0, aligned_len, return_address, false);
        return err;
    };
    recordMap(
        .reserve,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
    return mapping;
}

pub fn reserveAddressSpaceAt(
    address: [*]align(std.heap.page_size_min) u8,
    byte_count: usize,
) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    const aligned_len = pageAlign(@max(byte_count, 1)) orelse {
        recordMap(.reserve, @intFromPtr(address), byte_count, return_address, false);
        return error.OutOfMemory;
    };
    const mapping = mapAnonymousWithOptions(
        aligned_len,
        .{},
        .{ .no_reserve = true, .placement = .{ .vacant = address } },
    ) catch |err| {
        recordMap(.reserve, @intFromPtr(address), aligned_len, return_address, false);
        return err;
    };
    if (mapping.ptr != address) {
        unmap(mapping);
        recordMap(.reserve, @intFromPtr(address), aligned_len, return_address, false);
        return error.MapFailed;
    }
    recordMap(.reserve, @intFromPtr(address), mapping.len, return_address, true);
    return mapping;
}

pub fn mapAnonymousFixed(
    address: [*]align(std.heap.page_size_min) u8,
    byte_count: usize,
    protection: Protection,
) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    const requested_address = @intFromPtr(address);
    const aligned_len = pageAlign(@max(byte_count, 1)) orelse {
        recordMap(
            .anonymous_fixed,
            requested_address,
            byte_count,
            return_address,
            false,
        );
        return error.OutOfMemory;
    };
    const mapping = mapAnonymousWithOptions(
        aligned_len,
        protection,
        .{ .placement = .{ .replace = address } },
    ) catch |err| {
        recordMap(
            .anonymous_fixed,
            requested_address,
            aligned_len,
            return_address,
            false,
        );
        return err;
    };
    recordMap(
        .anonymous_fixed,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
    return mapping;
}

pub fn mapPrivateFile(
    descriptor: std.posix.fd_t,
    byte_count: usize,
    protection: Protection,
    offset: usize,
) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    if (byte_count == 0) {
        recordMap(.private_file, 0, 0, return_address, false);
        return error.MapFailed;
    }
    const aligned_len = pageAlign(byte_count) orelse {
        recordMap(.private_file, 0, byte_count, return_address, false);
        return error.OutOfMemory;
    };
    const mapping = mapPrivateFileWithOptions(
        descriptor,
        aligned_len,
        protection,
        .{ .offset = offset },
    ) catch |err| {
        recordMap(.private_file, 0, aligned_len, return_address, false);
        return err;
    };
    recordMap(
        .private_file,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
    return mapping;
}

pub fn mapSharedFile(
    descriptor: std.posix.fd_t,
    byte_count: usize,
    protection: Protection,
    offset: usize,
) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    if (byte_count == 0) {
        recordMap(.shared_file, 0, 0, return_address, false);
        return error.MapFailed;
    }
    const aligned_len = pageAlign(byte_count) orelse {
        recordMap(.shared_file, 0, byte_count, return_address, false);
        return error.OutOfMemory;
    };
    const mapping = mapSharedFileWithOptions(
        descriptor,
        aligned_len,
        protection,
        .{ .offset = offset },
    ) catch |err| {
        recordMap(.shared_file, 0, aligned_len, return_address, false);
        return err;
    };
    recordMap(
        .shared_file,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
    return mapping;
}

pub fn mapPrivateFileFixed(
    descriptor: std.posix.fd_t,
    address: [*]align(std.heap.page_size_min) u8,
    byte_count: usize,
    protection: Protection,
    offset: usize,
) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    const requested_address = @intFromPtr(address);
    if (byte_count == 0) {
        recordMap(
            .private_file_fixed,
            requested_address,
            0,
            return_address,
            false,
        );
        return error.MapFailed;
    }
    const aligned_len = pageAlign(byte_count) orelse {
        recordMap(
            .private_file_fixed,
            requested_address,
            byte_count,
            return_address,
            false,
        );
        return error.OutOfMemory;
    };
    const mapping = mapPrivateFileWithOptions(descriptor, aligned_len, protection, .{
        .placement = .{ .replace = address },
        .offset = offset,
    }) catch |err| {
        recordMap(
            .private_file_fixed,
            requested_address,
            aligned_len,
            return_address,
            false,
        );
        return err;
    };
    recordMap(
        .private_file_fixed,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
    return mapping;
}

pub fn mapPrivateFileAt(
    descriptor: std.posix.fd_t,
    address: [*]align(std.heap.page_size_min) u8,
    byte_count: usize,
    protection: Protection,
    offset: usize,
) MapError![]align(std.heap.page_size_min) u8 {
    const return_address = @returnAddress();
    const requested_address = @intFromPtr(address);
    const aligned_len = if (byte_count == 0) null else pageAlign(byte_count);
    const mapping = if (aligned_len) |length|
        mapPrivateFileWithOptions(descriptor, length, protection, .{
            .placement = .{ .vacant = address },
            .offset = offset,
        })
    else
        error.MapFailed;
    const placed = mapping catch |err| {
        recordMap(.private_file_fixed, requested_address, aligned_len orelse byte_count, return_address, false);
        return err;
    };
    if (placed.ptr != address) {
        unmap(placed);
        recordMap(.private_file_fixed, requested_address, placed.len, return_address, false);
        return error.MapFailed;
    }
    recordMap(.private_file_fixed, requested_address, placed.len, return_address, true);
    return placed;
}

fn mapAnonymousWithOptions(
    aligned_len: usize,
    protection: Protection,
    options: MappingOptions,
) MapError![]align(std.heap.page_size_min) u8 {
    switch (builtin.os.tag) {
        .linux => return mapAnonymousLinux(aligned_len, protection, options),
        .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => return mapAnonymousPosix(aligned_len, protection, options),
        .wasi => return Linear.place(aligned_len, options.placement.address(), options.no_reserve),
        else => return error.UnsupportedPlatform,
    }
}

fn mapPrivateFileWithOptions(
    descriptor: std.posix.fd_t,
    aligned_len: usize,
    protection: Protection,
    options: FileMappingOptions,
) MapError![]align(std.heap.page_size_min) u8 {
    switch (builtin.os.tag) {
        .linux => return mapPrivateFileLinux(descriptor, aligned_len, protection, options),
        .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => return mapPrivateFilePosix(descriptor, aligned_len, protection, options),
        .wasi => return Linear.load(descriptor, aligned_len, options),
        else => return error.UnsupportedPlatform,
    }
}

fn mapSharedFileWithOptions(
    descriptor: std.posix.fd_t,
    aligned_len: usize,
    protection: Protection,
    options: FileMappingOptions,
) MapError![]align(std.heap.page_size_min) u8 {
    switch (builtin.os.tag) {
        .linux => return mapSharedFileLinux(descriptor, aligned_len, protection, options),
        .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => return mapSharedFilePosix(descriptor, aligned_len, protection, options),
        else => return error.UnsupportedPlatform,
    }
}

pub fn unmap(mapping: []align(std.heap.page_size_min) u8) void {
    const return_address = @returnAddress();
    switch (builtin.os.tag) {
        .linux => unmapLinux(mapping),
        .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => unmapPosix(mapping),
        .wasi => Linear.release(mapping),
        else => unreachable,
    }
    recordOperation(
        .unmap,
        .unmap,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
}

pub fn protect(mapping: []align(std.heap.page_size_min) u8, protection: Protection) ProtectError!void {
    const return_address = @returnAddress();
    const result: ProtectError!void = switch (builtin.os.tag) {
        .linux => protectLinux(mapping, protection),
        .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => protectPosix(mapping, protection),
        else => error.UnsupportedPlatform,
    };
    result catch |err| {
        recordOperation(
            .protect,
            .protect,
            @intFromPtr(mapping.ptr),
            mapping.len,
            return_address,
            false,
        );
        return err;
    };
    recordOperation(
        .protect,
        .protect,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
}

pub fn discard(mapping: []align(std.heap.page_size_min) u8) DiscardError!void {
    if (mapping.len == 0) return;
    const return_address = @returnAddress();
    const result: DiscardError!void = switch (builtin.os.tag) {
        .linux => discardLinux(mapping),
        .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => discardPosix(mapping),
        else => error.UnsupportedPlatform,
    };
    result catch |err| {
        recordOperation(
            .discard,
            .discard,
            @intFromPtr(mapping.ptr),
            mapping.len,
            return_address,
            false,
        );
        return err;
    };
    recordOperation(
        .discard,
        .discard,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
}

pub fn discardToZero(mapping: []align(std.heap.page_size_min) u8) DiscardError!void {
    if (mapping.len == 0) return;
    const return_address = @returnAddress();
    const result: DiscardError!bool = switch (builtin.os.tag) {
        .linux => adviseLinux(mapping, std.os.linux.MADV.DONTNEED),
        .macos, .ios, .tvos, .watchos => discardToZeroDarwin(mapping),
        else => error.UnsupportedPlatform,
    };
    const applied = result catch |err| {
        recordOperation(.discard, .discard, @intFromPtr(mapping.ptr), mapping.len, return_address, false);
        return err;
    };
    recordOperation(.discard, .discard, @intFromPtr(mapping.ptr), mapping.len, return_address, applied);
    if (!applied) return error.UnsupportedPlatform;
}

pub fn decommit(mapping: []align(std.heap.page_size_min) u8) DecommitError!void {
    if (mapping.len == 0) return;
    const return_address = @returnAddress();
    const result: DecommitError!void = switch (builtin.os.tag) {
        .linux => decommitLinux(mapping),
        .macos, .ios, .tvos, .watchos, .freebsd, .openbsd, .netbsd, .dragonfly => decommitPosix(mapping),
        else => error.UnsupportedPlatform,
    };
    result catch |err| {
        recordOperation(
            .decommit,
            .decommit,
            @intFromPtr(mapping.ptr),
            mapping.len,
            return_address,
            false,
        );
        return err;
    };
    recordOperation(
        .decommit,
        .decommit,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
}

pub const AdviseError = error{
    AccessDenied,
    InvalidMapping,
    OutOfMemory,
    PermissionDenied,
    UnsupportedPlatform,
    AdviseFailed,
};

pub fn adviseHugePages(mapping: []align(std.heap.page_size_min) u8) AdviseError!void {
    return advisePageSize(mapping, true);
}

pub fn avoidHugePages(mapping: []align(std.heap.page_size_min) u8) AdviseError!void {
    return advisePageSize(mapping, false);
}

pub const ReserveFixedResult = union(enum) {
    reserved: []align(std.heap.page_size_min) u8,
    occupied,
    failed: i32,
};

pub fn reserveFixedNoReplace(address: u64, byte_count: usize) ReserveFixedResult {
    std.debug.assert(address != 0);
    std.debug.assert(byte_count > 0);
    if (comptime builtin.os.tag != .linux) return .{ .failed = 38 };
    const linux = std.os.linux;
    const hint: ?[*]u8 = @ptrFromInt(@as(usize, @intCast(address)));
    const flags: linux.MAP = .{
        .TYPE = .PRIVATE,
        .ANONYMOUS = true,
        .FIXED_NOREPLACE = true,
    };
    const rc = linux.mmap(hint, byte_count, .{}, flags, -1, 0);
    const code = linux.errno(rc);
    return switch (code) {
        .SUCCESS => blk: {
            const ptr: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(rc);
            break :blk .{ .reserved = ptr[0..byte_count] };
        },
        .EXIST => .occupied,
        else => .{ .failed = @intCast(@backingInt(code)) },
    };
}

pub fn mapSharedFileFixedErrno(
    descriptor: std.posix.fd_t,
    address: [*]align(std.heap.page_size_min) u8,
    byte_count: usize,
) i32 {
    std.debug.assert(descriptor >= 0);
    std.debug.assert(byte_count > 0);
    if (comptime builtin.os.tag != .linux) return 38;
    const linux = std.os.linux;
    const flags: linux.MAP = .{
        .TYPE = .SHARED,
        .FIXED = true,
    };
    const rc = linux.mmap(
        @ptrCast(address),
        byte_count,
        .{ .READ = true, .WRITE = true },
        flags,
        descriptor,
        0,
    );
    const code = linux.errno(rc);
    return switch (code) {
        .SUCCESS => if (rc == @intFromPtr(address)) 0 else 5,
        else => @intCast(@backingInt(code)),
    };
}

pub const SystemVSegment = struct {
    shmid: u32,
    mapping: []align(std.heap.page_size_min) u8,
};

pub const SystemVError = error{
    Unsupported,
    CreateFailed,
};

const sysv_ipc_private: usize = 0;
const sysv_ipc_creat: usize = 0o1000;
const sysv_ipc_rmid: usize = 0;

pub fn systemVCreate(byte_len: usize) SystemVError!SystemVSegment {
    std.debug.assert(byte_len > 0);
    if (comptime builtin.os.tag != .linux or
        !@hasField(std.os.linux.SYS, "shmget") or
        !@hasField(std.os.linux.SYS, "shmat") or
        !@hasField(std.os.linux.SYS, "shmdt") or
        !@hasField(std.os.linux.SYS, "shmctl"))
    {
        return error.Unsupported;
    }
    const linux = std.os.linux;
    const get_rc = linux.syscall3(
        .shmget,
        sysv_ipc_private,
        byte_len,
        sysv_ipc_creat | 0o600,
    );
    if (linux.errno(get_rc) != .SUCCESS) return error.CreateFailed;
    const shmid: u32 = @intCast(get_rc);
    errdefer _ = linux.syscall3(.shmctl, shmid, sysv_ipc_rmid, 0);
    const at_rc = linux.syscall3(.shmat, shmid, 0, 0);
    if (linux.errno(at_rc) != .SUCCESS) return error.CreateFailed;
    const ptr: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(at_rc);
    std.debug.assert(@intFromPtr(ptr) != 0);
    return .{ .shmid = shmid, .mapping = ptr[0..byte_len] };
}

pub fn systemVRemove(shmid: u32) void {
    std.debug.assert(shmid != std.math.maxInt(u32));
    if (comptime builtin.os.tag == .linux and @hasField(std.os.linux.SYS, "shmctl")) {
        _ = std.os.linux.syscall3(.shmctl, shmid, sysv_ipc_rmid, 0);
    }
}

pub fn systemVDetach(mapping: []align(std.heap.page_size_min) u8) void {
    std.debug.assert(mapping.len > 0);
    if (comptime builtin.os.tag == .linux and @hasField(std.os.linux.SYS, "shmdt")) {
        _ = std.os.linux.syscall1(.shmdt, @intFromPtr(mapping.ptr));
    }
}

fn advisePageSize(
    mapping: []align(std.heap.page_size_min) u8,
    huge: bool,
) AdviseError!void {
    const source: observe.Source = if (huge) .huge_pages else .small_pages;
    if (mapping.len == 0) return;
    const return_address = @returnAddress();
    const result: AdviseError!void = switch (builtin.os.tag) {
        .linux => advisePageSizeLinux(mapping, huge),
        else => error.UnsupportedPlatform,
    };
    result catch |err| {
        recordOperation(
            .advise,
            source,
            @intFromPtr(mapping.ptr),
            mapping.len,
            return_address,
            false,
        );
        return err;
    };
    recordOperation(
        .advise,
        source,
        @intFromPtr(mapping.ptr),
        mapping.len,
        return_address,
        true,
    );
}

fn recordMap(
    source: observe.Source,
    address: usize,
    len: usize,
    return_address: usize,
    succeeded: bool,
) void {
    recordOperation(
        .map,
        source,
        address,
        len,
        return_address,
        succeeded,
    );
}

fn recordOperation(
    operation: observe.Operation,
    source: observe.Source,
    address: usize,
    len: usize,
    return_address: usize,
    succeeded: bool,
) void {
    observe.record(.{
        .operation = operation,
        .source = source,
        .address = address,
        .len = len,
        .return_address = return_address,
        .succeeded = succeeded,
    });
}

fn mapAnonymousLinux(aligned_len: usize, protection: Protection, options: MappingOptions) MapError![]align(std.heap.page_size_min) u8 {
    const linux = std.os.linux;
    const flags = try anonymousMapFlags(linux.MAP, options);
    const rc = linux.mmap(
        if (options.placement.address()) |address| @ptrCast(address) else null,
        aligned_len,
        linuxProtection(protection),
        flags,
        -1,
        0,
    );
    const err = linux.errno(rc);
    if (err == .SUCCESS) {
        const ptr: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(rc);
        return ptr[0..aligned_len];
    }
    return mapErrorFromErrno(err);
}

fn mapPrivateFileLinux(
    descriptor: std.posix.fd_t,
    aligned_len: usize,
    protection: Protection,
    options: FileMappingOptions,
) MapError![]align(std.heap.page_size_min) u8 {
    const linux = std.os.linux;
    const flags = try options.placement.flags(@as(linux.MAP, .{ .TYPE = .PRIVATE }));
    const offset = std.math.cast(i64, options.offset) orelse return error.MapFailed;
    const rc = linux.mmap(
        if (options.placement.address()) |address| @ptrCast(address) else null,
        aligned_len,
        linuxProtection(protection),
        flags,
        descriptor,
        offset,
    );
    const err = linux.errno(rc);
    if (err == .SUCCESS) {
        const ptr: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(rc);
        return ptr[0..aligned_len];
    }
    return mapErrorFromErrno(err);
}

fn mapSharedFileLinux(
    descriptor: std.posix.fd_t,
    aligned_len: usize,
    protection: Protection,
    options: FileMappingOptions,
) MapError![]align(std.heap.page_size_min) u8 {
    const linux = std.os.linux;
    const flags = try options.placement.flags(@as(linux.MAP, .{ .TYPE = .SHARED }));
    const offset = std.math.cast(i64, options.offset) orelse return error.MapFailed;
    const rc = linux.mmap(
        if (options.placement.address()) |address| @ptrCast(address) else null,
        aligned_len,
        linuxProtection(protection),
        flags,
        descriptor,
        offset,
    );
    const err = linux.errno(rc);
    if (err == .SUCCESS) {
        const ptr: [*]align(std.heap.page_size_min) u8 = @ptrFromInt(rc);
        return ptr[0..aligned_len];
    }
    return mapErrorFromErrno(err);
}

fn unmapLinux(mapping: []align(std.heap.page_size_min) u8) void {
    const rc = std.os.linux.munmap(mapping.ptr, mapping.len);
    switch (std.os.linux.errno(rc)) {
        .SUCCESS => return,
        .INVAL, .NOMEM => unreachable,
        else => unreachable,
    }
}

fn protectLinux(mapping: []align(std.heap.page_size_min) u8, protection: Protection) ProtectError!void {
    const rc = std.os.linux.mprotect(mapping.ptr, mapping.len, linuxProtection(protection));
    const err = std.os.linux.errno(rc);
    if (err == .SUCCESS) return;
    return protectErrorFromErrno(err);
}

fn linuxProtection(protection: Protection) std.os.linux.PROT {
    return .{
        .READ = protection.read,
        .WRITE = protection.write,
        .EXEC = protection.execute,
    };
}

fn mapAnonymousPosix(aligned_len: usize, protection: Protection, options: MappingOptions) MapError![]align(std.heap.page_size_min) u8 {
    const flags = try anonymousMapFlags(std.posix.MAP, options);
    return std.posix.mmap(
        options.placement.address(),
        aligned_len,
        posixProtection(protection),
        flags,
        -1,
        0,
    ) catch |err| return mapErrorFromMMap(err);
}

fn mapPrivateFilePosix(
    descriptor: std.posix.fd_t,
    aligned_len: usize,
    protection: Protection,
    options: FileMappingOptions,
) MapError![]align(std.heap.page_size_min) u8 {
    const flags = try options.placement.flags(@as(std.posix.MAP, .{ .TYPE = .PRIVATE }));
    return std.posix.mmap(
        options.placement.address(),
        aligned_len,
        posixProtection(protection),
        flags,
        descriptor,
        options.offset,
    ) catch |err| return mapErrorFromMMap(err);
}

fn mapSharedFilePosix(
    descriptor: std.posix.fd_t,
    aligned_len: usize,
    protection: Protection,
    options: FileMappingOptions,
) MapError![]align(std.heap.page_size_min) u8 {
    const flags = try options.placement.flags(@as(std.posix.MAP, .{ .TYPE = .SHARED }));
    return std.posix.mmap(
        options.placement.address(),
        aligned_len,
        posixProtection(protection),
        flags,
        descriptor,
        options.offset,
    ) catch |err| return mapErrorFromMMap(err);
}

fn unmapPosix(mapping: []align(std.heap.page_size_min) u8) void {
    std.posix.munmap(mapping);
}

fn protectPosix(mapping: []align(std.heap.page_size_min) u8, protection: Protection) ProtectError!void {
    const err = std.posix.errno(std.posix.system.mprotect(
        @ptrCast(mapping.ptr),
        mapping.len,
        posixProtection(protection),
    ));
    if (err == .SUCCESS) return;
    return protectErrorFromErrno(err);
}

fn posixProtection(protection: Protection) std.posix.PROT {
    return .{
        .READ = protection.read,
        .WRITE = protection.write,
        .EXEC = protection.execute,
    };
}

fn discardLinux(mapping: []align(std.heap.page_size_min) u8) DiscardError!void {
    if (comptime @hasDecl(std.os.linux.MADV, "FREE")) {
        if (try adviseLinux(mapping, std.os.linux.MADV.FREE)) return;
    }

    if (comptime @hasDecl(std.os.linux.MADV, "DONTNEED")) {
        if (try adviseLinux(mapping, std.os.linux.MADV.DONTNEED)) return;
        return error.UnsupportedPlatform;
    }

    return error.UnsupportedPlatform;
}

fn discardPosix(mapping: []align(std.heap.page_size_min) u8) DiscardError!void {
    if (comptime @hasDecl(std.posix.MADV, "FREE")) {
        if (try advisePosix(mapping, std.posix.MADV.FREE)) return;
    }

    if (comptime @hasDecl(std.posix.MADV, "DONTNEED")) {
        if (try advisePosix(mapping, std.posix.MADV.DONTNEED)) return;
        return error.UnsupportedPlatform;
    }

    return error.UnsupportedPlatform;
}

fn adviseLinux(mapping: []align(std.heap.page_size_min) u8, advice: u32) DiscardError!bool {
    const err = std.os.linux.errno(std.os.linux.madvise(mapping.ptr, mapping.len, advice));
    return switch (err) {
        .SUCCESS => true,
        .INVAL, .NOSYS => false,
        .PERM => error.PermissionDenied,
        .ACCES => error.AccessDenied,
        .NOMEM => error.OutOfMemory,
        else => error.DiscardFailed,
    };
}

const darwin_mach = struct {
    extern "c" fn mach_vm_allocate(task: u32, address: *u64, size: u64, flags: c_int) c_int;
    extern "c" fn mach_vm_copy(task: u32, source: u64, size: u64, destination: u64) c_int;
    extern "c" fn mach_vm_deallocate(task: u32, address: u64, size: u64) c_int;
};

fn discardToZeroDarwin(mapping: []align(std.heap.page_size_min) u8) DiscardError!bool {
    const page = pageSize();
    if (!std.mem.isAligned(@intFromPtr(mapping.ptr), page) or !std.mem.isAligned(mapping.len, page)) {
        return error.DiscardFailed;
    }
    const task = std.c.mach_task_self();
    var empty: u64 = 0;
    if (darwin_mach.mach_vm_allocate(task, &empty, mapping.len, 1) != 0) return error.OutOfMemory;
    defer {
        const dealloc = darwin_mach.mach_vm_deallocate(task, empty, mapping.len);
        std.debug.assert(dealloc == 0);
    }
    if (darwin_mach.mach_vm_copy(task, empty, mapping.len, @intFromPtr(mapping.ptr)) != 0) {
        return error.DiscardFailed;
    }
    return true;
}

fn advisePosix(mapping: []align(std.heap.page_size_min) u8, advice: u32) DiscardError!bool {
    std.posix.madvise(mapping.ptr, mapping.len, advice) catch |err| switch (err) {
        error.InvalidSyscall, error.MadviseUnavailable => return false,
        error.PermissionDenied => return error.PermissionDenied,
        error.AccessDenied => return error.AccessDenied,
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.DiscardFailed,
    };
    return true;
}

fn advisePageSizeLinux(
    mapping: []align(std.heap.page_size_min) u8,
    huge: bool,
) AdviseError!void {
    const linux = std.os.linux;
    if (comptime !@hasDecl(linux.MADV, "HUGEPAGE")) return error.UnsupportedPlatform;
    const advice: u32 = if (huge) linux.MADV.HUGEPAGE else linux.MADV.NOHUGEPAGE;
    const err = linux.errno(linux.madvise(mapping.ptr, mapping.len, advice));
    return switch (err) {
        .SUCCESS => {},
        .INVAL, .NOSYS => error.UnsupportedPlatform,
        .NOMEM => error.InvalidMapping,
        .AGAIN => error.OutOfMemory,
        .PERM => error.PermissionDenied,
        .ACCES => error.AccessDenied,
        else => error.AdviseFailed,
    };
}

fn decommitLinux(mapping: []align(std.heap.page_size_min) u8) DecommitError!void {
    const remapped = mapAnonymousLinux(mapping.len, .{}, .{
        .no_reserve = true,
        .placement = .{ .replace = mapping.ptr },
    }) catch |err| switch (err) {
        error.UnsupportedPlatform => return protectLinux(mapping, .{}),
        else => return err,
    };
    std.debug.assert(remapped.ptr == mapping.ptr);
}

fn decommitPosix(mapping: []align(std.heap.page_size_min) u8) DecommitError!void {
    const remapped = mapAnonymousPosix(mapping.len, .{}, .{
        .no_reserve = true,
        .placement = .{ .replace = mapping.ptr },
    }) catch |err| switch (err) {
        error.UnsupportedPlatform => return protectPosix(mapping, .{}),
        else => return err,
    };
    std.debug.assert(remapped.ptr == mapping.ptr);
}

fn anonymousMapFlags(comptime Map: type, options: MappingOptions) MapError!Map {
    var flags: Map = .{ .TYPE = if (options.shared) .SHARED else .PRIVATE, .ANONYMOUS = true };
    if (options.no_reserve) {
        if (comptime @hasField(Map, "NORESERVE")) flags.NORESERVE = true;
    }
    return options.placement.flags(flags);
}

fn mapErrorFromErrno(err: std.posix.E) MapError {
    return switch (err) {
        .ACCES => error.AccessDenied,
        .PERM => error.PermissionDenied,
        .NOMEM => error.OutOfMemory,
        else => error.MapFailed,
    };
}

fn mapErrorFromMMap(err: std.posix.MMapError) MapError {
    return switch (err) {
        error.AccessDenied => error.AccessDenied,
        error.PermissionDenied => error.PermissionDenied,
        error.OutOfMemory => error.OutOfMemory,
        error.MemoryMappingNotSupported => error.UnsupportedPlatform,
        else => error.MapFailed,
    };
}

fn protectErrorFromErrno(err: std.posix.E) ProtectError {
    return switch (err) {
        .ACCES => error.AccessDenied,
        .INVAL => error.InvalidMapping,
        .PERM => error.PermissionDenied,
        .NOMEM => error.OutOfMemory,
        else => error.ProtectFailed,
    };
}

fn hugePageAdviceSupported() !bool {
    const probe = try mapAnonymous(pageSize(), .{ .read = true, .write = true });
    defer unmap(probe);
    adviseHugePages(probe) catch |err| switch (err) {
        error.UnsupportedPlatform => return false,
        else => return err,
    };
    return true;
}
