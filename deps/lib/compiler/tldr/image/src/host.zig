const std = @import("std");
const builtin = @import("builtin");
const isa = @import("isa");
const binary = @import("binary.zig");
const table = @import("table.zig");

const has_host_sys = builtin.os.tag == .linux or builtin.os.tag == .macos;
const sys_memory = if (has_host_sys) @import("sys").memory else struct {};

pub const MapError = table.MapError;
pub const ProtectError = table.ProtectError;
pub const PublicationError = table.PublicationError;
pub const Extent = table.Extent;
pub const Piece = table.Piece;
pub const Patch = table.Patch;
pub const Mapping = table.Mapping;
pub const ProtectHook = table.ProtectHook;
pub const Mapper = table.Mapper;

pub const ProtectScope = struct {
    previous: ?ProtectHook,

    pub fn deinit(self: ProtectScope) void {
        protect_hook.store(self.previous, .release);
    }
};

var protect_hook: std.atomic.Value(?ProtectHook) = .init(null);

pub fn pushProtectHook(hook: ProtectHook) ProtectScope {
    return .{ .previous = protect_hook.swap(hook, .acq_rel) };
}

fn notifyProtect(explicit: ?ProtectHook) void {
    if (explicit) |hook| {
        hook();
        return;
    }
    if (protect_hook.load(.acquire)) |hook| hook();
}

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

pub fn coerceExecutablePolicy(policy: anytype) ExecutablePolicy {
    const P = @TypeOf(policy);
    if (P == ExecutablePolicy) return policy;
    if (@typeInfo(P) == .enum_literal) return @field(ExecutablePolicy, @tagName(policy));
    return switch (policy) {
        .unverified => .unverified,
        .linux => .linux,
        .macos_non_hardened => .macos_non_hardened,
        .unsupported_hardened => .unsupported_hardened,
    };
}

fn toSysPolicy(policy: ExecutablePolicy) sys_memory.ExecutablePolicy {
    return switch (policy) {
        .unverified => .unverified,
        .linux => .linux,
        .macos_non_hardened => .macos_non_hardened,
        .unsupported_hardened => .unsupported_hardened,
    };
}

fn toSysProtection(protection: Protection) sys_memory.Protection {
    return .{
        .read = protection.read,
        .write = protection.write,
        .execute = protection.execute,
    };
}

fn appleJit() bool {
    return builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
}

pub fn validateExecutablePolicy(policy: anytype) error{UnsupportedPublicationPolicy}!ExecutablePolicy {
    const resolved = coerceExecutablePolicy(policy);
    if (comptime !has_host_sys) return error.UnsupportedPublicationPolicy;
    try sys_memory.validateExecutablePolicy(toSysPolicy(resolved));
    return resolved;
}

pub fn hostFeatureBits() u32 {
    return switch (comptime builtin.cpu.arch) {
        .x86_64 => isa.x86.spec.detectHost().bits(),
        .aarch64 => isa.aarch64.spec.detectHost().bits(),
        else => 0,
    };
}

pub fn hostVectorBytes() u32 {
    return switch (comptime builtin.cpu.arch) {
        .x86_64 => isa.x86.spec.hostProfile().vectorBytes(),
        .aarch64 => isa.aarch64.spec.hostProfile().vectorBytes(),
        else => 16,
    };
}

pub fn pageSize() usize {
    if (comptime has_host_sys) return sys_memory.pageSize();
    return std.heap.page_size_min;
}

pub fn pageAlign(byte_count: usize) ?usize {
    return binary.alignForward(usize, byte_count, pageSize());
}

pub fn mapAnonymous(byte_count: usize, protection: Protection) MapError![]align(std.heap.page_size_min) u8 {
    if (comptime has_host_sys) return sys_memory.mapAnonymous(byte_count, toSysProtection(protection));
    return error.UnsupportedPlatform;
}

pub fn mapSharedAnonymous(byte_count: usize, protection: Protection) MapError![]align(std.heap.page_size_min) u8 {
    if (comptime has_host_sys) return sys_memory.mapSharedAnonymous(byte_count, toSysProtection(protection));
    return error.UnsupportedPlatform;
}

pub fn unmap(mapping: []align(std.heap.page_size_min) u8) void {
    if (comptime has_host_sys) {
        sys_memory.unmap(mapping);
        return;
    }
    unreachable;
}

pub fn protect(mapping: []align(std.heap.page_size_min) u8, protection: Protection) ProtectError!void {
    return protectWithHook(mapping, protection, null);
}

fn protectWithHook(mapping: []align(std.heap.page_size_min) u8, protection: Protection, on_protect: ?ProtectHook) ProtectError!void {
    if (comptime has_host_sys) {
        try sys_memory.protect(mapping, toSysProtection(protection));
        notifyProtect(on_protect);
        return;
    }
    return error.UnsupportedPlatform;
}

pub const ExecutableMapping = struct {
    mapping: []align(std.heap.page_size_min) u8,
    data: []align(std.heap.page_size_min) u8,
    used: usize,
    policy: ExecutablePolicy,
    phase: Phase = .building,
    on_protect: ?ProtectHook = null,

    const Phase = enum { building, writing, callable, failed, closed };
    const Self = @This();

    pub fn init(extent: Extent, policy: anytype) PublicationError!Self {
        const resolved = try validateExecutablePolicy(policy);
        if (comptime !has_host_sys) return error.UnsupportedPlatform;
        const inner = try sys_memory.ExecutableMapping.init(.{
            .code_bytes = extent.code_bytes,
            .data_bytes = extent.data_bytes,
        }, toSysPolicy(resolved));
        return .{
            .mapping = inner.mapping,
            .data = inner.data,
            .used = inner.used,
            .policy = resolved,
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

    pub fn publish(self: *Self, pieces: []const Piece, patches: []const Patch) PublicationError!void {
        if (self.phase != .building) return error.InvalidPublication;
        if (comptime !has_host_sys) return error.UnsupportedPlatform;
        const max_inline = 64;
        var inline_pieces: [max_inline]sys_memory.ExecutablePiece = undefined;
        var inline_patches: [max_inline]sys_memory.ExecutablePatch = undefined;
        const sys_pieces: []sys_memory.ExecutablePiece = if (pieces.len <= max_inline)
            inline_pieces[0..pieces.len]
        else
            sys_memory.page_allocator.alloc(sys_memory.ExecutablePiece, pieces.len) catch return error.OutOfMemory;
        defer if (pieces.len > max_inline) sys_memory.page_allocator.free(sys_pieces);
        for (pieces, sys_pieces) |piece, *out| {
            out.* = .{ .offset = piece.offset, .bytes = piece.bytes };
        }
        const sys_patches: []sys_memory.ExecutablePatch = if (patches.len <= max_inline)
            inline_patches[0..patches.len]
        else
            sys_memory.page_allocator.alloc(sys_memory.ExecutablePatch, patches.len) catch return error.OutOfMemory;
        defer if (patches.len > max_inline) sys_memory.page_allocator.free(sys_patches);
        for (patches, sys_patches) |patch, *out| {
            out.* = .{ .offset = patch.offset, .bytes = patch.bytes, .len = patch.len };
        }
        var inner: sys_memory.ExecutableMapping = .{
            .mapping = self.mapping,
            .data = self.data,
            .used = self.used,
            .policy = toSysPolicy(self.policy),
        };
        errdefer self.phase = .failed;
        try inner.publish(sys_pieces, sys_patches);
        if (comptime !appleJit()) {
            notifyProtect(self.on_protect);
        }
        self.phase = .callable;
    }

    pub fn deinit(self: *Self) void {
        std.debug.assert(self.phase != .closed and self.phase != .writing);
        if (comptime has_host_sys) {
            var inner: sys_memory.ExecutableMapping = .{
                .mapping = self.mapping,
                .data = self.data,
                .used = self.used,
                .policy = toSysPolicy(self.policy),
            };
            inner.deinit();
        }
        self.phase = .closed;
    }
};

pub fn mapper(policy: anytype) Mapper {
    return mapperWithHook(policy, null);
}

pub fn mapperWithHook(policy: anytype, on_protect: ?ProtectHook) Mapper {
    return switch (coerceExecutablePolicy(policy)) {
        inline else => |tag| .{
            .context = if (on_protect) |hook| @ptrCast(@constCast(hook)) else null,
            .supported = table.supported,
            .architecture = table.host_architecture,
            .vtable = &struct {
                const vtable: Mapper.VTable = .{
                    .validate = validateFn,
                    .pageSize = pageSizeFn,
                    .availableFeatures = availableFeaturesFn,
                    .map = mapFn,
                    .protectReadOnly = protectReadOnlyFn,
                    .publish = publishFn,
                    .unmap = unmapFn,
                };

                fn hookOf(raw: ?*anyopaque) ?ProtectHook {
                    const ptr = raw orelse return null;
                    return @ptrCast(@alignCast(ptr));
                }

                fn validateFn(_: ?*anyopaque) error{UnsupportedPublicationPolicy}!void {
                    _ = try validateExecutablePolicy(tag);
                }

                fn pageSizeFn(_: ?*anyopaque) usize {
                    return pageSize();
                }

                fn availableFeaturesFn(_: ?*anyopaque) u32 {
                    return hostFeatureBits();
                }

                fn mapFn(_: ?*anyopaque, extent: Extent) PublicationError!Mapping {
                    const raw = try ExecutableMapping.init(extent, tag);
                    return .{
                        .code = raw.mapping,
                        .data = raw.data,
                        .used = raw.used,
                        .phase = .building,
                    };
                }

                fn protectReadOnlyFn(raw: ?*anyopaque, bytes: []align(std.heap.page_size_min) u8) PublicationError!void {
                    try protectWithHook(bytes, .{ .read = true }, hookOf(raw));
                }

                fn publishFn(raw: ?*anyopaque, mapping: *Mapping, pieces: []const Piece, patches: []const Patch) PublicationError!void {
                    if (mapping.phase != .building) return error.InvalidPublication;
                    var exec_mapping: ExecutableMapping = .{
                        .mapping = mapping.code,
                        .data = mapping.data,
                        .used = mapping.used,
                        .policy = tag,
                        .on_protect = hookOf(raw),
                    };
                    errdefer mapping.phase = .failed;
                    try exec_mapping.publish(pieces, patches);
                    mapping.phase = .callable;
                }

                fn unmapFn(_: ?*anyopaque, mapping: *Mapping) void {
                    std.debug.assert(mapping.phase != .closed);
                    var exec_mapping: ExecutableMapping = .{
                        .mapping = mapping.code,
                        .data = mapping.data,
                        .used = mapping.used,
                        .policy = tag,
                    };
                    exec_mapping.deinit();
                    mapping.phase = .closed;
                }
            }.vtable,
        },
    };
}

var unsupported_allocator_context: u8 = 0;

fn unsupportedAlloc(_: *anyopaque, _: usize, _: std.mem.Alignment, _: usize) ?[*]u8 {
    return null;
}

fn unsupportedResize(_: *anyopaque, _: []u8, _: std.mem.Alignment, _: usize, _: usize) bool {
    return false;
}

fn unsupportedRemap(_: *anyopaque, _: []u8, _: std.mem.Alignment, _: usize, _: usize) ?[*]u8 {
    return null;
}

fn unsupportedFree(_: *anyopaque, _: []u8, _: std.mem.Alignment, _: usize) void {}

const unsupported_page_allocator: std.mem.Allocator = .{
    .ptr = &unsupported_allocator_context,
    .vtable = &.{
        .alloc = unsupportedAlloc,
        .resize = unsupportedResize,
        .remap = unsupportedRemap,
        .free = unsupportedFree,
    },
};

pub const page_allocator: std.mem.Allocator = if (has_host_sys)
    sys_memory.page_allocator
else
    unsupported_page_allocator;
