const std = @import("std");
const body = @import("body.zig");
const dtype = @import("dtype.zig");
const errors = @import("errors.zig");
const format_mod = @import("format.zig");
const interface_mod = @import("interface.zig");
const target_mod = @import("target.zig");

const Allocator = std.mem.Allocator;
const ArtifactFormat = format_mod.ArtifactFormat;
const BackendKind = target_mod.BackendKind;
const DType = dtype.DType;
const DTypeSet = dtype.DTypeSet;
const Error = errors.Error;
const Interface = interface_mod.Interface;

pub const CompilePayload = union(enum) {
    none,
    bytes: []const u8,
    words_u32: []const u32,
    text: []const u8,

    pub fn isEmpty(self: CompilePayload) bool {
        return switch (self) {
            .none => true,
            .bytes => |bytes| bytes.len == 0,
            .words_u32 => |words| words.len == 0,
            .text => |text| text.len == 0,
        };
    }

    pub fn byteCount(self: CompilePayload) Error!usize {
        return switch (self) {
            .none => 0,
            .bytes => |bytes| bytes.len,
            .words_u32 => |words| std.math.mul(usize, words.len, @sizeOf(u32)) catch
                return error.CapabilityMismatch,
            .text => |text| text.len,
        };
    }

    pub fn dupe(self: CompilePayload, allocator: Allocator) Error!CompilePayload {
        return switch (self) {
            .none => .none,
            .bytes => |bytes| .{ .bytes = allocator.dupe(u8, bytes) catch return error.OutOfMemory },
            .words_u32 => |words| .{ .words_u32 = allocator.dupe(u32, words) catch return error.OutOfMemory },
            .text => |text| .{ .text = allocator.dupe(u8, text) catch return error.OutOfMemory },
        };
    }

    pub fn deinit(self: CompilePayload, allocator: Allocator) void {
        switch (self) {
            .none => {},
            .bytes => |bytes| allocator.free(@constCast(bytes)),
            .words_u32 => |words| allocator.free(@constCast(words)),
            .text => |text| allocator.free(@constCast(text)),
        }
    }
};

pub const ParameterBindingKind = enum(u8) {
    buffer = 0,
    scalar = 1,
};

pub const ParameterBinding = struct {
    index: u32,
    kind: ParameterBindingKind,
    dtype: ?DType = null,
    read_only: bool = false,
};

pub const ArtifactManifest = struct {
    backend: BackendKind,
    format: ArtifactFormat,
    entry_name: []const u8,
    diagnostic_id: ?[]const u8 = null,
    argument_count: u32 = 0,
    scalar_argument_count: u32 = 0,
    required_dtypes: DTypeSet = .{},
    interface: Interface = .{},
    parameters: []const ParameterBinding = &.{},
    payload: CompilePayload = .none,
    compilation: ?body.CompilationResources = null,
    emission: ?body.EmissionResources = null,

    pub fn bufferArgumentCount(self: ArtifactManifest) Error!u32 {
        if (self.scalar_argument_count > self.argument_count) return error.InvalidArtifact;
        return self.argument_count - self.scalar_argument_count;
    }

    pub fn payloadByteCount(self: ArtifactManifest) Error!usize {
        return self.payload.byteCount();
    }

    pub fn validate(self: ArtifactManifest) Error!void {
        if (self.entry_name.len == 0) return error.InvalidArtifact;
        if (self.scalar_argument_count > self.argument_count) return error.InvalidArtifact;
        if (!self.interface.push_constants.valid()) return error.InvalidArtifact;
        for (self.parameters) |parameter| {
            if (parameter.index >= self.argument_count) return error.InvalidArtifact;
        }
        if (self.payload.isEmpty()) return error.InvalidArtifact;
        switch (self.format) {
            .cuda_ptx, .metal_msl, .webgpu_wgsl => switch (self.payload) {
                .text, .bytes => {},
                .words_u32, .none => return error.UnsupportedArtifactFormat,
            },
            .vulkan_spirv => switch (self.payload) {
                .words_u32 => {},
                .bytes, .text, .none => return error.UnsupportedArtifactFormat,
            },
            .cuda_cubin, .metal_metallib, .metal_agx, .cpu_machine_code, .cpu_object, .webassembly_module => switch (self.payload) {
                .bytes => {},
                .words_u32, .text, .none => return error.UnsupportedArtifactFormat,
            },
            .external => return error.UnsupportedArtifactFormat,
        }
    }

    pub fn dupe(self: ArtifactManifest, allocator: Allocator) Error!ArtifactManifest {
        const entry_name = allocator.dupe(u8, self.entry_name) catch return error.OutOfMemory;
        errdefer allocator.free(entry_name);
        const diagnostic_id: ?[]const u8 = if (self.diagnostic_id) |id|
            allocator.dupe(u8, id) catch return error.OutOfMemory
        else
            null;
        errdefer if (diagnostic_id) |id| allocator.free(@constCast(id));
        const parameters: []const ParameterBinding = if (self.parameters.len != 0)
            allocator.dupe(ParameterBinding, self.parameters) catch return error.OutOfMemory
        else
            &.{};
        errdefer if (parameters.len != 0) allocator.free(@constCast(parameters));
        const payload = try self.payload.dupe(allocator);
        return .{
            .backend = self.backend,
            .format = self.format,
            .entry_name = entry_name,
            .diagnostic_id = diagnostic_id,
            .argument_count = self.argument_count,
            .scalar_argument_count = self.scalar_argument_count,
            .required_dtypes = self.required_dtypes,
            .interface = self.interface,
            .parameters = parameters,
            .payload = payload,
            .compilation = self.compilation,
            .emission = self.emission,
        };
    }

    pub fn deinit(self: *ArtifactManifest, allocator: Allocator) void {
        self.payload.deinit(allocator);
        if (self.parameters.len != 0) allocator.free(@constCast(self.parameters));
        if (self.diagnostic_id) |id| allocator.free(@constCast(id));
        if (self.entry_name.len != 0) allocator.free(@constCast(self.entry_name));
        self.* = undefined;
    }
};
