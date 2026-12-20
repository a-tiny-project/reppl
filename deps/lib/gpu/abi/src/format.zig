const std = @import("std");

pub const ArtifactFormat = enum(u8) {
    cuda_ptx = 0,
    cuda_cubin = 1,
    vulkan_spirv = 2,
    metal_msl = 3,
    metal_metallib = 4,
    external = 5,
    webgpu_wgsl = 6,
    cpu_machine_code = 7,
    cpu_object = 8,
    webassembly_module = 9,
    metal_agx = 10,

    pub fn isCuda(format: ArtifactFormat) bool {
        return switch (format) {
            .cuda_ptx, .cuda_cubin => true,
            else => false,
        };
    }

    pub fn isNativeCpu(format: ArtifactFormat) bool {
        return switch (format) {
            .cpu_machine_code, .cpu_object => true,
            else => false,
        };
    }

    pub fn usesHostLoopLaunch(format: ArtifactFormat) bool {
        return switch (format) {
            .cpu_machine_code, .cpu_object, .webassembly_module => true,
            else => false,
        };
    }
};

pub const ArtifactFormatSet = struct {
    bits: u64 = 0,

    pub fn init(values: []const ArtifactFormat) ArtifactFormatSet {
        var set: ArtifactFormatSet = .{};
        for (values) |value| set.insert(value);
        return set;
    }

    pub fn insert(self: *ArtifactFormatSet, value: ArtifactFormat) void {
        self.bits |= bitForArtifactFormat(value);
    }

    pub fn contains(self: ArtifactFormatSet, value: ArtifactFormat) bool {
        return (self.bits & bitForArtifactFormat(value)) != 0;
    }
};

fn bitForArtifactFormat(value: ArtifactFormat) u64 {
    const shift: u6 = @intCast(@backingInt(value));
    return @as(u64, 1) << shift;
}

comptime {
    for (@typeInfo(ArtifactFormat).@"enum".field_values) |value| std.debug.assert(value < 64);
}
