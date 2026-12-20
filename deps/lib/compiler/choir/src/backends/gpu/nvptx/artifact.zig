const std = @import("std");
const gpu_abi = @import("gpu_abi");
const ir = @import("core");
const ptx = @import("ptx.zig");
const cubin = @import("cubin.zig");

pub const CudaEmitOptions = struct {
    format: gpu_abi.ArtifactFormat = gpu_abi.defaultCudaArtifactFormat(gpu_abi.default_cuda_sm),
    sm_version: u8 = gpu_abi.default_cuda_sm,
};

pub fn emitCudaArtifact(
    result_allocator: std.mem.Allocator,
    working_allocator: std.mem.Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    options: CudaEmitOptions,
    refusal: ?*gpu_abi.Refusal,
    cause: ?*?@import("passes").PassCause,
    facts: ?*?gpu_abi.body.EmissionResources,
) gpu_abi.Error![]u8 {
    return switch (options.format) {
        .cuda_ptx => ptx.emitPtxRecording(
            result_allocator,
            working_allocator,
            entry_name,
            module,
            refusal,
            cause,
            facts,
        ),
        .cuda_cubin => cubin.emitCubinRecording(
            result_allocator,
            working_allocator,
            entry_name,
            module,
            .{ .sm_version = options.sm_version },
            refusal,
            cause,
            facts,
        ),
        else => gpu_abi.Refusal.refuse(
            refusal,
            gpu_abi.Refusal.init(.feature, "cuda_artifact", .{ .name = .init(@tagName(options.format)) }, .plain),
        ),
    };
}
