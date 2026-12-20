const std = @import("std");
const choir = @import("choir");
const choir_load = @import("choir_load");
const accy_root = @import("../../root.zig");
const executable = @import("../root.zig");
const composition = @import("root.zig");

const Allocator = std.mem.Allocator;
const Artifact = choir_load.artifact.Artifact;
const View = choir.composition.View;

pub const CpuObjectMetadata = struct {
    allocator: Allocator,
    fingerprint: u64,
    artifact_fingerprint: u64,
    artifacts: []Artifact,
    input_boundaries: []View,
    output_boundaries: []View,

    pub fn init(
        allocator: Allocator,
        fragment: *const executable.CompiledFragment,
    ) !CpuObjectMetadata {
        const plan = fragment.artifactPlan();
        if (plan.kernels.items.len == 0) return error.InvalidArtifact;
        const artifacts = try allocator.alloc(Artifact, plan.kernels.items.len);
        var artifact_count: usize = 0;
        errdefer {
            var index = artifact_count;
            while (index != 0) {
                index -= 1;
                artifacts[index].deinit();
            }
            allocator.free(artifacts);
        }

        for (plan.kernels.items, 0..) |kernel, index| {
            if (kernel.artifact.backend != .cpu or kernel.artifact.format != .cpu_object) {
                return error.InvalidArtifact;
            }
            const object = switch (kernel.artifact.payload) {
                .bytes => |bytes| bytes,
                else => return error.InvalidArtifact,
            };
            var artifact = try choir_load.artifact.objectFileArtifact(
                allocator,
                .{
                    .architecture = .x86_64,
                    .triple = "x86_64-unknown-linux-gnu",
                    .cpu = "x86-64",
                },
                .{
                    .name = "sysv",
                    .calling_convention = "c",
                    .object_format = "elf",
                    .pointer_width_bits = 64,
                    .endianness = .little,
                },
                kernel.artifact.entry_name,
                object,
                &.{},
            );
            errdefer artifact.deinit();
            try artifact.options.add(
                .{ .key = "accy.kernel_id", .value = .{ .unsigned = kernel.kernel_id } },
            );
            try artifact.options.add(
                .{ .key = "accy.work_item_id", .value = .{ .unsigned = kernel.work_item_id } },
            );
            try artifact.options.add(.{ .key = "accy.argument_count", .value = .{
                .unsigned = kernel.artifact.argument_count,
            } });
            try artifact.options.add(.{ .key = "accy.scalar_argument_count", .value = .{
                .unsigned = kernel.artifact.scalar_argument_count,
            } });
            try artifact.verification.replace(
                artifact.allocator,
                .{ .state = .passed, .stage = "accy.cpu_object" },
            );
            artifacts[index] = artifact;
            artifact_count += 1;
        }

        const input_boundaries = try retainBoundaries(allocator, plan, plan.input_slot_ids);
        errdefer deinitBoundaries(allocator, input_boundaries);
        const output_boundaries = try retainBoundaries(allocator, plan, plan.output_slot_ids);
        errdefer deinitBoundaries(allocator, output_boundaries);

        return .{
            .allocator = allocator,
            .fingerprint = fragment.fingerprint(),
            .artifact_fingerprint = fragment.artifactFingerprint(),
            .artifacts = artifacts,
            .input_boundaries = input_boundaries,
            .output_boundaries = output_boundaries,
        };
    }

    pub fn entrySymbol(self: *const CpuObjectMetadata) ?[]const u8 {
        for (self.artifacts) |artifact| {
            if (artifact.linkage.provided_symbols.items.len != 0) {
                return artifact.linkage.provided_symbols.items[0].name;
            }
        }
        return null;
    }

    pub fn deinit(self: *CpuObjectMetadata) void {
        var artifact_index = self.artifacts.len;
        while (artifact_index != 0) {
            artifact_index -= 1;
            self.artifacts[artifact_index].deinit();
        }
        deinitBoundaries(self.allocator, self.output_boundaries);
        deinitBoundaries(self.allocator, self.input_boundaries);
        self.allocator.free(self.artifacts);
        self.* = undefined;
    }
};

fn retainBoundaries(
    allocator: Allocator,
    plan: *const accy_root.artifact.BackendArtifactPlan,
    slot_ids: []const usize,
) ![]View {
    const boundaries = try allocator.alloc(View, slot_ids.len);
    var initialized: usize = 0;
    errdefer {
        for (boundaries[0..initialized]) |boundary| freeDimensions(allocator, boundary);
        allocator.free(boundaries);
    }
    for (slot_ids, 0..) |slot_id, index| {
        const slot = plan.slotById(slot_id) orelse return error.InvalidArtifact;
        const byte_size = slot.byte_size orelse return error.UnsupportedOperation;
        var dimensions: [choir.composition.source.boundary.max_rank]u64 = undefined;
        const view = composition.view(slot.dtype, slot.dims, &dimensions) orelse
            return error.UnsupportedOperation;
        if (view.byte_size != byte_size) return error.InvalidArtifact;
        boundaries[index] = .{
            .dtype = view.dtype,
            .dimensions = if (view.dimensions.len == 0) &.{} else try allocator.dupe(u64, view.dimensions),
            .byte_size = view.byte_size,
        };
        initialized += 1;
    }
    return boundaries;
}

fn freeDimensions(allocator: Allocator, boundary: View) void {
    if (boundary.dimensions.len != 0) allocator.free(boundary.dimensions);
}

fn deinitBoundaries(allocator: Allocator, boundaries: []View) void {
    for (boundaries) |boundary| freeDimensions(allocator, boundary);
    allocator.free(boundaries);
}
