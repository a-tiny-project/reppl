const std = @import("std");
const backends = @import("backends");

const target = backends.gpu.target_service;

pub const Entries = target.StageEntries;
pub const Artifacts = target.StageBundle;
pub const Error = error{ LoweringFailed, InvalidArtifact, UnsupportedOperation };
pub const spirv_magic: u32 = target.spirv_magic;
pub const Refusal = target.StageRefusal;

pub fn compile(
    allocator: std.mem.Allocator,
    source: []const u8,
    entries: Entries,
    refusal: *Refusal,
) anyerror!Artifacts {
    return target.compileStages(allocator, source, entries, .{
        .stage_refusal = refusal,
    });
}
