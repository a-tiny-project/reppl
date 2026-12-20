const std = @import("std");
const generated = @import("__tiny_compiled_inputs_v1");

pub const refusal: ?[]const u8 = if (generated.qualified) null else generated.refusal;

pub const unrecorded: bool = if (refusal) |reason|
    std.mem.eql(u8, reason, "UnrecordedCompilerBuild")
else
    false;

pub fn manifest() error{UnrecordedCompilerBuild}![]const u8 {
    if (!generated.qualified) return error.UnrecordedCompilerBuild;
    return generated.bytes;
}
