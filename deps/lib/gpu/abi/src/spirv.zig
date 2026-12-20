const Refusal = @import("refusal.zig").Refusal;
const Facts = @import("numeric.zig").FloatControlFacts;

const modes = .{
    .{ 4459, 4464, "denorm_preserve", "DenormPreserve" },
    .{ 4461, 4466, "signed_zero_inf_nan_preserve", "SignedZeroInfNanPreserve" },
    .{ 4462, 4467, "rounding_rte", "RoundingModeRTE" },
};

pub fn requireFloatControls(
    words: []const u32,
    facts: Facts,
    refusal: ?*Refusal,
) error{ InvalidArtifact, CapabilityMismatch }!void {
    if (words.len < 5 or words[0] != 0x07230203) return error.InvalidArtifact;
    var capabilities: u8 = 0;
    var cursor: usize = 5;
    while (cursor < words.len) {
        const count = words[cursor] >> 16;
        const opcode: u16 = @truncate(words[cursor]);
        if (count == 0 or count > words.len - cursor) return error.InvalidArtifact;
        inline for (modes, 0..) |mode, index| {
            if (opcode == 17 and count == 2 and words[cursor + 1] == mode[1]) {
                capabilities |= @as(u8, 1) << index;
            }
            if (opcode == 16 and count >= 3 and words[cursor + 2] == mode[0]) {
                if (count != 4) return error.InvalidArtifact;
                const widths = @field(facts, mode[2]);
                const supported = switch (words[cursor + 3]) {
                    16 => widths.f16,
                    32 => widths.f32,
                    64 => widths.f64,
                    else => return error.InvalidArtifact,
                };
                const subject = switch (words[cursor + 3]) {
                    16 => mode[3] ++ ".f16",
                    32 => mode[3] ++ ".f32",
                    64 => mode[3] ++ ".f64",
                    else => unreachable,
                };
                if (!supported) {
                    if (refusal) |slot| slot.* = .init(.float_control, "OpExecutionMode", .{
                        .name = .init(subject),
                    }, .plain);
                    return error.CapabilityMismatch;
                }
            }
        }
        cursor += count;
    }
    inline for (modes, 0..) |mode, index| {
        const widths = @field(facts, mode[2]);
        if (capabilities & (@as(u8, 1) << index) != 0 and
            !widths.f16 and !widths.f32 and !widths.f64)
        {
            if (refusal) |slot| slot.* = .init(.float_control, "OpCapability", .{
                .name = .init(mode[3]),
            }, .plain);
            return error.CapabilityMismatch;
        }
    }
}
