const std = @import("std");
const choir = @import("choir");
const coremath = @import("coremath");
const gpu_abi = @import("gpu_abi");
const binding = @import("accy").executable.binding;

const ArithmeticPolicy = choir.ir.interfaces.effects.ArithmeticPolicy;

pub const magic = "RPACCP01";
pub const scalar_contract_version: u8 = 1;
pub const reduction_contract_version: u8 = 1;
pub const arithmetic_offset = 25;
pub const commit_offset = arithmetic_offset + ArithmeticPolicy.canonical_len;
pub const canonical_len = commit_offset + coremath.commit.len;
pub const Canonical = [canonical_len]u8;

pub fn capture(options: anytype, tier: gpu_abi.MathTier, arithmetic: ArithmeticPolicy, partials: u64, draw_words: u64, workspace: binding.BindingMode) Canonical {
    var bytes: Canonical = @splat(0);
    @memcpy(bytes[0..8], magic);
    std.mem.writeInt(u16, bytes[8..10], canonical_len, .little);
    bytes[10] = scalar_contract_version;
    bytes[11] = reduction_contract_version;
    bytes[12] = if (@hasField(@TypeOf(options), "precision") and options.precision == .f32)
        @bitSizeOf(f32)
    else
        @bitSizeOf(f64);
    bytes[13] = @bitSizeOf(i64);
    bytes[14] = @intCast(draw_words);
    bytes[15] = switch (workspace) {
        .copied => 0,
        .borrowed => 1,
    };
    bytes[16] = 0;
    bytes[17] = @intFromBool(options.hoist);
    bytes[18] = switch (options.categorical) {
        .binary => 0,
        .guide => 1,
    };
    bytes[19] = switch (options.discharge) {
        .none => 0,
        .term => 1,
        .fold => 2,
    };
    bytes[20] = switch (options.weights) {
        .wide => 0,
        .linear => 1,
    };
    bytes[21] = @intFromBool(options.reuse);
    bytes[22] = switch (tier) {
        .exact => 0,
        .tf32_tensor => 1,
    };
    bytes[23] = @intCast(partials);
    bytes[24] = ArithmeticPolicy.canonical_len;
    const policy = arithmetic.canonicalBytes();
    @memcpy(bytes[arithmetic_offset..commit_offset], &policy);
    @memcpy(bytes[commit_offset..], coremath.commit);
    return bytes;
}
