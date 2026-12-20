const builtin = @import("builtin");
const arm = @import("arm.zig");
const portable = @import("portable.zig");
const x86 = @import("x86.zig");
const Lowering = @import("lowering.zig").Lowering;
const loweringFor = @import("lowering.zig").loweringFor;

pub const lowering: Lowering = loweringFor(.aes, builtin.cpu, builtin.zig_backend);

pub fn Lowered(comptime with: Lowering) type {
    if (!lowering.covers(with)) {
        @compileError("this build's " ++ @tagName(lowering) ++
            " AES lowering does not cover " ++ @tagName(with));
    }
    return switch (with) {
        .portable => portable,
        .sse, .vex128, .vex256, .evex512 => x86.Aes(with),
        .arm => arm,
    };
}

pub fn aesRound(comptime D: type, state: D.Vector, round_key: D.Vector) D.Vector {
    if (@inComptime()) return portable.aesRound(D, state, round_key);
    return Lowered(lowering).aesRound(D, state, round_key);
}

pub fn aesLastRound(comptime D: type, state: D.Vector, round_key: D.Vector) D.Vector {
    if (@inComptime()) return portable.aesLastRound(D, state, round_key);
    return Lowered(lowering).aesLastRound(D, state, round_key);
}

pub fn aesRoundInv(comptime D: type, state: D.Vector, round_key: D.Vector) D.Vector {
    if (@inComptime()) return portable.aesRoundInv(D, state, round_key);
    return Lowered(lowering).aesRoundInv(D, state, round_key);
}

pub fn aesLastRoundInv(comptime D: type, state: D.Vector, round_key: D.Vector) D.Vector {
    if (@inComptime()) return portable.aesLastRoundInv(D, state, round_key);
    return Lowered(lowering).aesLastRoundInv(D, state, round_key);
}

pub fn aesInvMixColumns(comptime D: type, state: D.Vector) D.Vector {
    if (@inComptime()) return portable.aesInvMixColumns(D, state);
    return Lowered(lowering).aesInvMixColumns(D, state);
}

pub fn aesKeyGenAssist(comptime D: type, comptime rcon: u8, value: D.Vector) D.Vector {
    if (@inComptime()) return portable.aesKeyGenAssist(D, rcon, value);
    return Lowered(lowering).aesKeyGenAssist(D, rcon, value);
}
