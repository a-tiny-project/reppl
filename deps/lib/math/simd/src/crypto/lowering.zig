const std = @import("std");

pub const Family = enum {
    aes,
    clmul,

    fn x86Feature(family: Family) std.Target.x86.Feature {
        return switch (family) {
            .aes => .aes,
            .clmul => .pclmul,
        };
    }

    fn x86WideFeature(family: Family) std.Target.x86.Feature {
        return switch (family) {
            .aes => .vaes,
            .clmul => .vpclmulqdq,
        };
    }

    fn aarch64Feature(family: Family) std.Target.aarch64.Feature {
        return switch (family) {
            .aes, .clmul => .aes,
        };
    }
};

pub const Lowering = enum {
    portable,
    sse,
    vex128,
    vex256,
    evex512,
    arm,

    pub fn covers(self: Lowering, other: Lowering) bool {
        if (other == .portable or other == self) return true;
        return x86Rank(other) > 0 and x86Rank(other) < x86Rank(self);
    }

    pub fn widestBytes(self: Lowering) usize {
        const bytes: usize = switch (self) {
            .portable, .sse, .vex128, .arm => 16,
            .vex256 => 32,
            .evex512 => 64,
        };
        std.debug.assert(std.math.isPowerOfTwo(bytes));
        std.debug.assert(bytes >= 16);
        return bytes;
    }

    fn x86Rank(self: Lowering) u8 {
        return switch (self) {
            .portable, .arm => 0,
            .sse => 1,
            .vex128 => 2,
            .vex256 => 3,
            .evex512 => 4,
        };
    }

    fn assertIssuable(self: Lowering, family: Family, cpu: std.Target.Cpu) void {
        if (self == .portable) return;
        if (self == .arm) {
            std.debug.assert(cpu.arch == .aarch64);
            std.debug.assert(cpu.has(.aarch64, family.aarch64Feature()));
            return;
        }
        std.debug.assert(cpu.arch.isX86());
        std.debug.assert(cpu.has(.x86, family.x86Feature()));
        if (self.covers(.vex128)) std.debug.assert(cpu.has(.x86, .avx));
        if (self.covers(.vex256)) std.debug.assert(cpu.has(.x86, family.x86WideFeature()));
        if (self.covers(.evex512)) std.debug.assert(cpu.has(.x86, .avx512f));
    }
};

pub fn loweringFor(
    family: Family,
    cpu: std.Target.Cpu,
    backend: std.builtin.CompilerBackend,
) Lowering {
    if (backend == .stage2_c) return .portable;
    const selected: Lowering = switch (cpu.arch) {
        .x86, .x86_64 => if (!cpu.has(.x86, family.x86Feature()))
            .portable
        else if (!cpu.has(.x86, .avx))
            .sse
        else if (!cpu.has(.x86, family.x86WideFeature()))
            .vex128
        else if (cpu.has(.x86, .avx512f) and backend != .stage2_x86_64)
            .evex512
        else
            .vex256,
        .aarch64 => if (cpu.has(.aarch64, family.aarch64Feature())) .arm else .portable,
        else => .portable,
    };
    selected.assertIssuable(family, cpu);
    return selected;
}

const LoweringCase = struct {
    cpu: std.Target.Cpu,
    backend: std.builtin.CompilerBackend = .stage2_llvm,
    aes: Lowering,
    clmul: Lowering,
};

fn withX86Features(
    model: *const std.Target.Cpu.Model,
    added: []const std.Target.x86.Feature,
) std.Target.Cpu {
    var cpu = model.toCpu(.x86_64);
    for (added) |feature| cpu.features.addFeature(@backingInt(feature));
    cpu.features.populateDependencies(cpu.arch.allFeaturesList());
    return cpu;
}
