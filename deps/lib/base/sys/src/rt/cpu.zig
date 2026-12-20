const std = @import("std");
const builtin = @import("builtin");
const capabilities = @import("capabilities.zig");

pub const required_capabilities = capabilities.pure();

pub const X86Features = packed struct(u32) {
    cmov: bool = false,
    sse: bool = false,
    sse2: bool = false,
    sse3: bool = false,
    ssse3: bool = false,
    sse4_1: bool = false,
    sse4_2: bool = false,
    popcnt: bool = false,
    avx: bool = false,
    avx2: bool = false,
    fma: bool = false,
    bmi1: bool = false,
    bmi2: bool = false,
    lzcnt: bool = false,
    avx512f: bool = false,
    avx512vl: bool = false,
    avx512bw: bool = false,
    avx512dq: bool = false,
    reserved: u14 = 0,

    pub fn bits(self: X86Features) u32 {
        return @bitCast(self);
    }

    pub fn fromBits(raw: u32) X86Features {
        return @bitCast(raw);
    }

    pub fn within(self: X86Features, available: X86Features) bool {
        return (self.bits() & ~available.bits()) == 0;
    }

    pub fn supports(self: X86Features, required: X86Features) bool {
        return required.within(self);
    }

    pub fn profile(self: X86Features) X86Profile {
        if (self.supports(X86Profile.v4.features())) return .v4;
        if (self.supports(X86Profile.v3.features())) return .v3;
        return .v2;
    }
};

pub const Aarch64Features = packed struct(u8) {
    fp: bool = false,
    simd: bool = false,
    lse: bool = false,
    reserved: u5 = 0,

    pub fn bits(self: Aarch64Features) u32 {
        return @as(u8, @bitCast(self));
    }

    pub fn fromBits(raw: u32) Aarch64Features {
        return @bitCast(@as(u8, @truncate(raw)));
    }

    pub fn within(self: Aarch64Features, available: Aarch64Features) bool {
        return (self.bits() & ~available.bits()) == 0;
    }

    pub fn supports(self: Aarch64Features, required: Aarch64Features) bool {
        return required.within(self);
    }

    pub fn profile(self: Aarch64Features) Aarch64Profile {
        _ = self;
        return .v8_1;
    }
};

pub const X86Profile = enum {
    v2,
    v3,
    v4,

    pub fn name(self: X86Profile) []const u8 {
        return switch (self) {
            .v2 => "x86_64_v2",
            .v3 => "x86_64_v3",
            .v4 => "x86_64_v4",
        };
    }

    pub fn features(self: X86Profile) X86Features {
        return switch (self) {
            .v2 => .{
                .cmov = true,
                .sse = true,
                .sse2 = true,
                .sse3 = true,
                .ssse3 = true,
                .sse4_1 = true,
                .sse4_2 = true,
                .popcnt = true,
            },
            .v3 => .{
                .cmov = true,
                .sse = true,
                .sse2 = true,
                .sse3 = true,
                .ssse3 = true,
                .sse4_1 = true,
                .sse4_2 = true,
                .popcnt = true,
                .avx = true,
                .avx2 = true,
                .fma = true,
                .bmi1 = true,
                .bmi2 = true,
                .lzcnt = true,
            },
            .v4 => .{
                .cmov = true,
                .sse = true,
                .sse2 = true,
                .sse3 = true,
                .ssse3 = true,
                .sse4_1 = true,
                .sse4_2 = true,
                .popcnt = true,
                .avx = true,
                .avx2 = true,
                .fma = true,
                .bmi1 = true,
                .bmi2 = true,
                .lzcnt = true,
                .avx512f = true,
                .avx512vl = true,
                .avx512bw = true,
                .avx512dq = true,
            },
        };
    }

    pub fn vectorBytes(self: X86Profile) u32 {
        return switch (self) {
            .v2 => 16,
            .v3 => 32,
            .v4 => 64,
        };
    }
};

pub const Aarch64Profile = enum {
    v8_1,

    pub fn name(self: Aarch64Profile) []const u8 {
        return switch (self) {
            .v8_1 => "aarch64_v8_1",
        };
    }

    pub fn features(self: Aarch64Profile) Aarch64Features {
        return switch (self) {
            .v8_1 => .{ .fp = true, .simd = true, .lse = true },
        };
    }

    pub fn vectorBytes(self: Aarch64Profile) u32 {
        return switch (self) {
            .v8_1 => 16,
        };
    }
};

pub const HostFeatures = union(enum) {
    x86_64: X86Features,
    aarch64: Aarch64Features,
    other,

    pub fn bits(self: HostFeatures) u32 {
        return switch (self) {
            .x86_64 => |f| f.bits(),
            .aarch64 => |f| f.bits(),
            .other => 0,
        };
    }

    pub fn vectorBytes(self: HostFeatures) u32 {
        return switch (self) {
            .x86_64 => |f| f.profile().vectorBytes(),
            .aarch64 => |f| f.profile().vectorBytes(),
            .other => 16,
        };
    }
};

pub const CpuidRegs = struct {
    eax: u32 = 0,
    ebx: u32 = 0,
    ecx: u32 = 0,
    edx: u32 = 0,
};

pub const xcr0_ymm_mask: u32 = 0x06;
pub const xcr0_zmm_mask: u32 = 0xe6;

pub fn decodeX86(
    max_leaf: u32,
    leaf1: CpuidRegs,
    leaf7: CpuidRegs,
    max_ext_leaf: u32,
    ext1: CpuidRegs,
    xcr0_lo: u32,
) X86Features {
    var out: X86Features = .{};
    if (max_leaf >= 1) {
        out.cmov = (leaf1.edx & (@as(u32, 1) << 15)) != 0;
        out.sse = (leaf1.edx & (@as(u32, 1) << 25)) != 0;
        out.sse2 = (leaf1.edx & (@as(u32, 1) << 26)) != 0;
        out.sse3 = (leaf1.ecx & (@as(u32, 1) << 0)) != 0;
        out.ssse3 = (leaf1.ecx & (@as(u32, 1) << 9)) != 0;
        out.sse4_1 = (leaf1.ecx & (@as(u32, 1) << 19)) != 0;
        out.sse4_2 = (leaf1.ecx & (@as(u32, 1) << 20)) != 0;
        out.popcnt = (leaf1.ecx & (@as(u32, 1) << 23)) != 0;
    }

    const osxsave = max_leaf >= 1 and (leaf1.ecx & (@as(u32, 1) << 27)) != 0;
    const os_ymm = osxsave and (xcr0_lo & xcr0_ymm_mask) == xcr0_ymm_mask;
    const os_zmm = osxsave and (xcr0_lo & xcr0_zmm_mask) == xcr0_zmm_mask;

    if (max_leaf >= 1 and os_ymm) {
        out.avx = (leaf1.ecx & (@as(u32, 1) << 28)) != 0;
        out.fma = (leaf1.ecx & (@as(u32, 1) << 12)) != 0;
    }

    if (max_leaf >= 7) {
        out.bmi1 = (leaf7.ebx & (@as(u32, 1) << 3)) != 0;
        out.bmi2 = (leaf7.ebx & (@as(u32, 1) << 8)) != 0;
        if (os_ymm) {
            out.avx2 = (leaf7.ebx & (@as(u32, 1) << 5)) != 0;
        }
        if (os_zmm) {
            out.avx512f = (leaf7.ebx & (@as(u32, 1) << 16)) != 0;
            out.avx512dq = (leaf7.ebx & (@as(u32, 1) << 17)) != 0;
            out.avx512bw = (leaf7.ebx & (@as(u32, 1) << 30)) != 0;
            out.avx512vl = (leaf7.ebx & (@as(u32, 1) << 31)) != 0;
        }
    }

    if (max_ext_leaf >= 0x8000_0001) {
        out.lzcnt = (ext1.ecx & (@as(u32, 1) << 5)) != 0;
    }

    return out;
}

pub fn decodeAarch64Hwcap(hwcap: usize) Aarch64Features {
    return .{
        .fp = (hwcap & (@as(usize, 1) << 0)) != 0,
        .simd = (hwcap & (@as(usize, 1) << 1)) != 0,
        .lse = (hwcap & (@as(usize, 1) << 8)) != 0,
    };
}

fn cpuid(leaf: u32, subleaf: u32) CpuidRegs {
    if (comptime builtin.cpu.arch != .x86_64) return .{};
    var eax: u32 = undefined;
    var ebx: u32 = undefined;
    var ecx: u32 = undefined;
    var edx: u32 = undefined;
    asm volatile ("cpuid"
        : [eax] "={eax}" (eax),
          [ebx] "={ebx}" (ebx),
          [ecx] "={ecx}" (ecx),
          [edx] "={edx}" (edx),
        : [leaf] "{eax}" (leaf),
          [subleaf] "{ecx}" (subleaf),
    );
    return .{ .eax = eax, .ebx = ebx, .ecx = ecx, .edx = edx };
}

fn xgetbv0() u32 {
    if (comptime builtin.cpu.arch != .x86_64) return 0;
    var lo: u32 = undefined;
    var hi: u32 = undefined;
    asm volatile ("xgetbv"
        : [lo] "={eax}" (lo),
          [hi] "={edx}" (hi),
        : [idx] "{ecx}" (@as(u32, 0)),
    );
    return if (hi == 0) lo else lo;
}

pub fn detectX86() X86Features {
    if (comptime builtin.cpu.arch != .x86_64) return .{};
    const leaf0 = cpuid(0, 0);
    const max_leaf = leaf0.eax;
    const leaf1 = if (max_leaf >= 1) cpuid(1, 0) else CpuidRegs{};
    const osxsave = max_leaf >= 1 and (leaf1.ecx & (@as(u32, 1) << 27)) != 0;
    const xcr0 = if (osxsave) xgetbv0() else 0;
    const leaf7 = if (max_leaf >= 7) cpuid(7, 0) else CpuidRegs{};
    const ext0 = cpuid(0x8000_0000, 0);
    const max_ext_leaf = ext0.eax;
    const ext1 = if (max_ext_leaf >= 0x8000_0001) cpuid(0x8000_0001, 0) else CpuidRegs{};
    return decodeX86(max_leaf, leaf1, leaf7, max_ext_leaf, ext1, xcr0);
}

fn darwinSysctlEnabled(name: [:0]const u8) ?bool {
    if (comptime !builtin.os.tag.isDarwin()) return null;
    var value: c_int = 0;
    var size: usize = @sizeOf(c_int);
    if (std.c.sysctlbyname(name.ptr, &value, &size, null, 0) != 0 or size != @sizeOf(c_int)) return null;
    return value != 0;
}

pub fn detectAarch64() Aarch64Features {
    if (comptime builtin.cpu.arch != .aarch64) return .{};
    if (comptime builtin.os.tag == .linux) {
        const hwcap = if (comptime builtin.link_libc)
            std.c.getauxval(std.elf.AT.HWCAP)
        else
            std.os.linux.getauxval(std.elf.AT.HWCAP);
        var features = decodeAarch64Hwcap(hwcap);
        features.fp = true;
        features.simd = true;
        return features;
    }
    if (comptime builtin.os.tag.isDarwin()) {
        const lse = darwinSysctlEnabled("hw.optional.arm.FEAT_LSE") orelse
            darwinSysctlEnabled("hw.optional.armv8_1_atomics") orelse
            true;
        return .{ .fp = true, .simd = true, .lse = lse };
    }
    return .{
        .fp = true,
        .simd = true,
        .lse = std.Target.aarch64.featureSetHas(builtin.cpu.features, .lse),
    };
}

pub fn detectHost() HostFeatures {
    return switch (comptime builtin.cpu.arch) {
        .x86_64 => .{ .x86_64 = detectX86() },
        .aarch64 => .{ .aarch64 = detectAarch64() },
        else => .other,
    };
}

pub fn hostFeatureBits() u32 {
    return detectHost().bits();
}

pub fn hostVectorBytes() u32 {
    return detectHost().vectorBytes();
}

pub fn hostX86Profile() X86Profile {
    return detectX86().profile();
}

pub fn hostAarch64Profile() Aarch64Profile {
    return detectAarch64().profile();
}
