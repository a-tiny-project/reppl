const choir_load = @import("choir_load");
const compiler = @import("compiler.zig");
const target = @import("target.zig");

const Profile = choir_load.Profile;

pub fn Select(comptime profile: Profile) type {
    if (choir_load.reason(profile)) |why| return target.Unavailable(why);
    const cpu = @import("../cpu/root.zig");
    return switch (profile.arch) {
        .x86_64 => cpu.execution.HostX64(profile.os == .macos),
        .aarch64 => cpu.execution.On(if (profile.os == .macos) cpu.image.aarch64_v8_1_darwin else cpu.image.aarch64_v8_1_linux),
        .riscv64 => cpu.execution.On(cpu.image.riscv64_linux),
        else => unreachable,
    };
}

pub const native = struct {
    pub const Target: type = Select(Profile.current);
    pub const Compiler: type = compiler.Compiler(Target);
};
