const builtin = @import("builtin");

comptime {
    if (builtin.os.tag == .linux) {
        @export(&fegetround, .{ .name = "fegetround", .linkage = .weak });
        @export(&fesetround, .{ .name = "fesetround", .linkage = .weak });
        @export(&feclearexcept, .{ .name = "feclearexcept", .linkage = .weak });
        @export(&fetestexcept, .{ .name = "fetestexcept", .linkage = .weak });
        @export(&feraiseexcept, .{ .name = "feraiseexcept", .linkage = .weak });
        if (builtin.cpu.arch == .x86_64) {
            asm (
                \\.section .text.fma,"ax",@progbits
                \\.weak fma
                \\.type fma, @function
                \\fma:
                \\  .byte 0xc4, 0xe2, 0xf1, 0xa9, 0xc2
                \\  ret
                \\.size fma, .-fma
                \\.previous
            );
        } else if (builtin.cpu.arch == .aarch64) {
            asm (
                \\.section .text.fma,"ax",@progbits
                \\.weak fma
                \\.type fma, @function
                \\fma:
                \\  fmadd d0, d0, d1, d2
                \\  ret
                \\.size fma, .-fma
                \\.previous
            );
        }
    }
}

pub fn readMxcsr() u32 {
    var value: u32 = 0;
    asm volatile ("stmxcsr (%%rdi)"
        :
        : [ptr] "{rdi}" (&value),
        : .{ .memory = true });
    return value;
}

pub fn writeMxcsr(value: u32) void {
    asm volatile ("ldmxcsr (%%rdi)"
        :
        : [ptr] "{rdi}" (&value),
        : .{ .memory = true, .mxcsr = true });
}

pub fn readFpcr() u64 {
    return asm volatile ("mrs %[out], fpcr"
        : [out] "=r" (-> u64),
    );
}

pub fn writeFpcr(value: u64) void {
    asm volatile ("msr fpcr, %[in]"
        :
        : [in] "r" (value),
    );
}

fn readFpsr() u64 {
    return asm volatile ("mrs %[out], fpsr"
        : [out] "=r" (-> u64),
    );
}

fn writeFpsr(value: u64) void {
    asm volatile ("msr fpsr, %[in]"
        :
        : [in] "r" (value),
    );
}

pub fn fegetround() callconv(.c) c_int {
    return switch (comptime builtin.cpu.arch) {
        .x86_64 => @intCast((readMxcsr() >> 3) & 0xc00),
        .aarch64 => @intCast(readFpcr() & 0xc00000),
        else => 0,
    };
}

pub fn fesetround(round: c_int) callconv(.c) c_int {
    return switch (comptime builtin.cpu.arch) {
        .x86_64 => {
            if ((round & ~@as(c_int, 0xc00)) != 0) return -1;
            const bits: u32 = @intCast(round);
            writeMxcsr((readMxcsr() & ~@as(u32, 0x6000)) | (bits << 3));
            return 0;
        },
        .aarch64 => {
            if ((round & ~@as(c_int, 0xc00000)) != 0) return -1;
            const bits: u64 = @intCast(round);
            writeFpcr((readFpcr() & ~@as(u64, 0xc00000)) | bits);
            return 0;
        },
        else => 0,
    };
}

pub fn feclearexcept(excepts: c_int) callconv(.c) c_int {
    switch (comptime builtin.cpu.arch) {
        .x86_64 => {
            const bits: u32 = @as(u32, @bitCast(excepts)) & 0x3d;
            writeMxcsr(readMxcsr() & ~bits);
        },
        .aarch64 => {
            const bits: u64 = @as(u32, @bitCast(excepts)) & 0x1f;
            writeFpsr(readFpsr() & ~bits);
        },
        else => {},
    }
    return 0;
}

pub fn fetestexcept(excepts: c_int) callconv(.c) c_int {
    return switch (comptime builtin.cpu.arch) {
        .x86_64 => @intCast(readMxcsr() & @as(u32, @bitCast(excepts)) & 0x3d),
        .aarch64 => @intCast(@as(u32, @truncate(readFpsr())) & @as(u32, @bitCast(excepts)) & 0x1f),
        else => 0,
    };
}

pub fn feraiseexcept(excepts: c_int) callconv(.c) c_int {
    switch (comptime builtin.cpu.arch) {
        .x86_64 => {
            const bits: u32 = @as(u32, @bitCast(excepts)) & 0x3d;
            writeMxcsr(readMxcsr() | bits);
        },
        .aarch64 => {
            const bits: u64 = @as(u32, @bitCast(excepts)) & 0x1f;
            writeFpsr(readFpsr() | bits);
        },
        else => {},
    }
    return 0;
}

extern fn fma(x: f64, y: f64, z: f64) callconv(.c) f64;
