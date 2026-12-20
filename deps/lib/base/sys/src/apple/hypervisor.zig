const std = @import("std");
const builtin = @import("builtin");
const capabilities = @import("../rt/capabilities.zig");
const dynamic = @import("../dynamic/root.zig");

pub const required_capabilities = capabilities.host(&.{ .dynamic_loading, .virtualization });

pub const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;

pub const framework_path = "/System/Library/Frameworks/Hypervisor.framework/Hypervisor";

pub const Vcpu = u64;

pub const Memory = packed struct(u64) {
    read: bool = false,
    write: bool = false,
    execute: bool = false,
    reserved: u61 = 0,

    pub const all: Memory = .{ .read = true, .write = true, .execute = true };
};

pub const ExitReason = enum(u32) {
    canceled = 0,
    exception = 1,
    vtimer_activated = 2,
    unknown = 3,
    _,
};

pub const Exception = extern struct {
    syndrome: u64,
    virtual_address: u64,
    physical_address: u64,
};

pub const Exit = extern struct {
    reason: ExitReason,
    exception: Exception,
};

pub const Register = enum(u32) {
    pc = 31,
    fpcr = 32,
    fpsr = 33,
    cpsr = 34,
    _,

    pub fn general(index: u5) Register {
        std.debug.assert(index <= 30);
        return @fromBackingInt(index);
    }
};

pub const SimdFp = @Vector(16, u8);

pub const SimdFpRegister = enum(u32) {
    q0 = 0,
    q1 = 1,
    q2 = 2,
    q3 = 3,
    q4 = 4,
    q5 = 5,
    q6 = 6,
    q7 = 7,
    q8 = 8,
    q9 = 9,
    q10 = 10,
    q11 = 11,
    q12 = 12,
    q13 = 13,
    q14 = 14,
    q15 = 15,
    q16 = 16,
    q17 = 17,
    q18 = 18,
    q19 = 19,
    q20 = 20,
    q21 = 21,
    q22 = 22,
    q23 = 23,
    q24 = 24,
    q25 = 25,
    q26 = 26,
    q27 = 27,
    q28 = 28,
    q29 = 29,
    q30 = 30,
    q31 = 31,

    pub fn fromIndex(index: u5) SimdFpRegister {
        return @fromBackingInt(index);
    }
};

pub const SystemRegister = enum(u16) {
    mdccint_el1 = 0x8010,
    mdscr_el1 = 0x8012,
    midr_el1 = 0xc000,
    mpidr_el1 = 0xc005,
    sctlr_el1 = 0xc080,
    cpacr_el1 = 0xc082,
    ttbr0_el1 = 0xc100,
    ttbr1_el1 = 0xc101,
    tcr_el1 = 0xc102,
    apiakeylo_el1 = 0xc108,
    apiakeyhi_el1 = 0xc109,
    apibkeylo_el1 = 0xc10a,
    apibkeyhi_el1 = 0xc10b,
    apdakeylo_el1 = 0xc110,
    apdakeyhi_el1 = 0xc111,
    apdbkeylo_el1 = 0xc112,
    apdbkeyhi_el1 = 0xc113,
    apgakeylo_el1 = 0xc118,
    apgakeyhi_el1 = 0xc119,
    spsr_el1 = 0xc200,
    elr_el1 = 0xc201,
    sp_el0 = 0xc208,
    afsr0_el1 = 0xc288,
    afsr1_el1 = 0xc289,
    esr_el1 = 0xc290,
    far_el1 = 0xc300,
    par_el1 = 0xc3a0,
    mair_el1 = 0xc510,
    amair_el1 = 0xc518,
    vbar_el1 = 0xc600,
    contextidr_el1 = 0xc681,
    tpidr_el1 = 0xc684,
    cntkctl_el1 = 0xc708,
    csselr_el1 = 0xd000,
    tpidr_el0 = 0xde82,
    tpidrro_el0 = 0xde83,
    cntp_ctl_el0 = 0xdf11,
    cntp_cval_el0 = 0xdf12,
    cntv_ctl_el0 = 0xdf19,
    cntv_cval_el0 = 0xdf1a,
    sp_el1 = 0xe208,
    _,

    pub fn fromFields(op0: u2, op1: u3, crn: u4, crm: u4, op2: u3) SystemRegister {
        const encoding = @as(u16, op0) << 14 | @as(u16, op1) << 11 | @as(u16, crn) << 7 |
            @as(u16, crm) << 3 | op2;
        return @fromBackingInt(encoding);
    }
};

pub const GicDistributorReg = enum(u16) {
    ctlr = 0x0000,
    typer = 0x0004,
    pidr2 = 0xffe8,
    _,

    pub fn igroupr(word: u5) GicDistributorReg {
        return @fromBackingInt(0x0080 + @as(u16, word) * 4);
    }

    pub fn isenabler(word: u5) GicDistributorReg {
        return @fromBackingInt(0x0100 + @as(u16, word) * 4);
    }

    pub fn icenabler(word: u5) GicDistributorReg {
        return @fromBackingInt(0x0180 + @as(u16, word) * 4);
    }

    pub fn ispendr(word: u5) GicDistributorReg {
        return @fromBackingInt(0x0200 + @as(u16, word) * 4);
    }

    pub fn icpendr(word: u5) GicDistributorReg {
        return @fromBackingInt(0x0280 + @as(u16, word) * 4);
    }

    pub fn isactiver(word: u5) GicDistributorReg {
        return @fromBackingInt(0x0300 + @as(u16, word) * 4);
    }

    pub fn icactiver(word: u5) GicDistributorReg {
        return @fromBackingInt(0x0380 + @as(u16, word) * 4);
    }

    pub fn ipriorityr(word: u8) GicDistributorReg {
        std.debug.assert(word < 255);
        return @fromBackingInt(0x0400 + @as(u16, word) * 4);
    }

    pub fn icfgr(word: u6) GicDistributorReg {
        return @fromBackingInt(0x0c00 + @as(u16, word) * 4);
    }

    pub fn irouter(intid: u16) GicDistributorReg {
        std.debug.assert(intid >= 32 and intid <= 1019);
        return @fromBackingInt(0x6100 + (intid - 32) * 8);
    }
};

pub const GicRedistributorReg = enum(u32) {
    typer = 0x0008,
    pidr2 = 0xffe8,
    igroupr0 = 0x10080,
    isenabler0 = 0x10100,
    icenabler0 = 0x10180,
    ispendr0 = 0x10200,
    icpendr0 = 0x10280,
    isactiver0 = 0x10300,
    icactiver0 = 0x10380,
    icfgr0 = 0x10c00,
    icfgr1 = 0x10c04,
    _,

    pub fn ipriorityr(word: u3) GicRedistributorReg {
        return @fromBackingInt(0x10400 + @as(u32, word) * 4);
    }
};

pub const GicIccReg = enum(u16) {
    pmr_el1 = 0xc230,
    bpr0_el1 = 0xc643,
    ap0r0_el1 = 0xc644,
    ap1r0_el1 = 0xc648,
    rpr_el1 = 0xc65b,
    bpr1_el1 = 0xc663,
    ctlr_el1 = 0xc664,
    sre_el1 = 0xc665,
    igrpen0_el1 = 0xc666,
    igrpen1_el1 = 0xc667,
    sre_el2 = 0xe64d,
    _,
};

pub const GicIchReg = enum(u16) {
    ap0r0_el2 = 0xe640,
    ap1r0_el2 = 0xe648,
    hcr_el2 = 0xe658,
    vtr_el2 = 0xe659,
    misr_el2 = 0xe65a,
    eisr_el2 = 0xe65b,
    elrsr_el2 = 0xe65d,
    vmcr_el2 = 0xe65f,
    _,

    pub fn lr(index: u4) GicIchReg {
        return @fromBackingInt(0xe660 + @as(u16, index));
    }
};

pub const GicIcvReg = enum(u16) {
    pmr_el1 = 0xc230,
    bpr0_el1 = 0xc643,
    ap0r0_el1 = 0xc644,
    ap1r0_el1 = 0xc648,
    rpr_el1 = 0xc65b,
    bpr1_el1 = 0xc663,
    ctlr_el1 = 0xc664,
    sre_el1 = 0xc665,
    igrpen0_el1 = 0xc666,
    igrpen1_el1 = 0xc667,
    _,
};

pub const GicMsiReg = enum(u16) {
    typer = 0x0008,
    set_spi_nsr = 0x0040,
    _,
};

pub const GicInterrupt = enum(u16) {
    performance_monitor = 23,
    maintenance = 25,
    el2_physical_timer = 26,
    el1_virtual_timer = 27,
    el1_physical_timer = 30,
};

pub const GicGeometry = struct {
    distributor_bytes: u64,
    distributor_alignment: u64,
    redistributor_region_bytes: u64,
    redistributor_bytes: u64,
    redistributor_alignment: u64,
    spi_base: u32,
    spi_count: u32,
};

pub const GicPlacement = struct {
    distributor: u64,
    redistributors: u64,
};

pub const VmOptions = struct {
    ipa_bits: ?u32 = null,
};

pub const VcpuHandle = struct {
    id: Vcpu,
    exit: *const Exit,
};

pub const Error = error{
    HypervisorFailure,
    Busy,
    BadArgument,
    NoResources,
    NoDevice,
    Denied,
    Fault,
    Unsupported,
    UnknownResult,
};

pub const OpenError = error{
    UnsupportedPlatform,
    FrameworkMissing,
    SymbolMissing,
};

const Result = i32;
const Object = *anyopaque;

pub fn check(result: Result) Error!void {
    return switch (@as(u32, @bitCast(result))) {
        0 => {},
        0xfae94001 => error.HypervisorFailure,
        0xfae94002 => error.Busy,
        0xfae94003 => error.BadArgument,
        0xfae94005 => error.NoResources,
        0xfae94006 => error.NoDevice,
        0xfae94007 => error.Denied,
        0xfae94008 => error.Fault,
        0xfae9400f => error.Unsupported,
        else => error.UnknownResult,
    };
}

const Functions = struct {
    vm_config_create: *const fn () callconv(.c) ?Object,
    vm_config_set_ipa_size: *const fn (Object, u32) callconv(.c) Result,
    vm_config_get_max_ipa_size: *const fn (*u32) callconv(.c) Result,
    vm_create: *const fn (?Object) callconv(.c) Result,
    vm_destroy: *const fn () callconv(.c) Result,
    vm_map: *const fn (*anyopaque, u64, usize, Memory) callconv(.c) Result,
    vm_unmap: *const fn (u64, usize) callconv(.c) Result,
    vm_get_max_vcpu_count: *const fn (*u32) callconv(.c) Result,
    vcpu_create: *const fn (*Vcpu, *?*Exit, ?Object) callconv(.c) Result,
    vcpu_destroy: *const fn (Vcpu) callconv(.c) Result,
    vcpu_run: *const fn (Vcpu) callconv(.c) Result,
    vcpus_exit: *const fn ([*]const Vcpu, u32) callconv(.c) Result,
    vcpu_get_reg: *const fn (Vcpu, Register, *u64) callconv(.c) Result,
    vcpu_set_reg: *const fn (Vcpu, Register, u64) callconv(.c) Result,
    vcpu_get_simd_fp_reg: *const fn (Vcpu, SimdFpRegister, *SimdFp) callconv(.c) Result,
    vcpu_set_simd_fp_reg: *const fn (Vcpu, SimdFpRegister, SimdFp) callconv(.c) Result,
    vcpu_get_sys_reg: *const fn (Vcpu, SystemRegister, *u64) callconv(.c) Result,
    vcpu_set_sys_reg: *const fn (Vcpu, SystemRegister, u64) callconv(.c) Result,
    vcpu_get_vtimer_mask: *const fn (Vcpu, *bool) callconv(.c) Result,
    vcpu_set_vtimer_mask: *const fn (Vcpu, bool) callconv(.c) Result,
    vcpu_get_vtimer_offset: *const fn (Vcpu, *u64) callconv(.c) Result,
    vcpu_set_vtimer_offset: *const fn (Vcpu, u64) callconv(.c) Result,
    os_release: *const fn (Object) callconv(.c) void,
};

const GicFunctions = struct {
    config_create: *const fn () callconv(.c) ?Object,
    config_set_distributor_base: *const fn (Object, u64) callconv(.c) Result,
    config_set_redistributor_base: *const fn (Object, u64) callconv(.c) Result,
    create: *const fn (Object) callconv(.c) Result,
    set_spi: *const fn (u32, bool) callconv(.c) Result,
    get_distributor_size: *const fn (*usize) callconv(.c) Result,
    get_distributor_base_alignment: *const fn (*usize) callconv(.c) Result,
    get_redistributor_region_size: *const fn (*usize) callconv(.c) Result,
    get_redistributor_size: *const fn (*usize) callconv(.c) Result,
    get_redistributor_base_alignment: *const fn (*usize) callconv(.c) Result,
    get_spi_interrupt_range: *const fn (*u32, *u32) callconv(.c) Result,
    get_intid: *const fn (GicInterrupt, *u32) callconv(.c) Result,
    get_redistributor_base: *const fn (Vcpu, *u64) callconv(.c) Result,
    get_distributor_reg: *const fn (GicDistributorReg, *u64) callconv(.c) Result,
    set_distributor_reg: *const fn (GicDistributorReg, u64) callconv(.c) Result,
    get_redistributor_reg: *const fn (Vcpu, GicRedistributorReg, *u64) callconv(.c) Result,
    set_redistributor_reg: *const fn (Vcpu, GicRedistributorReg, u64) callconv(.c) Result,
    get_icc_reg: *const fn (Vcpu, GicIccReg, *u64) callconv(.c) Result,
    set_icc_reg: *const fn (Vcpu, GicIccReg, u64) callconv(.c) Result,
    get_ich_reg: *const fn (Vcpu, GicIchReg, *u64) callconv(.c) Result,
    set_ich_reg: *const fn (Vcpu, GicIchReg, u64) callconv(.c) Result,
    get_icv_reg: *const fn (Vcpu, GicIcvReg, *u64) callconv(.c) Result,
    set_icv_reg: *const fn (Vcpu, GicIcvReg, u64) callconv(.c) Result,
    get_msi_reg: *const fn (GicMsiReg, *u64) callconv(.c) Result,
    set_msi_reg: *const fn (GicMsiReg, u64) callconv(.c) Result,
    reset: *const fn () callconv(.c) Result,
};

const function_symbols = .{
    .{ "vm_config_create", "hv_vm_config_create" },
    .{ "vm_config_set_ipa_size", "hv_vm_config_set_ipa_size" },
    .{ "vm_config_get_max_ipa_size", "hv_vm_config_get_max_ipa_size" },
    .{ "vm_create", "hv_vm_create" },
    .{ "vm_destroy", "hv_vm_destroy" },
    .{ "vm_map", "hv_vm_map" },
    .{ "vm_unmap", "hv_vm_unmap" },
    .{ "vm_get_max_vcpu_count", "hv_vm_get_max_vcpu_count" },
    .{ "vcpu_create", "hv_vcpu_create" },
    .{ "vcpu_destroy", "hv_vcpu_destroy" },
    .{ "vcpu_run", "hv_vcpu_run" },
    .{ "vcpus_exit", "hv_vcpus_exit" },
    .{ "vcpu_get_reg", "hv_vcpu_get_reg" },
    .{ "vcpu_set_reg", "hv_vcpu_set_reg" },
    .{ "vcpu_get_simd_fp_reg", "hv_vcpu_get_simd_fp_reg" },
    .{ "vcpu_set_simd_fp_reg", "hv_vcpu_set_simd_fp_reg" },
    .{ "vcpu_get_sys_reg", "hv_vcpu_get_sys_reg" },
    .{ "vcpu_set_sys_reg", "hv_vcpu_set_sys_reg" },
    .{ "vcpu_get_vtimer_mask", "hv_vcpu_get_vtimer_mask" },
    .{ "vcpu_set_vtimer_mask", "hv_vcpu_set_vtimer_mask" },
    .{ "vcpu_get_vtimer_offset", "hv_vcpu_get_vtimer_offset" },
    .{ "vcpu_set_vtimer_offset", "hv_vcpu_set_vtimer_offset" },
    .{ "os_release", "os_release" },
};

const gic_symbols = .{
    .{ "config_create", "hv_gic_config_create" },
    .{ "config_set_distributor_base", "hv_gic_config_set_distributor_base" },
    .{ "config_set_redistributor_base", "hv_gic_config_set_redistributor_base" },
    .{ "create", "hv_gic_create" },
    .{ "set_spi", "hv_gic_set_spi" },
    .{ "get_distributor_size", "hv_gic_get_distributor_size" },
    .{ "get_distributor_base_alignment", "hv_gic_get_distributor_base_alignment" },
    .{ "get_redistributor_region_size", "hv_gic_get_redistributor_region_size" },
    .{ "get_redistributor_size", "hv_gic_get_redistributor_size" },
    .{ "get_redistributor_base_alignment", "hv_gic_get_redistributor_base_alignment" },
    .{ "get_spi_interrupt_range", "hv_gic_get_spi_interrupt_range" },
    .{ "get_intid", "hv_gic_get_intid" },
    .{ "get_redistributor_base", "hv_gic_get_redistributor_base" },
    .{ "get_distributor_reg", "hv_gic_get_distributor_reg" },
    .{ "set_distributor_reg", "hv_gic_set_distributor_reg" },
    .{ "get_redistributor_reg", "hv_gic_get_redistributor_reg" },
    .{ "set_redistributor_reg", "hv_gic_set_redistributor_reg" },
    .{ "get_icc_reg", "hv_gic_get_icc_reg" },
    .{ "set_icc_reg", "hv_gic_set_icc_reg" },
    .{ "get_ich_reg", "hv_gic_get_ich_reg" },
    .{ "set_ich_reg", "hv_gic_set_ich_reg" },
    .{ "get_icv_reg", "hv_gic_get_icv_reg" },
    .{ "set_icv_reg", "hv_gic_set_icv_reg" },
    .{ "get_msi_reg", "hv_gic_get_msi_reg" },
    .{ "set_msi_reg", "hv_gic_set_msi_reg" },
    .{ "reset", "hv_gic_reset" },
};

fn resolve(comptime Table: type, comptime symbols: anytype, library: *dynamic.Library) ?Table {
    var table: Table = undefined;
    inline for (symbols) |entry| {
        const Field = @FieldType(Table, entry[0]);
        @field(table, entry[0]) = library.lookup(Field, entry[1]) orelse return null;
    }
    return table;
}

pub const Framework = struct {
    library: dynamic.Library,
    functions: Functions,
    gic_functions: ?GicFunctions,

    pub fn open() OpenError!Framework {
        if (comptime !supported) return error.UnsupportedPlatform;
        var library = dynamic.Library.open(framework_path) catch return error.FrameworkMissing;
        errdefer library.close();
        const functions = resolve(Functions, function_symbols, &library) orelse return error.SymbolMissing;
        return .{
            .library = library,
            .functions = functions,
            .gic_functions = resolve(GicFunctions, gic_symbols, &library),
        };
    }

    pub fn close(self: *Framework) void {
        self.library.close();
    }

    pub fn maxIpaBits(self: *const Framework) Error!u32 {
        var bits: u32 = 0;
        try check(self.functions.vm_config_get_max_ipa_size(&bits));
        return bits;
    }

    pub fn maxVcpus(self: *const Framework) Error!u32 {
        var count: u32 = 0;
        try check(self.functions.vm_get_max_vcpu_count(&count));
        return count;
    }

    pub fn createVm(self: *const Framework, options: VmOptions) Error!void {
        const bits = options.ipa_bits orelse return check(self.functions.vm_create(null));
        const config = self.functions.vm_config_create() orelse return error.NoResources;
        defer self.functions.os_release(config);
        try check(self.functions.vm_config_set_ipa_size(config, bits));
        try check(self.functions.vm_create(config));
    }

    pub fn destroyVm(self: *const Framework) Error!void {
        try check(self.functions.vm_destroy());
    }

    pub fn map(self: *const Framework, host: []u8, guest: u64, memory: Memory) Error!void {
        try check(self.functions.vm_map(host.ptr, guest, host.len, memory));
    }

    pub fn unmap(self: *const Framework, guest: u64, bytes: usize) Error!void {
        try check(self.functions.vm_unmap(guest, bytes));
    }

    pub fn createVcpu(self: *const Framework) Error!VcpuHandle {
        var id: Vcpu = 0;
        var exit: ?*Exit = null;
        try check(self.functions.vcpu_create(&id, &exit, null));
        return .{ .id = id, .exit = exit orelse return error.HypervisorFailure };
    }

    pub fn destroyVcpu(self: *const Framework, vcpu: Vcpu) Error!void {
        try check(self.functions.vcpu_destroy(vcpu));
    }

    pub fn run(self: *const Framework, vcpu: Vcpu) Error!void {
        try check(self.functions.vcpu_run(vcpu));
    }

    pub fn exitVcpus(self: *const Framework, vcpus: []const Vcpu) Error!void {
        try check(self.functions.vcpus_exit(vcpus.ptr, @intCast(vcpus.len)));
    }

    pub fn register(self: *const Framework, vcpu: Vcpu, which: Register) Error!u64 {
        var value: u64 = 0;
        try check(self.functions.vcpu_get_reg(vcpu, which, &value));
        return value;
    }

    pub fn setRegister(self: *const Framework, vcpu: Vcpu, which: Register, value: u64) Error!void {
        try check(self.functions.vcpu_set_reg(vcpu, which, value));
    }

    pub fn simdFpRegister(self: *const Framework, vcpu: Vcpu, which: SimdFpRegister) Error![16]u8 {
        var value: SimdFp = @splat(0);
        try check(self.functions.vcpu_get_simd_fp_reg(vcpu, which, &value));
        return value;
    }

    pub fn setSimdFpRegister(self: *const Framework, vcpu: Vcpu, which: SimdFpRegister, value: [16]u8) Error!void {
        try check(self.functions.vcpu_set_simd_fp_reg(vcpu, which, value));
    }

    pub fn systemRegister(self: *const Framework, vcpu: Vcpu, which: SystemRegister) Error!u64 {
        var value: u64 = 0;
        try check(self.functions.vcpu_get_sys_reg(vcpu, which, &value));
        return value;
    }

    pub fn setSystemRegister(self: *const Framework, vcpu: Vcpu, which: SystemRegister, value: u64) Error!void {
        try check(self.functions.vcpu_set_sys_reg(vcpu, which, value));
    }

    pub fn vtimerMask(self: *const Framework, vcpu: Vcpu) Error!bool {
        var masked = false;
        try check(self.functions.vcpu_get_vtimer_mask(vcpu, &masked));
        return masked;
    }

    pub fn setVtimerMask(self: *const Framework, vcpu: Vcpu, masked: bool) Error!void {
        try check(self.functions.vcpu_set_vtimer_mask(vcpu, masked));
    }

    pub fn vtimerOffset(self: *const Framework, vcpu: Vcpu) Error!u64 {
        var offset: u64 = 0;
        try check(self.functions.vcpu_get_vtimer_offset(vcpu, &offset));
        return offset;
    }

    pub fn setVtimerOffset(self: *const Framework, vcpu: Vcpu, offset: u64) Error!void {
        try check(self.functions.vcpu_set_vtimer_offset(vcpu, offset));
    }

    pub fn gic(self: *const Framework) ?Gic {
        return .{ .functions = self.gic_functions orelse return null, .release = self.functions.os_release };
    }
};

pub const Gic = struct {
    functions: GicFunctions,
    release: *const fn (Object) callconv(.c) void,

    pub fn geometry(self: Gic) Error!GicGeometry {
        var distributor_bytes: usize = 0;
        var distributor_alignment: usize = 0;
        var region_bytes: usize = 0;
        var redistributor_bytes: usize = 0;
        var redistributor_alignment: usize = 0;
        var spi_base: u32 = 0;
        var spi_count: u32 = 0;
        try check(self.functions.get_distributor_size(&distributor_bytes));
        try check(self.functions.get_distributor_base_alignment(&distributor_alignment));
        try check(self.functions.get_redistributor_region_size(&region_bytes));
        try check(self.functions.get_redistributor_size(&redistributor_bytes));
        try check(self.functions.get_redistributor_base_alignment(&redistributor_alignment));
        try check(self.functions.get_spi_interrupt_range(&spi_base, &spi_count));
        return .{
            .distributor_bytes = distributor_bytes,
            .distributor_alignment = distributor_alignment,
            .redistributor_region_bytes = region_bytes,
            .redistributor_bytes = redistributor_bytes,
            .redistributor_alignment = redistributor_alignment,
            .spi_base = spi_base,
            .spi_count = spi_count,
        };
    }

    pub fn create(self: Gic, placement: GicPlacement) Error!void {
        const config = self.functions.config_create() orelse return error.NoResources;
        defer self.release(config);
        try check(self.functions.config_set_distributor_base(config, placement.distributor));
        try check(self.functions.config_set_redistributor_base(config, placement.redistributors));
        try check(self.functions.create(config));
    }

    pub fn setSpi(self: Gic, interrupt_id: u32, level: bool) Error!void {
        try check(self.functions.set_spi(interrupt_id, level));
    }

    pub fn intid(self: Gic, interrupt: GicInterrupt) Error!u32 {
        var value: u32 = 0;
        try check(self.functions.get_intid(interrupt, &value));
        return value;
    }

    pub fn redistributorBase(self: Gic, vcpu: Vcpu) Error!u64 {
        var base: u64 = 0;
        try check(self.functions.get_redistributor_base(vcpu, &base));
        return base;
    }

    pub fn distributorReg(self: Gic, reg: GicDistributorReg) Error!u64 {
        var value: u64 = 0;
        try check(self.functions.get_distributor_reg(reg, &value));
        return value;
    }

    pub fn setDistributorReg(self: Gic, reg: GicDistributorReg, value: u64) Error!void {
        try check(self.functions.set_distributor_reg(reg, value));
    }

    pub fn redistributorReg(self: Gic, vcpu: Vcpu, reg: GicRedistributorReg) Error!u64 {
        var value: u64 = 0;
        try check(self.functions.get_redistributor_reg(vcpu, reg, &value));
        return value;
    }

    pub fn setRedistributorReg(self: Gic, vcpu: Vcpu, reg: GicRedistributorReg, value: u64) Error!void {
        try check(self.functions.set_redistributor_reg(vcpu, reg, value));
    }

    pub fn iccReg(self: Gic, vcpu: Vcpu, reg: GicIccReg) Error!u64 {
        var value: u64 = 0;
        try check(self.functions.get_icc_reg(vcpu, reg, &value));
        return value;
    }

    pub fn setIccReg(self: Gic, vcpu: Vcpu, reg: GicIccReg, value: u64) Error!void {
        try check(self.functions.set_icc_reg(vcpu, reg, value));
    }

    pub fn ichReg(self: Gic, vcpu: Vcpu, reg: GicIchReg) Error!u64 {
        var value: u64 = 0;
        try check(self.functions.get_ich_reg(vcpu, reg, &value));
        return value;
    }

    pub fn setIchReg(self: Gic, vcpu: Vcpu, reg: GicIchReg, value: u64) Error!void {
        try check(self.functions.set_ich_reg(vcpu, reg, value));
    }

    pub fn icvReg(self: Gic, vcpu: Vcpu, reg: GicIcvReg) Error!u64 {
        var value: u64 = 0;
        try check(self.functions.get_icv_reg(vcpu, reg, &value));
        return value;
    }

    pub fn setIcvReg(self: Gic, vcpu: Vcpu, reg: GicIcvReg, value: u64) Error!void {
        try check(self.functions.set_icv_reg(vcpu, reg, value));
    }

    pub fn msiReg(self: Gic, reg: GicMsiReg) Error!u64 {
        var value: u64 = 0;
        try check(self.functions.get_msi_reg(reg, &value));
        return value;
    }

    pub fn setMsiReg(self: Gic, reg: GicMsiReg, value: u64) Error!void {
        try check(self.functions.set_msi_reg(reg, value));
    }

    pub fn reset(self: Gic) Error!void {
        try check(self.functions.reset());
    }
};
