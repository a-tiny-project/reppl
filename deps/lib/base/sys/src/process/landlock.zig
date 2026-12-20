const std = @import("std");
const builtin = @import("builtin");

const linux = std.os.linux;

pub const supported = builtin.os.tag == .linux;

pub const fs = struct {
    pub const execute: u64 = 1 << 0;
    pub const write_file: u64 = 1 << 1;
    pub const read_file: u64 = 1 << 2;
    pub const read_dir: u64 = 1 << 3;
    pub const remove_dir: u64 = 1 << 4;
    pub const remove_file: u64 = 1 << 5;
    pub const make_char: u64 = 1 << 6;
    pub const make_dir: u64 = 1 << 7;
    pub const make_reg: u64 = 1 << 8;
    pub const make_sock: u64 = 1 << 9;
    pub const make_fifo: u64 = 1 << 10;
    pub const make_block: u64 = 1 << 11;
    pub const make_sym: u64 = 1 << 12;
    pub const refer: u64 = 1 << 13;
    pub const truncate: u64 = 1 << 14;
    pub const ioctl_dev: u64 = 1 << 15;
    pub const connect_unix: u64 = 1 << 16;

    pub const on_files: u64 = execute | write_file | read_file | truncate | ioctl_dev | connect_unix;
    pub const read: u64 = read_file | read_dir;
    pub const run: u64 = execute | read;
    pub const write: u64 = read | write_file | remove_dir | remove_file | make_dir | make_reg | make_sock | make_fifo | make_sym | refer | truncate;
};

pub const net = struct {
    pub const bind_tcp: u64 = 1 << 0;
    pub const connect_tcp: u64 = 1 << 1;
};

pub const scope = struct {
    pub const abstract_unix: u64 = 1 << 0;
    pub const signal: u64 = 1 << 1;
};

pub const Kernel = struct {
    abi: u32 = 0,
    fs: u64 = 0,
    net: u64 = 0,
    scoped: u64 = 0,
};

pub const Rule = struct {
    path: [*:0]const u8,
    fs: u64,
};

pub const Plan = struct {
    fs: u64 = 0,
    net: u64 = 0,
    scoped: u64 = 0,
    rules: []const Rule = &.{},
};

pub const RestrictError = error{
    LandlockUnsupported,
    LandlockRulesetFailed,
    LandlockPathMissing,
    LandlockRuleFailed,
    NoNewPrivilegesFailed,
    LandlockRestrictFailed,
};

const Attr = extern struct {
    fs: u64,
    net: u64,
    scoped: u64,
};

const create_version: usize = 1 << 0;
const rule_path_beneath: usize = 1;

fn create(attr: ?*const Attr, size: usize, flags: usize) isize {
    return @bitCast(linux.syscall3(.landlock_create_ruleset, @intFromPtr(attr), size, flags));
}

fn accepts(attr: Attr) bool {
    const made = create(&attr, @sizeOf(Attr), 0);
    if (made < 0) return false;
    _ = linux.close(@intCast(made));
    return true;
}

pub fn probe() Kernel {
    if (comptime !supported) return .{};
    const version = create(null, 0, create_version);
    if (version <= 0) return .{};
    var kernel: Kernel = .{ .abi = @intCast(version) };
    for (0..64) |bit| {
        const one = @as(u64, 1) << @intCast(bit);
        if (accepts(.{ .fs = one, .net = 0, .scoped = 0 })) kernel.fs |= one;
        if (accepts(.{ .fs = 0, .net = one, .scoped = 0 })) kernel.net |= one;
        if (accepts(.{ .fs = 0, .net = 0, .scoped = one })) kernel.scoped |= one;
    }
    return kernel;
}

pub fn ruleAccess(wanted: u64, directory: bool, handled: u64) u64 {
    return wanted & handled & (if (directory) ~@as(u64, 0) else fs.on_files);
}

pub fn restrict(plan: *const Plan) RestrictError!void {
    if (comptime !supported) return error.LandlockUnsupported;
    const attr: Attr = .{ .fs = plan.fs, .net = plan.net, .scoped = plan.scoped };
    const made = create(&attr, @sizeOf(Attr), 0);
    if (made < 0) return error.LandlockRulesetFailed;
    const ruleset: linux.fd_t = @intCast(made);
    defer _ = linux.close(ruleset);
    for (plan.rules) |rule| {
        const opened: isize = @bitCast(linux.open(rule.path, .{ .PATH = true, .CLOEXEC = true }, 0));
        if (opened < 0) return error.LandlockPathMissing;
        const parent: linux.fd_t = @intCast(opened);
        defer _ = linux.close(parent);
        var beneath: [12]u8 = undefined;
        std.mem.writeInt(u64, beneath[0..8], rule.fs & plan.fs, builtin.cpu.arch.endian());
        std.mem.writeInt(i32, beneath[8..12], parent, builtin.cpu.arch.endian());
        const added = linux.syscall4(.landlock_add_rule, @intCast(ruleset), rule_path_beneath, @intFromPtr(&beneath), 0);
        if (linux.errno(added) != .SUCCESS) return error.LandlockRuleFailed;
    }
    if (linux.errno(linux.prctl(@backingInt(linux.PR.SET_NO_NEW_PRIVS), 1, 0, 0, 0)) != .SUCCESS) {
        return error.NoNewPrivilegesFailed;
    }
    const restricted = linux.syscall2(.landlock_restrict_self, @intCast(ruleset), 0);
    if (linux.errno(restricted) != .SUCCESS) return error.LandlockRestrictFailed;
}
