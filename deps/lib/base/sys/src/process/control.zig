const std = @import("std");
const builtin = @import("builtin");
const capabilities = @import("../rt/capabilities.zig");
const fd = @import("../fs/fd.zig");
const landlock = @import("landlock.zig");
const namespace = @import("namespace.zig");
const sys_cgroup = @import("../fs/cgroup.zig");
const sys_inspect = @import("inspect/root.zig");
const sys_memory = @import("../mem/memory.zig");
const sys_thread = @import("../sync/thread.zig");
const time = @import("../time/time.zig");

const linux = std.os.linux;
const posix = std.posix;
const system = posix.system;
const native_os = builtin.os.tag;
const group_census_capacity: usize = 256;
const is_darwin = switch (native_os) {
    .driverkit, .ios, .maccatalyst, .macos, .tvos, .visionos, .watchos => true,
    else => false,
};

pub const required_capabilities = capabilities.host(
    &.{ .process, .environment, .threads },
);

pub const Child = std.process.Child;
pub const Init = std.process.Init;
pub const MinimalInit = std.process.Init.Minimal;
pub const Args = std.process.Args;
pub const Environ = std.process.Environ;
pub const SpawnOptions = std.process.SpawnOptions;
pub const SpawnError = std.process.SpawnError || error{InvalidArgument};
pub const Termination = Child.Term;
pub const WaitError = Child.WaitError;
pub const RunOptions = std.process.RunOptions;
pub const RunResult = std.process.RunResult;
pub const RunError = std.process.RunError || error{InvalidArgument};
pub const ExecutablePathAllocError = std.process.ExecutablePathAllocError;
pub const ProcessId = linux.pid_t;
pub const ThreadId = linux.pid_t;
pub const UserId = linux.uid_t;
pub const GroupId = linux.gid_t;

pub const AuxiliaryKey = enum {
    hardware_capabilities,
    hardware_capabilities_2,
    clock_ticks,
};

pub const AuxiliaryValueError = error{UnsupportedPlatform};
pub const SystemControlError = error{
    UnsupportedPlatform,
    NotFound,
    PermissionDenied,
    BufferTooSmall,
    QueryFailed,
};
pub const KernelReleaseError = error{ UnsupportedPlatform, BufferTooSmall };

pub const ResourceUsageSource = enum {
    getrusage_self,
    getrusage_children,
    wait4_rusage,
};

pub const ResourceUsage = struct {
    source: ?ResourceUsageSource = null,
    maxrss_kib: ?i64 = null,
    user_s: ?f64 = null,
    system_s: ?f64 = null,
    user_us: ?u64 = null,
    system_us: ?u64 = null,
    minor_page_faults: ?u64 = null,
    major_page_faults: ?u64 = null,
    block_inputs: ?u64 = null,
    block_outputs: ?u64 = null,
    voluntary_context_switches: ?u64 = null,
    involuntary_context_switches: ?u64 = null,
};

pub const WaitNoHangOutcome = struct {
    term: Termination,
    usage: ResourceUsage,
};

pub const WaitAnyNoHangOutcome = struct {
    pid: ProcessId,
    outcome: WaitNoHangOutcome,
};

pub const ChildSignal = enum {
    terminate,
    kill,
    pause_child,
    resume_child,
};

pub const ChildSignalPolicy = enum {
    unsupported,
    linux_syscall,
    posix_host,
};

pub const ProcessIdentityPolicy = enum {
    unsupported,
    linux_syscall,
    posix_host,
};

pub const ChildPeekPolicy = enum {
    unsupported,
    linux_waitid,
    darwin_waitid,
};

pub const ChildSignalError = error{
    UnsupportedPlatform,
    ProcessNotFound,
    PermissionDenied,
    InvalidSignal,
    SignalFailed,
};

pub const ProcessIdentityError = error{
    UnsupportedPlatform,
};

pub const ProcessGroupError = error{
    UnsupportedPlatform,
    ProcessNotFound,
    PermissionDenied,
};

pub const SubreaperError = error{
    UnsupportedPlatform,
    SubreaperFailed,
};

pub const ForkError = error{
    UnsupportedPlatform,
    SystemResources,
    ForkFailed,
};

pub const ForkResult = union(enum) {
    child,
    parent: ProcessId,
};

pub const ExecDescriptorError = error{
    UnsupportedPlatform,
    InvalidDescriptor,
    AccessDenied,
    InvalidExecutable,
    ExecFailed,
};
pub const AddressRandomizationError = error{
    UnsupportedPlatform,
    PermissionDenied,
    PersonaFailed,
};
pub const ExecUnderStackError = error{
    UnsupportedPlatform,
    InvalidLimit,
    PermissionDenied,
    PersonaFailed,
    AccessDenied,
    InvalidExecutable,
    ExecFailed,
};

pub const WaitDirectError = error{
    UnsupportedPlatform,
    ChildAlreadyReaped,
    ChildWaitFailed,
};

pub const DetachPolicy = enum {
    unsupported,
    linux_cloexec_process_group,
    darwin_cloexec_process_group,
};

pub const DetachOptions = struct {
    argv: []const []const u8,
    cwd: Child.Cwd = .inherit,
    environ_map: ?*const Environ.Map = null,
};

pub const DetachError = SpawnError || error{
    UnsupportedPlatform,
    DescriptorIsolationFailed,
};
pub const DescriptorIsolationError = error{
    UnsupportedPlatform,
    DescriptorIsolationFailed,
};
pub const ReapHandoffError = sys_thread.SpawnError || error{
    MissingChildId,
};

pub fn spawn(io: anytype, options: SpawnOptions) SpawnError!Child {
    try refuseNulInRequest(options);
    if (options.stdin == .ignore or options.stdout == .ignore or options.stderr == .ignore)
        try keepNullCloseOnExec(io);
    return std.process.spawn(io, options);
}

pub const SpawnIntoError = SpawnError || error{
    CgroupJoinRefused,
};

pub const SpawnWithinError = SpawnError || error{
    StartTimedOut,
    ConfinementSessionFailed,
    ConfinementNetworkFailed,
    ConfinementLandlockFailed,
};

pub const Confinement = struct {
    landlock: ?*const landlock.Plan = null,
    networkless: bool = false,
};

pub const start_reap_ns: i128 = 100 * std.time.ns_per_ms;

pub fn spawnInto(
    io: std.Io,
    allocator: std.mem.Allocator,
    options: SpawnOptions,
    group: posix.fd_t,
    deadline_ns: i128,
) SpawnIntoError!Child {
    return spawnIntoPlaced(io, allocator, options, group, deadline_ns, null);
}

pub fn refusal(number: usize) u16 {
    std.debug.assert(number >= 424 and number <= 428);
    if (comptime native_os != .linux) return @backingInt(linux.E.NOSYS);
    const invalid: usize = std.math.maxInt(usize);
    const result = linux.syscall6(@fromBackingInt(@intCast(number)), invalid, 0, 0, 0, 0, 0);
    return @backingInt(linux.errno(result));
}

pub const Placement = struct {
    source: posix.fd_t,
    target: posix.fd_t,
};

pub fn spawnIntoPlaced(
    io: std.Io,
    allocator: std.mem.Allocator,
    options: SpawnOptions,
    group: posix.fd_t,
    deadline_ns: i128,
    placement: ?Placement,
) SpawnIntoError!Child {
    if (comptime native_os != .linux) return error.CgroupJoinRefused;
    if (placement) |placed| std.debug.assert(placed.target > posix.STDERR_FILENO);
    const started = startInto(io, allocator, options, group, placement, null) catch |err| switch (err) {
        error.InvalidArgument => return error.InvalidArgument,
        else => return error.CgroupJoinRefused,
    };
    return finishStart(started, options, deadline_ns) catch |err| switch (err) {
        error.StartTimedOut => error.CgroupJoinRefused,
        error.ConfinementSessionFailed, error.ConfinementNetworkFailed, error.ConfinementLandlockFailed => unreachable,
        else => |other| other,
    };
}

pub fn spawnWithin(
    io: std.Io,
    allocator: std.mem.Allocator,
    options: SpawnOptions,
    deadline_ns: i128,
) SpawnWithinError!Child {
    return spawnWithinPlaced(io, allocator, options, deadline_ns, null);
}

pub fn spawnWithinPlaced(
    io: std.Io,
    allocator: std.mem.Allocator,
    options: SpawnOptions,
    deadline_ns: i128,
    placement: ?Placement,
) SpawnWithinError!Child {
    if (comptime native_os != .linux) {
        std.debug.assert(placement == null);
        return spawnWithAllocator(io, allocator, options);
    }
    if (placement) |placed| std.debug.assert(placed.target > posix.STDERR_FILENO);
    const started = startInto(io, allocator, options, null, placement, null) catch |err| switch (err) {
        error.CgroupJoinRefused => unreachable,
        else => |other| return other,
    };
    return finishStart(started, options, deadline_ns);
}

pub fn spawnConfined(
    io: std.Io,
    allocator: std.mem.Allocator,
    options: SpawnOptions,
    deadline_ns: i128,
    confinement: *const Confinement,
) SpawnWithinError!Child {
    if (comptime native_os != .linux) return error.ConfinementLandlockFailed;
    std.debug.assert(options.pgid == null);
    isolateChildDescriptors() catch return error.Unexpected;
    const started = startInto(io, allocator, options, null, null, confinement) catch |err| switch (err) {
        error.CgroupJoinRefused => unreachable,
        else => |other| return other,
    };
    return finishStart(started, options, deadline_ns);
}

pub fn spawnWithAllocator(
    io: std.Io,
    allocator: std.mem.Allocator,
    options: SpawnOptions,
) SpawnError!Child {
    try refuseNulInRequest(options);
    const any_ignore = options.stdin == .ignore or options.stdout == .ignore or options.stderr == .ignore;
    if (comptime native_os == .windows or native_os == .wasi or native_os == .freestanding) {
        if (any_ignore) try keepNullCloseOnExec(io);
        return std.process.spawn(io, options);
    }
    if (io.vtable != std.Io.Threaded.global_single_threaded.io().vtable or
        options.progress_node.index != .none)
    {
        if (any_ignore) try keepNullCloseOnExec(io);
        return std.process.spawn(io, options);
    }
    const threaded: *std.Io.Threaded = @ptrCast(@alignCast(io.userdata));
    const dev_null: posix.fd_t = if (any_ignore) try threadedNull(threaded) else -1;
    var local: std.Io.Threaded = .init_single_threaded;
    local.allocator = allocator;
    if (comptime @hasField(std.Io.Threaded.NullFile, "fd")) {
        local.null_file.fd = dev_null;
    }
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    const process_environ = threaded.environ.process_environ;
    std.Io.Threaded.mutexUnlock(&threaded.mutex);
    local.environ = .{ .process_environ = process_environ };
    local.environ_initialized = process_environ.block.isEmpty();
    return std.process.spawn(local.io(), options);
}

fn finishStart(started: IntoStarted, options: SpawnOptions, deadline_ns: i128) SpawnWithinError!Child {
    defer _ = linux.close(started.failure);
    defer releaseClaim(started.claim);
    const outcome = awaitStart(started, deadline_ns);
    if (outcome != .started) {
        inline for (.{ started.stdin, started.stdout, started.stderr }) |stream| {
            if (stream) |file| _ = linux.close(file.handle);
        }
        _ = reapWithin(started.pid, time.nanoTimestamp() + start_reap_ns);
    }
    return switch (outcome) {
        .started => .{
            .id = started.pid,
            .thread_handle = {},
            .stdin = started.stdin,
            .stdout = started.stdout,
            .stderr = started.stderr,
            .request_resource_usage_statistics = options.request_resource_usage_statistics,
        },
        .failed => |code| @errorCast(@errorFromInt(code)),
        .cancelled => error.StartTimedOut,
    };
}

const StartOutcome = union(enum) {
    started,
    failed: IntoFailure,
    cancelled,
};

fn awaitStart(started: IntoStarted, deadline_ns: i128) StartOutcome {
    while (true) {
        const left = deadline_ns - time.nanoTimestamp();
        if (left <= 0) break;
        var descriptors = [_]linux.pollfd{.{ .fd = started.failure, .events = linux.POLL.IN, .revents = 0 }};
        const wait_ms: i32 = @intCast(@min(@divFloor(left + std.time.ns_per_ms - 1, std.time.ns_per_ms), 1000));
        const rc = linux.poll(&descriptors, 1, wait_ms);
        switch (linux.errno(rc)) {
            .SUCCESS => if (rc == 1) return readStart(started.failure),
            .INTR => {},
            else => return .started,
        }
    }
    var descriptors = [_]linux.pollfd{.{ .fd = started.failure, .events = linux.POLL.IN, .revents = 0 }};
    if (linux.poll(&descriptors, 1, 0) == 1) return readStart(started.failure);
    if (@cmpxchgStrong(u32, started.claim, claim_open, claim_cancelled, .seq_cst, .seq_cst) != null) {
        return .started;
    }
    _ = linux.kill(started.pid, linux.SIG.KILL);
    return .cancelled;
}

fn readStart(descriptor: posix.fd_t) StartOutcome {
    return if (readIntoFailure(descriptor)) |code| .{ .failed = code } else .started;
}

fn reapWithin(pid: ProcessId, deadline_ns: i128) bool {
    while (true) {
        if (waitNoHang(pid) catch return false) |_| return true;
        if (time.nanoTimestamp() >= deadline_ns) return false;
        time.sleepNanoseconds(std.time.ns_per_ms);
    }
}

fn releaseClaim(claim: *u32) void {
    const page: [*]align(std.heap.page_size_min) u8 = @ptrCast(@alignCast(claim));
    sys_memory.unmap(page[0..sys_memory.pageSize()]);
}

const claim_open: u32 = 0;
const claim_exec: u32 = 1;
const claim_cancelled: u32 = 2;

const IntoStarted = struct {
    pid: ProcessId,
    failure: posix.fd_t,
    claim: *u32,
    stdin: ?std.Io.File,
    stdout: ?std.Io.File,
    stderr: ?std.Io.File,
};

fn startInto(
    io: std.Io,
    allocator: std.mem.Allocator,
    options: SpawnOptions,
    group: ?posix.fd_t,
    placement: ?Placement,
    confinement: ?*const Confinement,
) SpawnIntoError!IntoStarted {
    std.debug.assert(options.progress_node.index == .none);
    std.debug.assert(options.uid == null and options.gid == null);
    std.debug.assert(!options.start_suspended);
    try refuseNulInRequest(options);
    const threaded: *std.Io.Threaded = @ptrCast(@alignCast(io.userdata));

    const stdin_pipe = if (options.stdin == .pipe) try intoPipe() else undefined;
    errdefer if (options.stdin == .pipe) closeIntoPipe(stdin_pipe);
    const stdout_pipe = if (options.stdout == .pipe) try intoPipe() else undefined;
    errdefer if (options.stdout == .pipe) closeIntoPipe(stdout_pipe);
    const stderr_pipe = if (options.stderr == .pipe) try intoPipe() else undefined;
    errdefer if (options.stderr == .pipe) closeIntoPipe(stderr_pipe);
    const any_ignore = options.stdin == .ignore or options.stdout == .ignore or
        options.stderr == .ignore;
    const dev_null = if (any_ignore) try threadedNull(threaded) else undefined;

    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const argv = try arena.allocSentinel(?[*:0]const u8, options.argv.len, null);
    for (options.argv, 0..) |argument, index| argv[index] = (try arena.dupeSentinel(u8, argument, 0)).ptr;
    const environment = if (options.environ_map) |map|
        try map.createPosixBlock(arena, .{ .zig_progress_fd = -1 })
    else
        try threaded.environ.process_environ.createPosixBlock(arena, .{ .zig_progress_fd = -1 });
    const cwd_path: ?[*:0]const u8 = switch (options.cwd) {
        .path => |path| (try arena.dupeSentinel(u8, path, 0)).ptr,
        else => null,
    };
    const program: ?[*:0]const u8 = switch (options.exe) {
        .explicit => |explicit| (try arena.dupeSentinel(u8, explicit.path, 0)).ptr,
        .detect, .search, .path, .file => null,
    };
    if (placement) |placed| switch (options.exe) {
        .detect, .search => {},
        .path => |directory| std.debug.assert(directory.handle != placed.target),
        .file => |executable| std.debug.assert(executable.handle != placed.target),
        .explicit => |explicit| std.debug.assert(explicit.dir.handle != placed.target),
    };
    const search = threadedPath(threaded) orelse std.Io.Threaded.default_PATH;

    var failure_pipe = try intoPipe();
    errdefer closeIntoPipe(failure_pipe);
    if (placement) |placed| {
        if (failure_pipe[1] == placed.target) failure_pipe[1] = try intoMoveAbove(placed.target);
    }
    const claim_page = sys_memory.mapSharedAnonymous(@sizeOf(u32), .{ .read = true, .write = true }) catch
        return error.SystemResources;
    const claim: *u32 = @ptrCast(claim_page.ptr);
    errdefer releaseClaim(claim);
    claim.* = claim_open;
    var arguments = std.mem.zeroes(CloneArguments);
    arguments.exit_signal = @backingInt(linux.SIG.CHLD);
    if (group) |descriptor| {
        arguments.flags = linux.CLONE.INTO_CGROUP;
        arguments.cgroup = @intCast(descriptor);
    }
    const cloned = linux.syscall2(.clone3, @intFromPtr(&arguments), @sizeOf(CloneArguments));
    switch (linux.errno(cloned)) {
        .SUCCESS => {},
        .AGAIN, .NOMEM => return if (group == null) error.SystemResources else error.CgroupJoinRefused,
        else => return if (group == null) error.Unexpected else error.CgroupJoinRefused,
    }
    if (cloned == 0) intoChild(.{
        .options = &options,
        .stdin = if (options.stdin == .pipe) stdin_pipe[0] else -1,
        .stdout = if (options.stdout == .pipe) stdout_pipe[1] else -1,
        .stderr = if (options.stderr == .pipe) stderr_pipe[1] else -1,
        .dev_null = if (any_ignore) dev_null else -1,
        .cwd_path = cwd_path,
        .program = program,
        .argv = argv.ptr,
        .environment = environment.slice.ptr,
        .search = search,
        .failure = failure_pipe[1],
        .claim = claim,
        .placement = placement,
        .confinement = confinement,
    });
    errdefer comptime unreachable;

    const pid: ProcessId = @intCast(cloned);
    _ = linux.close(failure_pipe[1]);
    if (options.stdin == .pipe) _ = linux.close(stdin_pipe[0]);
    if (options.stdout == .pipe) _ = linux.close(stdout_pipe[1]);
    if (options.stderr == .pipe) _ = linux.close(stderr_pipe[1]);
    return .{
        .pid = pid,
        .failure = failure_pipe[0],
        .claim = claim,
        .stdin = if (options.stdin == .pipe) .{ .handle = stdin_pipe[1], .flags = .{ .nonblocking = false } } else null,
        .stdout = if (options.stdout == .pipe) .{ .handle = stdout_pipe[0], .flags = .{ .nonblocking = false } } else null,
        .stderr = if (options.stderr == .pipe) .{ .handle = stderr_pipe[0], .flags = .{ .nonblocking = false } } else null,
    };
}

const CloneArguments = extern struct {
    flags: u64,
    pidfd: u64,
    child_tid: u64,
    parent_tid: u64,
    exit_signal: u64,
    stack: u64,
    stack_size: u64,
    tls: u64,
    set_tid: u64,
    set_tid_size: u64,
    cgroup: u64,
};

const IntoFailure = @Int(.unsigned, @sizeOf(anyerror) * 8);

const IntoChild = struct {
    options: *const SpawnOptions,
    stdin: posix.fd_t,
    stdout: posix.fd_t,
    stderr: posix.fd_t,
    dev_null: posix.fd_t,
    cwd_path: ?[*:0]const u8,
    program: ?[*:0]const u8,
    argv: [*:null]?[*:0]const u8,
    environment: [*:null]const ?[*:0]const u8,
    search: []const u8,
    failure: posix.fd_t,
    claim: *u32,
    placement: ?Placement,
    confinement: ?*const Confinement,
};

fn intoChild(child: IntoChild) noreturn {
    const options = child.options;
    switch (options.cwd) {
        .inherit => {},
        .dir => |directory| if (directory.handle != posix.AT.FDCWD) {
            switch (linux.errno(linux.fchdir(directory.handle))) {
                .SUCCESS => {},
                .ACCES => intoFail(child.failure, error.AccessDenied),
                .NOTDIR => intoFail(child.failure, error.NotDir),
                .IO => intoFail(child.failure, error.FileSystem),
                else => intoFail(child.failure, error.Unexpected),
            }
        },
        .path => switch (linux.errno(linux.chdir(child.cwd_path.?))) {
            .SUCCESS => {},
            .ACCES => intoFail(child.failure, error.AccessDenied),
            .IO => intoFail(child.failure, error.FileSystem),
            .LOOP => intoFail(child.failure, error.SymLinkLoop),
            .NAMETOOLONG => intoFail(child.failure, error.NameTooLong),
            .NOENT => intoFail(child.failure, error.FileNotFound),
            .NOMEM => intoFail(child.failure, error.SystemResources),
            .NOTDIR => intoFail(child.failure, error.NotDir),
            .ILSEQ => intoFail(child.failure, error.BadPathName),
            else => intoFail(child.failure, error.Unexpected),
        },
    }
    for (options.inherit_dirs) |directory|
        intoInherit(directory.handle) catch |err| intoFail(child.failure, err);
    for (options.inherit_files) |file|
        intoInherit(file.handle) catch |err| intoFail(child.failure, err);
    intoStdio(options.stdin, child.stdin, posix.STDIN_FILENO, child.dev_null) catch |err|
        intoFail(child.failure, err);
    intoStdio(options.stdout, child.stdout, posix.STDOUT_FILENO, child.dev_null) catch |err|
        intoFail(child.failure, err);
    intoStdio(options.stderr, child.stderr, posix.STDERR_FILENO, child.dev_null) catch |err|
        intoFail(child.failure, err);
    if (options.pgid) |group_id| switch (linux.errno(linux.setpgid(0, group_id))) {
        .SUCCESS => {},
        .ACCES => intoFail(child.failure, error.ProcessAlreadyExec),
        .INVAL => intoFail(child.failure, error.InvalidProcessGroupId),
        .PERM => intoFail(child.failure, error.PermissionDenied),
        else => intoFail(child.failure, error.Unexpected),
    };
    if (child.placement) |placed| intoPlace(placed) catch |err| intoFail(child.failure, err);
    if (child.confinement) |held| intoConfine(held) catch |err| intoFail(child.failure, err);
    if (@cmpxchgStrong(u32, child.claim, claim_open, claim_exec, .seq_cst, .seq_cst) != null) {
        linux.exit_group(1);
    }
    intoFail(child.failure, intoExec(
        options.exe,
        options.expand_arg0,
        child.program,
        child.argv,
        child.environment,
        child.search,
    ));
}

fn intoConfine(confinement: *const Confinement) error{ ConfinementSessionFailed, ConfinementNetworkFailed, ConfinementLandlockFailed }!void {
    if (linux.errno(linux.setsid()) != .SUCCESS) return error.ConfinementSessionFailed;
    if (confinement.networkless) namespace.leaveNetwork() catch return error.ConfinementNetworkFailed;
    if (confinement.landlock) |plan| landlock.restrict(plan) catch return error.ConfinementLandlockFailed;
}

fn intoInherit(descriptor: posix.fd_t) error{Unexpected}!void {
    return switch (linux.errno(linux.fcntl(descriptor, posix.F.SETFD, 0))) {
        .SUCCESS => {},
        else => error.Unexpected,
    };
}

fn intoPlace(placed: Placement) error{ ProcessFdQuotaExceeded, Unexpected }!void {
    if (placed.source == placed.target) return intoInherit(placed.target);
    while (true) switch (linux.errno(linux.dup3(placed.source, placed.target, 0))) {
        .SUCCESS => return,
        .BUSY, .INTR => continue,
        .MFILE => return error.ProcessFdQuotaExceeded,
        else => return error.Unexpected,
    };
}

fn intoStdio(
    stdio: SpawnOptions.StdIo,
    pipe_descriptor: posix.fd_t,
    standard: posix.fd_t,
    dev_null: posix.fd_t,
) error{ ProcessFdQuotaExceeded, SystemResources, Unexpected }!void {
    const source = switch (stdio) {
        .pipe => pipe_descriptor,
        .close => {
            _ = linux.close(standard);
            return;
        },
        .inherit => return,
        .ignore => dev_null,
        .file => |file| file.handle,
    };
    while (true) switch (linux.errno(linux.dup2(source, standard))) {
        .SUCCESS => return,
        .BUSY, .INTR => continue,
        .MFILE => return error.ProcessFdQuotaExceeded,
        .NOMEM => return error.SystemResources,
        else => return error.Unexpected,
    };
}

fn intoExec(
    exe: std.process.ReplaceOptions.Exe,
    expansion: std.process.ArgExpansion,
    program: ?[*:0]const u8,
    argv: [*:null]?[*:0]const u8,
    environment: [*:null]const ?[*:0]const u8,
    search: []const u8,
) std.process.ReplaceError {
    const file = std.mem.sliceTo(argv[0].?, 0);
    switch (exe) {
        .detect => if (std.mem.indexOfScalar(u8, file, '/') != null) {
            return intoExecPath(argv[0].?, argv, environment);
        },
        .search => if (std.fs.path.isAbsolutePosix(file)) {
            return intoExecPath(argv[0].?, argv, environment);
        },
        .path => |directory| return intoExecAt(directory.handle, argv[0].?, argv, environment),
        .file => |executable| return intoExecAt(executable.handle, null, argv, environment),
        .explicit => |explicit| return intoExecAt(explicit.dir.handle, program.?, argv, environment),
    }
    var path_storage: [posix.PATH_MAX]u8 = undefined;
    var directories = std.mem.tokenizeScalar(u8, search, ':');
    var seen_access = false;
    var result: std.process.ReplaceError = error.FileNotFound;
    while (directories.next()) |directory| {
        const length = directory.len + file.len + 1;
        if (path_storage.len < length + 1) return error.NameTooLong;
        @memcpy(path_storage[0..directory.len], directory);
        path_storage[directory.len] = '/';
        @memcpy(path_storage[directory.len + 1 ..][0..file.len], file);
        path_storage[length] = 0;
        if (expansion == .expand) argv[0] = path_storage[0..length :0].ptr;
        result = intoExecPath(path_storage[0..length :0].ptr, argv, environment);
        switch (result) {
            error.AccessDenied => seen_access = true,
            error.FileNotFound, error.NotDir => {},
            else => |err| return err,
        }
    }
    if (seen_access) return error.AccessDenied;
    return result;
}

fn intoExecAt(
    directory: posix.fd_t,
    path: ?[*:0]const u8,
    argv: [*:null]const ?[*:0]const u8,
    environment: [*:null]const ?[*:0]const u8,
) std.process.ReplaceError {
    if (path) |name| {
        if (directory == posix.AT.FDCWD or name[0] == '/') return intoExecPath(name, argv, environment);
    }
    return intoExecResult(linux.execveat(directory, path orelse "", argv, environment, .{
        .SYMLINK_NOFOLLOW = false,
        .EMPTY_PATH = path == null,
    }));
}

fn intoExecPath(
    path: [*:0]const u8,
    argv: [*:null]const ?[*:0]const u8,
    environment: [*:null]const ?[*:0]const u8,
) std.process.ReplaceError {
    return intoExecResult(linux.execve(path, argv, environment));
}

fn intoExecResult(result: usize) std.process.ReplaceError {
    return switch (linux.errno(result)) {
        .@"2BIG" => error.SystemResources,
        .MFILE => error.ProcessFdQuotaExceeded,
        .NAMETOOLONG => error.NameTooLong,
        .NFILE => error.SystemFdQuotaExceeded,
        .NOMEM => error.SystemResources,
        .ACCES => error.AccessDenied,
        .PERM => error.PermissionDenied,
        .INVAL, .NOEXEC, .LIBBAD => error.InvalidExe,
        .IO, .LOOP => error.FileSystem,
        .ISDIR => error.IsDir,
        .NOENT => error.FileNotFound,
        .NOTDIR => error.NotDir,
        .TXTBSY => error.FileBusy,
        else => error.Unexpected,
    };
}

fn intoFail(failure: posix.fd_t, err: anyerror) noreturn {
    var bytes: [8]u8 = undefined;
    std.mem.writeInt(u64, &bytes, @as(IntoFailure, @intFromError(err)), .little);
    var written: usize = 0;
    while (written < bytes.len) {
        const rc = linux.write(failure, bytes[written..].ptr, bytes.len - written);
        switch (linux.errno(rc)) {
            .SUCCESS => written += rc,
            .INTR => continue,
            else => break,
        }
    }
    linux.exit_group(1);
}

fn readIntoFailure(descriptor: posix.fd_t) ?IntoFailure {
    var bytes: [8]u8 = undefined;
    var count: usize = 0;
    while (count < bytes.len) {
        const rc = linux.read(descriptor, bytes[count..].ptr, bytes.len - count);
        switch (linux.errno(rc)) {
            .SUCCESS => {
                if (rc == 0) break;
                count += rc;
            },
            .INTR => continue,
            else => return null,
        }
    }
    if (count != bytes.len) return null;
    return @intCast(std.mem.readInt(u64, &bytes, .little));
}

fn intoPipe() SpawnError![2]posix.fd_t {
    var descriptors: [2]posix.fd_t = undefined;
    return switch (linux.errno(linux.pipe2(&descriptors, .{ .CLOEXEC = true }))) {
        .SUCCESS => descriptors,
        .NFILE => error.SystemFdQuotaExceeded,
        .MFILE => error.ProcessFdQuotaExceeded,
        else => error.Unexpected,
    };
}

fn intoMoveAbove(descriptor: posix.fd_t) SpawnError!posix.fd_t {
    const moved = fd.duplicateAtLeast(descriptor, descriptor + 1) catch |err|
        return switch (err) {
            error.ProcessFdQuotaExceeded => error.ProcessFdQuotaExceeded,
            error.SystemFdQuotaExceeded => error.SystemFdQuotaExceeded,
            else => error.Unexpected,
        };
    std.debug.assert(moved > descriptor);
    _ = linux.close(descriptor);
    return moved;
}

fn closeIntoPipe(descriptors: [2]posix.fd_t) void {
    _ = linux.close(descriptors[0]);
    _ = linux.close(descriptors[1]);
}

fn keepNullCloseOnExec(io: std.Io) SpawnError!void {
    if (comptime !@hasField(std.Io.Threaded.NullFile, "fd")) return;
    if (io.vtable != std.Io.Threaded.global_single_threaded.io().vtable) return;
    _ = try threadedNull(@ptrCast(@alignCast(io.userdata)));
}

fn threadedNull(threaded: *std.Io.Threaded) SpawnError!posix.fd_t {
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    const cached = threaded.null_file.fd;
    if (cached > posix.STDERR_FILENO) {
        fd.setCloseOnExec(cached) catch return error.Unexpected;
        return cached;
    }
    if (cached != -1) return cached;
    const opened = fd.openAt(
        fd.cwd_descriptor,
        "/dev/null",
        .{ .ACCMODE = .RDWR, .CLOEXEC = true },
        0,
    ) catch |err| return switch (err) {
        error.UnsupportedPlatform, error.WouldBlock => error.Unexpected,
        else => |other| other,
    };
    const above = if (opened > posix.STDERR_FILENO) opened else moved: {
        defer fd.close(opened);
        break :moved fd.duplicateAtLeast(opened, posix.STDERR_FILENO + 1) catch |err| return switch (err) {
            error.ProcessFdQuotaExceeded => error.ProcessFdQuotaExceeded,
            error.SystemFdQuotaExceeded => error.SystemFdQuotaExceeded,
            error.UnsupportedPlatform, error.DuplicateFailed => error.Unexpected,
        };
    };
    threaded.null_file.fd = above;
    return above;
}

fn threadedPath(threaded: *std.Io.Threaded) ?[]const u8 {
    std.Io.Threaded.mutexLockUncancelable(&threaded.mutex);
    defer std.Io.Threaded.mutexUnlock(&threaded.mutex);
    var found: ?[]const u8 = null;
    for (threaded.environ.process_environ.block.slice) |entry_or_null| {
        const entry = std.mem.sliceTo(entry_or_null orelse continue, 0);
        if (std.mem.startsWith(u8, entry, "PATH=")) found = entry["PATH=".len..];
    }
    return found;
}

pub fn fork() ForkError!ForkResult {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    if (std.debug.runtime_safety) {
        if (threadCount()) |count| if (count != 1) std.debug.panic(
            "fork from a process running {d} threads; the child could deadlock on a lock " ++
                "another thread held",
            .{count},
        );
    }
    const result = system.fork();
    return switch (posix.errno(result)) {
        .SUCCESS => if (result == 0) .child else .{ .parent = @intCast(result) },
        .AGAIN, .NOMEM => error.SystemResources,
        else => error.ForkFailed,
    };
}

const stat_bytes_max: usize = 4096;

pub fn threadCount() ?u32 {
    if (comptime native_os != .linux) return null;
    const opened = linux.open("/proc/self/stat", .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return null;
    const descriptor: linux.fd_t = @intCast(opened);
    defer _ = linux.close(descriptor);
    var buffer: [stat_bytes_max]u8 = undefined;
    var used: usize = 0;
    while (used < buffer.len) {
        const count = linux.read(descriptor, buffer[used..].ptr, buffer.len - used);
        if (linux.errno(count) != .SUCCESS) return null;
        if (count == 0) break;
        used += count;
    }
    if (used == buffer.len) return null;
    return parseThreads(buffer[0..used]);
}

const stat_threads_field: usize = 20;
const stat_first_field_after_command: usize = 3;

fn parseThreads(stat: []const u8) ?u32 {
    const command_end = std.mem.lastIndexOfScalar(u8, stat, ')') orelse return null;
    var fields = std.mem.tokenizeAny(u8, stat[command_end + 1 ..], " \n");
    var field = stat_first_field_after_command;
    while (fields.next()) |text| : (field += 1) {
        if (field == stat_threads_field) {
            const count = std.fmt.parseUnsigned(u32, text, 10) catch return null;
            return if (count == 0) null else count;
        }
    }
    return null;
}

pub fn execDescriptor(
    descriptor: posix.fd_t,
    argv: [*:null]const ?[*:0]const u8,
    environment: [*:null]const ?[*:0]const u8,
) ExecDescriptorError!void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    const result = linux.execveat(
        descriptor,
        "",
        argv,
        environment,
        .{ .SYMLINK_NOFOLLOW = true, .EMPTY_PATH = true },
    );
    return switch (linux.errno(result)) {
        .BADF => error.InvalidDescriptor,
        .ACCES => error.AccessDenied,
        .NOEXEC => error.InvalidExecutable,
        else => error.ExecFailed,
    };
}

const persona_no_randomize: usize = 0x0040000;

pub fn disableAddressRandomization() AddressRandomizationError!void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    const current = linux.syscall1(.personality, 0xffffffff);
    if (linux.errno(current) != .SUCCESS) return error.PersonaFailed;
    const wanted = (current & 0xffffffff) | persona_no_randomize;
    return switch (linux.errno(linux.syscall1(.personality, wanted))) {
        .SUCCESS => {},
        .PERM => error.PermissionDenied,
        else => error.PersonaFailed,
    };
}

pub fn execUnderStack(
    path: [*:0]const u8,
    argv: [*:null]const ?[*:0]const u8,
    environment: [*:null]const ?[*:0]const u8,
    stack_bytes: u64,
) ExecUnderStackError!void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    if (stack_bytes == 0) return error.InvalidLimit;
    if (linux.errno(linux.syscall1(.personality, persona_no_randomize)) != .SUCCESS) {
        return error.PersonaFailed;
    }
    const limit = linux.rlimit{ .cur = stack_bytes, .max = stack_bytes };
    switch (linux.errno(linux.setrlimit(.STACK, &limit))) {
        .SUCCESS => {},
        .INVAL => return error.InvalidLimit,
        .PERM => return error.PermissionDenied,
        else => return error.InvalidLimit,
    }
    const result = linux.execve(path, argv, environment);
    return switch (linux.errno(result)) {
        .ACCES => error.AccessDenied,
        .NOEXEC => error.InvalidExecutable,
        else => error.ExecFailed,
    };
}

pub const BoundOptions = struct {
    argv: []const []const u8,
    directory: []const u8,
    stdin: posix.fd_t,
    scratch: []u8,
    pointers: []?[*:0]const u8,
};

pub const BoundError = error{
    UnsupportedPlatform,
    ScratchTooSmall,
    InvalidArgument,
    SystemResources,
    ForkFailed,
    ChildSetupFailed,
    BindingFailed,
    DirectoryFailed,
    FileNotFound,
    AccessDenied,
    ExecFailed,
};

const BoundFailure = enum(u8) {
    setup = 1,
    binding = 2,
    directory = 3,
    not_found = 4,
    access = 5,
    exec = 6,
};

pub fn spawnBound(options: BoundOptions) BoundError!Child {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    if (options.argv.len == 0 or options.pointers.len < options.argv.len + 1)
        return error.ScratchTooSmall;
    var used: usize = 0;
    for (options.argv, 0..) |argument, index| {
        options.pointers[index] = try boundString(options.scratch, &used, argument);
    }
    options.pointers[options.argv.len] = null;
    const argv: [*:null]const ?[*:0]const u8 = @ptrCast(options.pointers.ptr);
    const directory = try boundString(options.scratch, &used, options.directory);
    const environment = [_:null]?[*:0]const u8{};

    var forked_once = false;
    const stdout_pipe = try boundPipe();
    errdefer if (!forked_once) closeBoundPipe(stdout_pipe);
    const stderr_pipe = try boundPipe();
    errdefer if (!forked_once) closeBoundPipe(stderr_pipe);
    const failure_pipe = try boundPipe();
    defer _ = linux.close(failure_pipe[0]);

    const parent = linux.getpid();
    const forked = system.fork();
    switch (posix.errno(forked)) {
        .SUCCESS => {},
        .AGAIN, .NOMEM => {
            _ = linux.close(failure_pipe[1]);
            return error.SystemResources;
        },
        else => {
            _ = linux.close(failure_pipe[1]);
            return error.ForkFailed;
        },
    }
    if (forked == 0) boundChild(.{
        .parent = parent,
        .argv = argv,
        .directory = directory,
        .environment = &environment,
        .stdin = options.stdin,
        .stdout = stdout_pipe[1],
        .stderr = stderr_pipe[1],
        .failure = failure_pipe[1],
    });

    forked_once = true;
    const pid: ProcessId = @intCast(forked);
    _ = linux.close(failure_pipe[1]);
    _ = linux.close(stdout_pipe[1]);
    _ = linux.close(stderr_pipe[1]);
    var code: [1]u8 = undefined;
    const reported = while (true) {
        const rc = linux.read(failure_pipe[0], &code, 1);
        switch (linux.errno(rc)) {
            .SUCCESS => break rc,
            .INTR => continue,
            else => break 0,
        }
    };
    if (reported != 0) {
        _ = linux.close(stdout_pipe[0]);
        _ = linux.close(stderr_pipe[0]);
        _ = waitDirect(pid) catch {};
        return switch (std.enums.fromInt(BoundFailure, code[0]) orelse .exec) {
            .setup => error.ChildSetupFailed,
            .binding => error.BindingFailed,
            .directory => error.DirectoryFailed,
            .not_found => error.FileNotFound,
            .access => error.AccessDenied,
            .exec => error.ExecFailed,
        };
    }
    return .{
        .id = pid,
        .thread_handle = {},
        .stdin = null,
        .stdout = .{ .handle = stdout_pipe[0], .flags = .{ .nonblocking = false } },
        .stderr = .{ .handle = stderr_pipe[0], .flags = .{ .nonblocking = false } },
        .request_resource_usage_statistics = false,
    };
}

const BoundChild = struct {
    parent: linux.pid_t,
    argv: [*:null]const ?[*:0]const u8,
    directory: [*:0]const u8,
    environment: [*:null]const ?[*:0]const u8,
    stdin: posix.fd_t,
    stdout: posix.fd_t,
    stderr: posix.fd_t,
    failure: posix.fd_t,
};

fn boundChild(child: BoundChild) noreturn {
    if (linux.errno(linux.setpgid(0, 0)) != .SUCCESS) boundFail(child.failure, .setup);
    const death: usize = @backingInt(linux.SIG.KILL);
    if (linux.errno(linux.prctl(@backingInt(linux.PR.SET_PDEATHSIG), death, 0, 0, 0)) != .SUCCESS)
        boundFail(child.failure, .binding);
    if (linux.getppid() != child.parent) linux.exit_group(127);
    for ([_][2]posix.fd_t{
        .{ child.stdin, 0 },
        .{ child.stdout, 1 },
        .{ child.stderr, 2 },
    }) |pair| {
        if (linux.errno(linux.dup2(pair[0], pair[1])) != .SUCCESS)
            boundFail(child.failure, .setup);
    }
    if (linux.errno(linux.chdir(child.directory)) != .SUCCESS)
        boundFail(child.failure, .directory);
    const rc = linux.execve(child.argv[0].?, child.argv, child.environment);
    boundFail(child.failure, switch (linux.errno(rc)) {
        .NOENT, .NOTDIR => .not_found,
        .ACCES, .PERM => .access,
        else => .exec,
    });
}

fn boundFail(failure: posix.fd_t, why: BoundFailure) noreturn {
    const code = [1]u8{@backingInt(why)};
    _ = linux.write(failure, &code, 1);
    linux.exit_group(127);
}

fn boundString(scratch: []u8, used: *usize, bytes: []const u8) BoundError![*:0]const u8 {
    try refuseNul(bytes);
    if (scratch.len - used.* < bytes.len + 1) return error.ScratchTooSmall;
    const start = used.*;
    @memcpy(scratch[start..][0..bytes.len], bytes);
    scratch[start + bytes.len] = 0;
    used.* += bytes.len + 1;
    return scratch[start .. start + bytes.len :0].ptr;
}

fn boundPipe() BoundError![2]posix.fd_t {
    var fds: [2]posix.fd_t = undefined;
    return switch (linux.errno(linux.pipe2(&fds, .{ .CLOEXEC = true }))) {
        .SUCCESS => fds,
        .MFILE, .NFILE, .NOMEM => error.SystemResources,
        else => error.ChildSetupFailed,
    };
}

fn closeBoundPipe(fds: [2]posix.fd_t) void {
    _ = linux.close(fds[0]);
    _ = linux.close(fds[1]);
}

pub fn auxiliaryValue(key: AuxiliaryKey) AuxiliaryValueError!usize {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    return auxiliaryEntry(switch (key) {
        .hardware_capabilities => std.elf.AT.HWCAP,
        .hardware_capabilities_2 => std.elf.AT.HWCAP2,
        .clock_ticks => std.elf.AT.CLKTCK,
    });
}

pub fn auxiliaryEntry(index: usize) usize {
    if (comptime builtin.link_libc) return std.c.getauxval(index);
    return linux.getauxval(index);
}

pub fn buildId() BuildIdError!?[]const u8 {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    const headers = posix.getSelfPhdrs();
    const bias = for (headers) |header| {
        if (header.type == .PHDR) break @intFromPtr(headers.ptr) -% header.vaddr;
    } else return error.ProgramHeaderMissing;
    for (headers) |header| {
        if (header.type != .NOTE) continue;
        const start: [*]const u8 = @ptrFromInt(bias +% header.vaddr);
        const alignment: usize = if (header.@"align" == 8) 8 else 4;
        const segment = start[0..header.filesz];
        if (noteDescriptor(segment, alignment, std.elf.NT_GNU_BUILD_ID)) |id| return id;
    }
    return null;
}

pub const BuildIdError = error{ UnsupportedPlatform, ProgramHeaderMissing };

pub fn noteDescriptor(segment: []const u8, alignment: usize, kind: u32) ?[]const u8 {
    std.debug.assert(std.math.isPowerOfTwo(alignment));
    std.debug.assert(alignment <= 8);
    const header_bytes = @sizeOf(std.elf.Elf64_Nhdr);
    var offset: usize = 0;
    while (segment.len - offset >= header_bytes) {
        const header = std.mem.bytesAsValue(
            std.elf.Elf64_Nhdr,
            segment[offset..][0..header_bytes],
        ).*;
        const name_start = offset + header_bytes;
        if (header.n_namesz > segment.len - name_start) return null;
        const name_end = name_start + header.n_namesz;
        const descriptor_start = std.mem.alignForward(usize, name_end, alignment);
        if (descriptor_start > segment.len or
            header.n_descsz > segment.len - descriptor_start) return null;
        const name = segment[name_start..][0..header.n_namesz];
        if (header.n_type == kind and std.mem.eql(u8, name, "GNU\x00"))
            return segment[descriptor_start..][0..header.n_descsz];
        const next = std.mem.alignForward(usize, descriptor_start + header.n_descsz, alignment);
        if (next > segment.len) return null;
        offset = next;
    }
    return null;
}

pub fn systemControl(
    comptime name: [:0]const u8,
    output: anytype,
) SystemControlError!usize {
    if (comptime !is_darwin) return error.UnsupportedPlatform;
    const pointer = @typeInfo(@TypeOf(output)).pointer;
    var byte_len: usize = @sizeOf(pointer.child);
    const rc = system.sysctlbyname(name, output, &byte_len, null, 0);
    return switch (posix.errno(rc)) {
        .SUCCESS => byte_len,
        .NOENT => error.NotFound,
        .ACCES, .PERM => error.PermissionDenied,
        .NOMEM => error.BufferTooSmall,
        else => error.QueryFailed,
    };
}

pub fn kernelRelease(storage: []u8) KernelReleaseError![]const u8 {
    if (comptime native_os == .windows or native_os == .wasi or native_os == .freestanding) {
        return error.UnsupportedPlatform;
    }
    const identity = posix.uname();
    const release = std.mem.sliceTo(&identity.release, 0);
    if (release.len > storage.len) return error.BufferTooSmall;
    @memcpy(storage[0..release.len], release);
    return storage[0..release.len];
}

pub fn detachPolicy() DetachPolicy {
    return switch (comptime native_os) {
        .linux => .linux_cloexec_process_group,
        .macos => .darwin_cloexec_process_group,
        else => .unsupported,
    };
}

pub fn spawnDetached(io: anytype, options: DetachOptions) DetachError!Child {
    if (comptime detachPolicy() == .unsupported) return error.UnsupportedPlatform;
    std.debug.assert(options.argv.len != 0);
    try isolateChildDescriptors();
    return try spawn(io, .{
        .argv = options.argv,
        .cwd = options.cwd,
        .environ_map = options.environ_map,
        .stdin = .ignore,
        .stdout = .ignore,
        .stderr = .ignore,
        .pgid = 0,
    });
}

pub fn forkDetached() ForkError!ForkResult {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    const forked = try fork();
    if (forked == .parent) return forked;
    if (linux.errno(linux.setsid()) != .SUCCESS) exit(127);
    const last: linux.fd_t = @bitCast(@as(u32, std.math.maxInt(u32)));
    const close_all: linux.CLOSE_RANGE = .{ .UNSHARE = false, .CLOEXEC = false };
    if (linux.errno(linux.close_range(3, last, close_all)) != .SUCCESS) exit(127);
    const null_device = linux.open("/dev/null", .{ .ACCMODE = .RDWR }, 0);
    if (linux.errno(null_device) != .SUCCESS) exit(127);
    const device: linux.fd_t = @intCast(null_device);
    for ([_]linux.fd_t{ 0, 1, 2 }) |target| {
        if (device == target) continue;
        if (linux.errno(linux.dup2(device, target)) != .SUCCESS) exit(127);
    }
    if (device > 2) _ = linux.close(device);
    std.debug.assert(forked == .child);
    return forked;
}

pub fn handoffReap(
    child: *Child,
) ReapHandoffError!void {
    const child_id = child.id orelse
        return error.MissingChildId;
    const reaper = try sys_thread.spawn(
        reapChildId,
        .{child_id},
    );
    child.id = null;
    reaper.detach();
}

fn reapChildId(child_id: Child.Id) void {
    if (comptime native_os == .windows or
        native_os == .wasi)
    {
        return;
    }
    var status: i32 = undefined;
    var child_usage: posix.rusage = undefined;
    while (true) {
        const rc = system.wait4(
            child_id,
            &status,
            0,
            &child_usage,
        );
        switch (posix.errno(rc)) {
            .SUCCESS => return,
            .INTR => continue,
            else => return,
        }
    }
}

pub fn isolateChildDescriptors() DescriptorIsolationError!void {
    return switch (comptime native_os) {
        .linux => isolateChildDescriptorsLinux(),
        .macos => isolateChildDescriptorsDarwin(),
        else => error.UnsupportedPlatform,
    };
}

fn isolateChildDescriptorsLinux() DescriptorIsolationError!void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    const last: linux.fd_t = @bitCast(
        @as(u32, std.math.maxInt(u32)),
    );
    const close_on_exec: linux.CLOSE_RANGE =
        @bitCast(@as(u32, 1 << 2));
    const rc = linux.close_range(3, last, close_on_exec);
    return switch (linux.errno(rc)) {
        .SUCCESS => {},
        .NOSYS => error.UnsupportedPlatform,
        else => error.DescriptorIsolationFailed,
    };
}

const DescriptorIsolationStatus = enum {
    success,
    absent,
    interrupted,
    failed,
};

const DarwinDescriptorIsolationOperation = struct {
    fn mark(
        _: *@This(),
        descriptor: posix.fd_t,
    ) DescriptorIsolationStatus {
        const flags = system.fcntl(descriptor, posix.F.GETFD, @as(usize, 0));
        const current: usize = switch (posix.errno(flags)) {
            .SUCCESS => @intCast(flags),
            .INTR => return .interrupted,
            .BADF => return .absent,
            else => return .failed,
        };
        const rc = system.fcntl(descriptor, posix.F.SETFD, current | posix.FD_CLOEXEC);
        return switch (posix.errno(rc)) {
            .SUCCESS => .success,
            .INTR => .interrupted,
            .BADF => .absent,
            else => .failed,
        };
    }
};

fn isolateChildDescriptorsDarwin() DescriptorIsolationError!void {
    if (comptime native_os != .macos) return error.UnsupportedPlatform;
    const limit = darwin.getdtablesize();
    if (limit < 3) return error.DescriptorIsolationFailed;
    var operation: DarwinDescriptorIsolationOperation = .{};
    return isolateChildDescriptorsWith(&operation, 3, limit);
}

fn isolateChildDescriptorsWith(
    operation: anytype,
    first: posix.fd_t,
    limit: posix.fd_t,
) DescriptorIsolationError!void {
    std.debug.assert(first >= 0);
    std.debug.assert(limit >= first);
    var descriptor = first;
    while (descriptor < limit) : (descriptor += 1) {
        while (true) switch (operation.mark(descriptor)) {
            .success, .absent => break,
            .interrupted => continue,
            .failed => return error.DescriptorIsolationFailed,
        };
    }
}

const darwin = struct {
    extern "c" fn getdtablesize() c_int;
    extern "c" fn getpgid(process_id: c_int) c_int;
    extern "c" fn waitid(kind: c_uint, id: c_uint, info: *std.c.siginfo_t, flags: c_int) c_int;

    const pid: c_uint = 1;
    const exited: c_int = 0x4;
    const nowait: c_int = 0x20;
};

pub fn processGroupId(process_id: ProcessId) ProcessGroupError!ProcessId {
    if (process_id <= 0) return error.ProcessNotFound;
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => processGroupIdInspected(process_id),
        .posix_host => processGroupIdPosix(process_id),
    };
}

pub fn processAlive(process_id: ProcessId) ProcessGroupError!bool {
    _ = processGroupId(process_id) catch |err| switch (err) {
        error.ProcessNotFound => return false,
        else => return err,
    };
    return true;
}

pub fn createOwnProcessGroup() ProcessGroupError!void {
    const outcome = if (comptime native_os == .linux)
        linux.errno(linux.setpgid(0, 0))
    else if (comptime native_os == .macos)
        std.c.errno(std.c.setpgid(0, 0))
    else
        return error.UnsupportedPlatform;
    return switch (outcome) {
        .SUCCESS => {},
        .ACCES, .PERM => error.PermissionDenied,
        else => error.UnsupportedPlatform,
    };
}

pub const SessionOutcome = enum {
    created,
    already_leader,
};

pub fn createOwnSession() ProcessGroupError!SessionOutcome {
    const outcome = if (comptime native_os == .linux)
        linux.errno(linux.setsid())
    else if (comptime native_os == .macos)
        std.c.errno(std.c.setsid())
    else
        return error.UnsupportedPlatform;
    return switch (outcome) {
        .SUCCESS => .created,
        .PERM => .already_leader,
        else => error.UnsupportedPlatform,
    };
}

pub fn becomeChildSubreaper() SubreaperError!void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    return switch (linux.errno(linux.prctl(
        @backingInt(linux.PR.SET_CHILD_SUBREAPER),
        1,
        0,
        0,
        0,
    ))) {
        .SUCCESS => {},
        else => error.SubreaperFailed,
    };
}

pub fn processGroupAlive(group_id: ProcessId) ProcessGroupError!bool {
    if (group_id <= 1) return error.ProcessNotFound;
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => switch (linux.errno(linux.kill(
            -group_id,
            @fromBackingInt(@intCast(0)),
        ))) {
            .SUCCESS => true,
            .SRCH => false,
            .PERM => true,
            else => error.UnsupportedPlatform,
        },
        .posix_host => switch (posix.errno(system.kill(
            -group_id,
            @as(system.SIG, @fromBackingInt(@intCast(0))),
        ))) {
            .SUCCESS, .PERM => true,
            .SRCH => false,
            else => error.UnsupportedPlatform,
        },
    };
}

fn processGroupIdInspected(process_id: ProcessId) ProcessGroupError!ProcessId {
    return sys_inspect.group(process_id) catch |err| switch (err) {
        error.ProcessNotFound => error.ProcessNotFound,
        error.PermissionDenied => error.PermissionDenied,
        else => error.UnsupportedPlatform,
    };
}

fn processGroupIdPosix(process_id: ProcessId) ProcessGroupError!ProcessId {
    if (comptime native_os == .windows or native_os == .wasi) return error.UnsupportedPlatform;
    if (comptime native_os == .macos) return processGroupIdInspected(process_id);
    const rc = if (comptime is_darwin)
        darwin.getpgid(process_id)
    else
        system.getpgid(process_id);
    return switch (posix.errno(rc)) {
        .SUCCESS => @intCast(rc),
        .SRCH => error.ProcessNotFound,
        else => error.UnsupportedPlatform,
    };
}

pub fn wait(child: *Child, io: anytype) WaitError!Termination {
    return child.wait(io);
}

pub fn waitDirect(child_id: ProcessId) WaitDirectError!Termination {
    if (comptime native_os == .windows or
        native_os == .wasi or
        native_os == .freestanding)
    {
        return error.UnsupportedPlatform;
    }
    var status: i32 = undefined;
    var child_usage: posix.rusage = undefined;
    while (true) {
        const result = system.wait4(child_id, &status, 0, &child_usage);
        switch (posix.errno(result)) {
            .SUCCESS => return statusToTerm(@bitCast(status)),
            .INTR => continue,
            .CHILD => return error.ChildAlreadyReaped,
            else => return error.ChildWaitFailed,
        }
    }
}

pub fn waitNoHang(child_id: Child.Id) !?WaitNoHangOutcome {
    if (comptime native_os == .windows or native_os == .wasi) return error.UnsupportedPlatform;
    var status: i32 = undefined;
    var child_usage: posix.rusage = undefined;
    const rc = system.wait4(child_id, &status, posix.W.NOHANG, &child_usage);
    return switch (posix.errno(rc)) {
        .SUCCESS => if (rc == 0) null else .{
            .term = statusToTerm(@bitCast(status)),
            .usage = resourceUsage(.wait4_rusage, child_usage),
        },
        .INTR => null,
        else => |err| return posix.unexpectedErrno(err),
    };
}

pub const WaitAnyMode = enum { block, poll };

pub const WaitAnyResult = union(enum) {
    reaped: WaitAnyNoHangOutcome,
    running,
    none,
};

const linux_wait_all: u32 = 0x40000000;

pub fn waitAny(mode: WaitAnyMode) !WaitAnyResult {
    if (comptime native_os == .windows or
        native_os == .wasi or
        native_os == .freestanding)
    {
        return error.UnsupportedPlatform;
    }
    const every_child: u32 = if (native_os == .linux) linux_wait_all else 0;
    const flags: u32 = every_child | switch (mode) {
        .block => @as(u32, 0),
        .poll => posix.W.NOHANG,
    };
    while (true) {
        var status: i32 = undefined;
        var child_usage: posix.rusage = undefined;
        const rc = system.wait4(-1, &status, @intCast(flags), &child_usage);
        switch (posix.errno(rc)) {
            .SUCCESS => {
                if (rc == 0) return .running;
                return .{ .reaped = .{
                    .pid = @intCast(rc),
                    .outcome = .{
                        .term = statusToTerm(@bitCast(status)),
                        .usage = resourceUsage(.wait4_rusage, child_usage),
                    },
                } };
            },
            .INTR => {},
            .CHILD => return .none,
            else => |err| return posix.unexpectedErrno(err),
        }
    }
}

pub fn waitAnyNoHang() !?WaitAnyNoHangOutcome {
    return switch (try waitAny(.poll)) {
        .reaped => |reaped| reaped,
        .running, .none => null,
    };
}

pub fn currentResourceUsage() ResourceUsage {
    if (comptime native_os == .windows or
        native_os == .wasi or
        native_os == .freestanding)
    {
        return .{};
    }
    return resourceUsage(
        .getrusage_self,
        posix.getrusage(posix.rusage.SELF),
    );
}

pub fn childrenResourceUsage() ResourceUsage {
    if (comptime native_os == .windows or
        native_os == .wasi or
        native_os == .freestanding)
    {
        return .{};
    }
    const result = resourceUsage(
        .getrusage_children,
        posix.getrusage(posix.rusage.CHILDREN),
    );
    std.debug.assert(result.source == .getrusage_children);
    return result;
}

fn resourceUsage(source: ResourceUsageSource, usage: posix.rusage) ResourceUsage {
    return .{
        .source = source,
        .maxrss_kib = normalizeMaxRss(usage.maxrss, is_darwin),
        .user_s = timevalSeconds(usage.utime),
        .system_s = timevalSeconds(usage.stime),
        .user_us = timevalMicroseconds(usage.utime),
        .system_us = timevalMicroseconds(usage.stime),
        .minor_page_faults = linuxResourceCount(usage.minflt),
        .major_page_faults = linuxResourceCount(usage.majflt),
        .block_inputs = linuxResourceCount(usage.inblock),
        .block_outputs = linuxResourceCount(usage.oublock),
        .voluntary_context_switches = linuxResourceCount(usage.nvcsw),
        .involuntary_context_switches = linuxResourceCount(usage.nivcsw),
    };
}

fn normalizeMaxRss(value: anytype, darwin_units: bool) ?i64 {
    if (value < 0) return null;
    const nonnegative: i64 = @intCast(value);
    return if (darwin_units) @divFloor(nonnegative, 1024) else nonnegative;
}

pub fn peekNoHang(child_id: Child.Id) !?Termination {
    return switch (comptime childPeekPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_waitid => peekLinux(child_id),
        .darwin_waitid => peekDarwin(child_id),
    };
}

fn peekLinux(child_id: Child.Id) !?Termination {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    var info: linux.siginfo_t = std.mem.zeroes(linux.siginfo_t);
    while (true) {
        const flags = linux.W.EXITED | linux.W.NOHANG | linux.W.NOWAIT;
        switch (linux.errno(linux.waitid(.PID, child_id, &info, flags, null))) {
            .SUCCESS => {
                if (info.fields.common.first.piduid.pid == 0) return null;
                const status: u32 = @bitCast(
                    info.fields.common.second.sigchld.status,
                );
                const code: linux.CLD = @fromBackingInt(@intCast(info.code));
                return switch (code) {
                    .EXITED => .{ .exited = @truncate(status) },
                    .KILLED, .DUMPED => .{
                        .signal = @fromBackingInt(@intCast(status)),
                    },
                    .TRAPPED, .STOPPED => .{
                        .stopped = @fromBackingInt(@intCast(status)),
                    },
                    _, .CONTINUED => .{ .unknown = status },
                };
            },
            .INTR => return null,
            .CHILD => return error.ProcessNotFound,
            else => |err| return posix.unexpectedErrno(err),
        }
    }
}

pub fn childPeekPolicy() ChildPeekPolicy {
    return switch (native_os) {
        .linux => .linux_waitid,
        .macos => .darwin_waitid,
        else => .unsupported,
    };
}

fn peekDarwin(child_id: Child.Id) !?Termination {
    if (comptime !is_darwin) return error.UnsupportedPlatform;
    var info: std.c.siginfo_t = std.mem.zeroes(std.c.siginfo_t);
    const flags = darwin.exited | std.c.W.NOHANG | darwin.nowait;
    switch (posix.errno(darwin.waitid(darwin.pid, @intCast(child_id), &info, flags))) {
        .SUCCESS => {
            if (info.pid == 0) return null;
            const status: u32 = @bitCast(info.status);
            return darwinTermination(info.code, status);
        },
        .INTR => return null,
        .CHILD => return error.ProcessNotFound,
        else => |err| return posix.unexpectedErrno(err),
    }
}

fn darwinTermination(code: c_int, status: u32) Termination {
    return switch (code) {
        1 => .{ .exited = @truncate(status) },
        2, 3 => .{ .signal = @fromBackingInt(@intCast(status & 0x7f)) },
        else => .{ .unknown = status },
    };
}

pub fn run(allocator: std.mem.Allocator, io: anytype, options: RunOptions) RunError!RunResult {
    try refuseNulInRequest(options);
    try keepNullCloseOnExec(io);
    return std.process.run(allocator, io, options);
}

fn refuseNulInRequest(options: anytype) error{InvalidArgument}!void {
    for (options.argv) |argument| try refuseNul(argument);
    switch (options.cwd) {
        .path => |path| try refuseNul(path),
        .inherit, .dir => {},
    }
    switch (options.exe) {
        .explicit => |explicit| try refuseNul(explicit.path),
        .detect, .search, .path, .file => {},
    }
    if (options.environ_map) |map| for (map.values()) |value| try refuseNul(value);
}

fn refuseNul(bytes: []const u8) error{InvalidArgument}!void {
    if (std.mem.indexOfScalar(u8, bytes, 0) != null) return error.InvalidArgument;
}

pub fn executableDirPathAlloc(allocator: std.mem.Allocator) ExecutablePathAllocError![]u8 {
    return std.process.executableDirPathAlloc(std.Options.debug_io, allocator);
}

pub fn executablePathAlloc(allocator: std.mem.Allocator) ExecutablePathAllocError![:0]u8 {
    if (comptime native_os == .wasi) return firstArgument(allocator);
    return std.process.executablePathAlloc(std.Options.debug_io, allocator);
}

fn firstArgument(allocator: std.mem.Allocator) ExecutablePathAllocError![:0]u8 {
    const wasi = std.os.wasi;
    var count: usize = 0;
    var size: usize = 0;
    if (wasi.args_sizes_get(&count, &size) != .SUCCESS or count == 0) return error.FileNotFound;
    const pointers = try allocator.alloc([*:0]u8, count);
    defer allocator.free(pointers);
    const bytes = try allocator.alloc(u8, size);
    defer allocator.free(bytes);
    if (wasi.args_get(pointers.ptr, bytes.ptr) != .SUCCESS) return error.FileNotFound;
    return allocator.dupeSentinel(u8, std.mem.span(pointers[0]), 0);
}

pub fn exit(code: u8) noreturn {
    std.process.exit(code);
}

pub fn exitThread(code: u8) noreturn {
    if (comptime native_os != .linux) @compileError("exitThread is Linux only");
    linux.exit(code);
}

pub fn abort() noreturn {
    std.process.abort();
}

pub fn exitCode(term: Termination) i64 {
    return switch (term) {
        .exited => |code| @intCast(code),
        .signal => |sig| -@as(i64, @intCast(@backingInt(sig))),
        .stopped => |sig| -@as(i64, @intCast(@backingInt(sig))),
        .unknown => -1,
    };
}

pub fn childSignalPolicy() ChildSignalPolicy {
    return switch (native_os) {
        .windows, .wasi => .unsupported,
        .linux => .linux_syscall,
        else => .posix_host,
    };
}

pub fn processIdentityPolicy() ProcessIdentityPolicy {
    return switch (native_os) {
        .windows, .wasi, .freestanding => .unsupported,
        .linux => .linux_syscall,
        else => .posix_host,
    };
}

pub fn signalChildId(child_id: Child.Id, signal: ChildSignal) ChildSignalError!void {
    return switch (comptime childSignalPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => signalChildIdLinux(child_id, signal),
        .posix_host => signalChildIdPosix(child_id, signal),
    };
}

pub fn signalChildGroup(child_id: Child.Id, signal: ChildSignal) ChildSignalError!void {
    return switch (comptime childSignalPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => signalChildId(-child_id, signal),
        .posix_host => signalChildGroupPosix(child_id, signal),
    };
}

fn signalChildGroupPosix(child_id: Child.Id, signal: ChildSignal) ChildSignalError!void {
    signalChildId(-child_id, signal) catch |err| switch (err) {
        error.PermissionDenied => {
            if (comptime native_os != .macos) return err;
            var members: [group_census_capacity]ProcessId = undefined;
            if (sys_inspect.groupRunning(child_id, &members) catch true) return err;
        },
        else => return err,
    };
}

pub fn currentProcessId() ProcessIdentityError!ProcessId {
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => linux.getpid(),
        .posix_host => currentProcessIdPosix(),
    };
}

pub fn parentProcessId() ProcessIdentityError!ProcessId {
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => linux.getppid(),
        .posix_host => parentProcessIdPosix(),
    };
}

pub fn currentThreadId() ProcessIdentityError!ThreadId {
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => linux.gettid(),
        .posix_host => currentThreadIdPosix(),
    };
}

pub fn currentUserId() ProcessIdentityError!UserId {
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => linux.getuid(),
        .posix_host => currentUserIdPosix(),
    };
}

pub fn currentGroupId() ProcessIdentityError!GroupId {
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => linux.getgid(),
        .posix_host => currentGroupIdPosix(),
    };
}

pub fn effectiveUserId() ProcessIdentityError!UserId {
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => linux.geteuid(),
        .posix_host => effectiveUserIdPosix(),
    };
}

pub fn effectiveGroupId() ProcessIdentityError!GroupId {
    return switch (comptime processIdentityPolicy()) {
        .unsupported => error.UnsupportedPlatform,
        .linux_syscall => linux.getegid(),
        .posix_host => effectiveGroupIdPosix(),
    };
}

pub fn requestTermination(child: *Child, io: anytype) void {
    if (native_os == .windows or native_os == .wasi) {
        killAndReap(child, io);
        return;
    }

    const child_id = child.id orelse return;
    signalChildId(child_id, .terminate) catch {};
}

pub fn forceKillChildId(child_id: Child.Id) void {
    if (builtin.os.tag == .windows or builtin.os.tag == .wasi) return;
    signalChildId(child_id, .kill) catch {};
}

pub fn killAndReap(child: *Child, io: anytype) void {
    if (child.id != null) child.kill(io);
}

fn signalChildIdLinux(child_id: Child.Id, signal: ChildSignal) ChildSignalError!void {
    if (comptime native_os != .linux) return error.UnsupportedPlatform;
    return childSignalErrorFromLinuxErrno(linux.errno(linux.kill(child_id, linuxChildSignal(signal))));
}

fn signalChildIdPosix(child_id: Child.Id, signal: ChildSignal) ChildSignalError!void {
    if (comptime native_os == .windows or native_os == .wasi) return error.UnsupportedPlatform;
    posix.kill(child_id, posixChildSignal(signal)) catch |err| switch (err) {
        error.ProcessNotFound => return error.ProcessNotFound,
        error.PermissionDenied => return error.PermissionDenied,
        else => return error.SignalFailed,
    };
}

fn currentProcessIdPosix() ProcessIdentityError!ProcessId {
    if (!@hasDecl(system, "getpid") or @TypeOf(system.getpid) == void) return error.UnsupportedPlatform;
    return @intCast(system.getpid());
}

fn parentProcessIdPosix() ProcessIdentityError!ProcessId {
    if (!@hasDecl(system, "getppid") or @TypeOf(system.getppid) == void) return error.UnsupportedPlatform;
    return @intCast(system.getppid());
}

fn currentThreadIdPosix() ProcessIdentityError!ThreadId {
    if (!@hasDecl(system, "gettid") or @TypeOf(system.gettid) == void) return error.UnsupportedPlatform;
    return @intCast(system.gettid());
}

fn currentUserIdPosix() ProcessIdentityError!UserId {
    if (!@hasDecl(system, "getuid") or @TypeOf(system.getuid) == void) return error.UnsupportedPlatform;
    return @intCast(system.getuid());
}

fn currentGroupIdPosix() ProcessIdentityError!GroupId {
    if (!@hasDecl(system, "getgid") or @TypeOf(system.getgid) == void) return error.UnsupportedPlatform;
    return @intCast(system.getgid());
}

fn effectiveUserIdPosix() ProcessIdentityError!UserId {
    if (!@hasDecl(system, "geteuid") or @TypeOf(system.geteuid) == void) return error.UnsupportedPlatform;
    return @intCast(system.geteuid());
}

fn effectiveGroupIdPosix() ProcessIdentityError!GroupId {
    if (!@hasDecl(system, "getegid") or @TypeOf(system.getegid) == void) return error.UnsupportedPlatform;
    return @intCast(system.getegid());
}

fn statusToTerm(status: u32) Termination {
    return if (posix.W.IFEXITED(status))
        .{ .exited = posix.W.EXITSTATUS(status) }
    else if (posix.W.IFSIGNALED(status))
        .{ .signal = posix.W.TERMSIG(status) }
    else if (posix.W.IFSTOPPED(status))
        .{ .stopped = posix.W.STOPSIG(status) }
    else
        .{ .unknown = status };
}

fn timevalSeconds(value: @TypeOf(@as(posix.rusage, undefined).utime)) f64 {
    return @as(f64, @floatFromInt(value.sec)) + @as(f64, @floatFromInt(value.usec)) / 1_000_000.0;
}

fn timevalMicroseconds(value: @TypeOf(@as(posix.rusage, undefined).utime)) ?u64 {
    if (value.sec < 0 or value.usec < 0) return null;
    return @as(u64, @intCast(value.sec)) * std.time.us_per_s + @as(u64, @intCast(value.usec));
}

fn linuxResourceCount(value: anytype) ?u64 {
    if (comptime native_os != .linux) return null;
    return if (value >= 0) @intCast(value) else null;
}

fn linuxChildSignal(signal: ChildSignal) linux.SIG {
    return switch (signal) {
        .terminate => .TERM,
        .kill => .KILL,
        .pause_child => .STOP,
        .resume_child => .CONT,
    };
}

fn posixChildSignal(signal: ChildSignal) posix.SIG {
    return switch (signal) {
        .terminate => .TERM,
        .kill => .KILL,
        .pause_child => .STOP,
        .resume_child => .CONT,
    };
}

fn childSignalErrorFromLinuxErrno(err: linux.E) ChildSignalError!void {
    return switch (err) {
        .SUCCESS => {},
        .INVAL => error.InvalidSignal,
        .PERM => error.PermissionDenied,
        .SRCH => error.ProcessNotFound,
        else => error.SignalFailed,
    };
}

const DescriptorIsolationFixture = struct {
    results: []const DescriptorIsolationStatus,
    descriptors: [8]posix.fd_t = undefined,
    attempts: usize = 0,

    fn mark(self: *@This(), descriptor: posix.fd_t) DescriptorIsolationStatus {
        std.debug.assert(self.attempts < self.results.len);
        std.debug.assert(self.attempts < self.descriptors.len);
        const index = self.attempts;
        self.descriptors[index] = descriptor;
        self.attempts += 1;
        return self.results[index];
    }
};

fn sessionChild() noreturn {
    const pid: ProcessId = linux.getpid();
    const inherited: ProcessId = @intCast(linux.getpgid(0));
    if (inherited == pid) linux.exit_group(211);
    const first = createOwnSession() catch linux.exit_group(212);
    if (first != .created) linux.exit_group(213);
    if (@as(ProcessId, @intCast(linux.getpgid(0))) != pid) linux.exit_group(214);
    if (@as(ProcessId, @intCast(linux.getsid(0))) != pid) linux.exit_group(215);
    const second = createOwnSession() catch linux.exit_group(216);
    if (second != .already_leader) linux.exit_group(217);
    linux.exit_group(0);
}

const randomization_without_cat = 77;
const persona_uname26: usize = 0x0020000;

fn randomizationChild() noreturn {
    const before = linux.syscall1(.personality, 0xffffffff);
    if (linux.errno(linux.syscall1(.personality, (before & 0xffffffff) | persona_uname26)) != .SUCCESS) {
        linux.exit_group(221);
    }
    disableAddressRandomization() catch linux.exit_group(222);
    const persona = linux.syscall1(.personality, 0xffffffff);
    if (persona & persona_no_randomize == 0 or persona & persona_uname26 == 0) linux.exit_group(223);
    var stacks: [2]u64 = undefined;
    for (&stacks) |*stack| {
        var buffer: [4096]u8 = undefined;
        const text = catPersonaAndStat(&buffer) orelse linux.exit_group(224);
        var lines = std.mem.splitScalar(u8, text, '\n');
        const shown = std.fmt.parseUnsigned(usize, lines.next() orelse "", 16) catch linux.exit_group(225);
        if (shown & persona_no_randomize == 0 or shown & persona_uname26 == 0) linux.exit_group(226);
        const stat = lines.next() orelse linux.exit_group(227);
        const close = std.mem.lastIndexOfScalar(u8, stat, ')') orelse linux.exit_group(227);
        var fields = std.mem.tokenizeScalar(u8, stat[close + 1 ..], ' ');
        for (0..25) |_| _ = fields.next() orelse linux.exit_group(227);
        stack.* = std.fmt.parseUnsigned(u64, fields.next() orelse "", 10) catch linux.exit_group(227);
    }
    if (stacks[0] != stacks[1]) linux.exit_group(228);
    linux.exit_group(0);
}

fn catPersonaAndStat(buffer: []u8) ?[]const u8 {
    var pipe: [2]i32 = undefined;
    if (linux.errno(linux.pipe2(&pipe, .{})) != .SUCCESS) return null;
    const pid = system.fork();
    if (posix.errno(pid) != .SUCCESS) return null;
    if (pid == 0) {
        _ = linux.dup2(pipe[1], 1);
        _ = linux.close(pipe[0]);
        const argv = [_:null]?[*:0]const u8{ "/bin/cat", "/proc/self/personality", "/proc/self/stat" };
        const environment = [_:null]?[*:0]const u8{};
        const result = linux.execve(argv[0].?, &argv, &environment);
        linux.exit_group(if (linux.errno(result) == .NOENT) randomization_without_cat else 230);
    }
    _ = linux.close(pipe[1]);
    var length: usize = 0;
    while (length < buffer.len) {
        const read = linux.read(pipe[0], buffer[length..].ptr, buffer.len - length);
        if (linux.errno(read) == .INTR) continue;
        if (linux.errno(read) != .SUCCESS or read == 0) break;
        length += read;
    }
    _ = linux.close(pipe[0]);
    var status: i32 = undefined;
    while (linux.errno(linux.wait4(@intCast(pid), &status, 0, null)) == .INTR) {}
    const decoded: u32 = @bitCast(status);
    if (!linux.W.IFEXITED(decoded)) return null;
    switch (linux.W.EXITSTATUS(decoded)) {
        0 => return buffer[0..length],
        randomization_without_cat => linux.exit_group(randomization_without_cat),
        else => return null,
    }
}

fn stackLimitChild() noreturn {
    const bytes: u64 = 16 * 1024;
    const argv = [_:null]?[*:0]const u8{"/nonexistent/stack-limit-probe"};
    const environment = [_:null]?[*:0]const u8{};
    const failed = execUnderStack(argv[0].?, &argv, &environment, bytes);
    if (failed != error.ExecFailed) linux.exit_group(201);
    var read: linux.rlimit = undefined;
    if (linux.errno(linux.getrlimit(.STACK, &read)) != .SUCCESS) linux.exit_group(202);
    if (read.cur != bytes or read.max != bytes) linux.exit_group(203);
    const persona = linux.syscall1(.personality, 0xffffffff);
    if (persona & persona_no_randomize == 0) linux.exit_group(204);
    linux.exit_group(0);
}

fn padding(offset: usize, alignment: usize) usize {
    return std.mem.alignForward(usize, offset, alignment) - offset;
}

const inherited_null_script =
    "for d in /proc/$$/fd/*; do n=${d##*/}; " ++
    "[ \"$n\" -gt 2 ] && [ \"$(readlink \"$d\")\" = /dev/null ] && echo \"$n\"; done; exit 0";

fn inheritedNulls(io: std.Io, child: *Child, storage: []u8) ![]const u8 {
    defer killAndReap(child, io);
    var buffer: [64]u8 = undefined;
    var reader = child.stdout.?.readerStreaming(io, &buffer);
    const length = try reader.interface.readSliceShort(storage);
    return storage[0..length];
}

fn expectNulRefused(request: SpawnOptions) !void {
    try std.testing.expectError(error.InvalidArgument, spawn(std.testing.io, request));
    try std.testing.expectError(error.InvalidArgument, run(std.testing.allocator, std.testing.io, .{
        .exe = request.exe,
        .argv = request.argv,
        .cwd = request.cwd,
        .environ_map = request.environ_map,
    }));
    try std.testing.expectError(
        error.InvalidArgument,
        spawnWithin(std.testing.io, std.testing.allocator, request, testDeadline()),
    );
    if (comptime native_os != .linux) return;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try std.testing.expectError(
        error.InvalidArgument,
        spawnInto(std.testing.io, std.testing.allocator, request, temporary.dir.handle, testDeadline()),
    );
}

fn boundHost(stdin: posix.fd_t, report: posix.fd_t) noreturn {
    var scratch: [64]u8 = undefined;
    var pointers: [4]?[*:0]const u8 = undefined;
    const argv = [_][]const u8{ "/bin/sh", "-c", "read line" };
    const child = spawnBound(.{
        .argv = &argv,
        .directory = "/",
        .stdin = stdin,
        .scratch = &scratch,
        .pointers = &pointers,
    }) catch linux.exit_group(201);
    var bytes: [@sizeOf(ProcessId)]u8 = undefined;
    std.mem.writeInt(ProcessId, &bytes, child.id.?, .little);
    if (linux.write(report, &bytes, bytes.len) != bytes.len) linux.exit_group(202);
    linux.exit_group(0);
}

fn testDeadline() i128 {
    return time.nanoTimestamp() + 5 * std.time.ns_per_s;
}

fn stalledStart(claims: bool) !IntoStarted {
    const pipe = try intoPipe();
    const claim_page = try sys_memory.mapSharedAnonymous(@sizeOf(u32), .{ .read = true, .write = true });
    const claim: *u32 = @ptrCast(claim_page.ptr);
    claim.* = claim_open;
    const pid = system.fork();
    if (posix.errno(pid) != .SUCCESS) return error.ForkFailed;
    if (pid == 0) {
        if (claims) _ = @cmpxchgStrong(u32, claim, claim_open, claim_exec, .seq_cst, .seq_cst);
        while (true) _ = linux.pause();
    }
    _ = linux.close(pipe[1]);
    if (claims) while (@atomicLoad(u32, claim, .seq_cst) != claim_exec) time.sleepNanoseconds(std.time.ns_per_ms);
    return .{ .pid = @intCast(pid), .failure = pipe[0], .claim = claim, .stdin = null, .stdout = null, .stderr = null };
}

fn ownGroupForTest() ?sys_cgroup.Group {
    var storage: [sys_cgroup.membership_bytes_max]u8 = undefined;
    const path = switch (sys_cgroup.membership(&storage) catch return null) {
        .unified => |value| value,
        .none => return null,
    };
    var joined: [std.fs.max_path_bytes]u8 = undefined;
    const absolute = std.fmt.bufPrint(&joined, "{s}{s}", .{ sys_cgroup.mount_point, path }) catch
        return null;
    return sys_cgroup.Group.open(absolute) catch null;
}

const into_probe =
    \\echo "arg0 $(/usr/bin/tr '\0' '\n' < /proc/$$/cmdline | /usr/bin/head -n 1)"
    \\echo "cwd $(pwd -P)"
    \\echo "pgid $(/usr/bin/cut -d' ' -f5 /proc/$$/stat) self $$"
    \\for f in /proc/$$/fd/*; do printf 'fd %s %s\n' "${f##*/}" "$(/usr/bin/readlink "$f" | /usr/bin/sed 's/:\[.*//')"; done
    \\/usr/bin/env | LC_ALL=C /usr/bin/sort
;

const mask_probe = [_][]const u8{ "/usr/bin/grep", "-E", "^(SigBlk|SigIgn|SigCgt):", "/proc/self/status" };

const IntoOutcome = union(enum) {
    output: []const u8,
    failure: anyerror,
};

const IntoRoute = union(enum) {
    spawn,
    within,
    into: posix.fd_t,
};

fn runIntoCase(
    io: std.Io,
    route: IntoRoute,
    options: SpawnOptions,
    storage: []u8,
) !IntoOutcome {
    var child = (switch (route) {
        .spawn => spawn(io, options),
        .within => spawnWithin(io, std.testing.allocator, options, testDeadline()),
        .into => |group| spawnInto(io, std.testing.allocator, options, group, testDeadline()),
    }) catch |err| return .{ .failure = err };
    defer killAndReap(&child, io);
    var count: usize = 0;
    while (true) {
        if (count == storage.len) return error.ProbeOutputTooLarge;
        const rc = linux.read(child.stdout.?.handle, storage[count..].ptr, storage.len - count);
        switch (linux.errno(rc)) {
            .SUCCESS => if (rc == 0) break else {
                count += rc;
            },
            .INTR => continue,
            else => return error.ProbeReadFailed,
        }
    }
    const term = try child.wait(io);
    child.id = null;
    try std.testing.expectEqual(Termination{ .exited = 0 }, term);
    const output = storage[0..count];
    if (options.argv.ptr == &mask_probe) return .{ .output = output };
    const self_at = std.mem.indexOf(u8, output, " self ") orelse return error.ProbeShape;
    const line_end = std.mem.indexOfScalarPos(u8, output, self_at, '\n') orelse return error.ProbeShape;
    const pgid_at = std.mem.lastIndexOf(u8, output[0..self_at], "pgid ") orelse return error.ProbeShape;
    try std.testing.expectEqualStrings(
        output[self_at + " self ".len .. line_end],
        output[pgid_at + "pgid ".len .. self_at],
    );
    @memset(output[pgid_at..line_end], '_');
    return .{ .output = output };
}

const IntoCase = struct {
    name: []const u8,
    argv: []const []const u8,
    parent_path: [:0]const u8,
    child_path: ?[]const u8 = "/nonexistent-child-path",
    stdin: SpawnOptions.StdIo = .ignore,
    exe: std.process.ReplaceOptions.Exe = .detect,
    expand_arg0: std.process.ArgExpansion = .no_expand,
    inherit_dirs: []const std.Io.Dir = &.{},
    inherit_files: []const std.Io.File = &.{},
    shows: []const []const u8 = &.{},
    expected: ?anyerror = null,
    needs_execveat: bool = false,
};

const spawn_execveat = native_os == .linux and (!builtin.link_libc or (builtin.target.isGnuLibC() and
    builtin.target.os.version_range.linux.glibc.order(.{ .major = 2, .minor = 34, .patch = 0 }) != .lt));

fn expectStartsAsSpawn(group: ?posix.fd_t) !void {
    const route: IntoRoute = if (group) |descriptor| .{ .into = descriptor } else .within;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "tools");
    {
        var script = try temporary.dir.createFile(std.testing.io, "tools/probe", .{ .permissions = .fromMode(0o755) });
        defer script.close(std.testing.io);
        try script.writeStreamingAll(std.testing.io, "#!/bin/sh\n" ++ into_probe ++ "\n");
        var plain = try temporary.dir.createFile(std.testing.io, "tools/plain", .{ .permissions = .fromMode(0o644) });
        plain.close(std.testing.io);
    }
    var inherited = try temporary.dir.createFile(std.testing.io, "inherited", .{});
    defer inherited.close(std.testing.io);
    try fd.setInheritOnExec(inherited.handle);
    var sealed = try temporary.dir.createFile(std.testing.io, "sealed", .{});
    defer sealed.close(std.testing.io);
    try std.testing.expect(try fd.closeOnExec(sealed.handle));
    var tools = try temporary.dir.openDir(std.testing.io, "tools", .{});
    defer tools.close(std.testing.io);
    try std.testing.expect(try fd.closeOnExec(tools.handle));
    var plain = try temporary.dir.openFile(std.testing.io, "tools/plain", .{});
    defer plain.close(std.testing.io);
    var bin = try std.Io.Dir.openDirAbsolute(std.testing.io, "/bin", .{});
    defer bin.close(std.testing.io);
    var shell = try std.Io.Dir.openFileAbsolute(std.testing.io, "/bin/sh", .{});
    defer shell.close(std.testing.io);

    var blocked = linux.sigemptyset();
    linux.sigaddset(&blocked, linux.SIG.USR1);
    var previous_mask: linux.sigset_t = undefined;
    try std.testing.expectEqual(@as(usize, 0), linux.sigprocmask(linux.SIG.BLOCK, &blocked, &previous_mask));
    defer _ = linux.sigprocmask(linux.SIG.SETMASK, &previous_mask, null);
    const ignore: linux.Sigaction = .{ .handler = .{ .handler = linux.SIG.IGN }, .mask = linux.sigemptyset(), .flags = 0 };
    var previous_action: linux.Sigaction = undefined;
    try std.testing.expectEqual(@as(usize, 0), linux.sigaction(linux.SIG.USR2, &ignore, &previous_action));
    defer _ = linux.sigaction(linux.SIG.USR2, &previous_action, null);

    const probe = [_][]const u8{ "sh", "-c", into_probe };
    const named = [_][]const u8{ "tiny-spawn-into-named", "-c", into_probe };
    const cases = [_]IntoCase{
        .{ .name = "PATH search uses the parent's PATH", .argv = &probe, .parent_path = "/usr/bin:/bin", .shows = &.{"arg0 sh\n"} },
        .{ .name = "direct exec", .argv = &.{ "/bin/sh", "-c", into_probe }, .parent_path = "/nonexistent" },
        .{ .name = "empty PATH components", .argv = &probe, .parent_path = "::/nonexistent::/usr/bin:/bin:" },
        .{ .name = "relative PATH entry", .argv = &.{"probe"}, .parent_path = "tools" },
        .{ .name = "closed stdin", .argv = &probe, .parent_path = "/usr/bin:/bin", .stdin = .close },
        .{ .name = "parent environment", .argv = &probe, .parent_path = "/usr/bin:/bin", .child_path = null },
        .{ .name = "absent program", .argv = &.{"tiny-spawn-into-absent"}, .parent_path = "/usr/bin:/bin", .expected = error.FileNotFound },
        .{ .name = "absent path", .argv = &.{"/nonexistent/tiny-spawn-into"}, .parent_path = "/usr/bin", .expected = error.FileNotFound },
        .{ .name = "file without execute permission", .argv = &.{"tools/plain"}, .parent_path = "/usr/bin", .expected = error.AccessDenied },
        .{ .name = "PATH entry without execute permission", .argv = &.{"plain"}, .parent_path = "tools", .expected = error.AccessDenied },
        .{ .name = "expansion names the program found along PATH", .argv = &probe, .parent_path = "/nonexistent:/bin", .expand_arg0 = .expand, .shows = &.{"arg0 /bin/sh\n"} },
        .{ .name = "search follows PATH for a relative path", .argv = &.{"tools/probe"}, .parent_path = "/nonexistent:.", .exe = .search },
        .{ .name = "search does not run a relative path PATH misses", .argv = &.{"tools/probe"}, .parent_path = "/nonexistent", .exe = .search, .expected = error.FileNotFound },
        .{ .name = "search runs an absolute path", .argv = &.{ "/bin/sh", "-c", into_probe }, .parent_path = "/nonexistent", .exe = .search },
        .{ .name = "a directory exe resolves argv[0] under it", .argv = &probe, .parent_path = "/nonexistent", .exe = .{ .path = bin } },
        .{ .name = "an explicit exe runs whatever argv[0] names", .argv = &named, .parent_path = "/nonexistent", .exe = .{ .explicit = .{ .dir = bin, .path = "sh" } }, .shows = &.{"arg0 tiny-spawn-into-named\n"} },
        .{ .name = "an explicit absolute exe ignores its directory", .argv = &named, .parent_path = "/nonexistent", .exe = .{ .explicit = .{ .dir = tools, .path = "/bin/sh" } } },
        .{ .name = "an explicit exe that is absent", .argv = &named, .parent_path = "/usr/bin:/bin", .exe = .{ .explicit = .{ .dir = tools, .path = "absent" } }, .expected = error.FileNotFound },
        .{ .name = "a script under a sealed directory is out of its interpreter's reach", .argv = &.{"probe"}, .parent_path = "/nonexistent", .exe = .{ .explicit = .{ .dir = tools, .path = "probe" } }, .expected = error.FileNotFound, .needs_execveat = true },
        .{ .name = "a script under an inherited directory runs", .argv = &.{"probe"}, .parent_path = "/nonexistent", .exe = .{ .explicit = .{ .dir = tools, .path = "probe" } }, .inherit_dirs = &.{tools}, .shows = &.{"/tools\n"} },
        .{ .name = "a file exe runs the open program", .argv = &named, .parent_path = "/nonexistent", .exe = .{ .file = shell }, .shows = &.{"arg0 tiny-spawn-into-named\n"} },
        .{ .name = "a file exe without execute permission", .argv = &named, .parent_path = "/usr/bin:/bin", .exe = .{ .file = plain }, .expected = error.AccessDenied },
        .{ .name = "an inherited file reaches the child", .argv = &probe, .parent_path = "/usr/bin:/bin", .inherit_files = &.{sealed}, .shows = &.{"/sealed\n"} },
        .{ .name = "an inherited directory reaches the child", .argv = &probe, .parent_path = "/usr/bin:/bin", .inherit_dirs = &.{tools}, .shows = &.{"/tools\n"} },
    };
    const refused = for (cases) |case| {
        errdefer std.debug.print("start case ({s}): {s}\n", .{ @tagName(route), case.name });
        var path_storage: [256]u8 = undefined;
        const path_entry = try std.fmt.bufPrintSentinel(&path_storage, "PATH={s}", .{case.parent_path}, 0);
        const parent_entries = [_:null]?[*:0]const u8{ path_entry.ptr, "ZIG_PROGRESS=9", "TINY_SPAWN_INTO_PARENT=1" };
        var threaded = std.Io.Threaded.init(std.testing.allocator, .{
            .environ = .{ .block = .{ .slice = &parent_entries } },
        });
        defer threaded.deinit();
        const io = threaded.io();
        var environment = std.process.Environ.Map.init(std.testing.allocator);
        defer environment.deinit();
        if (case.child_path) |child_path| try environment.put("PATH", child_path);
        try environment.put("TINY_SPAWN_INTO_PROBE", "1");
        try environment.put("ZIG_PROGRESS", "9");
        const options: SpawnOptions = .{
            .exe = case.exe,
            .argv = case.argv,
            .cwd = .{ .dir = temporary.dir },
            .environ_map = if (case.child_path == null) null else &environment,
            .expand_arg0 = case.expand_arg0,
            .stdin = case.stdin,
            .stdout = .pipe,
            .stderr = .inherit,
            .inherit_dirs = case.inherit_dirs,
            .inherit_files = case.inherit_files,
            .pgid = 0,
        };
        var spawned_storage: [16 * 1024]u8 = undefined;
        var started_storage: [16 * 1024]u8 = undefined;
        const spawned = try runIntoCase(io, .spawn, options, &spawned_storage);
        const started = try runIntoCase(io, route, options, &started_storage);
        if (started == .failure and started.failure == error.CgroupJoinRefused) break true;
        if (case.needs_execveat and !spawn_execveat) {
            try std.testing.expectEqual(IntoOutcome{ .failure = case.expected.? }, started);
            continue;
        }
        try std.testing.expectEqualDeep(spawned, started);
        if (case.expected) |expected| {
            try std.testing.expectEqual(IntoOutcome{ .failure = expected }, spawned);
            continue;
        }
        try std.testing.expect(spawned == .output);
        const text = spawned.output;
        try std.testing.expect(std.mem.indexOf(u8, text, "ZIG_PROGRESS") == null);
        try std.testing.expect(std.mem.indexOf(u8, text, "/inherited\n") != null);
        if (case.inherit_files.len == 0) try std.testing.expect(std.mem.indexOf(u8, text, "/sealed\n") == null);
        if (case.inherit_dirs.len == 0) try std.testing.expect(std.mem.indexOf(u8, text, "/tools\n") == null);
        for (case.shows) |shown| try std.testing.expect(std.mem.indexOf(u8, text, shown) != null);
        if (case.child_path) |child_path| {
            try std.testing.expect(std.mem.indexOf(u8, text, "TINY_SPAWN_INTO_PROBE=1\n") != null);
            var expected_storage: [256]u8 = undefined;
            const expected = try std.fmt.bufPrint(&expected_storage, "\nPATH={s}\n", .{child_path});
            try std.testing.expect(std.mem.indexOf(u8, text, expected) != null);
        } else {
            try std.testing.expect(std.mem.indexOf(u8, text, "TINY_SPAWN_INTO_PARENT=1\n") != null);
        }
    } else false;
    if (refused) return error.SkipZigTest;
    var status_storage: [16 * 1024]u8 = undefined;
    const status = try readThreadStatus(&status_storage);
    const blocked_line = try statusLine(status, "SigBlk");
    const ignored_line = try statusLine(status, "SigIgn");
    try std.testing.expect(try statusSet(blocked_line) & signalBit(linux.SIG.USR1) != 0);
    try std.testing.expect(try statusSet(ignored_line) & signalBit(linux.SIG.USR2) != 0);
    const mask_options: SpawnOptions = .{ .argv = &mask_probe, .stdin = .ignore, .stdout = .pipe, .pgid = 0 };
    var spawned_storage: [4096]u8 = undefined;
    var started_storage: [4096]u8 = undefined;
    const spawned = try runIntoCase(std.testing.io, .spawn, mask_options, &spawned_storage);
    const started = try runIntoCase(std.testing.io, route, mask_options, &started_storage);
    try std.testing.expectEqualStrings(blocked_line, try statusLine(spawned.output, "SigBlk"));
    try std.testing.expectEqualStrings(ignored_line, try statusLine(spawned.output, "SigIgn"));
    try std.testing.expectEqualStrings(spawned.output, started.output);
}

fn readThreadStatus(storage: []u8) ![]const u8 {
    const opened = linux.open("/proc/thread-self/status", .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return error.ProbeReadFailed;
    const descriptor: linux.fd_t = @intCast(opened);
    defer _ = linux.close(descriptor);
    var count: usize = 0;
    while (true) {
        if (count == storage.len) return error.ProbeOutputTooLarge;
        const rc = linux.read(descriptor, storage[count..].ptr, storage.len - count);
        switch (linux.errno(rc)) {
            .SUCCESS => if (rc == 0) break else {
                count += rc;
            },
            .INTR => continue,
            else => return error.ProbeReadFailed,
        }
    }
    return storage[0..count];
}

fn statusLine(status: []const u8, comptime field: []const u8) ![]const u8 {
    var lines = std.mem.splitScalar(u8, status, '\n');
    while (lines.next()) |line| {
        if (std.mem.startsWith(u8, line, field ++ ":\t")) return line;
    }
    return error.ProbeShape;
}

fn statusSet(line: []const u8) !u64 {
    const tab = std.mem.indexOfScalar(u8, line, '\t') orelse return error.ProbeShape;
    return std.fmt.parseUnsigned(u64, line[tab + 1 ..], 16);
}

fn signalBit(signal: linux.SIG) u64 {
    return @as(u64, 1) << @intCast(@backingInt(signal) - 1);
}

fn placeOverCwd(reserved: ?posix.fd_t) !void {
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    var path_storage: [std.fs.max_path_bytes]u8 = undefined;
    const length = try temporary.dir.realPath(std.testing.io, &path_storage);
    const program = "placed program bytes";
    const memory = try fd.sealedMemory("placement-cwd-test", program);
    defer fd.close(memory);
    if (reserved) |descriptor| fd.close(descriptor);
    const target = try fd.duplicateAtLeast(temporary.dir.handle, reserved orelse 200);
    defer fd.close(target);
    if (reserved) |descriptor| try std.testing.expectEqual(descriptor, target);
    var number_storage: [16]u8 = undefined;
    const number = try std.fmt.bufPrint(&number_storage, "{d}", .{target});
    var child = try spawnWithinPlaced(std.testing.io, std.testing.allocator, .{
        .argv = &.{ "sh", "-c", "pwd -P; cat /dev/fd/$0", number },
        .cwd = .{ .dir = .{ .handle = target } },
        .stdin = .ignore,
        .stdout = .pipe,
    }, testDeadline(), .{ .source = memory, .target = target });
    defer killAndReap(&child, std.testing.io);
    var storage: [std.fs.max_path_bytes + 64]u8 = undefined;
    var count: usize = 0;
    while (true) {
        const rc = linux.read(child.stdout.?.handle, storage[count..].ptr, storage.len - count);
        if (linux.errno(rc) != .SUCCESS or rc == 0) break;
        count += rc;
    }
    var expected_storage: [std.fs.max_path_bytes + 64]u8 = undefined;
    const expected = try std.fmt.bufPrint(&expected_storage, "{s}\n{s}", .{
        path_storage[0..length],
        program,
    });
    try std.testing.expectEqualStrings(expected, storage[0..count]);
}

fn placedOutput(placement: Placement, storage: []u8) ![]const u8 {
    var path_storage: [32]u8 = undefined;
    const path = try std.fmt.bufPrint(&path_storage, "/dev/fd/{d}", .{placement.target});
    var child = try spawnWithinPlaced(std.testing.io, std.testing.allocator, .{
        .argv = &.{ "cat", path },
        .stdin = .ignore,
        .stdout = .pipe,
    }, testDeadline(), placement);
    defer killAndReap(&child, std.testing.io);
    var count: usize = 0;
    while (count < storage.len) {
        const rc = linux.read(child.stdout.?.handle, storage[count..].ptr, storage.len - count);
        if (linux.errno(rc) != .SUCCESS or rc == 0) break;
        count += rc;
    }
    return storage[0..count];
}

fn lowestFree(open: posix.fd_t, rank: usize) !posix.fd_t {
    var held: [8]posix.fd_t = undefined;
    std.debug.assert(rank < held.len);
    var count: usize = 0;
    defer for (held[0..count]) |descriptor| fd.close(descriptor);
    while (count <= rank) : (count += 1) held[count] = try fd.duplicate(open);
    return held[rank];
}
