const std = @import("std");
const sys = @import("sys");

const abi = @import("abi.zig");
const debug_info = @import("debug.zig");
const experiment = @import("experiment.zig");
const profile = @import("profile.zig");
const profiler = @import("profiler.zig");
const sampler = @import("sampler.zig");
const signals = @import("signals.zig");
const thread = @import("thread.zig");

const CounterKind = abi.CounterKind;
const Counter = abi.Counter;
const ExperimentStepOptions = profiler.ExperimentStepOptions;
const ExperimentStepResult = profiler.ExperimentStepResult;
const Profiler = profiler.Profiler;

const ActiveProfiler = struct {
    allocator: std.mem.Allocator,
    instance: *Profiler,
};

const TrackedThread = struct {
    state: thread.Thread = .{},
    sampler_started: bool = false,
    next: ?*TrackedThread = null,
    prev: ?*TrackedThread = null,
};

pub const RuntimeOptions = struct {
    sampler_options: sampler.Options = .{},
    install_signal_handler: bool = true,
    start_current_thread: bool = true,
    observe_threads: bool = true,
    profile_writer: ?*std.Io.Writer = null,
    start_experiment_worker: bool = false,
    experiment_step_options: ExperimentStepOptions = .{},
    experiment_duration_ns: ?u64 = null,
    source_scope: debug_info.Scope = .{},
    resolve_sample_locations: bool = false,
};

pub const Runtime = struct {
    allocator: ?std.mem.Allocator = null,
    profiler: Profiler = .{},
    profile_writer: ?*std.Io.Writer = null,
    profile_writer_mutex: sys.thread.Mutex = .{},
    source_scope: debug_info.Scope = .{},
    resolve_sample_locations: bool = false,
    sampler_options: sampler.Options = .{},
    sample_worker_threads: bool = false,
    generation: u64 = 0,
    profiler_generation: u64 = 0,
    runtime_start_ns: u64 = 0,
    sampling_handler: ?signals.Installed = null,
    sample_thread: ?*thread.Thread = null,
    threads_mutex: sys.thread.Mutex = .{},
    tracked_threads: ?*TrackedThread = null,
    retired_lost_samples: std.atomic.Value(u64) = .init(0),
    retired_loss_supported: std.atomic.Value(bool) = .init(false),
    thread_observe_sink: sys.thread.observe.Sink = undefined,
    thread_observe_session: ?sys.thread.observe.Session = null,
    experiment_worker: ?sys.thread.JoinHandle = null,
    experiment_worker_running: std.atomic.Value(bool) = .init(false),
    experiment_worker_error: ?anyerror = null,
    experiment_worker_options: ExperimentStepOptions = .{},
    profiler_installed: bool = false,
    current_thread_started: bool = false,

    pub fn start(self: *Runtime, allocator: std.mem.Allocator, options: RuntimeOptions) !void {
        if (self.profiler_installed) return error.RuntimeAlreadyStarted;

        self.allocator = allocator;
        self.runtime_start_ns = timestampNs();
        self.source_scope = options.source_scope;
        self.resolve_sample_locations = options.resolve_sample_locations;
        self.sampler_options = options.sampler_options;
        self.sample_worker_threads = options.start_current_thread;
        self.retired_lost_samples.store(0, .release);
        self.retired_loss_supported.store(false, .release);
        self.generation = next_runtime_generation.fetchAdd(1, .acq_rel);
        active_runtime_generation.store(self.generation, .release);
        errdefer self.shutdown();

        installProfilerInternal(allocator, &self.profiler, false);
        self.profiler_installed = true;
        self.profiler_generation = active_profiler_generation.load(.acquire);

        if (options.install_signal_handler) {
            self.sampling_handler = installSamplingHandler();
        }

        if (options.start_current_thread) {
            current_thread = try thread.Thread.openAndStartCurrent(options.sampler_options);
            self.sample_thread = &current_thread;
            self.current_thread_started = true;
        }

        if (options.experiment_duration_ns) |duration_ns| {
            self.profiler.experiment_duration_ns = duration_ns;
        }

        if (options.observe_threads) {
            self.thread_observe_sink = .{
                .context = self,
                .onSpawnPrepare = onThreadSpawnPrepare,
                .onSpawnStart = onThreadSpawnStart,
                .onSpawnExit = onThreadSpawnExit,
                .onPreBlock = onThreadPreBlock,
                .onPostBlock = onThreadPostBlock,
                .onProgressNamed = onThreadProgressNamed,
                .onBegin = onThreadBegin,
                .onEnd = onThreadEnd,
            };
            self.thread_observe_session = try sys.thread.observe.install(&self.thread_observe_sink);
        }

        if (options.profile_writer) |writer| {
            try self.profiler.writeStartup(writer, self.runtime_start_ns);
            self.profile_writer = writer;
        }

        if (options.start_experiment_worker) {
            if (self.profile_writer == null) return error.ProfileWriterUnavailable;
            try self.startExperimentWorker(options.experiment_step_options);
        }
    }

    pub fn startIfAvailable(self: *Runtime, allocator: std.mem.Allocator, options: RuntimeOptions) !bool {
        self.start(allocator, options) catch |err| {
            if (runtimeUnavailable(err)) return false;
            return err;
        };
        return true;
    }

    pub fn runExperimentStep(self: *Runtime, options: ExperimentStepOptions) !ExperimentStepResult {
        return self.runExperimentStepWithWait(options, waitNs, true);
    }

    fn runExperimentStepWithWait(
        self: *Runtime,
        options: ExperimentStepOptions,
        wait_fn: sampler.WaitFn,
        drain_current_thread: bool,
    ) !ExperimentStepResult {
        const allocator = self.allocator orelse return error.RuntimeNotStarted;
        const writer = self.profile_writer orelse return error.ProfileWriterUnavailable;

        if (drain_current_thread and self.current_thread_started) {
            _ = try current_thread.processDefault(&self.profiler, waitNs);
        }

        var guard = sys.thread.observe.suppress();
        defer guard.deinit();
        self.profile_writer_mutex.lock();
        defer self.profile_writer_mutex.unlock();

        const result = try self.profiler.runExperimentStep(allocator, writer, options, wait_fn);
        if (result.emitted) try writer.flush();
        return result;
    }

    pub fn stop(self: *Runtime) !void {
        var first_error: ?anyerror = null;
        var loss_counter: profile.LossCounter = .unsupported;
        var terminal_status: profile.TerminalStatus = .not_started;

        if (self.thread_observe_session) |*session| {
            session.deinit();
            self.thread_observe_session = null;
        }

        self.stopExperimentWorker() catch |err| rememberRuntimeError(&first_error, err);

        if (self.current_thread_started) {
            var stopped = true;
            current_thread.sampler.stop() catch |err| {
                stopped = false;
                rememberRuntimeError(&first_error, err);
            };
            var drained = true;
            _ = self.drainThread(&current_thread) catch |err| failed: {
                drained = false;
                rememberRuntimeError(&first_error, err);
                break :failed 0;
            };
            terminal_status = if (!drained)
                .drain_failed
            else if (!stopped)
                .stop_failed
            else
                .complete;
            loss_counter = profileLossCounter(current_thread.sampler.readLossCounter());
            current_thread.close();
            current_thread = .{};
            self.sample_thread = null;
            self.current_thread_started = false;
        }

        if (self.sampling_handler) |*handler| {
            handler.restore();
            self.sampling_handler = null;
        }

        if (self.profiler_installed) {
            uninstallProfiler(&self.profiler);
            self.profiler_installed = false;
            self.profiler_generation = 0;
        }

        if (self.generation != 0) {
            _ = active_runtime_generation.cmpxchgStrong(self.generation, 0, .acq_rel, .acquire);
            self.generation = 0;
        }

        self.cleanupTrackedThreads(&first_error);
        loss_counter = combineLossCounter(
            loss_counter,
            self.retired_loss_supported.load(.acquire),
            self.retired_lost_samples.load(.acquire),
        );

        if (self.profile_writer) |writer| {
            if (self.allocator) |allocator| {
                var guard = sys.thread.observe.suppress();
                defer guard.deinit();
                self.profile_writer_mutex.lock();
                defer self.profile_writer_mutex.unlock();
                self.profiler.writeRuntimeAndSamples(
                    allocator,
                    writer,
                    elapsedSinceNs(self.runtime_start_ns),
                    loss_counter,
                    terminal_status,
                ) catch |err| rememberRuntimeError(&first_error, err);
                writer.flush() catch |err| rememberRuntimeError(&first_error, err);
            }
            self.profile_writer = null;
        }

        if (self.allocator) |allocator| {
            self.profiler.deinit(allocator);
            self.allocator = null;
        }

        self.runtime_start_ns = 0;
        self.source_scope = .{};
        self.resolve_sample_locations = false;
        self.sampler_options = .{};
        self.sample_worker_threads = false;
        self.retired_lost_samples.store(0, .release);
        self.retired_loss_supported.store(false, .release);

        if (first_error) |err| return err;
    }

    pub fn shutdown(self: *Runtime) void {
        self.stop() catch {};
    }

    fn startExperimentWorker(self: *Runtime, options: ExperimentStepOptions) !void {
        if (self.experiment_worker != null) return error.ExperimentWorkerAlreadyStarted;

        self.experiment_worker_options = options;
        self.experiment_worker_error = null;
        self.experiment_worker_running.store(true, .release);
        errdefer self.experiment_worker_running.store(false, .release);
        var guard = sys.thread.observe.suppress();
        defer guard.deinit();
        self.experiment_worker = try sys.thread.spawn(experimentWorkerMain, .{self});
    }

    fn stopExperimentWorker(self: *Runtime) !void {
        if (self.experiment_worker) |worker| {
            self.experiment_worker_running.store(false, .release);
            worker.join();
            self.experiment_worker = null;
        } else {
            self.experiment_worker_running.store(false, .release);
        }

        if (self.experiment_worker_error) |err| {
            self.experiment_worker_error = null;
            return err;
        }
    }

    fn runExperimentWorkerStepWithWait(
        self: *Runtime,
        prng: *std.Random.DefaultPrng,
        wait_fn: sampler.WaitFn,
    ) !ExperimentStepResult {
        var options = self.experiment_worker_options;
        options.running = &self.experiment_worker_running;
        if (options.fixed_speedup_percent == null) {
            const draw_value = prng.random().intRangeAtMost(u64, 0, experiment.Draw.maxDraw());
            options.draw = try experiment.Draw.init(draw_value);
        }
        return self.runExperimentStepWithWait(options, wait_fn, false);
    }

    fn drainThread(self: *Runtime, target: *thread.Thread) !usize {
        if (self.resolve_sample_locations) {
            if (self.allocator) |allocator| {
                return target.drainResolvedDefault(&self.profiler, allocator, self.source_scope);
            }
        }
        return target.drainDefault(&self.profiler);
    }

    fn drainSampleThread(self: *Runtime) !usize {
        if (!self.resolve_sample_locations) return 0;
        const allocator = self.allocator orelse return 0;
        var total: usize = 0;
        if (self.sample_thread) |sample_thread| {
            total += try sample_thread.drainResolvedDefault(&self.profiler, allocator, self.source_scope);
        }
        var guard = sys.thread.observe.suppress();
        defer guard.deinit();
        self.threads_mutex.lock();
        defer self.threads_mutex.unlock();
        var cursor = self.tracked_threads;
        while (cursor) |node| : (cursor = node.next) {
            if (!node.sampler_started) continue;
            total += try node.state.drainResolvedDefault(&self.profiler, allocator, self.source_scope);
        }
        return total;
    }

    fn cleanupTrackedThreads(self: *Runtime, first_error: *?anyerror) void {
        var guard = sys.thread.observe.suppress();
        defer guard.deinit();
        self.threads_mutex.lock();
        var head = self.tracked_threads;
        self.tracked_threads = null;
        self.threads_mutex.unlock();

        while (head) |node| {
            head = node.next;
            if (node.sampler_started) {
                node.state.sampler.stop() catch |err| rememberRuntimeError(first_error, err);
                _ = self.drainThread(&node.state) catch |err| failed: {
                    rememberRuntimeError(first_error, err);
                    break :failed 0;
                };
                self.recordRetiredLoss(node.state.sampler.readLossCounter());
            }
            node.state.close();
            if (self.allocator) |allocator| allocator.destroy(node);
        }
    }

    fn recordRetiredLoss(self: *Runtime, counter: sampler.LossCounter) void {
        switch (counter) {
            .available => |value| {
                self.retired_loss_supported.store(true, .release);
                _ = self.retired_lost_samples.fetchAdd(value, .monotonic);
            },
            else => {},
        }
    }

    fn linkTrackedThread(self: *Runtime, node: *TrackedThread) void {
        self.threads_mutex.lock();
        defer self.threads_mutex.unlock();
        node.prev = null;
        node.next = self.tracked_threads;
        if (self.tracked_threads) |existing| existing.prev = node;
        self.tracked_threads = node;
    }

    fn unlinkTrackedThread(self: *Runtime, node: *TrackedThread) void {
        self.threads_mutex.lock();
        defer self.threads_mutex.unlock();
        if (node.prev) |prev| {
            prev.next = node.next;
        } else if (self.tracked_threads == node) {
            self.tracked_threads = node.next;
        }
        if (node.next) |next| next.prev = node.prev;
        node.prev = null;
        node.next = null;
    }

    fn onThreadSpawnPrepare(_: *anyopaque) u64 {
        return currentThread().delay_state.localDelay();
    }

    fn onThreadSpawnStart(context: *anyopaque, parent_delay_ns: u64) void {
        const self: *Runtime = @ptrCast(@alignCast(context));
        const allocator = self.allocator orelse return;
        const node = allocator.create(TrackedThread) catch return;
        node.* = .{};
        self.profiler.delays.inheritDelay(&node.state.delay_state, parent_delay_ns);
        if (self.sample_worker_threads) {
            if (thread.Thread.openAndStartCurrent(self.sampler_options)) |opened| {
                node.state.sampler = opened.sampler;
                node.sampler_started = true;
            } else |_| {}
        }
        self.linkTrackedThread(node);
        current_worker = node;
        current_worker_generation = self.generation;
    }

    fn onThreadSpawnExit(context: *anyopaque) void {
        const self: *Runtime = @ptrCast(@alignCast(context));
        if (current_worker_generation != self.generation) return;
        const node = current_worker orelse return;
        current_worker = null;
        current_worker_generation = 0;

        if (node.sampler_started) {
            node.state.sampler.stop() catch {};
        }
        self.unlinkTrackedThread(node);
        if (node.sampler_started) {
            _ = self.drainThread(&node.state) catch {};
            self.recordRetiredLoss(node.state.sampler.readLossCounter());
        }
        node.state.close();
        if (self.allocator) |allocator| allocator.destroy(node);
    }

    fn onThreadPreBlock(context: *anyopaque) void {
        const self: *Runtime = @ptrCast(@alignCast(context));
        self.profiler.preBlock(&currentThread().delay_state);
    }

    fn onThreadPostBlock(context: *anyopaque) void {
        const self: *Runtime = @ptrCast(@alignCast(context));
        self.profiler.postBlock(&currentThread().delay_state, true);
    }

    fn onThreadProgressNamed(context: *anyopaque, name: []const u8) void {
        const self: *Runtime = @ptrCast(@alignCast(context));
        self.recordObservedCounter(.throughput, name);
    }

    fn onThreadBegin(context: *anyopaque, name: []const u8) void {
        const self: *Runtime = @ptrCast(@alignCast(context));
        self.recordObservedCounter(.begin, name);
    }

    fn onThreadEnd(context: *anyopaque, name: []const u8) void {
        const self: *Runtime = @ptrCast(@alignCast(context));
        self.recordObservedCounter(.end, name);
    }

    fn recordObservedCounter(self: *Runtime, kind: CounterKind, name: []const u8) void {
        const allocator = self.allocator orelse return;
        incrementRuntimeCounter(&self.profiler, allocator, self.profiler_generation, kind, name);
    }
};

pub fn runtimeUnavailable(err: anyerror) bool {
    return sampler.unavailable(err);
}

pub fn profilerPresent() bool {
    return activeProfilerPresent();
}

pub fn installSamplingHandler() signals.Installed {
    return signals.installSampleHandler(sampleSignalHandler);
}

pub fn installProfiler(allocator: std.mem.Allocator, instance: *Profiler) void {
    installProfilerInternal(allocator, instance, true);
}

fn installProfilerInternal(
    allocator: std.mem.Allocator,
    instance: *Profiler,
    install_observe_sink: bool,
) void {
    {
        var guard = sys.thread.observe.suppress();
        defer guard.deinit();
        active_profiler_mutex.lock();
        defer active_profiler_mutex.unlock();
        active_profiler = .{
            .allocator = allocator,
            .instance = instance,
        };
        _ = active_profiler_generation.fetchAdd(1, .release);
        active_profiler_signal.store(@intFromPtr(instance), .release);
    }
    if (install_observe_sink and !sys.thread.observe.suppressed()) {
        if (sys.thread.observe.install(&profiler_observe_sink)) |session| {
            var guard = sys.thread.observe.suppress();
            defer guard.deinit();
            active_profiler_mutex.lock();
            defer active_profiler_mutex.unlock();
            profiler_observe_session = session;
            profiler_observe_owner = instance;
        } else |_| {}
    }
}

pub fn uninstallProfiler(instance: *Profiler) void {
    var owned_session: ?sys.thread.observe.Session = null;
    {
        var guard = sys.thread.observe.suppress();
        defer guard.deinit();
        active_profiler_mutex.lock();
        defer active_profiler_mutex.unlock();
        if (profiler_observe_owner == instance) {
            owned_session = profiler_observe_session;
            profiler_observe_session = null;
            profiler_observe_owner = null;
        }
    }
    if (owned_session) |*session| {
        session.deinit();
    }
    var guard = sys.thread.observe.suppress();
    defer guard.deinit();
    active_profiler_mutex.lock();
    defer active_profiler_mutex.unlock();
    if (active_profiler) |active| {
        if (active.instance == instance) {
            active_profiler_signal.store(0, .release);
            _ = active_profiler_generation.fetchAdd(1, .release);
            active_profiler = null;
        }
    }
}

pub fn recordProgressNamed(name: []const u8) void {
    incrementActiveRuntime(.throughput, name);
}

pub fn recordBegin(name: []const u8) void {
    incrementActiveRuntime(.begin, name);
}

pub fn recordEnd(name: []const u8) void {
    incrementActiveRuntime(.end, name);
}

pub inline fn progress(comptime src: std.builtin.SourceLocation) void {
    progressNamed(std.fmt.comptimePrint("{s}:{d}", .{ src.file, src.line }));
}

pub inline fn progressNamed(comptime name: []const u8) void {
    increment(.throughput, name);
}

pub inline fn begin(comptime name: []const u8) void {
    increment(.begin, name);
}

pub inline fn end(comptime name: []const u8) void {
    increment(.end, name);
}

pub fn Scope(comptime name: []const u8) type {
    return struct {
        pub inline fn init() @This() {
            begin(name);
            return .{};
        }

        pub inline fn end(_: @This()) void {
            module.end(name);
        }
    };
}

pub inline fn scope(comptime name: []const u8) Scope(name) {
    return Scope(name).init();
}

pub inline fn preBlock() void {
    _ = activePreBlock();
}

pub inline fn catchUp() void {
    _ = activeCatchUp();
}

pub inline fn postBlock(skip_delays: bool) void {
    _ = activePostBlock(skip_delays);
}

const module = @This();

inline fn increment(comptime kind: CounterKind, comptime name: []const u8) void {
    if (counterFor(kind, name)) |counter| {
        _ = @atomicRmw(usize, &counter.count, .Add, 1, .monotonic);
        checkDelaysAtProgressPoint();
    }
}

fn counterFor(comptime kind: CounterKind, comptime name: []const u8) ?*Counter {
    comptime validateName(name);

    return activeCounter(kind, name);
}

const CounterSlot = struct {
    kind: CounterKind,
    name: []const u8,
    generation: std.atomic.Value(u64) = .init(0),
    counter: std.atomic.Value(?*Counter) = .init(null),
};

fn counterSlot(comptime kind: CounterKind, comptime name: []const u8) *CounterSlot {
    const Storage = struct {
        var slot: CounterSlot = .{ .kind = kind, .name = name };
    };
    return &Storage.slot;
}

fn activeCounter(comptime kind: CounterKind, comptime name: []const u8) ?*Counter {
    if (active_profiler_signal.load(.acquire) == 0) return null;
    const slot = counterSlot(kind, name);
    const generation = active_profiler_generation.load(.acquire);
    if (slot.generation.load(.acquire) == generation) return slot.counter.load(.monotonic);
    return resolveCounter(slot);
}

fn resolveCounter(slot: *CounterSlot) ?*Counter {
    var guard = sys.thread.observe.suppress();
    defer guard.deinit();
    active_profiler_mutex.lock();
    defer active_profiler_mutex.unlock();

    const active = active_profiler orelse return null;
    const instance = active.instance;
    const resolved = instance.getCounter(active.allocator, slot.kind, slot.name) catch return null;
    slot.counter.store(resolved, .monotonic);
    slot.generation.store(active_profiler_generation.load(.monotonic), .release);
    return resolved;
}

fn activeProfilerPresent() bool {
    if (active_profiler_signal.load(.acquire) == 0) return false;
    var guard = sys.thread.observe.suppress();
    defer guard.deinit();
    active_profiler_mutex.lock();
    defer active_profiler_mutex.unlock();
    return active_profiler != null;
}

fn activePreBlock() bool {
    const instance = activeProfilerInstance() orelse return false;
    instance.preBlock(&currentThread().delay_state);
    return true;
}

fn activeCatchUp() bool {
    const instance = activeProfilerInstance() orelse return false;
    _ = instance.catchUp(&currentThread().delay_state, waitNs);
    return true;
}

fn activePostBlock(skip_delays: bool) bool {
    const instance = activeProfilerInstance() orelse return false;
    instance.postBlock(&currentThread().delay_state, skip_delays);
    return true;
}

fn activeProfilerInstance() ?*Profiler {
    if (active_profiler_signal.load(.acquire) == 0) return null;
    var guard = sys.thread.observe.suppress();
    defer guard.deinit();
    active_profiler_mutex.lock();
    defer active_profiler_mutex.unlock();
    const active = active_profiler orelse return null;
    return active.instance;
}

fn activeProfilerForSignal() ?*Profiler {
    const address = active_profiler_signal.load(.acquire);
    if (address == 0) return null;
    return @ptrFromInt(address);
}

fn sampleSignalHandler(_: signals.Signal, _: *const signals.SignalInfo, _: ?*anyopaque) callconv(.c) void {
    const instance = activeProfilerForSignal() orelse return;
    _ = currentThread().processDefault(instance, waitNs) catch {};
}

fn validateName(comptime name: []const u8) void {
    if (std.mem.indexOfScalar(u8, name, 0) != null) {
        @compileError("coz progress point names must not contain NUL bytes");
    }
}

const runtime_counter_cache_size = 32;

const RuntimeCounterCacheEntry = struct {
    generation: u64 = 0,
    kind: CounterKind = .throughput,
    owned_name: []const u8 = &.{},
    counter: ?*Counter = null,
};

const ResolvedRuntimeCounter = struct {
    counter: *Counter,
    owned_name: []const u8,
};

fn runtimeCounterSlotIndex(kind: CounterKind, name: []const u8) usize {
    const seed: u64 = switch (kind) {
        .throughput => 1,
        .begin => 2,
        .end => 3,
    };
    const hash = std.hash.Wyhash.hash(seed, name);
    return @as(usize, @truncate(hash)) & (runtime_counter_cache_size - 1);
}

fn resolveRuntimeCounter(
    instance: *Profiler,
    allocator: std.mem.Allocator,
    kind: CounterKind,
    name: []const u8,
) !ResolvedRuntimeCounter {
    return switch (kind) {
        .throughput => blk: {
            const pt = try instance.registry.getThroughputPoint(allocator, name);
            break :blk .{ .counter = pt.counterStruct(), .owned_name = pt.name };
        },
        .begin => blk: {
            const pt = try instance.registry.getLatencyPoint(allocator, name);
            break :blk .{ .counter = pt.beginCounterStruct(), .owned_name = pt.name };
        },
        .end => blk: {
            const pt = try instance.registry.getLatencyPoint(allocator, name);
            break :blk .{ .counter = pt.endCounterStruct(), .owned_name = pt.name };
        },
    };
}

fn incrementRuntimeCounter(
    instance: *Profiler,
    allocator: std.mem.Allocator,
    generation: u64,
    kind: CounterKind,
    name: []const u8,
) void {
    if (generation == 0) return;
    if (std.mem.indexOfScalar(u8, name, 0) != null) return;

    const slot_index = runtimeCounterSlotIndex(kind, name);
    const entry = &runtime_counter_cache[slot_index];
    const counter: *Counter = if (entry.generation == generation and
        entry.kind == kind and
        entry.counter != null and
        std.mem.eql(u8, entry.owned_name, name))
        entry.counter.?
    else blk: {
        const resolved = resolveRuntimeCounter(instance, allocator, kind, name) catch return;
        entry.* = .{
            .generation = generation,
            .kind = kind,
            .owned_name = resolved.owned_name,
            .counter = resolved.counter,
        };
        break :blk resolved.counter;
    };

    _ = @atomicRmw(usize, &counter.count, .Add, 1, .monotonic);
    _ = instance.catchUp(&currentThread().delay_state, waitNs);
}

fn incrementActiveRuntime(kind: CounterKind, name: []const u8) void {
    if (active_profiler_signal.load(.acquire) == 0) return;
    if (std.mem.indexOfScalar(u8, name, 0) != null) return;

    const generation = active_profiler_generation.load(.acquire);
    const slot_index = runtimeCounterSlotIndex(kind, name);
    const entry = &runtime_counter_cache[slot_index];
    if (entry.generation == generation and
        entry.kind == kind and
        entry.counter != null and
        std.mem.eql(u8, entry.owned_name, name))
    {
        _ = @atomicRmw(usize, &entry.counter.?.count, .Add, 1, .monotonic);
        checkDelaysAtProgressPoint();
        return;
    }

    var guard = sys.thread.observe.suppress();
    defer guard.deinit();
    active_profiler_mutex.lock();
    const active = active_profiler orelse {
        active_profiler_mutex.unlock();
        return;
    };
    const resolved_gen = active_profiler_generation.load(.monotonic);
    const resolved = resolveRuntimeCounter(active.instance, active.allocator, kind, name) catch {
        active_profiler_mutex.unlock();
        return;
    };
    active_profiler_mutex.unlock();

    entry.* = .{
        .generation = resolved_gen,
        .kind = kind,
        .owned_name = resolved.owned_name,
        .counter = resolved.counter,
    };
    _ = @atomicRmw(usize, &resolved.counter.count, .Add, 1, .monotonic);
    checkDelaysAtProgressPoint();
}

fn onProfilerProgressNamed(_: *anyopaque, name: []const u8) void {
    incrementActiveRuntime(.throughput, name);
}

fn onProfilerBegin(_: *anyopaque, name: []const u8) void {
    incrementActiveRuntime(.begin, name);
}

fn onProfilerEnd(_: *anyopaque, name: []const u8) void {
    incrementActiveRuntime(.end, name);
}

var profiler_observe_sentinel: u8 = 0;
const profiler_observe_sink: sys.thread.observe.Sink = .{
    .context = &profiler_observe_sentinel,
    .onProgressNamed = onProfilerProgressNamed,
    .onBegin = onProfilerBegin,
    .onEnd = onProfilerEnd,
};
var profiler_observe_session: ?sys.thread.observe.Session = null;
var profiler_observe_owner: ?*Profiler = null;

inline fn checkDelaysAtProgressPoint() void {
    const instance = activeProfilerForSignal() orelse return;
    _ = instance.catchUp(&currentThread().delay_state, waitNs);
}

fn waitNs(ns: u64) u64 {
    const start = sys.time.nanoTimestamp();
    sys.time.sleepNanoseconds(ns);
    const finish = sys.time.nanoTimestamp();
    if (finish <= start) return 0;
    const elapsed = finish - start;
    if (elapsed > std.math.maxInt(u64)) return std.math.maxInt(u64);
    return @intCast(elapsed);
}

fn timestampNs() u64 {
    const now = sys.time.nanoTimestamp();
    if (now <= 0) return 0;
    if (now > std.math.maxInt(u64)) return std.math.maxInt(u64);
    return @intCast(now);
}

fn elapsedSinceNs(start_ns: u64) u64 {
    return timestampNs() -| start_ns;
}

fn rememberRuntimeError(first_error: *?anyerror, err: anyerror) void {
    if (first_error.* == null) first_error.* = err;
}

fn profileLossCounter(counter: sampler.LossCounter) profile.LossCounter {
    return switch (counter) {
        .available => |value| .{ .available = value },
        .unsupported => .unsupported,
        .read_failed => .read_failed,
    };
}

fn combineLossCounter(base: profile.LossCounter, retired_supported: bool, retired_lost: u64) profile.LossCounter {
    if (!retired_supported) return base;
    return switch (base) {
        .available => |value| .{ .available = value +| retired_lost },
        .unsupported => .{ .available = retired_lost },
        .read_failed => .read_failed,
    };
}

fn currentThread() *thread.Thread {
    const active_gen = active_runtime_generation.load(.acquire);
    if (active_gen != 0 and current_worker_generation == active_gen) {
        if (current_worker) |worker| return &worker.state;
    }
    return &current_thread;
}

fn experimentWorkerMain(runtime: *Runtime) void {
    var guard = sys.thread.observe.suppress();
    defer guard.deinit();
    experiment_worker_runtime = runtime;
    defer experiment_worker_runtime = null;

    var prng = std.Random.DefaultPrng.init(experimentWorkerSeed(runtime));
    while (runtime.experiment_worker_running.load(.acquire)) {
        _ = runtime.drainSampleThread() catch |err| {
            runtime.experiment_worker_error = err;
            runtime.experiment_worker_running.store(false, .release);
            break;
        };
        _ = runtime.runExperimentWorkerStepWithWait(&prng, experimentWorkerWait) catch |err| {
            runtime.experiment_worker_error = err;
            runtime.experiment_worker_running.store(false, .release);
            break;
        };
        _ = waitWhileRunning(&runtime.experiment_worker_running, experiment.experiment_cool_off_time_ns, experimentWorkerWait);
    }
}

fn experimentWorkerWait(ns: u64) u64 {
    const elapsed_ns = waitNs(ns);
    if (experiment_worker_runtime) |runtime| {
        _ = runtime.drainSampleThread() catch |err| {
            runtime.experiment_worker_error = err;
            runtime.experiment_worker_running.store(false, .release);
        };
    }
    return elapsed_ns;
}

fn waitWhileRunning(running: *std.atomic.Value(bool), duration_ns: u64, wait_fn: sampler.WaitFn) u64 {
    var elapsed_ns: u64 = 0;
    while (elapsed_ns < duration_ns and running.load(.acquire)) {
        const remaining_ns = duration_ns - elapsed_ns;
        const interval_ns = @min(remaining_ns, experiment.experiment_cool_off_time_ns);
        const waited_ns = wait_fn(interval_ns);
        elapsed_ns +|= if (waited_ns == 0 and interval_ns != 0) interval_ns else waited_ns;
    }
    return elapsed_ns;
}

fn experimentWorkerSeed(self: *Runtime) u64 {
    const address_seed: u64 = @truncate(@intFromPtr(self));
    const seed = timestampNs() ^ address_seed;
    return if (seed == 0) 1 else seed;
}

var active_profiler_mutex: sys.thread.Mutex = .{};
var active_profiler: ?ActiveProfiler = null;
var active_profiler_signal: std.atomic.Value(usize) = .init(0);
var active_profiler_generation: std.atomic.Value(u64) = .init(1);
var active_runtime_generation: std.atomic.Value(u64) = .init(0);
var next_runtime_generation: std.atomic.Value(u64) = .init(1);
threadlocal var current_thread: thread.Thread = .{};
threadlocal var current_worker: ?*TrackedThread = null;
threadlocal var current_worker_generation: u64 = 0;
threadlocal var experiment_worker_runtime: ?*Runtime = null;
threadlocal var runtime_counter_cache: [runtime_counter_cache_size]RuntimeCounterCacheEntry = @splat(.{});
var runtime_experiment_counter: ?*Counter = null;

fn runtimeProgressWait(ns: u64) u64 {
    if (runtime_experiment_counter) |counter| {
        _ = @atomicRmw(usize, &counter.count, .Add, 6, .monotonic);
    }
    return ns;
}

noinline fn workerCausalHotspot(rounds: usize) u64 {
    var acc: u64 = 1;
    for (0..rounds) |i| {
        acc = acc *% 6364136223846793005 +% @as(u64, @intCast(i)) +% 1442695040888963407;
        acc ^= acc >> 29;
        std.mem.doNotOptimizeAway(&acc);
    }
    return acc;
}
