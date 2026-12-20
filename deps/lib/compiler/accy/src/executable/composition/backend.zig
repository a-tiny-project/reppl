const std = @import("std");
const builtin = @import("builtin");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const choir_load = @import("choir_load");
const accy_root = @import("../../root.zig");
const executable = @import("../root.zig");
const composition = @import("root.zig");

const Allocator = std.mem.Allocator;
const ir = choir.ir;
const ChoirComposition = choir.composition;
const accy_choir = accy_root.choir;
const preparation = accy_root.preparation;

pub const BackendCompileOptions = struct {
    format: gpu_abi.ArtifactFormat,
    placement: preparation.control.source.Placement = .cost,
    context_limits: ir.Context.Limits = ir.Context.Limits.standard,
    arithmetic_policy: ir.interfaces.effects.ArithmeticPolicy = .{},
    compiler: executable.FragmentCompilerOptions = .{ .math_tier = .exact },
    workspace_budget_bytes: ?u64 = null,
};

pub const BackendEvidence = struct {
    invocation_count: u64,
    completed_invocation_count: u64,
    failed_invocation_count: u64,
    accepted_launches: u64,
    kernel_count: usize,
    slot_buffer_bytes: usize,
    poisoned: bool,
    loaded: *executable.LoadedFragment,
    input_upload_bytes: u64 = 0,
    output_readback_bytes: u64 = 0,
    persistent_input_hits: u64 = 0,
    resident_carry_steps: u64 = 0,
};

pub const BackendEvidenceError = error{ForeignLoadedFragment};

pub const HostRange = struct {
    start: usize,
    end: usize,

    pub fn fromSlice(bytes: []const u8) HostRange {
        const start = @intFromPtr(bytes.ptr);
        return .{ .start = start, .end = start + bytes.len };
    }

    pub fn contains(self: HostRange, bytes: []const u8) bool {
        if (bytes.len == 0) return false;
        const ptr = @intFromPtr(bytes.ptr);
        const end = std.math.add(usize, ptr, bytes.len) catch return false;
        return ptr >= self.start and end <= self.end;
    }

    pub fn eql(self: HostRange, other: HostRange) bool {
        return self.start == other.start and self.end == other.end;
    }
};

const max_immutable_host_ranges = 8;

const InputResidency = enum {
    dynamic,
    immutable_cached,
    explicit_persistent,
    resident_carry,
};

pub const BackendCompilation = struct {
    allocator: Allocator,
    fragment_id: ChoirComposition.FragmentId,
    format: gpu_abi.ArtifactFormat,
    handle: gpu.BackendHandle,
    compiler_options: executable.FragmentCompilerOptions,
    workspace_budget_bytes: ?u64 = null,
    workspace_required_bytes: u64 = 0,
    compiled_fragment: ?*executable.CompiledFragment,
    semantic_fingerprint: choir.product.incremental.Fingerprint,
    input_boundaries: []ChoirComposition.View,
    output_boundaries: []ChoirComposition.View,
    artifacts: []choir_load.artifact.Artifact,
    entry_symbol: []u8,
    kernel_count: usize,

    pub fn deinit(self: *BackendCompilation) void {
        if (self.compiled_fragment) |fragment| fragment.deinit();
        var i = self.artifacts.len;
        while (i != 0) {
            i -= 1;
            self.artifacts[i].deinit();
        }
        self.allocator.free(self.artifacts);
        deinitBoundaries(self.allocator, self.output_boundaries);
        deinitBoundaries(self.allocator, self.input_boundaries);
        self.allocator.free(self.entry_symbol);
        self.* = undefined;
    }

    pub fn materializer(self: *BackendCompilation) ChoirComposition.FragmentMaterializer {
        return .{
            .id = self.fragment_id,
            .pipeline = composition.pipeline,
            .context = self,
            .materialize = materializeCallback,
        };
    }
};

pub const BackendRuntimeState = struct {
    allocator: Allocator,
    fragment_id: ChoirComposition.FragmentId,
    mutex: choir.work.parallel.Mutex = .{},
    handle: gpu.BackendHandle,
    loaded: *executable.LoadedFragment,
    workspace: executable.Workspace,
    input_byte_sizes: []usize,
    output_byte_sizes: []usize,
    input_residency: []InputResidency,
    cached_input_ranges: []?HostRange,
    immutable_host_ranges: [max_immutable_host_ranges]HostRange = undefined,
    immutable_host_range_count: usize = 0,
    carry_active: bool = false,
    carry_initialized: bool = false,
    invocation_count: u64 = 0,
    completed_invocation_count: u64 = 0,
    failed_invocation_count: u64 = 0,
    accepted_launches: u64 = 0,
    input_upload_bytes: u64 = 0,
    output_readback_bytes: u64 = 0,
    persistent_input_hits: u64 = 0,
    resident_carry_steps: u64 = 0,
    poisoned: bool = false,
};

pub const backend_vtable = ChoirComposition.FragmentVTable{
    .invoke = invokeBackend,
    .deinit = deinitBackend,
};

pub fn compileBackendFromBytecode(
    allocator: Allocator,
    fragment_id: ChoirComposition.FragmentId,
    handle: gpu.BackendHandle,
    bytecode_bytes: []const u8,
    options: BackendCompileOptions,
) !BackendCompilation {
    const ctx = try allocator.create(ir.Context);
    var ctx_owned = true;
    errdefer if (ctx_owned) allocator.destroy(ctx);
    ctx.* = try accy_choir.semantic.buildSemanticContext(allocator, options.context_limits);
    ctx.arithmetic_policy = options.arithmetic_policy;
    errdefer if (ctx_owned) ctx.deinit(allocator);

    var decoded = try choir.bytecode.decodeModule(allocator, ctx, bytecode_bytes);
    defer decoded.deinit();

    const semantic_mod = try allocator.create(accy_choir.SemanticModule);
    semantic_mod.* = .{
        .allocator = allocator,
        .ctx = ctx,
        .owns_ctx = true,
        .choir_module = decoded.module,
        .live = true,
    };
    ctx_owned = false;
    var semantic_owned = true;
    errdefer if (semantic_owned) semantic_mod.deinit();

    const semantic_fingerprint = try semantic_mod.fingerprint(allocator);
    try preparation.control.source.place(semantic_mod.choir_module, options.placement);

    var compiler_options = options.compiler;
    compiler_options.artifact_format = options.format;

    semantic_owned = false;
    var prepared = try executable.fragment.prepareFragmentFromSemanticModule(
        allocator,
        handle,
        semantic_mod,
        compiler_options,
    );
    defer prepared.deinit();

    const compiled = try executable.fragment.compileFragmentFromPreparedJob(
        allocator,
        handle,
        &prepared,
        compiler_options,
    );
    errdefer compiled.deinit();

    const plan = compiled.artifactPlan();
    const input_boundaries = try retainBoundaries(allocator, plan, plan.input_slot_ids);
    errdefer deinitBoundaries(allocator, input_boundaries);
    const output_boundaries = try retainBoundaries(allocator, plan, plan.output_slot_ids);
    errdefer deinitBoundaries(allocator, output_boundaries);

    const entry_name = if (plan.kernels.items.len != 0)
        plan.kernels.items[0].artifact.entry_name
    else
        "accy_fragment";
    const entry_symbol = try allocator.dupe(u8, entry_name);
    errdefer allocator.free(entry_symbol);

    const artifacts = try buildDescriptorArtifacts(allocator, plan, options.format, entry_symbol);
    errdefer {
        var i = artifacts.len;
        while (i != 0) {
            i -= 1;
            artifacts[i].deinit();
        }
        allocator.free(artifacts);
    }

    return .{
        .allocator = allocator,
        .fragment_id = fragment_id,
        .format = options.format,
        .handle = handle,
        .compiler_options = compiler_options,
        .workspace_budget_bytes = options.workspace_budget_bytes,
        .compiled_fragment = compiled,
        .semantic_fingerprint = semantic_fingerprint,
        .input_boundaries = input_boundaries,
        .output_boundaries = output_boundaries,
        .artifacts = artifacts,
        .entry_symbol = entry_symbol,
        .kernel_count = plan.kernels.items.len,
    };
}

fn materializeCallback(
    raw: *anyopaque,
    allocator: Allocator,
    module: *const ChoirComposition.CompositionModule,
    fragment: *const ChoirComposition.Fragment,
) anyerror!ChoirComposition.MaterializedFragment {
    const compilation: *BackendCompilation = @ptrCast(@alignCast(raw));
    return materializeBackend(compilation, allocator, module, fragment);
}

pub fn materializeBackend(
    compilation: *BackendCompilation,
    allocator: Allocator,
    module: *const ChoirComposition.CompositionModule,
    fragment: *const ChoirComposition.Fragment,
) !ChoirComposition.MaterializedFragment {
    try verifyPartitionBoundaries(compilation, module, fragment);
    const compiled = compilation.compiled_fragment orelse return error.AlreadyMaterialized;

    const runtime_input_sizes = try retainByteSizes(allocator, compilation.input_boundaries);
    var input_owned = true;
    errdefer if (input_owned) allocator.free(runtime_input_sizes);
    const runtime_output_sizes = try retainByteSizes(allocator, compilation.output_boundaries);
    var output_owned = true;
    errdefer if (output_owned) allocator.free(runtime_output_sizes);

    compilation.compiled_fragment = null;
    const loaded = try executable.loadFragment(
        allocator,
        compilation.handle,
        compiled,
        compilation.compiler_options,
    );
    var loaded_owned = true;
    errdefer if (loaded_owned) loaded.deinit();

    const needed = blk: {
        var workspace_prepared = try executable.workspace.PreparedProgram.init(
            loaded,
            allocator,
            null,
            null,
            executable.workspace.Limits.single.control,
        );
        defer workspace_prepared.deinit();
        break :blk try executable.workspace.requirements(&workspace_prepared, .single);
    };
    compilation.workspace_required_bytes = needed.slot_buffer_bytes;
    if (compilation.workspace_budget_bytes) |limit| {
        if (needed.slot_buffer_bytes > limit) return error.TensorStorageExceeded;
    }

    const input_residency = try allocator.alloc(InputResidency, runtime_input_sizes.len);
    var residency_owned = true;
    errdefer if (residency_owned) allocator.free(input_residency);
    @memset(input_residency, .dynamic);
    const cached_input_ranges = try allocator.alloc(?HostRange, runtime_input_sizes.len);
    var ranges_owned = true;
    errdefer if (ranges_owned) allocator.free(cached_input_ranges);
    @memset(cached_input_ranges, null);

    var workspace = try executable.Workspace.init(loaded, allocator, .single, .copied);
    errdefer workspace.deinit();

    const state = try allocator.create(BackendRuntimeState);
    state.* = .{
        .allocator = allocator,
        .fragment_id = fragment.id,
        .handle = compilation.handle,
        .loaded = loaded,
        .workspace = workspace,
        .input_byte_sizes = runtime_input_sizes,
        .output_byte_sizes = runtime_output_sizes,
        .input_residency = input_residency,
        .cached_input_ranges = cached_input_ranges,
    };
    loaded_owned = false;
    input_owned = false;
    output_owned = false;
    residency_owned = false;
    ranges_owned = false;

    return .{
        .state = state,
        .vtable = &backend_vtable,
    };
}

pub fn backendRuntimeEvidence(
    fragment: ChoirComposition.LoadedFragment,
) BackendEvidenceError!BackendEvidence {
    if (fragment.vtable != &backend_vtable) return error.ForeignLoadedFragment;
    const state: *BackendRuntimeState = @ptrCast(@alignCast(fragment.state));
    state.mutex.lock();
    defer state.mutex.unlock();
    return .{
        .invocation_count = state.invocation_count,
        .completed_invocation_count = state.completed_invocation_count,
        .failed_invocation_count = state.failed_invocation_count,
        .accepted_launches = state.accepted_launches,
        .kernel_count = state.loaded.kernelCount(),
        .slot_buffer_bytes = state.workspace.needed.slot_buffer_bytes,
        .poisoned = state.poisoned,
        .loaded = state.loaded,
        .input_upload_bytes = state.input_upload_bytes,
        .output_readback_bytes = state.output_readback_bytes,
        .persistent_input_hits = state.persistent_input_hits,
        .resident_carry_steps = state.resident_carry_steps,
    };
}

fn backendState(fragment: ChoirComposition.LoadedFragment) BackendEvidenceError!*BackendRuntimeState {
    if (fragment.vtable != &backend_vtable) return error.ForeignLoadedFragment;
    return @ptrCast(@alignCast(fragment.state));
}

pub fn registerImmutableHostRange(
    fragment: ChoirComposition.LoadedFragment,
    bytes: []const u8,
) (BackendEvidenceError || executable.InvocationError)!void {
    const state = try backendState(fragment);
    if (bytes.len == 0) return;
    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return error.DeviceLost;
    const range = HostRange.fromSlice(bytes);
    for (state.immutable_host_ranges[0..state.immutable_host_range_count]) |existing| {
        if (existing.eql(range)) return;
    }
    if (state.immutable_host_range_count >= max_immutable_host_ranges) return error.InvalidArtifact;
    state.immutable_host_ranges[state.immutable_host_range_count] = range;
    state.immutable_host_range_count += 1;
}

pub fn clearImmutableHostRanges(
    fragment: ChoirComposition.LoadedFragment,
) (BackendEvidenceError || executable.InvocationError)!void {
    const state = try backendState(fragment);
    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return error.DeviceLost;
    state.immutable_host_range_count = 0;
    for (state.input_residency, state.cached_input_ranges, 0..) |*residency, *cached, index| {
        if (residency.* == .immutable_cached) {
            try state.workspace.unbindPersistentInput(index);
            residency.* = .dynamic;
            cached.* = null;
        }
    }
}

pub fn bindPersistentFragmentInput(
    fragment: ChoirComposition.LoadedFragment,
    input_index: usize,
    bytes: []const u8,
) (BackendEvidenceError || executable.InvocationError)!usize {
    const state = try backendState(fragment);
    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return error.DeviceLost;
    if (input_index >= state.input_residency.len) return error.InvalidBuffer;
    const uploaded = try state.workspace.bindPersistentInput(input_index, bytes);
    if (state.input_residency[input_index] != .resident_carry) {
        state.input_residency[input_index] = .explicit_persistent;
    }
    state.cached_input_ranges[input_index] = null;
    state.input_upload_bytes +|= uploaded;
    return uploaded;
}

pub fn rebindPersistentFragmentInput(
    fragment: ChoirComposition.LoadedFragment,
    input_index: usize,
    bytes: []const u8,
) (BackendEvidenceError || executable.InvocationError)!usize {
    return bindPersistentFragmentInput(fragment, input_index, bytes);
}

pub fn readPersistentFragmentInput(
    fragment: ChoirComposition.LoadedFragment,
    input_index: usize,
    host_bytes: []u8,
) (BackendEvidenceError || executable.InvocationError)!void {
    const state = try backendState(fragment);
    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return error.DeviceLost;
    try state.workspace.readPersistentInput(input_index, host_bytes);
}

pub fn unbindPersistentFragmentInput(
    fragment: ChoirComposition.LoadedFragment,
    input_index: usize,
) (BackendEvidenceError || executable.InvocationError)!void {
    const state = try backendState(fragment);
    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return error.DeviceLost;
    if (input_index >= state.input_residency.len) return error.InvalidBuffer;
    try state.workspace.unbindPersistentInput(input_index);
    state.input_residency[input_index] = .dynamic;
    state.cached_input_ranges[input_index] = null;
}

pub fn configureFragmentStateAliases(
    fragment: ChoirComposition.LoadedFragment,
    aliases: []const executable.StateAlias,
) (BackendEvidenceError || executable.InvocationError)!void {
    const state = try backendState(fragment);
    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return error.DeviceLost;
    if (state.carry_active) return error.InvalidInvocationState;
    try state.workspace.configureStateAliases(aliases);
    for (state.input_residency, 0..) |*residency, index| {
        if (residency.* == .resident_carry) {
            const kept = for (aliases) |alias| {
                if (alias.input_index == index) break true;
            } else false;
            if (!kept) {
                try state.workspace.unbindPersistentInput(index);
                residency.* = .dynamic;
                state.cached_input_ranges[index] = null;
            }
        }
    }
    for (aliases) |alias| {
        state.input_residency[alias.input_index] = .resident_carry;
        state.cached_input_ranges[alias.input_index] = null;
    }
}

pub fn beginResidentCarry(
    fragment: ChoirComposition.LoadedFragment,
) (BackendEvidenceError || executable.InvocationError)!void {
    const state = try backendState(fragment);
    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return error.DeviceLost;
    if (state.carry_active or state.workspace.stateAliases().len == 0) return error.InvalidInvocationState;
    state.carry_active = true;
    state.carry_initialized = false;
}

pub fn flushResidentCarry(
    fragment: ChoirComposition.LoadedFragment,
    destinations: []const ?[]u8,
) (BackendEvidenceError || executable.InvocationError)!void {
    const state = try backendState(fragment);
    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return error.DeviceLost;
    if (!state.carry_active) return error.InvalidInvocationState;
    const aliases = state.workspace.stateAliases();
    if (destinations.len != aliases.len) return error.InvalidArtifact;
    if (state.carry_initialized) {
        for (aliases, destinations) |alias, maybe_dst| {
            const dst = maybe_dst orelse continue;
            try state.workspace.readPersistentInput(alias.input_index, dst);
            state.output_readback_bytes +|= dst.len;
        }
    }
    state.carry_active = false;
    state.carry_initialized = false;
}

fn inImmutableHostRange(state: *const BackendRuntimeState, bytes: []const u8) bool {
    for (state.immutable_host_ranges[0..state.immutable_host_range_count]) |range| {
        if (range.contains(bytes)) return true;
    }
    return false;
}

fn invokeBackend(
    ptr: *anyopaque,
    call_site: *const ChoirComposition.CallSite,
    context: *ChoirComposition.abi.Context,
    frame: *ChoirComposition.abi.Frame,
) ChoirComposition.abi.Status {
    const state: *BackendRuntimeState = @ptrCast(@alignCast(ptr));
    const context_status = context.validate();
    if (context_status != .ok) return context_status;
    if (call_site.callee.value != state.fragment_id.value) return .missing_fragment;
    if (call_site.abi_version != ChoirComposition.abi.version) return .incompatible_frame;
    if (call_site.inputs.len != state.input_byte_sizes.len or
        call_site.outputs.len != state.output_byte_sizes.len) return .invalid_resource;

    const expected_count = std.math.add(usize, call_site.inputs.len, call_site.outputs.len) catch
        return .invalid_resource;
    const resolved = frame.resources(context);
    const resources = switch (resolved) {
        .status => |status| return status,
        .value => |values| values,
    };
    if (resources.len != expected_count) return .invalid_resource;

    var input_values: [ChoirComposition.abi.max_resources][]const u8 = undefined;
    var output_values: [ChoirComposition.abi.max_resources][]u8 = undefined;
    for (resources[0..call_site.inputs.len], 0..) |resource, index| {
        const access = resource.accessValue() orelse return .invalid_resource;
        if (access != .read and access != .read_write) return .invalid_resource;
        const bytes = switch (resource.bytes()) {
            .status => |status| return status,
            .value => |value| value,
        };
        if (bytes.len != state.input_byte_sizes[index]) return .invalid_resource;
        input_values[index] = bytes;
    }
    for (resources[call_site.inputs.len..], 0..) |resource, index| {
        const access = resource.accessValue() orelse return .invalid_resource;
        if (access != .write and access != .read_write) return .invalid_resource;
        const bytes = switch (resource.bytes()) {
            .status => |status| return status,
            .value => |value| value,
        };
        if (bytes.len != state.output_byte_sizes[index]) return .invalid_resource;
        output_values[index] = bytes;
    }

    state.mutex.lock();
    defer state.mutex.unlock();
    if (state.poisoned) return .fragment_failure;
    state.invocation_count +|= 1;

    var opt_inputs: [ChoirComposition.abi.max_resources]?[]const u8 = undefined;
    var opt_outputs: [ChoirComposition.abi.max_resources]?[]u8 = undefined;

    for (input_values[0..call_site.inputs.len], 0..) |bytes, index| {
        switch (state.input_residency[index]) {
            .resident_carry => {
                if (state.carry_active and state.carry_initialized) {
                    opt_inputs[index] = null;
                    state.persistent_input_hits +|= 1;
                } else {
                    opt_inputs[index] = bytes;
                }
            },
            .explicit_persistent => {
                opt_inputs[index] = null;
                state.persistent_input_hits +|= 1;
            },
            .immutable_cached => {
                const slice_range = HostRange.fromSlice(bytes);
                const matches = if (state.cached_input_ranges[index]) |cached| cached.eql(slice_range) else false;
                if (matches and inImmutableHostRange(state, bytes)) {
                    opt_inputs[index] = null;
                    state.persistent_input_hits +|= 1;
                } else if (inImmutableHostRange(state, bytes)) {
                    const uploaded = state.workspace.bindPersistentInput(index, bytes) catch {
                        state.poisoned = true;
                        state.failed_invocation_count +|= 1;
                        return .fragment_failure;
                    };
                    state.cached_input_ranges[index] = slice_range;
                    state.input_upload_bytes +|= uploaded;
                    opt_inputs[index] = null;
                } else {
                    state.workspace.unbindPersistentInput(index) catch {
                        state.poisoned = true;
                        state.failed_invocation_count +|= 1;
                        return .fragment_failure;
                    };
                    state.input_residency[index] = .dynamic;
                    state.cached_input_ranges[index] = null;
                    opt_inputs[index] = bytes;
                }
            },
            .dynamic => {
                if (inImmutableHostRange(state, bytes)) {
                    const uploaded = state.workspace.bindPersistentInput(index, bytes) catch {
                        state.poisoned = true;
                        state.failed_invocation_count +|= 1;
                        return .fragment_failure;
                    };
                    state.input_residency[index] = .immutable_cached;
                    state.cached_input_ranges[index] = HostRange.fromSlice(bytes);
                    state.input_upload_bytes +|= uploaded;
                    opt_inputs[index] = null;
                } else {
                    opt_inputs[index] = bytes;
                }
            },
        }
    }

    for (output_values[0..call_site.outputs.len], 0..) |bytes, index| {
        if (state.carry_active and state.workspace.isOutputAliased(index)) {
            opt_outputs[index] = null;
        } else {
            opt_outputs[index] = bytes;
        }
    }

    const acquired = state.workspace.acquire();
    switch (acquired) {
        .overload => {
            state.failed_invocation_count +|= 1;
            return .fragment_failure;
        },
        .ready => |ticket| {
            ticket.runOptional(
                opt_inputs[0..call_site.inputs.len],
                opt_outputs[0..call_site.outputs.len],
                state.carry_active,
            ) catch {
                if ((ticket.slot() catch null)) |slot| {
                    if (slot.status != .running) ticket.deinit();
                }
                state.poisoned = true;
                state.failed_invocation_count +|= 1;
                return .fragment_failure;
            };
            const launch_stats = ticket.launchStatistics() catch {
                ticket.deinit();
                state.poisoned = true;
                state.failed_invocation_count +|= 1;
                return .fragment_failure;
            };
            const xfer = ticket.transferStatistics() catch {
                ticket.deinit();
                state.poisoned = true;
                state.failed_invocation_count +|= 1;
                return .fragment_failure;
            };
            ticket.deinit();
            state.accepted_launches +|= launch_stats.accepted;
            state.input_upload_bytes +|= xfer.input_upload_bytes;
            state.output_readback_bytes +|= xfer.output_readback_bytes;
            if (state.carry_active) {
                state.carry_initialized = true;
                state.resident_carry_steps +|= 1;
            }
        },
    }
    state.completed_invocation_count +|= 1;
    return .ok;
}

fn deinitBackend(ptr: *anyopaque, _: Allocator) void {
    const state: *BackendRuntimeState = @ptrCast(@alignCast(ptr));
    const allocator = state.allocator;
    state.mutex.lock();
    if (state.poisoned) {
        state.handle.synchronize(.{ .scope = .device }) catch {};
        for (state.workspace.slots) |*slot| slot.pending = false;
    }
    state.workspace.deinit();
    state.loaded.deinit();
    allocator.free(state.cached_input_ranges);
    allocator.free(state.input_residency);
    allocator.free(state.output_byte_sizes);
    allocator.free(state.input_byte_sizes);
    state.mutex.unlock();
    allocator.destroy(state);
}

fn verifyPartitionBoundaries(
    compilation: *const BackendCompilation,
    module: *const ChoirComposition.CompositionModule,
    fragment: *const ChoirComposition.Fragment,
) !void {
    if (fragment.id.value != compilation.fragment_id.value) return error.FragmentMismatch;
    const partition = module.source_module.partition(fragment.partition) orelse
        return error.FragmentMismatch;
    if (partition.inputs.len != compilation.input_boundaries.len or
        partition.outputs.len != compilation.output_boundaries.len)
    {
        return error.BoundaryMismatch;
    }
    for (partition.inputs, compilation.input_boundaries) |port, expected| {
        const boundary = module.source_module.boundary(port.boundary) orelse
            return error.BoundaryMismatch;
        const view = boundary.tensor() orelse return error.BoundaryMismatch;
        if (!view.eql(expected)) return error.BoundaryMismatch;
    }
    for (partition.outputs, compilation.output_boundaries) |port, expected| {
        const boundary = module.source_module.boundary(port.boundary) orelse
            return error.BoundaryMismatch;
        const view = boundary.tensor() orelse return error.BoundaryMismatch;
        if (!view.eql(expected)) return error.BoundaryMismatch;
    }
}

fn retainBoundaries(
    allocator: Allocator,
    plan: *const accy_root.artifact.BackendArtifactPlan,
    slot_ids: []const usize,
) ![]ChoirComposition.View {
    const boundaries = try allocator.alloc(ChoirComposition.View, slot_ids.len);
    var initialized: usize = 0;
    errdefer {
        for (boundaries[0..initialized]) |boundary| {
            if (boundary.dimensions.len != 0) allocator.free(boundary.dimensions);
        }
        allocator.free(boundaries);
    }
    for (slot_ids, 0..) |slot_id, index| {
        const slot = plan.slotById(slot_id) orelse return error.InvalidArtifact;
        const byte_size = slot.byte_size orelse return error.UnsupportedOperation;
        var dimensions: [choir.composition.source.boundary.max_rank]u64 = undefined;
        const view = composition.view(slot.dtype, slot.dims, &dimensions) orelse
            return error.UnsupportedOperation;
        if (view.byte_size != byte_size) return error.InvalidArtifact;
        boundaries[index] = .{
            .dtype = view.dtype,
            .dimensions = if (view.dimensions.len == 0) &.{} else try allocator.dupe(u64, view.dimensions),
            .byte_size = view.byte_size,
        };
        initialized += 1;
    }
    return boundaries;
}

fn deinitBoundaries(allocator: Allocator, boundaries: []ChoirComposition.View) void {
    for (boundaries) |boundary| {
        if (boundary.dimensions.len != 0) allocator.free(boundary.dimensions);
    }
    allocator.free(boundaries);
}

fn retainByteSizes(
    allocator: Allocator,
    boundaries: []const ChoirComposition.View,
) error{ OutOfMemory, InvalidArtifact }![]usize {
    const sizes = try allocator.alloc(usize, boundaries.len);
    errdefer allocator.free(sizes);
    for (boundaries, sizes) |boundary, *size| {
        size.* = std.math.cast(usize, boundary.byte_size) orelse return error.InvalidArtifact;
    }
    return sizes;
}

fn buildDescriptorArtifacts(
    allocator: Allocator,
    plan: *const accy_root.artifact.BackendArtifactPlan,
    format: gpu_abi.ArtifactFormat,
    entry_symbol: []const u8,
) ![]choir_load.artifact.Artifact {
    const count = @max(plan.kernels.items.len, 1);
    const artifacts = try allocator.alloc(choir_load.artifact.Artifact, count);
    var built: usize = 0;
    errdefer {
        while (built != 0) {
            built -= 1;
            artifacts[built].deinit();
        }
        allocator.free(artifacts);
    }
    const is_cuda = format.isCuda();
    const is_cubin = format == .cuda_cubin;
    const is_metal_agx = format == .metal_agx;
    const is_metal_msl = format == .metal_msl;
    const host_arch: choir_load.artifact.Architecture = switch (builtin.cpu.arch) {
        .x86_64 => .x86_64,
        .aarch64 => .aarch64,
        else => .unknown,
    };
    const host_triple: []const u8 = switch (builtin.cpu.arch) {
        .x86_64 => if (builtin.os.tag == .macos) "x86_64-apple-darwin" else "x86_64-unknown-linux-gnu",
        .aarch64 => if (builtin.os.tag == .macos) "aarch64-apple-darwin" else "aarch64-unknown-linux-gnu",
        else => "unknown-unknown-unknown",
    };
    const host_cpu: []const u8 = switch (builtin.cpu.arch) {
        .x86_64 => "x86-64",
        else => "generic",
    };
    const host_obj: []const u8 = if (builtin.os.tag == .macos) "macho" else "elf";
    const target: choir_load.artifact.Target = if (is_cuda)
        .{ .architecture = .unknown, .triple = "nvptx64-nvidia-cuda", .cpu = "sm_89" }
    else if (is_metal_agx or is_metal_msl)
        .{ .architecture = .unknown, .triple = "air64-apple-darwin", .cpu = @tagName(plan.target_profile.metal_family) }
    else
        .{ .architecture = host_arch, .triple = host_triple, .cpu = host_cpu };
    const abi_desc: choir_load.artifact.Abi = if (is_cubin)
        .{ .name = "cubin", .calling_convention = "sass_kernel", .object_format = "cubin", .pointer_width_bits = 64, .endianness = .little }
    else if (is_cuda)
        .{ .name = "ptx", .calling_convention = "ptx_kernel", .object_format = "ptx", .pointer_width_bits = 64, .endianness = .little }
    else if (is_metal_agx)
        .{ .name = "agx", .calling_convention = "agx_kernel", .object_format = "macho", .pointer_width_bits = 64, .endianness = .little }
    else if (is_metal_msl)
        .{ .name = "msl", .calling_convention = "metal_kernel", .object_format = "msl", .pointer_width_bits = 64, .endianness = .little }
    else
        .{ .name = "sysv", .calling_convention = "c", .object_format = host_obj, .pointer_width_bits = 64, .endianness = .little };
    const stage_name: []const u8 = if (is_cubin)
        "accy.cuda_cubin"
    else if (is_cuda)
        "accy.cuda_ptx"
    else if (is_metal_agx)
        "accy.metal_agx"
    else if (is_metal_msl)
        "accy.metal_msl"
    else
        "accy.cpu_object";
    if (plan.kernels.items.len == 0) {
        var artifact = try choir_load.artifact.Artifact.init(allocator, .{
            .kind = .object_file,
            .target = target,
            .abi = abi_desc,
        });
        errdefer artifact.deinit();
        try artifact.payload.addBuffer(.{ .name = entry_symbol, .format = .raw, .bytes = &.{0}, .alignment = 1 });
        try artifact.linkage.addProvided(.{ .name = entry_symbol, .kind = .function, .binding = .external });
        try artifact.verification.replace(artifact.allocator, .{ .state = .passed, .stage = stage_name });
        artifacts[0] = artifact;
        return artifacts;
    }
    for (plan.kernels.items, 0..) |kernel, idx| {
        const bytes = kernel.artifact.payload.asBytes() orelse return error.InvalidArtifact;
        var artifact = try choir_load.artifact.Artifact.init(allocator, .{
            .kind = .object_file,
            .target = target,
            .abi = abi_desc,
        });
        errdefer artifact.deinit();
        try artifact.payload.addBuffer(.{
            .name = kernel.artifact.entry_name,
            .format = if (is_cuda) .raw else .object_file,
            .bytes = if (bytes.len == 0) &.{0} else bytes,
            .alignment = 8,
        });
        try artifact.linkage.addProvided(.{
            .name = kernel.artifact.entry_name,
            .kind = .function,
            .binding = .external,
        });
        try artifact.verification.replace(artifact.allocator, .{
            .state = .passed,
            .stage = stage_name,
        });
        artifacts[idx] = artifact;
        built += 1;
    }
    return artifacts;
}

fn makeTestBackendFragment(
    allocator: Allocator,
    handle: gpu.BackendHandle,
    module: *accy_choir.SemanticModule,
    format: gpu_abi.ArtifactFormat,
    fragment_id: ChoirComposition.FragmentId,
) !ChoirComposition.LoadedFragment {
    const compiled = try executable.compileFragmentFromSemanticModule(allocator, handle, module, .{ .artifact_format = format });
    const loaded = try executable.loadFragment(allocator, handle, compiled, .{ .artifact_format = format });
    errdefer loaded.deinit();
    const plan = loaded.artifactPlan();
    const input_sizes = try allocator.alloc(usize, plan.input_slot_ids.len);
    errdefer allocator.free(input_sizes);
    for (plan.input_slot_ids, input_sizes) |slot_id, *sz| {
        const slot = plan.slotById(slot_id) orelse return error.InvalidArtifact;
        sz.* = @intCast(slot.byte_size.?);
    }
    const output_sizes = try allocator.alloc(usize, plan.output_slot_ids.len);
    errdefer allocator.free(output_sizes);
    for (plan.output_slot_ids, output_sizes) |slot_id, *sz| {
        const slot = plan.slotById(slot_id) orelse return error.InvalidArtifact;
        sz.* = @intCast(slot.byte_size.?);
    }
    const residency = try allocator.alloc(InputResidency, input_sizes.len);
    errdefer allocator.free(residency);
    @memset(residency, .dynamic);
    const cached = try allocator.alloc(?HostRange, input_sizes.len);
    errdefer allocator.free(cached);
    @memset(cached, null);
    var workspace = try executable.Workspace.init(loaded, allocator, .single, .copied);
    errdefer workspace.deinit();
    const state = try allocator.create(BackendRuntimeState);
    state.* = .{
        .allocator = allocator,
        .fragment_id = fragment_id,
        .handle = handle,
        .loaded = loaded,
        .workspace = workspace,
        .input_byte_sizes = input_sizes,
        .output_byte_sizes = output_sizes,
        .input_residency = residency,
        .cached_input_ranges = cached,
    };
    return .{
        .id = fragment_id,
        .state = state,
        .vtable = &backend_vtable,
    };
}
