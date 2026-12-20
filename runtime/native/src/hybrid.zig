const std = @import("std");
const builtin = @import("builtin");
const accy = @import("accy");
const choir = @import("choir");
const choir_load = @import("choir_load");
const gpu_abi = @import("gpu_abi");
const coremath = @import("coremath");
const conversion = @import("conversion.zig");
const artifact_data = @import("artifact_data.zig");
const numeric_profile = @import("numeric_profile.zig");
const dialect = @import("dialect.zig");
const engine = @import("engine.zig");
const lanes = @import("lanes.zig");

const ir = choir.ir;
const FuncDialect = choir.dialects.FuncDialect;
const composition = choir.composition;
const partitioner = composition.partitioner;
const executable = accy.executable;
const accy_composition = executable.composition;

pub const Error = error{
    NoHybridPartition,
    PartitionRefused,
    HostCompileRefused,
    RunQuarantined,
    HybridSlotFailed,
};

fn registerDialects(ctx: *ir.Context) anyerror!void {
    try choir.dialects.registerAllDialects(ctx);
    try dialect.register(ctx);
    try lanes.register(ctx);
}

const DummyHost = struct {
    var marker: u8 = 0;
    const vtable = composition.FragmentVTable{ .deinit = destroyTag };

    fn destroyTag(state: *anyopaque, allocator: std.mem.Allocator) void {
        allocator.destroy(@as(*u8, @ptrCast(state)));
    }

    fn materialize(
        _: *anyopaque,
        allocator: std.mem.Allocator,
        _: *const composition.CompositionModule,
        _: *const composition.Fragment,
    ) anyerror!composition.MaterializedFragment {
        const tag = try allocator.create(u8);
        tag.* = 0;
        return .{ .state = tag, .vtable = &vtable };
    }
};

fn hostArchitecture() choir_load.artifact.Architecture {
    return switch (builtin.cpu.arch) {
        .x86_64 => .x86_64,
        .aarch64 => .aarch64,
        else => .unknown,
    };
}

fn hostTriple() []const u8 {
    return switch (builtin.cpu.arch) {
        .x86_64 => if (builtin.os.tag == .macos) "x86_64-apple-darwin" else "x86_64-unknown-linux-gnu",
        .aarch64 => if (builtin.os.tag == .macos) "aarch64-apple-darwin" else "aarch64-unknown-linux-gnu",
        else => "unknown-unknown-unknown",
    };
}

fn hostCpu() []const u8 {
    return switch (builtin.cpu.arch) {
        .x86_64 => "x86-64",
        .aarch64 => "generic",
        else => "generic",
    };
}

fn hostObjectFormat() []const u8 {
    return if (builtin.os.tag == .macos) "macho" else "elf";
}

pub const TransferSummary = struct {
    input_upload_bytes: u64 = 0,
    output_readback_bytes: u64 = 0,
    persistent_input_hits: u64 = 0,
    resident_carry_steps: u64 = 0,
};

pub const Run = struct {
    allocator: std.mem.Allocator,
    state: *lanes.State,
    machine: engine.Engine,
    engine_handle: engine.Handle,
    loaded: *composition.LoadedComposition,
    array_fragment_ids: []composition.FragmentId,
    artifact: artifact_data.Info,
    native: engine.HybridNative,
    stage_fn: ?engine.Staging = null,
    hybrid_stage_fn: ?engine.HybridStaging = null,
    held: bool,
    draw_sites: u32,
    fragment_buffer_bytes: u64,
    registered_held_ptr: usize = 0,
    registered_held_len: usize = 0,
    busy: std.atomic.Value(u32) = .init(0),
    poisoned: bool = false,

    pub fn compileForBackend(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        module: *ir.Operation,
        workspace: *conversion.Workspace,
        options: conversion.Options,
        budget: *lanes.Budget,
        backend: lanes.Backend,
        failure: *lanes.Failure,
        has_staging: bool,
    ) !*Run {
        failure.* = .{};
        return compileInner(allocator, ctx, module, workspace, options, budget, backend, failure, has_staging) catch |err| {
            failure.err = err;
            return err;
        };
    }

    fn compileInner(
        allocator: std.mem.Allocator,
        ctx: *ir.Context,
        module: *ir.Operation,
        workspace: *conversion.Workspace,
        options: conversion.Options,
        budget: *lanes.Budget,
        backend: lanes.Backend,
        failure: *lanes.Failure,
        has_staging: bool,
    ) !*Run {
        failure.stage = .conversion;
        const built = try conversion.convertHybrid(ctx, module, workspace, allocator, options);
        defer built.module.erase();
        if (built.offloaded_count == 0) return Error.NoHybridPartition;

        ctx.seal();

        const routes = [_]partitioner.Route{ partitioner.host.route, accy_composition.route };
        const work_limit = @min(4 << 30, std.math.maxInt(usize));
        const request = partitioner.Request{
            .routes = &routes,
            .limits = .{
                .operations = 262144,
                .facts = 4 << 20,
                .snapshot_bytes = 512 << 20,
                .graph_bytes = 64 << 20,
                .cuts = 4 << 20,
                .work = work_limit,
            },
            .allow_external_host_calls = true,
            .allow_recursive_generated_calls = true,
        };
        var diagnostic: ?partitioner.Refusal = null;
        const analysis = partitioner.analyze(allocator, built.module, request, &diagnostic) catch |err| {
            if (err == error.OutOfMemory) return err;
            if (diagnostic) |d| failure.setPartition(@tagName(d.code), d.operation_name, d.limit, d.requested);
            failure.err = Error.PartitionRefused;
            return Error.PartitionRefused;
        };
        defer analysis.deinit();
        const partition_count = analysis.partitions().len;
        if (partition_count == 0) return Error.NoHybridPartition;

        const revisions: u32 = @intCast(@max(64, (partition_count + 32) * 4));
        const record_bytes: u32 = @intCast(std.math.clamp(partition_count, 2, 256) * 256 * 1024);
        const store = try choir.product.revision.Store.create(allocator, .{
            .revisions = revisions,
            .kinds = 1,
            .builders = 1,
            .compiler_manifests = 2,
            .record_bytes = record_bytes,
            .gate_scratch_bytes = 0,
            .candidate_count = 1,
            .screening_bytes = 0,
        });
        defer store.release();

        var prod_ctx_limits = ir.Context.Limits.testing;
        prod_ctx_limits.operations.storage_bytes = 64 << 20;
        prod_ctx_limits.operations.nested_bytes = 64 << 20;
        const draft = partitioner.products(allocator, analysis, built.module, request, .{
            .bytes = 256 << 20,
            .work = work_limit,
            .context = prod_ctx_limits,
            .witness_bytes = 256 << 20,
            .witness_work = work_limit,
            .register = registerDialects,
            .store = store,
            .compiler_manifest = "reppl-hybrid-u5",
            .compilation_inputs = "hybrid",
        }, &diagnostic) catch |err| {
            if (err == error.OutOfMemory) return err;
            if (diagnostic) |d| failure.setPartition(@tagName(d.code), d.operation_name, d.limit, d.requested);
            failure.err = Error.PartitionRefused;
            return Error.PartitionRefused;
        };
        const checked = partitioner.check(draft, &diagnostic) catch |err| {
            draft.deinit();
            if (err == error.OutOfMemory) return err;
            if (diagnostic) |d| failure.setPartition(@tagName(d.code), d.operation_name, d.limit, d.requested);
            failure.err = Error.PartitionRefused;
            return Error.PartitionRefused;
        };
        defer checked.deinit();

        const rows = checked.productRows();
        const host_count = checked.linkageData().data.functions.len;
        const array_count = rows.len - host_count;
        if (array_count == 0) return Error.NoHybridPartition;

        var lower_ctx = try ir.Context.init(allocator, prod_ctx_limits);
        defer lower_ctx.deinit(allocator);
        try registerDialects(&lower_ctx);
        var lowered = try composition.host_lower.lowerHostModule(allocator, &lower_ctx, checked, .{ .staging_is_copied = true });
        defer lowered.deinit();

        const entry_op = ir.SymbolTable.lookupSymbolIn(lowered.module, conversion.entry_symbol) orelse return Error.HostCompileRefused;
        const entry_fn = FuncDialect.FuncOp{ .op = entry_op };
        const base_params: usize = if (options.held) 5 else 4;
        const lowered_params = entry_fn.getInputTypes() orelse return Error.HostCompileRefused;
        if (lowered_params.len != base_params + 1) return Error.NoHybridPartition;

        failure.stage = .backend;
        const state = try allocator.create(lanes.State);
        var state_allocated = true;
        errdefer if (state_allocated) allocator.destroy(state);
        state.* = try lanes.State.init(allocator, backend);
        var state_owned = true;
        errdefer if (state_owned) state.deinit();
        if (state.* == .cpu) try state.cpu.bindMath(.{
            .exp = &coremath.exp,
            .log = &coremath.log,
            .log1p = &coremath.log1p,
            .expm1 = &coremath.expm1,
            .sin = &coremath.sin,
            .cos = &coremath.cos,
        });
        const format: gpu_abi.ArtifactFormat = if (state.* == .cpu)
            .cpu_object
        else blk: {
            const handle = state.handle();
            const kind = handle.kind orelse return error.UnsupportedOperation;
            break :blk (try handle.queryCapabilities()).defaultArtifactFormat(kind) orelse return error.UnsupportedOperation;
        };

        const compiled_arrays = try allocator.alloc(accy_composition.BackendCompilation, array_count);
        var compiled_count: usize = 0;
        var compiled_arrays_owned = true;
        errdefer if (compiled_arrays_owned) {
            for (compiled_arrays[0..compiled_count]) |*item| item.deinit();
            allocator.free(compiled_arrays);
        };

        const array_ids = try allocator.alloc(composition.FragmentId, array_count);
        errdefer allocator.free(array_ids);

        const format_policy = lanes.arithmeticPolicyForFormat(ctx.arithmetic_policy, format);
        var combined_semantic: u64 = 0;
        failure.stage = .compile;
        for (rows[host_count..], 0..) |array_row, idx| {
            const frag_id = composition.FragmentId{ .value = array_row.partition.value };
            array_ids[idx] = frag_id;
            const comp_opts: accy_composition.BackendCompileOptions = .{
                .format = format,
                .placement = .cost,
                .arithmetic_policy = format_policy,
                .compiler = .{
                    .artifact_format = format,
                    .math_tier = .exact,
                    .numerical_profile = lanes.numericalProfileForFormat(format),
                    .preparation_failure = &failure.preparation,
                    .compile_failure = &failure.kernel,
                    .load_refusal = &failure.load,
                    .body_admission_failure = &failure.body,
                },
                .workspace_budget_bytes = budget.limit,
            };
            compiled_arrays[idx] = try accy_composition.compileBackendFromBytecode(
                allocator,
                frag_id,
                state.handle(),
                array_row.key.record.view().image,
                comp_opts,
            );
            compiled_count += 1;
            if (idx == 0) {
                combined_semantic = compiled_arrays[idx].semantic_fingerprint;
            } else {
                var h = std.hash.Wyhash.init(combined_semantic);
                var fp_bytes: [8]u8 = undefined;
                std.mem.writeInt(u64, &fp_bytes, compiled_arrays[idx].semantic_fingerprint, .little);
                h.update(&fp_bytes);
                combined_semantic = h.final();
            }
        }

        try engine.clean(allocator, lowered.module);
        var machine = try engine.Engine.init(allocator);
        var machine_owned = true;
        errdefer if (machine_owned) machine.deinit();
        try machine.bindExternal(composition.abi.bind_slot_symbol, @intFromPtr(&composition.loaded.bindSlot));
        try machine.bindExternal(composition.abi.invoke_slots_symbol, @intFromPtr(&composition.loaded.invokeSlots));
        const engine_handle = try machine.compile(lowered.module);
        errdefer if (machine_owned) machine.release(engine_handle) catch {};
        machine.releaseWorking();

        const native: engine.HybridNative = if (options.held)
            @ptrCast(try machine.resolveAs(engine_handle, conversion.entry_symbol, engine.HybridHolding))
        else
            try machine.resolveAs(engine_handle, conversion.entry_symbol, engine.HybridNative);
        var stage_fn: ?engine.Staging = null;
        var hybrid_stage_fn: ?engine.HybridStaging = null;
        if (has_staging) {
            const hold_op = ir.SymbolTable.lookupSymbolIn(lowered.module, conversion.hold_symbol) orelse return Error.HostCompileRefused;
            const hold_fn = FuncDialect.FuncOp{ .op = hold_op };
            const hold_inputs = hold_fn.getInputTypes() orelse return Error.HostCompileRefused;
            if (hold_inputs.len == 3) {
                hybrid_stage_fn = try machine.resolveAs(engine_handle, conversion.hold_symbol, engine.HybridStaging);
            } else {
                stage_fn = try machine.resolveAs(engine_handle, conversion.hold_symbol, engine.Staging);
            }
        }

        failure.stage = .load;
        var comp_mod = try composition.CompositionModule.init(allocator, checked.sourceModule());
        var comp_owned = true;
        errdefer if (comp_owned) comp_mod.deinit();

        const variant_fragments = try allocator.alloc(composition.FragmentId, rows.len);
        defer allocator.free(variant_fragments);

        const materializers = try allocator.alloc(composition.FragmentMaterializer, rows.len);
        defer allocator.free(materializers);

        const source_sites = checked.sourceModule().call_sites.items;

        for (rows[0..host_count], 0..) |host_row, f_idx| {
            const host_frag_id = composition.FragmentId{ .value = host_row.partition.value };
            variant_fragments[f_idx] = host_frag_id;
            materializers[f_idx] = .{
                .id = host_frag_id,
                .pipeline = composition.pipeline.host,
                .context = &DummyHost.marker,
                .materialize = DummyHost.materialize,
            };
            var has_caller_sites = false;
            for (source_sites) |site| {
                if (site.caller.value == host_row.partition.value) {
                    has_caller_sites = true;
                    break;
                }
            }
            const code_bytes = machine.runtime.functionCode(engine_handle.inner, host_row.plan.export_symbol) catch
                host_row.key.record.view().image;
            var host_artifact = try choir_load.artifact.objectFileArtifact(
                allocator,
                .{ .architecture = hostArchitecture(), .triple = hostTriple(), .cpu = hostCpu() },
                .{
                    .name = "sysv",
                    .calling_convention = "c",
                    .object_format = hostObjectFormat(),
                    .pointer_width_bits = 64,
                    .endianness = .little,
                },
                host_row.plan.export_symbol,
                code_bytes,
                &.{},
            );
            defer host_artifact.deinit();
            if (has_caller_sites) {
                try host_artifact.linkage.addRequired(.{
                    .name = composition.abi.invoke_slots_symbol,
                    .kind = .function,
                    .binding = .external,
                });
            }
            try host_artifact.verification.replace(host_artifact.allocator, .{
                .state = .passed,
                .stage = "choir.cpu.object",
            });
            const host_imports = [_]composition.ImportSpec{.{
                .name = "invoke",
                .symbol = composition.abi.invoke_slots_symbol,
                .abi_version = composition.abi.version,
                .kind = .runtime,
            }};
            try comp_mod.addFragment(.{
                .id = host_frag_id,
                .partition = host_row.partition,
                .pipeline = composition.pipeline.host,
                .pipeline_input = host_row.plan.input.product,
                .artifacts = &.{host_artifact},
                .exports = &.{.{
                    .name = host_row.plan.export_symbol,
                    .symbol = host_row.plan.export_symbol,
                    .abi_version = composition.abi.version,
                }},
                .imports = if (has_caller_sites) &host_imports else &.{},
                .provenance = .{ .path = "reppl.hybrid", .symbol = host_row.plan.export_symbol },
            });
        }

        for (rows[host_count..], 0..) |array_row, a_idx| {
            const accy_frag_id = array_ids[a_idx];
            variant_fragments[host_count + a_idx] = accy_frag_id;
            materializers[host_count + a_idx] = compiled_arrays[a_idx].materializer();
            try comp_mod.addFragment(.{
                .id = accy_frag_id,
                .partition = array_row.partition,
                .pipeline = accy_composition.pipeline,
                .pipeline_input = array_row.plan.input.product,
                .artifacts = compiled_arrays[a_idx].artifacts,
                .exports = &.{.{
                    .name = array_row.plan.export_symbol,
                    .symbol = compiled_arrays[a_idx].entry_symbol,
                    .abi_version = composition.abi.version,
                }},
                .provenance = .{ .path = "reppl.hybrid", .symbol = array_row.plan.export_symbol },
            });
        }

        const variant_sites = try allocator.alloc(composition.CallSiteSpec, source_sites.len);
        defer allocator.free(variant_sites);
        for (source_sites, 0..) |source_site, s_idx| {
            var caller_export: []const u8 = conversion.entry_symbol;
            for (rows[0..host_count]) |host_row| {
                if (host_row.partition.value == source_site.caller.value) {
                    caller_export = host_row.plan.export_symbol;
                    break;
                }
            }
            var callee_export: []const u8 = "";
            for (rows[host_count..]) |array_row| {
                if (array_row.partition.value == source_site.callee.value) {
                    callee_export = array_row.plan.export_symbol;
                    break;
                }
            }
            variant_sites[s_idx] = .{
                .id = source_site.id,
                .name = source_site.name,
                .caller = .{ .value = source_site.caller.value },
                .caller_export = caller_export,
                .runtime_import = "invoke",
                .callee = .{ .value = source_site.callee.value },
                .callee_export = callee_export,
                .inputs = source_site.inputs,
                .outputs = source_site.outputs,
                .abi_version = composition.abi.version,
                .provenance = .{
                    .path = source_site.provenance.path,
                    .symbol = source_site.provenance.symbol,
                    .line = source_site.provenance.line,
                    .column = source_site.provenance.column,
                },
            };
        }

        const target_name: []const u8 = switch (state.*) {
            .cpu => "cpu",
            .metal => "metal",
            else => "cuda",
        };
        const target_ref = choir.product.productRef("reppl-hybrid", "target", target_name, "default");
        const policy_ref = choir.product.productRef("reppl-hybrid", "policy", "default", "default");
        try comp_mod.addVariant(.{
            .id = .{ .value = 1 },
            .choice = .{ .target = target_ref, .policy = policy_ref },
            .fragments = variant_fragments,
            .call_sites = variant_sites,
        });

        const pipelines = try composition.Pipelines.init(allocator, composition.pipeline.limits);
        defer pipelines.deinit(allocator);
        std.debug.assert(pipelines.register(composition.pipeline.host, {}) == .ok);
        std.debug.assert(pipelines.register(accy_composition.pipeline, {}) == .ok);
        pipelines.seal();

        comp_owned = false;
        const loaded = composition.LoadedComposition.initOwned(
            allocator,
            comp_mod,
            .{ .target = target_ref, .policy = policy_ref },
            pipelines,
            materializers,
            null,
        ) catch |err| {
            var sum_req: u64 = 0;
            for (compiled_arrays) |item| {
                sum_req = std.math.add(u64, sum_req, item.workspace_required_bytes) catch std.math.maxInt(u64);
            }
            budget.required = sum_req;
            return err;
        };
        errdefer loaded.deinit();

        compiled_arrays_owned = false;
        for (compiled_arrays) |*item| item.deinit();
        allocator.free(compiled_arrays);

        const loaded_frags = try allocator.alloc(*const executable.fragment.LoadedFragment, array_count);
        defer allocator.free(loaded_frags);
        var actual_buffer_bytes: u64 = 0;
        for (array_ids, 0..) |fid, idx| {
            const ev = try accy_composition.backendRuntimeEvidence(loaded.loadedFragment(fid).?);
            loaded_frags[idx] = ev.loaded;
            actual_buffer_bytes = std.math.add(u64, actual_buffer_bytes, ev.slot_buffer_bytes) catch {
                budget.required = std.math.maxInt(u64);
                return error.TensorStorageExceeded;
            };
        }
        budget.required = actual_buffer_bytes;
        if (actual_buffer_bytes > budget.limit) return error.TensorStorageExceeded;

        const source_kind: artifact_data.Source = switch (state.*) {
            .cpu => .cpu,
            .cuda => .cuda,
            .metal => .metal,
            .recording => .recording,
        };
        const device: ?artifact_data.Device = if (state.* == .cuda) device: {
            const actual = state.cuda.deviceIdentity().?;
            break :device artifact_data.Device.capture(backend.cuda, actual.handle, actual.name, actual.major, actual.minor);
        } else null;
        const partials: u64 = if (built.applied.precision == .f32) 0 else conversion.reduction_partials;
        const numeric = numeric_profile.capture(
            built.applied,
            .exact,
            format_policy,
            partials,
            lanes.lane_draw_words,
            .copied,
        );
        const artifact = try artifact_data.Info.captureMulti(
            loaded_frags,
            source_kind,
            combined_semantic,
            built.draw_sites,
            @backingInt(lanes.profileOf(built.draw_sites)),
            options.weights,
            .exact,
            device,
            numeric,
        );

        const self = try allocator.create(Run);
        state_owned = false;
        state_allocated = false;
        machine_owned = false;
        self.* = .{
            .allocator = allocator,
            .state = state,
            .machine = machine,
            .engine_handle = engine_handle,
            .loaded = loaded,
            .array_fragment_ids = array_ids,
            .artifact = artifact,
            .native = native,
            .stage_fn = stage_fn,
            .hybrid_stage_fn = hybrid_stage_fn,
            .held = options.held,
            .draw_sites = built.draw_sites,
            .fragment_buffer_bytes = actual_buffer_bytes,
        };
        return self;
    }

    pub fn stage(self: *Run, boundary: [*]const u64, held_out: [*]u64) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return Error.RunQuarantined;
        if (self.hybrid_stage_fn) |st| {
            self.loaded.clearSlotStatus();
            st(boundary, held_out, @intFromPtr(self.loaded.contextPointer()));
            if (self.loaded.slotStatus() != .ok) {
                self.poisoned = true;
                return Error.HybridSlotFailed;
            }
            for (self.array_fragment_ids) |fid| {
                const ev = accy_composition.backendRuntimeEvidence(self.loaded.loadedFragment(fid).?) catch continue;
                if (ev.poisoned) {
                    self.poisoned = true;
                    return Error.HybridSlotFailed;
                }
            }
        } else if (self.stage_fn) |st| {
            st(boundary, held_out);
        }
    }

    pub fn randomProfile(self: *const Run) lanes.RandomProfile {
        return lanes.profileOf(self.draw_sites);
    }

    pub fn invalidateHeldResidency(self: *Run) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return Error.RunQuarantined;
        for (self.array_fragment_ids) |fid| {
            if (self.loaded.loadedFragment(fid)) |frag| {
                accy_composition.clearImmutableHostRanges(frag) catch {
                    self.poisoned = true;
                    return Error.HybridSlotFailed;
                };
            }
        }
        self.registered_held_ptr = 0;
        self.registered_held_len = 0;
    }

    pub fn transferSummary(self: *Run) TransferSummary {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        var summary: TransferSummary = .{};
        for (self.array_fragment_ids) |fid| {
            const ev = accy_composition.backendRuntimeEvidence(self.loaded.loadedFragment(fid).?) catch continue;
            summary.input_upload_bytes +|= ev.input_upload_bytes;
            summary.output_readback_bytes +|= ev.output_readback_bytes;
            summary.persistent_input_hits +|= ev.persistent_input_hits;
            summary.resident_carry_steps +|= ev.resident_carry_steps;
        }
        return summary;
    }

    pub fn fragmentCount(self: *const Run) usize {
        return self.array_fragment_ids.len;
    }

    pub fn configureResidentCarry(self: *Run, fragment_index: usize, aliases: []const executable.StateAlias) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return Error.RunQuarantined;
        if (fragment_index >= self.array_fragment_ids.len) return Error.HybridSlotFailed;
        const frag = self.loaded.loadedFragment(self.array_fragment_ids[fragment_index]) orelse return Error.HybridSlotFailed;
        accy_composition.configureFragmentStateAliases(frag, aliases) catch {
            self.poisoned = true;
            return Error.HybridSlotFailed;
        };
    }

    pub fn beginResidentCarry(self: *Run, fragment_index: usize) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return Error.RunQuarantined;
        if (fragment_index >= self.array_fragment_ids.len) return Error.HybridSlotFailed;
        const frag = self.loaded.loadedFragment(self.array_fragment_ids[fragment_index]) orelse return Error.HybridSlotFailed;
        accy_composition.beginResidentCarry(frag) catch {
            self.poisoned = true;
            return Error.HybridSlotFailed;
        };
    }

    pub fn flushResidentCarry(self: *Run, fragment_index: usize, destinations: []const ?[]u8) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return Error.RunQuarantined;
        if (fragment_index >= self.array_fragment_ids.len) return Error.HybridSlotFailed;
        const frag = self.loaded.loadedFragment(self.array_fragment_ids[fragment_index]) orelse return Error.HybridSlotFailed;
        accy_composition.flushResidentCarry(frag, destinations) catch {
            self.poisoned = true;
            return Error.HybridSlotFailed;
        };
    }

    pub fn call(
        self: *Run,
        held: ?[]const u64,
        arguments: [*]const u64,
        answer: [*]u64,
        workspace: [*]u64,
        draw_input: *[4]u64,
    ) !executable.LaunchStatistics {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        defer self.busy.store(0, .release);
        if (self.poisoned) return Error.RunQuarantined;

        if (held) |words| {
            if (words.len != 0) {
                const ptr = @intFromPtr(words.ptr);
                if (ptr != self.registered_held_ptr or words.len != self.registered_held_len) {
                    for (self.array_fragment_ids) |fid| {
                        if (self.loaded.loadedFragment(fid)) |frag| {
                            if (self.registered_held_len != 0) {
                                accy_composition.clearImmutableHostRanges(frag) catch {
                                    self.poisoned = true;
                                    return Error.HybridSlotFailed;
                                };
                            }
                            accy_composition.registerImmutableHostRange(frag, std.mem.sliceAsBytes(words)) catch {
                                self.poisoned = true;
                                return Error.HybridSlotFailed;
                            };
                        }
                    }
                    self.registered_held_ptr = ptr;
                    self.registered_held_len = words.len;
                }
            }
        }

        var before_launches: u64 = 0;
        for (self.array_fragment_ids) |fid| {
            const ev = accy_composition.backendRuntimeEvidence(self.loaded.loadedFragment(fid).?) catch continue;
            before_launches += ev.accepted_launches;
        }

        self.loaded.clearSlotStatus();
        const ctx_addr: u64 = @intFromPtr(self.loaded.contextPointer());
        if (held) |words| {
            const holding: engine.HybridHolding = @ptrCast(self.native);
            holding(arguments, answer, workspace, draw_input, words.ptr, ctx_addr);
        } else {
            self.native(arguments, answer, workspace, draw_input, ctx_addr);
        }

        if (self.loaded.slotStatus() != .ok) {
            self.poisoned = true;
            return Error.HybridSlotFailed;
        }

        var after_launches: u64 = 0;
        for (self.array_fragment_ids) |fid| {
            const ev = accy_composition.backendRuntimeEvidence(self.loaded.loadedFragment(fid).?) catch continue;
            if (ev.poisoned) {
                self.poisoned = true;
                return Error.HybridSlotFailed;
            }
            after_launches += ev.accepted_launches;
        }

        const delta = after_launches -| before_launches;
        return .{
            .accepted = delta,
            .nonempty_grid = delta,
        };
    }

    pub fn destroy(self: *Run) !void {
        while (self.busy.cmpxchgWeak(0, 1, .acquire, .monotonic) != null) std.atomic.spinLoopHint();
        errdefer self.busy.store(0, .release);
        const allocator = self.allocator;
        if (self.poisoned) {
            try self.state.handle().synchronize(.{ .scope = .device });
        }
        self.loaded.deinit();
        self.machine.release(self.engine_handle) catch {};
        self.machine.deinit();
        self.state.deinit();
        allocator.destroy(self.state);
        allocator.free(self.array_fragment_ids);
        allocator.destroy(self);
    }
};
