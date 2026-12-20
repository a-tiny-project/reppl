const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const artifact_product = @import("../artifact/root.zig");
const tuning_mod = @import("tuning.zig");
const preparation = @import("../preparation/root.zig");
const control = preparation.control;

pub const product_name = "accy.exec";

pub const Provenance = struct {
    target_profile: gpu_abi.TargetProfile,
    numerical_profile: preparation.NumericalProfile,
    partition_fingerprint: ?u64 = null,

    pub fn eql(self: Provenance, other: Provenance) bool {
        return self.target_profile.eql(other.target_profile) and
            self.numerical_profile == other.numerical_profile and
            self.partition_fingerprint == other.partition_fingerprint;
    }
};

pub const LaunchStatistics = struct {
    accepted: u64 = 0,
    nonempty_grid: u64 = 0,
    saturated: bool = false,

    pub fn record(self: *LaunchStatistics, geometry: gpu_abi.LaunchGeometry) void {
        self.increment(&self.accepted);
        for (geometry.grid) |extent| if (extent == 0) return;
        for (geometry.threadgroup) |extent| if (extent == 0) return;
        self.increment(&self.nonempty_grid);
    }

    pub fn merge(self: *LaunchStatistics, other: LaunchStatistics) void {
        if (other.saturated) self.saturated = true;
        self.add(&self.accepted, other.accepted);
        self.add(&self.nonempty_grid, other.nonempty_grid);
    }

    fn increment(self: *LaunchStatistics, counter: *u64) void {
        if (counter.* == std.math.maxInt(u64)) {
            self.saturated = true;
        } else counter.* += 1;
    }

    fn add(self: *LaunchStatistics, counter: *u64, delta: u64) void {
        const next, const overflow = @addWithOverflow(counter.*, delta);
        if (overflow != 0) {
            counter.* = std.math.maxInt(u64);
            self.saturated = true;
        } else {
            counter.* = next;
        }
    }
};

pub const LaunchOptions = struct {
    stream: ?gpu.StreamHandle = null,
    wait_events: []const gpu.EventHandle = &.{},
    signal_event: ?gpu.EventHandle = null,
    tuning: LaunchTuning = .{},
    runtime_scalar_arguments: []const gpu_abi.ScalarArgument = &.{},
};

pub const LaunchGraphNode = struct {
    kernel_index: usize,
    stream: ?gpu.StreamHandle = null,
    wait_events: []const gpu.EventHandle = &.{},
    signal_event: ?gpu.EventHandle = null,
    tuning: LaunchTuning = .{},
    runtime_scalar_arguments: []const gpu_abi.ScalarArgument = &.{},
};

pub const LaunchGraphDependency = struct {
    producer_node_index: usize,
    consumer_node_index: usize,
    slot_id: usize,
};

pub const LaunchGraphPlan = struct {
    nodes: []const LaunchGraphNode,
    dependencies: []const LaunchGraphDependency = &.{},
    control: control.Tape = .{},
    validated: bool = false,
};

pub const OwnedLaunchGraphPlan = struct {
    allocator: std.mem.Allocator,
    nodes: []LaunchGraphNode,
    dependencies: []LaunchGraphDependency,
    control: control.Tape = .{},
    control_storage: ?std.heap.ArenaAllocator = null,
    tuning_selections: []LaunchTuningSelection = &.{},
    validated: bool = false,

    pub fn deinit(self: *OwnedLaunchGraphPlan) void {
        if (self.control_storage) |*storage| storage.deinit();
        if (self.nodes.len != 0) self.allocator.free(self.nodes);
        if (self.dependencies.len != 0) self.allocator.free(self.dependencies);
        if (self.tuning_selections.len != 0) self.allocator.free(self.tuning_selections);
        self.* = undefined;
    }

    pub fn plan(self: *const OwnedLaunchGraphPlan) LaunchGraphPlan {
        return .{
            .nodes = self.nodes,
            .dependencies = self.dependencies,
            .control = self.control,
            .validated = self.validated,
        };
    }

    pub fn controlMetadataBytes(self: *const OwnedLaunchGraphPlan) error{Overflow}!usize {
        var bytes: usize = 0;
        try countControlBytes(&bytes, control.Instruction, self.control.instructions.len);
        for (self.control.instructions) |instruction| switch (instruction) {
            .begin => |loop| {
                try countControlBytes(&bytes, control.Carry, loop.carries.len);
                for (loop.carries) |carry| {
                    try countControlBytes(&bytes, control.RowTerm, carry.initial.offset.terms.len);
                    if (carry.forwarded) |view| try countControlBytes(&bytes, control.RowTerm, view.offset.terms.len);
                }
            },
            .launch => |launch| {
                try countControlBytes(&bytes, control.BufferBinding, launch.buffers.len);
                for (launch.buffers) |buffer| {
                    try countControlBytes(&bytes, control.RowTerm, buffer.view.offset.terms.len);
                }
                try countControlBytes(&bytes, control.ScalarBinding, launch.scalars.len);
                for (launch.scalars) |scalar| if (scalar.expression == .byte_offset) {
                    try countControlBytes(
                        &bytes,
                        control.RowTerm,
                        scalar.expression.byte_offset.terms.len,
                    );
                };
            },
            .end => {},
        };
        return bytes;
    }

    pub fn copyWithLaunchOptions(
        self: *const OwnedLaunchGraphPlan,
        allocator: std.mem.Allocator,
        launch_options: LaunchOptions,
    ) gpu.BackendError!OwnedLaunchGraphPlan {
        var control_storage = std.heap.ArenaAllocator.init(allocator);
        errdefer control_storage.deinit();
        const copied_control = control.copyInto(
            control_storage.allocator(),
            self.control,
        ) catch return error.OutOfMemory;
        const nodes = allocator.alloc(
            LaunchGraphNode,
            self.nodes.len,
        ) catch return error.OutOfMemory;
        errdefer allocator.free(nodes);

        for (nodes, 0..) |*node, index| {
            node.* = self.nodes[index];
            node.stream = launch_options.stream;
            node.wait_events = if (index == 0) launch_options.wait_events else &.{};
            node.signal_event = if (index + 1 == nodes.len) launch_options.signal_event else null;
            node.tuning = launch_options.tuning;
            node.runtime_scalar_arguments = launch_options.runtime_scalar_arguments;
        }

        var dependencies: []LaunchGraphDependency = &.{};
        if (self.dependencies.len != 0) {
            dependencies = allocator.dupe(
                LaunchGraphDependency,
                self.dependencies,
            ) catch return error.OutOfMemory;
        }
        errdefer if (dependencies.len != 0) allocator.free(dependencies);

        return .{
            .allocator = allocator,
            .nodes = nodes,
            .dependencies = dependencies,
            .control = copied_control,
            .control_storage = control_storage,
        };
    }

    pub fn applyMeasuredLaunchTuning(
        self: *OwnedLaunchGraphPlan,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        measurements: []const LaunchCandidateMeasurement,
    ) gpu.BackendError!void {
        if (self.nodes.len != artifact_plan.kernels.items.len) return error.InvalidArtifact;

        var selection_count: usize = 0;
        for (self.nodes) |node| {
            if (node.kernel_index >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
            const planned = artifact_plan.kernels.items[node.kernel_index];
            if (try selectedLaunchMeasurement(planned, measurements)) |_| selection_count += 1;
        }

        var new_selections: []LaunchTuningSelection = &.{};
        if (selection_count != 0) {
            new_selections = self.allocator.alloc(
                LaunchTuningSelection,
                selection_count,
            ) catch return error.OutOfMemory;
        }
        errdefer if (new_selections.len != 0) self.allocator.free(new_selections);

        var selection_index: usize = 0;
        for (self.nodes) |node| {
            const planned = artifact_plan.kernels.items[node.kernel_index];
            if (try selectedLaunchMeasurement(planned, measurements)) |measurement| {
                new_selections[selection_index] = .{
                    .kernel_id = measurement.kernel_id,
                    .candidate_index = measurement.candidate_index,
                    .median_ns = measurement.median_ns,
                    .sample_count = measurement.sample_count,
                };
                selection_index += 1;
            }
        }

        self.installLaunchTuningSelections(artifact_plan, new_selections);
    }

    pub fn applyCachedLaunchTuning(
        self: *OwnedLaunchGraphPlan,
        caps: gpu.BackendCapabilities,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        cache: *const LaunchTuningCache,
    ) gpu.BackendError!void {
        if (self.nodes.len != artifact_plan.kernels.items.len) return error.InvalidArtifact;

        var selection_count: usize = 0;
        for (self.nodes) |node| {
            if (node.kernel_index >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
            const planned = artifact_plan.kernels.items[node.kernel_index];
            if (try cache.selectionForKernel(caps, planned)) |_| selection_count += 1;
        }

        var new_selections: []LaunchTuningSelection = &.{};
        if (selection_count != 0) {
            new_selections = self.allocator.alloc(
                LaunchTuningSelection,
                selection_count,
            ) catch return error.OutOfMemory;
        }
        errdefer if (new_selections.len != 0) self.allocator.free(new_selections);

        var selection_index: usize = 0;
        for (self.nodes) |node| {
            const planned = artifact_plan.kernels.items[node.kernel_index];
            if (try cache.selectionForKernel(caps, planned)) |selection| {
                new_selections[selection_index] = selection;
                selection_index += 1;
            }
        }

        self.installLaunchTuningSelections(artifact_plan, new_selections);
    }

    fn installLaunchTuningSelections(
        self: *OwnedLaunchGraphPlan,
        artifact_plan: *const artifact_product.BackendArtifactPlan,
        new_selections: []LaunchTuningSelection,
    ) void {
        if (self.tuning_selections.len != 0) self.allocator.free(self.tuning_selections);
        self.tuning_selections = new_selections;
        var selection_index: usize = 0;
        for (self.nodes) |*node| {
            node.tuning = .{};
            const planned = artifact_plan.kernels.items[node.kernel_index];
            if (selection_index < self.tuning_selections.len and
                self.tuning_selections[selection_index].kernel_id == planned.kernel_id)
            {
                node.tuning.selections = self.tuning_selections[selection_index .. selection_index +
                    1];
                selection_index += 1;
            }
        }
    }
};

fn countControlBytes(bytes: *usize, comptime T: type, count: usize) error{Overflow}!void {
    bytes.* = try std.math.add(usize, bytes.*, try std.math.mul(usize, @sizeOf(T), count));
}

const CompiledFragmentState = struct {
    allocator: std.mem.Allocator,
    artifact_plan: artifact_product.BackendArtifactPlan,
    artifact_fingerprint: u64,
    launch_plan: OwnedLaunchGraphPlan,
    fingerprint_value: u64,

    fn deinit(self: *CompiledFragmentState) void {
        self.launch_plan.deinit();
        self.artifact_plan.deinit();
        self.* = undefined;
    }
};

pub const CompiledFragment = opaque {
    fn stateConst(self: *const CompiledFragment) *const CompiledFragmentState {
        return @ptrCast(@alignCast(self));
    }

    fn stateMut(self: *CompiledFragment) *CompiledFragmentState {
        return @ptrCast(@alignCast(self));
    }

    pub fn init(
        allocator: std.mem.Allocator,
        artifact_module: *artifact_product.ArtifactJob,
    ) !*CompiledFragment {
        var artifact_plan = try artifact_module.copyArtifactPlan(allocator);
        errdefer artifact_plan.deinit();

        var launch_plan = try createDataflowLaunchGraphPlan(allocator, &artifact_plan, .{});
        errdefer launch_plan.deinit();

        const artifact_fingerprint = artifact_module.fingerprint();
        const product_stamp = fragmentProductStamp(
            artifact_fingerprint,
            launchGraphFingerprint(launch_plan.plan()),
        );

        const state = allocator.create(CompiledFragmentState) catch return error.OutOfMemory;
        errdefer allocator.destroy(state);
        state.* = .{
            .allocator = allocator,
            .artifact_plan = artifact_plan,
            .artifact_fingerprint = artifact_fingerprint,
            .launch_plan = launch_plan,
            .fingerprint_value = product_stamp.fingerprint,
        };
        const fragment: *CompiledFragment = @ptrCast(state);
        try fragment.verify();
        return fragment;
    }

    pub fn initWithLaunchPlan(
        allocator: std.mem.Allocator,
        artifact_module: *artifact_product.ArtifactJob,
        launch_plan: OwnedLaunchGraphPlan,
    ) !*CompiledFragment {
        var owned_launch_plan = launch_plan;
        errdefer owned_launch_plan.deinit();

        var artifact_plan = try artifact_module.copyArtifactPlan(allocator);
        errdefer artifact_plan.deinit();

        const artifact_fingerprint = artifact_module.fingerprint();
        const product_stamp = fragmentProductStamp(
            artifact_fingerprint,
            launchGraphFingerprint(owned_launch_plan.plan()),
        );

        const state = allocator.create(CompiledFragmentState) catch return error.OutOfMemory;
        errdefer allocator.destroy(state);
        state.* = .{
            .allocator = allocator,
            .artifact_plan = artifact_plan,
            .artifact_fingerprint = artifact_fingerprint,
            .launch_plan = owned_launch_plan,
            .fingerprint_value = product_stamp.fingerprint,
        };
        const fragment: *CompiledFragment = @ptrCast(state);
        try fragment.verify();
        return fragment;
    }

    pub fn deinit(self: *CompiledFragment) void {
        const state = self.stateMut();
        const allocator = state.allocator;
        state.deinit();
        allocator.destroy(state);
    }

    pub fn verify(self: *const CompiledFragment) !void {
        const state = self.stateConst();
        try validateLaunchGraph(
            state.allocator,
            &state.artifact_plan,
            state.launch_plan.plan(),
            false,
        );
    }

    pub fn fingerprint(self: *const CompiledFragment) u64 {
        return self.stateConst().fingerprint_value;
    }

    pub fn artifactFingerprint(self: *const CompiledFragment) u64 {
        return self.stateConst().artifact_fingerprint;
    }

    pub fn productStamp(self: *const CompiledFragment) choir.product.incremental.ProductStamp {
        return choir.product.incremental.productStamp(product_name, self.fingerprint());
    }

    pub fn artifactPlan(self: *const CompiledFragment) *const artifact_product.BackendArtifactPlan {
        return &self.stateConst().artifact_plan;
    }

    pub fn provenance(self: *const CompiledFragment) Provenance {
        const plan = self.artifactPlan();
        return .{
            .target_profile = plan.target_profile,
            .numerical_profile = plan.numerical_profile,
            .partition_fingerprint = plan.partition_fingerprint,
        };
    }

    pub fn launchPlan(self: *const CompiledFragment) LaunchGraphPlan {
        return self.stateConst().launch_plan.plan();
    }

    pub fn kernelCount(self: *const CompiledFragment) usize {
        return self.artifactPlan().kernelCount();
    }

    pub fn createLaunchGraphPlan(
        self: *const CompiledFragment,
        allocator: std.mem.Allocator,
        launch_options: LaunchOptions,
    ) gpu.BackendError!OwnedLaunchGraphPlan {
        const state = self.stateConst();
        var graph = try state.launch_plan.copyWithLaunchOptions(allocator, launch_options);
        errdefer graph.deinit();
        const view = graph.plan();
        try validateLaunchGraph(
            allocator,
            self.artifactPlan(),
            view,
            launchGraphNeedsDependencyEvents(view),
        );
        graph.validated = true;
        return graph;
    }
};

pub fn compileFragmentFromArtifactJob(
    allocator: std.mem.Allocator,
    artifact_module: *artifact_product.ArtifactJob,
) !*CompiledFragment {
    return try CompiledFragment.init(allocator, artifact_module);
}

pub fn compileFragmentFromArtifactJobWithLaunchPlan(
    allocator: std.mem.Allocator,
    artifact_module: *artifact_product.ArtifactJob,
    launch_plan: OwnedLaunchGraphPlan,
) !*CompiledFragment {
    return try CompiledFragment.initWithLaunchPlan(allocator, artifact_module, launch_plan);
}

pub fn createDataflowLaunchGraphPlan(
    allocator: std.mem.Allocator,
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    launch_options: LaunchOptions,
) gpu.BackendError!OwnedLaunchGraphPlan {
    const kernel_count = artifact_plan.kernels.items.len;
    const nodes = allocator.alloc(LaunchGraphNode, kernel_count) catch return error.OutOfMemory;
    errdefer allocator.free(nodes);

    const scheduled = allocator.alloc(bool, kernel_count) catch return error.OutOfMemory;
    defer allocator.free(scheduled);
    @memset(scheduled, false);

    const kernel_to_node = allocator.alloc(usize, kernel_count) catch return error.OutOfMemory;
    defer allocator.free(kernel_to_node);
    @memset(kernel_to_node, std.math.maxInt(usize));

    for (nodes, 0..) |*node, node_index| {
        const kernel_index = nextReadyKernelIndex(artifact_plan, scheduled) orelse
            return error.InvalidArtifact;
        scheduled[kernel_index] = true;
        kernel_to_node[kernel_index] = node_index;
        node.* = .{
            .kernel_index = kernel_index,
            .stream = launch_options.stream,
            .wait_events = if (node_index == 0) launch_options.wait_events else &.{},
            .signal_event = if (node_index + 1 == kernel_count)
                launch_options.signal_event
            else
                null,
            .tuning = launch_options.tuning,
            .runtime_scalar_arguments = launch_options.runtime_scalar_arguments,
        };
    }

    var dependencies: std.ArrayListUnmanaged(LaunchGraphDependency) = .empty;
    errdefer dependencies.deinit(allocator);

    for (nodes, 0..) |consumer_node, consumer_node_index| {
        const consumer = artifact_plan.kernels.items[consumer_node.kernel_index];
        var consumed = ConsumedSlots.init(consumer);
        while (consumed.next()) |slot_id| {
            const producer_index = producerKernelIndexForConsumedSlot(
                artifact_plan,
                slot_id,
                consumer_node.kernel_index,
            ) orelse continue;
            if (producer_index == consumer_node.kernel_index) continue;
            const producer_node_index = kernel_to_node[producer_index];
            if (producer_node_index == std.math.maxInt(usize)) return error.InvalidArtifact;
            const dependency = LaunchGraphDependency{
                .producer_node_index = producer_node_index,
                .consumer_node_index = consumer_node_index,
                .slot_id = slot_id,
            };
            if (dependencyExists(
                dependencies.items,
                dependency.producer_node_index,
                dependency.consumer_node_index,
                dependency.slot_id,
            )) continue;
            dependencies.append(allocator, dependency) catch return error.OutOfMemory;
        }
    }

    var control_storage = std.heap.ArenaAllocator.init(allocator);
    errdefer control_storage.deinit();
    const copied_control = control.copyInto(
        control_storage.allocator(),
        artifact_plan.control,
    ) catch return error.OutOfMemory;
    for (@constCast(copied_control.instructions)) |*instruction| {
        if (instruction.* != .launch) continue;
        const kernel_index = instruction.launch.node;
        if (kernel_index >= kernel_to_node.len) return error.InvalidArtifact;
        instruction.launch.node = std.math.cast(
            u32,
            kernel_to_node[kernel_index],
        ) orelse return error.InvalidArtifact;
    }
    return .{
        .allocator = allocator,
        .nodes = nodes,
        .dependencies = dependencies.toOwnedSlice(allocator) catch return error.OutOfMemory,
        .control = copied_control,
        .control_storage = control_storage,
    };
}

pub fn launchGraphFingerprint(graph: LaunchGraphPlan) u64 {
    var hasher = choir.product.incremental.FingerprintBuilder{};
    hasher.updateBytes("accy.exec.launch_graph");
    hashU64(&hasher, graph.control.fingerprint());
    hashU64(&hasher, graph.nodes.len);
    for (graph.nodes) |node| {
        hashU64(&hasher, node.kernel_index);
    }
    hashU64(&hasher, graph.dependencies.len);
    for (graph.dependencies) |dependency| {
        hashU64(&hasher, dependency.producer_node_index);
        hashU64(&hasher, dependency.consumer_node_index);
        hashU64(&hasher, dependency.slot_id);
    }
    hashU64(&hasher, graph.control.fingerprint());
    return hasher.finish();
}

pub fn validateLaunchGraph(
    scratch: std.mem.Allocator,
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    graph: LaunchGraphPlan,
    dependency_events: bool,
) gpu.BackendError!void {
    if (graph.nodes.len != artifact_plan.kernels.items.len) return error.InvalidArtifact;
    const seen = scratch.alloc(
        bool,
        artifact_plan.kernels.items.len,
    ) catch return error.OutOfMemory;
    defer scratch.free(seen);
    @memset(seen, false);
    for (graph.nodes) |node| {
        if (node.kernel_index >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
        if (seen[node.kernel_index]) return error.InvalidArtifact;
        seen[node.kernel_index] = true;
    }
    for (graph.dependencies, 0..) |dependency, dependency_index| {
        if (dependency.producer_node_index >= graph.nodes.len) return error.InvalidArtifact;
        if (dependency.consumer_node_index >= graph.nodes.len) return error.InvalidArtifact;
        if (dependency.producer_node_index == dependency.consumer_node_index) {
            return error.InvalidArtifact;
        }
        if (dependency.producer_node_index >= dependency.consumer_node_index) {
            return error.InvalidArtifact;
        }
        if (dependencyExists(
            graph.dependencies[0..dependency_index],
            dependency.producer_node_index,
            dependency.consumer_node_index,
            dependency.slot_id,
        )) {
            return error.InvalidArtifact;
        }
        const producer = graph.nodes[dependency.producer_node_index];
        const consumer = graph.nodes[dependency.consumer_node_index];
        if (dependency_events and producer.stream == null) return error.LaunchArgumentMismatch;
        if (artifact_plan.kernels.items[producer.kernel_index].output_slot_id !=
            dependency.slot_id) return error.InvalidArtifact;
        if (!kernelConsumesSlot(
            artifact_plan.kernels.items[consumer.kernel_index],
            dependency.slot_id,
        )) return error.InvalidArtifact;
    }
    try validateLaunchGraphDependencyClosure(artifact_plan, graph);
}

pub fn launchGraphNeedsDependencyEvents(graph: LaunchGraphPlan) bool {
    for (graph.dependencies) |dependency| {
        if (dependency.producer_node_index >= graph.nodes.len) return false;
        if (dependency.consumer_node_index >= graph.nodes.len) return false;
        const producer = graph.nodes[dependency.producer_node_index];
        const consumer = graph.nodes[dependency.consumer_node_index];
        if (!sameLaunchStream(producer.stream, consumer.stream)) return true;
    }
    return false;
}

fn sameLaunchStream(lhs: ?gpu.StreamHandle, rhs: ?gpu.StreamHandle) bool {
    if (lhs == null and rhs == null) return true;
    if (lhs == null or rhs == null) return false;
    return lhs.?.id == rhs.?.id and lhs.?.backend == rhs.?.backend;
}

fn producerKernelIndexForConsumedSlot(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    slot_id: usize,
    consumer_kernel_index: usize,
) ?usize {
    var preceding_producer: ?usize = null;
    for (artifact_plan.kernels.items[0..consumer_kernel_index], 0..) |kernel, index| {
        if (kernel.output_slot_id == slot_id) preceding_producer = index;
    }
    if (preceding_producer) |producer| return producer;

    var unique_producer: ?usize = null;
    for (artifact_plan.kernels.items, 0..) |kernel, index| {
        if (kernel.output_slot_id != slot_id) continue;
        if (unique_producer != null) return null;
        unique_producer = index;
    }
    if (unique_producer) |producer| {
        if (producer != consumer_kernel_index) return producer;
    }
    return null;
}

fn nextReadyKernelIndex(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    scheduled: []const bool,
) ?usize {
    for (artifact_plan.kernels.items, 0..) |_, kernel_index| {
        if (scheduled[kernel_index]) continue;
        if (kernelDependenciesScheduled(artifact_plan, scheduled, kernel_index)) {
            return kernel_index;
        }
    }
    return null;
}

fn kernelDependenciesScheduled(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    scheduled: []const bool,
    consumer_kernel_index: usize,
) bool {
    const consumer = artifact_plan.kernels.items[consumer_kernel_index];
    var consumed = ConsumedSlots.init(consumer);
    while (consumed.next()) |slot_id| {
        const producer_index = producerKernelIndexForConsumedSlot(
            artifact_plan,
            slot_id,
            consumer_kernel_index,
        ) orelse continue;
        if (producer_index == consumer_kernel_index) continue;
        if (!scheduled[producer_index]) return false;
    }
    return true;
}

fn validateLaunchGraphDependencyClosure(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    graph: LaunchGraphPlan,
) gpu.BackendError!void {
    for (graph.nodes, 0..) |consumer_node, consumer_node_index| {
        const consumer = artifact_plan.kernels.items[consumer_node.kernel_index];
        var consumed = ConsumedSlots.init(consumer);
        while (consumed.next()) |slot_id| {
            const producer_node_index = producerNodeIndexForConsumedSlot(
                artifact_plan,
                graph,
                slot_id,
                consumer_node.kernel_index,
            ) orelse continue;
            if (producer_node_index == consumer_node_index) continue;
            if (producer_node_index >= consumer_node_index) return error.InvalidArtifact;
            if (!dependencyExists(
                graph.dependencies,
                producer_node_index,
                consumer_node_index,
                slot_id,
            )) {
                return error.InvalidArtifact;
            }
        }
    }
}

fn producerNodeIndexForConsumedSlot(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    graph: LaunchGraphPlan,
    slot_id: usize,
    consumer_kernel_index: usize,
) ?usize {
    const producer_kernel_index = producerKernelIndexForConsumedSlot(
        artifact_plan,
        slot_id,
        consumer_kernel_index,
    ) orelse return null;
    for (graph.nodes, 0..) |node, node_index| {
        if (node.kernel_index == producer_kernel_index) return node_index;
    }
    return null;
}

fn dependencyExists(
    dependencies: []const LaunchGraphDependency,
    producer_node_index: usize,
    consumer_node_index: usize,
    slot_id: usize,
) bool {
    for (dependencies) |dependency| {
        if (dependency.producer_node_index != producer_node_index) continue;
        if (dependency.consumer_node_index != consumer_node_index) continue;
        if (dependency.slot_id != slot_id) continue;
        return true;
    }
    return false;
}

const ConsumedSlots = struct {
    inputs: []const usize,
    output: ?usize,
    position: usize = 0,

    fn init(kernel: artifact_product.PlannedKernel) ConsumedSlots {
        return .{
            .inputs = kernel.input_slot_ids,
            .output = if (kernel.output_access == .read_write) kernel.output_slot_id else null,
        };
    }

    fn next(self: *ConsumedSlots) ?usize {
        if (self.position < self.inputs.len) {
            defer self.position += 1;
            return self.inputs[self.position];
        }
        defer self.output = null;
        return self.output;
    }
};

fn kernelConsumesSlot(kernel: artifact_product.PlannedKernel, slot_id: usize) bool {
    var consumed = ConsumedSlots.init(kernel);
    while (consumed.next()) |input_slot_id| {
        if (input_slot_id == slot_id) return true;
    }
    return false;
}

pub fn fragmentProductStamp(
    artifact_fingerprint: u64,
    launch_graph_fingerprint: u64,
) choir.product.incremental.ProductStamp {
    const artifact_stamp = choir.product.incremental.productStamp(
        artifact_product.product_name,
        artifact_fingerprint,
    );
    return choir.product.incremental.derivedProductStamp(
        product_name,
        &.{artifact_stamp},
        launch_graph_fingerprint,
    );
}

fn hashU64(hasher: *choir.product.incremental.FingerprintBuilder, value: u64) void {
    hasher.updateU64(value);
}

const LaunchCandidateMeasurement = tuning_mod.LaunchCandidateMeasurement;
const LaunchTuningSelection = tuning_mod.LaunchTuningSelection;
const LaunchTuningCache = tuning_mod.LaunchTuningCache;
const LaunchTuning = tuning_mod.LaunchTuning;
const selectedLaunchMeasurement = tuning_mod.selectedLaunchMeasurement;

fn appendTestKernel(
    allocator: std.mem.Allocator,
    artifact_plan: *artifact_product.BackendArtifactPlan,
    kernel_id: usize,
    output_slot_id: usize,
    input_slot_ids: []const usize,
) !void {
    const inputs = try allocator.dupe(usize, input_slot_ids);
    errdefer allocator.free(inputs);

    const entry_name = if (kernel_id == 0) "kernel0" else "kernel1";
    const compile_entry_name = try allocator.dupe(u8, entry_name);
    var compile_entry_owned = true;
    errdefer if (compile_entry_owned) allocator.free(compile_entry_name);

    var artifact = try gpu.KernelArtifact.init(allocator, .{
        .backend = .cuda,
        .format = .cuda_ptx,
        .entry_name = entry_name,
        .argument_count = 0,
    });
    errdefer artifact.deinit();

    try artifact_plan.kernels.append(allocator, .{
        .compile = .{
            .source = .tensor,
            .launch = .generic,
            .format = .cuda_ptx,
            .entry_name = compile_entry_name,
            .argument_count = 0,
            .required_dtypes = gpu_abi.DTypeSet.init(&.{.f32}),
            .payload = .none,
            .payload_byte_count = 0,
        },
        .kernel_id = kernel_id,
        .work_item_id = kernel_id,
        .output_slot_id = output_slot_id,
        .input_slot_ids = inputs,
        .output_layout_fingerprint = 0,
        .input_layout_fingerprint = 0,
        .element_count = 1,
        .op_count = 1,
        .resources = .{
            .element_count = 1,
            .element_size = 4,
            .op_count = 1,
        },
        .artifact = artifact,
        .launch_resources = .{
            .format = .cuda_ptx,
            .element_count = 1,
            .geometry = .{
                .grid = .{ 1, 1, 1 },
                .threadgroup = .{ 1, 1, 1 },
            },
        },
        .element_count_argument = .none,
        .element_count_argument_value = 0,
        .runtime_scalar_argument_count = 0,
        .runtime_scalar_defaults = &.{},
        .static_arguments = &.{},
    });
    compile_entry_owned = false;
}

pub fn testArtifactPayloadOwnershipIdentity() !void {
    const allocator = std.testing.allocator;
    var plan = artifact_product.BackendArtifactPlan.init(allocator, .{
        .backend_kind = .cuda,
        .artifact_format = .cuda_ptx,
    });
    var plan_owned = true;
    defer if (plan_owned) plan.deinit();
    try appendTestKernel(allocator, &plan, 0, 0, &.{});
    var payload = [_]u8{ 0x12, 0x34, 0x56, 0x78 };
    plan.kernels.items[0].artifact.setBorrowedBytes(&payload);
    const borrowed_identity = artifact_product.artifactPlanFingerprint(&plan);
    const job = try artifact_product.ArtifactJob.init(allocator, plan);
    plan_owned = false;
    var job_owned = true;
    defer if (job_owned) job.deinit();
    const borrowed = try CompiledFragment.init(allocator, job);
    defer borrowed.deinit();
    try std.testing.expectEqual(.owned, borrowed.artifactPlan().kernels.items[0].artifact.payload_ownership);
    try std.testing.expectEqual(borrowed_identity, artifact_product.artifactPlanFingerprint(borrowed.artifactPlan()));
    try std.testing.expectEqual(borrowed_identity, borrowed.artifactFingerprint());
    try job.artifact_plan.kernels.items[0].artifact.setOwnedBytes(&payload);
    const owned = try CompiledFragment.init(allocator, job);
    defer owned.deinit();
    try std.testing.expectEqual(borrowed_identity, owned.artifactFingerprint());
    try std.testing.expectEqual(borrowed.fingerprint(), owned.fingerprint());
    job.deinit();
    job_owned = false;
    @memset(&payload, 0);
    try std.testing.expectEqualSlices(u8, &.{ 0x12, 0x34, 0x56, 0x78 }, borrowed.artifactPlan().kernels.items[0].artifact.payload.bytes);
    try std.testing.expectEqualSlices(u8, &.{ 0x12, 0x34, 0x56, 0x78 }, owned.artifactPlan().kernels.items[0].artifact.payload.bytes);
    var copied = try owned.artifactPlan().copy(allocator);
    defer copied.deinit();
    const external = [_]u8{ 0x12, 0x34, 0x56, 0x78 };
    copied.kernels.items[0].artifact.setBorrowedBytes(&external);
    try std.testing.expectEqual(borrowed_identity, artifact_product.artifactPlanFingerprint(&copied));
    const restored_job = try artifact_product.ArtifactJob.init(allocator, try copied.copy(allocator));
    defer restored_job.deinit();
    const restored = try CompiledFragment.init(allocator, restored_job);
    defer restored.deinit();
    try std.testing.expectEqual(borrowed.fingerprint(), restored.fingerprint());
}
