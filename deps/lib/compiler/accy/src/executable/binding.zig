const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const artifact_product = @import("../artifact/root.zig");
const control = @import("control.zig");

const BackendArtifactPlan = artifact_product.BackendArtifactPlan;
const BackendMemoryPlan = artifact_product.plan.BackendMemoryPlan;
const PlannedSlot = artifact_product.PlannedSlot;

pub const SlotBinding = struct {
    slot_id: usize,
    binding: gpu.BufferBinding,
};

pub const ElementCountBufferBinding = struct {
    kernel_id: usize,
    binding: gpu.BufferBinding,
};

const BackendPlanBuffer = struct {
    allocation_id: usize,
    handle: gpu.BufferHandle,
};

const OutputCopy = struct {
    output_index: usize,
    slot_id: usize,
};

pub const StateAlias = struct {
    input_index: usize,
    output_index: usize,
};

const InputUpdate = struct {
    handle: ?gpu.BufferHandle,
    allocation: ?usize,
    byte_size: usize,
    slot_id: usize,
    persistent: bool = false,
    bound: bool = false,
    borrowed_persistent: []const u8 = &.{},
};

const OutputUpdate = struct {
    handle: ?gpu.BufferHandle,
    allocation: ?usize,
    byte_size: usize,
    slot_id: usize,
    imported: bool,
    is_constant: bool,
    aliased_input: ?usize = null,
};

const PreparedLaunchBindingsState = struct {
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    live_buffers: std.ArrayList(gpu.BufferHandle) = .empty,
    slot_bindings: std.ArrayList(SlotBinding) = .empty,
    slot_binding_allocs: std.ArrayList(usize) = .empty,
    plan_buffers: std.ArrayList(BackendPlanBuffer) = .empty,
    count_bindings: std.ArrayList(ElementCountBufferBinding) = .empty,
    output_copies: std.ArrayList(OutputCopy) = .empty,
    borrowed_count: usize = 0,
    input_updates: std.ArrayList(InputUpdate) = .empty,
    output_updates: std.ArrayList(OutputUpdate) = .empty,
    state_aliases: std.ArrayList(StateAlias) = .empty,
    commit_in_allocs: []usize = &.{},
    commit_out_allocs: []usize = &.{},
    commit_new_handles: []gpu.BufferHandle = &.{},
    commit_old_handles: []gpu.BufferHandle = &.{},
    commit_used: []bool = &.{},
    control_reserved: bool = false,

    fn create(
        allocator: std.mem.Allocator,
        handle: gpu.BackendHandle,
    ) !*PreparedLaunchBindingsState {
        const state = try allocator.create(PreparedLaunchBindingsState);
        state.* = .{ .allocator = allocator, .handle = handle };
        return state;
    }

    fn freeCommitScratch(self: *PreparedLaunchBindingsState) void {
        const allocator = self.allocator;
        if (self.commit_used.len != 0) allocator.free(self.commit_used);
        if (self.commit_old_handles.len != 0) allocator.free(self.commit_old_handles);
        if (self.commit_new_handles.len != 0) allocator.free(self.commit_new_handles);
        if (self.commit_out_allocs.len != 0) allocator.free(self.commit_out_allocs);
        if (self.commit_in_allocs.len != 0) allocator.free(self.commit_in_allocs);
        self.commit_used = &.{};
        self.commit_old_handles = &.{};
        self.commit_new_handles = &.{};
        self.commit_out_allocs = &.{};
        self.commit_in_allocs = &.{};
    }

    fn destroy(self: *PreparedLaunchBindingsState) void {
        const allocator = self.allocator;
        std.debug.assert(self.borrowed_count <= self.live_buffers.items.len);
        for (self.live_buffers.items) |buffer| self.handle.destroyObject(buffer.id);
        self.freeCommitScratch();
        self.state_aliases.deinit(allocator);
        self.input_updates.deinit(allocator);
        self.output_updates.deinit(allocator);
        self.output_copies.deinit(allocator);
        self.count_bindings.deinit(allocator);
        self.plan_buffers.deinit(allocator);
        self.slot_binding_allocs.deinit(allocator);
        self.slot_bindings.deinit(allocator);
        self.live_buffers.deinit(allocator);
        self.* = undefined;
        allocator.destroy(self);
    }
};

pub const PreparedLaunchBindings = opaque {
    fn stateConst(self: *const PreparedLaunchBindings) *const PreparedLaunchBindingsState {
        return @ptrCast(@alignCast(self));
    }

    fn stateMut(self: *PreparedLaunchBindings) *PreparedLaunchBindingsState {
        return @ptrCast(@alignCast(self));
    }

    pub fn deinit(self: *PreparedLaunchBindings) void {
        self.stateMut().destroy();
    }
};

pub fn liveBufferCount(bindings: *const PreparedLaunchBindings) usize {
    const state = bindings.stateConst();
    return state.live_buffers.items.len;
}

pub fn bufferHandles(bindings: *const PreparedLaunchBindings) []const gpu.BufferHandle {
    return bindings.stateConst().live_buffers.items;
}

pub fn slotBindings(bindings: *const PreparedLaunchBindings) []const SlotBinding {
    const state = bindings.stateConst();
    return state.slot_bindings.items;
}

pub fn elementCountBindings(
    bindings: *const PreparedLaunchBindings,
) []const ElementCountBufferBinding {
    const state = bindings.stateConst();
    return state.count_bindings.items;
}

pub fn elementCountBindingForKernel(
    bindings: *const PreparedLaunchBindings,
    kernel_id: usize,
) ?gpu.BufferBinding {
    const state = bindings.stateConst();
    for (state.count_bindings.items) |binding| {
        if (binding.kernel_id == kernel_id) return binding.binding;
    }
    return null;
}

pub fn borrowedBufferCount(bindings: *const PreparedLaunchBindings) usize {
    const state = bindings.stateConst();
    std.debug.assert(state.borrowed_count <= state.live_buffers.items.len);
    return state.borrowed_count;
}

pub const BindingMode = enum { copied, borrowed };

pub const StorageRequirements = struct {
    metadata_bytes: usize,
    buffer_handles: usize,
    slot_bindings: usize,
    plan_buffers: usize,
    count_bindings: usize,
    input_updates: usize,
    output_updates: usize,
};

pub fn storageRequirements(plan: *const BackendArtifactPlan, memory: *const BackendMemoryPlan) error{Overflow}!StorageRequirements {
    const handles = try std.math.add(usize, plan.slots.len, plan.kernels.items.len);
    var metadata: usize = @sizeOf(PreparedLaunchBindingsState);
    for ([_]usize{
        try std.math.mul(usize, handles, @sizeOf(gpu.BufferHandle)),
        try std.math.mul(usize, plan.slots.len, @sizeOf(SlotBinding) + @sizeOf(usize)),
        try std.math.mul(usize, memory.allocations.len, @sizeOf(BackendPlanBuffer)),
        try std.math.mul(usize, plan.kernels.items.len, @sizeOf(ElementCountBufferBinding)),
        try std.math.mul(usize, plan.input_slot_ids.len, @sizeOf(InputUpdate)),
        try std.math.mul(usize, plan.output_slot_ids.len, @sizeOf(OutputUpdate) + @sizeOf(OutputCopy)),
    }) |bytes| metadata = try std.math.add(usize, metadata, bytes);
    return .{ .metadata_bytes = metadata, .buffer_handles = handles, .slot_bindings = plan.slots.len, .plan_buffers = memory.allocations.len, .count_bindings = plan.kernels.items.len, .input_updates = plan.input_slot_ids.len, .output_updates = plan.output_slot_ids.len };
}

pub const StorageUse = struct {
    buffer_handles_reserved: usize,
    buffer_handles_used: usize,
    slot_bindings_reserved: usize,
    slot_bindings_used: usize,
};

pub fn storageUse(bindings: *const PreparedLaunchBindings) StorageUse {
    const state = bindings.stateConst();
    return .{
        .buffer_handles_reserved = state.live_buffers.capacity,
        .buffer_handles_used = state.live_buffers.items.len,
        .slot_bindings_reserved = state.slot_bindings.capacity,
        .slot_bindings_used = state.slot_bindings.items.len,
    };
}

pub const ControlRequirements = struct {
    owner_bytes: usize,
    scratch_bytes: usize,
    frames: usize,
    bindings: control.BindingRequirements,
    version_buffers: usize,
    version_alignment: u32,
    maximum_version_buffer_bytes: usize,
    tensor_bytes: usize,
    buffer_handles: usize,
    additional_handle_bytes: usize,
    cold_handle_growth_bytes: usize,
};

pub const ControlStorage = struct {
    const Types = .{
        ?control.View,            ?control.View,     control.CarryState, control.View, u32,
        usize,                    usize,             control.Activation, control.View, gpu_abi.ScalarArgument,
        control.ArgumentIdentity, control.BoundView, gpu.BufferBinding,
    };
    pub const storage_alignment: std.mem.Alignment = blk: {
        var bytes: usize = 1;
        for (Types) |T| bytes = @max(bytes, @alignOf(T));
        break :blk .fromByteUnits(bytes);
    };

    allocator: std.mem.Allocator,
    owner: *PreparedLaunchBindings,
    storage: []align(storage_alignment.toByteUnits()) u8,
    bindings: control.Bindings,
    frames: []control.Activation,
    scratch: control.LaunchScratch,
    buffers: []gpu.BufferBinding,
    empty_buffers: []const gpu.BufferHandle,

    const empty_binding_bytes = @sizeOf(u64);

    pub fn requirements(
        program: *const control.Program,
        plan: *const BackendArtifactPlan,
        minimum_alignment: u32,
    ) !ControlRequirements {
        const needed = try control.BindingRequirements.derive(program, plan.slots.len);
        const counts = [_]usize{
            needed.values,              needed.values,              needed.carries,               needed.versions,
            needed.versions,            needed.occupancy_words,     needed.released_words,        program.frames.len,
            program.needed.max_buffers, program.needed.max_scalars, program.needed.max_arguments, program.needed.max_buffers,
            program.needed.max_buffers,
        };
        var bytes: usize = 0;
        inline for (Types, 0..) |T, index| {
            bytes = std.math.add(usize, bytes, @alignOf(T) - 1) catch
                return error.ControlOverflow;
            bytes &= ~(@as(usize, @alignOf(T)) - 1);
            const array = std.math.mul(usize, counts[index], @sizeOf(T)) catch
                return error.ControlOverflow;
            bytes = std.math.add(usize, bytes, array) catch return error.ControlOverflow;
        }
        var alignment: u64 = 1;
        for (plan.slots) |slot| alignment = @max(alignment, slot.alignment);
        var version_buffers: usize = 0;
        var tensor_bytes: usize = 0;
        for (program.version_classes) |class| {
            if (class.byte_size == 0) continue;
            version_buffers = std.math.add(usize, version_buffers, class.count) catch return error.ControlOverflow;
            const size = std.math.cast(usize, class.byte_size) orelse return error.ControlOverflow;
            const class_bytes = std.math.mul(usize, class.count, size) catch return error.ControlOverflow;
            tensor_bytes = std.math.add(usize, tensor_bytes, class_bytes) catch return error.ControlOverflow;
        }
        const maximum_version_bytes = std.math.cast(usize, needed.version_bytes) orelse return error.ControlOverflow;
        const base_handles = std.math.add(usize, plan.slots.len, plan.kernels.items.len) catch
            return error.ControlOverflow;
        const empty_bytes = std.math.mul(usize, program.needed.max_empty_buffers, empty_binding_bytes) catch
            return error.ControlOverflow;
        tensor_bytes = std.math.add(usize, tensor_bytes, empty_bytes) catch return error.ControlOverflow;
        const additional = std.math.add(usize, version_buffers, program.needed.max_empty_buffers) catch
            return error.ControlOverflow;
        const buffer_handles = std.math.add(usize, base_handles, additional) catch
            return error.ControlOverflow;
        return .{
            .owner_bytes = @sizeOf(ControlStorage),
            .scratch_bytes = bytes,
            .frames = program.frames.len,
            .bindings = needed,
            .version_buffers = version_buffers,
            .version_alignment = try backendAllocationAlignment(alignment, minimum_alignment),
            .maximum_version_buffer_bytes = maximum_version_bytes,
            .tensor_bytes = tensor_bytes,
            .buffer_handles = buffer_handles,
            .additional_handle_bytes = std.math.mul(usize, additional, @sizeOf(gpu.BufferHandle)) catch
                return error.ControlOverflow,
            .cold_handle_growth_bytes = if (additional == 0) 0 else std.math.mul(
                usize,
                buffer_handles,
                @sizeOf(gpu.BufferHandle),
            ) catch return error.ControlOverflow,
        };
    }

    pub fn init(
        allocator: std.mem.Allocator,
        owner: *PreparedLaunchBindings,
        program: *const control.Program,
        plan: *const BackendArtifactPlan,
    ) !ControlStorage {
        const state = owner.stateMut();
        if (state.control_reserved) return error.InvalidControl;
        const needed = try requirements(program, plan, try backendMinBufferAlignment(state.handle));
        const storage = try allocator.alignedAlloc(u8, storage_alignment, needed.scratch_bytes);
        errdefer allocator.free(storage);
        var fixed = std.heap.FixedBufferAllocator.init(storage);
        const scratch_allocator = fixed.allocator();
        const base = try scratch_allocator.alloc(?control.View, needed.bindings.values);
        const values = try scratch_allocator.alloc(?control.View, needed.bindings.values);
        const carries = try scratch_allocator.alloc(control.CarryState, needed.bindings.carries);
        const versions = try scratch_allocator.alloc(control.View, needed.bindings.versions);
        const references = try scratch_allocator.alloc(u32, needed.bindings.versions);
        const occupied = try scratch_allocator.alloc(usize, needed.bindings.occupancy_words);
        const released = try scratch_allocator.alloc(usize, needed.bindings.released_words);
        const frames = try scratch_allocator.alloc(control.Activation, needed.frames);
        const views = try scratch_allocator.alloc(control.View, program.needed.max_buffers);
        const scalars = try scratch_allocator.alloc(gpu_abi.ScalarArgument, program.needed.max_scalars);
        const identity = try scratch_allocator.alloc(control.ArgumentIdentity, program.needed.max_arguments);
        const bound = try scratch_allocator.alloc(control.BoundView, program.needed.max_buffers);
        const buffers = try scratch_allocator.alloc(gpu.BufferBinding, program.needed.max_buffers);
        const original = state.live_buffers.items.len;
        const additional = needed.version_buffers + program.needed.max_empty_buffers;
        if (original > needed.buffer_handles - additional) return error.InvalidControl;
        const capacity = std.math.add(usize, original, additional) catch
            return error.ControlOverflow;
        try state.live_buffers.ensureTotalCapacityPrecise(state.allocator, capacity);
        errdefer {
            for (state.live_buffers.items[original..]) |buffer| state.handle.destroyObject(buffer.id);
            state.live_buffers.shrinkRetainingCapacity(original);
        }
        for (0..program.needed.max_empty_buffers) |_| {
            const buffer = try state.handle.allocateBuffer(.{
                .byte_size = empty_binding_bytes,
                .alignment = needed.version_alignment,
            });
            state.live_buffers.appendAssumeCapacity(buffer);
        }
        const version_base = state.live_buffers.items.len;
        _ = std.math.add(usize, version_base, versions.len) catch return error.ControlOverflow;
        var version_index: usize = 0;
        for (program.version_classes) |class| {
            const bytes = std.math.cast(usize, class.byte_size) orelse return error.ControlOverflow;
            for (0..class.count) |_| {
                if (bytes != 0) {
                    const buffer = try state.handle.allocateBuffer(.{
                        .byte_size = bytes,
                        .alignment = needed.version_alignment,
                    });
                    state.live_buffers.appendAssumeCapacity(buffer);
                }
                versions[version_index] = .{
                    .allocation = version_base + version_index,
                    .allocation_bytes = bytes,
                    .logical_elements = 0,
                    .footprint_bytes = bytes,
                };
                version_index += 1;
            }
        }
        @memset(base, null);
        const virtual_base = std.math.add(
            usize,
            state.live_buffers.items.len,
            versions.len - needed.version_buffers,
        ) catch return error.ControlOverflow;
        for (plan.slots) |slot| {
            if (slot.slot_id >= base.len) return error.InvalidControl;
            if (slot.byte_size != 0) continue;
            if (!slot.role.input and !slot.role.constant and !plannedSlotHasKernelUse(plan, slot.slot_id)) continue;
            base[slot.slot_id] = .{
                .allocation = std.math.add(usize, virtual_base, slot.slot_id) catch
                    return error.ControlOverflow,
                .allocation_bytes = 0,
                .logical_elements = 0,
                .footprint_bytes = 0,
            };
        }
        for (state.slot_bindings.items) |binding| {
            const slot = plan.slotById(binding.slot_id) orelse return error.InvalidArtifact;
            var allocation: ?usize = null;
            for (state.live_buffers.items, 0..) |buffer, index| {
                if (buffer.id == binding.binding.handle.id) allocation = index;
            }
            base[binding.slot_id] = .{
                .allocation = allocation orelse return error.InvalidBuffer,
                .allocation_bytes = binding.binding.handle.byte_size,
                .logical_elements = slot.element_count orelse return error.UnsupportedOperation,
                .footprint_bytes = slot.byte_size orelse return error.UnsupportedOperation,
            };
        }
        const resolved = try control.Bindings.init(
            program,
            base,
            values,
            carries,
            try control.Versions.init(versions, references, occupied),
            released,
        );
        state.control_reserved = true;
        return .{
            .allocator = allocator,
            .owner = owner,
            .storage = storage,
            .bindings = resolved,
            .frames = frames,
            .scratch = .{ .views = views, .scalars = scalars, .identity = identity, .bound = bound },
            .buffers = buffers,
            .empty_buffers = state.live_buffers.items[original..version_base],
        };
    }

    pub fn cursor(self: *ControlStorage, program: *const control.Program) !control.Cursor {
        self.bindings.reset();
        return control.Cursor.init(program, self.frames);
    }

    pub fn bufferHandle(self: *const ControlStorage, view: control.View) !?gpu.BufferHandle {
        return bufferHandleFrom(bufferHandles(self.owner), view);
    }

    pub fn bindLaunch(
        self: *const ControlStorage,
        planned: *const artifact_product.PlannedKernel,
        handles: []const gpu.BufferHandle,
        views: []const control.View,
        buffers: []gpu.BufferBinding,
    ) control.Error!void {
        if (views.len != buffers.len) return error.InvalidControl;
        var empty = self.empty_buffers;
        for (views, buffers, 0..) |view, *buffer, bank| {
            const handle = (try bufferHandleFrom(handles, view)) orelse blk: {
                if (empty.len == 0 or view.byte_offset != 0 or view.logical_elements != 0) return error.InvalidControlView;
                defer empty = empty[1..];
                break :blk empty[0];
            };
            buffer.* = .{
                .handle = handle,
                .access = planned.bankAccess(bank),
                .ownership = handle.ownership,
                .byte_size = handle.byte_size,
            };
        }
    }

    pub fn bufferHandleFrom(buffers: []const gpu.BufferHandle, view: control.View) !?gpu.BufferHandle {
        if (view.allocation >= buffers.len) {
            if (view.allocation_bytes == 0 and view.footprint_bytes == 0) return null;
            return error.InvalidControlView;
        }
        const result = buffers[view.allocation];
        if (view.allocation_bytes != result.byte_size or
            view.byte_offset > view.allocation_bytes or
            view.footprint_bytes > view.allocation_bytes - view.byte_offset)
        {
            return error.InvalidControlView;
        }
        return result;
    }

    pub fn deinit(self: *ControlStorage) void {
        self.bindings.reset();
        self.allocator.free(self.storage);
        self.* = undefined;
    }
};

pub fn reserve(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    artifact_plan: *const BackendArtifactPlan,
    memory_plan: *const BackendMemoryPlan,
    mode: BindingMode,
) !*PreparedLaunchBindings {
    const state = try PreparedLaunchBindingsState.create(allocator, handle);
    errdefer state.destroy();
    const needed = try storageRequirements(artifact_plan, memory_plan);
    try state.live_buffers.ensureTotalCapacityPrecise(allocator, needed.buffer_handles);
    try state.slot_bindings.ensureTotalCapacityPrecise(allocator, needed.slot_bindings);
    try state.slot_binding_allocs.ensureTotalCapacityPrecise(allocator, needed.slot_bindings);
    try state.plan_buffers.ensureTotalCapacityPrecise(allocator, needed.plan_buffers);
    try state.count_bindings.ensureTotalCapacityPrecise(allocator, needed.count_bindings);
    try state.input_updates.ensureTotalCapacityPrecise(allocator, needed.input_updates);
    try state.output_updates.ensureTotalCapacityPrecise(allocator, needed.output_updates);
    try state.output_copies.ensureTotalCapacityPrecise(allocator, needed.output_updates);
    const alignment = try backendMinBufferAlignment(handle);
    for (artifact_plan.input_slot_ids) |slot_id| {
        const slot = artifact_plan.slotById(slot_id) orelse return error.InvalidArtifact;
        const size = try slotByteSize(slot.*);
        if (size == 0) {
            try state.input_updates.append(allocator, .{ .handle = null, .allocation = null, .byte_size = 0, .slot_id = slot_id });
            continue;
        }
        const imported = mode == .borrowed and !slotIsWritten(artifact_plan, slot_id);
        const buffer = if (imported)
            try reserveImport(state, slot.*, alignment)
        else
            try allocateBackendSlotBuffer(allocator, handle, &state.live_buffers, slot.*, alignment);
        const alloc_index = state.live_buffers.items.len - 1;
        try state.input_updates.append(allocator, .{ .handle = buffer, .allocation = alloc_index, .byte_size = size, .slot_id = slot_id });
        try appendSlotBindingWithAccess(allocator, &state.slot_bindings, &state.slot_binding_allocs, slot.*, buffer, alloc_index, if (imported) .read_only else .read_write);
    }
    if (mode == .borrowed) {
        for (artifact_plan.output_slot_ids, 0..) |slot_id, index| {
            const slot = artifact_plan.slotById(slot_id) orelse return error.InvalidArtifact;
            if (try slotByteSize(slot.*) == 0) continue;
            const repeated = std.mem.indexOfScalar(usize, artifact_plan.output_slot_ids[0..index], slot_id) != null;
            const assignment = memory_plan.assignmentForSlot(slot_id);
            if (slot.byte_size == 0 or repeated or assignment == null or slot.role.input or
                slot.role.constant)
            {
                try state.output_copies.append(
                    allocator,
                    .{ .output_index = index, .slot_id = slot_id },
                );
                continue;
            }
            const allocation_id = assignment.?.allocation_id;
            if (planBufferHandleFor(state.plan_buffers.items, allocation_id) != null) return error.InvalidArtifact;
            const buffer = try reserveImport(state, slot.*, alignment);
            try state.plan_buffers.append(allocator, .{ .allocation_id = allocation_id, .handle = buffer });
        }
    }
    try bindPlannedSlots(state, artifact_plan, memory_plan, alignment);
    try bindElementCounts(state, artifact_plan, alignment);
    for (artifact_plan.output_slot_ids, 0..) |slot_id, index| {
        const slot = artifact_plan.slotById(slot_id) orelse return error.InvalidArtifact;
        const size = try slotByteSize(slot.*);
        if (size == 0) {
            try state.output_updates.append(allocator, .{ .handle = null, .allocation = null, .byte_size = 0, .slot_id = slot_id, .imported = false, .is_constant = slot.role.constant });
            continue;
        }
        const binding = bindingForSlot(state.slot_bindings.items, slot_id, .read_only) catch {
            try state.output_updates.append(allocator, .{ .handle = null, .allocation = null, .byte_size = size, .slot_id = slot_id, .imported = false, .is_constant = slot.role.constant });
            continue;
        };
        const alloc_index = allocationIndexForBuffer(state.live_buffers.items, binding.handle.id);
        var imported = mode == .borrowed;
        for (state.output_copies.items) |copy| {
            if (copy.output_index == index) imported = false;
        }
        try state.output_updates.append(allocator, .{ .handle = binding.handle, .allocation = alloc_index, .byte_size = binding.byte_size, .slot_id = slot_id, .imported = imported, .is_constant = slot.role.constant });
    }
    return @ptrCast(state);
}

fn reserveImport(state: *PreparedLaunchBindingsState, slot: PlannedSlot, min_alignment: u32) !gpu.BufferHandle {
    const buffer = try state.handle.reserveBufferImport(.{
        .byte_size = try slotByteSize(slot),
        .alignment = try backendAllocationAlignment(slot.alignment, min_alignment),
        .dtype = slot.dtype,
        .element_count = slot.element_count,
    });
    errdefer state.handle.destroyObject(buffer.id);
    try state.live_buffers.append(state.allocator, buffer);
    state.borrowed_count += 1;
    return buffer;
}

pub fn inputCount(bindings: *const PreparedLaunchBindings) usize {
    return bindings.stateConst().input_updates.items.len;
}

pub fn outputCount(bindings: *const PreparedLaunchBindings) usize {
    return bindings.stateConst().output_updates.items.len;
}

pub fn inputByteSize(bindings: *const PreparedLaunchBindings, input_index: usize) gpu.BackendError!usize {
    const updates = bindings.stateConst().input_updates.items;
    if (input_index >= updates.len) return error.InvalidBuffer;
    return updates[input_index].byte_size;
}

pub fn isInputPersistent(bindings: *const PreparedLaunchBindings, input_index: usize) bool {
    const updates = bindings.stateConst().input_updates.items;
    if (input_index >= updates.len) return false;
    return updates[input_index].persistent;
}

pub fn isInputBound(bindings: *const PreparedLaunchBindings, input_index: usize) bool {
    const updates = bindings.stateConst().input_updates.items;
    if (input_index >= updates.len) return false;
    return updates[input_index].bound;
}

pub fn allInputsBound(bindings: *const PreparedLaunchBindings) bool {
    for (bindings.stateConst().input_updates.items) |update| {
        if (!update.persistent or !update.bound) return false;
    }
    return true;
}

pub fn dynamicInputCount(bindings: *const PreparedLaunchBindings) usize {
    var count: usize = 0;
    for (bindings.stateConst().input_updates.items) |update| {
        if (!update.persistent) count += 1;
    }
    return count;
}

pub fn dynamicOutputCount(bindings: *const PreparedLaunchBindings) usize {
    var count: usize = 0;
    for (bindings.stateConst().output_updates.items) |update| {
        if (update.aliased_input == null) count += 1;
    }
    return count;
}

pub fn stateAliases(bindings: *const PreparedLaunchBindings) []const StateAlias {
    return bindings.stateConst().state_aliases.items;
}

pub fn isOutputAliased(bindings: *const PreparedLaunchBindings, output_index: usize) bool {
    const updates = bindings.stateConst().output_updates.items;
    if (output_index >= updates.len) return false;
    return updates[output_index].aliased_input != null;
}

pub fn bindPersistentInput(
    bindings: *PreparedLaunchBindings,
    input_index: usize,
    bytes: []const u8,
    stream: ?gpu.StreamHandle,
) gpu.BackendError!usize {
    const state = bindings.stateMut();
    if (input_index >= state.input_updates.items.len) return error.InvalidBuffer;
    const update = &state.input_updates.items[input_index];
    if (bytes.len != update.byte_size) return error.InvalidBuffer;
    if (bytes.len == 0) {
        update.persistent = true;
        update.bound = true;
        update.borrowed_persistent = &.{};
        return 0;
    }
    const alloc = update.allocation orelse return error.InvalidBuffer;
    const buffer = state.live_buffers.items[alloc];
    if (buffer.ownership == .borrowed_external) {
        try state.handle.rebindBufferImport(buffer, @constCast(bytes));
        update.handle = buffer;
        update.persistent = true;
        update.bound = true;
        update.borrowed_persistent = bytes;
        return 0;
    }
    try state.handle.writeBuffer(.{
        .handle = buffer,
        .bytes = bytes,
        .stream = stream,
    });
    update.handle = buffer;
    update.persistent = true;
    update.bound = true;
    update.borrowed_persistent = &.{};
    return bytes.len;
}

pub fn unbindPersistentInput(
    bindings: *PreparedLaunchBindings,
    input_index: usize,
) gpu.BackendError!void {
    const state = bindings.stateMut();
    if (input_index >= state.input_updates.items.len) return error.InvalidBuffer;
    for (state.state_aliases.items) |alias| {
        if (alias.input_index == input_index) return error.InvalidBuffer;
    }
    const update = &state.input_updates.items[input_index];
    update.persistent = false;
    update.bound = false;
    update.borrowed_persistent = &.{};
}

pub fn readPersistentInput(
    bindings: *const PreparedLaunchBindings,
    input_index: usize,
    host_bytes: []u8,
) gpu.BackendError!void {
    const state = bindings.stateConst();
    if (input_index >= state.input_updates.items.len) return error.InvalidBuffer;
    const update = state.input_updates.items[input_index];
    if (!update.persistent or !update.bound) return error.InvalidBuffer;
    if (host_bytes.len < update.byte_size) return error.ReadBufferDestinationTooSmall;
    if (host_bytes.len > update.byte_size) return error.InvalidBuffer;
    if (update.byte_size == 0) return;
    const alloc = update.allocation orelse return error.InvalidBuffer;
    const buffer = state.live_buffers.items[alloc];
    try state.handle.readBuffer(.{
        .handle = buffer,
        .bytes = host_bytes,
    });
}

pub fn configureStateAliases(
    bindings: *PreparedLaunchBindings,
    artifact_plan: *const BackendArtifactPlan,
    aliases: []const StateAlias,
) gpu.BackendError!void {
    const state = bindings.stateMut();
    for (aliases, 0..) |alias, i| {
        if (alias.input_index >= state.input_updates.items.len or
            alias.output_index >= state.output_updates.items.len) return error.InvalidArtifact;
        const in_update = state.input_updates.items[alias.input_index];
        const out_update = state.output_updates.items[alias.output_index];
        if (in_update.byte_size != out_update.byte_size) return error.InvalidBuffer;
        if (in_update.byte_size != 0) {
            const alloc = in_update.allocation orelse return error.InvalidBuffer;
            if (state.live_buffers.items[alloc].ownership == .borrowed_external) {
                return error.UnsupportedOperation;
            }
        }
        const out_slot_id = artifact_plan.output_slot_ids[alias.output_index];
        for (aliases[0..i]) |prev| {
            if (prev.input_index == alias.input_index or prev.output_index == alias.output_index) {
                return error.InvalidArtifact;
            }
            if (artifact_plan.output_slot_ids[prev.output_index] == out_slot_id) {
                return error.InvalidArtifact;
            }
        }
    }

    var new_aliases: std.ArrayList(StateAlias) = .empty;
    errdefer new_aliases.deinit(state.allocator);
    try new_aliases.ensureTotalCapacityPrecise(state.allocator, aliases.len);
    new_aliases.appendSliceAssumeCapacity(aliases);

    const in_allocs: []usize = if (aliases.len == 0) &.{} else try state.allocator.alloc(usize, aliases.len);
    errdefer if (in_allocs.len != 0) state.allocator.free(in_allocs);
    const out_allocs: []usize = if (aliases.len == 0) &.{} else try state.allocator.alloc(usize, aliases.len);
    errdefer if (out_allocs.len != 0) state.allocator.free(out_allocs);
    const new_handles: []gpu.BufferHandle = if (aliases.len == 0) &.{} else try state.allocator.alloc(gpu.BufferHandle, aliases.len);
    errdefer if (new_handles.len != 0) state.allocator.free(new_handles);
    const old_handles: []gpu.BufferHandle = if (aliases.len == 0) &.{} else try state.allocator.alloc(gpu.BufferHandle, aliases.len);
    errdefer if (old_handles.len != 0) state.allocator.free(old_handles);
    const used: []bool = if (aliases.len == 0) &.{} else try state.allocator.alloc(bool, aliases.len);
    errdefer if (used.len != 0) state.allocator.free(used);

    state.freeCommitScratch();
    state.state_aliases.deinit(state.allocator);
    state.state_aliases = new_aliases;
    state.commit_in_allocs = in_allocs;
    state.commit_out_allocs = out_allocs;
    state.commit_new_handles = new_handles;
    state.commit_old_handles = old_handles;
    state.commit_used = used;

    for (state.output_updates.items) |*upd| upd.aliased_input = null;
    for (aliases) |alias| {
        state.output_updates.items[alias.output_index].aliased_input = alias.input_index;
        state.input_updates.items[alias.input_index].persistent = true;
    }
}

const StateAliasStepResult = struct {
    swapped: usize,
    has_constant_write: bool,
};

fn applyStateAliasPermutation(
    state: *PreparedLaunchBindingsState,
    control_storage: *const ControlStorage,
    artifact_plan: *const BackendArtifactPlan,
    handles: []gpu.BufferHandle,
) gpu.BackendError!StateAliasStepResult {
    const aliases = state.state_aliases.items;
    if (aliases.len == 0) return .{ .swapped = 0, .has_constant_write = false };

    var count: usize = 0;
    var has_constant_write = false;
    for (aliases) |alias| {
        const in_update = state.input_updates.items[alias.input_index];
        const out_update = state.output_updates.items[alias.output_index];
        if (in_update.byte_size == 0) continue;
        const in_alloc = in_update.allocation orelse return error.InvalidBuffer;
        if (out_update.is_constant) {
            has_constant_write = true;
            continue;
        }
        const out_slot_id = artifact_plan.output_slot_ids[alias.output_index];
        const value_id = std.math.cast(@import("../preparation/root.zig").control.Value, out_slot_id) orelse return error.InvalidArtifact;
        const view = control_storage.bindings.value(value_id) catch return error.LaunchArgumentMismatch;
        if (view.byte_offset != 0 or
            view.allocation_bytes != in_update.byte_size or
            view.footprint_bytes != in_update.byte_size)
        {
            return error.UnsupportedOperation;
        }
        const out_alloc = view.allocation;
        if (in_alloc >= handles.len or out_alloc >= handles.len) {
            return error.InvalidBuffer;
        }
        if (handles[out_alloc].byte_size != handles[in_alloc].byte_size) {
            return error.InvalidBuffer;
        }
        if (handles[out_alloc].ownership == .borrowed_external) {
            return error.UnsupportedOperation;
        }
        for (state.input_updates.items, 0..) |upd, input_idx| {
            if (upd.allocation == out_alloc and upd.persistent) {
                const is_aliased_input = for (aliases) |other| {
                    if (other.input_index == input_idx) break true;
                } else false;
                if (!is_aliased_input) return error.UnsupportedOperation;
            }
        }
        for (state.slot_bindings.items, state.slot_binding_allocs.items) |sb, alloc| {
            if (alloc != out_alloc) continue;
            if (artifact_plan.slotById(sb.slot_id)) |planned| {
                if (planned.role.constant) return error.UnsupportedOperation;
            }
        }
        const out_buffer_id = handles[out_alloc].id;
        for (state.count_bindings.items) |cb| {
            if (cb.binding.handle.id == out_buffer_id) return error.UnsupportedOperation;
        }
        for (state.commit_out_allocs[0..count]) |prior_out| {
            if (prior_out == out_alloc) return error.UnsupportedOperation;
        }
        state.commit_in_allocs[count] = in_alloc;
        state.commit_out_allocs[count] = out_alloc;
        state.commit_new_handles[count] = handles[out_alloc];
        state.commit_old_handles[count] = handles[in_alloc];
        state.commit_used[count] = false;
        count += 1;
    }

    for (0..count) |i| {
        const in_alloc = state.commit_in_allocs[i];
        for (0..count) |j| {
            if (state.commit_out_allocs[j] == in_alloc) {
                state.commit_used[i] = true;
                break;
            }
        }
    }
    for (0..count) |k| {
        handles[state.commit_in_allocs[k]] = state.commit_new_handles[k];
    }
    for (0..count) |j| {
        const out_alloc = state.commit_out_allocs[j];
        var overwritten = false;
        for (0..count) |k| {
            if (state.commit_in_allocs[k] == out_alloc) {
                overwritten = true;
                break;
            }
        }
        if (overwritten) continue;
        const needed_bytes = state.commit_new_handles[j].byte_size;
        const chosen: usize = if (!state.commit_used[j] and state.commit_old_handles[j].byte_size == needed_bytes)
            j
        else blk: {
            for (0..count) |k| {
                if (!state.commit_used[k] and state.commit_old_handles[k].byte_size == needed_bytes) {
                    break :blk k;
                }
            }
            unreachable;
        };
        state.commit_used[chosen] = true;
        handles[out_alloc] = state.commit_old_handles[chosen];
    }
    for (0..count) |i| std.debug.assert(state.commit_used[i]);
    return .{ .swapped = count, .has_constant_write = has_constant_write };
}

pub fn simulateStateAliasStep(
    bindings: *PreparedLaunchBindings,
    control_storage: *const ControlStorage,
    artifact_plan: *const BackendArtifactPlan,
    handles: []gpu.BufferHandle,
) gpu.BackendError!bool {
    const state = bindings.stateMut();
    if (handles.len != state.live_buffers.items.len) return error.InvalidBuffer;
    const step = try applyStateAliasPermutation(state, control_storage, artifact_plan, handles);
    return step.swapped != 0;
}

pub fn commitStateAliases(
    bindings: *PreparedLaunchBindings,
    control_storage: *const ControlStorage,
    artifact_plan: *const BackendArtifactPlan,
    stream: ?gpu.StreamHandle,
) gpu.BackendError!bool {
    const state = bindings.stateMut();
    const aliases = state.state_aliases.items;
    if (aliases.len == 0) return false;

    const step = try applyStateAliasPermutation(state, control_storage, artifact_plan, state.live_buffers.items);

    syncHandlesFromLiveBuffers(state);

    var wrote_constant = false;
    if (step.has_constant_write) {
        for (aliases) |alias| {
            const in_update = state.input_updates.items[alias.input_index];
            const out_update = state.output_updates.items[alias.output_index];
            if (in_update.byte_size == 0 or !out_update.is_constant) continue;
            const slot = artifact_plan.slotById(out_update.slot_id) orelse return error.InvalidArtifact;
            const bytes = slot.constantBytes() orelse return error.InvalidArtifact;
            const in_alloc = in_update.allocation orelse return error.InvalidBuffer;
            try state.handle.writeBuffer(.{
                .handle = state.live_buffers.items[in_alloc],
                .bytes = bytes,
                .stream = stream,
            });
            wrote_constant = true;
        }
    }
    return wrote_constant;
}

fn syncHandlesFromLiveBuffers(state: *PreparedLaunchBindingsState) void {
    for (state.slot_bindings.items, state.slot_binding_allocs.items) |*sb, alloc| {
        sb.binding.handle = state.live_buffers.items[alloc];
    }
    for (state.input_updates.items) |*upd| {
        if (upd.allocation) |alloc| upd.handle = state.live_buffers.items[alloc];
    }
    for (state.output_updates.items) |*upd| {
        if (upd.allocation) |alloc| upd.handle = state.live_buffers.items[alloc];
    }
}

pub fn updateInputs(bindings: *PreparedLaunchBindings, inputs: []const []const u8, stream: ?gpu.StreamHandle) gpu.BackendError!void {
    _ = try updateInputsCounting(bindings, inputs, stream);
}

pub fn updateInputsCounting(bindings: *PreparedLaunchBindings, inputs: []const []const u8, stream: ?gpu.StreamHandle) gpu.BackendError!usize {
    const state = bindings.stateMut();
    if (inputs.len != state.input_updates.items.len) return error.InvalidBuffer;
    for (state.input_updates.items, inputs) |update, input| {
        if (input.len != update.byte_size) return error.InvalidBuffer;
    }
    var uploaded: usize = 0;
    for (state.input_updates.items, inputs) |*update, input| {
        if (input.len == 0) {
            if (update.persistent) update.bound = true;
            continue;
        }
        const buffer = state.live_buffers.items[update.allocation.?];
        update.handle = buffer;
        if (buffer.ownership == .borrowed_external) {
            try state.handle.rebindBufferImport(buffer, @constCast(input));
            if (update.persistent) {
                update.borrowed_persistent = input;
                update.bound = true;
            }
        } else {
            try state.handle.writeBuffer(.{
                .handle = buffer,
                .bytes = input,
                .stream = stream,
            });
            uploaded += input.len;
            if (update.persistent) update.bound = true;
        }
    }
    return uploaded;
}

pub fn updateInputsOptional(bindings: *PreparedLaunchBindings, inputs: []const ?[]const u8, stream: ?gpu.StreamHandle) gpu.BackendError!usize {
    const state = bindings.stateMut();
    if (inputs.len != state.input_updates.items.len) return error.InvalidBuffer;
    for (state.input_updates.items, inputs) |update, maybe_input| {
        if (maybe_input) |input| {
            if (input.len != update.byte_size) return error.InvalidBuffer;
        } else {
            if (!update.persistent or !update.bound) return error.InvalidBuffer;
        }
    }
    var uploaded: usize = 0;
    for (state.input_updates.items, inputs) |*update, maybe_input| {
        const input = maybe_input orelse continue;
        if (input.len == 0) {
            if (update.persistent) update.bound = true;
            continue;
        }
        const buffer = state.live_buffers.items[update.allocation.?];
        update.handle = buffer;
        if (buffer.ownership == .borrowed_external) {
            try state.handle.rebindBufferImport(buffer, @constCast(input));
            if (update.persistent) {
                update.borrowed_persistent = input;
                update.bound = true;
            }
        } else {
            try state.handle.writeBuffer(.{
                .handle = buffer,
                .bytes = input,
                .stream = stream,
            });
            uploaded += input.len;
            if (update.persistent) update.bound = true;
        }
    }
    return uploaded;
}

pub fn updateDynamicInputs(bindings: *PreparedLaunchBindings, dynamic_inputs: []const []const u8, stream: ?gpu.StreamHandle) gpu.BackendError!usize {
    const state = bindings.stateMut();
    var dynamic_index: usize = 0;
    for (state.input_updates.items) |update| {
        if (update.persistent) {
            if (!update.bound) return error.InvalidBuffer;
            continue;
        }
        if (dynamic_index >= dynamic_inputs.len) return error.InvalidBuffer;
        if (dynamic_inputs[dynamic_index].len != update.byte_size) return error.InvalidBuffer;
        dynamic_index += 1;
    }
    if (dynamic_index != dynamic_inputs.len) return error.InvalidBuffer;

    var uploaded: usize = 0;
    dynamic_index = 0;
    for (state.input_updates.items) |*update| {
        if (update.persistent) continue;
        const input = dynamic_inputs[dynamic_index];
        dynamic_index += 1;
        if (input.len == 0) continue;
        const buffer = state.live_buffers.items[update.allocation.?];
        update.handle = buffer;
        if (buffer.ownership == .borrowed_external) {
            try state.handle.rebindBufferImport(buffer, @constCast(input));
        } else {
            try state.handle.writeBuffer(.{
                .handle = buffer,
                .bytes = input,
                .stream = stream,
            });
            uploaded += input.len;
        }
    }
    return uploaded;
}

pub fn updateOutputs(bindings: *PreparedLaunchBindings, inputs: []const []const u8, outputs: []const []u8) gpu.BackendError!void {
    const state = bindings.stateMut();
    if (outputs.len != state.output_updates.items.len) return error.InvalidBuffer;
    try expectDisjointOutputs(inputs, outputs);
    for (state.input_updates.items) |update| {
        if (update.borrowed_persistent.len != 0) {
            for (outputs) |output| {
                if (bytesOverlap(output, update.borrowed_persistent)) return error.InvalidBuffer;
            }
        }
    }
    for (state.output_updates.items, outputs) |update, output| {
        if (output.len != update.byte_size) return error.InvalidBuffer;
    }
    for (state.output_updates.items, outputs) |update, output| {
        if (output.len != 0 and update.imported) {
            try state.handle.rebindBufferImport(state.live_buffers.items[update.allocation.?], output);
        }
    }
}

pub fn updateOutputsOptional(bindings: *PreparedLaunchBindings, inputs: []const ?[]const u8, outputs: []const ?[]u8) gpu.BackendError!void {
    const state = bindings.stateMut();
    if (outputs.len != state.output_updates.items.len) return error.InvalidBuffer;
    for (outputs, 0..) |maybe_output, index| {
        const output = maybe_output orelse continue;
        for (inputs) |maybe_input| {
            if (maybe_input) |input| {
                if (bytesOverlap(output, input)) return error.InvalidBuffer;
            }
        }
        for (state.input_updates.items) |update| {
            if (update.borrowed_persistent.len != 0 and bytesOverlap(output, update.borrowed_persistent)) {
                return error.InvalidBuffer;
            }
        }
        for (outputs[0..index]) |maybe_earlier| {
            if (maybe_earlier) |earlier| {
                if (bytesOverlap(output, earlier)) return error.InvalidBuffer;
            }
        }
    }
    for (state.output_updates.items, outputs) |update, maybe_output| {
        const output = maybe_output orelse {
            if (update.imported and update.byte_size != 0) return error.InvalidBuffer;
            continue;
        };
        if (output.len != update.byte_size) return error.InvalidBuffer;
    }
    for (state.output_updates.items, outputs) |update, maybe_output| {
        const output = maybe_output orelse continue;
        if (output.len != 0 and update.imported) {
            try state.handle.rebindBufferImport(state.live_buffers.items[update.allocation.?], output);
        }
    }
}

pub fn updateOutputsDynamic(bindings: *PreparedLaunchBindings, dynamic_inputs: []const []const u8, dynamic_outputs: []const []u8) gpu.BackendError!void {
    const state = bindings.stateMut();
    var dynamic_index: usize = 0;
    for (state.output_updates.items) |update| {
        if (update.aliased_input != null) {
            if (update.imported and update.byte_size != 0) return error.InvalidBuffer;
            continue;
        }
        if (dynamic_index >= dynamic_outputs.len) return error.InvalidBuffer;
        if (dynamic_outputs[dynamic_index].len != update.byte_size) return error.InvalidBuffer;
        dynamic_index += 1;
    }
    if (dynamic_index != dynamic_outputs.len) return error.InvalidBuffer;
    try expectDisjointOutputs(dynamic_inputs, dynamic_outputs);
    for (state.input_updates.items) |update| {
        if (update.borrowed_persistent.len != 0) {
            for (dynamic_outputs) |output| {
                if (bytesOverlap(output, update.borrowed_persistent)) return error.InvalidBuffer;
            }
        }
    }
    dynamic_index = 0;
    for (state.output_updates.items) |update| {
        if (update.aliased_input != null) continue;
        const output = dynamic_outputs[dynamic_index];
        dynamic_index += 1;
        if (output.len != 0 and update.imported) {
            try state.handle.rebindBufferImport(state.live_buffers.items[update.allocation.?], output);
        }
    }
}

pub fn outputImported(bindings: *const PreparedLaunchBindings, index: usize, buffer: gpu.BufferHandle) bool {
    const update = bindings.stateConst().output_updates.items[index];
    return update.imported and update.handle != null and update.handle.?.id == buffer.id;
}

pub fn bufferBytes(bindings: *const PreparedLaunchBindings) usize {
    var total: usize = 0;
    for (bindings.stateConst().live_buffers.items) |buffer| {
        if (buffer.ownership != .borrowed_external) total += buffer.byte_size;
    }
    return total;
}

pub fn completeBorrowed(
    bindings: *const PreparedLaunchBindings,
    outputs: []const []u8,
) gpu.BackendError!void {
    const state = bindings.stateConst();
    for (state.output_copies.items) |copy| {
        if (copy.output_index >= outputs.len) return error.InvalidBuffer;
        const binding = try bindingForSlot(state.slot_bindings.items, copy.slot_id, .read_only);
        if (outputs[copy.output_index].len != binding.byte_size) return error.InvalidBuffer;
        if (binding.byte_size == 0) continue;
        try state.handle.readBuffer(.{
            .handle = binding.handle,
            .bytes = outputs[copy.output_index],
        });
    }
}

fn slotByteSize(slot: PlannedSlot) !usize {
    const byte_size = slot.byte_size orelse return error.UnsupportedOperation;
    return std.math.cast(usize, byte_size) orelse error.InvalidArtifact;
}

fn slotIsWritten(
    artifact_plan: *const BackendArtifactPlan,
    slot_id: usize,
) bool {
    for (artifact_plan.kernels.items) |kernel| {
        if (kernel.output_slot_id == slot_id) return true;
    }
    return false;
}

fn expectDisjointOutputs(
    inputs: []const []const u8,
    outputs: []const []u8,
) gpu.BackendError!void {
    for (outputs, 0..) |output, index| {
        for (inputs) |input| {
            if (bytesOverlap(output, input)) return error.InvalidBuffer;
        }
        for (outputs[0..index]) |earlier| {
            if (bytesOverlap(output, earlier)) return error.InvalidBuffer;
        }
    }
}

fn bytesOverlap(a: []const u8, b: []const u8) bool {
    if (a.len == 0 or b.len == 0) return false;
    const a_start = @intFromPtr(a.ptr);
    const b_start = @intFromPtr(b.ptr);
    return a_start < b_start + b.len and b_start < a_start + a.len;
}

fn bindPlannedSlots(
    state: *PreparedLaunchBindingsState,
    artifact_plan: *const BackendArtifactPlan,
    memory_plan: *const BackendMemoryPlan,
    min_buffer_alignment: u32,
) !void {
    const allocator = state.allocator;
    for (artifact_plan.slots) |slot| {
        if (slot.role.input or slot.byte_size == 0) continue;
        if (slot.role.constant) {
            const used = slot.role.output or plannedSlotHasKernelUse(artifact_plan, slot.slot_id) or
                plannedSlotIsCarried(artifact_plan, slot.slot_id);
            if (!used) continue;
            try bindConstantSlot(state, slot, min_buffer_alignment);
            continue;
        }
        if (!slot.hasStaticSize()) return error.UnsupportedOperation;
        const assignment = memory_plan.assignmentForSlot(slot.slot_id) orelse continue;
        const planned = planBufferHandleFor(state.plan_buffers.items, assignment.allocation_id);
        const slot_handle = planned orelse blk: {
            const allocated = try allocateBackendSlotBuffer(
                allocator,
                state.handle,
                &state.live_buffers,
                slot,
                min_buffer_alignment,
            );
            try state.plan_buffers.append(allocator, .{
                .allocation_id = assignment.allocation_id,
                .handle = allocated,
            });
            break :blk allocated;
        };
        const alloc_index = allocationIndexForBuffer(state.live_buffers.items, slot_handle.id) orelse return error.InvalidBuffer;
        try appendSlotBinding(allocator, &state.slot_bindings, &state.slot_binding_allocs, slot, slot_handle, alloc_index);
    }
}

fn bindConstantSlot(
    state: *PreparedLaunchBindingsState,
    slot: PlannedSlot,
    min_buffer_alignment: u32,
) !void {
    const bytes = slot.constantBytes() orelse return error.InvalidArtifact;
    if (bytes.len != try slotByteSize(slot)) return error.InvalidArtifact;
    const buffer = try allocateBackendSlotBuffer(
        state.allocator,
        state.handle,
        &state.live_buffers,
        slot,
        min_buffer_alignment,
    );
    const alloc_index = state.live_buffers.items.len - 1;
    if (bytes.len != 0) try state.handle.writeBuffer(.{ .handle = buffer, .bytes = bytes });
    try appendSlotBindingWithAccess(
        state.allocator,
        &state.slot_bindings,
        &state.slot_binding_allocs,
        slot,
        buffer,
        alloc_index,
        .read_only,
    );
}

fn bindElementCounts(
    state: *PreparedLaunchBindingsState,
    artifact_plan: *const BackendArtifactPlan,
    min_buffer_alignment: u32,
) !void {
    for (artifact_plan.kernels.items, 0..) |kernel, kernel_index| {
        if (kernel.element_count_argument != .device_buffer_u32) continue;
        if (try controlCountSlot(artifact_plan, kernel, kernel_index)) |slot_id| {
            const bound = try bindingForSlot(state.slot_bindings.items, slot_id, .read_only);
            try state.count_bindings.append(state.allocator, .{ .kernel_id = kernel.kernel_id, .binding = bound });
            continue;
        }
        const count_handle = try allocateBackendElementCountBuffer(
            state.allocator,
            state.handle,
            &state.live_buffers,
            min_buffer_alignment,
        );
        if (kernel.element_count > std.math.maxInt(u32)) return error.LaunchArgumentMismatch;
        var count_value: u32 = @intCast(kernel.element_count);
        try state.handle.writeBuffer(.{
            .handle = count_handle,
            .bytes = std.mem.asBytes(&count_value),
        });
        try state.count_bindings.append(state.allocator, .{
            .kernel_id = kernel.kernel_id,
            .binding = executableBackendBinding(count_handle, .read_write),
        });
    }
}

fn controlCountSlot(
    artifact_plan: *const BackendArtifactPlan,
    kernel: artifact_product.PlannedKernel,
    kernel_index: usize,
) !?usize {
    const bank = kernel.input_slot_ids.len + 1;
    for (artifact_plan.control.instructions) |instruction| {
        if (instruction != .launch or instruction.launch.node != kernel_index) continue;
        for (instruction.launch.buffers) |binding| {
            if (binding.index != bank) continue;
            if (binding.view.source != .value) return error.InvalidArtifact;
            return binding.view.source.value;
        }
        return error.InvalidArtifact;
    }
    return null;
}

pub fn physicalByteSize(logical_bytes: u64) error{InvalidArtifact}!usize {
    return std.math.cast(usize, logical_bytes) orelse return error.InvalidArtifact;
}

fn allocateBackendSlotBuffer(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    list: *std.ArrayList(gpu.BufferHandle),
    slot: artifact_product.PlannedSlot,
    min_buffer_alignment: u32,
) !gpu.BufferHandle {
    const byte_size_u64 = slot.byte_size orelse return error.UnsupportedOperation;
    const byte_size = std.math.cast(usize, byte_size_u64) orelse return error.InvalidArtifact;
    std.debug.assert(byte_size != 0);
    const buffer = try handle.allocateBuffer(.{
        .byte_size = byte_size,
        .alignment = try backendAllocationAlignment(slot.alignment, min_buffer_alignment),
        .dtype = slot.dtype,
        .element_count = slot.element_count,
    });
    errdefer handle.destroyObject(buffer.id);
    try list.append(allocator, buffer);
    return buffer;
}

fn allocateBackendElementCountBuffer(
    allocator: std.mem.Allocator,
    handle: gpu.BackendHandle,
    list: *std.ArrayList(gpu.BufferHandle),
    min_buffer_alignment: u32,
) !gpu.BufferHandle {
    const buffer = try handle.allocateBuffer(.{
        .byte_size = @sizeOf(u32),
        .alignment = try backendAllocationAlignment(64, min_buffer_alignment),
        .dtype = .i32,
        .element_count = 1,
    });
    errdefer handle.destroyObject(buffer.id);
    try list.append(allocator, buffer);
    return buffer;
}

fn backendMinBufferAlignment(handle: gpu.BackendHandle) !u32 {
    const caps = try handle.queryCapabilities();
    return caps.memory.min_buffer_alignment;
}

fn backendAllocationAlignment(preferred: u64, min_buffer_alignment: u32) !u32 {
    const aligned = @max(preferred, @as(u64, min_buffer_alignment));
    return std.math.cast(u32, aligned) orelse return error.InvalidArtifact;
}

fn allocationIndexForBuffer(
    buffers: []const gpu.BufferHandle,
    buffer_id: gpu.BackendObjectId,
) ?usize {
    for (buffers, 0..) |buffer, index| {
        if (buffer.id == buffer_id) return index;
    }
    return null;
}

fn appendSlotBinding(
    allocator: std.mem.Allocator,
    slot_bindings: *std.ArrayList(SlotBinding),
    slot_binding_allocs: *std.ArrayList(usize),
    slot: PlannedSlot,
    handle: gpu.BufferHandle,
    allocation: usize,
) !void {
    try appendSlotBindingWithAccess(allocator, slot_bindings, slot_binding_allocs, slot, handle, allocation, .read_write);
}

fn appendSlotBindingWithAccess(
    allocator: std.mem.Allocator,
    slot_bindings: *std.ArrayList(SlotBinding),
    slot_binding_allocs: *std.ArrayList(usize),
    slot: PlannedSlot,
    handle: gpu.BufferHandle,
    allocation: usize,
    access: gpu.BufferAccess,
) !void {
    var binding = executableBackendBinding(handle, access);
    binding.byte_size = try slotByteSize(slot);
    try slot_bindings.append(allocator, .{ .slot_id = slot.slot_id, .binding = binding });
    try slot_binding_allocs.append(allocator, allocation);
}

fn executableBackendBinding(handle: gpu.BufferHandle, access: gpu.BufferAccess) gpu.BufferBinding {
    return .{
        .handle = handle,
        .access = access,
        .ownership = handle.ownership,
        .byte_size = handle.byte_size,
    };
}

fn planBufferHandleFor(
    plan_buffers: []const BackendPlanBuffer,
    allocation_id: usize,
) ?gpu.BufferHandle {
    for (plan_buffers) |plan_buffer| {
        if (plan_buffer.allocation_id == allocation_id) return plan_buffer.handle;
    }
    return null;
}

fn plannedSlotIsCarried(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    slot_id: usize,
) bool {
    for (artifact_plan.control.instructions) |instruction| {
        if (instruction != .begin) continue;
        for (instruction.begin.carries) |carry| {
            if (carry.forwarded) |view| {
                if (view.source == .value and view.source.value == slot_id) return true;
            }
            if (carry.initial.source == .value and carry.initial.source.value == slot_id) return true;
        }
    }
    return false;
}

fn plannedSlotHasKernelUse(
    artifact_plan: *const artifact_product.BackendArtifactPlan,
    slot_id: usize,
) bool {
    for (artifact_plan.kernels.items) |kernel| {
        if (kernel.output_slot_id == slot_id) return true;
        for (kernel.input_slot_ids) |input_slot_id| {
            if (input_slot_id == slot_id) return true;
        }
    }
    for (artifact_plan.control.instructions) |instruction| {
        switch (instruction) {
            .begin => |loop| for (loop.carries) |carry| {
                if (carry.initial.source == .value and
                    carry.initial.source.value == slot_id) return true;
            },
            .launch => |launch| for (launch.buffers) |buffer| {
                if (buffer.view.source == .value and
                    buffer.view.source.value == slot_id) return true;
            },
            .end => {},
        }
    }
    return false;
}

pub fn bindingForSlot(
    bindings: []const SlotBinding,
    slot_id: usize,
    access: gpu.BufferAccess,
) gpu.BackendError!gpu.BufferBinding {
    for (bindings) |slot_binding| {
        if (slot_binding.slot_id != slot_id) continue;
        return .{
            .handle = slot_binding.binding.handle,
            .access = access,
            .ownership = slot_binding.binding.ownership,
            .byte_size = slot_binding.binding.byte_size,
        };
    }
    return error.InvalidBuffer;
}

pub fn countBinding(binding: gpu.BufferBinding) gpu.BufferBinding {
    return .{
        .handle = binding.handle,
        .access = .read_only,
        .ownership = binding.ownership,
        .byte_size = binding.byte_size,
    };
}

pub fn elementCountBufferForKernel(
    bindings: []const ElementCountBufferBinding,
    kernel_id: usize,
) ?gpu.BufferBinding {
    for (bindings) |binding| {
        if (binding.kernel_id == kernel_id) return binding.binding;
    }
    return null;
}
