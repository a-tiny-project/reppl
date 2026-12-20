const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const accy_choir = @import("accy_choir");
const artifact_model = @import("model/root.zig");
const artifact_abi = @import("abi.zig");
const preparation = @import("../preparation/root.zig");
const control = preparation.control;
const kernelization_model = @import("../preparation/kernelization/model/root.zig");
const backend_legalization = preparation.backend;
const bufferization = preparation.bufferization;
const dialect_mod = accy_choir.dialect;
const kernelization = preparation.kernelization;
const kernel_outlining = preparation.outlining;
const layout_planning = preparation.layout;
const memory_space = preparation.memory;
const schedule_planning = preparation.schedule;
const target_profile = preparation.target;
const target_product = @import("../target/root.zig");
const schedule_recognizer = @import("../kernel/library/root.zig").schedule_recognizer;

const ir = choir.ir;
const passes = choir.passes;

const ArtifactPlanOptions = artifact_model.ArtifactPlanOptions;
const ElementCountArgument = artifact_model.ElementCountArgument;
const KernelCallArtifact = artifact_model.KernelCallArtifact;
const KernelCallLaunch = artifact_model.KernelCallLaunch;
const KernelCallRegistry = artifact_model.KernelCallRegistry;
const StandaloneKernelOptions = artifact_model.StandaloneKernelOptions;

const launch_planning = @import("launch.zig");
const CompilePlan = artifact_model.compile.CompilePlan;
const CompileLaunchPlan = artifact_model.compile.CompileLaunchPlan;
pub const PlannedKernelCompilePayload = artifact_model.compile.PlannedKernelCompilePayload;
pub const PlannedKernelCompileLaunch = artifact_model.compile.PlannedKernelCompileLaunch;
pub const PlannedKernelCompileContract = artifact_model.compile.PlannedKernelCompileContract;
const DotGeneralLaunchPlan = artifact_model.compile.DotGeneralLaunchPlan;
const ReductionLaunchPlan = artifact_model.compile.ReductionLaunchPlan;
pub const PlannedKernelSource = artifact_model.compile.PlannedKernelSource;
pub const LaunchReductionKind = artifact_model.compile.LaunchReductionKind;
const deinitCompilePayload = artifact_model.compile.deinitCompilePayload;
pub const LaunchResourceClass = launch_planning.LaunchResourceClass;
pub const LaunchTileKind = launch_planning.LaunchTileKind;
pub const LaunchTilePlan = launch_planning.LaunchTilePlan;
pub const max_launch_resource_candidates = launch_planning.max_launch_resource_candidates;
pub const LaunchResourceCandidate = launch_planning.LaunchResourceCandidate;
pub const LaunchResourcePlan = launch_planning.LaunchResourcePlan;
pub const createLaunchResourcePlan = launch_planning.createLaunchResourcePlan;
const createLaunchResourcePlanForWork = launch_planning.createLaunchResourcePlanForWork;
const validateKernelCallDerivedLaunch = launch_planning.validateKernelCallDerivedLaunch;

pub const BackendArtifactPlanSource = struct {
    pass_ctx: *passes.PassContext,
    choir_module: *ir.Operation,
    lowered_kernels: *const kernelization.KernelizationAnalysis,
    lowered_from: ?*const kernelization_model.KernelOutlinePlanAnalysis = null,
};

pub const PlannedKernel = struct {
    launch_identity: ?target_product.KernelLaunchIdentity = null,
    compile: PlannedKernelCompileContract,
    kernel_id: usize,
    work_item_id: usize,
    output_slot_id: usize,
    input_slot_ids: []usize,
    output_access: ?gpu.BufferAccess = null,
    output_layout_fingerprint: u64,
    input_layout_fingerprint: u64,
    element_count: u64,
    op_count: usize,
    resources: schedule_planning.ScheduleResourceEstimate,
    artifact: gpu.KernelArtifact,
    launch_resources: LaunchResourcePlan,
    kernel_call_launch: ?KernelCallLaunch = null,
    element_count_argument: ElementCountArgument,
    element_count_argument_value: u64,
    runtime_scalar_argument_count: u32,
    runtime_scalar_defaults: []gpu_abi.ScalarArgument,
    static_arguments: []gpu_abi.ScalarArgument,
    output_fill_pattern: ?u32 = null,
    scratch_fill_pattern: ?u32 = null,
    control_arguments: []control.Argument = &.{},
    control_offsets: []control.BufferOffset = &.{},
    control_stores: []control.Store = &.{},
    control_inputs: []control.Input = &.{},

    pub fn parallelHostLoopAdmitted(self: PlannedKernel) bool {
        if (!self.compile.format.usesHostLoopLaunch()) return false;
        if (self.kernel_call_launch != null or self.compile.source == .kernel_call) return false;
        if (self.bankAccess(0) != .write_only) return false;
        if (self.scratch_fill_pattern != null or self.control_stores.len != 0) return false;
        return self.static_arguments.len >= gpu_abi.launch_shape_argument_count;
    }

    pub fn bankAccess(self: PlannedKernel, bank: usize) gpu.BufferAccess {
        if (bank == 0) {
            if (self.output_access) |access| return access;
            for (self.input_slot_ids) |slot_id| {
                if (slot_id == self.output_slot_id) return .read_write;
            }
            return .write_only;
        }
        if (self.scratch_fill_pattern != null and bank == self.input_slot_ids.len) return .read_write;
        for (self.control_stores) |store| {
            if (store.buffer_bank == bank) return .read_write;
        }
        return .read_only;
    }

    fn deinit(self: *PlannedKernel, allocator: std.mem.Allocator) void {
        if (self.control_arguments.len != 0) allocator.free(self.control_arguments);
        if (self.control_offsets.len != 0) allocator.free(self.control_offsets);
        control.freeStores(allocator, self.control_stores);
        if (self.control_inputs.len != 0) allocator.free(self.control_inputs);
        self.artifact.deinit();
        self.compile.deinit(allocator);
        allocator.free(self.input_slot_ids);
        if (self.runtime_scalar_defaults.len != 0) allocator.free(self.runtime_scalar_defaults);
        if (self.static_arguments.len != 0) allocator.free(self.static_arguments);
        self.* = undefined;
    }

    fn copy(self: PlannedKernel, allocator: std.mem.Allocator) gpu.BackendError!PlannedKernel {
        var compile = try self.compile.copy(allocator);
        errdefer compile.deinit(allocator);

        const input_slot_ids = allocator.dupe(
            usize,
            self.input_slot_ids,
        ) catch return error.OutOfMemory;
        errdefer allocator.free(input_slot_ids);

        var artifact = try copyKernelArtifact(allocator, self.artifact);
        errdefer artifact.deinit();

        const runtime_scalar_defaults = allocator.dupe(
            gpu_abi.ScalarArgument,
            self.runtime_scalar_defaults,
        ) catch return error.OutOfMemory;
        errdefer if (runtime_scalar_defaults.len != 0) allocator.free(runtime_scalar_defaults);

        const static_arguments = allocator.dupe(
            gpu_abi.ScalarArgument,
            self.static_arguments,
        ) catch return error.OutOfMemory;
        errdefer if (static_arguments.len != 0) allocator.free(static_arguments);
        const arguments = try allocator.dupe(control.Argument, self.control_arguments);
        errdefer allocator.free(arguments);
        const offsets = try allocator.dupe(control.BufferOffset, self.control_offsets);
        errdefer allocator.free(offsets);
        const stores = try control.copyStores(allocator, self.control_stores);
        errdefer control.freeStores(allocator, stores);
        const inputs = try allocator.dupe(control.Input, self.control_inputs);
        errdefer allocator.free(inputs);

        return .{
            .launch_identity = self.launch_identity,
            .compile = compile,
            .kernel_id = self.kernel_id,
            .work_item_id = self.work_item_id,
            .output_slot_id = self.output_slot_id,
            .input_slot_ids = input_slot_ids,
            .output_access = self.output_access,
            .output_layout_fingerprint = self.output_layout_fingerprint,
            .input_layout_fingerprint = self.input_layout_fingerprint,
            .element_count = self.element_count,
            .op_count = self.op_count,
            .resources = self.resources,
            .artifact = artifact,
            .launch_resources = self.launch_resources,
            .kernel_call_launch = self.kernel_call_launch,
            .element_count_argument = self.element_count_argument,
            .element_count_argument_value = self.element_count_argument_value,
            .runtime_scalar_argument_count = self.runtime_scalar_argument_count,
            .runtime_scalar_defaults = runtime_scalar_defaults,
            .static_arguments = static_arguments,
            .output_fill_pattern = self.output_fill_pattern,
            .scratch_fill_pattern = self.scratch_fill_pattern,
            .control_arguments = arguments,
            .control_offsets = offsets,
            .control_stores = stores,
            .control_inputs = inputs,
        };
    }
};

pub const PlannedSlot = struct {
    slot_id: usize,
    role: bufferization.BufferRole,
    dtype: gpu_abi.DType,
    memory_space: memory_space.MemorySpace,
    memory_access: memory_space.MemoryAccess,
    boundary_transfer: memory_space.BoundaryTransfer,
    layout_kind: layout_planning.LayoutKind,
    dims: []i64,
    element_strides: ?[]u64,
    minor_to_major: []usize,
    element_count: ?u64,
    byte_size: ?u64,
    alignment: u64,
    contiguous: bool,
    static_layout: bool,
    layout_fingerprint: u64,
    constant_payload: []u8,

    fn init(
        allocator: std.mem.Allocator,
        slot: bufferization.BufferSlot,
        memory_assignment: memory_space.MemorySpaceAssignment,
        layout_assignment: layout_planning.LayoutAssignment,
    ) !PlannedSlot {
        if (slot.id != memory_assignment.slot_id or slot.id != layout_assignment.slot_id) {
            return error.InvalidArtifact;
        }
        const dims = try allocator.dupe(i64, slot.dims);
        errdefer allocator.free(dims);

        var element_strides: ?[]u64 = null;
        if (layout_assignment.element_strides) |strides| {
            element_strides = try allocator.dupe(u64, strides);
            errdefer if (element_strides) |owned| allocator.free(owned);
        }

        const minor_to_major = try allocator.dupe(usize, layout_assignment.minor_to_major);
        errdefer allocator.free(minor_to_major);

        const constant_payload = try constantPayloadForSlot(allocator, slot);
        errdefer if (constant_payload.len != 0) allocator.free(constant_payload);

        const layout_fingerprint = layoutFingerprint(
            memory_assignment.space,
            layout_assignment.kind,
            dims,
            element_strides,
            minor_to_major,
            layout_assignment.alignment,
            layout_assignment.contiguous,
            layout_assignment.static_layout,
        );

        return .{
            .slot_id = slot.id,
            .role = slot.role,
            .dtype = slot.dtype,
            .memory_space = memory_assignment.space,
            .memory_access = memory_assignment.access,
            .boundary_transfer = memory_assignment.transfer,
            .layout_kind = layout_assignment.kind,
            .dims = dims,
            .element_strides = element_strides,
            .minor_to_major = minor_to_major,
            .element_count = slot.element_count,
            .byte_size = slot.byte_size,
            .alignment = layout_assignment.alignment,
            .contiguous = layout_assignment.contiguous,
            .static_layout = layout_assignment.static_layout,
            .layout_fingerprint = layout_fingerprint,
            .constant_payload = constant_payload,
        };
    }

    fn deinit(self: *PlannedSlot, allocator: std.mem.Allocator) void {
        allocator.free(self.dims);
        if (self.element_strides) |strides| allocator.free(strides);
        allocator.free(self.minor_to_major);
        if (self.constant_payload.len != 0) allocator.free(self.constant_payload);
        self.* = undefined;
    }

    fn copy(self: PlannedSlot, allocator: std.mem.Allocator) gpu.BackendError!PlannedSlot {
        const dims = allocator.dupe(i64, self.dims) catch return error.OutOfMemory;
        errdefer allocator.free(dims);

        var element_strides: ?[]u64 = null;
        if (self.element_strides) |strides| {
            element_strides = allocator.dupe(u64, strides) catch return error.OutOfMemory;
            errdefer if (element_strides) |owned| allocator.free(owned);
        }

        const minor_to_major = allocator.dupe(
            usize,
            self.minor_to_major,
        ) catch return error.OutOfMemory;
        errdefer allocator.free(minor_to_major);

        const constant_payload = allocator.dupe(
            u8,
            self.constant_payload,
        ) catch return error.OutOfMemory;
        errdefer if (constant_payload.len != 0) allocator.free(constant_payload);

        return .{
            .slot_id = self.slot_id,
            .role = self.role,
            .dtype = self.dtype,
            .memory_space = self.memory_space,
            .memory_access = self.memory_access,
            .boundary_transfer = self.boundary_transfer,
            .layout_kind = self.layout_kind,
            .dims = dims,
            .element_strides = element_strides,
            .minor_to_major = minor_to_major,
            .element_count = self.element_count,
            .byte_size = self.byte_size,
            .alignment = self.alignment,
            .contiguous = self.contiguous,
            .static_layout = self.static_layout,
            .layout_fingerprint = self.layout_fingerprint,
            .constant_payload = constant_payload,
        };
    }

    pub fn hasStaticSize(self: PlannedSlot) bool {
        return self.byte_size != null;
    }

    pub fn constantBytes(self: PlannedSlot) ?[]const u8 {
        if (!self.role.constant) return null;
        return self.constant_payload;
    }
};

pub const BackendArtifactPlan = struct {
    allocator: std.mem.Allocator,
    backend_kind: gpu.BackendKind,
    format: gpu_abi.ArtifactFormat,
    target_profile: target_profile.BackendTargetProfile,
    numerical_profile: target_profile.NumericalProfile = .reproducible,
    partition_fingerprint: ?u64 = null,
    slots: []PlannedSlot,
    input_slot_ids: []usize,
    output_slot_ids: []usize,
    kernels: std.ArrayListUnmanaged(PlannedKernel),
    total_kernel_ops: usize = 0,
    total_static_bytes: u64 = 0,
    control: control.Tape = .{},
    control_storage: std.heap.ArenaAllocator,

    pub fn init(
        allocator: std.mem.Allocator,
        profile: target_profile.BackendTargetProfile,
    ) BackendArtifactPlan {
        return .{
            .allocator = allocator,
            .backend_kind = profile.backend_kind,
            .format = profile.artifact_format,
            .target_profile = profile,
            .numerical_profile = .reproducible,
            .partition_fingerprint = null,
            .slots = &.{},
            .input_slot_ids = &.{},
            .output_slot_ids = &.{},
            .kernels = .empty,
            .control_storage = std.heap.ArenaAllocator.init(allocator),
        };
    }

    pub fn deinit(self: *BackendArtifactPlan) void {
        self.control_storage.deinit();
        for (self.kernels.items) |*kernel| {
            kernel.deinit(self.allocator);
        }
        self.kernels.deinit(self.allocator);
        for (self.slots) |*slot| {
            slot.deinit(self.allocator);
        }
        if (self.slots.len != 0) self.allocator.free(self.slots);
        if (self.input_slot_ids.len != 0) self.allocator.free(self.input_slot_ids);
        if (self.output_slot_ids.len != 0) self.allocator.free(self.output_slot_ids);
        self.* = undefined;
    }

    pub fn copy(
        self: *const BackendArtifactPlan,
        allocator: std.mem.Allocator,
    ) gpu.BackendError!BackendArtifactPlan {
        var copied = BackendArtifactPlan.init(allocator, self.target_profile);
        errdefer copied.deinit();
        copied.numerical_profile = self.numerical_profile;
        copied.partition_fingerprint = self.partition_fingerprint;

        const slots = allocator.alloc(PlannedSlot, self.slots.len) catch return error.OutOfMemory;
        var slots_owned = true;
        var initialized_slots: usize = 0;
        errdefer {
            if (slots_owned) {
                for (slots[0..initialized_slots]) |*slot| slot.deinit(allocator);
                if (slots.len != 0) allocator.free(slots);
            }
        }
        for (self.slots, 0..) |slot, index| {
            slots[index] = try slot.copy(allocator);
            initialized_slots += 1;
        }
        copied.slots = slots;
        slots_owned = false;

        copied.input_slot_ids = allocator.dupe(
            usize,
            self.input_slot_ids,
        ) catch return error.OutOfMemory;

        copied.output_slot_ids = allocator.dupe(
            usize,
            self.output_slot_ids,
        ) catch return error.OutOfMemory;

        try copied.kernels.ensureTotalCapacity(allocator, self.kernels.items.len);
        for (self.kernels.items) |kernel| {
            var kernel_copy = try kernel.copy(allocator);
            var kernel_owned = true;
            errdefer if (kernel_owned) kernel_copy.deinit(allocator);
            copied.kernels.appendAssumeCapacity(kernel_copy);
            kernel_owned = false;
        }

        copied.total_kernel_ops = self.total_kernel_ops;
        copied.total_static_bytes = self.total_static_bytes;
        copied.control = control.copyInto(copied.control_storage.allocator(), self.control) catch
            return error.OutOfMemory;
        return copied;
    }

    pub fn slotCount(self: BackendArtifactPlan) usize {
        return self.slots.len;
    }

    pub fn kernelCount(self: BackendArtifactPlan) usize {
        return self.kernels.items.len;
    }

    pub fn slotById(self: *const BackendArtifactPlan, slot_id: usize) ?*const PlannedSlot {
        if (slot_id < self.slots.len and self.slots[slot_id].slot_id == slot_id) {
            return &self.slots[slot_id];
        }
        for (self.slots) |*slot| {
            if (slot.slot_id == slot_id) return slot;
        }
        return null;
    }

    fn setSlots(
        self: *BackendArtifactPlan,
        buffer_plan: *const bufferization.BufferPlanAnalysis,
        memory_plan: *const memory_space.MemorySpacePlanAnalysis,
        layout_plan: *const layout_planning.LayoutPlanAnalysis,
        choir_module: *ir.Operation,
    ) !void {
        std.debug.assert(self.slots.len == 0);
        std.debug.assert(self.input_slot_ids.len == 0);
        std.debug.assert(self.output_slot_ids.len == 0);

        const slots = try self.allocator.alloc(PlannedSlot, buffer_plan.slots.items.len);
        var initialized: usize = 0;
        errdefer {
            for (slots[0..initialized]) |*slot| {
                slot.deinit(self.allocator);
            }
            if (slots.len != 0) self.allocator.free(slots);
        }
        for (buffer_plan.slots.items, 0..) |slot, index| {
            const memory_assignment = memory_plan.getAssignmentForSlot(slot.id) orelse {
                return error.MissingMemorySpaceAssignment;
            };
            const layout_assignment = layout_plan.getAssignmentForSlot(slot.id) orelse {
                return error.MissingLayoutAssignment;
            };
            slots[index] = try PlannedSlot.init(
                self.allocator,
                slot,
                memory_assignment.*,
                layout_assignment.*,
            );
            initialized += 1;
        }

        const input_slot_ids = try collectInputSlotIds(self.allocator, buffer_plan);
        errdefer if (input_slot_ids.len != 0) self.allocator.free(input_slot_ids);

        const output_slot_ids = try collectOutputSlotIds(self.allocator, choir_module, buffer_plan);
        errdefer if (output_slot_ids.len != 0) self.allocator.free(output_slot_ids);

        self.slots = slots;
        self.input_slot_ids = input_slot_ids;
        self.output_slot_ids = output_slot_ids;
    }

    fn addKernel(
        self: *BackendArtifactPlan,
        outline: kernelization_model.KernelOutline,
        resources: schedule_planning.ScheduleResourceEstimate,
        legal: backend_legalization.BackendKernelLegalization,
        artifact: gpu.KernelArtifact,
        launch_resources: LaunchResourcePlan,
        kernel_call_launch: ?KernelCallLaunch,
        element_count_argument: ElementCountArgument,
        element_count_argument_value: u64,
        runtime_scalar_argument_count: u32,
        runtime_scalar_defaults: []const gpu_abi.ScalarArgument,
        static_arguments: []const gpu_abi.ScalarArgument,
        compile: PlannedKernelCompileContract,
        output_fill_pattern: ?u32,
        scratch_fill_pattern: ?u32,
    ) !void {
        var owned_artifact = artifact;
        errdefer owned_artifact.deinit();
        var owned_compile = compile;
        errdefer owned_compile.deinit(self.allocator);

        const input_slot_ids = try self.allocator.dupe(usize, outline.input_slot_ids);
        errdefer self.allocator.free(input_slot_ids);
        const owned_runtime_scalar_defaults = try self.allocator.dupe(
            gpu_abi.ScalarArgument,
            runtime_scalar_defaults,
        );
        errdefer if (owned_runtime_scalar_defaults.len !=
            0) self.allocator.free(owned_runtime_scalar_defaults);
        const owned_static_arguments = try self.allocator.dupe(
            gpu_abi.ScalarArgument,
            static_arguments,
        );
        errdefer if (owned_static_arguments.len != 0) self.allocator.free(owned_static_arguments);
        const output_layout_fingerprint = try self.layoutFingerprintForSlot(outline.output_slot_id);
        const input_layout_fingerprint = try self.layoutFingerprintForInputs(input_slot_ids);

        try self.kernels.append(self.allocator, .{
            .compile = owned_compile,
            .kernel_id = outline.id,
            .work_item_id = outline.work_item_id,
            .output_slot_id = outline.output_slot_id,
            .input_slot_ids = input_slot_ids,
            .output_layout_fingerprint = output_layout_fingerprint,
            .input_layout_fingerprint = input_layout_fingerprint,
            .element_count = outline.element_count,
            .op_count = outline.op_count,
            .resources = resources,
            .artifact = owned_artifact,
            .launch_resources = launch_resources,
            .kernel_call_launch = kernel_call_launch,
            .element_count_argument = element_count_argument,
            .element_count_argument_value = element_count_argument_value,
            .runtime_scalar_argument_count = runtime_scalar_argument_count,
            .runtime_scalar_defaults = owned_runtime_scalar_defaults,
            .static_arguments = owned_static_arguments,
            .output_fill_pattern = output_fill_pattern,
            .scratch_fill_pattern = scratch_fill_pattern,
        });
        self.total_kernel_ops += outline.op_count;
        self.total_static_bytes += legal.static_bytes;
    }

    pub fn addStandaloneKernel(
        self: *BackendArtifactPlan,
        artifact: gpu.KernelArtifact,
        launch_resources: LaunchResourcePlan,
        compile: PlannedKernelCompileContract,
        options: StandaloneKernelOptions,
    ) !void {
        var owned_artifact = artifact;
        errdefer owned_artifact.deinit();
        var owned_compile = compile;
        errdefer owned_compile.deinit(self.allocator);

        try control.Argument.validateConcrete(options.control_arguments, compile.argument_count);

        const input_slot_ids = try self.allocator.alloc(usize, 0);
        errdefer self.allocator.free(input_slot_ids);
        const owned_static_arguments = try self.allocator.dupe(
            gpu_abi.ScalarArgument,
            options.static_arguments,
        );
        errdefer if (owned_static_arguments.len != 0) self.allocator.free(owned_static_arguments);

        const arguments = try self.allocator.dupe(control.Argument, options.control_arguments);
        errdefer self.allocator.free(arguments);

        try self.kernels.append(self.allocator, .{
            .compile = owned_compile,
            .kernel_id = 0,
            .work_item_id = 0,
            .output_slot_id = 0,
            .input_slot_ids = input_slot_ids,
            .output_layout_fingerprint = 0,
            .input_layout_fingerprint = 0,
            .element_count = launch_resources.element_count,
            .op_count = 0,
            .resources = .{
                .element_count = launch_resources.element_count,
                .element_size = 1,
                .op_count = 0,
            },
            .artifact = owned_artifact,
            .launch_resources = launch_resources,
            .kernel_call_launch = null,
            .element_count_argument = .none,
            .element_count_argument_value = 0,
            .runtime_scalar_argument_count = options.runtime_scalar_argument_count,
            .runtime_scalar_defaults = &.{},
            .static_arguments = owned_static_arguments,
            .control_arguments = arguments,
        });
    }

    fn layoutFingerprintForSlot(
        self: *const BackendArtifactPlan,
        slot_id: usize,
    ) !u64 {
        const slot = self.slotById(slot_id) orelse return error.InvalidArtifact;
        return slot.layout_fingerprint;
    }

    pub fn layoutFingerprintForInputs(
        self: *const BackendArtifactPlan,
        input_slot_ids: []const usize,
    ) !u64 {
        var builder = choir.product.incremental.FingerprintBuilder{};
        builder.updateBytes("accy.artifact.input_layouts");
        builder.updateUsize(input_slot_ids.len);
        for (input_slot_ids) |slot_id| {
            const slot = self.slotById(slot_id) orelse return error.InvalidArtifact;
            builder.updateU64(slot.layout_fingerprint);
        }
        return builder.finish();
    }
};

pub const BackendSlotLifetime = struct {
    slot_id: usize,
    role: bufferization.BufferRole,
    dtype: gpu_abi.DType,
    memory_space: memory_space.MemorySpace,
    layout_kind: layout_planning.LayoutKind,
    element_count: ?u64,
    byte_size: ?u64,
    alignment: u64,
    layout_fingerprint: u64,
    first_kernel_index: usize = std.math.maxInt(usize),
    last_kernel_index: usize = 0,

    pub fn hasKernelUse(self: BackendSlotLifetime) bool {
        return self.first_kernel_index != std.math.maxInt(usize);
    }

    pub fn isBackendAllocatable(self: BackendSlotLifetime) bool {
        return self.hasKernelUse() and
            !self.role.input and !self.role.constant and self.byte_size != null;
    }
};

pub const BackendBufferAllocationPlan = struct {
    allocation_id: usize,
    byte_size: u64,
    dtype: gpu_abi.DType,
    memory_space: memory_space.MemorySpace,
    layout_kind: layout_planning.LayoutKind,
    element_count: ?u64,
    alignment: u64,
    layout_fingerprint: u64,
    last_kernel_index: usize,
};

pub const BackendBufferReuseAssignment = struct {
    slot_id: usize,
    allocation_id: usize,
};

pub const BackendMemoryPlan = struct {
    allocator: std.mem.Allocator,
    lifetimes: []BackendSlotLifetime,
    allocations: []BackendBufferAllocationPlan,
    assignments: []BackendBufferReuseAssignment,
    total_static_slot_bytes: u64 = 0,
    allocated_static_bytes: u64 = 0,
    peak_static_live_bytes: u64 = 0,

    pub fn deinit(self: *BackendMemoryPlan) void {
        if (self.lifetimes.len != 0) self.allocator.free(self.lifetimes);
        if (self.allocations.len != 0) self.allocator.free(self.allocations);
        if (self.assignments.len != 0) self.allocator.free(self.assignments);
        self.* = undefined;
    }

    pub fn assignmentForSlot(
        self: BackendMemoryPlan,
        slot_id: usize,
    ) ?BackendBufferReuseAssignment {
        for (self.assignments) |assignment| {
            if (assignment.slot_id == slot_id) return assignment;
        }
        return null;
    }

    pub fn allocationForId(
        self: BackendMemoryPlan,
        allocation_id: usize,
    ) ?BackendBufferAllocationPlan {
        for (self.allocations) |allocation| {
            if (allocation.allocation_id == allocation_id) return allocation;
        }
        return null;
    }
};

pub fn createBackendMemoryPlan(
    allocator: std.mem.Allocator,
    artifact_plan: *const BackendArtifactPlan,
) !BackendMemoryPlan {
    const lifetimes = try allocator.alloc(BackendSlotLifetime, artifact_plan.slots.len);
    errdefer allocator.free(lifetimes);
    for (artifact_plan.slots, 0..) |slot, index| {
        lifetimes[index] = .{
            .slot_id = slot.slot_id,
            .role = slot.role,
            .dtype = slot.dtype,
            .memory_space = slot.memory_space,
            .layout_kind = slot.layout_kind,
            .element_count = slot.element_count,
            .byte_size = slot.byte_size,
            .alignment = slot.alignment,
            .layout_fingerprint = slot.layout_fingerprint,
        };
    }

    const end_index = artifact_plan.kernels.items.len;
    if (artifact_plan.control.instructions.len != 0) {
        try recordControlLifetimes(allocator, lifetimes, artifact_plan, end_index);
    } else for (artifact_plan.kernels.items, 0..) |kernel, kernel_index| {
        try recordSlotLifetimeUse(lifetimes, kernel.output_slot_id, kernel_index);
        for (kernel.input_slot_ids) |slot_id| {
            try recordSlotLifetimeUse(lifetimes, slot_id, kernel_index);
        }
    }

    for (artifact_plan.output_slot_ids) |slot_id| {
        const lifetime = lifetimeForSlot(lifetimes, slot_id) orelse return error.InvalidArtifact;
        if (lifetime.hasKernelUse()) {
            lifetime.last_kernel_index = @max(lifetime.last_kernel_index, end_index);
        }
    }

    var allocation_list: std.ArrayListUnmanaged(BackendBufferAllocationPlan) = .empty;
    errdefer allocation_list.deinit(allocator);
    var assignment_list: std.ArrayListUnmanaged(BackendBufferReuseAssignment) = .empty;
    errdefer assignment_list.deinit(allocator);
    var candidate_indices: std.ArrayListUnmanaged(usize) = .empty;
    defer candidate_indices.deinit(allocator);

    var total_static_slot_bytes: u64 = 0;
    for (lifetimes, 0..) |lifetime, index| {
        if (!lifetime.isBackendAllocatable()) continue;
        total_static_slot_bytes += lifetime.byte_size.?;
        try candidate_indices.append(allocator, index);
    }
    std.mem.sort(usize, candidate_indices.items, lifetimes, lessLifetimeIndex);

    var allocated_static_bytes: u64 = 0;
    for (candidate_indices.items) |lifetime_index| {
        const lifetime = lifetimes[lifetime_index];
        const allocation_index = reusableAllocationIndex(allocation_list.items, lifetime) orelse
            blk: {
                const allocation_id = allocation_list.items.len;
                const allocation = BackendBufferAllocationPlan{
                    .allocation_id = allocation_id,
                    .byte_size = lifetime.byte_size.?,
                    .dtype = lifetime.dtype,
                    .memory_space = lifetime.memory_space,
                    .layout_kind = lifetime.layout_kind,
                    .element_count = lifetime.element_count,
                    .alignment = lifetime.alignment,
                    .layout_fingerprint = lifetime.layout_fingerprint,
                    .last_kernel_index = lifetime.last_kernel_index,
                };
                try allocation_list.append(allocator, allocation);
                allocated_static_bytes += allocation.byte_size;
                break :blk allocation_id;
            };
        allocation_list.items[allocation_index].last_kernel_index = lifetime.last_kernel_index;
        try assignment_list.append(allocator, .{
            .slot_id = lifetime.slot_id,
            .allocation_id = allocation_list.items[allocation_index].allocation_id,
        });
    }

    const allocations = try allocation_list.toOwnedSlice(allocator);
    errdefer if (allocations.len != 0) allocator.free(allocations);
    const assignments = try assignment_list.toOwnedSlice(allocator);
    errdefer if (assignments.len != 0) allocator.free(assignments);

    return .{
        .allocator = allocator,
        .lifetimes = lifetimes,
        .allocations = allocations,
        .assignments = assignments,
        .total_static_slot_bytes = total_static_slot_bytes,
        .allocated_static_bytes = allocated_static_bytes,
        .peak_static_live_bytes = peakStaticLiveBytes(lifetimes, end_index),
    };
}

fn recordControlLifetimes(
    allocator: std.mem.Allocator,
    lifetimes: []BackendSlotLifetime,
    artifact_plan: *const BackendArtifactPlan,
    end_index: usize,
) !void {
    const instructions = artifact_plan.control.instructions;
    const logical = try allocator.alloc(bool, lifetimes.len);
    defer allocator.free(logical);
    const reads = try allocator.alloc(usize, lifetimes.len);
    defer allocator.free(reads);
    const Provenance = struct {
        sliced: bool = false,
        sliced_writer: bool = false,
        producer: bool = false,
        producer_frame: ?control.Frame = null,
    };
    const provenance = try allocator.alloc(Provenance, lifetimes.len);
    defer allocator.free(provenance);
    @memset(provenance, .{});
    const Scope = struct { frame: control.Frame, first: usize };
    var scopes: std.ArrayListUnmanaged(Scope) = .empty;
    defer scopes.deinit(allocator);
    @memset(logical, false);
    @memset(reads, 0);
    for (instructions) |instruction| {
        if (instruction != .begin) continue;
        for (instruction.begin.carries) |carry| {
            for ([_]control.Value{ carry.input_value, carry.output_value, carry.result_value }) |value| {
                if (value >= logical.len) return error.InvalidArtifact;
            }
            logical[carry.input_value] = true;
            logical[carry.result_value] = true;
            if (carry.forwarded == null) logical[carry.output_value] = true;
        }
    }
    const Use = struct {
        fn record(
            view: control.View,
            at: usize,
            states: []BackendSlotLifetime,
            virtual: []const bool,
            read: []usize,
            origins: []Provenance,
            access: gpu.BufferAccess,
            frame: ?control.Frame,
        ) !void {
            if (view.source != .value) return;
            const value = view.source.value;
            if (value >= read.len) return error.InvalidArtifact;
            read[value] = @max(read[value], at);
            if (!virtual[value]) {
                const lifetime = lifetimeForSlot(states, value) orelse return error.InvalidArtifact;
                const partial = view.offset.base_bytes != 0 or view.offset.terms.len != 0 or
                    lifetime.byte_size == null or view.footprint_bytes != lifetime.byte_size.?;
                const origin = &origins[value];
                origin.sliced = origin.sliced or partial;
                origin.sliced_writer = origin.sliced_writer or (partial and access != .read_only);
                if (!lifetime.hasKernelUse()) {
                    origin.producer = !partial and access == .write_only;
                    origin.producer_frame = frame;
                } else if (lifetime.first_kernel_index == at and (partial or access != .write_only)) {
                    origin.producer = false;
                }
                try recordSlotLifetimeUse(states, value, at);
            }
        }
    };
    var position: usize = 0;
    for (instructions) |instruction| switch (instruction) {
        .begin => |loop| {
            for (loop.carries) |carry| {
                try Use.record(carry.initial, position, lifetimes, logical, reads, provenance, .read_only, null);
            }
            try scopes.append(allocator, .{ .frame = loop.frame, .first = position });
        },
        .launch => |launch| {
            if (launch.node >= artifact_plan.kernels.items.len) return error.InvalidArtifact;
            const kernel = artifact_plan.kernels.items[launch.node];
            const frame = if (scopes.getLastOrNull()) |scope| scope.frame else null;
            for (launch.buffers) |binding| {
                try Use.record(binding.view, position, lifetimes, logical, reads, provenance, kernel.bankAccess(binding.index), frame);
            }
            position += 1;
        },
        .end => |frame| {
            const scope = scopes.pop() orelse return error.InvalidArtifact;
            if (scope.frame != frame) return error.InvalidArtifact;
            for (instructions) |candidate| {
                if (candidate != .begin or candidate.begin.frame != frame) continue;
                if (candidate.begin.proceed) |value| {
                    const read = control.View{
                        .source = .{ .value = value },
                        .logical_elements = 0,
                        .footprint_bytes = 0,
                    };
                    try Use.record(read, position -| 1, lifetimes, logical, reads, provenance, .read_only, null);
                }
                for (candidate.begin.carries) |carry| {
                    const read = carry.forwarded orelse continue;
                    try Use.record(read, position -| 1, lifetimes, logical, reads, provenance, .read_only, null);
                }
            }
        },
    };
    for (artifact_plan.output_slot_ids) |slot_id| {
        if (slot_id >= reads.len) return error.InvalidArtifact;
        reads[slot_id] = end_index;
    }
    var changed = true;
    while (changed) {
        changed = false;
        for (instructions) |instruction| {
            if (instruction != .begin) continue;
            var latest: usize = 0;
            var aliased = false;
            for (instruction.begin.carries) |carry| {
                latest = @max(latest, reads[carry.result_value], reads[carry.input_value]);
                aliased = aliased or (carry.forwarded != null and carry.input_value != carry.output_value);
            }
            for (instruction.begin.carries) |carry| {
                const until = if (aliased) latest else @max(reads[carry.result_value], reads[carry.input_value]);
                for ([_]control.Reference{ carry.initial.source, carry.outputSource() }) |source| {
                    const value = switch (source) {
                        .value => |value| value,
                        .carry => |ref| for (instructions) |owner| {
                            if (owner != .begin or owner.begin.frame != ref.frame) continue;
                            if (ref.index >= owner.begin.carries.len) return error.InvalidArtifact;
                            break owner.begin.carries[ref.index].input_value;
                        } else return error.InvalidArtifact,
                    };
                    if (value >= reads.len) return error.InvalidArtifact;
                    if (reads[value] < until) {
                        reads[value] = until;
                        changed = true;
                    }
                }
            }
        }
    }
    for (lifetimes, reads) |*lifetime, read| {
        if (lifetime.hasKernelUse()) lifetime.last_kernel_index = @max(lifetime.last_kernel_index, read);
    }
    if (scopes.items.len != 0) return error.InvalidArtifact;
    position = 0;
    for (instructions) |instruction| switch (instruction) {
        .begin => |loop| try scopes.append(allocator, .{ .frame = loop.frame, .first = position }),
        .launch => position += 1,
        .end => |frame| {
            const scope = scopes.pop() orelse return error.InvalidArtifact;
            if (scope.frame != frame) return error.InvalidArtifact;
            if (position == scope.first) continue;
            for (lifetimes) |*lifetime| {
                if (!lifetime.hasKernelUse() or lifetime.first_kernel_index >= position or
                    lifetime.last_kernel_index < scope.first) continue;
                const origin = provenance[lifetime.slot_id];
                if (origin.sliced and (origin.sliced_writer or !origin.producer or origin.producer_frame != scope.frame)) {
                    lifetime.first_kernel_index = @min(lifetime.first_kernel_index, scope.first);
                } else if (lifetime.first_kernel_index >= scope.first) continue;
                lifetime.last_kernel_index = @max(lifetime.last_kernel_index, position - 1);
            }
        },
    };
    if (scopes.items.len != 0) return error.InvalidArtifact;
}

fn recordSlotLifetimeUse(
    lifetimes: []BackendSlotLifetime,
    slot_id: usize,
    kernel_index: usize,
) !void {
    const lifetime = lifetimeForSlot(lifetimes, slot_id) orelse return error.InvalidArtifact;
    if (!lifetime.hasKernelUse()) {
        lifetime.first_kernel_index = kernel_index;
        lifetime.last_kernel_index = kernel_index;
        return;
    }
    lifetime.first_kernel_index = @min(lifetime.first_kernel_index, kernel_index);
    lifetime.last_kernel_index = @max(lifetime.last_kernel_index, kernel_index);
}

fn lifetimeForSlot(
    lifetimes: []BackendSlotLifetime,
    slot_id: usize,
) ?*BackendSlotLifetime {
    if (slot_id < lifetimes.len and lifetimes[slot_id].slot_id == slot_id) {
        return &lifetimes[slot_id];
    }
    for (lifetimes) |*lifetime| {
        if (lifetime.slot_id == slot_id) return lifetime;
    }
    return null;
}

fn lessLifetimeIndex(
    lifetimes: []BackendSlotLifetime,
    lhs_index: usize,
    rhs_index: usize,
) bool {
    const lhs = lifetimes[lhs_index];
    const rhs = lifetimes[rhs_index];
    if (lhs.first_kernel_index != rhs.first_kernel_index) {
        return lhs.first_kernel_index < rhs.first_kernel_index;
    }
    return lhs.slot_id < rhs.slot_id;
}

pub fn reusableAllocationIndex(
    allocations: []const BackendBufferAllocationPlan,
    lifetime: BackendSlotLifetime,
) ?usize {
    for (allocations, 0..) |allocation, index| {
        if (allocation.last_kernel_index >= lifetime.first_kernel_index) continue;
        if (allocation.byte_size != lifetime.byte_size.?) continue;
        if (allocation.dtype != lifetime.dtype) continue;
        if (allocation.memory_space != lifetime.memory_space) continue;
        if (allocation.layout_kind != lifetime.layout_kind) continue;
        if (allocation.element_count != lifetime.element_count) continue;
        if (allocation.alignment != lifetime.alignment) continue;
        if (allocation.layout_fingerprint != lifetime.layout_fingerprint) continue;
        return index;
    }
    return null;
}

fn peakStaticLiveBytes(lifetimes: []const BackendSlotLifetime, end_index: usize) u64 {
    var peak: u64 = 0;
    for (0..end_index + 1) |kernel_index| {
        var live: u64 = 0;
        for (lifetimes) |lifetime| {
            if (!lifetime.isBackendAllocatable()) continue;
            if (lifetime.first_kernel_index > kernel_index) continue;
            if (lifetime.last_kernel_index < kernel_index) continue;
            live += lifetime.byte_size.?;
        }
        peak = @max(peak, live);
    }
    return peak;
}

pub fn createBackendArtifactPlan(
    allocator: std.mem.Allocator,
    profile: gpu_abi.TargetProfile,
    source: BackendArtifactPlanSource,
    options: ArtifactPlanOptions,
) !BackendArtifactPlan {
    const pass_ctx = source.pass_ctx;
    const choir_module = source.choir_module;
    const schedule_plan = try schedule_planning.getSchedulePlanAnalysis(pass_ctx, choir_module);
    const buffer_plan = try bufferization.getBufferPlanAnalysis(pass_ctx, choir_module);
    const memory_plan = try memory_space.getMemorySpacePlanAnalysis(pass_ctx, choir_module);
    const layout_plan = try layout_planning.getLayoutPlanAnalysis(pass_ctx, choir_module);
    const outline_plan = try kernel_outlining.getKernelOutlinePlanAnalysis(pass_ctx, choir_module);
    const legal_plan = try backend_legalization.getBackendLegalizationAnalysis(
        pass_ctx,
        choir_module,
    );

    return createFromPlans(allocator, profile, .{
        .root = choir_module,
        .profile = target_profile.readBackendTargetProfile(choir_module),
        .numerical_profile = target_profile.readNumericalProfile(choir_module),
        .partition_fingerprint = target_profile.readPartitionFingerprint(choir_module),
        .schedule = schedule_plan,
        .buffers = buffer_plan,
        .spaces = memory_plan,
        .layouts = layout_plan,
        .outlines = outline_plan,
        .generated = source.lowered_kernels,
        .lowered_from = source.lowered_from,
        .legal = legal_plan,
    }, options);
}

pub const PlanInputs = struct {
    root: *ir.Operation,
    profile: ?preparation.BackendTargetProfile,
    numerical_profile: ?target_profile.NumericalProfile = null,
    partition_fingerprint: ?u64 = null,
    schedule: *const schedule_planning.SchedulePlanAnalysis,
    buffers: *const bufferization.BufferPlanAnalysis,
    spaces: *const memory_space.MemorySpacePlanAnalysis,
    layouts: *const layout_planning.LayoutPlanAnalysis,
    outlines: *const kernelization_model.KernelOutlinePlanAnalysis,
    generated: *const kernelization.KernelizationAnalysis,
    legal: *const backend_legalization.BackendLegalizationAnalysis,
    target: ?*const accy_choir.record.target.Record = null,
    kernel: ?*const accy_choir.record.kernel.Record = null,
    lowered_from: ?*const kernelization_model.KernelOutlinePlanAnalysis = null,
};

pub const KernelOutlineField = enum { missing, kind, input_slot_ids, op_count, element_count };

pub const KernelOutlineMismatch = struct {
    work_item_id: usize,
    field: KernelOutlineField,
};

pub fn kernelOutlineMismatch(
    lowered_from: *const kernelization_model.KernelOutlinePlanAnalysis,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
) ?KernelOutlineMismatch {
    std.debug.assert(outline.work_item_id == work.id);
    const field: KernelOutlineField = field: {
        if (outline.op_count != work.opCount()) break :field .op_count;
        if (outline.element_count != work.element_count) break :field .element_count;
        const id = lowered_from.work_to_kernel.get(work.id) orelse break :field .missing;
        const lowered = lowered_from.kernels.items[id];
        std.debug.assert(lowered.work_item_id == work.id);
        if (lowered.kind != outline.kind) break :field .kind;
        if (!std.mem.eql(usize, lowered.input_slot_ids, outline.input_slot_ids)) {
            break :field .input_slot_ids;
        }
        if (lowered.op_count != outline.op_count) break :field .op_count;
        if (lowered.element_count != outline.element_count) break :field .element_count;
        return null;
    };
    return .{ .work_item_id = work.id, .field = field };
}

const CapturedKernel = struct {
    target: accy_choir.record.target.Kernel,
    lowered: accy_choir.record.kernel.Lowered,
};

fn capturedKernel(source: PlanInputs, position: usize) gpu.BackendError!?CapturedKernel {
    const target_record = source.target orelse {
        if (source.kernel != null) return error.InvalidArtifact;
        return null;
    };
    const kernel_record = source.kernel orelse return error.InvalidArtifact;
    const kernels = kernel_record.generated.kernels;
    if (target_record.kernels.len != kernels.len or position >= kernels.len) {
        return error.InvalidArtifact;
    }
    return .{ .target = target_record.kernels[position], .lowered = kernels[position] };
}

fn createFromPlans(
    allocator: std.mem.Allocator,
    target: gpu_abi.TargetProfile,
    source: PlanInputs,
    options: ArtifactPlanOptions,
) !BackendArtifactPlan {
    const existing_profile = source.profile;
    const format = options.format orelse
        if (existing_profile) |existing| existing.artifact_format else target.artifact_format;
    if (format != target.artifact_format) return error.UnsupportedArtifactFormat;
    const profile = try selectedTargetProfile(target, format, existing_profile);

    if (source.target != null and (existing_profile == null or
        existing_profile.?.artifact_format != format)) return error.TargetRecipeMismatch;
    if (options.numerical_profile) |requested| {
        if (source.numerical_profile) |prepared| {
            if (prepared != requested) return error.TargetRecipeMismatch;
        }
    }
    if (options.partition_fingerprint) |requested| {
        if (source.partition_fingerprint) |prepared| {
            if (prepared != requested) return error.TargetRecipeMismatch;
        }
    }
    const numerical_profile = options.numerical_profile orelse source.numerical_profile orelse .reproducible;
    const partition_fingerprint = options.partition_fingerprint orelse source.partition_fingerprint;
    try target_profile.validateNumericalProfile(
        profile,
        numerical_profile,
        source.root.context.arithmetic_policy,
    );
    var plan = BackendArtifactPlan.init(allocator, profile);
    errdefer plan.deinit();
    plan.numerical_profile = numerical_profile;
    plan.partition_fingerprint = partition_fingerprint;
    try plan.setSlots(source.buffers, source.spaces, source.layouts, source.root);
    const builder = ArtifactBuilder{
        .allocator = allocator,
        .target = target,
        .format = format,
        .source = source,
        .options = options,
        .plan = &plan,
    };
    for (source.outlines.kernels.items) |outline| try builder.appendOutline(outline);
    try installControlTape(&plan, source);
    return plan;
}

const ArtifactBuilder = struct {
    allocator: std.mem.Allocator,
    target: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    source: PlanInputs,
    options: ArtifactPlanOptions,
    plan: *BackendArtifactPlan,

    fn appendOutline(self: *const ArtifactBuilder, outline: kernelization_model.KernelOutline) !void {
        const legal = legalizationForKernel(self.source.legal, outline.id) orelse {
            return error.MissingKernelLegalization;
        };
        if (!legal.isLegal()) return backend_legalization.backendKernelStatusError(legal.status);

        const work = workItemById(self.source.schedule, outline.work_item_id) orelse {
            return error.MissingScheduleWorkItem;
        };
        if (kernelOutlineMismatch(
            self.source.lowered_from orelse self.source.outlines,
            outline,
            work.*,
        ) != null) {
            return error.KernelOutlineMismatch;
        }
        if (outline.kind != .kernel_call) if (self.source.generated.refusalForWork(work.id)) |refusal| {
            if (self.options.compile_failure) |report| report.* = .{
                .work_item_id = work.id,
                .stage = .kernelize,
                .stage_present = true,
                .cause = refusal.cause(),
            };
            return refusal.kind.err();
        };
        const run = self.source.generated.runForWork(work.id) orelse &.{};
        const run_start = if (self.source.generated.work_to_kernels.get(work.id)) |value|
            value.start
        else
            0;
        for (0..@max(run.len, 1)) |launch_index| {
            const lowered: ?*const kernelization.LoweredKernel =
                if (run.len == 0) null else &run[launch_index];
            var stage_outline = outline;
            stage_outline.id = self.plan.kernels.items.len;
            var stage_work = work.*;
            var stage_inputs: ?[]usize = null;
            defer if (stage_inputs) |inputs| self.allocator.free(inputs);
            if (lowered) |kernel_value| if (kernel_value.pipeline_binding) |binding| {
                if (binding.buffers.len == 0 or
                    binding.buffers.len >
                        gpu.contract.max_launch_arguments) return error.InvalidArtifact;
                stage_outline.output_slot_id = try control.source.pipelineSlot(
                    outline,
                    work.*,
                    self.source.buffers,
                    binding.buffers[0],
                );
                const inputs = try self.allocator.alloc(usize, binding.buffers.len - 1);
                stage_inputs = inputs;
                for (binding.buffers[1..], inputs) |reference, *slot| {
                    slot.* = try control.source.pipelineSlot(outline, work.*, self.source.buffers, reference);
                }
                stage_outline.input_slot_ids = inputs;
                stage_outline.element_count = binding.element_count;
                stage_work.element_count = binding.element_count;
                stage_work.resources.element_count = binding.element_count;
            };
            const captured = if (run.len == 0)
                null
            else
                try capturedKernel(self.source, run_start + launch_index);
            const identity = try target_product.KernelLaunchIdentity.init(stage_outline.id, outline.id, work.id, launch_index, run_start, run.len);
            try self.appendLaunch(stage_outline, stage_work, legal, lowered, captured, identity);
        }
    }

    fn appendLaunch(
        self: *const ArtifactBuilder,
        outline: kernelization_model.KernelOutline,
        work: schedule_planning.ScheduleWorkItem,
        legal: backend_legalization.BackendKernelLegalization,
        lowered: ?*const kernelization.LoweredKernel,
        captured: ?CapturedKernel,
        identity: target_product.KernelLaunchIdentity,
    ) !void {
        try identity.require(self.plan.kernels.items.len, work.id);
        errdefer if (self.options.compile_failure) |report| {
            report.launch_identity = identity;
            report.work_item_id = work.id;
        };
        var compile_plan = try compilePlanForWork(
            self.allocator,
            self.target,
            outline,
            work,
            self.source.buffers,
            self.source.root,
            self.source.generated.budget,
            lowered,
            self.options.kernel_call_registry,
            self.options.library_schedule_recognizer,
            captured,
            self.options.compile_failure,
            self.options.body_compilation_policy,
        );
        defer compile_plan.deinit(self.allocator);
        const before = self.plan.kernels.items.len;
        try self.publishKernel(outline, work, legal, compile_plan);
        std.debug.assert(self.plan.kernels.items.len == before + 1);
        self.plan.kernels.items[before].launch_identity = identity;
        if (lowered) |kernel_value| if (kernel_value.pipeline_binding) |binding| {
            self.plan.kernels.items[before].output_access = binding.output_access;
        };
        try installControlABI(
            self.allocator,
            self.plan,
            &self.plan.kernels.items[before],
            compile_plan.control_arguments,
            lowered,
            captured,
        );
    }

    fn publishKernel(
        self: *const ArtifactBuilder,
        outline: kernelization_model.KernelOutline,
        work: schedule_planning.ScheduleWorkItem,
        legal: backend_legalization.BackendKernelLegalization,
        compile_plan: CompilePlan,
    ) !void {
        const element_count_argument = try elementCountArgumentForWork(self.format, work, compile_plan);
        const element_count_argument_value = elementCountArgumentValueForWork(work, compile_plan);
        const launch_resources = try createLaunchResourcePlanForWork(
            self.target,
            self.format,
            work,
            compile_plan,
        );
        const required_dtypes = requiredDTypesForCompilePlan(work.dtype, &compile_plan);
        var compile = try self.compileContract(compile_plan, required_dtypes);
        var compile_owned = true;
        errdefer if (compile_owned) compile.deinit(self.allocator);
        const artifact = try createKernelArtifactFromCompilePlan(
            self.allocator,
            self.target,
            &compile_plan,
            outline.name,
            required_dtypes,
            compile_plan.required_features,
            compile_plan.required_subgroup,
        );
        compile_owned = false;
        try self.plan.addKernel(
            outline,
            work.resources,
            legal,
            artifact,
            launch_resources,
            kernelCallLaunchForCompilePlan(compile_plan),
            element_count_argument,
            element_count_argument_value,
            compile_plan.runtime_scalar_argument_count,
            compile_plan.runtime_scalar_defaults,
            compile_plan.static_arguments,
            compile,
            outputFillPatternForCompilePlan(compile_plan),
            scratchFillPatternForCompilePlan(compile_plan),
        );
    }

    fn compileContract(
        self: *const ArtifactBuilder,
        compile_plan: CompilePlan,
        required_dtypes: gpu_abi.DTypeSet,
    ) !PlannedKernelCompileContract {
        var contract = try PlannedKernelCompileContract.init(
            self.allocator,
            plannedCompileSource(compile_plan),
            plannedCompileLaunch(compile_plan),
            self.format,
            compile_plan.entry_name,
            compile_plan.argument_count,
            required_dtypes,
            compile_plan.required_features,
            compile_plan.required_subgroup,
            compile_plan.shape_family_fingerprint,
            compile_plan.payload,
        );
        contract.body = compile_plan.body;
        return contract;
    }
};

fn installControlABI(
    allocator: std.mem.Allocator,
    plan: *const BackendArtifactPlan,
    planned: *PlannedKernel,
    entry_arguments: []const control.Argument,
    lowered: ?*const kernelization.LoweredKernel,
    captured: ?CapturedKernel,
) !void {
    const body = lowered orelse {
        try installOpaqueControlABI(allocator, plan, planned, entry_arguments);
        return;
    };
    const params = if (captured) |sealed| sealed.lowered.program.params else body.program.params();
    const declared = if (captured) |sealed| sealed.lowered.control_arguments else body.control_arguments;
    if (params.len + planned.static_arguments.len != planned.compile.argument_count) {
        return error.InvalidArtifact;
    }
    planned.control_arguments = try @import("root.zig").abi.fromParameters(
        allocator,
        params,
        planned.static_arguments,
    );
    if (declared.len != 0) {
        if (declared.len != params.len) return error.InvalidArtifact;
        for (declared, planned.control_arguments[0..params.len]) |expected, actual| {
            if (!std.meta.eql(expected, actual)) return error.InvalidArtifact;
        }
    }
    try @import("root.zig").abi.writeTargetParameters(
        planned.control_arguments,
        plan.format,
        params,
        planned.static_arguments,
    );
    planned.control_offsets = try allocator.dupe(
        control.BufferOffset,
        if (captured) |sealed| sealed.lowered.control_offsets else body.control_offsets,
    );
    planned.control_stores = try control.copyStores(
        allocator,
        if (captured) |sealed| sealed.lowered.control_stores else body.control_stores,
    );
    planned.control_inputs = try allocator.dupe(
        control.Input,
        if (captured) |sealed| sealed.lowered.control_inputs else body.control_inputs,
    );
}

fn installOpaqueControlABI(
    allocator: std.mem.Allocator,
    plan: *const BackendArtifactPlan,
    planned: *PlannedKernel,
    declared: []const control.Argument,
) !void {
    if (declared.len != 0) {
        if (declared.len != planned.compile.argument_count) return error.InvalidArtifact;
        planned.control_arguments = try allocator.dupe(control.Argument, declared);
        return;
    }
    const has_count_buffer = planned.element_count_argument == .device_buffer_u32;
    const has_count_scalar = planned.element_count_argument == .scalar_u32;
    const buffers = planned.input_slot_ids.len + 1 + @intFromBool(has_count_buffer);
    const runtime_count = planned.runtime_scalar_argument_count + @intFromBool(has_count_scalar);
    const total = buffers + runtime_count + planned.static_arguments.len;
    if (total != planned.compile.argument_count) return error.InvalidArtifact;
    const arguments = try allocator.alloc(control.Argument, total);
    planned.control_arguments = arguments;
    for (arguments[0..buffers], 0..) |*argument, bank| {
        const dtype: gpu_abi.DType = if (has_count_buffer and bank == buffers - 1)
            .u32
        else blk: {
            const slot_id = if (bank == 0)
                planned.output_slot_id
            else
                planned.input_slot_ids[bank - 1];
            break :blk (plan.slotById(slot_id) orelse return error.InvalidArtifact).dtype;
        };
        argument.* = .{
            .argument_index = std.math.cast(u32, bank) orelse return error.InvalidArtifact,
            .bank = .{ .buffer = @intCast(bank) },
            .dtype = dtype,
        };
    }
    for (arguments[buffers..], 0..) |*argument, bank| {
        argument.* = .{
            .argument_index = std.math.cast(u32, buffers + bank) orelse
                return error.InvalidArtifact,
            .bank = .{ .scalar = std.math.cast(u32, bank) orelse return error.InvalidArtifact },
            .dtype = if (has_count_scalar and bank == 0)
                .u32
            else if (bank < runtime_count)
                null
            else
                @import("root.zig").abi.scalarType(planned.static_arguments[bank - runtime_count]),
        };
    }
}

const KernelOrigin = struct {
    outline: u32,
    stage_buffers: ?[]const @import("accy_kernel_model").core.pipeline.ValueRef,
};

fn kernelOrigins(
    arena: std.mem.Allocator,
    kernels: []const PlannedKernel,
    source: PlanInputs,
) ![]KernelOrigin {
    const origins = try arena.alloc(KernelOrigin, kernels.len);
    for (kernels, origins, 0..) |kernel, *origin, index| {
        const identity = kernel.launch_identity orelse return error.InvalidArtifact;
        try identity.require(index, kernel.work_item_id);
        if (kernel.kernel_id != index or identity.outline_id >= source.outlines.kernels.items.len) return error.InvalidArtifact;
        const outline = source.outlines.kernels.items[identity.outline_id];
        if (outline.id != identity.outline_id or outline.work_item_id != identity.work_item_id) return error.InvalidArtifact;
        const run = source.generated.runForWork(identity.work_item_id) orelse &.{};
        const run_start = if (source.generated.work_to_kernels.get(identity.work_item_id)) |value| value.start else 0;
        const expected = try target_product.KernelLaunchIdentity.init(index, outline.id, outline.work_item_id, identity.launch_index, run_start, run.len);
        if (!std.meta.eql(expected, identity)) return error.InvalidArtifact;
        const binding = if (run.len == 0) null else run[identity.launch_index].pipeline_binding;
        origin.* = .{
            .outline = std.math.cast(u32, identity.outline_id) orelse return error.InvalidArtifact,
            .stage_buffers = if (binding) |value| value.buffers else null,
        };
    }
    return origins;
}

fn installControlTape(plan: *BackendArtifactPlan, source: PlanInputs) !void {
    var draft = try control.source.build(
        plan.allocator,
        source.root,
        source.buffers,
        source.outlines.kernels.items,
    );
    defer draft.deinit();
    const arena = plan.control_storage.allocator();
    const bodies = try arena.alloc(control.source.Body, plan.kernels.items.len);
    const origins = try kernelOrigins(arena, plan.kernels.items, source);
    for (plan.kernels.items, origins, 0..) |*kernel, origin, index| {
        const extra_count = kernel.control_inputs.len + @intFromBool(
            kernel.element_count_argument == .device_buffer_u32,
        );
        const extra_storage = try arena.alloc(control.BufferBinding, extra_count);
        for (kernel.control_inputs, extra_storage[0..kernel.control_inputs.len]) |input, *binding| {
            if (input.value >= draft.values.len) return error.InvalidControlInput;
            binding.* = .{ .index = input.bank, .view = draft.values[input.value] };
        }
        if (kernel.element_count_argument == .device_buffer_u32) {
            const bank = std.math.cast(u32, kernel.input_slot_ids.len + 1) orelse
                return error.InvalidArtifact;
            const dtype = try controlCountType(kernel.control_arguments, .{ .buffer = bank });
            const binding = try appendControlCountSlot(
                plan,
                kernel.element_count_argument_value,
                dtype,
            );
            extra_storage[extra_storage.len - 1] = .{
                .index = std.math.cast(
                    u32,
                    kernel.input_slot_ids.len + 1,
                ) orelse return error.InvalidArtifact,
                .view = binding,
            };
        }
        const scalars = try @import("root.zig").abi.launchScalars(arena, .{
            .supplied = kernel.compile.source == .kernel_call,
            .runtime_count = kernel.runtime_scalar_argument_count,
            .defaults = kernel.runtime_scalar_defaults,
            .static = kernel.static_arguments,
            .count = if (kernel.element_count_argument == .scalar_u32)
                try artifact_abi.countScalar(
                    try controlCountType(kernel.control_arguments, .{ .scalar = 0 }),
                    kernel.element_count_argument_value,
                )
            else
                null,
        });
        const stage_slots = try arena.alloc(usize, kernel.input_slot_ids.len + 1);
        stage_slots[0] = kernel.output_slot_id;
        @memcpy(stage_slots[1..], kernel.input_slot_ids);
        bodies[index] = .{
            .outline = origin.outline,
            .node = std.math.cast(u32, index) orelse return error.InvalidArtifact,
            .stage_buffers = origin.stage_buffers,
            .stage_slots = stage_slots,
            .arguments = kernel.control_arguments,
            .offsets = kernel.control_offsets,
            .stores = kernel.control_stores,
            .extra_buffers = extra_storage,
            .scalars = scalars,
        };
    }
    plan.control = try control.source.bind(arena, &draft, bodies);
    for (plan.control.instructions) |instruction| {
        if (instruction != .launch) continue;
        const launch = instruction.launch;
        if (launch.buffers.len + launch.scalars.len > gpu.contract.max_launch_arguments) {
            return error.KernelLaunchArgumentCapacity;
        }
    }
}

fn controlCountType(
    arguments: []const control.Argument,
    bank: @FieldType(control.Argument, "bank"),
) !gpu_abi.DType {
    for (arguments) |argument| {
        if (!std.meta.eql(argument.bank, bank)) continue;
        const dtype = argument.dtype orelse return error.InvalidArtifact;
        if (dtype != .i32 and dtype != .u32) return error.InvalidArtifact;
        return dtype;
    }
    return error.InvalidArtifact;
}

fn appendControlCountSlot(
    plan: *BackendArtifactPlan,
    count: u64,
    dtype: gpu_abi.DType,
) !control.View {
    const maximum: u64 = if (dtype == .i32) std.math.maxInt(i32) else std.math.maxInt(u32);
    if (count > maximum) return error.UnsupportedOperation;
    const id = std.math.cast(u32, plan.slots.len) orelse return error.InvalidArtifact;
    const total = std.math.add(u64, plan.total_static_bytes, 4) catch return error.WorkOverflow;
    const allocator = plan.allocator;
    const dims = try allocator.dupe(i64, &.{1});
    errdefer allocator.free(dims);
    const strides = try allocator.dupe(u64, &.{1});
    errdefer allocator.free(strides);
    const order = try allocator.dupe(usize, &.{0});
    errdefer allocator.free(order);
    const bytes = try allocator.alloc(u8, 4);
    errdefer allocator.free(bytes);
    std.mem.writeInt(u32, bytes[0..4], @intCast(count), .little);
    const slots = try allocator.realloc(plan.slots, try std.math.add(usize, plan.slots.len, 1));
    slots[id] = .{
        .slot_id = id,
        .role = .{ .constant = true },
        .dtype = dtype,
        .memory_space = .device_constant,
        .memory_access = .read_only,
        .boundary_transfer = .none,
        .layout_kind = .row_major,
        .dims = dims,
        .element_strides = strides,
        .minor_to_major = order,
        .element_count = 1,
        .byte_size = 4,
        .alignment = 4,
        .contiguous = true,
        .static_layout = true,
        .layout_fingerprint = layoutFingerprint(
            .device_constant,
            .row_major,
            dims,
            strides,
            order,
            4,
            true,
            true,
        ),
        .constant_payload = bytes,
    };
    plan.slots = slots;
    plan.total_static_bytes = total;
    return .{ .source = .{ .value = id }, .logical_elements = 1, .footprint_bytes = 4 };
}

fn scratchFillPatternForCompilePlan(compile_plan: CompilePlan) ?u32 {
    const lowered = compile_plan.lowered_kernel orelse return null;
    return lowered.scratch_fill_pattern;
}

fn outputFillPatternForCompilePlan(compile_plan: CompilePlan) ?u32 {
    const lowered = compile_plan.lowered_kernel orelse return null;
    return lowered.output_fill_pattern;
}

pub fn createBackendArtifactPlanFromTargetJob(
    allocator: std.mem.Allocator,
    profile: gpu_abi.TargetProfile,
    target_module: *target_product.TargetJob,
    options: ArtifactPlanOptions,
) !BackendArtifactPlan {
    var pass_ctx = target_module.passContext();
    defer pass_ctx.deinit();
    var kernel_pass_ctx = target_module.kernel_module.passContext();
    defer kernel_pass_ctx.deinit();
    const lowered_from = try kernel_outlining.getKernelOutlinePlanAnalysis(
        &kernel_pass_ctx,
        target_module.kernel_module.choir_module,
    );
    return try createBackendArtifactPlan(
        allocator,
        profile,
        .{
            .pass_ctx = &pass_ctx,
            .choir_module = target_module.choir_module,
            .lowered_kernels = target_module.kernelizationProduct(),
            .lowered_from = lowered_from,
        },
        options,
    );
}

fn requiredDTypesForCompilePlan(
    work_dtype: gpu_abi.DType,
    compile_plan: *const CompilePlan,
) gpu_abi.DTypeSet {
    var dtypes = gpu_abi.DTypeSet.init(&.{work_dtype});
    dtypes.bits |= compile_plan.required_dtypes.bits;
    if (compile_plan.lowered_kernel) |lowered| {
        const lowered_dtypes = lowered.requiredDTypes();
        dtypes.bits |= lowered_dtypes.bits;
    }
    return dtypes;
}

fn requiredDTypesForKernelCallArtifact(
    artifact: KernelCallArtifact,
    work: schedule_planning.ScheduleWorkItem,
    outline: kernelization_model.KernelOutline,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) gpu.BackendError!gpu_abi.DTypeSet {
    var dtypes = artifact.required_dtypes;
    dtypes.insert(work.dtype);
    for (outline.input_slot_ids) |slot_id| {
        const slot = bufferSlotById(buffer_plan, slot_id) orelse return error.InvalidArtifact;
        dtypes.insert(slot.dtype);
    }
    return dtypes;
}

fn bufferSlotById(
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    slot_id: usize,
) ?*const bufferization.BufferSlot {
    if (slot_id < buffer_plan.slots.items.len and buffer_plan.slots.items[slot_id].id == slot_id) {
        return &buffer_plan.slots.items[slot_id];
    }
    for (buffer_plan.slots.items) |*slot| {
        if (slot.id == slot_id) return slot;
    }
    return null;
}

fn plannedCompileLaunch(compile_plan: CompilePlan) PlannedKernelCompileLaunch {
    return switch (compile_plan.launch) {
        .generic => .generic,
        .dot_general => .dot_general,
        .reduction => .reduction,
        .kernel_call => .kernel_call,
    };
}

fn plannedCompileSource(compile_plan: CompilePlan) PlannedKernelSource {
    return switch (compile_plan.launch) {
        .kernel_call => .kernel_call,
        else => .tensor,
    };
}

fn kernelCallLaunchForCompilePlan(compile_plan: CompilePlan) ?KernelCallLaunch {
    return switch (compile_plan.launch) {
        .kernel_call => |launch| launch,
        else => null,
    };
}

fn collectInputSlotIds(
    allocator: std.mem.Allocator,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) ![]usize {
    var slot_ids: std.ArrayListUnmanaged(usize) = .empty;
    errdefer slot_ids.deinit(allocator);
    for (buffer_plan.slots.items) |slot| {
        if (!slot.role.input) continue;
        try slot_ids.append(allocator, slot.id);
    }
    return try slot_ids.toOwnedSlice(allocator);
}

fn collectOutputSlotIds(
    allocator: std.mem.Allocator,
    choir_module: *ir.Operation,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) ![]usize {
    var slot_ids: std.ArrayListUnmanaged(usize) = .empty;
    errdefer slot_ids.deinit(allocator);
    try appendReturnSlotIds(allocator, choir_module, buffer_plan, &slot_ids);
    return try slot_ids.toOwnedSlice(allocator);
}

fn appendReturnSlotIds(
    allocator: std.mem.Allocator,
    op: *ir.Operation,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    slot_ids: *std.ArrayListUnmanaged(usize),
) !void {
    if (isReturnOp(op)) {
        for (op.getOperandValues()) |value| {
            const slot = buffer_plan.getSlot(value) orelse return error.UnsupportedOperation;
            try slot_ids.append(allocator, slot.id);
        }
    }

    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |current_op| {
                try appendReturnSlotIds(allocator, current_op, buffer_plan, slot_ids);
                current = current_op.next_op;
            }
        }
    }
}

fn isReturnOp(op: *ir.Operation) bool {
    return isName(op.name.name, "func.return") or
        isName(op.name.name, dialect_mod.AccyDialect.ReturnOp.operation_name);
}

fn isKernelCallOp(op: *ir.Operation) bool {
    return isName(op.name.name, dialect_mod.AccyDialect.KernelCallOp.operation_name);
}

fn isName(actual: []const u8, expected: []const u8) bool {
    return std.mem.eql(u8, actual, expected);
}

fn constantPayloadForSlot(
    allocator: std.mem.Allocator,
    slot: bufferization.BufferSlot,
) ![]u8 {
    if (!slot.role.constant) return &.{};
    const producer = slot.producer orelse return error.InvalidArtifact;
    if (!isName(producer.name.name, dialect_mod.AccyDialect.ConstantOp.operation_name)) {
        return error.InvalidArtifact;
    }
    const attr = producer.getAttr("payload") orelse return error.InvalidArtifact;
    if (!std.mem.eql(
        u8,
        attr.abstract.name,
        dialect_mod.AccyDialect.ConstantOp.payload_attr_name,
    )) {
        return error.InvalidArtifact;
    }
    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse return error.InvalidArtifact;
    if (slot.byte_size) |byte_size| {
        const expected = std.math.cast(usize, byte_size) orelse return error.InvalidArtifact;
        if (dialect_attr.payload.len != expected) return error.InvalidArtifact;
    }
    return try allocator.dupe(u8, dialect_attr.payload);
}

fn layoutFingerprint(
    space: memory_space.MemorySpace,
    kind: layout_planning.LayoutKind,
    dims: []const i64,
    element_strides: ?[]const u64,
    minor_to_major: []const usize,
    alignment: u64,
    contiguous: bool,
    static_layout: bool,
) u64 {
    var builder = choir.product.incremental.FingerprintBuilder{};
    builder.updateBytes("accy.artifact.layout");
    builder.updateEnumTag(space);
    builder.updateEnumTag(kind);
    builder.updateI64Slice(dims);
    builder.updateOptionalU64Slice(element_strides);
    builder.updateUsizeSlice(minor_to_major);
    builder.updateU64(alignment);
    builder.updateBool(contiguous);
    builder.updateBool(static_layout);
    return builder.finish();
}

fn selectedTargetProfile(
    target: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    existing: ?gpu_abi.TargetProfile,
) gpu.BackendError!gpu_abi.TargetProfile {
    if (target.artifact_format != format) return error.UnsupportedArtifactFormat;
    if (!target.mathTierSupported()) return error.CapabilityMismatch;
    const profile = existing orelse return target;
    if (profile.backend_kind != target.backend_kind) return error.CapabilityMismatch;
    if (profile.artifact_format != format) return error.UnsupportedArtifactFormat;
    if (!profile.isSupportedByProfile(target)) return error.CapabilityMismatch;
    return profile;
}

fn legalizationForKernel(
    legal_plan: *const backend_legalization.BackendLegalizationAnalysis,
    kernel_id: usize,
) ?backend_legalization.BackendKernelLegalization {
    for (legal_plan.kernels.items) |legal| {
        if (legal.kernel_id == kernel_id) return legal;
    }
    return null;
}

fn workItemById(
    schedule_plan: *const schedule_planning.SchedulePlanAnalysis,
    work_item_id: usize,
) ?*const schedule_planning.ScheduleWorkItem {
    if (work_item_id < schedule_plan.work_items.items.len) {
        const work = &schedule_plan.work_items.items[work_item_id];
        if (work.id == work_item_id) return work;
    }
    for (schedule_plan.work_items.items) |*work| {
        if (work.id == work_item_id) return work;
    }
    return null;
}

fn compilePlanForWork(
    allocator: std.mem.Allocator,
    target: gpu_abi.TargetProfile,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    root_module: *ir.Operation,
    budget: *kernelization_model.Budget.Owner,
    lowered_kernel: ?*const kernelization.LoweredKernel,
    kernel_call_registry: ?*const KernelCallRegistry,
    recognizer_options: ?*const schedule_recognizer.Options,
    captured: ?CapturedKernel,
    compile_failure: ?*target_product.KernelCompileFailure,
    body_policy: gpu_abi.body.CompilationPolicy,
) target_product.KernelCompileError!CompilePlan {
    const format = target.artifact_format;
    if (compile_failure) |report| report.* = .{};
    errdefer if (compile_failure) |report| {
        report.work_item_id = work.id;
    };

    if (outline.kind == .kernel_call) {
        return try compilePlanFromKernelCall(
            allocator,
            format,
            outline,
            work,
            buffer_plan,
            kernel_call_registry,
        );
    }

    if (format == .cuda_ptx or format == .cuda_cubin or format == .vulkan_spirv or
        format == .metal_msl or format == .metal_agx or format == .webgpu_wgsl or
        format.usesHostLoopLaunch())
    {
        if (lowered_kernel) |lowered| {
            if (recognizer_options) |recognizer| {
                budget.refusal = null;
                if (try schedule_recognizer.tryCompileVerifiedPlan(
                    allocator,
                    target,
                    outline,
                    work,
                    buffer_plan,
                    root_module,
                    budget,
                    lowered,
                    recognizer,
                    compile_failure,
                    body_policy,
                )) |recognized_plan| {
                    var compile_plan = recognized_plan;
                    errdefer compile_plan.deinit(allocator);
                    compile_plan.launch = try compileLaunchPlanForWork(outline, work, buffer_plan);
                    return compile_plan;
                }
            }
            budget.refusal = null;
            const compiled = if (captured) |sealed| compilePlanFromCapturedKernel(
                allocator,
                budget,
                target,
                lowered,
                work,
                sealed,
                compile_failure,
                body_policy,
            ) else compilePlanFromLoweredKernel(
                allocator,
                budget,
                target,
                lowered,
                work,
                compile_failure,
                body_policy,
            );
            var compile_plan = try compiled;
            errdefer compile_plan.deinit(allocator);
            compile_plan.launch = try compileLaunchPlanForWork(outline, work, buffer_plan);
            return compile_plan;
        }
        return kernelizationMissError(outline, work, buffer_plan);
    }

    return error.UnsupportedOperation;
}

fn compilePlanFromKernelCall(
    allocator: std.mem.Allocator,
    format: gpu_abi.ArtifactFormat,
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
    kernel_call_registry: ?*const KernelCallRegistry,
) gpu.BackendError!CompilePlan {
    const registry = kernel_call_registry orelse return error.UnsupportedOperation;
    if (work.ops.len != 1 or work.ops[0] != work.root) return error.InvalidArtifact;
    if (!isKernelCallOp(work.root)) return error.InvalidArtifact;

    const target = try kernelCallTarget(work.root);
    const version = try kernelCallVersion(work.root);
    const artifact = registry.find(target, version, format) orelse
        return error.UnsupportedOperation;
    try validateKernelCallArtifact(format, artifact);

    const payload = try duplicateCompilePayload(allocator, artifact.payload);
    errdefer deinitCompilePayload(allocator, payload);

    const explicit_scalars = dialect_mod.AccyDialect.kernelCallRuntimeScalars(work.root) catch {
        return error.InvalidArtifact;
    };
    const runtime_scalar_defaults = try kernelCallRuntimeScalarDefaults(
        allocator,
        artifact,
        explicit_scalars,
    );
    errdefer if (runtime_scalar_defaults.len != 0) allocator.free(runtime_scalar_defaults);

    const static_arguments = allocator.dupe(
        gpu_abi.ScalarArgument,
        artifact.static_arguments,
    ) catch return error.OutOfMemory;
    errdefer if (static_arguments.len != 0) allocator.free(static_arguments);

    const expected_argument_count = try expectedKernelCallArgumentCount(
        outline,
        artifact.element_count_argument,
        artifact.runtime_scalar_argument_count,
        artifact.static_arguments.len,
    );
    if (artifact.argument_count != expected_argument_count) return error.InvalidArtifact;

    var result = CompilePlan{
        .entry_name = artifact.entry_name,
        .argument_count = artifact.argument_count,
        .payload = payload,
        .launch = .{ .kernel_call = artifact.launch },
        .required_dtypes = try requiredDTypesForKernelCallArtifact(
            artifact,
            work,
            outline,
            buffer_plan,
        ),
        .required_features = artifact.required_features,
        .required_subgroup = artifact.required_subgroup,
        .push_constants = artifact.push_constants,
        .shape_family_fingerprint = artifact.shape_family_fingerprint,
        .element_count_argument = artifact.element_count_argument,
        .runtime_scalar_argument_count = artifact.runtime_scalar_argument_count,
        .control_arguments = artifact.control_arguments,
        .runtime_scalar_defaults = runtime_scalar_defaults,
        .static_arguments = static_arguments,
    };
    if (explicit_scalars == null and kernelCallCountScalarIsElementCount(artifact)) {
        try specializeKernelCallCount(allocator, format, artifact, work.element_count, &result);
    }
    return result;
}

pub fn specializeKernelCallCount(
    allocator: std.mem.Allocator,
    format: gpu_abi.ArtifactFormat,
    artifact: KernelCallArtifact,
    element_count: u64,
    plan: *CompilePlan,
) gpu.BackendError!void {
    std.debug.assert(kernelCallCountScalarIsElementCount(artifact));
    std.debug.assert(plan.runtime_scalar_defaults.len == 0);
    const dtype: gpu_abi.DType = if (artifact.control_arguments.len == 0)
        .u32
    else
        try controlCountType(artifact.control_arguments, .{ .scalar = 0 });
    const count = try artifact_abi.countScalar(dtype, element_count);
    if (format.usesHostLoopLaunch()) {
        plan.element_count_argument = .scalar_u32;
        plan.runtime_scalar_argument_count = 0;
        const launch = try resolveKernelCallLaunchForElementCount(artifact.launch, count);
        const geometry = switch (launch) {
            .fixed => |fixed| fixed,
            .derived => return error.InvalidArtifact,
        };
        const shape_count = gpu_abi.launch_shape_argument_count;
        if (plan.static_arguments.len < shape_count) return error.InvalidArtifact;
        const shape_arguments = try gpu_abi.launchShapeArguments(
            allocator,
            element_count,
            geometry,
        );
        defer allocator.free(shape_arguments);
        @memcpy(plan.static_arguments[plan.static_arguments.len - shape_count ..], shape_arguments);
        plan.launch = .{ .kernel_call = launch };
        return;
    }
    plan.runtime_scalar_defaults = allocator.alloc(gpu_abi.ScalarArgument, 1) catch
        return error.OutOfMemory;
    plan.runtime_scalar_defaults[0] = count;
}

fn kernelCallRuntimeScalarDefaults(
    allocator: std.mem.Allocator,
    artifact: KernelCallArtifact,
    explicit_scalars: ?dialect_mod.AccyDialect.KernelCallRuntimeScalars,
) gpu.BackendError![]gpu_abi.ScalarArgument {
    const scalars = explicit_scalars orelse return &.{};
    if (scalars.count != artifact.runtime_scalar_argument_count) return error.InvalidArtifact;
    const defaults = allocator.alloc(
        gpu_abi.ScalarArgument,
        scalars.count,
    ) catch return error.OutOfMemory;
    for (scalars.slice(), 0..) |scalar, index| {
        defaults[index] = backendScalarFromKernelCallScalar(scalar);
    }
    return defaults;
}

fn backendScalarFromKernelCallScalar(
    scalar: dialect_mod.AccyDialect.KernelCallScalar,
) gpu_abi.ScalarArgument {
    return switch (scalar.kind) {
        .i32 => .{ .i32 = @bitCast(@as(u32, @truncate(scalar.bits))) },
        .u32 => .{ .u32 = @truncate(scalar.bits) },
        .i64 => .{ .i64 = @bitCast(scalar.bits) },
        .u64 => .{ .u64 = scalar.bits },
        .f32 => .{ .f32 = @bitCast(@as(u32, @truncate(scalar.bits))) },
        .f64 => .{ .f64 = @bitCast(scalar.bits) },
    };
}

fn kernelCallCountScalarIsElementCount(artifact: KernelCallArtifact) bool {
    if (artifact.runtime_scalar_argument_count != 1) return false;
    if (artifact.element_count_argument != .none) return false;
    const shape_profile = artifact.shape_profile orelse return false;
    if (shape_profile.dimensions.len != 1) return false;
    return shape_profile.dimensions[0].runtime_scalar_argument_index == 0;
}

fn resolveKernelCallLaunchForElementCount(
    launch: KernelCallLaunch,
    count: gpu_abi.ScalarArgument,
) gpu.BackendError!KernelCallLaunch {
    const derived = switch (launch) {
        .fixed => return launch,
        .derived => |derived| derived,
    };
    return .{ .fixed = try derived.geometry(&.{count}) };
}

pub fn validateKernelCallArtifact(
    format: gpu_abi.ArtifactFormat,
    artifact: KernelCallArtifact,
) gpu.BackendError!void {
    try artifact.validateControlABI();
    if (artifact.target.len == 0) return error.InvalidArtifact;
    if (artifact.version == 0) return error.InvalidArtifact;
    if (artifact.format != format) return error.UnsupportedArtifactFormat;
    if (artifact.entry_name.len == 0) return error.InvalidArtifact;
    switch (artifact.payload) {
        .none => return error.InvalidArtifact,
        .bytes => |bytes| if (bytes.len == 0) return error.InvalidArtifact,
        .words_u32 => |words| if (words.len == 0) return error.InvalidArtifact,
        .text => |text| if (text.len == 0) return error.InvalidArtifact,
    }
    const static_argument_count: u32 = std.math.cast(u32, artifact.static_arguments.len) orelse
        return error.InvalidArtifact;
    const scalar_min = std.math.add(
        u32,
        artifact.runtime_scalar_argument_count,
        static_argument_count,
    ) catch return error.InvalidArtifact;
    if (scalar_min > artifact.argument_count) return error.InvalidArtifact;
    if (artifact.shape_profile) |profile| {
        const fingerprint = artifact.shape_family_fingerprint orelse return error.InvalidArtifact;
        if (profile.fingerprint != fingerprint) return error.InvalidArtifact;
        try profile.validate(artifact.runtime_scalar_argument_count);
    }
    switch (artifact.launch) {
        .derived => |derived| try validateKernelCallDerivedLaunch(derived),
        .fixed => {},
    }
}

fn kernelCallTarget(op: *ir.Operation) gpu.BackendError![]const u8 {
    const attr = op.getAttr("target") orelse return error.InvalidArtifact;
    if (!std.mem.eql(
        u8,
        attr.abstract.name,
        dialect_mod.AccyDialect.KernelCallOp.target_attr_name,
    )) {
        return error.InvalidArtifact;
    }
    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse return error.InvalidArtifact;
    if (dialect_attr.payload.len == 0) return error.InvalidArtifact;
    return dialect_attr.payload;
}

fn kernelCallVersion(op: *ir.Operation) gpu.BackendError!u32 {
    const attr = op.getAttrAs(ir.Attribute.IntegerAttr, "version") orelse
        return error.InvalidArtifact;
    const value = attr.getValue();
    if (value < 1 or value > @as(i64, std.math.maxInt(u32))) return error.InvalidArtifact;
    return @intCast(value);
}

fn expectedKernelCallArgumentCount(
    outline: kernelization_model.KernelOutline,
    element_count_argument: ElementCountArgument,
    runtime_scalar_argument_count: u32,
    static_argument_count: usize,
) gpu.BackendError!u32 {
    var count: usize = 1 + outline.inputCount() + static_argument_count;
    count += runtime_scalar_argument_count;
    switch (element_count_argument) {
        .none => {},
        .scalar_u32, .device_buffer_u32 => count += 1,
    }
    if (count > std.math.maxInt(u32)) return error.InvalidArtifact;
    return @intCast(count);
}

fn duplicateCompilePayload(
    allocator: std.mem.Allocator,
    payload: gpu.CompilePayload,
) gpu.BackendError!gpu.CompilePayload {
    return switch (payload) {
        .none => .none,
        .bytes => |bytes| .{ .bytes = allocator.dupe(u8, bytes) catch return error.OutOfMemory },
        .words_u32 => |words| .{
            .words_u32 = allocator.dupe(u32, words) catch return error.OutOfMemory,
        },
        .text => |text| .{ .text = allocator.dupe(u8, text) catch return error.OutOfMemory },
    };
}

fn compileLaunchPlanForWork(
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) gpu.BackendError!CompileLaunchPlan {
    return switch (outline.kind) {
        .dot_general => .{
            .dot_general = try dotGeneralLaunchPlanForWork(outline, work, buffer_plan),
        },
        .reduction => .{ .reduction = try reductionLaunchPlanForWork(outline, work, buffer_plan) },
        .elementwise,
        .shape,
        .kernel_call,
        .row_pipeline,
        .iterate,
        .flash_attention,
        .scan,
        .control_store,
        => .generic,
    };
}

fn dotGeneralLaunchPlanForWork(
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) gpu.BackendError!DotGeneralLaunchPlan {
    const desc = try kernelization.dotGeneralDescriptionForWork(outline, work, buffer_plan);
    return .{
        .input_dtype = desc.input_dtype,
        .output_dtype = desc.output_dtype,
        .m = desc.dims.m,
        .n = desc.dims.n,
        .k = desc.dims.k,
        .batch = desc.dims.batch,
    };
}

fn reductionLaunchPlanForWork(
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) gpu.BackendError!ReductionLaunchPlan {
    const desc = try kernelization.reductionDescriptionForWork(outline, work, buffer_plan);
    return .{
        .kind = launchReductionKind(desc.kind),
        .input_dtype = desc.input_dtype,
        .output_dtype = desc.output_dtype,
        .input_rank = desc.dims.input_rank,
        .axis = desc.dims.axis,
        .input_element_count = desc.dims.input_element_count,
        .output_element_count = desc.dims.output_element_count,
        .reduction_extent = try reductionExtent(desc.dims),
    };
}

fn launchReductionKind(kind: kernelization.ReductionKind) LaunchReductionKind {
    return switch (kind) {
        .sum => .sum,
        .max => .max,
        .min => .min,
        .prod => .prod,
    };
}

fn reductionExtent(dims: kernelization.ReductionStaticDims) gpu.BackendError!u32 {
    return switch (dims.input_rank) {
        1 => dims.input_element_count,
        2 => if (dims.axis == 0) dims.rows else dims.cols,
        3 => dims.cols,
        else => error.InvalidArtifact,
    };
}

fn compilePlanFromLoweredKernel(
    allocator: std.mem.Allocator,
    budget: *kernelization_model.Budget.Owner,
    target: gpu_abi.TargetProfile,
    lowered: *const kernelization.LoweredKernel,
    work: schedule_planning.ScheduleWorkItem,
    compile_failure: ?*target_product.KernelCompileFailure,
    body_policy: gpu_abi.body.CompilationPolicy,
) target_product.KernelCompileError!CompilePlan {
    const format = target.artifact_format;
    const required_features = lowered.program.features;
    const required_subgroup = lowered.program.subgroup;
    const argument_count = try gpu_abi.argumentCount(format, lowered.argument_count);
    const static_arguments = try gpu_abi.staticArguments(
        allocator,
        format,
        work.element_count,
        lowered.launchGeometry(),
    );
    errdefer if (static_arguments.len != 0) allocator.free(static_arguments);
    var emit_options = choir.backends.gpu.emitOptionsForFormat(format, work.element_count);
    emit_options.body_policy = emit_options.body_policy.intersect(body_policy);
    emit_options.wasm_math_section_name = target_product.wasm_math_section_name;
    var emit_failure: choir.backends.gpu.EmitFailure = .{};
    var manifest = choir.backends.gpu.emitEncodedTarget(
        allocator,
        target,
        .{
            .image = lowered.program.record().image,
            .arithmetic = lowered.program.record().arithmetic,
            .working_allocator = budget.bodyAllocator(),
            .limits = ir.Context.Limits.standard,
        },
        .{
            .entry_name = lowered.entry_name,
            .argument_count = argument_count,
            .options = emit_options,
            .failure = if (compile_failure != null) &emit_failure else null,
        },
    ) catch |err| {
        target_product.applyEmitFailure(compile_failure, emit_failure);
        return target_product.applyBudgetFailure(compile_failure, &budget.refusal, err);
    };
    const payload = manifest.payload;
    const body = manifest.compilation;
    const push_constants = manifest.interface.push_constants;
    manifest.payload = .none;
    manifest.deinit(allocator);
    return .{
        .entry_name = lowered.entry_name,
        .argument_count = argument_count,
        .payload = payload,
        .body = body,
        .lowered_kernel = lowered,
        .required_features = required_features,
        .required_subgroup = required_subgroup,
        .push_constants = push_constants,
        .runtime_scalar_argument_count = lowered.runtimeScalarArgumentCount(),
        .static_arguments = static_arguments,
    };
}

fn compilePlanFromCapturedKernel(
    allocator: std.mem.Allocator,
    budget: *kernelization_model.Budget.Owner,
    target: gpu_abi.TargetProfile,
    lowered: *const kernelization.LoweredKernel,
    work: schedule_planning.ScheduleWorkItem,
    captured: CapturedKernel,
    compile_failure: ?*target_product.KernelCompileFailure,
    body_policy: gpu_abi.body.CompilationPolicy,
) target_product.KernelCompileError!CompilePlan {
    const target_record = accy_choir.record.target;
    const item = captured.target;
    if (captured.lowered.work_item_id != work.id or lowered.work_item_id != work.id or
        item.work_dtype != work.dtype or item.element_count != work.element_count)
    {
        return error.InvalidArtifact;
    }
    const abi = item.abi orelse return error.InvalidArtifact;
    var emit_options = choir.backends.gpu.EmitOptions{
        .cpu_vector_width = abi.compile_options.cpu_vector_width,
        .wasm_math_section_name = target_product.wasm_math_section_name,
    };
    emit_options.body_policy = emit_options.body_policy.intersect(body_policy);
    const arguments = try allocator.dupe(gpu_abi.ScalarArgument, abi.static_arguments);
    errdefer allocator.free(arguments);
    var emit_failure: choir.backends.gpu.EmitFailure = .{};
    var manifest = choir.backends.gpu.emitEncodedTarget(
        allocator,
        target,
        .{
            .image = captured.lowered.program.image,
            .arithmetic = captured.lowered.program.arithmetic,
            .working_allocator = budget.bodyAllocator(),
            .limits = ir.Context.Limits.standard,
        },
        .{
            .entry_name = lowered.entry_name,
            .argument_count = abi.argument_count,
            .options = emit_options,
            .failure = if (compile_failure != null) &emit_failure else null,
        },
    ) catch |err| {
        target_product.applyEmitFailure(compile_failure, emit_failure);
        return target_product.applyBudgetFailure(compile_failure, &budget.refusal, err);
    };
    const payload = manifest.payload;
    const body = manifest.compilation;
    const push_constants = manifest.interface.push_constants;
    manifest.payload = .none;
    manifest.deinit(allocator);
    return .{
        .entry_name = lowered.entry_name,
        .argument_count = abi.argument_count,
        .payload = payload,
        .body = body,
        .lowered_kernel = lowered,
        .required_dtypes = target_record.requiredDTypes(item, captured.lowered),
        .required_features = captured.lowered.features,
        .required_subgroup = captured.lowered.subgroup,
        .push_constants = push_constants,
        .runtime_scalar_argument_count = target_record.runtimeScalarArgumentCount(captured.lowered),
        .static_arguments = arguments,
    };
}

pub fn createBackendArtifactPlanFromPreparedModule(
    allocator: std.mem.Allocator,
    profile: gpu_abi.TargetProfile,
    prepared: *const preparation.pipeline.BackendPreparedModule,
    options: ArtifactPlanOptions,
    workspace: []u8,
    comptime configuration: choir.product.operation.Configuration,
) !BackendArtifactPlan {
    const input = try @import("input.zig").InputJob.create(workspace, prepared, configuration);
    defer input.destroy();
    return createFromPlans(allocator, profile, input.plans(), options);
}

fn createKernelArtifactFromCompilePlan(
    allocator: std.mem.Allocator,
    target: gpu_abi.TargetProfile,
    compile_plan: *const CompilePlan,
    diagnostic_id: []const u8,
    required_dtypes: gpu_abi.DTypeSet,
    required_features: gpu_abi.Features,
    required_subgroup: gpu_abi.SubgroupRequirements,
) gpu.BackendError!gpu.KernelArtifact {
    try target.validateCompileRequirements(
        target.artifact_format,
        required_dtypes,
        required_features,
        required_subgroup,
    );
    const manifest = gpu_abi.ArtifactManifest{
        .backend = target.backend_kind,
        .format = target.artifact_format,
        .entry_name = compile_plan.entry_name,
        .diagnostic_id = diagnostic_id,
        .argument_count = compile_plan.argument_count,
        .scalar_argument_count = try compile_plan.scalarArgumentCount(),
        .required_dtypes = required_dtypes,
        .interface = .{
            .features = required_features,
            .subgroup = required_subgroup,
            .push_constants = compile_plan.push_constants,
        },
        .payload = compile_plan.payload,
        .compilation = compile_plan.body,
        .emission = if (compile_plan.body) |body| body.emission else null,
    };
    return try gpu.KernelArtifact.fromManifest(allocator, manifest);
}

fn copyKernelArtifact(
    allocator: std.mem.Allocator,
    source: gpu.KernelArtifact,
) gpu.BackendError!gpu.KernelArtifact {
    var artifact = gpu.KernelArtifact.init(allocator, .{
        .backend = source.backend,
        .format = source.format,
        .entry_name = source.entry_name,
        .argument_count = source.argument_count,
        .scalar_argument_count = source.scalar_argument_count,
        .diagnostic_id = source.diagnostic_id,
        .interface = source.interface,
    }) catch return error.OutOfMemory;
    errdefer artifact.deinit();

    switch (source.payload) {
        .none => {},
        .bytes => |bytes| try artifact.setOwnedBytes(bytes),
        .words_u32 => |words| try artifact.setOwnedWords(words),
        .text => |text| try artifact.setOwnedText(text),
        .external => return error.InvalidArtifact,
    }

    return artifact;
}

fn kernelizationMissError(
    outline: kernelization_model.KernelOutline,
    work: schedule_planning.ScheduleWorkItem,
    buffer_plan: *const bufferization.BufferPlanAnalysis,
) gpu.BackendError {
    return switch (outline.kind) {
        .elementwise,
        .shape,
        .kernel_call,
        .row_pipeline,
        .iterate,
        .flash_attention,
        .scan,
        .control_store,
        => if (work.dtype == .f32)
            error.UnsupportedOperation
        else
            error.CapabilityMismatch,
        .dot_general => {
            const dot = kernelization.dotGeneralDescriptionForWork(
                outline,
                work,
                buffer_plan,
            ) catch |err| return err;
            if (dot.input_dtype != .f32 or dot.output_dtype != .f32) {
                return error.CapabilityMismatch;
            }
            return error.UnsupportedOperation;
        },
        .reduction => {
            const desc = kernelization.reductionDescriptionForWork(
                outline,
                work,
                buffer_plan,
            ) catch |err| return err;
            if (desc.input_dtype != .f32 or desc.output_dtype != .f32) {
                return error.CapabilityMismatch;
            }
            return error.UnsupportedOperation;
        },
    };
}

fn elementCountArgumentForWork(
    format: gpu_abi.ArtifactFormat,
    work: schedule_planning.ScheduleWorkItem,
    compile_plan: CompilePlan,
) gpu.BackendError!ElementCountArgument {
    if (compile_plan.element_count_argument) |argument| return argument;
    if (work.kind == .control_store) return .none;
    if (compile_plan.lowered_kernel != null) {
        return switch (compile_plan.launch) {
            .dot_general => .none,
            else => .device_buffer_u32,
        };
    }
    _ = format;
    return error.UnsupportedOperation;
}

fn elementCountArgumentValueForWork(
    work: schedule_planning.ScheduleWorkItem,
    compile_plan: CompilePlan,
) u64 {
    _ = compile_plan;
    return work.element_count;
}
