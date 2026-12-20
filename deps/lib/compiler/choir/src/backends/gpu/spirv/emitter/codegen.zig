const std = @import("std");
const builtin = @import("builtin");
const abi = @import("gpu_abi");
const choir = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
    pub const passes = @import("passes");
};

const ir = choir.ir;
const PassCause = choir.passes.PassCause;
const dialects = choir.dialects;
const spirv_target = @import("../root.zig");
const calls = @import("../../calls.zig");
const control = @import("../../control.zig");
const gpu_target = @import("dialects").gpu;
const binary = @import("module.zig");
const catalog = @import("catalog.zig");
const dialect_writer = @import("dialect.zig");
const gpu = @import("gpu.zig");
const memory = @import("memory.zig");
const scalar = @import("scalar.zig");
const spec = @import("spec.zig");
const stage_emit = @import("stage.zig");
const validation = @import("validation.zig");
const spirv_ops = @import("ops.zig");

const GpuDialect = gpu_target.GpuDialect;
const Stage = gpu_target.Stage;
const ArithDialect = dialects.arith.ArithDialect;
const arith = dialects.arith;
const MemrefDialect = dialects.memref.MemrefDialect;
const FuncDialect = dialects.func.FuncDialect;
const ScfDialect = dialects.scf.ScfDialect;
const SpirvDialect = spirv_target.SpirvDialect;
const BuiltinDialect = dialects.builtin.BuiltinDialect;
pub const SpirvOp = spirv_ops.SpirvOp;
const GLSLstd450 = scalar.GLSLstd450;
const ScalarKind = scalar.Kind;
const SpvAddressingModel = spec.AddressingModel;
const SpvCapability = spec.Capability;
const SpvDecoration = spec.Decoration;
const SpvExecutionMode = spec.ExecutionMode;
const SpvExecutionModel = spec.ExecutionModel;
const SpvMemoryModel = spec.MemoryModel;
const SpvStorageClass = spec.StorageClass;
const ModuleBuilder = binary.Builder;
const Section = binary.Section;
const SpirvHeader = binary.Header;
const SpirvVersion = binary.Version;

pub const SpirvCodegenError = error{
    CapabilityMismatch,
    OutOfMemory,
    InvalidModule,
    MissingFunctionName,
    MissingKernelAttribute,
    UnsupportedFunctionSignature,
    UnsupportedOperation,
    UnsupportedType,
    UnsupportedMask,
    UnsupportedAddressSpace,
    UnsupportedControlFlow,
    MissingValue,
    MissingAttribute,
    InvalidMemrefType,
    WorkgroupShapeMixed,
} || @import("../../root.zig").requirements.Error || gpu_target.stage.MemoryError || gpu_target.kernel.ShapeError || calls.SignatureError || calls.DepthError;

pub const FloatWidths = abi.FloatControlWidths;

pub const FloatControls = struct {
    denorm_preserve: FloatWidths = .{},
    signed_zero_inf_nan_preserve: FloatWidths = .{},
    rounding_rte: FloatWidths = .{},

    pub const ieee: FloatControls = .{
        .denorm_preserve = .{ .f16 = true, .f32 = true, .f64 = true },
        .signed_zero_inf_nan_preserve = .{ .f16 = true, .f32 = true, .f64 = true },
        .rounding_rte = .{ .f16 = true, .f32 = true, .f64 = true },
    };

    pub fn forPolicy(policy: ir.interfaces.effects.ArithmeticPolicy) FloatControls {
        var controls = ieee;
        if (policy.subnormals == .flush_permitted) controls.denorm_preserve = .{};
        return controls;
    }
};

const VectorKey = struct {
    elem: ScalarKind,
    len: u32,
};

const PointerKey = struct {
    storage_class: u32,
    base_type: u32,
};

const RuntimeArrayKey = struct {
    elem_type: u32,
    stride: u32,
};

const ArrayKey = struct {
    elem_type: u32,
    length: u32,
};

const ConstKey = struct {
    type_id: u32,
    word0: u32,
    word1: u32,
    word_count: u32,
};

const ScalarArgument = struct {
    arg: *ir.Value,
    elem_type: u32,
    ptr_elem_type: u32,
    member_index: u32,
    byte_offset: u32,
};

const MemrefBinding = memory.Binding;
const KernelKind = enum { shaped, unshaped };

pub const SpirvCodegen = struct {
    allocator: std.mem.Allocator,
    builder: ModuleBuilder,
    value_ids: std.AutoHashMapUnmanaged(*ir.Value, u32),
    memref_bindings: std.AutoHashMapUnmanaged(*ir.Value, MemrefBinding),
    scalar_types: std.AutoHashMapUnmanaged(ScalarKind, u32),
    vector_types: std.AutoHashMapUnmanaged(VectorKey, u32),
    pointer_types: std.AutoHashMapUnmanaged(PointerKey, u32),
    array_types: std.AutoHashMapUnmanaged(ArrayKey, u32),
    runtime_array_types: std.AutoHashMapUnmanaged(RuntimeArrayKey, u32),
    struct_types: std.AutoHashMapUnmanaged(u32, u32),
    pair_struct_types: std.AutoHashMapUnmanaged(u32, u32),
    constants: std.AutoHashMapUnmanaged(ConstKey, u32),
    builtin_vars: std.AutoHashMapUnmanaged(gpu.BuiltinKind, u32),
    interface_vars: std.ArrayListUnmanaged(u32),
    interface_set: std.AutoHashMapUnmanaged(u32, void),
    capability_set: std.AutoHashMapUnmanaged(u32, void),
    extension_set: std.StringHashMapUnmanaged(void),
    void_function_type: ?u32,
    workgroup_size_constant: ?u32,
    kernel_kind: ?KernelKind = null,
    kernel_shape: ?gpu_target.kernel.Shape = null,
    binding_counter: u32,
    current_block: ?u32,
    limits: abi.Limits = .{},
    float_controls: ?FloatControls = null,
    effective_float_controls: FloatControls = .{},
    refusal: ?*abi.Refusal = null,
    cause: ?*?PassCause = null,
    entry_name: ?[]const u8 = null,
    entry_push_constants: ?abi.PushConstants = null,
    stage_interface: ?stage_emit.Interface = null,
    sampled_image_type: ?u32 = null,
    texture_vars: std.AutoHashMapUnmanaged(stage_emit.ResourceKey, u32) = .{},
    push_extent: u32 = 0,
    push_var: ?u32 = null,
    uniform_blocks: std.AutoHashMapUnmanaged(stage_emit.ResourceKey, stage_emit.UniformBlock) = .{},
    call_ids: std.StringHashMapUnmanaged(u32) = .{},

    pub fn init(allocator: std.mem.Allocator) SpirvCodegen {
        return .{
            .allocator = allocator,
            .builder = ModuleBuilder.init(allocator),
            .value_ids = .{},
            .memref_bindings = .{},
            .scalar_types = .{},
            .vector_types = .{},
            .pointer_types = .{},
            .array_types = .{},
            .runtime_array_types = .{},
            .struct_types = .{},
            .pair_struct_types = .{},
            .constants = .{},
            .builtin_vars = .{},
            .interface_vars = .empty,
            .interface_set = .{},
            .capability_set = .{},
            .extension_set = .{},
            .void_function_type = null,
            .workgroup_size_constant = null,
            .binding_counter = 0,
            .current_block = null,
        };
    }

    pub fn deinit(self: *SpirvCodegen) void {
        self.builder.deinit();
        self.value_ids.deinit(self.allocator);
        self.memref_bindings.deinit(self.allocator);
        self.scalar_types.deinit(self.allocator);
        self.vector_types.deinit(self.allocator);
        self.pointer_types.deinit(self.allocator);
        self.array_types.deinit(self.allocator);
        self.runtime_array_types.deinit(self.allocator);
        self.struct_types.deinit(self.allocator);
        self.pair_struct_types.deinit(self.allocator);
        self.constants.deinit(self.allocator);
        self.builtin_vars.deinit(self.allocator);
        self.interface_vars.deinit(self.allocator);
        self.interface_set.deinit(self.allocator);
        self.capability_set.deinit(self.allocator);
        self.extension_set.deinit(self.allocator);
        self.texture_vars.deinit(self.allocator);
        self.uniform_blocks.deinit(self.allocator);
        self.call_ids.deinit(self.allocator);
    }

    pub fn getWorkgroupSizeConstant(self: *SpirvCodegen) SpirvCodegenError!u32 {
        std.debug.assert(self.kernel_kind == .unshaped);
        if (self.workgroup_size_constant) |id| return id;

        const shape = gpu_target.kernel.unit_shape;
        const u32_type = try self.getScalarType(.u32);
        const vec_type = try self.getVectorType(.u32, 3);
        var member_ids: [3]u32 = undefined;
        for (&member_ids, shape, 0..) |*member_id, extent, spec_index| {
            member_id.* = self.builder.newId();
            try self.builder.emit(&self.builder.types, SpirvOp.SpecConstant, &.{
                u32_type,
                member_id.*,
                extent,
            });
            try self.builder.emit(&self.builder.annotations, SpirvOp.Decorate, &.{
                member_id.*,
                SpvDecoration.SpecId,
                @intCast(spec_index),
            });
        }
        const composite_id = self.builder.newId();
        try self.builder.emit(&self.builder.types, SpirvOp.SpecConstantComposite, &.{
            vec_type,
            composite_id,
            member_ids[0],
            member_ids[1],
            member_ids[2],
        });
        try self.builder.emit(&self.builder.annotations, SpirvOp.Decorate, &.{
            composite_id,
            SpvDecoration.BuiltIn,
            gpu.SpvBuiltIn.WorkgroupSize,
        });

        self.workgroup_size_constant = composite_id;
        return composite_id;
    }

    pub fn requireCapability(self: *SpirvCodegen, capability: u32) !void {
        const entry = try self.capability_set.getOrPut(self.allocator, capability);
        if (entry.found_existing) return;
        try self.builder.emitCapability(capability);
    }

    pub fn requireExtension(self: *SpirvCodegen, extension: []const u8) !void {
        const entry = try self.extension_set.getOrPut(self.allocator, extension);
        if (entry.found_existing) return;
        try self.builder.emitExtension(extension);
    }

    pub fn emitFloatExecutionModes(self: *SpirvCodegen, func_id: u32) SpirvCodegenError!void {
        const widths = [_]u32{ 16, 32, 64 };
        const denorm = self.effective_float_controls.denorm_preserve;
        const signed = self.effective_float_controls.signed_zero_inf_nan_preserve;
        const rounding = self.effective_float_controls.rounding_rte;
        const denorm_flags = [_]bool{ denorm.f16, denorm.f32, denorm.f64 };
        const signed_flags = [_]bool{ signed.f16, signed.f32, signed.f64 };
        const rounding_flags = [_]bool{ rounding.f16, rounding.f32, rounding.f64 };
        for (widths, 0..) |width, index| {
            if (!denorm_flags[index] and !signed_flags[index] and !rounding_flags[index]) continue;
            self.builder.requireVersion(SpirvVersion.v13);
            try self.requireExtension("SPV_KHR_float_controls");
            if (denorm_flags[index]) {
                try self.requireCapability(SpvCapability.DenormPreserve);
                try self.builder.emitFloatExecutionMode(func_id, SpvExecutionMode.DenormPreserve, width);
            }
            if (signed_flags[index]) {
                try self.requireCapability(SpvCapability.SignedZeroInfNanPreserve);
                try self.builder.emitFloatExecutionMode(func_id, SpvExecutionMode.SignedZeroInfNanPreserve, width);
            }
            if (rounding_flags[index]) {
                try self.requireCapability(SpvCapability.RoundingModeRTE);
                try self.builder.emitFloatExecutionMode(func_id, SpvExecutionMode.RoundingModeRTE, width);
            }
        }
    }

    pub fn emitModuleWords(self: *SpirvCodegen, module: *ir.Operation) SpirvCodegenError![]u32 {
        return self.emitModuleWordsRecording(self.allocator, module, null);
    }

    fn recordCause(self: *SpirvCodegen, op: ?*ir.Operation, err: anyerror, message: []const u8) void {
        const slot = self.cause orelse return;
        if (slot.* == null) {
            slot.* = PassCause.of(.{
                .err = err,
                .operation = op,
                .message = message,
            });
        }
    }

    pub fn emitModuleWordsRecording(self: *SpirvCodegen, result_allocator: std.mem.Allocator, module: *ir.Operation, cause: ?*?@import("passes").PassCause) SpirvCodegenError![]u32 {
        if (cause) |slot| slot.* = null;
        const previous_cause = self.cause;
        self.cause = cause;
        defer self.cause = previous_cause;
        const native_module = std.mem.eql(u8, module.name.name, SpirvDialect.ModuleOp.operation_name);
        var plan_refused: []const u8 = "";
        var plan: ?calls.Plan = if (native_module) null else calls.Plan.init(self.allocator, module, &plan_refused) catch |err| {
            if (plan_refused.len > 0) {
                var buf: [160]u8 = undefined;
                const msg = std.fmt.bufPrint(&buf, "{s}: helper {s}", .{ @errorName(err), plan_refused }) catch @errorName(err);
                self.recordCause(module, err, msg);
            } else {
                self.recordCause(module, err, @errorName(err));
            }
            return err;
        };
        defer if (plan) |*held| held.deinit();
        const scope: ?*const calls.Plan = if (plan) |*held| held else null;
        self.entry_push_constants = null;
        if (!native_module) {
            try validation.validateModuleRecording(module, cause);
            try stage_emit.scanBlocks(self, module);
        }
        self.effective_float_controls = self.float_controls orelse FloatControls.forPolicy(module.getContext().arithmetic_policy);
        const widths = try @import("../../root.zig").numerics.operationRequirements(self.allocator, module, scope);
        inline for (.{ "denorm_preserve", "signed_zero_inf_nan_preserve", "rounding_rte" }) |field| {
            @field(self.effective_float_controls, field).f16 = @field(self.effective_float_controls, field).f16 and @field(widths, field).f16;
            @field(self.effective_float_controls, field).f32 = @field(self.effective_float_controls, field).f32 and @field(widths, field).f32;
            @field(self.effective_float_controls, field).f64 = @field(self.effective_float_controls, field).f64 and @field(widths, field).f64;
        }
        try @import("../../root.zig").numerics.requireModule(self.allocator, .spirv, module, .{
            .denorm_preserve = self.effective_float_controls.denorm_preserve,
            .signed_zero_inf_nan_preserve = self.effective_float_controls.signed_zero_inf_nan_preserve,
            .rounding_rte = self.effective_float_controls.rounding_rte,
        }, self.refusal, scope);
        try @import("../../root.zig").requirements.enterRecording(module, .spirv_codegen_words, cause);
        if (native_module) {
            return dialect_writer.emitModuleWordsRecording(self, result_allocator, module, cause);
        }
        self.call_ids.clearRetainingCapacity();

        try self.requireCapability(SpvCapability.Shader);
        try self.builder.emitMemoryModel(SpvAddressingModel.Logical, SpvMemoryModel.GLSL450);

        const region = module.getRegion(0) orelse return error.InvalidModule;
        const block = region.getEntryBlock() orelse return error.InvalidModule;

        for (plan.?.helpers.items) |helper| try self.emitHelperFunction(helper);

        var op_iter = block.operations.head;
        while (op_iter) |op_ptr| {
            const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
            if (validation.isFunctionOp(op)) {
                if (op.getAttr("kernel") != null) {
                    try self.emitKernelFunction(op);
                } else if (gpu_target.stage.stageOf(op)) |stage| {
                    try self.emitStageFunction(op, stage);
                }
            } else {
                self.recordCause(op, error.UnsupportedOperation, "unsupported top-level operation in SPIR-V module");
                return error.UnsupportedOperation;
            }
            op_iter = op.next_op;
        }

        return self.builder.toWords(result_allocator);
    }

    pub fn emitModuleBytes(self: *SpirvCodegen, module: *ir.Operation) SpirvCodegenError![]u8 {
        const words = try self.emitModuleWords(module);
        defer self.allocator.free(words);

        const byte_len = words.len * @sizeOf(u32);
        const bytes = try self.allocator.alloc(u8, byte_len);
        var offset: usize = 0;
        for (words) |word| {
            std.mem.writeInt(u32, bytes[offset..][0..4], word, .little);
            offset += 4;
        }
        return bytes;
    }

    pub fn emitLabel(self: *SpirvCodegen, label_id: u32) SpirvCodegenError!void {
        try self.builder.emit(&self.builder.functions, SpirvOp.Label, &.{label_id});
        self.current_block = label_id;
    }

    fn emitKernelFunction(self: *SpirvCodegen, func_op: *ir.Operation) SpirvCodegenError!void {
        const name = dialect_writer.functionName(func_op) orelse return error.MissingFunctionName;

        self.value_ids.clearRetainingCapacity();
        self.memref_bindings.clearRetainingCapacity();
        self.interface_vars.clearRetainingCapacity();
        self.interface_set.clearRetainingCapacity();
        self.binding_counter = 0;

        const region = func_op.getRegion(0) orelse return error.InvalidModule;
        const entry = region.getEntryBlock() orelse return error.InvalidModule;
        const shape = try self.claimWorkgroupShape(func_op);
        std.debug.assert(self.kernel_shape == null);
        self.kernel_shape = if (self.kernel_kind == .shaped) shape else null;
        defer self.kernel_shape = null;

        var scalar_args = std.ArrayListUnmanaged(ScalarArgument).empty;
        defer scalar_args.deinit(self.allocator);
        var push_constants: abi.PushConstants = .{};

        for (entry.arguments.items) |arg| {
            if (memory.parseType(arg.type)) |memref| {
                const binding = self.binding_counter;
                self.binding_counter += 1;

                if (memref.addr_space == .shared) return error.UnsupportedAddressSpace;
                const storage_class = memory.storageClassForAddressSpace(memref.addr_space) orelse return error.UnsupportedAddressSpace;
                const elem_kind = scalar.kindFromName(memref.element_type_name) orelse return error.UnsupportedType;

                try self.requireBufferStorageCapability(memory.storageElementKind(elem_kind), storage_class);
                const elem_type_id = try self.getScalarType(elem_kind);
                const storage_elem_kind = memory.storageElementKind(elem_kind);
                const storage_elem_type_id = try self.getScalarType(storage_elem_kind);
                const layout = try memory.getBufferLayout(self, storage_elem_type_id, storage_elem_kind, storage_class);

                const var_id = self.builder.newId();
                try self.builder.emit(&self.builder.globals, SpirvOp.Variable, &.{
                    layout.ptr_struct_type,
                    var_id,
                    storage_class,
                });

                try memory.decorateBufferVariable(self, var_id, @intCast(binding), storage_class, memref.addr_space);
                try self.bindValue(arg, var_id);
                try self.memref_bindings.put(self.allocator, arg, .{
                    .storage_class = storage_class,
                    .elem_kind = elem_kind,
                    .elem_type = elem_type_id,
                    .storage_elem_kind = storage_elem_kind,
                    .storage_elem_type = storage_elem_type_id,
                    .ptr_elem_type = layout.ptr_elem_type,
                    .layout = .buffer,
                    .writable = memref.addr_space != .constant,
                });
                continue;
            }

            const scalar_kind = scalar.kindFromType(arg.type) orelse return error.UnsupportedType;
            const elem_type_id = try self.getScalarType(scalar_kind);
            const byte_size: u32 = @intCast(scalar.elementByteSize(scalar_kind) orelse return error.UnsupportedType);
            const byte_offset = push_constants.append(byte_size, self.limits) catch
                return error.UnsupportedFunctionSignature;
            const ptr_elem_type = try self.getPointerType(SpvStorageClass.PushConstant, elem_type_id);
            try scalar_args.append(self.allocator, .{
                .arg = arg,
                .elem_type = elem_type_id,
                .ptr_elem_type = ptr_elem_type,
                .member_index = @intCast(scalar_args.items.len),
                .byte_offset = byte_offset,
            });
        }

        if (self.entry_name) |entry_name| {
            if (std.mem.eql(u8, name, entry_name)) self.entry_push_constants = push_constants;
        }

        var push_var: u32 = 0;
        if (scalar_args.items.len > 0) {
            var struct_operands = std.ArrayListUnmanaged(u32).empty;
            defer struct_operands.deinit(self.allocator);
            const struct_id = self.builder.newId();
            try struct_operands.append(self.allocator, struct_id);
            for (scalar_args.items) |scalar_arg| {
                try struct_operands.append(self.allocator, scalar_arg.elem_type);
            }
            try self.builder.emit(&self.builder.types, SpirvOp.TypeStruct, struct_operands.items);
            try self.builder.emit(&self.builder.annotations, SpirvOp.Decorate, &.{
                struct_id,
                SpvDecoration.Block,
            });
            for (scalar_args.items) |scalar_arg| {
                try self.builder.emit(&self.builder.annotations, SpirvOp.MemberDecorate, &.{
                    struct_id,
                    scalar_arg.member_index,
                    SpvDecoration.Offset,
                    scalar_arg.byte_offset,
                });
            }
            const ptr_struct = try self.getPointerType(SpvStorageClass.PushConstant, struct_id);
            push_var = self.builder.newId();
            try self.builder.emit(&self.builder.globals, SpirvOp.Variable, &.{
                ptr_struct,
                push_var,
                SpvStorageClass.PushConstant,
            });
        }

        const void_type = try self.getScalarType(.void);
        const func_type = try self.getVoidFunctionType(void_type);
        const func_id = self.builder.newId();

        try self.builder.emit(&self.builder.functions, SpirvOp.Function, &.{
            void_type,
            func_id,
            0,
            func_type,
        });

        const label_id = self.builder.newId();
        try self.emitLabel(label_id);
        try self.declareFunctionAllocas(entry);

        if (scalar_args.items.len > 0) {
            const index_type = try self.getScalarType(.u32);
            for (scalar_args.items) |scalar_arg| {
                const member_index = try self.getIntConstant(index_type, .u32, scalar_arg.member_index);
                const access_id = self.builder.newId();
                try self.builder.emit(&self.builder.functions, SpirvOp.AccessChain, &.{
                    scalar_arg.ptr_elem_type,
                    access_id,
                    push_var,
                    member_index,
                });

                const load_id = self.builder.newId();
                try self.builder.emit(&self.builder.functions, SpirvOp.Load, &.{
                    scalar_arg.elem_type,
                    load_id,
                    access_id,
                });
                try self.bindValue(scalar_arg.arg, load_id);
            }
        }

        var op_iter = entry.operations.head;
        while (op_iter) |op_ptr| {
            const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
            try self.emitOperation(op);
            op_iter = op.next_op;
        }

        try self.builder.emit(&self.builder.functions, SpirvOp.FunctionEnd, &.{});
        self.current_block = null;

        try self.builder.emitEntryPoint(
            SpvExecutionModel.GLCompute,
            func_id,
            name,
            self.interface_vars.items,
        );

        try self.builder.emitExecutionModeLocalSize(func_id, shape[0], shape[1], shape[2]);
        try self.emitFloatExecutionModes(func_id);
        if (self.kernel_kind == .unshaped) _ = try self.getWorkgroupSizeConstant();
    }

    fn claimWorkgroupShape(self: *SpirvCodegen, func_op: *const ir.Operation) SpirvCodegenError!gpu_target.kernel.Shape {
        const declared = try gpu_target.kernel.shapeOf(func_op);
        const kind: KernelKind = if (declared != null) .shaped else .unshaped;
        if (self.kernel_kind) |module_kind| {
            if (module_kind != kind) return error.WorkgroupShapeMixed;
        } else {
            std.debug.assert(self.workgroup_size_constant == null);
            self.kernel_kind = kind;
        }
        return declared orelse gpu_target.kernel.unit_shape;
    }

    fn emitStageFunction(
        self: *SpirvCodegen,
        func_op: *ir.Operation,
        stage: Stage,
    ) SpirvCodegenError!void {
        const name = dialect_writer.functionName(func_op) orelse return error.MissingFunctionName;
        const region = func_op.getRegion(0) orelse return error.InvalidModule;
        const entry = region.getEntryBlock() orelse return error.InvalidModule;
        if (entry.arguments.items.len != 0) return error.UnsupportedFunctionSignature;

        self.value_ids.clearRetainingCapacity();
        self.interface_vars.clearRetainingCapacity();
        self.interface_set.clearRetainingCapacity();
        self.stage_interface = .{ .stage = stage };
        defer self.stage_interface = null;

        const void_type = try self.getScalarType(.void);
        const func_type = try self.getVoidFunctionType(void_type);
        const func_id = self.builder.newId();
        try self.builder.emit(&self.builder.functions, SpirvOp.Function, &.{
            void_type,
            func_id,
            0,
            func_type,
        });
        try self.emitLabel(self.builder.newId());
        self.memref_bindings.clearRetainingCapacity();
        try self.declareFunctionAllocas(entry);

        var op_iter = entry.operations.head;
        while (op_iter) |op_ptr| {
            const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
            try self.emitOperation(op);
            op_iter = op.next_op;
        }

        try self.builder.emit(&self.builder.functions, SpirvOp.FunctionEnd, &.{});
        self.current_block = null;

        try self.builder.emitEntryPoint(
            stage_emit.executionModel(stage),
            func_id,
            name,
            self.interface_vars.items,
        );
        if (stage == .fragment) {
            try self.builder.emitExecutionMode(func_id, SpvExecutionMode.OriginUpperLeft);
        }
        try self.emitFloatExecutionModes(func_id);
    }

    fn emitOperation(self: *SpirvCodegen, op: *ir.Operation) SpirvCodegenError!void {
        catalog.emit(SpirvCodegenError, catalog_methods, self, op) catch |err| {
            self.recordCause(op, err, @errorName(err));
            return err;
        };
    }

    fn emitHelperFunction(self: *SpirvCodegen, func_op: *ir.Operation) SpirvCodegenError!void {
        try validation.validateHelperOpRecording(func_op, self.cause);
        const func = FuncDialect.FuncOp{ .op = func_op };
        const name = func.getName() orelse return error.MissingFunctionName;
        const results = func.getResultTypes();
        if (results.len > 1) return error.UnsupportedFunctionSignature;
        const return_type = if (results.len == 0)
            try self.getScalarType(.void)
        else
            try self.getScalarType(scalar.kindFromType(results[0]) orelse return error.UnsupportedType);
        var param_types = std.ArrayListUnmanaged(u32).empty;
        defer param_types.deinit(self.allocator);
        for (func.getArguments()) |arg| {
            const param_type = if (memory.parseType(arg.type) != null)
                (try memory.functionParameter(self, arg.type)).pointer_type
            else
                try self.getScalarType(scalar.kindFromType(arg.type) orelse return error.UnsupportedFunctionSignature);
            try param_types.append(self.allocator, param_type);
        }
        const func_type = try dialect_writer.emitFunctionType(self, return_type, param_types.items);
        const func_id = self.builder.newId();
        try self.call_ids.put(self.allocator, name, func_id);
        self.value_ids.clearRetainingCapacity();
        self.memref_bindings.clearRetainingCapacity();
        try self.builder.emit(&self.builder.functions, SpirvOp.Function, &.{ return_type, func_id, 0, func_type });
        for (func.getArguments(), param_types.items) |arg, param_type| {
            const param_id = self.builder.newId();
            try self.builder.emit(&self.builder.functions, SpirvOp.FunctionParameter, &.{ param_type, param_id });
            try self.bindValue(arg, param_id);
            if (memory.parseType(arg.type) != null) {
                const parameter = try memory.functionParameter(self, arg.type);
                try self.memref_bindings.put(self.allocator, arg, parameter.binding);
            }
        }
        try self.emitLabel(self.builder.newId());
        const entry = func.getEntryBlock();
        try self.declareFunctionAllocas(entry);
        var ops = entry.getOperations();
        while (ops.next()) |op| try self.emitOperation(op);
        try self.builder.emit(&self.builder.functions, SpirvOp.FunctionEnd, &.{});
        self.current_block = null;
    }

    fn emitCall(self: *SpirvCodegen, op: *ir.Operation) SpirvCodegenError!void {
        const call = FuncDialect.CallOp{ .op = op };
        const name = call.getCallee() orelse return error.MissingAttribute;
        const callee_id = self.call_ids.get(name) orelse return error.UnsupportedOperation;
        if (call.getNumResults() > 1) return error.UnsupportedFunctionSignature;
        const return_type = if (call.getNumResults() == 0)
            try self.getScalarType(.void)
        else
            try self.getScalarType(scalar.kindFromType(call.getResult(0).?.type) orelse return error.UnsupportedType);
        const result_id = self.builder.newId();
        var operands = std.ArrayListUnmanaged(u32).empty;
        defer operands.deinit(self.allocator);
        try operands.appendSlice(self.allocator, &.{ return_type, result_id, callee_id });
        for (call.getOperands()) |arg| try operands.append(self.allocator, try self.getValue(arg));
        try self.builder.emit(&self.builder.functions, SpirvOp.FunctionCall, operands.items);
        if (call.getResult(0)) |result| try self.bindValue(result, result_id);
    }

    fn declareFunctionAllocas(self: *SpirvCodegen, block: *ir.Block) SpirvCodegenError!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            if (std.mem.eql(u8, op.name.name, MemrefDialect.AllocaOp.operation_name)) {
                try memory.declareAlloca(self, op);
            }
            for (0..op.getNumRegions()) |index| {
                const region = op.getRegion(index) orelse continue;
                var blocks = region.getBlocks();
                while (blocks.next()) |nested| try self.declareFunctionAllocas(nested);
            }
        }
    }

    fn emitReturn(self: *SpirvCodegen, op: *ir.Operation) SpirvCodegenError!void {
        if (op.operands.items.len == 0) {
            try self.builder.emit(&self.builder.functions, SpirvOp.Return, &.{});
            return;
        }
        if (op.operands.items.len == 1) {
            const value_id = try self.getValue(op.operands.items[0].value);
            try self.builder.emit(&self.builder.functions, SpirvOp.ReturnValue, &.{value_id});
            return;
        }
        return error.UnsupportedFunctionSignature;
    }

    fn emitBody(self: *SpirvCodegen, body: *control.Body) SpirvCodegenError!void {
        while (body.next()) |op| try self.emitOperation(op);
    }

    fn collectValues(self: *SpirvCodegen, values: []const *ir.Value, ids: *std.ArrayListUnmanaged(u32)) SpirvCodegenError!void {
        ids.clearRetainingCapacity();
        for (values) |value| try ids.append(self.allocator, try self.getValue(value));
    }

    fn emitArm(self: *SpirvCodegen, arm: *control.Arm, yields: *std.ArrayListUnmanaged(u32)) SpirvCodegenError!void {
        try self.emitBody(&arm.body);
        try self.collectValues(arm.yielded, yields);
    }

    fn bindArguments(self: *SpirvCodegen, arguments: []*ir.Value, values: []const u32) SpirvCodegenError!void {
        for (arguments, values) |arg, value_id| try self.bindValue(arg, value_id);
    }

    fn emitCompareLess(
        self: *SpirvCodegen,
        kind: ScalarKind,
        lhs_id: u32,
        rhs_id: u32,
    ) SpirvCodegenError!u32 {
        const bool_type_id = try self.getScalarType(.bool);
        const opcode: u16 = if (scalar.isFloat(kind))
            SpirvOp.FOrdLessThan
        else if (scalar.isSignedInt(kind))
            SpirvOp.SLessThan
        else
            SpirvOp.ULessThan;

        const result_id = self.builder.newId();
        try self.builder.emit(&self.builder.functions, opcode, &.{
            bool_type_id,
            result_id,
            lhs_id,
            rhs_id,
        });
        return result_id;
    }

    fn emitPhiWithPatch(
        self: *SpirvCodegen,
        result_type_id: u32,
        result_id: u32,
        init_value_id: u32,
        init_label: u32,
        backedge_label: u32,
    ) SpirvCodegenError!usize {
        const start_index = self.builder.functions.items.len;
        try self.builder.emit(&self.builder.functions, SpirvOp.Phi, &.{
            result_type_id,
            result_id,
            init_value_id,
            init_label,
            0,
            backedge_label,
        });
        return start_index + 1 + 4;
    }

    pub fn malformedControl(_: *SpirvCodegen) SpirvCodegenError {
        return error.UnsupportedControlFlow;
    }

    const IfState = struct {
        merge_label: u32,
        else_label: u32,
        then_yields: std.ArrayListUnmanaged(u32) = .empty,
        else_yields: std.ArrayListUnmanaged(u32) = .empty,
        then_end: u32 = 0,
        else_end: u32 = 0,

        pub fn deinit(self: *IfState, allocator: std.mem.Allocator) void {
            self.else_yields.deinit(allocator);
            self.then_yields.deinit(allocator);
        }
    };

    pub fn beginIf(self: *SpirvCodegen, _: ScfDialect.IfOp, plan: *const control.If) SpirvCodegenError!IfState {
        const cond_id = try self.getValue(plan.condition);
        const merge_label = self.builder.newId();
        const then_label = self.builder.newId();
        const else_label = if (plan.otherwise != null) self.builder.newId() else merge_label;
        try self.builder.emit(&self.builder.functions, SpirvOp.SelectionMerge, &.{ merge_label, 0 });
        try self.builder.emit(&self.builder.functions, SpirvOp.BranchConditional, &.{ cond_id, then_label, else_label });
        try self.emitLabel(then_label);
        return .{ .merge_label = merge_label, .else_label = else_label, .else_end = else_label };
    }

    pub fn emitIfArm(self: *SpirvCodegen, state: *IfState, branch: control.IfBranch, arm: *control.Arm) SpirvCodegenError!void {
        switch (branch) {
            .then => {
                try self.emitArm(arm, &state.then_yields);
                state.then_end = self.current_block orelse return error.UnsupportedControlFlow;
            },
            .otherwise => {
                try self.emitArm(arm, &state.else_yields);
                state.else_end = self.current_block orelse return error.UnsupportedControlFlow;
            },
        }
        try self.builder.emit(&self.builder.functions, SpirvOp.Branch, &.{state.merge_label});
    }

    pub fn beginElse(self: *SpirvCodegen, state: *IfState) SpirvCodegenError!void {
        try self.emitLabel(state.else_label);
    }

    pub fn endIf(self: *SpirvCodegen, if_op: ScfDialect.IfOp, _: *const control.If, state: *IfState) SpirvCodegenError!void {
        try self.emitLabel(state.merge_label);
        const result_count = if_op.getNumResults();
        if (result_count == 0) return;
        for (0..result_count) |i| {
            const result_val = if_op.getResult(i) orelse return error.UnsupportedOperation;
            const result_type_id = try self.getTypeForValue(result_val);
            const result_id = self.builder.newId();
            try self.builder.emit(&self.builder.functions, SpirvOp.Phi, &.{
                result_type_id,
                result_id,
                state.then_yields.items[i],
                state.then_end,
                state.else_yields.items[i],
                state.else_end,
            });
            try self.bindValue(result_val, result_id);
        }
    }

    fn emitScfIf(self: *SpirvCodegen, op: *ir.Operation) SpirvCodegenError!void {
        return control.lowerIf(self, .{ .op = op });
    }

    const ForState = struct {
        header_label: u32,
        merge_label: u32,
        continue_label: u32,
        iv_kind: ScalarKind,
        iv_phi_id: u32,
        step_id: u32,
        phi_ids: std.ArrayListUnmanaged(u32) = .empty,
        phi_patches: std.ArrayListUnmanaged(usize) = .empty,
        yields: std.ArrayListUnmanaged(u32) = .empty,

        pub fn deinit(self: *ForState, allocator: std.mem.Allocator) void {
            self.yields.deinit(allocator);
            self.phi_patches.deinit(allocator);
            self.phi_ids.deinit(allocator);
        }
    };

    pub fn beginFor(self: *SpirvCodegen, for_op: ScfDialect.ForOp, plan: *const control.For) SpirvCodegenError!ForState {
        const preheader = self.current_block orelse return error.UnsupportedControlFlow;
        const header_label = self.builder.newId();
        const body_label = self.builder.newId();
        const merge_label = self.builder.newId();
        const continue_label = self.builder.newId();

        try self.builder.emit(&self.builder.functions, SpirvOp.Branch, &.{header_label});
        try self.emitLabel(header_label);

        const lower_id = try self.getValue(for_op.getLowerBound());
        const upper_id = try self.getValue(for_op.getUpperBound());
        const step_id = try self.getValue(for_op.getStep());
        const iv_kind = scalar.kindFromType(for_op.getLowerBound().type) orelse return error.UnsupportedType;
        const iv_type_id = try self.getScalarType(iv_kind);

        var state = ForState{
            .header_label = header_label,
            .merge_label = merge_label,
            .continue_label = continue_label,
            .iv_kind = iv_kind,
            .iv_phi_id = self.builder.newId(),
            .step_id = step_id,
        };
        errdefer state.deinit(self.allocator);

        const iv_patch = try self.emitPhiWithPatch(iv_type_id, state.iv_phi_id, lower_id, preheader, continue_label);
        try state.phi_ids.append(self.allocator, state.iv_phi_id);
        try state.phi_patches.append(self.allocator, iv_patch);

        for (plan.inits) |init_arg| {
            const init_id = try self.getValue(init_arg);
            const init_type_id = try self.getTypeForValue(init_arg);
            const phi_id = self.builder.newId();
            const patch = try self.emitPhiWithPatch(init_type_id, phi_id, init_id, preheader, continue_label);
            try state.phi_ids.append(self.allocator, phi_id);
            try state.phi_patches.append(self.allocator, patch);
        }

        const cond_id = try self.emitCompareLess(iv_kind, state.iv_phi_id, upper_id);
        try self.builder.emit(&self.builder.functions, SpirvOp.LoopMerge, &.{ merge_label, continue_label, 0 });
        try self.builder.emit(&self.builder.functions, SpirvOp.BranchConditional, &.{ cond_id, body_label, merge_label });
        try self.emitLabel(body_label);
        try self.bindArguments(for_op.getBodyBlock().arguments.items, state.phi_ids.items);
        return state;
    }

    pub fn emitForBody(self: *SpirvCodegen, state: *ForState, body: *control.Arm) SpirvCodegenError!void {
        try self.emitArm(body, &state.yields);
        try self.builder.emit(&self.builder.functions, SpirvOp.Branch, &.{state.continue_label});
    }

    pub fn endFor(self: *SpirvCodegen, for_op: ScfDialect.ForOp, plan: *const control.For, state: *ForState) SpirvCodegenError!void {
        try self.emitLabel(state.continue_label);
        const next_iv_id = try scalar.emitBinaryArithIds(self, state.iv_kind, state.iv_phi_id, state.step_id, .add);
        try self.builder.emit(&self.builder.functions, SpirvOp.Branch, &.{state.header_label});

        self.builder.functions.items[state.phi_patches.items[0]] = next_iv_id;
        for (state.yields.items, 0..) |yield_id, idx| {
            self.builder.functions.items[state.phi_patches.items[idx + 1]] = yield_id;
        }

        try self.emitLabel(state.merge_label);
        for (0..plan.inits.len) |i| {
            const result_val = for_op.getResult(i) orelse return error.UnsupportedOperation;
            try self.bindValue(result_val, state.phi_ids.items[i + 1]);
        }
    }

    fn emitScfFor(self: *SpirvCodegen, op: *ir.Operation) SpirvCodegenError!void {
        return control.lowerFor(self, .{ .op = op });
    }

    const WhileState = struct {
        header_label: u32,
        body_label: u32,
        merge_label: u32,
        continue_label: u32,
        phi_ids: std.ArrayListUnmanaged(u32) = .empty,
        phi_patches: std.ArrayListUnmanaged(usize) = .empty,
        cond_args: std.ArrayListUnmanaged(u32) = .empty,
        yields: std.ArrayListUnmanaged(u32) = .empty,

        pub fn deinit(self: *WhileState, allocator: std.mem.Allocator) void {
            self.yields.deinit(allocator);
            self.cond_args.deinit(allocator);
            self.phi_patches.deinit(allocator);
            self.phi_ids.deinit(allocator);
        }
    };

    pub fn beginWhile(self: *SpirvCodegen, _: ScfDialect.WhileOp, plan: *const control.While) SpirvCodegenError!WhileState {
        const preheader = self.current_block orelse return error.UnsupportedControlFlow;
        const header_label = self.builder.newId();
        const body_label = self.builder.newId();
        const merge_label = self.builder.newId();
        const before_label = self.builder.newId();
        const continue_label = self.builder.newId();

        try self.builder.emit(&self.builder.functions, SpirvOp.Branch, &.{header_label});
        try self.emitLabel(header_label);

        var state = WhileState{
            .header_label = header_label,
            .body_label = body_label,
            .merge_label = merge_label,
            .continue_label = continue_label,
        };
        errdefer state.deinit(self.allocator);

        for (plan.inits) |init_val| {
            const init_id = try self.getValue(init_val);
            const type_id = try self.getTypeForValue(init_val);
            const phi_id = self.builder.newId();
            const patch = try self.emitPhiWithPatch(type_id, phi_id, init_id, preheader, continue_label);
            try state.phi_ids.append(self.allocator, phi_id);
            try state.phi_patches.append(self.allocator, patch);
        }

        try self.builder.emit(&self.builder.functions, SpirvOp.LoopMerge, &.{ merge_label, continue_label, 0 });
        try self.builder.emit(&self.builder.functions, SpirvOp.Branch, &.{before_label});
        try self.emitLabel(before_label);
        try self.bindArguments(plan.before_arguments, state.phi_ids.items);
        return state;
    }

    pub fn emitWhileBefore(self: *SpirvCodegen, state: *WhileState, plan: *control.While) SpirvCodegenError!void {
        try self.emitBody(&plan.before);
        const cond_id = try self.getValue(plan.condition);
        try self.collectValues(plan.exits, &state.cond_args);
        try self.builder.emit(&self.builder.functions, SpirvOp.BranchConditional, &.{ cond_id, state.body_label, state.merge_label });
    }

    pub fn emitWhileAfter(self: *SpirvCodegen, state: *WhileState, plan: *control.While) SpirvCodegenError!void {
        try self.emitLabel(state.body_label);
        try self.bindArguments(plan.after_arguments, state.cond_args.items);
        try self.emitArm(&plan.after, &state.yields);
        try self.builder.emit(&self.builder.functions, SpirvOp.Branch, &.{state.continue_label});
    }

    pub fn endWhile(self: *SpirvCodegen, while_op: ScfDialect.WhileOp, _: *const control.While, state: *WhileState) SpirvCodegenError!void {
        try self.emitLabel(state.continue_label);
        try self.builder.emit(&self.builder.functions, SpirvOp.Branch, &.{state.header_label});
        for (state.yields.items, 0..) |yield_id, idx| {
            self.builder.functions.items[state.phi_patches.items[idx]] = yield_id;
        }
        try self.emitLabel(state.merge_label);
        for (0..state.cond_args.items.len) |i| {
            const result_val = while_op.op.getResult(i) orelse return error.UnsupportedOperation;
            try self.bindValue(result_val, state.cond_args.items[i]);
        }
    }

    fn emitScfWhile(self: *SpirvCodegen, op: *ir.Operation) SpirvCodegenError!void {
        return control.lowerWhile(self, .{ .op = op });
    }

    pub fn addInterfaceVar(self: *SpirvCodegen, var_id: u32) SpirvCodegenError!void {
        const gop = try self.interface_set.getOrPut(self.allocator, var_id);
        if (!gop.found_existing) {
            try self.interface_vars.append(self.allocator, var_id);
        }
    }

    pub fn bindValue(self: *SpirvCodegen, value: *ir.Value, id: u32) SpirvCodegenError!void {
        try self.value_ids.put(self.allocator, value, id);
    }

    pub fn getValue(self: *SpirvCodegen, value: *ir.Value) SpirvCodegenError!u32 {
        return self.value_ids.get(value) orelse error.MissingValue;
    }

    pub fn getTypeForValue(self: *SpirvCodegen, value: *ir.Value) SpirvCodegenError!u32 {
        const kind = scalar.kindFromType(value.type) orelse return error.UnsupportedType;
        return self.getScalarType(kind);
    }

    pub fn getScalarType(self: *SpirvCodegen, kind: ScalarKind) SpirvCodegenError!u32 {
        if (self.scalar_types.get(kind)) |id| return id;

        try self.requireScalarCapability(kind);

        const id = self.builder.newId();
        switch (kind) {
            .void => try self.builder.emit(&self.builder.types, SpirvOp.TypeVoid, &.{id}),
            .bool => try self.builder.emit(&self.builder.types, SpirvOp.TypeBool, &.{id}),
            .i8 => try self.builder.emit(&self.builder.types, SpirvOp.TypeInt, &.{ id, 8, 1 }),
            .i16 => try self.builder.emit(&self.builder.types, SpirvOp.TypeInt, &.{ id, 16, 1 }),
            .i32 => try self.builder.emit(&self.builder.types, SpirvOp.TypeInt, &.{ id, 32, 1 }),
            .i64 => try self.builder.emit(&self.builder.types, SpirvOp.TypeInt, &.{ id, 64, 1 }),
            .u8 => try self.builder.emit(&self.builder.types, SpirvOp.TypeInt, &.{ id, 8, 0 }),
            .u16 => try self.builder.emit(&self.builder.types, SpirvOp.TypeInt, &.{ id, 16, 0 }),
            .u32 => try self.builder.emit(&self.builder.types, SpirvOp.TypeInt, &.{ id, 32, 0 }),
            .u64 => try self.builder.emit(&self.builder.types, SpirvOp.TypeInt, &.{ id, 64, 0 }),
            .f16 => try self.builder.emit(&self.builder.types, SpirvOp.TypeFloat, &.{ id, 16 }),
            .f32 => try self.builder.emit(&self.builder.types, SpirvOp.TypeFloat, &.{ id, 32 }),
            .f64 => try self.builder.emit(&self.builder.types, SpirvOp.TypeFloat, &.{ id, 64 }),
        }

        try self.scalar_types.put(self.allocator, kind, id);
        return id;
    }

    fn requireScalarCapability(self: *SpirvCodegen, kind: ScalarKind) SpirvCodegenError!void {
        const cap: ?u32 = switch (kind) {
            .i8, .u8 => SpvCapability.Int8,
            .i16, .u16 => SpvCapability.Int16,
            .i64, .u64 => SpvCapability.Int64,
            .f16 => SpvCapability.Float16,
            .f64 => SpvCapability.Float64,
            .void, .bool, .i32, .u32, .f32 => null,
        };
        if (cap) |c| try self.requireCapability(c);
    }

    fn requireBufferStorageCapability(self: *SpirvCodegen, kind: ScalarKind, storage_class: u32) SpirvCodegenError!void {
        if (storage_class == SpvStorageClass.StorageBuffer) {
            try self.requireExtension("SPV_KHR_storage_buffer_storage_class");
        }
        const width: ?u8 = switch (kind) {
            .i8, .u8 => 8,
            .i16, .u16, .f16 => 16,
            else => null,
        };
        const bits = width orelse return;
        const capability = switch (storage_class) {
            SpvStorageClass.StorageBuffer => if (bits == 8)
                SpvCapability.StorageBuffer8BitAccess
            else
                SpvCapability.StorageBuffer16BitAccess,
            SpvStorageClass.Uniform => if (bits == 8)
                SpvCapability.UniformAndStorageBuffer8BitAccess
            else
                SpvCapability.UniformAndStorageBuffer16BitAccess,
            else => return,
        };
        try self.requireCapability(capability);
        try self.requireExtension(if (bits == 8) "SPV_KHR_8bit_storage" else "SPV_KHR_16bit_storage");
    }

    pub fn getVectorType(self: *SpirvCodegen, elem: ScalarKind, len: u32) SpirvCodegenError!u32 {
        const key = VectorKey{ .elem = elem, .len = len };
        if (self.vector_types.get(key)) |id| return id;

        const elem_type = try self.getScalarType(elem);
        const id = self.builder.newId();
        try self.builder.emit(&self.builder.types, SpirvOp.TypeVector, &.{ id, elem_type, len });
        try self.vector_types.put(self.allocator, key, id);
        return id;
    }

    pub fn getPointerType(self: *SpirvCodegen, storage_class: u32, base_type: u32) SpirvCodegenError!u32 {
        const key = PointerKey{ .storage_class = storage_class, .base_type = base_type };
        if (self.pointer_types.get(key)) |id| return id;

        const id = self.builder.newId();
        try self.builder.emit(&self.builder.types, SpirvOp.TypePointer, &.{ id, storage_class, base_type });
        try self.pointer_types.put(self.allocator, key, id);
        return id;
    }

    pub fn getArrayType(self: *SpirvCodegen, elem_type: u32, length: u32) SpirvCodegenError!u32 {
        const key = ArrayKey{ .elem_type = elem_type, .length = length };
        if (self.array_types.get(key)) |id| return id;

        const length_const = try self.getIntConstant(
            try self.getScalarType(.u32),
            .u32,
            @intCast(length),
        );
        const id = self.builder.newId();
        try self.builder.emit(&self.builder.types, SpirvOp.TypeArray, &.{ id, elem_type, length_const });
        try self.array_types.put(self.allocator, key, id);
        return id;
    }

    pub fn getRuntimeArrayType(self: *SpirvCodegen, elem_type: u32, stride: u32) SpirvCodegenError!u32 {
        const key = RuntimeArrayKey{ .elem_type = elem_type, .stride = stride };
        if (self.runtime_array_types.get(key)) |id| return id;

        const id = self.builder.newId();
        try self.builder.emit(&self.builder.types, SpirvOp.TypeRuntimeArray, &.{ id, elem_type });
        try self.builder.emit(&self.builder.annotations, SpirvOp.Decorate, &.{
            id,
            SpvDecoration.ArrayStride,
            stride,
        });

        try self.runtime_array_types.put(self.allocator, key, id);
        return id;
    }

    pub fn getStructType(self: *SpirvCodegen, member_type: u32) SpirvCodegenError!u32 {
        if (self.struct_types.get(member_type)) |id| return id;

        const id = self.builder.newId();
        try self.builder.emit(&self.builder.types, SpirvOp.TypeStruct, &.{ id, member_type });
        try self.builder.emit(&self.builder.annotations, SpirvOp.Decorate, &.{
            id,
            SpvDecoration.Block,
        });
        try self.builder.emit(&self.builder.annotations, SpirvOp.MemberDecorate, &.{
            id,
            0,
            SpvDecoration.Offset,
            0,
        });

        try self.struct_types.put(self.allocator, member_type, id);
        return id;
    }

    pub fn getPairStructType(self: *SpirvCodegen, member_type: u32) SpirvCodegenError!u32 {
        if (self.pair_struct_types.get(member_type)) |id| return id;

        const id = self.builder.newId();
        try self.builder.emit(&self.builder.types, SpirvOp.TypeStruct, &.{ id, member_type, member_type });
        try self.pair_struct_types.put(self.allocator, member_type, id);
        return id;
    }

    fn getVoidFunctionType(self: *SpirvCodegen, void_type: u32) SpirvCodegenError!u32 {
        if (self.void_function_type) |id| return id;

        const id = self.builder.newId();
        try self.builder.emit(&self.builder.types, SpirvOp.TypeFunction, &.{ id, void_type });
        self.void_function_type = id;
        return id;
    }

    pub fn getIntConstant(
        self: *SpirvCodegen,
        type_id: u32,
        kind: ScalarKind,
        value: i64,
    ) SpirvCodegenError!u32 {
        const bits = scalar.integerConstantBits(kind, value) orelse return error.UnsupportedType;
        const key = ConstKey{
            .type_id = type_id,
            .word0 = bits.word0,
            .word1 = bits.word1,
            .word_count = bits.word_count,
        };
        if (self.constants.get(key)) |id| return id;

        const id = self.builder.newId();
        var operands = Section.empty;
        defer operands.deinit(self.allocator);
        try operands.append(self.allocator, type_id);
        try operands.append(self.allocator, id);
        try operands.append(self.allocator, bits.word0);
        if (bits.word_count == 2) {
            try operands.append(self.allocator, bits.word1);
        }

        try self.builder.emit(&self.builder.types, SpirvOp.Constant, operands.items);
        try self.constants.put(self.allocator, key, id);
        return id;
    }

    pub fn getFloatConstant(
        self: *SpirvCodegen,
        type_id: u32,
        kind: ScalarKind,
        value: f64,
    ) SpirvCodegenError!u32 {
        const bits = scalar.floatConstantBits(kind, value) orelse return error.UnsupportedType;
        return self.getFloatConstantWords(type_id, bits);
    }

    pub fn getFloatConstantBits(
        self: *SpirvCodegen,
        type_id: u32,
        kind: ScalarKind,
        bits: u64,
    ) SpirvCodegenError!u32 {
        const words: scalar.FloatBits = switch (kind) {
            .f16 => .{ .word0 = @as(u16, @intCast(bits)), .word1 = 0, .word_count = 1 },
            .f32 => .{ .word0 = @intCast(bits), .word1 = 0, .word_count = 1 },
            .f64 => .{ .word0 = @truncate(bits), .word1 = @intCast(bits >> 32), .word_count = 2 },
            else => return error.UnsupportedType,
        };
        return self.getFloatConstantWords(type_id, words);
    }

    fn getFloatConstantWords(
        self: *SpirvCodegen,
        type_id: u32,
        bits: scalar.FloatBits,
    ) SpirvCodegenError!u32 {
        const key = ConstKey{
            .type_id = type_id,
            .word0 = bits.word0,
            .word1 = bits.word1,
            .word_count = bits.word_count,
        };
        if (self.constants.get(key)) |id| return id;

        const id = self.builder.newId();
        var operands = Section.empty;
        defer operands.deinit(self.allocator);
        try operands.append(self.allocator, type_id);
        try operands.append(self.allocator, id);
        try operands.append(self.allocator, bits.word0);
        if (bits.word_count == 2) {
            try operands.append(self.allocator, bits.word1);
        }

        try self.builder.emit(&self.builder.types, SpirvOp.Constant, operands.items);
        try self.constants.put(self.allocator, key, id);
        return id;
    }

    pub fn getBoolConstant(self: *SpirvCodegen, value: bool) SpirvCodegenError!u32 {
        const type_id = try self.getScalarType(.bool);
        const key = ConstKey{
            .type_id = type_id,
            .word0 = if (value) 1 else 0,
            .word1 = 0,
            .word_count = 1,
        };
        if (self.constants.get(key)) |id| return id;

        const id = self.builder.newId();
        const opcode = if (value) SpirvOp.ConstantTrue else SpirvOp.ConstantFalse;
        try self.builder.emit(&self.builder.types, opcode, &.{ type_id, id });
        try self.constants.put(self.allocator, key, id);
        return id;
    }
};

const catalog_methods = .{
    .emitCall = SpirvCodegen.emitCall,
    .emitReturn = SpirvCodegen.emitReturn,
    .emitScfIf = SpirvCodegen.emitScfIf,
    .emitScfFor = SpirvCodegen.emitScfFor,
    .emitScfWhile = SpirvCodegen.emitScfWhile,
};
