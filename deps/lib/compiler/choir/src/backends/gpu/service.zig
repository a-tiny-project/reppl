const std = @import("std");
const builtin = @import("builtin");
const gpu_abi = @import("gpu_abi");
const choir_load = @import("choir_load");
const isa = @import("isa");
const ir = @import("core");
const dialects = @import("dialects");
const passes = @import("passes");
const work = passes.pass.work;
const bytecode = @import("bytecode");
const low_cpu = @import("../cpu/root.zig");
const wasm_backend_mod = @import("../wasm/root.zig");
const signature_mod = @import("../signature.zig");
const library_mod = @import("lower").library;
const cpu = @import("cpu/root.zig");
const calls = @import("calls.zig");
const control = @import("control.zig");
const spirv = @import("spirv/root.zig");
const nvptx = @import("nvptx/root.zig");
const metal = @import("metal/root.zig");
const webgpu = @import("webgpu/root.zig");
const lowering = @import("lowering.zig");
const registration = @import("registration.zig");
const features_mod = @import("features.zig");
const subgroup_mod = @import("subgroup.zig");

const Allocator = std.mem.Allocator;
const ArithmeticPolicy = ir.interfaces.effects.ArithmeticPolicy;
const ArithDialect = dialects.ArithDialect;
const FuncDialect = dialects.FuncDialect;
const MemrefDialect = dialects.MemrefDialect;
const ScfDialect = dialects.ScfDialect;

pub const native_cpu_artifacts_supported = (builtin.os.tag == .linux or builtin.os.tag == .macos) and
    (builtin.cpu.arch == .x86_64 or (builtin.os.tag == .macos and builtin.cpu.arch == .aarch64));

pub const FloatControls = spirv.emitter.FloatControls;
pub const Refusal = gpu_abi.Refusal;
pub const TargetProfile = gpu_abi.TargetProfile;
pub const spirv_magic: u32 = 0x07230203;
pub const StageEntries = metal.msl.RenderEntries;
pub const StageRefusal = cpu.StageRefusal;
pub const prepareCompilationDialects = registration.prepareCompilationDialects;

pub const default_stage_arithmetic: ArithmeticPolicy = .{
    .shader = .target_native_stage,
    .subnormals = .flush_permitted,
    .division = .approximate,
    .square_root = .approximate,
};

pub const default_fixture_arithmetic: ArithmeticPolicy = .{
    .f32_basic = .target_native,
    .subnormals = .flush_permitted,
    .division = .approximate,
    .square_root = .approximate,
};

pub const ModuleEntryKind = enum {
    vertex,
    fragment,
    kernel,
};

pub const ModuleEntry = struct {
    name: []const u8,
    kind: ModuleEntryKind,
    workgroup: [3]u32 = .{ 1, 1, 1 },
    push_bytes: u32 = 0,
};

pub const ModuleManifest = struct {
    backend: gpu_abi.BackendKind,
    format: gpu_abi.ArtifactFormat,
    entries: []const ModuleEntry = &.{},
    push_extent: u32 = 0,
    float_controls: FloatControls = .{},
    payload: gpu_abi.CompilePayload = .none,

    pub fn deinit(self: *ModuleManifest, allocator: Allocator) void {
        self.payload.deinit(allocator);
        for (self.entries) |entry| allocator.free(entry.name);
        if (self.entries.len != 0) allocator.free(self.entries);
        self.* = undefined;
    }

    pub fn findEntry(self: *const ModuleManifest, name: []const u8) ?ModuleEntry {
        for (self.entries) |entry| {
            if (std.mem.eql(u8, entry.name, name)) return entry;
        }
        return null;
    }
};

pub const ModuleEmitOptions = struct {
    stage_entries: ?StageEntries = null,
    float_controls: ?FloatControls = null,
    limits: gpu_abi.Limits = .{},
    cpu_vector_width: ?u32 = null,
    prelowered: bool = false,
    in_place: bool = false,
    failure: ?*EmitFailure = null,
    stage_refusal: ?*StageRefusal = null,
};

pub const HostObjectOptions = struct {
    entries: ?[]const []const u8 = null,
    cpu_vector_width: ?u32 = null,
    failure: ?*EmitFailure = null,
    stage_refusal: ?*StageRefusal = null,
};

pub const StageBundle = struct {
    spirv: []const u32,
    msl: []const u8,
    object: []const u8,
    push_extent: u32,

    pub fn deinit(self: StageBundle, allocator: Allocator) void {
        allocator.free(self.spirv);
        allocator.free(self.msl);
        allocator.free(self.object);
    }
};

pub const StageCompileOptions = struct {
    limits: ir.Context.Limits = .standard,
    arithmetic: ?ArithmeticPolicy = null,
    failure: ?*EmitFailure = null,
    stage_refusal: ?*StageRefusal = null,
};

pub const StageError = EmitError ||
    dialects.gpu.stage.MemoryError ||
    calls.SignatureError ||
    calls.DepthError ||
    error{ InvalidModule, LoweringFailed };

pub const ParsedModule = struct {
    ctx: ir.Context,
    module: *ir.Operation,

    pub fn deinit(self: *ParsedModule, allocator: Allocator) void {
        self.module.erase();
        self.ctx.deinit(allocator);
    }
};

pub const EmitOptions = struct {
    cpu_vector_width: ?u32 = null,
    body_policy: gpu_abi.body.CompilationPolicy = .{},
    wasm_math_section_name: ?[]const u8 = null,
    float_controls: ?FloatControls = null,
};

pub fn nativeCpuVectorBytes(format: gpu_abi.ArtifactFormat) ?u32 {
    return switch (format) {
        .cpu_machine_code => low_cpu.image.nativeVectorBytes(),
        .cpu_object => low_cpu.image.host.vector_bytes,
        else => null,
    };
}

pub fn emitOptionsForFormat(
    format: gpu_abi.ArtifactFormat,
    element_count: u64,
) EmitOptions {
    return emitOptionsForFormatAndDType(format, element_count, 4);
}

pub fn emitOptionsForFormatAndDType(
    format: gpu_abi.ArtifactFormat,
    element_count: u64,
    element_bytes: u32,
) EmitOptions {
    return .{ .cpu_vector_width = automaticCpuVectorWidth(format, element_count, element_bytes) };
}

pub fn automaticCpuVectorWidth(
    format: gpu_abi.ArtifactFormat,
    element_count: u64,
    element_bytes: u32,
) ?u32 {
    const vector_bytes = nativeCpuVectorBytes(format) orelse return null;
    const max_lanes = low_cpu.image.vectorWidthForElementBytes(vector_bytes, element_bytes) orelse return null;
    if (element_count < 2) return null;
    const capped: u32 = @intCast(@min(element_count, max_lanes));
    const width: u32 = @as(u32, 1) << @intCast(31 - @clz(capped));
    if (width < 2) return null;
    return width;
}

pub const EmitStage = enum { register, decode, lower, emit };

pub const EmitFailure = struct {
    stage: EmitStage = .register,
    stage_present: bool = false,
    segment: ?ir.Context.Segment = null,
    requested_bytes: usize = 0,
    body_refusal: ?gpu_abi.body.Refusal = null,
    refusal: gpu_abi.Refusal = .{},
    cause: ?passes.PassCause = null,
};

pub const EmitError = gpu_abi.Error || error{ KernelContextCapacity, UnknownDialect };

pub const EmitSource = struct {
    module: ?*ir.Operation = null,
    image: ?[]const u8 = null,
    arithmetic: ?ArithmeticPolicy = null,
    working_allocator: ?Allocator = null,
    limits: ir.Context.Limits = ir.Context.Limits.standard,
};

pub const EmitRequest = struct {
    entry_name: []const u8,
    diagnostic_id: ?[]const u8 = null,
    argument_count: ?u32 = null,
    scalar_argument_count: ?u32 = null,
    required_dtypes: ?gpu_abi.DTypeSet = null,
    options: EmitOptions = .{},
    failure: ?*EmitFailure = null,
};

pub fn inspectBodyResources(
    module: *ir.Operation,
    format: gpu_abi.ArtifactFormat,
) !gpu_abi.body.CompilationResources {
    const census = try work.Census.inspect(module);
    var result = gpu_abi.body.CompilationResources{
        .graph_nodes = census.operations,
        .graph_edges = census.operands,
        .source_bytes = census.input_bytes,
        .compile_work = try work.add(census.operations, census.operands),
    };
    if (format != .cuda_ptx) return result;
    const Counts = struct {
        exp: u64 = 0,
        log: u64 = 0,

        fn visit(self: *@This(), op: *ir.Operation) !ir.WalkResult {
            const value = op.getResult(0) orelse return .advance;
            const name = value.type.getDialectTypeName() orelse return .advance;
            if (!std.mem.eql(u8, name, "arith.f64")) return .advance;
            if (std.mem.eql(u8, op.name.name, "arith.exp")) self.exp = try work.add(self.exp, 1);
            if (std.mem.eql(u8, op.name.name, "arith.log")) self.log = try work.add(self.log, 1);
            return .advance;
        }
    };
    var counts = Counts{};
    _ = try module.walk(.{ .order = .pre_order }, &counts, Counts.visit);
    inline for (.{ nvptx.expansion.Intrinsic.exp, nvptx.expansion.Intrinsic.log }) |intrinsic| {
        const count = switch (intrinsic) {
            .exp => counts.exp,
            .log => counts.log,
        };
        if (count != 0) {
            const cost = nvptx.expansion.cost(intrinsic);
            result.intrinsic_body_bytes = try work.add(
                result.intrinsic_body_bytes,
                try work.multiply(count, cost.body_text_bytes),
            );
            result.intrinsic_table_bytes = try work.add(
                result.intrinsic_table_bytes,
                cost.table_text_bytes,
            );
            result.intrinsic_table_data_bytes = try work.add(
                result.intrinsic_table_data_bytes,
                cost.table_data_bytes,
            );
            result.intrinsic_scratch_words = @max(
                result.intrinsic_scratch_words,
                cost.scratch.words(),
            );
            result.intrinsic_predicates = @max(
                result.intrinsic_predicates,
                cost.scratch.predicates,
            );
        }
    }
    result.compile_work = try work.add(
        result.compile_work,
        try work.add(result.intrinsic_body_bytes, result.intrinsic_table_bytes),
    );
    return result;
}

pub fn finishBodyResources(
    resources: *gpu_abi.body.CompilationResources,
    payload: gpu_abi.CompilePayload,
) !void {
    resources.emitted_bytes = switch (payload) {
        .none => 0,
        .bytes => |bytes| bytes.len,
        .text => |text| text.len,
        .words_u32 => |words| try work.multiply(words.len, @sizeOf(u32)),
    };
    resources.compile_work = try work.add(resources.compile_work, resources.emitted_bytes);
    resources.emission_complete = true;
}

pub fn emitTarget(
    allocator: Allocator,
    profile: gpu_abi.TargetProfile,
    module: *ir.Operation,
    request: EmitRequest,
) EmitError!gpu_abi.ArtifactManifest {
    return emitTargetImpl(allocator, profile, module, request, null);
}

pub fn emitStaticTarget(
    allocator: Allocator,
    comptime profile: gpu_abi.TargetProfile,
    module: *ir.Operation,
    request: EmitRequest,
) EmitError!gpu_abi.ArtifactManifest {
    return emitTargetImpl(allocator, profile, module, request, profile.artifact_format);
}

fn emitTargetImpl(
    allocator: Allocator,
    profile: gpu_abi.TargetProfile,
    module: *ir.Operation,
    request: EmitRequest,
    comptime fixed_format: ?gpu_abi.ArtifactFormat,
) EmitError!gpu_abi.ArtifactManifest {
    if (request.failure) |report| report.* = .{};
    try requireCompiledProfile(profile, request.failure);
    const compile_module = module.clone() catch |err| return compileSetupError(err);
    defer compile_module.erase();
    var stage: EmitStage = .lower;
    return compileModule(
        allocator,
        allocator,
        profile,
        compile_module,
        request,
        &stage,
        fixed_format,
    ) catch |err| {
        if (request.failure) |report| {
            report.stage = stage;
            report.stage_present = true;
        }
        return err;
    };
}

pub fn emitEncodedTarget(
    allocator: Allocator,
    profile: gpu_abi.TargetProfile,
    source: EmitSource,
    request: EmitRequest,
) EmitError!gpu_abi.ArtifactManifest {
    if (request.failure) |report| report.* = .{};
    try requireCompiledProfile(profile, request.failure);
    const working = source.working_allocator orelse allocator;
    const encoded: ?[]u8 = if (source.image != null) null else bytecode.encodeModule(
        working,
        source.module orelse return error.InvalidArtifact,
    ) catch |err| return compileSetupError(err);
    defer if (encoded) |image| working.free(image);
    const image = source.image orelse encoded.?;

    const context = working.create(ir.Context) catch |err| return compileSetupError(err);
    context.* = (if (source.working_allocator != null)
        ir.Context.initGrowing(working, source.limits.resource_schemas)
    else
        ir.Context.init(working, source.limits)) catch |err| {
        working.destroy(context);
        return compileSetupError(err);
    };
    defer {
        context.deinit(working);
        working.destroy(context);
    }
    context.arithmetic_policy = source.arithmetic orelse
        (source.module orelse return error.InvalidArtifact).context.arithmetic_policy;
    var stage: EmitStage = .register;
    registerEmitDialects(context) catch |err| {
        return emitContextRefusal(context, stage, request.failure, compileSetupError(err));
    };
    stage = .decode;
    var decoded = bytecode.decodeModule(working, context, image) catch |err| {
        return emitContextRefusal(
            context,
            stage,
            request.failure,
            if (err == error.UnknownDialect) error.UnknownDialect else compileSetupError(err),
        );
    };
    defer decoded.deinit();
    stage = .lower;
    return compileModule(
        allocator,
        working,
        profile,
        decoded.module,
        request,
        &stage,
        null,
    ) catch |err| return emitContextRefusal(context, stage, request.failure, err);
}

fn registerEmitDialects(context: *ir.Context) !void {
    try dialects.registerChoirDialect(context);
    try registration.registerTargetDialects(context);
}

fn emitContextRefusal(
    context: *const ir.Context,
    stage: EmitStage,
    failure: ?*EmitFailure,
    err: EmitError,
) EmitError {
    if (failure) |report| {
        report.stage = stage;
        report.stage_present = true;
    }
    const exhausted = context.exhaustion() orelse return err;
    if (failure) |report| {
        report.segment = exhausted.segment;
        report.requested_bytes = exhausted.requested_bytes;
    }
    return error.KernelContextCapacity;
}

fn requireCompiledProfile(profile: gpu_abi.TargetProfile, failure: ?*EmitFailure) EmitError!void {
    if (!profile.mathTierSupported()) return error.CapabilityMismatch;
    switch (profile.artifact_format) {
        .cuda_ptx,
        .cuda_cubin,
        .vulkan_spirv,
        .metal_msl,
        .metal_agx,
        .webgpu_wgsl,
        .cpu_machine_code,
        .cpu_object,
        .webassembly_module,
        => {},
        .metal_metallib, .external => {
            if (failure) |report| {
                report.refusal = gpu_abi.Refusal.init(
                    .feature,
                    @tagName(profile.artifact_format),
                    .{ .name = .init(@tagName(profile.artifact_format)) },
                    .plain,
                );
            }
            return error.UnsupportedArtifactFormat;
        },
    }
}

const EntrySignature = struct {
    parameters: []gpu_abi.ParameterBinding,
    argument_count: u32,
    scalar_argument_count: u32,
    required_dtypes: gpu_abi.DTypeSet,

    fn deinit(self: *EntrySignature, allocator: Allocator) void {
        if (self.parameters.len != 0) allocator.free(self.parameters);
        self.* = undefined;
    }
};

fn inspectEntrySignature(
    allocator: Allocator,
    module: *ir.Operation,
    entry_name: []const u8,
    format: gpu_abi.ArtifactFormat,
) EmitError!EntrySignature {
    const func_op = ir.inspection.functionDefinitionByName(module, entry_name) orelse
        firstKernelFunction(module) orelse
        return .{
            .parameters = &.{},
            .argument_count = 0,
            .scalar_argument_count = 0,
            .required_dtypes = .{},
        };
    const func = FuncDialect.FuncOp{ .op = func_op };
    const block = func.getEntryBlock();
    const args = block.arguments.items;
    const entry_count = std.math.cast(u32, args.len) orelse return error.InvalidArtifact;
    const total_count = try gpu_abi.argumentCount(format, entry_count);
    const extra_count = total_count - entry_count;

    const params = allocator.alloc(gpu_abi.ParameterBinding, total_count) catch return error.OutOfMemory;
    errdefer allocator.free(params);

    var scalar_count: u32 = 0;
    var required_dtypes: gpu_abi.DTypeSet = .{};
    for (args, 0..) |arg, idx| {
        const index: u32 = @intCast(idx);
        if (memrefElementDType(arg.type)) |elem_dtype| {
            if (elem_dtype) |dt| required_dtypes.insert(dt);
            params[idx] = .{
                .index = index,
                .kind = .buffer,
                .dtype = elem_dtype,
            };
        } else {
            const dt = scalarDType(arg.type);
            if (dt) |value| required_dtypes.insert(value);
            scalar_count += 1;
            params[idx] = .{
                .index = index,
                .kind = .scalar,
                .dtype = dt,
            };
        }
    }
    var extra: u32 = 0;
    while (extra < extra_count) : (extra += 1) {
        const idx = entry_count + extra;
        scalar_count += 1;
        params[idx] = .{
            .index = idx,
            .kind = .scalar,
            .dtype = .u32,
        };
    }

    return .{
        .parameters = params,
        .argument_count = total_count,
        .scalar_argument_count = scalar_count,
        .required_dtypes = required_dtypes,
    };
}

fn firstKernelFunction(module: *ir.Operation) ?*ir.Operation {
    if (module.regions.items.len == 0) return null;
    var blocks = module.regions.items[0].getBlocks();
    while (blocks.next()) |block| {
        var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
        while (current) |op| {
            if (std.mem.eql(u8, op.name.name, FuncDialect.FuncOp.operation_name)) return op;
            current = op.next_op;
        }
    }
    return null;
}

fn memrefElementDType(typ: ir.Type) ??gpu_abi.DType {
    const dialect_name = typ.getDialectTypeName() orelse return null;
    if (!std.mem.eql(u8, dialect_name, MemrefDialect.name)) return null;
    const key = typ.getDialectParamKey() orelse return @as(?gpu_abi.DType, null);
    const params = MemrefDialect.parseMemrefParams(key) orelse return @as(?gpu_abi.DType, null);
    const scalar = dialects.arith.scalarKindFromTypeName(params.element_type_name) orelse
        return @as(?gpu_abi.DType, null);
    return scalarKindToDType(scalar);
}

fn scalarDType(typ: ir.Type) ?gpu_abi.DType {
    const name = typ.getDialectTypeName() orelse return null;
    const scalar = dialects.arith.scalarKindFromTypeName(name) orelse return null;
    return scalarKindToDType(scalar);
}

fn scalarKindToDType(kind: dialects.arith.ScalarKind) ?gpu_abi.DType {
    return switch (kind) {
        .bool => .i1,
        .i8 => .i8,
        .i16 => .i16,
        .i32 => .i32,
        .i64 => .i64,
        .u8 => .u8,
        .u16 => .u16,
        .u32 => .u32,
        .u64 => .u64,
        .f16 => .f16,
        .bf16 => .bf16,
        .f32 => .f32,
        .f64 => .f64,
        .index => null,
    };
}

fn compileModule(
    allocator: Allocator,
    working: Allocator,
    profile: gpu_abi.TargetProfile,
    compile_module: *ir.Operation,
    request: EmitRequest,
    stage: *EmitStage,
    comptime fixed_format: ?gpu_abi.ArtifactFormat,
) EmitError!gpu_abi.ArtifactManifest {
    const format = fixed_format orelse profile.artifact_format;
    const entry_name = request.entry_name;
    const options = request.options;
    const failure = request.failure;

    var body = @call(.always_inline, inspectBodyResources, .{ compile_module, format }) catch |err| return compileSetupError(err);
    try requireBody(body, options.body_policy, failure);

    const required_features = features_mod.requirementsForModule(compile_module);
    const required_subgroup = subgroup_mod.requirementsForModule(compile_module);
    var entry_sig = try inspectEntrySignature(working, compile_module, entry_name, format);
    defer entry_sig.deinit(working);

    const refusal = if (failure) |report| &report.refusal else null;
    const cause = if (failure) |report| &report.cause else null;
    var push_constants: gpu_abi.PushConstants = .{};

    const payload: gpu_abi.CompilePayload = switch (format) {
        .cuda_ptx => payload: {
            try lowerModuleForFormat(working, compile_module, format, failure);
            stage.* = .emit;
            break :payload .{
                .text = try nvptx.ptx.emitPtxRecording(
                    allocator,
                    working,
                    entry_name,
                    compile_module,
                    refusal,
                    cause,
                    &body.emission,
                ),
            };
        },
        .cuda_cubin => payload: {
            try lowerModuleForFormat(working, compile_module, format, failure);
            stage.* = .emit;
            break :payload .{
                .bytes = try nvptx.cubin.emitCubinRecording(
                    allocator,
                    working,
                    entry_name,
                    compile_module,
                    .{ .sm_version = profile.cuda_sm },
                    refusal,
                    cause,
                    &body.emission,
                ),
            };
        },
        .vulkan_spirv => payload: {
            try lowerModuleForFormat(working, compile_module, format, failure);
            stage.* = .emit;
            const emission = try spirv.emitter.emitPlanWordsRecording(
                allocator,
                working,
                compile_module,
                entry_name,
                .{},
                options.float_controls orelse spirv.emitter.FloatControls.forPolicy(
                    compile_module.getContext().arithmetic_policy,
                ),
                refusal,
                cause,
            );
            push_constants = emission.push_constants;
            break :payload .{ .words_u32 = emission.words };
        },
        .metal_msl => payload: {
            stage.* = .emit;
            break :payload .{
                .text = try metal.msl.emitMslRecording(
                    allocator,
                    working,
                    entry_name,
                    compile_module,
                    refusal,
                    cause,
                ),
            };
        },
        .metal_agx => payload: {
            if (!gpu_abi.supportsNativeMetalAgx(profile.metal_family)) {
                if (failure) |report| {
                    report.refusal = gpu_abi.Refusal.init(
                        .feature,
                        "metal_agx",
                        .{ .name = .init(@tagName(profile.metal_family)) },
                        .plain,
                    );
                }
                return error.UnsupportedArtifactFormat;
            }
            try control.prepareStructuredModule(
                working,
                compile_module,
                .{},
                if (failure) |report| &report.cause else null,
            );
            stage.* = .emit;
            break :payload .{
                .bytes = try metal.agx.emitAgxRecording(
                    allocator,
                    working,
                    entry_name,
                    compile_module,
                    .{},
                    refusal,
                    cause,
                ),
            };
        },
        .webgpu_wgsl => payload: {
            stage.* = .emit;
            break :payload .{
                .text = try webgpu.wgsl.emitWgslRecording(
                    allocator,
                    working,
                    entry_name,
                    compile_module,
                    refusal,
                    cause,
                ),
            };
        },
        .cpu_machine_code => try compileToCpuMachineCode(
            allocator,
            working,
            entry_name,
            compile_module,
            options,
            stage,
            failure,
        ),
        .cpu_object => try compileToCpuObject(
            allocator,
            working,
            entry_name,
            compile_module,
            options,
            stage,
            failure,
        ),
        .webassembly_module => try compileToWebAssemblyModule(
            allocator,
            working,
            entry_name,
            compile_module,
            options,
            stage,
            failure,
        ),
        .metal_metallib, .external => unreachable,
    };
    errdefer payload.deinit(allocator);

    finishBodyResources(&body, payload) catch |err| return compileSetupError(err);
    try requireBody(body, options.body_policy, failure);

    const owned_entry = allocator.dupe(u8, entry_name) catch return error.OutOfMemory;
    errdefer allocator.free(owned_entry);
    const owned_diagnostic_id: ?[]const u8 = if (request.diagnostic_id) |id|
        allocator.dupe(u8, id) catch return error.OutOfMemory
    else
        null;
    errdefer if (owned_diagnostic_id) |id| allocator.free(@constCast(id));

    const argument_count = request.argument_count orelse entry_sig.argument_count;
    const scalar_argument_count = request.scalar_argument_count orelse entry_sig.scalar_argument_count;
    const parameters: []const gpu_abi.ParameterBinding = if (entry_sig.parameters.len != 0 and
        entry_sig.parameters.len <= argument_count)
        allocator.dupe(gpu_abi.ParameterBinding, entry_sig.parameters) catch return error.OutOfMemory
    else
        &.{};
    errdefer if (parameters.len != 0) allocator.free(@constCast(parameters));

    return .{
        .backend = profile.backend_kind,
        .format = format,
        .entry_name = owned_entry,
        .diagnostic_id = owned_diagnostic_id,
        .argument_count = argument_count,
        .scalar_argument_count = scalar_argument_count,
        .required_dtypes = request.required_dtypes orelse entry_sig.required_dtypes,
        .interface = .{
            .features = required_features,
            .subgroup = required_subgroup,
            .push_constants = push_constants,
        },
        .parameters = parameters,
        .payload = payload,
        .compilation = body,
        .emission = body.emission,
    };
}

fn requireBody(
    resources: gpu_abi.body.CompilationResources,
    policy: gpu_abi.body.CompilationPolicy,
    failure: ?*EmitFailure,
) EmitError!void {
    const refused = gpu_abi.body.admitCompilation(resources, policy) orelse return;
    if (failure) |report| {
        report.body_refusal = refused;
        var message: [192]u8 = undefined;
        const text = if (refused.observed) |observed|
            std.fmt.bufPrint(
                &message,
                "target body pre-JIT compilation policy {t}: limit={d} request={d}",
                .{ refused.resource, refused.limit, observed },
            ) catch unreachable
        else
            std.fmt.bufPrint(
                &message,
                "target body pre-JIT compilation policy {t}: measurement unavailable, limit={d}",
                .{ refused.resource, refused.limit },
            ) catch unreachable;
        report.cause = passes.PassCause.of(.{
            .err = error.BodyAdmissionRefused,
            .operation = null,
            .message = text,
            .excess = if (refused.observed) |observed| .{
                .bound = @tagName(refused.resource),
                .limit = refused.limit,
                .in_use = 0,
                .request = observed,
            } else null,
        });
    }
    return error.BodyAdmissionRefused;
}

fn compileToCpuMachineCode(
    allocator: Allocator,
    working: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    options: EmitOptions,
    stage: *EmitStage,
    failure: ?*EmitFailure,
) EmitError!gpu_abi.CompilePayload {
    if (comptime !native_cpu_artifacts_supported) return error.UnsupportedOperation;

    const host_module = try cpu.lowerKernelToHostLoop(working, module, .{
        .entry_name = entry_name,
        .vector_width = options.cpu_vector_width,
        .vector_bytes = nativeCpuVectorBytes(.cpu_machine_code),
    });
    defer host_module.erase();
    var captured = ir.diagnostics.CaptureBuffer.init(working);
    defer captured.deinit();
    var scope = host_module.context.captureDiagnostics(&captured);
    var guard = scope.enter();
    defer guard.deinit();
    stage.* = .emit;

    var arena_state = std.heap.ArenaAllocator.init(working);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const prepared = low_cpu.route.prepare(working, arena, host_module) catch return error.OutOfMemory;
    if (prepared) |refusal| return routeRefusal(refusal.detail, refusal.operation, failure);
    return compileCpuMachineCodeForHost(allocator, working, arena, host_module, entry_name, failure, &captured);
}

fn compileCpuMachineCodeWith(
    comptime machine: low_cpu.image.Machine,
    allocator: Allocator,
    working: Allocator,
    arena: Allocator,
    host_module: *ir.Operation,
    entry_name: []const u8,
    failure: ?*EmitFailure,
    captured: *const ir.diagnostics.CaptureBuffer,
) EmitError!gpu_abi.CompilePayload {
    const func_op = ir.inspection.functionDefinitionByName(host_module, entry_name) orelse
        return error.InvalidArtifact;
    const signature = signature_mod.ofFunction(func_op) catch |err|
        return cpuCompileRefusal(err, failure, captured);
    var through = low_cpu.route.Route(machine).ofModule(working, arena, host_module, null) catch |err|
        return cpuCompileRefusal(err, failure, captured);
    defer through.deinit();
    const outcome = through.compile(working, arena, entry_name, null) catch |err|
        return cpuCompileRefusal(err, failure, captured);
    switch (outcome) {
        .refused => |refusal| return routeRefusal(refusal.detail, refusal.operation, failure),
        .compiled => |compiled| {
            var held = compiled;
            defer held.code.deinit(working);
            if (held.code.relocs.items.len != 0) return error.UnsupportedOperation;
            var built = choir_load.artifact.machineCodeArtifact(
                working,
                .{ .architecture = choir_load.native.Target.architecture },
                choir_load.native.Target.abi,
                entry_name,
                signature,
                held.code.bytes.items,
                &.{},
                &.{},
            ) catch |err| return cpuCompileRefusal(err, failure, captured);
            defer built.deinit();
            const encoded = choir_load.artifact.serialization.serialize(working, &built) catch |err|
                return cpuCompileRefusal(err, failure, captured);
            defer working.free(encoded);
            return .{ .bytes = allocator.dupe(u8, encoded) catch return error.OutOfMemory };
        },
    }
}

fn compileCpuMachineCodeForHost(
    allocator: Allocator,
    working: Allocator,
    arena: Allocator,
    host_module: *ir.Operation,
    entry_name: []const u8,
    failure: ?*EmitFailure,
    captured: *const ir.diagnostics.CaptureBuffer,
) EmitError!gpu_abi.CompilePayload {
    if (comptime builtin.cpu.arch == .x86_64) {
        const darwin = comptime builtin.os.tag == .macos;
        return switch (isa.x86.spec.hostProfile()) {
            .x86_64_v4 => compileCpuMachineCodeWith(
                if (darwin) low_cpu.image.x86_64_v4_darwin else low_cpu.image.x86_64_v4_linux,
                allocator,
                working,
                arena,
                host_module,
                entry_name,
                failure,
                captured,
            ),
            .x86_64_v3 => compileCpuMachineCodeWith(
                if (darwin) low_cpu.image.x86_64_v3_darwin else low_cpu.image.x86_64_v3_linux,
                allocator,
                working,
                arena,
                host_module,
                entry_name,
                failure,
                captured,
            ),
            .x86_64_v2 => compileCpuMachineCodeWith(
                if (darwin) low_cpu.image.x86_64_v2_darwin else low_cpu.image.x86_64_v2_linux,
                allocator,
                working,
                arena,
                host_module,
                entry_name,
                failure,
                captured,
            ),
        };
    }
    return compileCpuMachineCodeWith(
        low_cpu.image.host,
        allocator,
        working,
        arena,
        host_module,
        entry_name,
        failure,
        captured,
    );
}

const Through = low_cpu.route.Route(low_cpu.image.host);

fn routed(
    working: Allocator,
    arena: Allocator,
    host_module: *ir.Operation,
    failure: ?*EmitFailure,
    captured: *const ir.diagnostics.CaptureBuffer,
) EmitError!Through {
    const prepared = low_cpu.route.prepare(working, arena, host_module) catch return error.OutOfMemory;
    if (prepared) |refusal| return routeRefusal(refusal.detail, refusal.operation, failure);
    return Through.ofModule(working, arena, host_module, null) catch |err|
        return cpuCompileRefusal(err, failure, captured);
}

fn routeRefusal(detail: []const u8, operation: ?[]const u8, failure: ?*EmitFailure) EmitError {
    if (failure) |report| {
        var cause = passes.PassCause.named(error.CompilationFailed, detail);
        if (operation) |name| cause.operation_name = .of(name);
        report.cause = cause;
    }
    return error.CompilationFailed;
}

fn compileToCpuObject(
    allocator: Allocator,
    working: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    options: EmitOptions,
    stage: *EmitStage,
    failure: ?*EmitFailure,
) EmitError!gpu_abi.CompilePayload {
    if (comptime !native_cpu_artifacts_supported) return error.UnsupportedOperation;

    const host_module = try cpu.lowerKernelToHostLoop(working, module, .{
        .entry_name = entry_name,
        .vector_width = options.cpu_vector_width,
        .vector_bytes = nativeCpuVectorBytes(.cpu_object),
    });
    defer host_module.erase();
    var captured = ir.diagnostics.CaptureBuffer.init(working);
    defer captured.deinit();
    var scope = host_module.context.captureDiagnostics(&captured);
    var guard = scope.enter();
    defer guard.deinit();
    stage.* = .emit;

    var arena_state = std.heap.ArenaAllocator.init(working);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var through = try routed(working, arena, host_module, failure, &captured);
    defer through.deinit();
    const format: low_cpu.object.Format = if (comptime builtin.os.tag == .macos) .macho else .elf;
    const whole = low_cpu.object.ofRoute(low_cpu.image.host, format, working, arena, &through) catch |err|
        return cpuCompileRefusal(err, failure, &captured);
    switch (whole) {
        .refused => |declined| return routeRefusal(declined.detail, declined.operation, failure),
        .object => |built| {
            if (built.declined.len != 0) {
                return routeRefusal(built.declined[0].detail, built.declined[0].operation, failure);
            }
            return .{ .bytes = allocator.dupe(u8, built.bytes) catch return error.OutOfMemory };
        },
    }
}

fn compileToWebAssemblyModule(
    allocator: Allocator,
    working: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    options: EmitOptions,
    stage: *EmitStage,
    failure: ?*EmitFailure,
) EmitError!gpu_abi.CompilePayload {
    const host_module = try cpu.lowerKernelToHostLoop(
        working,
        module,
        .{ .entry_name = entry_name },
    );
    defer host_module.erase();
    stage.* = .emit;

    var wasm_backend = try wasm_backend_mod.Backend.init(working, host_module.getContext());
    defer wasm_backend.deinit();

    if (host_module.context.arithmetic_policy.library == .correctly_rounded) wasm_backend.importMath();

    var wasm_artifact = wasm_backend.compileModuleToArtifact(host_module, .{
        .entry = entry_name,
    }) catch |err| {
        const mapped = wasmCompileError(err);
        if (failure) |report| if (wasm_backend.refused) |operation| {
            const types = wasm_backend_mod.emission.types;
            const source = if (operation.getOperand(0)) |value| types.scalarKindForType(value.type) else null;
            const destination = if (operation.getResult(0)) |value| types.scalarKindForType(value.type) else null;
            var message: [192]u8 = undefined;
            const text = if (operation.isOp(ArithDialect.CastOp) and source != null and destination != null)
                std.fmt.bufPrint(
                    &message,
                    "WebAssembly cast {t} to {t} has no supported lowering",
                    .{ source.?, destination.? },
                ) catch unreachable
            else
                "WebAssembly kernel operation has no supported lowering";
            report.cause = passes.PassCause.of(.{
                .err = mapped,
                .operation = operation,
                .message = text,
            });
        };
        return mapped;
    };
    defer wasm_artifact.deinit();

    if (wasm_artifact.payload.buffers.items.len != 1) return error.InvalidArtifact;
    if (wasm_artifact.payload.buffers.items[0].format != .webassembly_module) {
        return error.InvalidArtifact;
    }
    const Math = wasm_backend_mod.emission.math;
    var functions: Math.Set = .{};
    for (wasm_artifact.linkage.required_symbols.items) |symbol| {
        if (std.meta.stringToEnum(Math.Function, symbol.name)) |function| functions.add(function);
    }
    const raw = wasm_artifact.payload.buffers.items[0].bytes;
    if (options.wasm_math_section_name) |section_name| {
        return .{ .bytes = try encodeWasmMathModule(allocator, raw, section_name, functions) };
    }
    return .{ .bytes = allocator.dupe(u8, raw) catch return error.OutOfMemory };
}

fn encodeWasmMathModule(
    allocator: Allocator,
    module_bytes: []const u8,
    section_name: []const u8,
    functions: wasm_backend_mod.emission.math.Set,
) EmitError![]u8 {
    if (functions.count() == 0) return allocator.dupe(u8, module_bytes) catch return error.OutOfMemory;
    const wasm_bin = wasm_backend_mod.binary;
    var count = wasm_bin.Count{};
    writeWasmMathSection(&count, section_name, functions) catch return error.InvalidArtifact;
    const length = std.math.add(usize, module_bytes.len, count.len) catch return error.InvalidArtifact;
    const bytes = allocator.alloc(u8, length) catch return error.OutOfMemory;
    errdefer allocator.free(bytes);
    @memcpy(bytes[0..module_bytes.len], module_bytes);
    var out = wasm_bin.Fixed.init(bytes[module_bytes.len..]);
    writeWasmMathSection(&out, section_name, functions) catch return error.InvalidArtifact;
    _ = out.finish() catch return error.InvalidArtifact;
    return bytes;
}

fn writeWasmMathSection(
    out: anytype,
    section_name: []const u8,
    functions: wasm_backend_mod.emission.math.Set,
) !void {
    const wasm_bin = wasm_backend_mod.binary;
    var body = wasm_bin.Count{};
    try wasm_bin.writeName(&body, section_name);
    try body.writeAll(&.{ 1, functions.bits });
    try body.writeAll(library_mod.coremath_commit);
    try out.writeByte(0);
    try wasm_bin.writeUleb(out, body.len);
    try wasm_bin.writeName(out, section_name);
    try out.writeAll(&.{ 1, functions.bits });
    try out.writeAll(library_mod.coremath_commit);
}

fn cpuCompileRefusal(
    err: anyerror,
    failure: ?*EmitFailure,
    captured: *const ir.diagnostics.CaptureBuffer,
) EmitError {
    const mapped = cpuCompileError(err);
    const report = failure orelse return mapped;
    for (captured.diagnostics.items) |diagnostic| {
        if (diagnostic.severity != .err) continue;
        report.cause = passes.PassCause.of(.{
            .err = mapped,
            .operation = diagnostic.operation,
            .message = diagnostic.message,
        });
        return mapped;
    }
    return mapped;
}

pub fn cpuCompileError(err: anyerror) EmitError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.UnsupportedArchitecture, error.UnsupportedOperation => error.UnsupportedOperation,
        else => error.CompilationFailed,
    };
}

pub fn wasmCompileError(err: anyerror) EmitError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.UnsupportedArchitecture, error.UnsupportedOperation => error.UnsupportedOperation,
        else => error.CompilationFailed,
    };
}

fn compileSetupError(err: anyerror) EmitError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => error.CompilationFailed,
    };
}

fn lowerModuleForFormat(
    allocator: Allocator,
    module: *ir.Operation,
    format: gpu_abi.ArtifactFormat,
    failure: ?*EmitFailure,
) EmitError!void {
    switch (format) {
        .cuda_ptx, .cuda_cubin => try lowerModuleToTarget(allocator, module, .nvptx, failure),
        .vulkan_spirv => try lowerModuleToTarget(allocator, module, .spirv, failure),
        else => {},
    }
}

fn lowerModuleToTarget(
    allocator: Allocator,
    module: *ir.Operation,
    target_lowering: lowering.TargetLowering,
    emit_failure: ?*EmitFailure,
) EmitError!void {
    const ctx = module.getContext();
    if (!ctx.isFrozen()) {
        registration.registerTargetDialects(ctx) catch |err| return targetRegistrationError(err);
    }

    var pm = passes.PassManager.init(allocator);
    defer pm.deinit();
    pm.enableVerifier();
    lowering.addTargetLoweringPipeline(
        &pm,
        target_lowering,
    ) catch |err| return targetRegistrationError(err);
    switch (pm.run(module, ctx)) {
        .success => {},
        .failure => |failure| {
            lowering.recordPassFailure(
                module,
                &pm,
                failure,
                lowering.target_lowering_pipeline_name,
                if (emit_failure) |report| &report.cause else null,
            );
            return error.CompilationFailed;
        },
    }
}

pub fn lowerKernelHostLoop(
    allocator: Allocator,
    module: *ir.Operation,
    options: cpu.LowerOptions,
) gpu_abi.Error!*ir.Operation {
    return cpu.lowerKernelToHostLoop(allocator, module, options);
}

pub fn parseSource(
    self: *ParsedModule,
    allocator: Allocator,
    limits: ir.Context.Limits,
    source: []const u8,
    arithmetic: ?ArithmeticPolicy,
    lower_to_spirv: bool,
) anyerror!void {
    self.ctx = try ir.Context.init(allocator, limits);
    errdefer self.ctx.deinit(allocator);
    self.ctx.arithmetic_policy = arithmetic orelse default_fixture_arithmetic;
    try registration.prepareCompilationDialects(&self.ctx);
    self.module = try ir.parse.operation(&self.ctx, source);
    errdefer self.module.erase();
    if (arithmetic == null) {
        var has_stage = false;
        var has_kernel = false;
        if (self.module.getRegion(0)) |region| if (region.getEntryBlock()) |block| {
            var ops = block.getOperations();
            while (ops.next()) |entry| {
                if (dialects.gpu.stage.stageOf(entry) != null) has_stage = true;
                if (entry.getAttr("kernel") != null) has_kernel = true;
            }
        };
        if (has_stage and !has_kernel) {
            self.ctx.arithmetic_policy.shader = .target_native_stage;
        }
    }
    try ir.verifyOperation(self.module, .{});
    if (lower_to_spirv) {
        try lowerModuleToTarget(allocator, self.module, .spirv, null);
    }
}

fn inspectModuleEntries(
    allocator: Allocator,
    module: *ir.Operation,
    stage_push_extent: u32,
) StageError![]ModuleEntry {
    const region = module.getRegion(0) orelse return &.{};
    const block = region.getEntryBlock() orelse return &.{};
    var list: std.ArrayListUnmanaged(ModuleEntry) = .empty;
    errdefer {
        for (list.items) |entry| allocator.free(entry.name);
        list.deinit(allocator);
    }
    const native_spirv = std.mem.eql(u8, module.name.name, spirv.SpirvDialect.ModuleOp.operation_name);
    var ops = block.getOperations();
    while (ops.next()) |op| {
        if (native_spirv) {
            if (!std.mem.eql(u8, op.name.name, spirv.SpirvDialect.FuncOp.operation_name)) continue;
            const func = spirv.SpirvDialect.FuncOp{ .op = op };
            const model = func.getExecutionModel() orelse continue;
            const kind: ModuleEntryKind = switch (model) {
                .vertex => .vertex,
                .fragment => .fragment,
                .gl_compute => .kernel,
            };
            const name_attr = op.getAttrAs(ir.Attribute.DialectAttr, "sym_name") orelse continue;
            const owned = allocator.dupe(u8, name_attr.payload) catch return error.OutOfMemory;
            errdefer allocator.free(owned);
            list.append(allocator, .{
                .name = owned,
                .kind = kind,
                .push_bytes = if (kind == .kernel) 0 else stage_push_extent,
            }) catch return error.OutOfMemory;
            continue;
        }
        if (!std.mem.eql(u8, op.name.name, FuncDialect.FuncOp.operation_name) and
            !std.mem.eql(u8, op.name.name, dialects.gpu.GpuDialect.FuncOp.operation_name)) continue;
        const func = FuncDialect.FuncOp{ .op = op };
        const name = func.getName() orelse continue;
        if (dialects.gpu.stage.stageOf(op)) |stage_kind| {
            const owned = allocator.dupe(u8, name) catch return error.OutOfMemory;
            errdefer allocator.free(owned);
            list.append(allocator, .{
                .name = owned,
                .kind = switch (stage_kind) {
                    .vertex => .vertex,
                    .fragment => .fragment,
                },
                .push_bytes = stage_push_extent,
            }) catch return error.OutOfMemory;
        } else if (op.getAttr("kernel") != null) {
            const owned = allocator.dupe(u8, name) catch return error.OutOfMemory;
            errdefer allocator.free(owned);
            const shape = (dialects.gpu.kernel.shapeOf(op) catch return error.InvalidModule) orelse
                dialects.gpu.kernel.unit_shape;
            var scalar_bytes: u32 = 0;
            const entry_block = func.getEntryBlock();
            for (entry_block.arguments.items) |arg| {
                if (memrefElementDType(arg.type) == null) {
                    const kind = dialects.arith.scalarKindFromType(arg.type);
                    const width_bytes: u32 = if (kind) |k|
                        @intCast(@max(@as(usize, 4), dialects.arith.scalarBitWidth(k) / 8))
                    else
                        4;
                    scalar_bytes += width_bytes;
                }
            }
            list.append(allocator, .{
                .name = owned,
                .kind = .kernel,
                .workgroup = shape,
                .push_bytes = scalar_bytes,
            }) catch return error.OutOfMemory;
        }
    }
    return list.toOwnedSlice(allocator) catch return error.OutOfMemory;
}

fn recordStageRefusal(
    options_failure: ?*EmitFailure,
    options_stage_refusal: ?*StageRefusal,
    refused: StageRefusal,
    err: anyerror,
) void {
    if (options_stage_refusal) |slot| slot.* = refused;
    const report = options_failure orelse return;
    if (report.cause != null) return;
    var buf: [160]u8 = undefined;
    const message = if (refused.helper.len != 0)
        std.fmt.bufPrint(&buf, "{s}: helper {s}", .{ @errorName(err), refused.helper }) catch @errorName(err)
    else
        @errorName(err);
    var cause = passes.PassCause.named(err, message);
    if (refused.operation.len != 0) cause.operation_name = .of(refused.operation);
    report.cause = cause;
}

pub fn compileHostObject(
    allocator: Allocator,
    module: *ir.Operation,
    options: HostObjectOptions,
) StageError![]u8 {
    if (options.failure) |report| report.* = .{};
    if (options.stage_refusal) |slot| slot.* = .{};

    var has_stages = false;
    var kernel_names: std.ArrayListUnmanaged([]const u8) = .empty;
    defer kernel_names.deinit(allocator);
    if (module.getRegion(0)) |region| if (region.getEntryBlock()) |block| {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            if (dialects.gpu.stage.stageOf(op) != null) {
                has_stages = true;
            } else if (op.getAttr("kernel") != null) {
                const name = (FuncDialect.FuncOp{ .op = op }).getName() orelse return error.InvalidModule;
                if (options.entries) |wanted| {
                    var found = false;
                    for (wanted) |entry_name| {
                        if (std.mem.eql(u8, entry_name, name)) {
                            found = true;
                            break;
                        }
                    }
                    if (!found) continue;
                }
                kernel_names.append(allocator, name) catch return error.OutOfMemory;
            }
        }
    };

    var stage_refusal: StageRefusal = .{};
    const host = if (has_stages)
        cpu.lowerStagesToHost(allocator, module, &stage_refusal) catch |err| {
            if (options.failure) |report| {
                report.stage = .lower;
                report.stage_present = true;
            }
            recordStageRefusal(options.failure, options.stage_refusal, stage_refusal, err);
            return mapStageHostError(err);
        }
    else
        (dialects.BuiltinDialect.ModuleOp.create(module.context, module.location) catch |err|
            return compileSetupError(err)).op;
    defer host.erase();

    const into = ir.inspection.moduleBodyBlock(host) orelse return error.InvalidModule;
    for (kernel_names.items) |kernel_name| {
        const one = cpu.lowerKernelToHostLoop(allocator, module, .{
            .entry_name = kernel_name,
            .vector_width = options.cpu_vector_width,
        }) catch |err| {
            if (options.failure) |report| {
                report.stage = .lower;
                report.stage_present = true;
                if (report.cause == null) {
                    report.cause = passes.PassCause.named(err, @errorName(err));
                }
            }
            return err;
        };
        defer one.erase();
        const from = ir.inspection.moduleBodyBlock(one) orelse return error.InvalidModule;
        var ops = from.getOperations();
        const function = ops.next() orelse return error.InvalidModule;
        std.debug.assert(ops.next() == null);
        function.moveToEnd(into) catch |err| return compileSetupError(err);
    }

    ir.verifyOperation(host, ir.verify.default_options) catch |err| {
        if (options.failure) |report| {
            report.stage = .lower;
            report.stage_present = true;
            if (report.cause == null) {
                report.cause = passes.PassCause.named(err, @errorName(err));
            }
        }
        return error.InvalidArtifact;
    };

    stage_refusal = .{};
    const bytes = cpu.hostObject(allocator, host, &stage_refusal) catch |err| {
        if (options.failure) |report| {
            report.stage = .emit;
            report.stage_present = true;
        }
        recordStageRefusal(options.failure, options.stage_refusal, stage_refusal, err);
        return err;
    };
    return bytes;
}

fn mapStageHostError(err: anyerror) StageError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.UnsupportedStageMemory => error.UnsupportedStageMemory,
        error.UnsupportedHelperSignature => error.UnsupportedHelperSignature,
        error.CallChainTooDeep => error.CallChainTooDeep,
        error.UnsupportedOperation => error.UnsupportedOperation,
        error.InvalidArtifact, error.InvalidModule => error.InvalidArtifact,
        else => error.CompilationFailed,
    };
}

fn mapSpirvStageError(err: spirv.emitter.SpirvCodegenError) StageError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.CapabilityMismatch => error.CapabilityMismatch,
        error.RequirementFactsIncomplete => error.RequirementFactsIncomplete,
        error.RequirementUndischarged => error.RequirementUndischarged,
        error.RecipeBudgetExceeded => error.RecipeBudgetExceeded,
        error.ArithmeticShiftUnsupported => error.ArithmeticShiftUnsupported,
        error.WorkOverflow => error.WorkOverflow,
        error.UnsupportedStageMemory => error.UnsupportedStageMemory,
        error.UnsupportedHelperSignature => error.UnsupportedHelperSignature,
        error.CallChainTooDeep => error.CallChainTooDeep,
        error.UnsupportedOperation,
        error.UnsupportedType,
        error.UnsupportedMask,
        error.UnsupportedAddressSpace,
        error.UnsupportedControlFlow,
        error.UnsupportedFunctionSignature,
        => error.UnsupportedOperation,
        error.InvalidModule,
        error.MissingFunctionName,
        error.MissingKernelAttribute,
        error.MissingValue,
        error.MissingAttribute,
        error.InvalidMemrefType,
        error.WorkgroupShapeMixed,
        error.InvalidWorkgroupShape,
        => error.InvalidArtifact,
    };
}

pub fn emitModuleTarget(
    allocator: Allocator,
    profile: gpu_abi.TargetProfile,
    module: *ir.Operation,
    options: ModuleEmitOptions,
) StageError!ModuleManifest {
    if (options.failure) |report| report.* = .{};
    if (options.stage_refusal) |slot| slot.* = .{};
    try requireCompiledProfile(profile, options.failure);

    const native_spirv = std.mem.eql(u8, module.name.name, spirv.SpirvDialect.ModuleOp.operation_name);
    const push_extent: u32 = if (native_spirv)
        0
    else
        dialects.gpu.stage.pushExtent(module) orelse return error.InvalidArtifact;
    const entries = try inspectModuleEntries(allocator, module, push_extent);
    errdefer {
        for (entries) |entry| allocator.free(entry.name);
        if (entries.len != 0) allocator.free(entries);
    }

    const refusal = if (options.failure) |report| &report.refusal else null;
    const cause = if (options.failure) |report| &report.cause else null;
    var stage: EmitStage = .lower;

    switch (profile.artifact_format) {
        .vulkan_spirv => {
            const should_clone = !native_spirv and !options.prelowered and !options.in_place;
            const target_module = if (should_clone)
                module.clone() catch |err| return compileSetupError(err)
            else
                module;
            defer if (should_clone) target_module.erase();
            if (!native_spirv and !options.prelowered) {
                lowerModuleToTarget(allocator, target_module, .spirv, options.failure) catch |err| {
                    if (options.failure) |report| {
                        report.stage = stage;
                        report.stage_present = true;
                    }
                    return err;
                };
            }
            stage = .emit;
            var codegen = spirv.emitter.SpirvCodegen.init(allocator);
            defer codegen.deinit();
            codegen.limits = options.limits;
            codegen.float_controls = options.float_controls;
            codegen.refusal = refusal;
            const words = codegen.emitModuleWordsRecording(allocator, target_module, cause) catch |err| {
                if (options.failure) |report| {
                    report.stage = stage;
                    report.stage_present = true;
                }
                return mapSpirvStageError(err);
            };
            return .{
                .backend = profile.backend_kind,
                .format = profile.artifact_format,
                .entries = entries,
                .push_extent = push_extent,
                .float_controls = codegen.effective_float_controls,
                .payload = .{ .words_u32 = words },
            };
        },
        .metal_msl => {
            stage = .emit;
            if (options.stage_entries) |stage_entries| {
                const text = metal.msl.emitMslRenderRecording(
                    allocator,
                    module,
                    stage_entries,
                    refusal,
                    cause,
                ) catch |err| {
                    if (options.failure) |report| {
                        report.stage = stage;
                        report.stage_present = true;
                    }
                    return err;
                };
                return .{
                    .backend = profile.backend_kind,
                    .format = profile.artifact_format,
                    .entries = entries,
                    .push_extent = push_extent,
                    .float_controls = options.float_controls orelse .{},
                    .payload = .{ .text = text },
                };
            }
            if (entries.len != 1 or entries[0].kind != .kernel) return error.InvalidArtifact;
            var single = try emitTarget(allocator, profile, module, .{
                .entry_name = entries[0].name,
                .options = .{ .float_controls = options.float_controls },
                .failure = options.failure,
            });
            const payload = single.payload;
            single.payload = .none;
            single.deinit(allocator);
            return .{
                .backend = profile.backend_kind,
                .format = profile.artifact_format,
                .entries = entries,
                .push_extent = push_extent,
                .float_controls = options.float_controls orelse .{},
                .payload = payload,
            };
        },
        .cpu_object => {
            const bytes = try compileHostObject(allocator, module, .{
                .cpu_vector_width = options.cpu_vector_width,
                .failure = options.failure,
                .stage_refusal = options.stage_refusal,
            });
            return .{
                .backend = profile.backend_kind,
                .format = profile.artifact_format,
                .entries = entries,
                .push_extent = push_extent,
                .payload = .{ .bytes = bytes },
            };
        },
        .cuda_cubin, .cuda_ptx, .metal_agx, .webgpu_wgsl, .cpu_machine_code, .webassembly_module => {
            if (entries.len != 1 or entries[0].kind != .kernel) return error.InvalidArtifact;
            const single_request: EmitRequest = .{
                .entry_name = entries[0].name,
                .options = .{
                    .cpu_vector_width = options.cpu_vector_width,
                    .float_controls = options.float_controls,
                },
                .failure = options.failure,
            };
            var single = if (options.in_place) blk: {
                var single_stage: EmitStage = .lower;
                break :blk compileModule(
                    allocator,
                    allocator,
                    profile,
                    module,
                    single_request,
                    &single_stage,
                    null,
                ) catch |err| {
                    if (options.failure) |report| {
                        report.stage = single_stage;
                        report.stage_present = true;
                    }
                    return err;
                };
            } else try emitTarget(allocator, profile, module, single_request);
            const payload = single.payload;
            single.payload = .none;
            single.deinit(allocator);
            return .{
                .backend = profile.backend_kind,
                .format = profile.artifact_format,
                .entries = entries,
                .push_extent = push_extent,
                .float_controls = options.float_controls orelse .{},
                .payload = payload,
            };
        },
        .metal_metallib, .external => unreachable,
    }
}

pub fn compileStages(
    allocator: Allocator,
    source: []const u8,
    entries: StageEntries,
    options: StageCompileOptions,
) anyerror!StageBundle {
    var parsed: ParsedModule = undefined;
    try parseSource(&parsed, allocator, options.limits, source, options.arithmetic orelse default_stage_arithmetic, false);
    defer parsed.deinit(allocator);

    const push_extent = dialects.gpu.stage.pushExtent(parsed.module) orelse return error.InvalidArtifact;

    var spirv_manifest = try emitModuleTarget(
        allocator,
        gpu_abi.TargetProfile.offline(.vulkan, .vulkan_spirv),
        parsed.module,
        .{ .failure = options.failure },
    );
    const spirv_words = spirv_manifest.payload.words_u32;
    spirv_manifest.payload = .none;
    spirv_manifest.deinit(allocator);
    errdefer allocator.free(spirv_words);
    std.debug.assert(spirv_words.len > 5);
    std.debug.assert(spirv_words[0] == spirv_magic);

    var msl_manifest = try emitModuleTarget(
        allocator,
        gpu_abi.TargetProfile.offline(.metal, .metal_msl),
        parsed.module,
        .{ .stage_entries = entries, .failure = options.failure },
    );
    const msl_text = msl_manifest.payload.text;
    msl_manifest.payload = .none;
    msl_manifest.deinit(allocator);
    errdefer allocator.free(msl_text);

    const object_bytes = try compileHostObject(allocator, parsed.module, .{
        .failure = options.failure,
        .stage_refusal = options.stage_refusal,
    });
    std.debug.assert(object_bytes.len > 0);
    return .{
        .spirv = spirv_words,
        .msl = msl_text,
        .object = object_bytes,
        .push_extent = push_extent,
    };
}

pub fn compileSourceModule(
    allocator: Allocator,
    profile: gpu_abi.TargetProfile,
    source: []const u8,
    options: ModuleEmitOptions,
    limits: ir.Context.Limits,
    arithmetic: ?ArithmeticPolicy,
) anyerror!ModuleManifest {
    var parsed: ParsedModule = undefined;
    try parseSource(&parsed, allocator, limits, source, arithmetic, false);
    defer parsed.deinit(allocator);
    return emitModuleTarget(allocator, profile, parsed.module, options);
}

fn targetRegistrationError(err: anyerror) EmitError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => error.CompilationFailed,
    };
}

fn buildSimpleCopyKernelModule(ctx: *ir.Context, entry_name: []const u8) !*ir.Operation {
    try registration.prepareCompilationDialects(ctx);
    const module = try dialects.BuiltinDialect.ModuleOp.create(ctx, .unknown);
    errdefer module.op.erase();
    const i32_type = try ArithDialect.getScalarType(ctx, .i32);
    const buf_type = try MemrefDialect.getMemrefTypeDynamic(ctx, i32_type, .device);
    var func = try FuncDialect.FuncOp.createKernel(ctx, .unknown, entry_name, &.{ buf_type, buf_type });
    try module.getBodyBlock().addOperation(func.op);
    const block = func.getEntryBlock();
    const tid = try dialects.gpu.GpuDialect.ThreadIdxOp.create(ctx, .unknown, .x);
    try block.addOperation(tid.op);
    const val = try MemrefDialect.LoadOp.create(ctx, .unknown, func.getArgument(0), tid.getResult(), i32_type);
    try block.addOperation(val.op);
    const store = try MemrefDialect.StoreOp.create(ctx, .unknown, val.getResult(), func.getArgument(1), tid.getResult());
    try block.addOperation(store.op);
    const ret = try FuncDialect.ReturnOp.create(ctx, .unknown, &.{});
    try block.addOperation(ret.op);
    try ir.verifyOperation(module.op, .{});
    return module.op;
}
