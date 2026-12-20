const std = @import("std");
const gpu = @import("gpu");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");
const artifact_product = @import("../../artifact/root.zig");
const target = @import("../../target/root.zig");
const kernel_model = @import("accy_kernel_model");
const builder = kernel_model.core.builder;
const plan_mod = kernel_model.plan;
const program_mod = @import("../program/root.zig");

pub const Options = struct {
    body_compilation_policy: gpu_abi.body.CompilationPolicy = .{},
    compile_failure: ?*target.KernelCompileFailure = null,
    format: ?gpu_abi.ArtifactFormat = null,
    kernel_plan: plan_mod.Options = .{},
    disable_cpu_vectorization: bool = false,
};

const CompilePlan = struct {
    body: ?gpu_abi.body.CompilationResources = null,
    entry_name: []const u8,
    argument_count: u32,
    payload: gpu.CompilePayload,
    required_features: gpu_abi.Features = .{},
    required_subgroup: gpu_abi.SubgroupRequirements = .{},
    push_constants: gpu_abi.PushConstants = .{},
    runtime_scalar_argument_count: u32 = 0,
    static_arguments: []gpu_abi.ScalarArgument = &.{},

    fn deinit(self: *CompilePlan, allocator: std.mem.Allocator) void {
        if (self.static_arguments.len != 0) allocator.free(self.static_arguments);
        deinitCompilePayload(allocator, self.payload);
        self.* = undefined;
    }
};

pub fn createJob(
    allocator: std.mem.Allocator,
    profile: gpu_abi.TargetProfile,
    program: *program_mod.Program,
    options: Options,
) !*artifact_product.ArtifactJob {
    var artifact_plan = try createPlan(allocator, profile, program, options);
    var plan_owned = true;
    errdefer if (plan_owned) artifact_plan.deinit();

    const artifact_job = try artifact_product.ArtifactJob.init(
        allocator,
        artifact_plan,
    );
    plan_owned = false;
    return artifact_job;
}

pub fn createPlan(
    allocator: std.mem.Allocator,
    profile: gpu_abi.TargetProfile,
    program: *program_mod.Program,
    options: Options,
) !artifact_product.BackendArtifactPlan {
    var authored_plan = try program.createCheckedPlan(allocator, options.kernel_plan);
    defer authored_plan.deinit();

    const format = options.format orelse profile.artifact_format;
    if (format != profile.artifact_format) return error.UnsupportedArtifactFormat;
    if (!profile.mathTierSupported()) return error.CapabilityMismatch;

    const launch_resources = try createLaunchResourcePlan(profile, format, &authored_plan);
    var artifact_plan = artifact_product.BackendArtifactPlan.init(allocator, profile);
    errdefer artifact_plan.deinit();

    var compile_plan = try compilePlan(
        allocator,
        profile,
        &authored_plan,
        program,
        launch_resources,
        options.disable_cpu_vectorization,
        options.compile_failure,
        options.body_compilation_policy,
    );
    defer compile_plan.deinit(allocator);
    const required_dtypes = requiredDTypesForParams(authored_plan.params);
    var compile = try artifact_product.PlannedKernelCompileContract.init(
        allocator,
        .choir_kernel,
        .authored,
        format,
        compile_plan.entry_name,
        compile_plan.argument_count,
        required_dtypes,
        compile_plan.required_features,
        compile_plan.required_subgroup,
        null,
        compile_plan.payload,
    );
    compile.body = compile_plan.body;
    var compile_owned = true;
    errdefer if (compile_owned) compile.deinit(allocator);

    const arguments = try artifact_product.abi.fromTargetParameters(
        allocator,
        format,
        authored_plan.params,
        compile_plan.static_arguments,
    );
    defer allocator.free(arguments);
    const artifact = try createKernelArtifact(
        allocator,
        profile,
        &compile_plan,
        authored_plan.diagnostic_id,
        required_dtypes,
        compile_plan.required_features,
    );

    compile_owned = false;
    try artifact_plan.addStandaloneKernel(artifact, launch_resources, compile, .{
        .runtime_scalar_argument_count = compile_plan.runtime_scalar_argument_count,
        .control_arguments = arguments,
        .static_arguments = compile_plan.static_arguments,
    });
    return artifact_plan;
}

fn requiredDTypesForParams(params: []const builder.Param) gpu_abi.DTypeSet {
    var dtypes: gpu_abi.DTypeSet = .{};
    for (params) |param| {
        switch (param) {
            .scalar => |dtype| dtypes.insert(dtype),
            .buffer => |buffer| dtypes.insert(buffer.dtype),
        }
    }
    return dtypes;
}

fn createLaunchResourcePlan(
    profile: gpu_abi.TargetProfile,
    format: gpu_abi.ArtifactFormat,
    authored_plan: *const plan_mod.Plan,
) gpu.BackendError!artifact_product.LaunchResourcePlan {
    const geometry = launchGeometry(authored_plan);
    try profile.validateLaunchGeometry(geometry);
    const element_count = try launchElementCount(geometry);

    var resources: artifact_product.LaunchResourcePlan = .{
        .format = format,
        .element_count = element_count,
        .geometry = geometry,
        .fixed_threadgroup = true,
        .candidate_count = 1,
    };
    resources.candidates[0] = .{
        .geometry = geometry,
    };
    return resources;
}

fn launchGeometry(authored_plan: *const plan_mod.Plan) gpu_abi.LaunchGeometry {
    return .{
        .grid = authored_plan.launch.grid,
        .threadgroup = authored_plan.launch.block,
    };
}

fn launchElementCount(geometry: gpu_abi.LaunchGeometry) gpu.BackendError!u64 {
    return try geometry.threadCount();
}

fn compilePlan(
    allocator: std.mem.Allocator,
    profile: gpu_abi.TargetProfile,
    authored_plan: *const plan_mod.Plan,
    program: *const program_mod.Program,
    launch_resources: artifact_product.LaunchResourcePlan,
    disable_cpu_vectorization: bool,
    failure: ?*target.KernelCompileFailure,
    body_policy: gpu_abi.body.CompilationPolicy,
) target.KernelCompileError!CompilePlan {
    const format = profile.artifact_format;
    const module = program.kernelModule();
    const required_features = choir.backends.gpu.featureRequirementsForModule(module);
    const required_subgroup = choir.backends.gpu.subgroupRequirementsForModule(module);
    const static_arguments = try gpu_abi.staticArguments(
        allocator,
        format,
        launch_resources.element_count,
        launch_resources.geometry,
    );
    errdefer if (static_arguments.len != 0) allocator.free(static_arguments);
    const argument_count = try gpu_abi.argumentCount(format, authored_plan.argument_count);
    var options = compileOptions(format, launch_resources, disable_cpu_vectorization);
    options.body_policy = body_policy;
    options.wasm_math_section_name = target.wasm_math_section_name;
    if (failure) |report| report.* = .{};
    var emit_failure: choir.backends.gpu.EmitFailure = .{};
    var manifest = choir.backends.gpu.emitTarget(
        allocator,
        profile,
        module,
        .{
            .entry_name = authored_plan.entry_name,
            .argument_count = argument_count,
            .options = options,
            .failure = if (failure != null) &emit_failure else null,
        },
    ) catch |err| {
        target.applyEmitFailure(failure, emit_failure);
        return err;
    };
    const payload = manifest.payload;
    const body = manifest.compilation;
    const push_constants = manifest.interface.push_constants;
    manifest.payload = .none;
    manifest.deinit(allocator);
    errdefer deinitCompilePayload(allocator, payload);
    return .{
        .entry_name = authored_plan.entry_name,
        .argument_count = argument_count,
        .payload = payload,
        .body = body,
        .required_features = required_features,
        .required_subgroup = required_subgroup,
        .push_constants = push_constants,
        .runtime_scalar_argument_count = try runtimeScalarArgumentCount(authored_plan.params),
        .static_arguments = static_arguments,
    };
}

fn compileOptions(
    format: gpu_abi.ArtifactFormat,
    launch_resources: artifact_product.LaunchResourcePlan,
    disable_cpu_vectorization: bool,
) choir.backends.gpu.EmitOptions {
    var options = choir.backends.gpu.emitOptionsForFormat(format, launch_resources.element_count);
    if (disable_cpu_vectorization) options.cpu_vector_width = null;
    return options;
}

fn runtimeScalarArgumentCount(params: []const builder.Param) gpu.BackendError!u32 {
    var count: u32 = 0;
    for (params) |param| {
        switch (param) {
            .scalar => count = std.math.add(u32, count, 1) catch return error.InvalidArtifact,
            .buffer => {},
        }
    }
    return count;
}

fn createKernelArtifact(
    allocator: std.mem.Allocator,
    profile: gpu_abi.TargetProfile,
    compile_plan: *const CompilePlan,
    diagnostic_id: []const u8,
    required_dtypes: gpu_abi.DTypeSet,
    required_features: gpu_abi.Features,
) gpu.BackendError!gpu.KernelArtifact {
    try profile.validateCompileRequirements(
        profile.artifact_format,
        required_dtypes,
        required_features,
        compile_plan.required_subgroup,
    );
    const manifest = gpu_abi.ArtifactManifest{
        .backend = profile.backend_kind,
        .format = profile.artifact_format,
        .entry_name = compile_plan.entry_name,
        .diagnostic_id = diagnostic_id,
        .argument_count = compile_plan.argument_count,
        .scalar_argument_count = compile_plan.runtime_scalar_argument_count + @as(
            u32,
            @intCast(compile_plan.static_arguments.len),
        ),
        .required_dtypes = required_dtypes,
        .interface = .{
            .features = required_features,
            .subgroup = compile_plan.required_subgroup,
            .push_constants = compile_plan.push_constants,
        },
        .payload = compile_plan.payload,
        .compilation = compile_plan.body,
        .emission = if (compile_plan.body) |body| body.emission else null,
    };
    return try gpu.KernelArtifact.fromManifest(allocator, manifest);
}

fn deinitCompilePayload(allocator: std.mem.Allocator, payload: gpu.CompilePayload) void {
    switch (payload) {
        .bytes => |bytes| allocator.free(@constCast(bytes)),
        .words_u32 => |words| allocator.free(@constCast(words)),
        .text => |text| allocator.free(@constCast(text)),
        .none => {},
    }
}
