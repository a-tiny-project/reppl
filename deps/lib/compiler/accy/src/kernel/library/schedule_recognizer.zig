const std = @import("std");
const choir = @import("choir");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");

const accy_choir = @import("accy_choir");
const artifact_model = @import("../../artifact/model/root.zig");
const kernel_model = @import("accy_kernel_model");
const preparation = @import("../../preparation/root.zig");
const target_product = @import("../../target/root.zig");

const ir = choir.ir;
const dialect_mod = accy_choir.dialect;
const numeric_proof = choir.backends.gpu.requirements.numeric_proof;
const CompilePlan = artifact_model.compile.CompilePlan;

pub const DimTerm = enum {
    zero,
    one,
    m,
    n,
    k,
    vector_width,
    m_times_k,
    k_times_n,
    m_times_n,
};

pub const AffineAccess = struct {
    batch: DimTerm = .zero,
    row: DimTerm = .zero,
    tile: DimTerm = .zero,
    lane: DimTerm = .zero,
    k: DimTerm = .zero,
    const_offset: i64 = 0,
};

pub const PatternSpec = struct {
    root_op_name: []const u8,
    min_rank: u8 = 2,
    max_rank: u8 = 3,
    lhs_contract_axis: i64 = 1,
    rhs_contract_axis: i64 = 0,
    dtypes: gpu_abi.DTypeSet,
    allow_fused_epilogue: bool = false,
    require_native_cpu: bool = true,
    min_k: u32 = 1,
};

pub const VectorWidthPolicy = union(enum) {
    native_cpu_max,
    fixed: u32,
};

pub const AccumulationOrder = enum {
    in_order_k,
    reassociated,
};

pub const AccumulatorInit = enum {
    zero,
    one,
};

pub const OperandBinding = enum {
    lhs_times_rhs,
    rhs_times_lhs,
};

pub const ScheduleDescriptor = struct {
    name: []const u8,
    version: u32 = 1,
    pattern: PatternSpec,
    vector_width: VectorWidthPolicy = .native_cpu_max,
    allow_truncated_tail: bool = false,
    accumulation_order: AccumulationOrder = .in_order_k,
    accumulator_init: AccumulatorInit = .zero,
    operand_binding: OperandBinding = .lhs_times_rhs,
    lhs_access: AffineAccess,
    rhs_access: AffineAccess,
    out_access: AffineAccess,
};

pub const cpu_vector_dot_descriptor = ScheduleDescriptor{
    .name = "accy.library.schedule.cpu_vector_dot",
    .version = 1,
    .pattern = .{
        .root_op_name = dialect_mod.AccyDialect.DotGeneralOp.operation_name,
        .min_rank = 2,
        .max_rank = 3,
        .lhs_contract_axis = 1,
        .rhs_contract_axis = 0,
        .dtypes = gpu_abi.DTypeSet.init(&.{ .f32, .i32, .u32, .i64, .u64 }),
        .allow_fused_epilogue = false,
        .require_native_cpu = true,
        .min_k = 1,
    },
    .vector_width = .native_cpu_max,
    .allow_truncated_tail = false,
    .accumulation_order = .in_order_k,
    .accumulator_init = .zero,
    .operand_binding = .lhs_times_rhs,
    .lhs_access = .{
        .batch = .m_times_k,
        .row = .k,
        .k = .one,
    },
    .rhs_access = .{
        .batch = .k_times_n,
        .tile = .vector_width,
        .lane = .one,
        .k = .n,
    },
    .out_access = .{
        .batch = .m_times_n,
        .row = .n,
        .tile = .vector_width,
        .lane = .one,
    },
};

pub const default_descriptors = [_]ScheduleDescriptor{
    cpu_vector_dot_descriptor,
};

pub const RefusalReason = enum {
    unsupported_format,
    unsupported_vector_width,
    index_domain_overflow,
    numeric_policy_violation,
    numeric_proof_incompatible,
    smt_output_coverage_failed,
    smt_output_aliasing_or_oob,
    smt_operand_address_mismatch,
    smt_step_equivalence_failed,
    smt_unknown_or_budget,
};

pub const VerificationReceipt = struct {
    descriptor_name: []const u8,
    descriptor_version: u32,
    vector_width: u32,
    tiles_n: u32,
    work_item_count: u64,
    bit_width: u32,
    obligations_checked: u32,
    numeric_proof_checked: bool,
    smt_clauses: usize,
    smt_conflicts: usize,
    recognize_ns: u64,
    numeric_proof_ns: u64,
    smt_verify_ns: u64,
    total_verify_ns: u64,
};

pub const VerificationOutcome = union(enum) {
    verified: VerificationReceipt,
    refused: RefusalReason,
};

pub const Report = struct {
    attempted_count: usize = 0,
    matched_count: usize = 0,
    verified_count: usize = 0,
    refused_count: usize = 0,
    last_receipt: ?VerificationReceipt = null,
    last_refusal: ?RefusalReason = null,
    total_recognize_ns: u64 = 0,
    total_numeric_proof_ns: u64 = 0,
    total_smt_verify_ns: u64 = 0,
    total_lower_ns: u64 = 0,
};

pub const Verifier = struct {
    context: ?*anyopaque = null,
    verify: *const fn (
        context: ?*anyopaque,
        allocator: std.mem.Allocator,
        candidate: DotCandidate,
        conflict_budget: usize,
    ) anyerror!SmtResult,
};

pub const Options = struct {
    verifier: Verifier,
    descriptors: []const ScheduleDescriptor = &default_descriptors,
    smt_conflict_budget: usize = 16384,
    report: ?*Report = null,
};

pub const DotCandidate = struct {
    descriptor: *const ScheduleDescriptor,
    dims: preparation.kernelization.DotGeneralStaticDims,
    dtype: gpu_abi.DType,
    format: gpu_abi.ArtifactFormat,
    vector_width: u32,
    tiles_n: u32,
    arithmetic_policy: choir.product.recipe.ArithmeticPolicy,
    root_op: ?*ir.Operation = null,
    root_module: ?*ir.Operation = null,
};

pub fn resolveVectorWidth(
    descriptor: *const ScheduleDescriptor,
    format: gpu_abi.ArtifactFormat,
    dtype: gpu_abi.DType,
    cols: u32,
) ?u32 {
    const vector_bytes = target_product.nativeCpuVectorBytes(format) orelse return null;
    const elem_bytes: u32 = @intCast(dtype.sizeOf());
    if (elem_bytes == 0 or vector_bytes < elem_bytes * 2) return null;
    const max_lanes = vector_bytes / elem_bytes;
    switch (descriptor.vector_width) {
        .fixed => |requested| return requested,
        .native_cpu_max => {
            if (cols < 2) return null;
            var width: u32 = largestPowerOfTwoAtMost(@min(cols, max_lanes));
            while (width >= 2) : (width >>= 1) {
                if (descriptor.allow_truncated_tail or cols % width == 0) {
                    if (vectorTypeSupported(width, dtype)) return width;
                }
            }
            return null;
        },
    }
}

fn vectorTypeSupported(width: u32, dtype: gpu_abi.DType) bool {
    const scalar_name = dtypeScalarTypeName(dtype) orelse return false;
    return choir.dialects.arith.vectorTypeNameForElement(width, scalar_name) != null;
}

fn dtypeScalarTypeName(dtype: gpu_abi.DType) ?[]const u8 {
    return switch (dtype) {
        .f32 => "arith.f32",
        .f64 => "arith.f64",
        .i32 => "arith.i32",
        .u32 => "arith.u32",
        .i64 => "arith.i64",
        .u64 => "arith.u64",
        else => null,
    };
}

fn largestPowerOfTwoAtMost(n: u32) u32 {
    if (n == 0) return 0;
    return @as(u32, 1) << @intCast(31 - @clz(n));
}

pub fn matchDotDescriptor(
    descriptor: *const ScheduleDescriptor,
    format: gpu_abi.ArtifactFormat,
    outline: preparation.kernelization.product.KernelOutline,
    work: preparation.schedule.ScheduleWorkItem,
    buffer_plan: *const preparation.bufferization.BufferPlanAnalysis,
    root_module: *ir.Operation,
) ?DotCandidate {
    if (descriptor.pattern.require_native_cpu and !format.isNativeCpu()) return null;
    if (work.kind != .dot_general or work.ops.len == 0) return null;
    if (!descriptor.pattern.allow_fused_epilogue and work.ops.len != 1) return null;
    if (!std.mem.eql(u8, work.ops[0].name.name, descriptor.pattern.root_op_name)) return null;
    const desc = preparation.kernelization.dotGeneralDescriptionForWork(
        outline,
        work,
        buffer_plan,
    ) catch return null;
    if (desc.input_dtype != desc.output_dtype) return null;
    if (!descriptor.pattern.dtypes.contains(desc.input_dtype)) return null;
    const rank: u8 = if (desc.dims.batch > 1) 3 else 2;
    if (rank < descriptor.pattern.min_rank or rank > descriptor.pattern.max_rank) return null;
    if (desc.dims.k < descriptor.pattern.min_k) return null;
    if (descriptor.pattern.lhs_contract_axis != 1 or descriptor.pattern.rhs_contract_axis != 0) {
        return null;
    }
    const vector_width = resolveVectorWidth(
        descriptor,
        format,
        desc.input_dtype,
        desc.dims.n,
    ) orelse return null;
    const tiles_n = if (vector_width == 0) 0 else desc.dims.n / vector_width;
    return .{
        .descriptor = descriptor,
        .dims = desc.dims,
        .dtype = desc.input_dtype,
        .format = format,
        .vector_width = vector_width,
        .tiles_n = tiles_n,
        .arithmetic_policy = root_module.context.arithmetic_policy,
        .root_op = work.ops[0],
        .root_module = root_module,
    };
}

pub fn verifyCandidate(
    allocator: std.mem.Allocator,
    candidate: DotCandidate,
    verifier: Verifier,
    smt_conflict_budget: usize,
) !VerificationOutcome {
    const start_ns = choir.work.parallel.nowNanos(null);

    const numeric_start = choir.work.parallel.nowNanos(null);
    if (try verifyNumericPreconditions(allocator, candidate)) |refusal| {
        return .{ .refused = refusal };
    }
    const numeric_end = choir.work.parallel.nowNanos(null);

    const smt_start = choir.work.parallel.nowNanos(null);
    const smt_result = try verifier.verify(verifier.context, allocator, candidate, smt_conflict_budget);
    const smt_end = choir.work.parallel.nowNanos(null);

    return switch (smt_result) {
        .refused => |reason| .{ .refused = reason },
        .proved => |stats| .{
            .verified = .{
                .descriptor_name = candidate.descriptor.name,
                .descriptor_version = candidate.descriptor.version,
                .vector_width = candidate.vector_width,
                .tiles_n = candidate.tiles_n,
                .work_item_count = @as(u64, candidate.dims.batch) *
                    @as(u64, candidate.dims.m) *
                    @as(u64, candidate.tiles_n),
                .bit_width = stats.bit_width,
                .obligations_checked = stats.obligations_checked,
                .numeric_proof_checked = true,
                .smt_clauses = stats.clauses,
                .smt_conflicts = stats.conflicts,
                .recognize_ns = 0,
                .numeric_proof_ns = elapsedNs(numeric_start, numeric_end),
                .smt_verify_ns = elapsedNs(smt_start, smt_end),
                .total_verify_ns = elapsedNs(start_ns, smt_end),
            },
        },
    };
}

fn verifyNumericPreconditions(
    allocator: std.mem.Allocator,
    candidate: DotCandidate,
) !?RefusalReason {
    if (!candidate.format.isNativeCpu()) return .unsupported_format;
    const vector_bytes = target_product.nativeCpuVectorBytes(candidate.format) orelse
        return .unsupported_vector_width;
    const elem_bytes: u32 = @intCast(candidate.dtype.sizeOf());
    const v = candidate.vector_width;
    if (v < 2 or (v & (v - 1)) != 0) return .unsupported_vector_width;
    const total_vec_bytes = std.math.mul(u32, v, elem_bytes) catch return .unsupported_vector_width;
    if (total_vec_bytes > vector_bytes) return .unsupported_vector_width;
    if (!vectorTypeSupported(v, candidate.dtype)) return .unsupported_vector_width;

    const dims = candidate.dims;
    if (dims.batch == 0 or dims.m == 0 or dims.n == 0 or dims.k == 0) {
        return .index_domain_overflow;
    }

    const index_bits = preparation.target.indexBits(candidate.format);
    const max_index: u64 = if (index_bits == 32) std.math.maxInt(u32) else std.math.maxInt(i64);
    const b: u64 = dims.batch;
    const m: u64 = dims.m;
    const n: u64 = dims.n;
    const k: u64 = dims.k;

    const lhs_elems = checkedMul3(b, m, k) orelse return .index_domain_overflow;
    const rhs_elems = checkedMul3(b, k, n) orelse return .index_domain_overflow;
    const out_elems = checkedMul3(b, m, n) orelse return .index_domain_overflow;
    if (lhs_elems > max_index or rhs_elems > max_index or out_elems > max_index) {
        return .index_domain_overflow;
    }

    const index_range = numeric_proof.ranges.Integer{
        .lower = 0,
        .upper = @intCast(@max(lhs_elems, @max(rhs_elems, out_elems)) - 1),
    };
    const index_type = numeric_proof.ranges.IntegerType{
        .bits = index_bits,
        .signed = index_bits == 64,
    };
    if (!index_range.fits(index_type) or !index_range.withinExtent(max_index)) {
        return .index_domain_overflow;
    }

    if (candidate.dtype.isFloat()) {
        if (candidate.arithmetic_policy.f32_basic == .strict or candidate.dtype == .f64) {
            if (candidate.descriptor.accumulation_order != .in_order_k) {
                return .numeric_policy_violation;
            }
        }
    } else if (candidate.descriptor.accumulation_order != .in_order_k) {
        return .numeric_policy_violation;
    }

    if (candidate.root_module) |module_op| {
        if (candidate.root_op) |op| {
            var analysis = preparation.requirements.Analysis.init(allocator, module_op) catch
                return .numeric_proof_incompatible;
            defer analysis.deinit();
            if (analysis.proofFor(op) != null) return .numeric_proof_incompatible;
            for (op.results.items) |*result| {
                if (analysis.isInterior(result)) return .numeric_proof_incompatible;
            }
        }
    }

    return null;
}

pub const SmtProofStats = struct {
    bit_width: u32,
    obligations_checked: u32,
    clauses: usize,
    conflicts: usize,
};

pub const SmtResult = union(enum) {
    proved: SmtProofStats,
    refused: RefusalReason,
};

fn checkedMul3(a: u64, b: u64, c: u64) ?u64 {
    const ab = std.math.mul(u64, a, b) catch return null;
    return std.math.mul(u64, ab, c) catch return null;
}

fn elapsedNs(start: i128, end: i128) u64 {
    if (end <= start) return 0;
    const diff = end - start;
    if (diff > std.math.maxInt(u64)) return std.math.maxInt(u64);
    return @intCast(diff);
}

fn buildVectorDotProgram(
    allocator: std.mem.Allocator,
    entry_name: []const u8,
    candidate: DotCandidate,
) !kernel_model.Program {
    const params = [_]kernel_model.Param{
        kernel_model.dynamicBuffer(candidate.dtype),
        kernel_model.dynamicBuffer(candidate.dtype),
        kernel_model.dynamicBuffer(candidate.dtype),
    };
    var builder = try kernel_model.Builder.init(
        allocator,
        kernel_model.Builder.Limits.standard,
        entry_name,
        &params,
    );
    errdefer builder.deinit();

    const out_buf = builder.argument(0);
    const lhs_buf = builder.argument(1);
    const rhs_buf = builder.argument(2);

    const dims = candidate.dims;
    const v = candidate.vector_width;
    const tiles_n = candidate.tiles_n;

    const work_idx = try builder.globalId(.x);
    const zero_idx = try builder.constantIndex(0);
    const one_idx = try builder.constantIndex(1);
    const k_extent = try builder.constantIndex(dims.k);
    const n_extent = try builder.constantIndex(dims.n);
    const v_extent = try builder.constantIndex(v);
    const tiles_n_extent = try builder.constantIndex(tiles_n);

    const batch_and_in = if (dims.batch == 1) .{ zero_idx, work_idx } else blk: {
        const tiles_mn = try builder.constantIndex(@as(i64, dims.m) * @as(i64, tiles_n));
        const batch_val = try builder.div(work_idx, tiles_mn);
        const batch_base = try builder.mul(batch_val, tiles_mn);
        const in_batch_val = try builder.sub(work_idx, batch_base);
        break :blk .{ batch_val, in_batch_val };
    };
    const batch = batch_and_in[0];
    const in_batch = batch_and_in[1];

    const row = try builder.div(in_batch, tiles_n_extent);
    const row_base = try builder.mul(row, tiles_n_extent);
    const col_tile = try builder.sub(in_batch, row_base);
    const col_base = try builder.mul(col_tile, v_extent);

    const m_extent = try builder.constantIndex(dims.m);
    const batch_row = if (dims.batch == 1) row else try builder.add(try builder.mul(batch, m_extent), row);
    const lhs_row_base = try builder.mul(batch_row, k_extent);
    const rhs_batch_base = if (dims.batch == 1)
        col_base
    else
        try builder.add(
            try builder.mul(batch, try builder.constantIndex(@as(i64, dims.k) * @as(i64, dims.n))),
            col_base,
        );
    const out_offset = try builder.add(try builder.mul(batch_row, n_extent), col_base);

    const zero_scalar = switch (candidate.dtype) {
        .f32 => try builder.constantFloat(.f32, 0.0),
        .f64 => try builder.constantFloat(.f64, 0.0),
        inline .i32, .u32, .i64, .u64 => |int_dtype| try builder.constantInt(int_dtype, 0),
        else => return error.UnsupportedOperation,
    };
    const zero_vec = try builder.splatVector(zero_scalar, v);

    var scope = try builder.forScope(
        zero_idx,
        k_extent,
        one_idx,
        &.{zero_vec},
        &.{zero_vec.valueType()},
    );
    errdefer scope.abort();

    const k_var = scope.inductionVar();
    const acc = scope.iterArg(0) orelse return error.InvalidArtifact;
    const lhs_idx = try builder.add(lhs_row_base, k_var);
    const lhs_scalar = try builder.load(lhs_buf, lhs_idx);
    const lhs_vec = try builder.splatVector(lhs_scalar, v);
    const rhs_idx = try builder.add(rhs_batch_base, try builder.mul(k_var, n_extent));
    const rhs_vec = try builder.loadVector(rhs_buf, rhs_idx, v);
    const prod = try builder.mul(lhs_vec, rhs_vec);
    const next_acc = try builder.add(acc, prod);
    try scope.leave(&.{next_acc});

    const final_acc = scope.result(0) orelse return error.InvalidArtifact;
    try builder.store(final_acc, out_buf, out_offset);
    try builder.return_();

    var program = try builder.finish();
    errdefer program.deinit();
    program.kernelModule().context.arithmetic_policy = candidate.arithmetic_policy;
    return program;
}

pub fn tryCompileVerifiedPlan(
    allocator: std.mem.Allocator,
    target: gpu_abi.TargetProfile,
    outline: preparation.kernelization.product.KernelOutline,
    work: preparation.schedule.ScheduleWorkItem,
    buffer_plan: *const preparation.bufferization.BufferPlanAnalysis,
    root_module: *ir.Operation,
    budget: *preparation.kernelization.product.Budget.Owner,
    lowered: *const preparation.kernelization.LoweredKernel,
    options: *const Options,
    compile_failure: ?*target_product.KernelCompileFailure,
    body_policy: gpu_abi.body.CompilationPolicy,
) target_product.KernelCompileError!?CompilePlan {
    const format = target.artifact_format;
    if (options.report) |report| report.attempted_count += 1;
    if (!format.isNativeCpu()) return null;

    for (options.descriptors) |*descriptor| {
        const rec_start = choir.work.parallel.nowNanos(null);
        const candidate = matchDotDescriptor(
            descriptor,
            format,
            outline,
            work,
            buffer_plan,
            root_module,
        ) orelse continue;
        const rec_end = choir.work.parallel.nowNanos(null);
        const rec_ns = elapsedNs(rec_start, rec_end);
        if (options.report) |report| {
            report.matched_count += 1;
            report.total_recognize_ns += rec_ns;
        }

        const outcome = verifyCandidate(allocator, candidate, options.verifier, options.smt_conflict_budget) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => {
                if (options.report) |report| {
                    report.refused_count += 1;
                    report.last_refusal = .smt_unknown_or_budget;
                }
                continue;
            },
        };
        switch (outcome) {
            .refused => |reason| {
                if (options.report) |report| {
                    report.refused_count += 1;
                    report.last_refusal = reason;
                }
                continue;
            },
            .verified => |receipt_value| {
                var receipt = receipt_value;
                receipt.recognize_ns = rec_ns;
                receipt.total_verify_ns += rec_ns;
                if (options.report) |report| {
                    report.verified_count += 1;
                    report.last_receipt = receipt;
                    report.total_numeric_proof_ns += receipt.numeric_proof_ns;
                    report.total_smt_verify_ns += receipt.smt_verify_ns;
                }

                const lower_start = choir.work.parallel.nowNanos(null);
                const entry_name = std.fmt.allocPrint(
                    allocator,
                    "accy_r22_vec_dot_{s}_{d}x{d}x{d}x{d}_v{d}_w{d}",
                    .{
                        @tagName(candidate.dtype),
                        candidate.dims.batch,
                        candidate.dims.m,
                        candidate.dims.n,
                        candidate.dims.k,
                        candidate.vector_width,
                        work.id,
                    },
                ) catch return error.OutOfMemory;
                errdefer allocator.free(entry_name);

                var program = buildVectorDotProgram(allocator, entry_name, candidate) catch |err| return switch (err) {
                    error.OutOfMemory => error.OutOfMemory,
                    else => error.CompilationFailed,
                };
                defer program.deinit();

                const static_arguments = try gpu_abi.staticArguments(
                    allocator,
                    format,
                    receipt.work_item_count,
                    null,
                );
                errdefer if (static_arguments.len != 0) allocator.free(static_arguments);

                var emit_options = choir.backends.gpu.EmitOptions{
                    .cpu_vector_width = null,
                    .wasm_math_section_name = target_product.wasm_math_section_name,
                };
                emit_options.body_policy = emit_options.body_policy.intersect(body_policy);

                var emit_failure: choir.backends.gpu.EmitFailure = .{};
                var manifest = choir.backends.gpu.emitEncodedTarget(
                    allocator,
                    target,
                    .{
                        .module = program.kernelModule(),
                        .arithmetic = candidate.arithmetic_policy,
                        .working_allocator = budget.bodyAllocator(),
                        .limits = ir.Context.Limits.standard,
                    },
                    .{
                        .entry_name = entry_name,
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
                const lower_end = choir.work.parallel.nowNanos(null);
                if (options.report) |report| {
                    report.total_lower_ns += elapsedNs(lower_start, lower_end);
                }

                const argument_count = try gpu_abi.argumentCount(format, @intCast(program.params().len));
                return .{
                    .entry_name = entry_name,
                    .entry_name_owned = entry_name,
                    .argument_count = argument_count,
                    .payload = payload,
                    .body = body,
                    .lowered_kernel = lowered,
                    .required_features = .{},
                    .required_subgroup = .{},
                    .push_constants = push_constants,
                    .runtime_scalar_argument_count = 0,
                    .static_arguments = static_arguments,
                    .host_loop_element_count = receipt.work_item_count,
                };
            },
        }
    }

    return null;
}

fn buildDotModule(
    allocator: std.mem.Allocator,
    dtype: gpu_abi.DType,
    batch: u32,
    m: u32,
    n: u32,
    k: u32,
) !*accy_choir.SemanticModule {
    var builder = try accy_choir.SemanticBuilder.init(allocator, .standard);
    errdefer builder.deinit();
    const lhs_ty = if (batch == 1)
        try builder.tensor(dtype, &.{ m, k })
    else
        try builder.tensor(dtype, &.{ batch, m, k });
    const rhs_ty = if (batch == 1)
        try builder.tensor(dtype, &.{ k, n })
    else
        try builder.tensor(dtype, &.{ batch, k, n });
    const out_ty = if (batch == 1)
        try builder.tensor(dtype, &.{ m, n })
    else
        try builder.tensor(dtype, &.{ batch, m, n });
    var fb = try builder.beginFunction("r22_dot", &.{ lhs_ty, rhs_ty }, &.{out_ty});
    const out = if (batch == 1)
        try fb.dotGeneral(fb.parameter(0), fb.parameter(1), out_ty, &.{1}, &.{0}, &.{}, &.{})
    else
        try fb.dotGeneral(fb.parameter(0), fb.parameter(1), out_ty, &.{2}, &.{1}, &.{0}, &.{0});
    try fb.return_(&.{out});
    try fb.finish();
    return try builder.finish();
}
