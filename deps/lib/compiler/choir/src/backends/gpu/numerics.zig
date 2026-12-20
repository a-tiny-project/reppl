const std = @import("std");
const abi = @import("gpu_abi");
const choir = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
};
const ir = choir.ir;
const arith = choir.dialects.arith;
const Policy = ir.interfaces.effects.ArithmeticPolicy;
const calls = @import("calls.zig");
const library = @import("lower").library;

pub const coremath_binary64 = library.coremath_binary64;

pub const Target = @import("layout.zig").Target;

pub const Admission = union(enum) {
    guaranteed: []const u8,
    hardware: []const u8,
    refused: []const u8,
};

pub fn admission(
    target: Target,
    name: []const u8,
    source_kind: arith.ScalarKind,
    policy: Policy,
    controls: abi.FloatControlFacts,
) Admission {
    std.debug.assert(arith.scalarKindIsFloat(source_kind));
    if (target == .ptx and (source_kind == .f16 or source_kind == .bf16)) {
        if (std.mem.eql(u8, name, "arith.tanh")) return .{ .refused = "unqualified.whole_function" };
        if (std.mem.eql(u8, name, "arith.fma")) return .{ .refused = "unqualified.narrow_fma" };
        if (std.mem.eql(u8, name, "nvptx.atom.global") or
            std.mem.eql(u8, name, "nvptx.atom.shared") or
            std.mem.eql(u8, name, "memref.atomic_rmw") or
            std.mem.eql(u8, name, "gpu.atomic_add"))
        {
            return .{ .refused = "unqualified.narrow_atomic" };
        }
    }
    const kind = if (target == .ptx and (source_kind == .f16 or source_kind == .bf16))
        arith.ScalarKind.f32
    else
        source_kind;
    if (kind == .bf16 or (target == .wgsl and kind == .f16)) {
        return .{ .refused = @tagName(kind) };
    }
    if ((target == .metal or target == .wgsl) and kind == .f64) return .{ .refused = "f64" };
    if (!policy.permitsFloatingValues()) return .{ .refused = "floating_environment" };
    if (policy.shader == .target_native_stage and kind == .f32) {
        _ = floatingOperation(name) orelse return .{ .refused = "unqualified.operation" };
        return .{ .hardware = "explicit target-native stage rules; no numerical guarantee" };
    }
    if (target == .wgsl) {
        if (policy.f32_basic == .strict) return .{ .refused = "unqualified.nearest_even" };
        if (policy.subnormals == .preserve) return .{ .refused = "subnormals.preserve" };
    }

    if (target == .ptx and kind == .f64 and std.mem.eql(u8, name, "arith.round")) {
        return .{ .refused = "unqualified.f64_round" };
    }

    if (target == .ptx and kind == .f32 and std.mem.eql(u8, name, "nvptx.atom.global")) {
        if (policy.subnormals == .preserve) return .{ .refused = "subnormals.preserve" };
        return .{ .hardware = "PTX global f32 atomic add rounds nearest-even and flushes " ++
            "subnormal inputs and results to sign-preserving zero" };
    }

    if (target == .ptx and source_kind == .f32 and std.mem.eql(u8, name, "arith.tf32_round")) {
        return .{ .hardware = "PTX cvt.rna.tf32.f32 / sm_89 TF32 round-to-nearest ties-away" };
    }

    if (target == .ptx and source_kind == .f32 and
        (std.mem.eql(u8, name, "gpu.mma_sync") or std.mem.eql(u8, name, "nvptx.mma.sync")))
    {
        return .{ .hardware = "PTX/SASS sm_80+ mma.sync / HMMA / QMMA tensor-core matrix multiply-accumulate" };
    }

    const classified = floatingOperation(name) orelse return .{ .refused = "unqualified.operation" };
    if (classified == .shader) return .{ .refused = "unqualified.shader_operation" };
    const op: Operation = if (target == .metal and std.mem.eql(u8, name, "gpu.position")) .exact else classified;
    const bitwise_minmax = (target == .metal or target == .spirv or target == .wgsl) and op == .minmax;
    const requirements = requirementsFor(if (bitwise_minmax) .transport else op);
    if (modeRefusal(target, kind, policy, controls, op, requirements)) |reason| return .{ .refused = reason };
    if (op == .transport or bitwise_minmax) return .{ .guaranteed = "bit-preserving transport" };
    if (target == .spirv and (std.mem.eql(u8, name, "arith.fma") or op == .remainder)) {
        if (kind != .f32 or policy.f32_basic == .strict) {
            return .{ .refused = if (op == .remainder)
                "unqualified.exact_remainder"
            else
                "unqualified.fused_fma" };
        }
    }
    const rounding: ?Policy.Rounding = switch (op) {
        .division => policy.division,
        .square_root => policy.square_root,
        else => null,
    };
    var rounded: ?Admission = null;
    if (rounding) |choice| {
        rounded = roundingAdmission(target, kind, op, choice);
        if (rounded) |result| if (result == .refused) return result;
    }
    if (target == .spirv and (std.mem.eql(u8, name, "arith.abs") or
        std.mem.eql(u8, name, "arith.fma") or op == .integral or
        op == .square_root or op == .remainder or op == .transcendental))
    {
        if (op == .transcendental) {
            const result = transcendentalAdmission(target, name, kind, policy);
            if (result == .refused) return result;
        }
        return .{ .refused = "unqualified.special_values" };
    }
    if (target == .metal and requirements.denorm) {
        if (op == .transcendental) {
            const result = transcendentalAdmission(target, name, kind, policy);
            if (result == .refused) return result;
        }
        if (op == .arithmetic and (kind != .f32 or policy.f32_basic == .strict)) {
            return .{ .refused = "unqualified.nearest_even" };
        }
        return .{ .refused = "unqualified.same_sign_flush" };
    }
    if (op == .transcendental) return transcendentalAdmission(target, name, kind, policy);
    if ((target == .metal or target == .wgsl) and op == .arithmetic) {
        if (kind == .f32 and policy.f32_basic == .target_native) {
            return .{ .hardware = "explicit target-native basic f32 rules; no RN or " ++
                "cross-backend equality claim" };
        }
        return .{ .refused = "unqualified.nearest_even" };
    }
    if (rounded) |result| return result;
    if (target == .ptx and kind == .f64 and std.mem.eql(u8, name, "arith.fma")) {
        return .{ .guaranteed = "PTX fma.rn.f64 single rounding nearest-even, no ftz, canonical NaN" };
    }
    return .{ .guaranteed = switch (target) {
        .ptx => "PTX .rn arithmetic, separate mul/add, no ftz; f64 div/sqrt remain .rn",
        .spirv => "DenormPreserve as requested, SignedZeroInfNanPreserve, RoundingModeRTE, " ++
            "NoContraction",
        .metal => "MSL precise functions, fast math disabled, flush permitted",
        .wgsl => "WGSL arithmetic, flush permitted; strict division/sqrt refused",
    } };
}

fn modeRefusal(
    target: Target,
    kind: arith.ScalarKind,
    policy: Policy,
    controls: abi.FloatControlFacts,
    op: Operation,
    requirements: Requirements,
) ?[]const u8 {
    if ((target == .metal or target == .wgsl) and requirements.denorm) {
        if (policy.subnormals == .preserve) return "subnormals.preserve";
    }
    if (target == .spirv) {
        const preserve = floatMode(controls.denorm_preserve, kind);
        const special = floatMode(controls.signed_zero_inf_nan_preserve, kind);
        const rte = floatMode(controls.rounding_rte, kind);
        if (requirements.denorm and policy.subnormals == .preserve and !preserve) return "DenormPreserve";
        if (requirements.special and !special) return "SignedZeroInfNanPreserve";
        if (requirements.rounding and !rte) return "RoundingModeRTE";
        if (policy.subnormals == .preserve and
            (op == .division or op == .square_root or op == .transcendental or
                op == .integral or op == .remainder))
        {
            return "unqualified.subnormal_preservation";
        }
    }
    return null;
}

fn floatMode(widths: abi.FloatControlWidths, kind: arith.ScalarKind) bool {
    return switch (kind) {
        .f16 => widths.f16,
        .f32 => widths.f32,
        .f64 => widths.f64,
        else => unreachable,
    };
}

const ptx_tanh_law = "binary32 tanh via CORE-MATH binary64 exp and RN composition: " ++
    "at most 0.501 ulp; signed zero and subnormals preserved, infinities saturate, canonical NaN";

const ptx_exp_law = "fma.rn.f32 expansion: worst 0.8961 ulp against a binary64 reference over " ++
    "every binary32 on RTX 4090; no faithful or correctly-rounded claim";
const ptx_log_law = "fma.rn.f32 expansion: worst 0.9338 ulp against a binary64 reference over " ++
    "every binary32 on RTX 4090; no faithful or correctly-rounded claim";

fn transcendentalAdmission(
    target: Target,
    name: []const u8,
    kind: arith.ScalarKind,
    policy: Policy,
) Admission {
    if (kind == .f64 and target == .ptx and (std.mem.eql(u8, name, "arith.exp") or std.mem.eql(u8, name, "arith.log"))) {
        return .{ .guaranteed = coremath_binary64 };
    }
    if (policy.library == .correctly_rounded) {
        const covered = if (library.classify(name)) |function| library.covers(function) else false;
        if (kind == .f64 and covered) return .{ .refused = "unqualified.f64_transcendental" };
        return .{ .refused = "library.correctly_rounded" };
    }
    if (kind == .f64) return .{ .refused = "unqualified.f64_transcendental" };
    if (policy.f32_transcendental == .faithful) return .{ .refused = "unqualified.faithful" };
    if (target == .ptx and std.mem.eql(u8, name, "arith.tanh")) return .{ .hardware = ptx_tanh_law };
    if (target == .ptx and std.mem.eql(u8, name, "arith.exp")) return .{ .hardware = ptx_exp_law };
    if (target == .ptx and std.mem.eql(u8, name, "arith.log")) return .{ .hardware = ptx_log_law };
    if (target == .ptx and std.mem.eql(u8, name, "arith.exp2")) {
        return .{
            .hardware = "ex2.approx.f32: at most 2 ulp from the correctly rounded result",
        };
    }
    if (target == .ptx and std.mem.eql(u8, name, "arith.log2")) {
        return .{ .hardware = "lg2.approx.f32: absolute error <= 2^-22 on (0.5,2), relative " ++
            "error <= 2^-22 otherwise" };
    }
    if (target == .ptx and !std.mem.eql(u8, name, "arith.sin") and !std.mem.eql(u8, name, "arith.cos")) {
        return .{ .refused = "unqualified.whole_function" };
    }
    return .{ .hardware = switch (target) {
        .ptx => "native PTX sin/cos.approx at their documented accuracy and range; no faithful claim",
        .spirv => "GLSL.std.450 hardware functions; no faithful claim",
        .metal => "MSL precise functions with fast math disabled; no faithful claim",
        .wgsl => "WGSL builtins at their specified accuracy; no faithful claim",
    } };
}

fn roundingAdmission(
    target: Target,
    kind: arith.ScalarKind,
    op: Operation,
    choice: Policy.Rounding,
) ?Admission {
    if (target == .spirv or target == .wgsl or target == .metal) {
        if (choice == .correctly_rounded) return .{ .refused = switch (op) {
            .division => "division.correctly_rounded",
            .square_root => "square_root.correctly_rounded",
            else => unreachable,
        } };
        return .{ .hardware = "target division/sqrt accuracy; no correctly-rounded claim" };
    }
    if (target == .ptx and kind == .f32 and choice == .approximate) {
        return .{ .hardware = switch (op) {
            .division => "div.approx.f32: <=2 ulp for |denominator| in [2^-126,2^126]; " ++
                "hardware cases outside that range",
            .square_root => "sqrt.approx.f32: relative error <=2^-23 for positive finite " ++
                "operands",
            else => unreachable,
        } };
    }
    return null;
}

const Operation = enum { transport, arithmetic, exact, minmax, integral, remainder, division, square_root, transcendental, derivative, shader };

const Requirements = struct { special: bool = true, denorm: bool = false, rounding: bool = false };

fn requirementsFor(op: Operation) Requirements {
    return switch (op) {
        .transport => .{},
        .exact, .minmax, .integral => .{ .denorm = true },
        else => .{ .denorm = true, .rounding = true },
    };
}

fn floatingOperation(name: []const u8) ?Operation {
    inline for (.{
        "arith.constant",        "spirv.constant",        "arith.bitcast",     "arith.select",
        "arith.splat",           "arith.extract",         "arith.insert",      "memref.load",
        "memref.store",          "memref.copy",           "memref.atomic_cas", "func.call",
        "func.return",           "scf.if",                "scf.for",           "scf.while",
        "scf.yield",             "scf.condition",         "gpu.yield",         "gpu.shfl_sync",
        "spirv.shfl_sync",       "nvptx.shfl.sync",       "nvptx.ld.global",   "nvptx.ld.shared",
        "nvptx.ld.local",        "nvptx.st.global",       "nvptx.st.shared",   "nvptx.st.local",
        "nvptx.atom.global.cas", "nvptx.atom.shared.cas", "gpu.atomic_load",   "gpu.atomic_store",
        "gpu.atomic_cas",        "gpu.push_constant",     "gpu.uniform",       "gpu.uniform_element",
    }) |op| {
        if (std.mem.eql(u8, name, op)) return .transport;
    }
    inline for (.{ "gpu.stage_output", "gpu.position" }) |op| {
        if (std.mem.eql(u8, name, op)) return .transport;
    }
    inline for (.{ "gpu.stage_input", "gpu.frag_coord", "gpu.sample", "gpu.sample_lod" }) |op| {
        if (std.mem.eql(u8, name, op)) return .shader;
    }
    inline for (.{ "gpu.dpdx", "gpu.dpdy", "gpu.fwidth" }) |op| {
        if (std.mem.eql(u8, name, op)) return .derivative;
    }
    inline for (.{ "arith.min", "arith.max" }) |op| {
        if (std.mem.eql(u8, name, op)) return .minmax;
    }
    inline for (.{
        "gpu.warp_reduce",
        "gpu.warp_scan",
        "spirv.warp_reduce",
        "spirv.warp_scan",
        "nvptx.warp.reduce",
        "nvptx.warp.scan",
        "nvptx.atom.global",
        "nvptx.atom.shared",
        "memref.atomic_rmw",
        "gpu.atomic_add",
    }) |op| {
        if (std.mem.eql(u8, name, op)) return .arithmetic;
    }
    inline for (.{
        "exp",
        "log",
        "exp2",
        "log2",
        "log1p",
        "expm1",
        "sin",
        "cos",
        "tan",
        "tanh",
        "pow",
        "atan2",
    }) |op| {
        if (std.mem.eql(u8, name, "arith." ++ op)) return .transcendental;
    }
    if (std.mem.eql(u8, name, "arith.div") or std.mem.eql(u8, name, "spirv.fdiv")) return .division;
    if (std.mem.eql(u8, name, "arith.sqrt")) return .square_root;
    inline for (.{
        "add",
        "sub",
        "mul",
        "fma",
        "cast",
    }) |op| {
        if (std.mem.eql(u8, name, "arith." ++ op)) return .arithmetic;
    }
    if (std.mem.eql(u8, name, "arith.rem")) return .remainder;
    inline for (.{ "floor", "round", "trunc" }) |op| {
        if (std.mem.eql(u8, name, "arith." ++ op)) return .integral;
    }
    inline for (.{ "neg", "abs", "cmp" }) |op| {
        if (std.mem.eql(u8, name, "arith." ++ op)) return .exact;
    }
    inline for (.{ "fadd", "fsub", "fmul" }) |op| {
        if (std.mem.eql(u8, name, "spirv." ++ op)) return .arithmetic;
    }
    return null;
}

fn numericKind(ty: ir.Type) ?arith.ScalarKind {
    const name = ty.getDialectTypeName() orelse return null;
    const kind = if (arith.parseVectorTypeName(name)) |vector|
        arith.scalarKindFromTypeName(vector.elem_type_name) orelse return null
    else if (choir.dialects.memref.paramsOf(ty)) |memory|
        arith.scalarKindFromTypeName(memory.element_type_name) orelse return null
    else
        arith.scalarKindFromTypeName(name) orelse return null;
    return kind;
}

fn floatKind(ty: ir.Type) ?arith.ScalarKind {
    const kind = numericKind(ty) orelse return null;
    return if (arith.scalarKindIsFloat(kind)) kind else null;
}

fn conversionRefusal(target: Target, op: *ir.Operation) ?abi.Refusal {
    if (target != .ptx or !std.mem.eql(u8, op.name.name, "arith.cast")) return null;
    if (op.operands.items.len != 1 or op.results.items.len != 1) return null;
    const source = numericKind(op.operands.items[0].value.type) orelse return null;
    const result = numericKind(op.results.items[0].type) orelse return null;
    const reason: ?[]const u8 = if ((result == .f16 or result == .bf16) and source == .f64)
        "unqualified.f64_narrow_conversion"
    else if (result == .bf16 and (source == .i32 or source == .u32 or
        source == .i64 or source == .u64 or source == .index))
        "unqualified.integer_bfloat_conversion"
    else
        null;
    if (reason) |name| return abi.Refusal.init(.float_control, op.name.name, .{ .name = .init(name) }, .plain);
    return null;
}

fn typeRefusal(target: Target, name: []const u8, ty: ir.Type, policy: Policy) ?abi.Refusal {
    const kind = floatKind(ty) orelse return null;
    if ((kind == .bf16 and target != .ptx) or
        ((target == .metal or target == .wgsl) and kind == .f64) or
        (target == .wgsl and kind == .f16))
    {
        return abi.Refusal.init(.element_type, name, .{ .name = .init(@tagName(kind)) }, .plain);
    }
    if (target == .wgsl and policy.shader != .target_native_stage) {
        const subject: ?[]const u8 = if (!policy.permitsFloatingValues())
            "floating_environment"
        else if (policy.f32_basic == .strict)
            "unqualified.nearest_even"
        else if (policy.subnormals == .preserve)
            "subnormals.preserve"
        else
            null;
        if (subject) |reason| return abi.Refusal.init(.float_control, name, .{
            .name = .init(reason),
        }, .plain);
    }
    return null;
}

fn valueRefusal(
    target: Target,
    op: *ir.Operation,
    ty: ir.Type,
    controls: abi.FloatControlFacts,
) ?abi.Refusal {
    if (typeRefusal(target, op.name.name, ty, op.getContext().arithmetic_policy)) |refusal| return refusal;
    const kind = valueFloatKind(ty) orelse return null;
    switch (admission(target, realizedOperation(target, op), kind, op.getContext().arithmetic_policy, controls)) {
        .guaranteed, .hardware => return null,
        .refused => |subject| return abi.Refusal.init(
            if (std.mem.eql(u8, subject, "unqualified.operation")) .operation else .float_control,
            op.name.name,
            .{ .name = .init(subject) },
            .plain,
        ),
    }
}

fn realizedOperation(target: Target, op: *ir.Operation) []const u8 {
    if (target != .metal) return op.name.name;
    const GpuDialect = choir.dialects.gpu.GpuDialect;
    const ArithDialect = choir.dialects.ArithDialect;
    const combiner = if (std.mem.eql(u8, op.name.name, GpuDialect.WarpReduceOp.operation_name))
        (GpuDialect.WarpReduceOp{ .op = op }).getOpKind()
    else if (std.mem.eql(u8, op.name.name, GpuDialect.WarpScanOp.operation_name))
        (GpuDialect.WarpScanOp{ .op = op }).getOpKind()
    else
        null;
    return switch (combiner orelse return op.name.name) {
        .min => ArithDialect.MinOp.operation_name,
        .max => ArithDialect.MaxOp.operation_name,
        else => op.name.name,
    };
}

const EmissionWalk = struct {
    frames: []ir.hashing.capacity.OperationFrame,
    scope: ?*const calls.Plan,
    root: ?*ir.Operation = null,
    walk: ?ir.hashing.walk.Iterator = null,

    fn init(frames: []ir.hashing.capacity.OperationFrame, module: *ir.Operation, scope: ?*const calls.Plan) EmissionWalk {
        if (scope == null) return .{
            .frames = frames,
            .scope = null,
            .walk = ir.hashing.walk.Iterator.init(frames, module),
        };
        const block = module.getRegion(0).?.getEntryBlock().?;
        return .{ .frames = frames, .scope = scope, .root = if (block.operations.head) |head| @ptrCast(@alignCast(head)) else null };
    }

    fn next(self: *EmissionWalk) ?ir.hashing.walk.Event {
        while (true) {
            if (self.walk) |*walk| if (walk.next()) |event| return event;
            self.walk = null;
            const root = self.root orelse return null;
            self.root = root.next_op;
            if (!std.mem.eql(u8, root.name.name, choir.dialects.FuncDialect.FuncOp.operation_name)) continue;
            if (root.getAttr("kernel") == null and choir.dialects.gpu.stage.stageOf(root) == null and
                !self.scope.?.marks.contains(root)) continue;
            self.walk = ir.hashing.walk.Iterator.init(self.frames, root);
        }
    }
};

fn valueFloatKind(ty: ir.Type) ?arith.ScalarKind {
    if (choir.dialects.memref.paramsOf(ty) != null) return null;
    return floatKind(ty);
}

pub const OperationRequirements = struct {
    denorm_preserve: abi.FloatControlWidths = .{},
    signed_zero_inf_nan_preserve: abi.FloatControlWidths = .{},
    rounding_rte: abi.FloatControlWidths = .{},
};

fn addRequirements(result: *OperationRequirements, kind: arith.ScalarKind, needs: Requirements) void {
    const width: []const u8 = switch (kind) {
        .f16, .bf16 => "f16",
        .f32 => "f32",
        .f64 => "f64",
        else => unreachable,
    };
    inline for (.{ "f16", "f32", "f64" }) |field| {
        if (std.mem.eql(u8, field, width)) {
            if (needs.special) @field(result.signed_zero_inf_nan_preserve, field) = true;
            if (needs.denorm) @field(result.denorm_preserve, field) = true;
            if (needs.rounding) @field(result.rounding_rte, field) = true;
        }
    }
}

pub fn operationRequirements(
    allocator: std.mem.Allocator,
    module: *ir.Operation,
    scope: ?*const calls.Plan,
) error{OutOfMemory}!OperationRequirements {
    if (module.getContext().arithmetic_policy.shader == .target_native_stage) return .{};
    const hashing = ir.hashing;
    const limits = hashing.capacity.Limits.inspect(module) catch return .{};
    const frames = try allocator.alloc(hashing.capacity.OperationFrame, limits.facts.operation_depth);
    defer allocator.free(frames);
    var walk = EmissionWalk.init(frames, module, scope);
    var result: OperationRequirements = .{};
    while (walk.next()) |event| {
        const op = switch (event) {
            .operation => |op| op,
            else => continue,
        };
        const class = floatingOperation(op.name.name) orelse continue;
        const needs = requirementsFor(if (class == .minmax) .transport else class);
        for (op.operands.items) |operand| if (valueFloatKind(operand.value.type)) |kind| {
            addRequirements(&result, kind, needs);
        };
        for (op.results.items) |value| if (valueFloatKind(value.type)) |kind| {
            addRequirements(&result, kind, needs);
        };
    }
    return result;
}

pub fn refusalForModule(
    allocator: std.mem.Allocator,
    target: Target,
    module: *ir.Operation,
    controls: abi.FloatControlFacts,
    scope: ?*const calls.Plan,
) error{OutOfMemory}!?abi.Refusal {
    if (module.getContext().arithmetic_policy.shader == .target_native_stage) {
        if (target == .ptx) return stagePolicyRefusal(module);
        const region = module.getRegion(0) orelse return stagePolicyRefusal(module);
        const body = region.getEntryBlock() orelse return stagePolicyRefusal(module);
        var functions = body.getOperations();
        var stages: usize = 0;
        while (functions.next()) |function| {
            if (function.getAttr("kernel") != null) return stagePolicyRefusal(function);
            if (choir.dialects.gpu.stage.stageOf(function) != null) stages += 1;
        }
        if (stages == 0) return stagePolicyRefusal(module);
    }
    const hashing = ir.hashing;
    const limits = hashing.capacity.Limits.inspect(module) catch {
        return abi.Refusal.init(.operation, module.name.name, .{
            .name = .init("numerical traversal capacity"),
        }, .plain);
    };
    const frames = try allocator.alloc(
        hashing.capacity.OperationFrame,
        limits.facts.operation_depth,
    );
    defer allocator.free(frames);
    var walk = EmissionWalk.init(frames, module, scope);
    while (walk.next()) |event| switch (event) {
        .operation => |op| {
            if (conversionRefusal(target, op)) |refusal| return refusal;
            if (std.mem.eql(u8, op.name.name, choir.dialects.FuncDialect.FuncOp.operation_name)) {
                const function = choir.dialects.FuncDialect.FuncOp{ .op = op };
                for (function.getInputTypes() orelse &.{}) |ty| {
                    if (typeRefusal(target, op.name.name, ty, op.getContext().arithmetic_policy)) |refusal| return refusal;
                }
                for (function.getResultTypes()) |ty| {
                    if (typeRefusal(target, op.name.name, ty, op.getContext().arithmetic_policy)) |refusal| return refusal;
                }
                continue;
            }
            for (op.operands.items) |operand| {
                if (valueRefusal(target, op, operand.value.type, controls)) |refusal| {
                    return refusal;
                }
            }
            for (op.results.items) |result| {
                if (valueRefusal(target, op, result.type, controls)) |refusal| return refusal;
            }
        },
        .block => |block| for (block.arguments.items) |arg| {
            if (typeRefusal(target, block.getParentOperation().?.name.name, arg.type, module.getContext().arithmetic_policy)) |refusal| {
                return refusal;
            }
        },
        .region => {},
    };
    return null;
}

fn stagePolicyRefusal(op: *ir.Operation) abi.Refusal {
    return abi.Refusal.init(.float_control, op.name.name, .{
        .name = .init("shader.target_native_stage_requires_stage_only"),
    }, .plain);
}

pub fn requireModule(
    allocator: std.mem.Allocator,
    target: Target,
    module: *ir.Operation,
    controls: abi.FloatControlFacts,
    refusal: ?*abi.Refusal,
    scope: ?*const calls.Plan,
) error{ OutOfMemory, UnsupportedOperation, CapabilityMismatch }!void {
    if (try refusalForModule(allocator, target, module, controls, scope)) |reason| {
        const err = abi.Refusal.refuse(refusal, reason);
        return switch (err) {
            error.UnsupportedOperation => error.UnsupportedOperation,
            error.CapabilityMismatch => error.CapabilityMismatch,
            else => unreachable,
        };
    }
}
