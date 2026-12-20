const std = @import("std");
const abi = @import("gpu_abi");
const choir = struct {
    pub const ir = @import("core");
    pub const passes = @import("passes");
};

const codegen = @import("codegen.zig");

const ir = choir.ir;

pub const Emission = struct {
    words: []u32,
    push_constants: abi.PushConstants,
};

pub fn emitPlanWords(
    result_allocator: std.mem.Allocator,
    module: *ir.Operation,
    entry_name: []const u8,
    limits: abi.Limits,
    controls: codegen.FloatControls,
    refusal: ?*abi.Refusal,
) abi.Error!Emission {
    return emitPlanWordsRecording(result_allocator, result_allocator, module, entry_name, limits, controls, refusal, null);
}

pub fn emitPlanWordsRecording(
    result_allocator: std.mem.Allocator,
    working_allocator: std.mem.Allocator,
    module: *ir.Operation,
    entry_name: []const u8,
    limits: abi.Limits,
    controls: codegen.FloatControls,
    refusal: ?*abi.Refusal,
    cause: ?*?choir.passes.PassCause,
) abi.Error!Emission {
    if (cause) |slot| slot.* = null;
    std.debug.assert(entry_name.len > 0);
    std.debug.assert(limits.valid());
    var emitter = codegen.SpirvCodegen.init(working_allocator);
    defer emitter.deinit();
    emitter.limits = limits;
    emitter.entry_name = entry_name;
    emitter.float_controls = controls;
    emitter.refusal = refusal;
    const words = emitter.emitModuleWordsRecording(result_allocator, module, cause) catch |err| return mapCodegenError(err);
    return .{ .words = words, .push_constants = emitter.entry_push_constants orelse .{} };
}

fn mapCodegenError(err: codegen.SpirvCodegenError) abi.Error {
    return switch (err) {
        error.CapabilityMismatch => error.CapabilityMismatch,
        error.RequirementFactsIncomplete => error.RequirementFactsIncomplete,
        error.RequirementUndischarged => error.RequirementUndischarged,
        error.RecipeBudgetExceeded => error.RecipeBudgetExceeded,
        error.WorkOverflow => error.WorkOverflow,
        error.ArithmeticShiftUnsupported => error.ArithmeticShiftUnsupported,

        error.OutOfMemory => error.OutOfMemory,
        error.UnsupportedOperation, error.UnsupportedStageMemory, error.UnsupportedHelperSignature, error.CallChainTooDeep => error.UnsupportedOperation,
        error.UnsupportedFunctionSignature,
        error.UnsupportedType,
        error.UnsupportedMask,
        error.UnsupportedAddressSpace,
        error.UnsupportedControlFlow,
        => error.CapabilityMismatch,
        else => error.InvalidArtifact,
    };
}
