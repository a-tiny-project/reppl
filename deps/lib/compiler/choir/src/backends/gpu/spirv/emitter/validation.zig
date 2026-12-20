const std = @import("std");
const choir = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
    pub const passes = @import("passes");
};

const ir = choir.ir;
const PassCause = choir.passes.PassCause;
const dialects = choir.dialects;
const spirv_target = @import("../root.zig");
const control = @import("../../control.zig");
const gpu_target = @import("dialects").gpu;
const catalog = @import("catalog.zig");

const GpuDialect = gpu_target.GpuDialect;
const Stage = gpu_target.Stage;
const FuncDialect = dialects.func.FuncDialect;
const MemrefDialect = dialects.memref.MemrefDialect;
const SpirvDialect = spirv_target.SpirvDialect;
const BuiltinDialect = dialects.builtin.BuiltinDialect;

pub fn isFunctionOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, FuncDialect.FuncOp.operation_name) or
        std.mem.eql(u8, op.name.name, GpuDialect.FuncOp.operation_name);
}

fn recordCause(cause: ?*?PassCause, op: *ir.Operation, err: anyerror, message: []const u8) void {
    const slot = cause orelse return;
    if (slot.* == null) {
        slot.* = PassCause.of(.{
            .err = err,
            .operation = op,
            .message = message,
        });
    }
}

pub fn validateModule(module: *ir.Operation) !void {
    return validateModuleRecording(module, null);
}

pub fn validateModuleRecording(module: *ir.Operation, cause: ?*?PassCause) !void {
    if (!std.mem.eql(u8, module.name.name, BuiltinDialect.ModuleOp.operation_name)) {
        recordCause(cause, module, error.InvalidModule, "expected builtin.module");
        return error.InvalidModule;
    }

    const region = module.getRegion(0) orelse {
        recordCause(cause, module, error.InvalidModule, "module has no body region");
        return error.InvalidModule;
    };
    const block = region.getEntryBlock() orelse {
        recordCause(cause, module, error.InvalidModule, "module has no entry block");
        return error.InvalidModule;
    };

    var saw_entry = false;
    var op_iter = block.operations.head;
    while (op_iter) |op_ptr| {
        const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
        if (isFunctionOp(op)) {
            const stage = gpu_target.stage.stageOf(op);
            if (op.getAttr("kernel") != null) {
                if (stage != null) {
                    recordCause(cause, op, error.InvalidModule, "function declares both kernel and stage attributes");
                    return error.InvalidModule;
                }
                saw_entry = true;
                try validateEntryOp(op, null, cause);
            } else if (stage != null) {
                saw_entry = true;
                try validateEntryOp(op, stage, cause);
            } else if (!std.mem.eql(u8, op.name.name, FuncDialect.FuncOp.operation_name)) {
                recordCause(cause, op, error.UnsupportedOperation, "unsupported top-level GPU function");
                return error.UnsupportedOperation;
            }
        } else {
            recordCause(cause, op, error.UnsupportedOperation, "unsupported top-level operation in SPIR-V module");
            return error.UnsupportedOperation;
        }
        op_iter = op.next_op;
    }

    if (!saw_entry) {
        recordCause(cause, module, error.InvalidModule, "module has no kernel or stage entry");
        return error.InvalidModule;
    }

    control.validateModule(module, .{}) catch |err| switch (err) {
        error.NonUniformBarrier, error.BarrierInWhile => {
            recordCause(cause, module, error.UnsupportedOperation, @errorName(err));
            return error.UnsupportedOperation;
        },
        error.MalformedControl, error.NestingExceeded => {
            recordCause(cause, module, error.InvalidModule, @errorName(err));
            return error.InvalidModule;
        },
        error.OutOfMemory => return error.OutOfMemory,
    };
}

fn stageAdmits(op_name: []const u8) bool {
    const prefixes = [_][]const u8{ "arith.", "scf.", "func.", "gpu." };
    for (prefixes) |prefix| {
        if (std.mem.startsWith(u8, op_name, prefix)) return true;
    }
    if (std.mem.eql(u8, op_name, MemrefDialect.AllocaOp.operation_name) or
        std.mem.eql(u8, op_name, MemrefDialect.LoadOp.operation_name) or
        std.mem.eql(u8, op_name, MemrefDialect.StoreOp.operation_name)) return true;
    const lowered = [_][]const u8{
        SpirvDialect.ConstantOp.operation_name,
        SpirvDialect.IAddOp.operation_name,
        SpirvDialect.FAddOp.operation_name,
        SpirvDialect.ISubOp.operation_name,
        SpirvDialect.FSubOp.operation_name,
        SpirvDialect.IMulOp.operation_name,
        SpirvDialect.FMulOp.operation_name,
        SpirvDialect.UDivOp.operation_name,
        SpirvDialect.SDivOp.operation_name,
        SpirvDialect.FDivOp.operation_name,
    };
    for (lowered) |name| {
        if (std.mem.eql(u8, op_name, name)) return true;
    }
    return false;
}

fn validateEntryOp(func_op: *ir.Operation, stage: ?Stage, cause: ?*?PassCause) !void {
    if (func_op.getResultTypes().len != 0) {
        recordCause(cause, func_op, error.UnsupportedFunctionSignature, "SPIR-V entry function must return no results");
        return error.UnsupportedFunctionSignature;
    }

    const region = func_op.getRegion(0) orelse {
        recordCause(cause, func_op, error.InvalidModule, "entry function has no body region");
        return error.InvalidModule;
    };
    if (!region.hasOneBlock()) {
        recordCause(cause, func_op, error.UnsupportedControlFlow, "SPIR-V entry function requires a single block");
        return error.UnsupportedControlFlow;
    }
    const entry = region.getEntryBlock() orelse {
        recordCause(cause, func_op, error.InvalidModule, "entry function has no entry block");
        return error.InvalidModule;
    };

    var op_iter = entry.operations.head;
    while (op_iter) |op_ptr| {
        const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
        try validateOperationTree(op, stage, false, cause);
        op_iter = op.next_op;
    }
}

pub fn validateHelperOp(func_op: *ir.Operation) !void {
    return validateHelperOpRecording(func_op, null);
}

pub fn validateHelperOpRecording(func_op: *ir.Operation, cause: ?*?PassCause) !void {
    if (func_op.getResultTypes().len > 1) {
        recordCause(cause, func_op, error.UnsupportedFunctionSignature, "SPIR-V helper function returns more than one result");
        return error.UnsupportedFunctionSignature;
    }
    const region = func_op.getRegion(0) orelse {
        recordCause(cause, func_op, error.InvalidModule, "helper function has no body region");
        return error.InvalidModule;
    };
    if (!region.hasOneBlock()) {
        recordCause(cause, func_op, error.UnsupportedControlFlow, "SPIR-V helper function requires a single block");
        return error.UnsupportedControlFlow;
    }
    var ops = region.getEntryBlock().?.getOperations();
    while (ops.next()) |op| try validateOperationTree(op, null, true, cause);
}

fn validateOperationTree(op: *ir.Operation, stage: ?Stage, helper: bool, cause: ?*?PassCause) !void {
    if (!catalog.supports(op.name.name)) {
        recordCause(cause, op, error.UnsupportedOperation, "SPIR-V backend does not support this operation");
        return error.UnsupportedOperation;
    }
    if (!gpu_target.stage.admits(stage, op.name.name)) {
        recordCause(cause, op, error.UnsupportedOperation, "SPIR-V stage does not admit this operation");
        return error.UnsupportedOperation;
    }
    if (stage != null and !stageAdmits(op.name.name)) {
        recordCause(cause, op, error.UnsupportedOperation, "SPIR-V graphics stage does not support this operation");
        return error.UnsupportedOperation;
    }
    if (helper and !stageAdmits(op.name.name)) {
        recordCause(cause, op, error.UnsupportedOperation, "SPIR-V helper function does not support this operation");
        return error.UnsupportedOperation;
    }
    if (helper and std.mem.startsWith(u8, op.name.name, "gpu.")) {
        recordCause(cause, op, error.UnsupportedOperation, "SPIR-V helper function does not admit gpu dialect operations");
        return error.UnsupportedOperation;
    }

    var region_index: usize = 0;
    while (region_index < op.getNumRegions()) : (region_index += 1) {
        const region = op.getRegion(region_index) orelse continue;
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var child_iter = block.operations.head;
            while (child_iter) |child_ptr| {
                const child: *ir.Operation = @ptrCast(@alignCast(child_ptr));
                try validateOperationTree(child, stage, helper, cause);
                child_iter = child.next_op;
            }
        }
    }
}
