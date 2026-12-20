const std = @import("std");
const choir = @import("choir");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const Budget = @import("../preparation/kernelization/model/root.zig").budget;

pub const module = @import("module.zig");

pub const product_name = module.product_name;
pub const TargetJob = module.TargetJob;
pub const TargetModule = module.TargetModule;
pub const KernelLaunchIdentity = @import("identity.zig").KernelLaunchIdentity;

pub const wasm_math_section_name = "tiny.accy.math.v1";

pub const native_cpu_artifacts_supported = choir.backends.gpu.native_cpu_artifacts_supported;
pub const nativeCpuVectorBytes = choir.backends.gpu.nativeCpuVectorBytes;

pub const KernelCompileStage = enum { kernelize, register, decode, lower, emit };

pub const KernelCompileFailure = struct {
    launch_identity: ?KernelLaunchIdentity = null,
    body_refusal: ?gpu_abi.body.Refusal = null,
    work_item_id: ?usize = null,
    stage: KernelCompileStage = .register,
    stage_present: bool = false,
    segment: ?choir.ir.Context.Segment = null,
    requested_bytes: usize = 0,
    refusal: gpu_abi.Refusal = .{},
    cause: ?choir.passes.PassCause = null,
    allocation: ?Budget.Refusal = null,
};

pub const KernelCompileError = gpu.BackendError || error{ KernelContextCapacity, UnknownDialect };

pub fn stageFromEmitStage(stage: choir.backends.gpu.EmitStage) KernelCompileStage {
    return switch (stage) {
        .register => .register,
        .decode => .decode,
        .lower => .lower,
        .emit => .emit,
    };
}

pub fn applyEmitFailure(
    dst: ?*KernelCompileFailure,
    src: choir.backends.gpu.EmitFailure,
) void {
    const report = dst orelse return;
    report.* = .{};
    report.stage = stageFromEmitStage(src.stage);
    report.stage_present = src.stage_present;
    report.segment = src.segment;
    report.requested_bytes = src.requested_bytes;
    report.body_refusal = src.body_refusal;
    report.refusal = src.refusal;
    report.cause = src.cause;
}

pub fn applyBudgetFailure(
    dst: ?*KernelCompileFailure,
    allocation_refusal: ?*const ?Budget.Refusal,
    err: KernelCompileError,
) KernelCompileError {
    if (allocation_refusal) |snapshot| {
        if (snapshot.*) |allocation| {
            if (dst) |report| {
                report.allocation = allocation;
                report.cause = allocationCause(allocation);
            }
            return error.KernelContextCapacity;
        }
    }
    return err;
}

pub fn allocationCause(allocation: Budget.Refusal) choir.passes.PassCause {
    var bytes: [384]u8 = undefined;
    const message = std.fmt.bufPrint(
        &bytes,
        "generated target IR kernelization policy {s}/{s} reservation={d} quota={d} actual allocation={d} request={d} retained={d} transient={d} bytes",
        .{
            @tagName(allocation.term),
            @tagName(allocation.reason),
            allocation.reservation,
            allocation.quota,
            allocation.actual_allocation,
            allocation.request,
            allocation.retained_reservation,
            allocation.transient_reservation,
        },
    ) catch unreachable;
    var bound_bytes: [64]u8 = undefined;
    const bound = std.fmt.bufPrint(
        &bound_bytes,
        "kernelization/{s}/{s} bytes",
        .{ @tagName(allocation.term), @tagName(allocation.reason) },
    ) catch unreachable;
    return choir.passes.PassCause.of(.{
        .err = error.KernelContextCapacity,
        .operation = null,
        .message = message,
        .excess = .{
            .bound = bound,
            .limit = allocation.quota,
            .in_use = allocation.actual_allocation,
            .request = allocation.request,
        },
    });
}
