const std = @import("std");
const gpu = @import("gpu");
const alloc_fixed = @import("alloc_fixed");
const choir = @import("choir");
const accy_choir = @import("accy_choir");

pub const ir = choir.ir;
pub const LoweringError = gpu.BackendError || @import("../../../indexing.zig").Error ||
    error{ WorkExhausted, WorkOverflow, KernelContextCapacity, IndexDTypeUnsupported } || @import("read_binding.zig").Error;
pub const dialect_mod = accy_choir.dialect;
pub const kernel_root = @import("accy_kernel_model");
pub const bufferization = @import("../../bufferization/root.zig");
pub const fusion = @import("../../fusion/root.zig");
const kernelization_model = @import("../model/root.zig");
pub const schedule_planning = @import("../../schedule/root.zig");
pub const shape_analysis = @import("../../shape/root.zig");

pub const i64_attr_list_stack_capacity: usize = 8;

pub fn dialectAttrPayload(
    op: *ir.Operation,
    attr_name: []const u8,
    expected_dialect_attr_name: []const u8,
) gpu.BackendError![]const u8 {
    const attr = op.getAttr(attr_name) orelse return error.InvalidArtifact;
    if (!std.mem.eql(u8, attr.abstract.name, expected_dialect_attr_name)) {
        return error.InvalidArtifact;
    }
    const dialect_attr = attr.cast(ir.Attribute.DialectAttr) orelse return error.InvalidArtifact;
    return dialect_attr.payload;
}

pub fn readIntegerAttr(op: *const ir.Operation, attr_name: []const u8) gpu.BackendError!i64 {
    const attr = op.getAttr(attr_name) orelse return error.InvalidArtifact;
    if (!std.mem.eql(u8, attr.abstract.name, "builtin.integer")) return error.InvalidArtifact;
    const int_attr = attr.cast(ir.Attribute.IntegerAttr) orelse return error.InvalidArtifact;
    return int_attr.getValue();
}

pub fn readI64ListAttr(
    op: *ir.Operation,
    attr_name: []const u8,
    expected_dialect_attr_name: []const u8,
) gpu.BackendError![]align(1) const i64 {
    const payload = try dialectAttrPayload(op, attr_name, expected_dialect_attr_name);
    if (payload.len % @sizeOf(i64) != 0) return error.InvalidArtifact;
    return std.mem.bytesAsSlice(i64, payload);
}

pub fn readI64ListAttrBounded(
    op: *ir.Operation,
    attr_name: []const u8,
    expected_dialect_attr_name: []const u8,
    buffer: []i64,
) gpu.BackendError![]const i64 {
    const source = try readI64ListAttr(op, attr_name, expected_dialect_attr_name);
    if (source.len > buffer.len) return error.CapabilityMismatch;
    const values = buffer[0..source.len];
    @memcpy(values, source);
    return values;
}

pub fn constantPayloadForSlot(
    slot: bufferization.BufferSlot,
) gpu.BackendError![]const u8 {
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
    return dialect_attr.payload;
}

pub fn constantPayloadEqualsF32(payload: []const u8, expected: f32) bool {
    return payload.len == @sizeOf(f32) and std.mem.eql(u8, payload, std.mem.asBytes(&expected));
}

pub fn constantPayloadEqualsI32(payload: []const u8, expected: i32) bool {
    return payload.len == @sizeOf(i32) and std.mem.eql(u8, payload, std.mem.asBytes(&expected));
}

pub fn constantPayloadEqualsF16(payload: []const u8, expected: f16) bool {
    return payload.len == @sizeOf(f16) and std.mem.eql(u8, payload, std.mem.asBytes(&expected));
}

pub fn staticElementCountU32(slot: bufferization.BufferSlot) gpu.BackendError!u32 {
    const count = slot.element_count orelse return error.CapabilityMismatch;
    if (count == 0) return error.CapabilityMismatch;
    return std.math.cast(u32, count) orelse return error.CapabilityMismatch;
}

pub fn staticPositiveDimU32(dim: i64) gpu.BackendError!u32 {
    if (dim <= 0) return error.CapabilityMismatch;
    return std.math.cast(u32, dim) orelse return error.CapabilityMismatch;
}

pub fn bufferSlotById(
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

pub fn externalInputIndex(
    outline: kernelization_model.KernelOutline,
    slot_id: usize,
) ?usize {
    for (outline.input_slot_ids, 0..) |input_slot_id, index| {
        if (input_slot_id == slot_id) return index;
    }
    return null;
}

comptime {
    std.debug.assert(gpu.contract.max_launch_arguments <=
        kernel_root.Builder.Limits.borrowed_standard.parameters);
}

pub fn mapKernelBuildError(err: anyerror) LoweringError {
    return switch (err) {
        error.ContextCapacityExceeded => error.KernelContextCapacity,
        error.InvalidMaterializationCertificate => error.InvalidMaterializationCertificate,
        error.StaleSourceBinding => error.StaleSourceBinding,
        error.UnsupportedCoordinateMap => error.UnsupportedCoordinateMap,
        error.WorkExhausted,
        error.ParameterCapacityExceeded,
        error.KernelNameCapacityExceeded,
        error.TemporaryValueCapacityExceeded,
        error.TemporaryTypeCapacityExceeded,
        error.AxisCapacityExceeded,
        error.StepCapacityExceeded,
        error.NameCapacityExceeded,
        error.AxisIdCapacityExceeded,
        error.NestingLimitExceeded,
        => error.WorkExhausted,
        error.WorkOverflow,
        error.CapacityOverflow,
        error.ValueCountOverflow,
        error.CountOverflow,
        => error.WorkOverflow,
        error.OutOfMemory => error.OutOfMemory,
        error.UnsupportedDType => error.CapabilityMismatch,
        error.VerificationFailed => error.InvalidArtifact,
        else => error.InvalidArtifact,
    };
}

pub fn mapGeneratedKernelError(err: anyerror) LoweringError {
    return switch (err) {
        error.UnsupportedOperation => error.UnsupportedOperation,
        error.UnsupportedArtifactFormat => error.UnsupportedArtifactFormat,
        error.CapabilityMismatch => error.CapabilityMismatch,
        error.InvalidArtifact => error.InvalidArtifact,
        error.OutOfMemory => error.OutOfMemory,
        else => mapKernelBuildError(err),
    };
}

pub fn isName(actual: []const u8, expected: []const u8) bool {
    return std.mem.eql(u8, actual, expected);
}

pub fn optionalSplatConstantValue(
    inner: anytype,
    op: *ir.Operation,
) LoweringError!?kernel_root.Value {
    return splatConstantValue(inner, op) catch |err| switch (err) {
        error.UnsupportedOperation => null,
        else => return mapGeneratedKernelError(err),
    };
}

pub fn splatConstantValue(inner: anytype, op: *ir.Operation) !kernel_root.Value {
    const constant = dialect_mod.AccyDialect.ConstantOp{ .op = op };
    const payload = constant.getPayload() orelse return error.InvalidArtifact;
    const result = op.getResult(0) orelse return error.InvalidArtifact;
    var dtype_arena_buffer: [160]u8 = undefined;
    var dtype_arena = alloc_fixed.FixedBuffer.init(dtype_arena_buffer[0..]);
    const result_type = dialect_mod.decodeTensorType(
        dtype_arena.allocator(),
        result.type,
    ) catch return error.InvalidArtifact;
    const scalar = accy_choir.semantics.splatBytes(result_type.dtype, payload) orelse
        return error.UnsupportedOperation;
    return switch (result_type.dtype) {
        .f32 => bits: {
            var word: u32 = undefined;
            @memcpy(std.mem.asBytes(&word), scalar);
            break :bits inner.bitcast(try inner.constantInt(.u32, word), .f32);
        },
        .i32 => value: {
            var first: i32 = undefined;
            @memcpy(std.mem.asBytes(&first), scalar);
            break :value inner.constantInt(.i32, first);
        },
        .u32 => inner.constantInt(.u32, std.mem.readInt(u32, scalar[0..4], .little)),
        .i8 => inner.constantInt(.i8, @as(i8, @bitCast(scalar[0]))),
        .u8 => inner.constantInt(.u8, scalar[0]),
        .i16 => inner.constantInt(.i16, std.mem.readInt(i16, scalar[0..2], .little)),
        .u16 => inner.constantInt(.u16, std.mem.readInt(u16, scalar[0..2], .little)),
        .f64 => inner.constantFloat(.f64, @as(f64, @bitCast(std.mem.readInt(u64, scalar[0..8], .little)))),
        .i64, .u64 => inner.constantInt(result_type.dtype, @as(i64, @bitCast(std.mem.readInt(u64, scalar[0..8], .little)))),
        .i1 => inner.constantBool(scalar[0] != 0),
        else => unreachable,
    };
}
