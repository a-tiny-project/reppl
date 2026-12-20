const std = @import("std");
const abi = @import("gpu_abi");
const ir = @import("core");
const low = @import("low");
const mcfg = @import("mcfg");
const dialects = @import("dialects");
const gpu = dialects.gpu;
const gpu_layout = @import("layout.zig");
const registers = @import("registers.zig");

const Allocator = std.mem.Allocator;
const ArithDialect = dialects.ArithDialect;
const MemrefDialect = dialects.MemrefDialect;
const ScalarKind = dialects.arith.ScalarKind;
const arith_names = dialects.arith.type_names;

pub const Isa = low.simt.Isa;
pub const TargetSpec = low.simt.TargetSpec;
pub const targetSpec = low.simt.targetSpec;

fn allocatableRange(comptime first: u8, comptime limit: u8) [limit - first]u8 {
    comptime {
        var out: [limit - first]u8 = undefined;
        for (0..(limit - first)) |i| {
            out[i] = first + @as(u8, @intCast(i));
        }
        return out;
    }
}

const agx_gpr_allocatable = allocatableRange(
    low.simt.agx_spec.registers.first_allocatable,
    low.simt.agx_spec.registers.allocatable_limit,
);

const sass_gpr_allocatable = allocatableRange(
    low.simt.sass_spec.registers.first_allocatable,
    low.simt.sass_spec.registers.allocatable_limit,
);

const sass_pred_allocatable = allocatableRange(0, low.simt.sass_spec.registers.predicates);
const sass_bar_allocatable = allocatableRange(0, low.simt.sass_spec.registers.barriers);

const agx_classes = [_]mcfg.function.ClassDesc{
    .{
        .name = "gpr",
        .register_count = low.simt.agx_spec.registers.gpr_count,
        .allocatable = &agx_gpr_allocatable,
        .slot_bytes = low.simt.agx_spec.registers.slot_bytes,
    },
};

const sass_classes = [_]mcfg.function.ClassDesc{
    .{
        .name = "gpr",
        .register_count = low.simt.sass_spec.registers.gpr_count,
        .allocatable = &sass_gpr_allocatable,
        .slot_bytes = low.simt.sass_spec.registers.slot_bytes,
    },
    .{
        .name = "pred",
        .register_count = low.simt.sass_spec.registers.predicates,
        .allocatable = &sass_pred_allocatable,
        .slot_bytes = 1,
    },
    .{
        .name = "bar",
        .register_count = low.simt.sass_spec.registers.barriers,
        .allocatable = &sass_bar_allocatable,
        .slot_bytes = 1,
    },
};

pub const agx_mcfg_target = mcfg.Target{
    .classes = &agx_classes,
    .copy_opcode = 0,
    .jump_opcode = 1,
};

pub const sass_mcfg_target = mcfg.Target{
    .classes = &sass_classes,
    .copy_opcode = 0,
    .jump_opcode = 1,
};

pub fn mcfgTarget(comptime isa: Isa) mcfg.Target {
    return switch (isa) {
        .agx => agx_mcfg_target,
        .sass => sass_mcfg_target,
    };
}

pub fn registerLayout(comptime isa: Isa) registers.Layout {
    const spec = low.simt.targetSpec(isa);
    const target = mcfgTarget(isa);
    const gpr = target.classes[0];
    std.debug.assert(gpr.allocatable.len == spec.registers.allocatableCount());
    std.debug.assert(gpr.allocatable[0] == spec.registers.first_allocatable);
    return .{
        .first = gpr.allocatable[0],
        .limit = spec.registers.allocatable_limit,
        .max_width = spec.registers.max_reg_width,
        .initial_high_water = spec.registers.initial_high_water,
        .protect_new = spec.registers.protect_new,
        .weighted = spec.registers.weighted_spills,
    };
}

pub fn lowTypeForScalar(kind: ScalarKind, index_bytes: u8) ?low.Type {
    return switch (kind) {
        .bool => .i1,
        .i8, .u8 => .i8,
        .i16, .u16, .f16, .bf16 => .i16,
        .i32, .u32 => .i32,
        .i64, .u64 => .i64,
        .f32 => .f32,
        .f64 => .f64,
        .index => if (index_bytes == 8) .i64 else .i32,
    };
}

pub fn lowAddressSpace(space: dialects.AddressSpace) low.simt.AddressSpace {
    return switch (space) {
        .host, .device, .unified => .global,
        .shared => .shared,
        .local => .local,
        .constant => .constant,
    };
}

pub const Refusals = struct {
    slot: ?*abi.Refusal = null,

    pub fn op(self: Refusals, op_name: []const u8, detail: []const u8) abi.Error {
        return abi.Refusal.refuse(
            self.slot,
            abi.Refusal.init(.operation, op_name, .{ .name = .init(detail) }, .plain),
        );
    }

    pub fn typ(self: Refusals, op_name: []const u8, detail: []const u8) abi.Error {
        return abi.Refusal.refuse(
            self.slot,
            abi.Refusal.init(.element_type, op_name, .{ .name = .init(detail) }, .plain),
        );
    }

    pub fn space(self: Refusals, op_name: []const u8, detail: []const u8) abi.Error {
        return abi.Refusal.refuse(
            self.slot,
            abi.Refusal.init(.address_space, op_name, .{ .name = .init(detail) }, .plain),
        );
    }

    pub fn control(self: Refusals, op_name: []const u8, detail: []const u8) abi.Error {
        return abi.Refusal.refuse(
            self.slot,
            abi.Refusal.init(.control_flow, op_name, .{ .name = .init(detail) }, .plain),
        );
    }

    pub fn feature(self: Refusals, op_name: []const u8, detail: []const u8) abi.Error {
        return abi.Refusal.refuse(
            self.slot,
            abi.Refusal.init(.feature, op_name, .{ .name = .init(detail) }, .plain),
        );
    }
};

pub fn alignForwardU32(value: u32, alignment: u32) abi.Error!u32 {
    if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
    const aligned = std.mem.alignForward(u64, value, alignment);
    return std.math.cast(u32, aligned) orelse error.InvalidArtifact;
}

pub const Frame = struct {
    allocator: Allocator,
    target_name: []const u8,
    max_bytes: u32,
    max_offset: u32,
    recycle_spills: bool,
    bytes: u32 = 0,
    free_spill4: std.ArrayListUnmanaged(u32) = .empty,
    free_spill8: std.ArrayListUnmanaged(u32) = .empty,

    pub fn init(allocator: Allocator, comptime isa: Isa, max_bytes: u32, max_offset: u32) Frame {
        const spec = low.simt.targetSpec(isa);
        return .{
            .allocator = allocator,
            .target_name = spec.name,
            .max_bytes = max_bytes,
            .max_offset = max_offset,
            .recycle_spills = spec.recycle_spill_slots,
        };
    }

    pub fn initForTarget(allocator: Allocator, comptime isa: Isa) Frame {
        const spec = low.simt.targetSpec(isa);
        return init(allocator, isa, spec.max_local_frame_bytes, spec.max_local_frame_offset);
    }

    pub fn deinit(self: *Frame) void {
        self.free_spill8.deinit(self.allocator);
        self.free_spill4.deinit(self.allocator);
    }

    pub fn allocSlot(self: *Frame, size_bytes: u32, alignment: u32, refusals: Refusals) abi.Error!u32 {
        const off = try alignForwardU32(self.bytes, alignment);
        const end = std.math.add(u32, off, size_bytes) catch return refusals.space(self.target_name, "local_frame_exceeded");
        if (off > self.max_offset or end > self.max_bytes) {
            return refusals.space(self.target_name, "local_frame_exceeded");
        }
        self.bytes = end;
        return off;
    }

    pub fn allocSpill(self: *Frame, kind: registers.Kind, refusals: Refusals) abi.Error!u32 {
        const size_bytes = kind.byteSize();
        if (self.recycle_spills) {
            if (size_bytes == 4 and self.free_spill4.items.len > 0) {
                return self.free_spill4.pop().?;
            }
            if (size_bytes == 8 and self.free_spill8.items.len > 0) {
                return self.free_spill8.pop().?;
            }
        }
        return self.allocSlot(size_bytes, size_bytes, refusals);
    }

    pub fn recycleSpill(self: *Frame, slot: registers.Slot) void {
        if (!self.recycle_spills) return;
        const size_bytes = slot.kind.byteSize();
        if (size_bytes == 4) {
            self.free_spill4.append(self.allocator, slot.frame_offset) catch {};
        } else if (size_bytes == 8) {
            self.free_spill8.append(self.allocator, slot.frame_offset) catch {};
        }
    }
};

pub const MemrefInfo = struct {
    size: ?u64,
    element: ScalarKind,
    addr_space: dialects.AddressSpace,
    alignment: ?u64,
};

pub fn decodeMemref(typ: ir.Type, scalar_kinds: dialects.arith.ScalarSet, target: ?gpu_layout.Target) ?MemrefInfo {
    const name = typ.getDialectTypeName() orelse return null;
    if (!std.mem.eql(u8, name, MemrefDialect.name)) return null;
    const params = MemrefDialect.parseMemrefParams(typ.getDialectParamKey() orelse return null) orelse return null;
    const raw = scalar_kinds.kindFromTypeName(params.element_type_name) orelse return null;
    const element = if (target) |layout_target|
        (if (raw == .index) gpu_layout.indexKind(layout_target) else raw)
    else
        raw;
    return .{
        .size = params.size,
        .element = element,
        .addr_space = params.addr_space,
        .alignment = params.alignment,
    };
}

pub fn isDeviceParameterSpace(addr_space: dialects.AddressSpace) bool {
    return switch (addr_space) {
        .host, .device, .unified, .constant => true,
        .shared, .local => false,
    };
}

pub fn isSignedInt(kind: ScalarKind) bool {
    return switch (kind) {
        .i8, .i16, .i32, .i64 => true,
        else => false,
    };
}

pub fn isVec4F32Type(typ: ir.Type) bool {
    const name = typ.getDialectTypeName() orelse return false;
    return std.mem.eql(u8, name, arith_names.vec4xf32);
}

pub fn constantIntValue(value: *ir.Value) ?i64 {
    const defining = value.getDefiningOp() orelse return null;
    const op: *ir.Operation = @ptrCast(@alignCast(defining));
    if (!std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) return null;
    return (ArithDialect.ConstantOp{ .op = op }).getIntValue();
}

pub fn dynamicSharedByteOffset(op: *ir.Operation) abi.Error!u32 {
    const attr = op.getAttrAs(ir.Attribute.IntegerAttr, gpu.attr_names.dynamic_shared_byte_offset) orelse return 0;
    const value = attr.getValue();
    if (value < 0) return error.InvalidArtifact;
    return std.math.cast(u32, value) orelse return error.InvalidArtifact;
}

pub fn intIdentity32(op_kind: gpu.WarpOpKind, signed: bool) u32 {
    return switch (op_kind) {
        .add, .or_, .xor => 0,
        .and_ => 0xffff_ffff,
        .max => if (signed) 0x8000_0000 else 0,
        .min => if (signed) 0x7fff_ffff else 0xffff_ffff,
    };
}
