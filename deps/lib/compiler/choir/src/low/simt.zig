const std = @import("std");
const op_mod = @import("op.zig");

pub const Type = op_mod.Type;

pub const AddressSpace = enum(u8) {
    global,
    shared,
    local,
    constant,
};

pub const Scope = enum(u8) {
    subgroup,
    workgroup,
    device,
    system,
};

pub const Reconvergence = enum(u8) {
    structured_cfg,
    exec_mask_stack,
    sync_barrier,
};

pub const Isa = enum(u8) {
    agx,
    sass,
};

pub const RegisterProfile = struct {
    gpr_count: u8,
    first_allocatable: u8,
    allocatable_limit: u8,
    max_reg_width: u8,
    initial_high_water: u8,
    protect_new: bool,
    weighted_spills: bool,
    slot_bytes: u8 = 4,
    predicates: u8 = 0,
    barriers: u8 = 0,

    pub fn allocatableCount(self: RegisterProfile) u8 {
        return self.allocatable_limit - self.first_allocatable;
    }
};

pub const TargetSpec = struct {
    isa: Isa,
    name: []const u8,
    warp_width: u16,
    reconvergence: Reconvergence,
    max_reconvergence_depth: u8,
    loop_reconvergence_slots: u8 = 1,
    max_local_frame_bytes: u32,
    max_local_frame_offset: u32,
    index_bytes: u8,
    recycle_spill_slots: bool,
    cf_headroom_regs: u32,
    registers: RegisterProfile,

    pub fn canEnterReconvergence(self: TargetSpec, depth: u32, slots: u8) bool {
        return depth + @as(u32, slots) <= @as(u32, self.max_reconvergence_depth);
    }

    pub fn canEnterBranch(self: TargetSpec, depth: u32) bool {
        return self.canEnterReconvergence(depth, 1);
    }

    pub fn canEnterLoop(self: TargetSpec, depth: u32) bool {
        return self.canEnterReconvergence(depth, self.loop_reconvergence_slots);
    }
};

pub const agx_spec = TargetSpec{
    .isa = .agx,
    .name = "metal_agx",
    .warp_width = 32,
    .reconvergence = .exec_mask_stack,
    .max_reconvergence_depth = 15,
    .loop_reconvergence_slots = 3,
    .max_local_frame_bytes = 0xffe0,
    .max_local_frame_offset = 0xffe0,
    .index_bytes = 4,
    .recycle_spill_slots = true,
    .cf_headroom_regs = 8,
    .registers = .{
        .gpr_count = 32,
        .first_allocatable = 0,
        .allocatable_limit = 31,
        .max_reg_width = 2,
        .initial_high_water = 1,
        .protect_new = false,
        .weighted_spills = true,
        .slot_bytes = 4,
        .predicates = 1,
        .barriers = 0,
    },
};

pub const sass_spec = TargetSpec{
    .isa = .sass,
    .name = "cuda_cubin",
    .warp_width = 32,
    .reconvergence = .sync_barrier,
    .max_reconvergence_depth = 16,
    .max_local_frame_bytes = 0x00ff_ff00,
    .max_local_frame_offset = std.math.maxInt(i24),
    .index_bytes = 8,
    .recycle_spill_slots = false,
    .cf_headroom_regs = 48,
    .registers = .{
        .gpr_count = 255,
        .first_allocatable = 2,
        .allocatable_limit = 252,
        .max_reg_width = 4,
        .initial_high_water = 4,
        .protect_new = true,
        .weighted_spills = false,
        .slot_bytes = 4,
        .predicates = 6,
        .barriers = 16,
    },
};

pub fn targetSpec(isa: Isa) TargetSpec {
    return switch (isa) {
        .agx => agx_spec,
        .sass => sass_spec,
    };
}

pub fn regCountForType(ty: Type) ?u8 {
    if (ty.isVector()) {
        const elem_regs = regCountForType(ty.element()) orelse return null;
        return std.math.mul(u8, elem_regs, ty.lanes()) catch null;
    }
    return switch (ty) {
        .i1, .i8, .i16, .i32, .f32 => 1,
        .i64, .f64, .ptr => 2,
        else => null,
    };
}

pub fn byteSizeForType(ty: Type) ?u32 {
    const regs = regCountForType(ty) orelse return null;
    return @as(u32, regs) * 4;
}
