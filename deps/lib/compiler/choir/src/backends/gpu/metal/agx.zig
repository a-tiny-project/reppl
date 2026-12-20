const std = @import("std");
const isa = @import("isa");
const agx = isa.agx;
const control = @import("../control.zig");
const registers = @import("../registers.zig");
const simt = @import("../simt.zig");
const SpillKind = registers.Kind;
const SpillSlot = registers.Slot;
const valueRegSpan = registers.span;
const abi = @import("gpu_abi");
const choir_pkg = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
};
const gpu = @import("dialects").gpu;
const gpu_layout = @import("../layout.zig");
const subgroup = @import("../subgroup.zig");

const ir = choir_pkg.ir;
const dialects = choir_pkg.dialects;

const Allocator = std.mem.Allocator;
const ArithDialect = dialects.ArithDialect;
const AtomicRmwKind = dialects.AtomicRmwKind;
const BuiltinDialect = dialects.BuiltinDialect;
const CmpPredicate = dialects.arith.CmpPredicate;
const FuncDialect = dialects.FuncDialect;
const GpuDialect = gpu.GpuDialect;
const MemrefDialect = dialects.MemrefDialect;
const ScfDialect = dialects.ScfDialect;
const ScalarKind = dialects.arith.ScalarKind;

const scalar_kinds = dialects.arith.ScalarSet.init(&.{
    .bool,
    .index,
    .i8,
    .i16,
    .i32,
    .i64,
    .u8,
    .u16,
    .u32,
    .u64,
    .f16,
    .bf16,
    .f32,
});

const agx_spec = simt.targetSpec(.agx);
const stack_idx_reg: agx.Reg = agx_spec.registers.allocatable_limit;
const default_cf_headroom_regs: u32 = agx_spec.cf_headroom_regs;
const wide_cf_headroom_regs: u32 = agx_spec.cf_headroom_regs * 2;

comptime {
    std.debug.assert(agx_spec.max_local_frame_bytes == agx.archive.max_stack_bytes - 16);
    std.debug.assert(agx_spec.max_local_frame_offset == agx.archive.max_stack_bytes - 16);
}

pub const Arch = enum {
    g16s,
};

pub const EmitOptions = struct {
    arch: Arch = .g16s,
};

pub fn emitAgx(
    result_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusal: ?*abi.Refusal,
) abi.Error![]u8 {
    return emitAgxRecording(result_allocator, result_allocator, entry_name, module, .{}, refusal, null);
}

pub fn emitAgxRecording(
    result_allocator: Allocator,
    working_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    options: EmitOptions,
    refusal: ?*abi.Refusal,
    cause: ?*?@import("passes").PassCause,
) abi.Error![]u8 {
    if (cause) |slot| slot.* = null;
    if (options.arch != .g16s) {
        return abi.Refusal.refuse(
            refusal,
            abi.Refusal.init(.feature, "metal_agx", .{ .name = .init("applegpu_g16s") }, .plain),
        );
    }
    try validateNumerics(module, refusal);
    try @import("../root.zig").requirements.enterRecording(module, .msl_compute, cause);
    try control.validateTargetModule(working_allocator, module, .{}, refusal);

    var emitter = Emitter.init(working_allocator, entry_name, module, refusal);
    defer emitter.deinit();
    return emitter.emit(result_allocator);
}

const RegPool = registers.File(Value, simt.registerLayout(.agx));

fn spillWidth(kind: SpillKind) agx.MemWidth {
    return switch (kind.regCount()) {
        1 => .u32,
        2 => .u64,
        else => unreachable,
    };
}

const ConstVal = struct {
    kind: SpillKind,
    bits: u64,
};

const UnifScalar = struct {
    kind: SpillKind,
    u_slot: agx.UniformReg,
};

const Value = union(enum) {
    bool_reg: agx.Reg,
    u32: agx.Reg,
    s32: agx.Reg,
    u64: agx.Reg,
    i64: agx.Reg,
    f16: agx.Reg,
    bf16: agx.Reg,
    f32: agx.Reg,
    spill: SpillSlot,
    const_val: ConstVal,
    unif_scalar: UnifScalar,
    buf_u: agx.UniformReg,
    shared: u32,
    local: u32,

    pub fn same(a: Value, b: Value) bool {
        return switch (a) {
            .bool_reg => |r| b == .bool_reg and b.bool_reg == r,
            .u32, .s32 => |r| (b == .u32 and b.u32 == r) or (b == .s32 and b.s32 == r),
            .u64, .i64 => |r| (b == .u64 and b.u64 == r) or (b == .i64 and b.i64 == r),
            .f16 => |r| b == .f16 and b.f16 == r,
            .bf16 => |r| b == .bf16 and b.bf16 == r,
            .f32 => |r| b == .f32 and b.f32 == r,
            .spill => |s| b == .spill and b.spill.frame_offset == s.frame_offset and b.spill.kind == s.kind,
            .const_val => |c| b == .const_val and b.const_val.kind == c.kind and b.const_val.bits == c.bits,
            .unif_scalar => |u| b == .unif_scalar and b.unif_scalar.kind == u.kind and b.unif_scalar.u_slot == u.u_slot,
            .buf_u, .shared, .local => false,
        };
    }

    pub fn reloadKind(self: Value) ?SpillKind {
        return switch (self) {
            .spill => |slot| slot.kind,
            .const_val => |c| c.kind,
            .unif_scalar => |u| u.kind,
            else => null,
        };
    }
};

fn valueSpillKind(val: Value) ?SpillKind {
    return if (valueRegSpan(val)) |s| s.kind else val.reloadKind();
}

fn isVirtualValue(val: Value) bool {
    return switch (val) {
        .buf_u, .shared, .local, .const_val, .unif_scalar => true,
        else => false,
    };
}

fn sameStorage(a: Value, b: Value) bool {
    if (valueRegSpan(a)) |sa| {
        if (valueRegSpan(b)) |sb| {
            return sa.overlaps(sb);
        }
        return false;
    }
    if (a == .spill and b == .spill) {
        return a.spill.frame_offset == b.spill.frame_offset;
    }
    return false;
}

const SharedAllocation = struct {
    byte_offset: u32,
    element: ScalarKind,
    extent: u32,
};

const LocalAllocation = struct {
    byte_offset: u32,
    element: ScalarKind,
    extent: u32,
    reg: ?agx.Reg = null,
    def_loop_depth: u32 = 0,
    def_cf_depth: u32 = 0,
};

const LocalAllocaInfo = struct {
    idx: usize,
    def_loop_depth: u32,
    can_promote: bool,
    needs_zero_init: bool = false,
    spans_loop: bool = false,
    promote: bool = false,
    ephemeral: bool = false,
};

const max_promoted_locals: usize = 8;

const MemrefInfo = simt.MemrefInfo;
const alignForwardU32 = simt.alignForwardU32;
const constantIntValue = simt.constantIntValue;
const isSignedInt = simt.isSignedInt;
const isDeviceAddressSpace = simt.isDeviceParameterSpace;

const Emitter = struct {
    allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusals: simt.Refusals,
    items: std.ArrayListUnmanaged(agx.wait.Item) = .empty,
    uniforms: std.ArrayListUnmanaged(agx.archive.UniformBinding) = .empty,
    buffers: std.ArrayListUnmanaged(agx.archive.BufferBinding) = .empty,
    pconst_words: std.ArrayListUnmanaged(u32) = .empty,
    next_uniform: u32 = 0,
    u_grid_dim: ?agx.UniformReg = null,
    u_tg_zero: ?agx.UniformReg = null,
    needs_grid_dim: bool = false,
    regs: RegPool,
    active_coalesced: std.AutoHashMapUnmanaged(*const ir.Value, u32) = .{},
    outer_else_uses: std.AutoHashMapUnmanaged(*const ir.Value, u32) = .{},
    shared_allocs: std.AutoHashMapUnmanaged(u32, SharedAllocation) = .{},
    next_shared_id: u32 = 0,
    static_shared_bytes: u32 = 0,
    total_static_shared: u32 = 0,
    local_allocs: std.AutoHashMapUnmanaged(u32, LocalAllocation) = .{},
    local_alloca_info: std.AutoHashMapUnmanaged(*const ir.Value, LocalAllocaInfo) = .{},
    deferred_local_frees: std.ArrayListUnmanaged(u32) = .empty,
    next_local_id: u32 = 0,
    frame: simt.Frame,
    uses_device_atomics: bool = false,
    uses_stack_ops: bool = false,
    next_label: u32 = 1,
    exec_depth: u32 = 0,
    cf_headroom: u32 = default_cf_headroom_regs,

    const OperationHandler = *const fn (*Emitter, *ir.Operation) abi.Error!void;

    const DivRem = struct {
        quot: agx.Reg,
        rem: agx.Reg,
    };

    fn init(
        allocator: Allocator,
        entry_name: []const u8,
        module: *ir.Operation,
        refusal: ?*abi.Refusal,
    ) Emitter {
        return .{
            .allocator = allocator,
            .regs = .{ .allocator = allocator },
            .frame = simt.Frame.initForTarget(allocator, .agx),
            .entry_name = entry_name,
            .module = module,
            .refusals = .{ .slot = refusal },
        };
    }

    fn deinit(self: *Emitter) void {
        self.regs.deinit();
        self.frame.deinit();
        self.deferred_local_frees.deinit(self.allocator);
        self.local_alloca_info.deinit(self.allocator);
        self.local_allocs.deinit(self.allocator);
        self.shared_allocs.deinit(self.allocator);
        self.outer_else_uses.deinit(self.allocator);
        self.active_coalesced.deinit(self.allocator);
        self.pconst_words.deinit(self.allocator);
        self.buffers.deinit(self.allocator);
        self.uniforms.deinit(self.allocator);
        self.items.deinit(self.allocator);
    }

    fn refuseOp(self: *Emitter, op_name: []const u8, detail: []const u8) abi.Error {
        return self.refusals.op(op_name, detail);
    }

    fn refuseType(self: *Emitter, op_name: []const u8, detail: []const u8) abi.Error {
        return self.refusals.typ(op_name, detail);
    }

    fn refuseSpace(self: *Emitter, op_name: []const u8, detail: []const u8) abi.Error {
        return self.refusals.space(op_name, detail);
    }

    fn refuseControl(self: *Emitter, op_name: []const u8, detail: []const u8) abi.Error {
        return self.refusals.control(op_name, detail);
    }

    fn allocFrameSlot(self: *Emitter, bytes: u32, alignment: u32) abi.Error!u32 {
        return self.frame.allocSlot(bytes, alignment, self.refusals);
    }

    pub fn allocSpillSlot(self: *Emitter, kind: SpillKind) abi.Error!u32 {
        return self.frame.allocSpill(kind, self.refusals);
    }

    fn recycleSpillSlot(self: *Emitter, slot: SpillSlot) void {
        self.frame.recycleSpill(slot);
    }

    pub fn emitStackStoreSlot(self: *Emitter, src_reg: agx.Reg, slot: SpillSlot) abi.Error!void {
        self.uses_stack_ops = true;
        const width = spillWidth(slot.kind);
        const elem_bytes = slot.kind.byteSize();
        const elem_idx = slot.frame_offset / elem_bytes;
        try self.push(.{ .mov_imm = .{ .dst = stack_idx_reg, .value = elem_idx } });
        try self.push(.{ .stack_store = .{
            .val = src_reg,
            .index = stack_idx_reg,
            .width = width,
        } });
    }

    fn emitStackLoadSlot(self: *Emitter, dst_reg: agx.Reg, slot: SpillSlot) abi.Error!void {
        self.uses_stack_ops = true;
        const width = spillWidth(slot.kind);
        const elem_bytes = slot.kind.byteSize();
        const elem_idx = slot.frame_offset / elem_bytes;
        try self.push(.{ .mov_imm = .{ .dst = stack_idx_reg, .value = elem_idx } });
        try self.push(.{ .stack_load = .{
            .dst = dst_reg,
            .index = stack_idx_reg,
            .width = width,
        } });
    }

    fn emitConstIntoReg(self: *Emitter, reg: agx.Reg, c: ConstVal) abi.Error!void {
        if (c.kind.regCount() == 2) {
            try self.push(.{ .mov_imm = .{ .dst = reg, .value = @truncate(c.bits) } });
            try self.push(.{ .mov_imm = .{ .dst = reg + 1, .value = @truncate(c.bits >> 32) } });
        } else {
            try self.push(.{ .mov_imm = .{ .dst = reg, .value = @truncate(c.bits) } });
        }
    }

    fn emitUnifIntoReg(self: *Emitter, reg: agx.Reg, u: UnifScalar) abi.Error!void {
        if (u.kind.regCount() == 2) {
            try self.push(.{ .mov_unif = .{ .dst = reg, .src = u.u_slot } });
            try self.push(.{ .mov_unif = .{ .dst = reg + 1, .src = u.u_slot + 1 } });
        } else {
            try self.push(.{ .mov_unif = .{ .dst = reg, .src = u.u_slot } });
        }
    }

    pub fn freeBoundValue(self: *Emitter, owner: *const ir.Value, val: Value) void {
        self.regs.clearOwnerSpan(owner, val);
        self.freeTempValue(val);
    }

    fn alloc1(self: *Emitter) abi.Error!agx.Reg {
        if (try self.regs.acquire(self, 1)) |r| return r;
        return self.refuseOp("metal_agx", "register_budget_exceeded");
    }

    fn alloc2(self: *Emitter) abi.Error!agx.Reg {
        if (try self.regs.acquire(self, 2)) |r| return r;
        return self.refuseOp("metal_agx", "register_pair_budget_exceeded");
    }

    pub fn allocForWidth(self: *Emitter, width: u8) abi.Error!agx.Reg {
        return switch (width) {
            1 => self.alloc1(),
            2 => self.alloc2(),
            else => error.InvalidArtifact,
        };
    }

    fn spillKindForIrType(self: *Emitter, typ: ir.Type, op_name: []const u8) abi.Error!SpillKind {
        if (memrefInfo(typ) != null) return self.refuseOp("metal_agx", "non_value_carried_type");
        const kind = try scalarKind(self, typ, op_name);
        return switch (kind) {
            .bool => .bool_reg,
            .index, .u8, .u16, .u32 => .u32,
            .i8, .i16, .i32 => .s32,
            .u64 => .u64,
            .i64 => .i64,
            .f16 => .f16,
            .bf16 => .bf16,
            .f32 => .f32,
            else => self.refuseType(op_name, @tagName(kind)),
        };
    }

    fn allocCarriedForKind(self: *Emitter, kind: SpillKind) abi.Error!Value {
        return self.regs.carried(self, kind, self.cf_headroom);
    }

    fn allocCarriedForValue(self: *Emitter, val: Value) abi.Error!Value {
        const kind = valueSpillKind(val) orelse return self.refuseOp("metal_agx", "non_value_carried_type");
        return self.allocCarriedForKind(kind);
    }

    fn allocCarriedForType(self: *Emitter, typ: ir.Type, op_name: []const u8) abi.Error!Value {
        const kind = try self.spillKindForIrType(typ, op_name);
        return self.allocCarriedForKind(kind);
    }

    pub fn allocTempNoSpill(self: *Emitter, val: Value) abi.Error!Value {
        const kind = valueSpillKind(val) orelse return self.refuseOp("metal_agx", "non_value_carried_type");
        return self.regs.temporary(self, kind);
    }

    fn allocUniforms(self: *Emitter, count: u32, align_even: bool) abi.Error!agx.UniformReg {
        if (align_even and (self.next_uniform & 1) != 0) self.next_uniform += 1;
        if (self.next_uniform + count > 64) {
            return self.refuseOp("metal_agx", "uniform_budget_exceeded");
        }
        const start: agx.UniformReg = @intCast(self.next_uniform);
        self.next_uniform += count;
        return start;
    }

    fn allocLike(self: *Emitter, val: Value) abi.Error!Value {
        const kind = valueSpillKind(val) orelse return self.refuseOp("metal_agx", "non_value_carried_type");
        const reg = try self.allocForWidth(kind.regCount());
        return kind.makeValue(Value, reg);
    }

    fn push(self: *Emitter, inst: agx.Inst) abi.Error!void {
        self.items.append(self.allocator, .{ .inst = inst }) catch return error.OutOfMemory;
    }

    fn pushLabel(self: *Emitter, label: u32) abi.Error!void {
        self.items.append(self.allocator, .{ .label = label }) catch return error.OutOfMemory;
    }

    fn pushJmpAny(self: *Emitter, label: u32) abi.Error!void {
        self.items.append(self.allocator, .{ .jmp_exec_any = label }) catch return error.OutOfMemory;
    }

    fn pushJmpNone(self: *Emitter, label: u32) abi.Error!void {
        self.items.append(self.allocator, .{ .jmp_exec_none = label }) catch return error.OutOfMemory;
    }

    fn freshLabel(self: *Emitter) u32 {
        const id = self.next_label;
        self.next_label += 1;
        return id;
    }

    fn bind(self: *Emitter, value: *const ir.Value, val: Value) abi.Error!void {
        try self.regs.bind(value, val, .normal);
    }

    fn bindPinned(self: *Emitter, value: *const ir.Value, val: Value) abi.Error!void {
        try self.regs.bind(value, val, .pinned);
    }

    fn lookupRaw(self: *Emitter, value: *const ir.Value) abi.Error!Value {
        const entry = self.regs.values.get(value) orelse return error.InvalidArtifact;
        return entry.val;
    }

    fn require(self: *Emitter, value: *const ir.Value) abi.Error!Value {
        return self.regs.require(self, value);
    }

    pub fn emitReload(self: *Emitter, reg: agx.Reg, val: Value) abi.Error!void {
        switch (val) {
            .spill => |slot| try self.emitStackLoadSlot(reg, slot),
            .const_val => |c| try self.emitConstIntoReg(reg, c),
            .unif_scalar => |u| try self.emitUnifIntoReg(reg, u),
            else => return error.InvalidArtifact,
        }
    }

    pub fn observeOp(self: *Emitter, op: *ir.Operation) void {
        if (std.mem.eql(u8, op.name.name, GpuDialect.GridDimOp.operation_name)) {
            self.needs_grid_dim = true;
        }
        if (std.mem.eql(u8, op.name.name, GpuDialect.ShflSyncOp.operation_name) or
            std.mem.eql(u8, op.name.name, GpuDialect.WarpReduceOp.operation_name) or
            std.mem.eql(u8, op.name.name, GpuDialect.WarpScanOp.operation_name) or
            std.mem.eql(u8, op.name.name, ArithDialect.DivOp.operation_name) or
            std.mem.eql(u8, op.name.name, ArithDialect.RemOp.operation_name))
        {
            self.cf_headroom = @max(self.cf_headroom, wide_cf_headroom_regs);
        }
        const is_div_rem = std.mem.eql(u8, op.name.name, ArithDialect.DivOp.operation_name) or
            std.mem.eql(u8, op.name.name, ArithDialect.RemOp.operation_name);
        for (op.results.items) |res| {
            if (scalar_kinds.kindFromType(res.type)) |k| {
                if (k == .i64 or k == .u64) {
                    self.cf_headroom = @max(self.cf_headroom, if (is_div_rem) @as(u32, 20) else wide_cf_headroom_regs);
                }
            }
        }
        for (op.operands.items) |operand| {
            if (scalar_kinds.kindFromType(operand.value.type)) |k| {
                if (k == .i64 or k == .u64) {
                    self.cf_headroom = @max(self.cf_headroom, if (is_div_rem) @as(u32, 20) else wide_cf_headroom_regs);
                }
            }
        }
    }

    fn releaseOpOperands(self: *Emitter, op: *ir.Operation) abi.Error!void {
        for (op.operands.items) |operand| {
            try self.releaseValueUse(operand.value);
        }
    }

    pub fn releaseValueUse(self: *Emitter, value: *const ir.Value) abi.Error!void {
        const val = try self.regs.release(value) orelse return;
        if (val == .local) {
            const local_id = val.local;
            if (self.local_allocs.getPtr(local_id)) |alloc| {
                if (alloc.reg) |reg| {
                    if (self.regs.loop_depth <= alloc.def_loop_depth and self.regs.cf_depth <= alloc.def_cf_depth) {
                        self.regs.free1(reg);
                        alloc.reg = null;
                    } else {
                        self.deferred_local_frees.append(self.allocator, local_id) catch return error.OutOfMemory;
                    }
                }
            }
            return;
        }
        self.freeBoundValue(value, val);
    }

    fn flushDeferredLocals(self: *Emitter) void {
        var i: usize = 0;
        while (i < self.deferred_local_frees.items.len) {
            const local_id = self.deferred_local_frees.items[i];
            if (self.local_allocs.getPtr(local_id)) |alloc| {
                if (alloc.reg) |reg| {
                    if (self.regs.loop_depth <= alloc.def_loop_depth and self.regs.cf_depth <= alloc.def_cf_depth) {
                        self.regs.free1(reg);
                        alloc.reg = null;
                        _ = self.deferred_local_frees.swapRemove(i);
                        continue;
                    }
                    i += 1;
                    continue;
                }
            }
            _ = self.deferred_local_frees.swapRemove(i);
        }
    }

    fn prescanModule(self: *Emitter, block: *ir.Block) abi.Error!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            if (std.mem.eql(u8, op.name.name, MemrefDialect.AllocOp.operation_name)) {
                const alloc_op = MemrefDialect.AllocOp{ .op = op };
                if (alloc_op.getDynamicSize() != null) {
                    return self.refuseOp(op.name.name, "dynamic_shared_unsupported");
                }
                const info = memrefInfo(alloc_op.getResult().type) orelse return error.InvalidArtifact;
                if (info.addr_space != .shared) {
                    return self.refuseSpace(op.name.name, "shared_alloc_only");
                }
                const size = info.size orelse return error.InvalidArtifact;
                const elem_bytes = elementByteSize(info.element);
                const bytes64 = std.math.mul(u64, size, elem_bytes) catch return error.InvalidArtifact;
                const bytes = std.math.cast(u32, bytes64) orelse return error.InvalidArtifact;
                if (bytes == 0) return error.InvalidArtifact;
                var alignment = std.math.cast(u32, info.alignment orelse elem_bytes) orelse return error.InvalidArtifact;
                if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
                alignment = @max(alignment, @max(elem_bytes, 4));
                const aligned_off = try alignForwardU32(self.static_shared_bytes, alignment);
                self.static_shared_bytes = std.math.add(u32, aligned_off, bytes) catch return error.InvalidArtifact;
            } else if (std.mem.eql(u8, op.name.name, MemrefDialect.AtomicRmwOp.operation_name)) {
                const rmw = MemrefDialect.AtomicRmwOp{ .op = op };
                if (memrefInfo(rmw.getMemref().type)) |info| {
                    if (isDeviceAddressSpace(info.addr_space)) self.uses_device_atomics = true;
                }
            } else if (std.mem.eql(u8, op.name.name, MemrefDialect.AtomicCasOp.operation_name)) {
                const cas = MemrefDialect.AtomicCasOp{ .op = op };
                if (memrefInfo(cas.getMemref().type)) |info| {
                    if (isDeviceAddressSpace(info.addr_space)) self.uses_device_atomics = true;
                }
            }
            for (op.regions.items) |*region| {
                var blocks = region.getBlocks();
                while (blocks.next()) |child| {
                    try self.prescanModule(child);
                }
            }
        }
    }

    fn emit(self: *Emitter, result_allocator: Allocator) abi.Error![]u8 {
        const func = try self.findKernelFunction();
        const entry_block = func.getEntryBlock();

        try self.regs.countUses(self, entry_block, 0);
        try self.prescanModule(entry_block);
        try self.selectPromotedAllocas(entry_block);
        self.total_static_shared = self.static_shared_bytes;
        if (self.total_static_shared > 64 * 1024) {
            return self.refuseOp("metal_agx", "threadgroup_memory_exceeded");
        }
        self.static_shared_bytes = 0;
        if (self.uses_device_atomics) {
            self.frame.bytes = 16;
        }

        try self.emitParameterBindings(func);
        if (self.needs_grid_dim) {
            const u_gd = try self.allocUniforms(3, false);
            self.u_grid_dim = u_gd;
            self.uniforms.append(self.allocator, .{
                .kind = .inline_buffer,
                .buffer_index = 35,
                .count = 3,
                .u_start = u_gd,
                .word_offset = 0,
            }) catch return error.OutOfMemory;
        }
        if (self.total_static_shared > 0) {
            const u_zero = try self.allocUniforms(1, true);
            self.u_tg_zero = u_zero;
            const pconst_word: u32 = @intCast(self.pconst_words.items.len);
            self.pconst_words.append(self.allocator, 0) catch return error.OutOfMemory;
            self.uniforms.append(self.allocator, .{
                .kind = .constant_pool,
                .buffer_index = 0,
                .count = 1,
                .u_start = u_zero,
                .word_offset = pconst_word,
            }) catch return error.OutOfMemory;
        }

        try self.emitBlock(entry_block);

        if (self.items.items.len == 0 or !isTerminalStop(self.items.items[self.items.items.len - 1])) {
            try self.push(.stop);
        }

        var assembled = agx.assemble(self.allocator, self.items.items) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.CompilationFailed,
        };
        defer assembled.deinit(self.allocator);

        var pconst_bytes: std.ArrayListUnmanaged(u8) = .empty;
        defer pconst_bytes.deinit(self.allocator);
        for (self.pconst_words.items) |w| {
            var buf: [4]u8 = undefined;
            std.mem.writeInt(u32, &buf, w, .little);
            pconst_bytes.appendSlice(self.allocator, &buf) catch return error.OutOfMemory;
        }

        const final_shared = @max(self.total_static_shared, self.static_shared_bytes);
        const tgmem_aligned: u32 = if (final_shared == 0) 0 else try alignForwardU32(final_shared, 16);
        const stack_aligned: u32 = if (self.frame.bytes == 0)
            0
        else if (self.uses_stack_ops)
            std.math.add(u32, try alignForwardU32(self.frame.bytes, 16), 16) catch return self.refuseSpace("metal_agx", "local_frame_exceeded")
        else
            try alignForwardU32(self.frame.bytes, 16);

        const unif_words: u32 = if (self.next_uniform == 0) 2 else try alignForwardU32(self.next_uniform, 2);

        const default_cp = [_]u8{ 0x0e, 0x00, 0x00, 0x00 };

        return agx.archive.emit(result_allocator, .{
            .entry = self.entry_name,
            .main_code = assembled.code,
            .cp_code = &default_cp,
            .num_regs = @max(assembled.num_regs, 1),
            .unif_words = unif_words,
            .tgmem_bytes = tgmem_aligned,
            .cscratch_bytes = 0,
            .stack_bytes = stack_aligned,
            .pconst_data = pconst_bytes.items,
            .uniforms = self.uniforms.items,
            .buffers = self.buffers.items,
        }) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.CompilationFailed,
        };
    }

    fn isTerminalStop(item: agx.wait.Item) bool {
        return switch (item) {
            .inst => |inst| inst == .stop,
            else => false,
        };
    }

    fn findKernelFunction(self: *Emitter) abi.Error!FuncDialect.FuncOp {
        return control.findKernelFunction(self.module, self.entry_name);
    }

    fn emitParameterBindings(self: *Emitter, func: FuncDialect.FuncOp) abi.Error!void {
        const args = func.getArguments();
        if (args.len > 35) return self.refuseOp("func.func", "too_many_buffer_bindings");

        var arg_buf_words: u32 = 0;
        var buf_u_slots = self.allocator.alloc(?agx.UniformReg, args.len) catch return error.OutOfMemory;
        defer self.allocator.free(buf_u_slots);
        @memset(buf_u_slots, null);

        for (args, 0..) |arg, index| {
            if (memrefInfo(arg.type)) |memref| {
                if (!isDeviceAddressSpace(memref.addr_space)) {
                    return self.refuseSpace("func.func", "parameter_address_space");
                }
                const u_pair = try self.allocUniforms(2, true);
                buf_u_slots[index] = u_pair;
                self.buffers.append(self.allocator, .{
                    .buffer_index = @intCast(index),
                    .word_offset = u_pair,
                }) catch return error.OutOfMemory;
                arg_buf_words = @max(arg_buf_words, @as(u32, u_pair) + 2);
            }
        }
        if (arg_buf_words > 0) {
            self.uniforms.append(self.allocator, .{
                .kind = .arg_buffer,
                .buffer_index = 0,
                .count = arg_buf_words,
                .u_start = 0,
                .word_offset = 0,
            }) catch return error.OutOfMemory;
        }

        for (args, 0..) |arg, index| {
            if (buf_u_slots[index]) |u_pair| {
                try self.bindPinned(arg, .{ .buf_u = u_pair });
                continue;
            }
            const kind = try scalarKind(self, arg.type, "func.func");
            if (self.regs.remaining(arg) == null) continue;

            const is_64 = (kind == .i64 or kind == .u64);
            const word_count: u32 = if (is_64) 2 else 1;
            const u_slot = try self.allocUniforms(word_count, is_64);
            self.uniforms.append(self.allocator, .{
                .kind = .inline_buffer,
                .buffer_index = @intCast(index),
                .count = word_count,
                .u_start = u_slot,
                .word_offset = 0,
            }) catch return error.OutOfMemory;

            switch (kind) {
                .i64, .u64 => {
                    try self.bindPinned(arg, .{ .unif_scalar = .{
                        .kind = if (kind == .i64) .i64 else .u64,
                        .u_slot = u_slot,
                    } });
                },
                .f32 => {
                    try self.bindPinned(arg, .{ .unif_scalar = .{ .kind = .f32, .u_slot = u_slot } });
                },
                .f16 => {
                    try self.bindPinned(arg, .{ .unif_scalar = .{ .kind = .f16, .u_slot = u_slot } });
                },
                .bf16 => {
                    try self.bindPinned(arg, .{ .unif_scalar = .{ .kind = .bf16, .u_slot = u_slot } });
                },
                .bool => {
                    const raw = try self.alloc1();
                    defer self.regs.free1(raw);
                    const zero = try self.alloc1();
                    defer self.regs.free1(zero);
                    const r = try self.alloc1();
                    try self.push(.{ .mov_unif = .{ .dst = raw, .src = u_slot } });
                    const mask = try self.alloc1();
                    defer self.regs.free1(mask);
                    try self.push(.{ .mov_imm = .{ .dst = mask, .value = 0xff } });
                    try self.push(.{ .bitop = .{ .dst = raw, .a = raw, .b = mask, .op = .@"and" } });
                    try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                    try self.push(.{ .icmpsel_imm = .{ .dst = r, .a = raw, .b = zero, .cmp = .ne } });
                    try self.bind(arg, .{ .bool_reg = r });
                },
                .index, .u32 => {
                    try self.bindPinned(arg, .{ .unif_scalar = .{ .kind = .u32, .u_slot = u_slot } });
                },
                .i32 => {
                    try self.bindPinned(arg, .{ .unif_scalar = .{ .kind = .s32, .u_slot = u_slot } });
                },
                .u8, .u16 => {
                    const raw = try self.alloc1();
                    defer self.regs.free1(raw);
                    try self.push(.{ .mov_unif = .{ .dst = raw, .src = u_slot } });
                    const r = try self.narrowRegister(raw, if (kind == .u8) 8 else 16, false);
                    try self.bind(arg, .{ .u32 = r });
                },
                .i8, .i16 => {
                    const raw = try self.alloc1();
                    defer self.regs.free1(raw);
                    try self.push(.{ .mov_unif = .{ .dst = raw, .src = u_slot } });
                    const r = try self.narrowRegister(raw, if (kind == .i8) 8 else 16, true);
                    try self.bind(arg, .{ .s32 = r });
                },
                else => return self.refuseType("func.func", @tagName(kind)),
            }
        }
    }

    fn emitBlock(self: *Emitter, block: *ir.Block) abi.Error!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            try self.emitOperation(op);
        }
    }

    pub fn emitOperation(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const handler = operation_emitters.get(op.name.name) orelse {
            return self.refuseOp(op.name.name, "unsupported_agx_operation");
        };
        try handler(self, op);
        self.regs.endOp();
        for (op.results.items) |*result| {
            try self.narrowResult(op, result);
            self.regs.endOp();
            self.regs.discardUnused(self, result);
        }
        if (!control.isStructured(op.name.name)) {
            try self.releaseOpOperands(op);
        }
    }

    fn narrowResult(self: *Emitter, op: *ir.Operation, result: *ir.Value) abi.Error!void {
        if (control.isStructured(op.name.name)) return;
        const kind = scalar_kinds.kindFromType(result.type) orelse return;
        const bits: u5 = switch (kind) {
            .i8, .u8 => 8,
            .i16, .u16 => 16,
            else => return,
        };
        const raw_binding = self.regs.values.get(result) orelse return;
        if (raw_binding.val == .const_val) return;
        const input = try self.require(result);
        const reg = try self.asU32(input);
        const out = try self.narrowRegister(reg, bits, kind == .i8 or kind == .i16);
        self.freeBoundValue(result, raw_binding.val);
        try self.bind(result, intValueForKind(kind, out));
    }

    fn narrowRegister(self: *Emitter, input: agx.Reg, bits: u5, signed: bool) abi.Error!agx.Reg {
        const out = try self.alloc1();
        if (signed) {
            const shift: u5 = @intCast(32 - @as(u32, bits));
            const tmp = try self.alloc1();
            defer self.regs.free1(tmp);
            try self.push(.{ .shl_ri = .{ .dst = tmp, .a = input, .shift = shift } });
            try self.push(.{ .asr_ri = .{ .dst = out, .a = tmp, .shift = shift } });
        } else {
            const mask_reg = try self.alloc1();
            defer self.regs.free1(mask_reg);
            const mask: u32 = (@as(u32, 1) << bits) - 1;
            try self.push(.{ .mov_imm = .{ .dst = mask_reg, .value = mask } });
            try self.push(.{ .bitop = .{ .dst = out, .a = input, .b = mask_reg, .op = .@"and" } });
        }
        return out;
    }

    const operation_emitters = std.StaticStringMap(OperationHandler).initComptime(.{
        .{ FuncDialect.ReturnOp.operation_name, rawHandler(emitReturn) },
        .{ GpuDialect.GlobalIdxOp.operation_name, wrappedHandler(GpuDialect.GlobalIdxOp, emitGlobalIdx) },
        .{ GpuDialect.ThreadIdxOp.operation_name, wrappedHandler(GpuDialect.ThreadIdxOp, emitThreadIdx) },
        .{ GpuDialect.BlockIdxOp.operation_name, wrappedHandler(GpuDialect.BlockIdxOp, emitBlockIdx) },
        .{ GpuDialect.BlockDimOp.operation_name, wrappedHandler(GpuDialect.BlockDimOp, emitBlockDim) },
        .{ GpuDialect.GridDimOp.operation_name, wrappedHandler(GpuDialect.GridDimOp, emitGridDim) },
        .{ GpuDialect.LaneIdOp.operation_name, rawHandler(emitLaneId) },
        .{ GpuDialect.WarpIdOp.operation_name, rawHandler(emitWarpId) },
        .{ GpuDialect.ShflSyncOp.operation_name, wrappedHandler(GpuDialect.ShflSyncOp, emitShflSync) },
        .{ GpuDialect.WarpReduceOp.operation_name, wrappedHandler(GpuDialect.WarpReduceOp, emitWarpReduce) },
        .{ GpuDialect.WarpScanOp.operation_name, wrappedHandler(GpuDialect.WarpScanOp, emitWarpScan) },
        .{ GpuDialect.BarrierOp.operation_name, wrappedHandler(GpuDialect.BarrierOp, emitBarrier) },
        .{ MemrefDialect.AllocOp.operation_name, wrappedHandler(MemrefDialect.AllocOp, emitAlloc) },
        .{ MemrefDialect.AllocaOp.operation_name, wrappedHandler(MemrefDialect.AllocaOp, emitAlloca) },
        .{ MemrefDialect.LoadOp.operation_name, wrappedHandler(MemrefDialect.LoadOp, emitLoad) },
        .{ MemrefDialect.StoreOp.operation_name, wrappedHandler(MemrefDialect.StoreOp, emitStore) },
        .{ MemrefDialect.AtomicRmwOp.operation_name, wrappedHandler(MemrefDialect.AtomicRmwOp, emitAtomicRmw) },
        .{ MemrefDialect.AtomicCasOp.operation_name, wrappedHandler(MemrefDialect.AtomicCasOp, emitAtomicCas) },
        .{ ArithDialect.ConstantOp.operation_name, wrappedHandler(ArithDialect.ConstantOp, emitConstant) },
        .{ ArithDialect.AddOp.operation_name, rawHandler(emitAdd) },
        .{ ArithDialect.SubOp.operation_name, rawHandler(emitSub) },
        .{ ArithDialect.MulOp.operation_name, rawHandler(emitMul) },
        .{ ArithDialect.UmulhiOp.operation_name, rawHandler(emitUmulhi) },
        .{ ArithDialect.DivOp.operation_name, rawHandler(emitDiv) },
        .{ ArithDialect.RemOp.operation_name, rawHandler(emitRem) },
        .{ ArithDialect.NegOp.operation_name, rawHandler(emitNeg) },
        .{ ArithDialect.AbsOp.operation_name, rawHandler(emitAbs) },
        .{ ArithDialect.MinOp.operation_name, rawHandler(emitMin) },
        .{ ArithDialect.MaxOp.operation_name, rawHandler(emitMax) },
        .{ ArithDialect.AndOp.operation_name, rawHandler(emitAnd) },
        .{ ArithDialect.OrOp.operation_name, rawHandler(emitOr) },
        .{ ArithDialect.XorOp.operation_name, rawHandler(emitXor) },
        .{ ArithDialect.NotOp.operation_name, rawHandler(emitNot) },
        .{ ArithDialect.ShlOp.operation_name, rawHandler(emitShl) },
        .{ ArithDialect.ShrOp.operation_name, rawHandler(emitShr) },
        .{ ArithDialect.UshrOp.operation_name, rawHandler(emitUshr) },
        .{ ArithDialect.CmpOp.operation_name, wrappedHandler(ArithDialect.CmpOp, emitCompare) },
        .{ ArithDialect.SelectOp.operation_name, wrappedHandler(ArithDialect.SelectOp, emitSelect) },
        .{ ArithDialect.CastOp.operation_name, wrappedHandler(ArithDialect.CastOp, emitCast) },
        .{ ArithDialect.BitcastOp.operation_name, wrappedHandler(ArithDialect.BitcastOp, emitBitcast) },
        .{ ArithDialect.FmaOp.operation_name, wrappedHandler(ArithDialect.FmaOp, emitFma) },
        .{ ArithDialect.SqrtOp.operation_name, rawHandler(emitSqrt) },
        .{ ArithDialect.Exp2Op.operation_name, rawHandler(emitExp2) },
        .{ ArithDialect.Log2Op.operation_name, rawHandler(emitLog2) },
        .{ ArithDialect.FloorOp.operation_name, rawHandler(emitFloor) },
        .{ ArithDialect.TruncOp.operation_name, rawHandler(emitTrunc) },
        .{ ArithDialect.RoundOp.operation_name, rawHandler(emitRound) },
        .{ ScfDialect.IfOp.operation_name, wrappedHandler(ScfDialect.IfOp, emitIf) },
        .{ ScfDialect.ForOp.operation_name, wrappedHandler(ScfDialect.ForOp, emitFor) },
        .{ ScfDialect.WhileOp.operation_name, wrappedHandler(ScfDialect.WhileOp, emitWhile) },
    });

    fn rawHandler(comptime method: fn (*Emitter, *ir.Operation) abi.Error!void) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) abi.Error!void {
                try method(self, op);
            }
        }.emit;
    }

    fn wrappedHandler(
        comptime OpType: type,
        comptime method: fn (*Emitter, OpType) abi.Error!void,
    ) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) abi.Error!void {
                try method(self, OpType{ .op = op });
            }
        }.emit;
    }

    fn emitReturn(self: *Emitter, op: *ir.Operation) abi.Error!void {
        if (op.getNumOperands() != 0) return self.refuseOp(op.name.name, "non_void_kernel_return");
        try self.push(.stop);
    }

    fn emitSpecialReg(self: *Emitter, result: *ir.Value, sr: agx.SpecialReg) abi.Error!void {
        const out = try self.alloc1();
        try self.push(.{ .get_sr = .{ .dst = out, .sr = sr } });
        if (sr.is16Bit()) {
            try self.push(.{ .mov_zero_hi = .{ .dst = out } });
        }
        try self.bindBuiltinU32(result, out);
    }

    fn bindBuiltinU32(self: *Emitter, result: *ir.Value, reg32: agx.Reg) abi.Error!void {
        const kind = try scalarKind(self, result.type, "gpu.builtin");
        switch (kind) {
            .u64, .i64 => {
                const pair = try self.alloc2();
                try self.push(.{ .iadd_ri = .{ .dst = pair, .a = reg32, .imm = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = pair + 1, .value = 0 } });
                self.regs.free1(reg32);
                try self.bind(result, if (kind == .i64) .{ .i64 = pair } else .{ .u64 = pair });
            },
            .index, .u32 => try self.bind(result, .{ .u32 = reg32 }),
            .i32 => try self.bind(result, .{ .s32 = reg32 }),
            else => return self.refuseType("gpu.builtin", @tagName(kind)),
        }
    }

    fn emitGlobalIdx(self: *Emitter, op: GpuDialect.GlobalIdxOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const sr: agx.SpecialReg = switch (dim) {
            .x => .gid_x,
            .y => .gid_y,
            .z => .gid_z,
        };
        try self.emitSpecialReg(op.op.getResult(0) orelse return error.InvalidArtifact, sr);
    }

    fn emitThreadIdx(self: *Emitter, op: GpuDialect.ThreadIdxOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const sr: agx.SpecialReg = switch (dim) {
            .x => .tid_x,
            .y => .tid_y,
            .z => .tid_z,
        };
        try self.emitSpecialReg(op.op.getResult(0) orelse return error.InvalidArtifact, sr);
    }

    fn emitBlockIdx(self: *Emitter, op: GpuDialect.BlockIdxOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const sr: agx.SpecialReg = switch (dim) {
            .x => .tgid_x,
            .y => .tgid_y,
            .z => .tgid_z,
        };
        try self.emitSpecialReg(op.op.getResult(0) orelse return error.InvalidArtifact, sr);
    }

    fn emitBlockDim(self: *Emitter, op: GpuDialect.BlockDimOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const sr: agx.SpecialReg = switch (dim) {
            .x => .tpg_x,
            .y => .tpg_y,
            .z => .tpg_z,
        };
        try self.emitSpecialReg(op.op.getResult(0) orelse return error.InvalidArtifact, sr);
    }

    fn emitGridDim(self: *Emitter, op: GpuDialect.GridDimOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const base = self.u_grid_dim orelse return error.InvalidArtifact;
        const off: agx.UniformReg = switch (dim) {
            .x => 0,
            .y => 1,
            .z => 2,
        };
        const out = try self.alloc1();
        try self.push(.{ .mov_unif = .{ .dst = out, .src = base + off } });
        try self.bindBuiltinU32(op.op.getResult(0) orelse return error.InvalidArtifact, out);
    }

    fn emitLaneId(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitSpecialReg(op.getResult(0) orelse return error.InvalidArtifact, .lane_id);
    }

    fn emitWarpId(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitSpecialReg(op.getResult(0) orelse return error.InvalidArtifact, .warp_id);
    }

    fn emitBarrier(self: *Emitter, op: GpuDialect.BarrierOp) abi.Error!void {
        const scope = op.getScope() orelse return error.InvalidArtifact;
        switch (scope) {
            .block => try self.push(.{ .barrier = .{ .scope = .threadgroup } }),
            else => return self.refuseOp(op.op.name.name, "unsupported_barrier_scope"),
        }
    }

    fn requireFullWarpMask(self: *Emitter, op_name: []const u8, mask: *ir.Value) abi.Error!void {
        const v = constantIntValue(mask) orelse return self.refuseOp(op_name, "dynamic_warp_mask");
        const bits: u32 = @truncate(@as(u64, @bitCast(v)));
        if (bits != 0xffff_ffff) return self.refuseOp(op_name, "partial_warp_mask");
    }

    fn emitLaneIdReg(self: *Emitter) abi.Error!agx.Reg {
        const lane = try self.alloc1();
        try self.push(.{ .get_sr = .{ .dst = lane, .sr = .lane_id } });
        try self.push(.{ .mov_zero_hi = .{ .dst = lane } });
        return lane;
    }

    fn emitShflWord(
        self: *Emitter,
        dst: agx.Reg,
        src: agx.Reg,
        mode: gpu.ShuffleMode,
        lane_const: ?u5,
        lane_reg_opt: ?agx.Reg,
        lane_id_reg: ?agx.Reg,
    ) abi.Error!void {
        if (lane_const) |c| {
            switch (mode) {
                .sync => {
                    try self.push(.{ .simd_shuffle_imm = .{
                        .dst = dst,
                        .src = src,
                        .lane = c,
                        .mode = .idx,
                        .scope = .simd,
                    } });
                },
                .xor => {
                    try self.push(.{ .simd_shuffle_imm = .{
                        .dst = dst,
                        .src = src,
                        .lane = c,
                        .mode = .xor,
                        .scope = if (c <= 3) .quad else .simd,
                    } });
                },
                .up => {
                    const tmp = try self.alloc1();
                    defer self.regs.free1(tmp);
                    const delta_r = try self.alloc1();
                    defer self.regs.free1(delta_r);
                    try self.push(.{ .simd_shuffle_imm = .{
                        .dst = tmp,
                        .src = src,
                        .lane = c,
                        .mode = .up,
                        .scope = .simd,
                    } });
                    try self.push(.{ .mov_imm = .{ .dst = delta_r, .value = c } });
                    try self.push(.{ .icmpsel_rr = .{
                        .dst = dst,
                        .a = lane_id_reg.?,
                        .b = delta_r,
                        .cmp = .uge,
                        .true_reg = tmp,
                        .false_reg = src,
                    } });
                },
                .down => {
                    const tmp = try self.alloc1();
                    defer self.regs.free1(tmp);
                    const limit_r = try self.alloc1();
                    defer self.regs.free1(limit_r);
                    try self.push(.{ .simd_shuffle_imm = .{
                        .dst = tmp,
                        .src = src,
                        .lane = c,
                        .mode = .down,
                        .scope = .simd,
                    } });
                    try self.push(.{ .mov_imm = .{ .dst = limit_r, .value = 31 - @as(u32, c) } });
                    try self.push(.{ .icmpsel_rr = .{
                        .dst = dst,
                        .a = lane_id_reg.?,
                        .b = limit_r,
                        .cmp = .ule,
                        .true_reg = tmp,
                        .false_reg = src,
                    } });
                },
            }
            return;
        }

        const lane_m = lane_reg_opt.?;
        const lane_id = lane_id_reg.?;
        const target = try self.alloc1();
        defer self.regs.free1(target);
        switch (mode) {
            .sync => {
                try self.push(.{ .iadd_ri = .{ .dst = target, .a = lane_m, .imm = 0 } });
            },
            .xor => {
                try self.push(.{ .bitop = .{ .dst = target, .a = lane_id, .b = lane_m, .op = .xor } });
            },
            .up => {
                const diff = try self.alloc1();
                defer self.regs.free1(diff);
                try self.push(.{ .isub_rr = .{ .dst = diff, .a = lane_id, .b = lane_m } });
                try self.push(.{ .icmpsel_rr = .{
                    .dst = target,
                    .a = lane_id,
                    .b = lane_m,
                    .cmp = .uge,
                    .true_reg = diff,
                    .false_reg = lane_id,
                } });
            },
            .down => {
                const sum = try self.alloc1();
                defer self.regs.free1(sum);
                const c31 = try self.alloc1();
                defer self.regs.free1(c31);
                const limit_r = try self.alloc1();
                defer self.regs.free1(limit_r);
                try self.push(.{ .iadd_rr = .{ .dst = sum, .a = lane_id, .b = lane_m } });
                try self.push(.{ .mov_imm = .{ .dst = c31, .value = 31 } });
                try self.push(.{ .isub_rr = .{ .dst = limit_r, .a = c31, .b = lane_m } });
                try self.push(.{ .icmpsel_rr = .{
                    .dst = target,
                    .a = lane_id,
                    .b = limit_r,
                    .cmp = .ule,
                    .true_reg = sum,
                    .false_reg = lane_id,
                } });
            },
        }
        try self.emitDynamicIdxShuffle(dst, src, target);
    }

    fn emitDynamicIdxShuffle(self: *Emitter, dst: agx.Reg, src: agx.Reg, target: agx.Reg) abi.Error!void {
        const base = try self.alloc1();
        defer self.regs.free1(base);
        const t = try self.alloc1();
        defer self.regs.free1(t);
        const v = try self.alloc1();
        defer self.regs.free1(v);
        try self.push(.{ .mov_imm = .{ .dst = t, .value = 0x1c } });
        try self.push(.{ .bitop = .{ .dst = base, .a = target, .b = t, .op = .@"and" } });
        try self.push(.{ .simd_shuffle_reg = .{
            .dst = dst,
            .src = src,
            .lane = base,
            .mode = .idx,
            .scope = .simd,
        } });
        inline for ([_]u7{ 1, 2, 3 }) |k| {
            try self.push(.{ .iadd_ri = .{ .dst = t, .a = base, .imm = k } });
            try self.push(.{ .simd_shuffle_reg = .{
                .dst = v,
                .src = src,
                .lane = t,
                .mode = .idx,
                .scope = .simd,
            } });
            try self.push(.{ .icmpsel_rr = .{
                .dst = dst,
                .a = target,
                .b = t,
                .cmp = .eq,
                .true_reg = v,
                .false_reg = dst,
            } });
        }
    }

    fn emitShflSync(self: *Emitter, op: GpuDialect.ShflSyncOp) abi.Error!void {
        try self.requireFullWarpMask(op.op.name.name, op.getMask());
        const result = op.getResult();
        const mode = op.getMode() orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.op.name.name);
        const src = try self.require(op.getSrc());

        const lane_val = op.getLaneOrDelta();
        var lane_const: ?u5 = null;
        var lane_m: ?agx.Reg = null;
        defer if (lane_m) |r| self.regs.free1(r);

        if (constantIntValue(lane_val)) |cv| {
            if (cv >= 0 and cv <= 31) {
                lane_const = @intCast(cv);
            }
        }
        if (lane_const == null) {
            const lane_raw = try self.asU32(try self.require(lane_val));
            const mask31 = try self.alloc1();
            defer self.regs.free1(mask31);
            const masked = try self.alloc1();
            try self.push(.{ .mov_imm = .{ .dst = mask31, .value = 31 } });
            try self.push(.{ .bitop = .{ .dst = masked, .a = lane_raw, .b = mask31, .op = .@"and" } });
            lane_m = masked;
        }

        const needs_lane_id = mode == .up or mode == .down or lane_const == null;
        const lane_id: ?agx.Reg = if (needs_lane_id) try self.emitLaneIdReg() else null;
        defer if (lane_id) |r| self.regs.free1(r);

        switch (kind) {
            .bool => {
                const out = try self.alloc1();
                try self.emitShflWord(out, try self.asBool(src), mode, lane_const, lane_m, lane_id);
                try self.bind(result, .{ .bool_reg = out });
            },
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const out = try self.alloc1();
                try self.emitShflWord(out, try self.asU32(src), mode, lane_const, lane_m, lane_id);
                try self.bind(result, intValueForKind(kind, out));
            },
            .f16 => {
                const out = try self.alloc1();
                try self.emitShflWord(out, try self.asF16(src), mode, lane_const, lane_m, lane_id);
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const out = try self.alloc1();
                try self.emitShflWord(out, try self.asBf16(src), mode, lane_const, lane_m, lane_id);
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.emitShflWord(out, try self.asF32(src), mode, lane_const, lane_m, lane_id);
                try self.bind(result, .{ .f32 = out });
            },
            .i64, .u64 => {
                const s = try self.asU64(src);
                const out = try self.alloc2();
                try self.emitShflWord(out, s, mode, lane_const, lane_m, lane_id);
                try self.emitShflWord(out + 1, s + 1, mode, lane_const, lane_m, lane_id);
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitWarpCombineInt32(self: *Emitter, dst: agx.Reg, a: agx.Reg, b: agx.Reg, op_kind: gpu.WarpOpKind, signed: bool) abi.Error!void {
        switch (op_kind) {
            .add => try self.push(.{ .iadd_rr = .{ .dst = dst, .a = a, .b = b } }),
            .min => try self.push(.{ .minmax = .{ .dst = dst, .a = a, .b = b, .op = if (signed) .smin else .umin } }),
            .max => try self.push(.{ .minmax = .{ .dst = dst, .a = a, .b = b, .op = if (signed) .smax else .umax } }),
            .and_ => try self.push(.{ .bitop = .{ .dst = dst, .a = a, .b = b, .op = .@"and" } }),
            .or_ => try self.push(.{ .bitop = .{ .dst = dst, .a = a, .b = b, .op = .@"or" } }),
            .xor => try self.push(.{ .bitop = .{ .dst = dst, .a = a, .b = b, .op = .xor } }),
        }
    }

    fn emitWarpCombineInt64(self: *Emitter, dst: agx.Reg, a: agx.Reg, b: agx.Reg, op_kind: gpu.WarpOpKind, signed: bool) abi.Error!void {
        switch (op_kind) {
            .add => try self.emitAdd64(dst, a, b),
            .min, .max => {
                const is_max = (op_kind == .max);
                const pred: agx.IntCmp = if (signed)
                    (if (is_max) .sgt else .slt)
                else
                    (if (is_max) .ugt else .ult);
                const cond = try self.emitCmp64(a, b, pred);
                defer self.regs.free1(cond);
                const zero = try self.alloc1();
                defer self.regs.free1(zero);
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .icmpsel_rr = .{ .dst = dst, .a = cond, .b = zero, .cmp = .ne, .true_reg = a, .false_reg = b } });
                try self.push(.{ .icmpsel_rr = .{ .dst = dst + 1, .a = cond, .b = zero, .cmp = .ne, .true_reg = a + 1, .false_reg = b + 1 } });
            },
            .and_ => {
                try self.push(.{ .bitop = .{ .dst = dst, .a = a, .b = b, .op = .@"and" } });
                try self.push(.{ .bitop = .{ .dst = dst + 1, .a = a + 1, .b = b + 1, .op = .@"and" } });
            },
            .or_ => {
                try self.push(.{ .bitop = .{ .dst = dst, .a = a, .b = b, .op = .@"or" } });
                try self.push(.{ .bitop = .{ .dst = dst + 1, .a = a + 1, .b = b + 1, .op = .@"or" } });
            },
            .xor => {
                try self.push(.{ .bitop = .{ .dst = dst, .a = a, .b = b, .op = .xor } });
                try self.push(.{ .bitop = .{ .dst = dst + 1, .a = a + 1, .b = b + 1, .op = .xor } });
            },
        }
    }

    fn emitWarpCombineFloat(self: *Emitter, dst: agx.Reg, a: agx.Reg, b: agx.Reg, op_kind: gpu.WarpOpKind, kind: ScalarKind) abi.Error!void {
        switch (op_kind) {
            .add => switch (kind) {
                .f16 => try self.push(.{ .fadd_f16 = .{ .dst = dst, .a = a, .b = b } }),
                .bf16 => try self.push(.{ .fadd_bf16 = .{ .dst = dst, .a = a, .b = b } }),
                .f32 => try self.push(.{ .fadd = .{ .dst = dst, .a = a, .b = b } }),
                else => unreachable,
            },
            .min, .max => {
                const is_max = (op_kind == .max);
                const out = try self.emitExactFloatMinMaxKind(a, b, kind, is_max);
                defer self.regs.free1(out);
                try self.push(.{ .iadd_ri = .{ .dst = dst, .a = out, .imm = 0 } });
            },
            .and_, .or_, .xor => return self.refuseOp("metal_agx", "bitwise_float_warp_op"),
        }
    }

    fn emitWarpReduce(self: *Emitter, op: GpuDialect.WarpReduceOp) abi.Error!void {
        try self.requireFullWarpMask(op.op.name.name, op.getMask());
        const result = op.getResult();
        const op_kind = op.getOpKind() orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.op.name.name);
        const value = try self.require(op.getValue());

        switch (kind) {
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const acc = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = acc, .a = try self.asU32(value), .imm = 0 } });
                const other = try self.alloc1();
                defer self.regs.free1(other);
                const signed = isSignedInt(kind);
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    try self.push(.{ .simd_shuffle_imm = .{
                        .dst = other,
                        .src = acc,
                        .lane = @intCast(delta),
                        .mode = .xor,
                        .scope = if (delta <= 2) .quad else .simd,
                    } });
                    try self.emitWarpCombineInt32(acc, acc, other, op_kind, signed);
                }
                try self.bind(result, intValueForKind(kind, acc));
            },
            .i64, .u64 => {
                const s = try self.asU64(value);
                const acc = try self.alloc2();
                try self.push(.{ .iadd_ri = .{ .dst = acc, .a = s, .imm = 0 } });
                try self.push(.{ .iadd_ri = .{ .dst = acc + 1, .a = s + 1, .imm = 0 } });
                const other = try self.alloc2();
                defer self.regs.free2(other);
                const signed = (kind == .i64);
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    const scope: agx.ShuffleScope = if (delta <= 2) .quad else .simd;
                    try self.push(.{ .simd_shuffle_imm = .{ .dst = other, .src = acc, .lane = @intCast(delta), .mode = .xor, .scope = scope } });
                    try self.push(.{ .simd_shuffle_imm = .{ .dst = other + 1, .src = acc + 1, .lane = @intCast(delta), .mode = .xor, .scope = scope } });
                    try self.emitWarpCombineInt64(acc, acc, other, op_kind, signed);
                }
                try self.bind(result, if (signed) .{ .i64 = acc } else .{ .u64 = acc });
            },
            .f16, .bf16, .f32 => {
                if (op_kind == .and_ or op_kind == .or_ or op_kind == .xor) {
                    return self.refuseOp(op.op.name.name, "bitwise_float_warp_op");
                }
                const s = try self.asFloatReg(value, kind);
                const acc = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = acc, .a = s, .imm = 0 } });
                const other = try self.alloc1();
                defer self.regs.free1(other);
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    try self.push(.{ .simd_shuffle_imm = .{
                        .dst = other,
                        .src = acc,
                        .lane = @intCast(delta),
                        .mode = .xor,
                        .scope = if (delta <= 2) .quad else .simd,
                    } });
                    try self.emitWarpCombineFloat(acc, acc, other, op_kind, kind);
                }
                try self.bind(result, floatValueForKind(kind, acc));
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn intIdentity32(op_kind: gpu.WarpOpKind, kind: ScalarKind) u32 {
        return switch (op_kind) {
            .add, .or_, .xor => 0,
            .and_ => 0xffff_ffff,
            .min => switch (kind) {
                .i8 => 127,
                .u8 => 255,
                .i16 => 32767,
                .u16 => 65535,
                .i32 => 0x7fff_ffff,
                .u32, .index => 0xffff_ffff,
                else => unreachable,
            },
            .max => switch (kind) {
                .i8 => @bitCast(@as(i32, -128)),
                .u8 => 0,
                .i16 => @bitCast(@as(i32, -32768)),
                .u16 => 0,
                .i32 => 0x8000_0000,
                .u32, .index => 0,
                else => unreachable,
            },
        };
    }

    fn intIdentity64(op_kind: gpu.WarpOpKind, signed: bool) u64 {
        return switch (op_kind) {
            .add, .or_, .xor => 0,
            .and_ => 0xffff_ffff_ffff_ffff,
            .min => if (signed) 0x7fff_ffff_ffff_ffff else 0xffff_ffff_ffff_ffff,
            .max => if (signed) 0x8000_0000_0000_0000 else 0,
        };
    }

    fn floatFormatForKind(kind: ScalarKind) subgroup.FloatFormat {
        return switch (kind) {
            .f16 => .f16,
            .bf16 => .bf16,
            .f32 => .f32,
            else => unreachable,
        };
    }

    fn emitWarpScan(self: *Emitter, op: GpuDialect.WarpScanOp) abi.Error!void {
        try self.requireFullWarpMask(op.op.name.name, op.getMask());
        const result = op.getResult();
        const op_kind = op.getOpKind() orelse return error.InvalidArtifact;
        const inclusive = op.isInclusive();
        const kind = try scalarKind(self, result.type, op.op.name.name);
        const value = try self.require(op.getValue());

        const lane_id = try self.emitLaneIdReg();
        defer self.regs.free1(lane_id);
        const off_reg = try self.alloc1();
        defer self.regs.free1(off_reg);

        switch (kind) {
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const acc = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = acc, .a = try self.asU32(value), .imm = 0 } });
                const other = try self.alloc1();
                defer self.regs.free1(other);
                const combined = try self.alloc1();
                defer self.regs.free1(combined);
                const signed = isSignedInt(kind);
                inline for (subgroup.warp_scan_offsets) |offset| {
                    try self.push(.{ .simd_shuffle_imm = .{
                        .dst = other,
                        .src = acc,
                        .lane = @intCast(offset),
                        .mode = .up,
                        .scope = .simd,
                    } });
                    try self.emitWarpCombineInt32(combined, other, acc, op_kind, signed);
                    try self.push(.{ .mov_imm = .{ .dst = off_reg, .value = offset } });
                    try self.push(.{ .icmpsel_rr = .{
                        .dst = acc,
                        .a = lane_id,
                        .b = off_reg,
                        .cmp = .uge,
                        .true_reg = combined,
                        .false_reg = acc,
                    } });
                }
                if (!inclusive) {
                    try self.push(.{ .simd_shuffle_imm = .{ .dst = other, .src = acc, .lane = 1, .mode = .up, .scope = .simd } });
                    try self.push(.{ .mov_imm = .{ .dst = combined, .value = intIdentity32(op_kind, kind) } });
                    try self.push(.{ .mov_imm = .{ .dst = off_reg, .value = 0 } });
                    try self.push(.{ .icmpsel_rr = .{
                        .dst = acc,
                        .a = lane_id,
                        .b = off_reg,
                        .cmp = .eq,
                        .true_reg = combined,
                        .false_reg = other,
                    } });
                }
                try self.bind(result, intValueForKind(kind, acc));
            },
            .i64, .u64 => {
                const s = try self.asU64(value);
                const acc = try self.alloc2();
                try self.push(.{ .iadd_ri = .{ .dst = acc, .a = s, .imm = 0 } });
                try self.push(.{ .iadd_ri = .{ .dst = acc + 1, .a = s + 1, .imm = 0 } });
                const other = try self.alloc2();
                defer self.regs.free2(other);
                const combined = try self.alloc2();
                defer self.regs.free2(combined);
                const signed = (kind == .i64);
                inline for (subgroup.warp_scan_offsets) |offset| {
                    try self.push(.{ .simd_shuffle_imm = .{ .dst = other, .src = acc, .lane = @intCast(offset), .mode = .up, .scope = .simd } });
                    try self.push(.{ .simd_shuffle_imm = .{ .dst = other + 1, .src = acc + 1, .lane = @intCast(offset), .mode = .up, .scope = .simd } });
                    try self.emitWarpCombineInt64(combined, other, acc, op_kind, signed);
                    try self.push(.{ .mov_imm = .{ .dst = off_reg, .value = offset } });
                    try self.push(.{ .icmpsel_rr = .{ .dst = acc, .a = lane_id, .b = off_reg, .cmp = .uge, .true_reg = combined, .false_reg = acc } });
                    try self.push(.{ .icmpsel_rr = .{ .dst = acc + 1, .a = lane_id, .b = off_reg, .cmp = .uge, .true_reg = combined + 1, .false_reg = acc + 1 } });
                }
                if (!inclusive) {
                    const ident = intIdentity64(op_kind, signed);
                    try self.push(.{ .simd_shuffle_imm = .{ .dst = other, .src = acc, .lane = 1, .mode = .up, .scope = .simd } });
                    try self.push(.{ .simd_shuffle_imm = .{ .dst = other + 1, .src = acc + 1, .lane = 1, .mode = .up, .scope = .simd } });
                    try self.push(.{ .mov_imm = .{ .dst = combined, .value = @truncate(ident) } });
                    try self.push(.{ .mov_imm = .{ .dst = combined + 1, .value = @truncate(ident >> 32) } });
                    try self.push(.{ .mov_imm = .{ .dst = off_reg, .value = 0 } });
                    try self.push(.{ .icmpsel_rr = .{ .dst = acc, .a = lane_id, .b = off_reg, .cmp = .eq, .true_reg = combined, .false_reg = other } });
                    try self.push(.{ .icmpsel_rr = .{ .dst = acc + 1, .a = lane_id, .b = off_reg, .cmp = .eq, .true_reg = combined + 1, .false_reg = other + 1 } });
                }
                try self.bind(result, if (signed) .{ .i64 = acc } else .{ .u64 = acc });
            },
            .f16, .bf16, .f32 => {
                if (op_kind == .and_ or op_kind == .or_ or op_kind == .xor) {
                    return self.refuseOp(op.op.name.name, "bitwise_float_warp_op");
                }
                const s = try self.asFloatReg(value, kind);
                const acc = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = acc, .a = s, .imm = 0 } });
                const other = try self.alloc1();
                defer self.regs.free1(other);
                const combined = try self.alloc1();
                defer self.regs.free1(combined);
                inline for (subgroup.warp_scan_offsets) |offset| {
                    try self.push(.{ .simd_shuffle_imm = .{
                        .dst = other,
                        .src = acc,
                        .lane = @intCast(offset),
                        .mode = .up,
                        .scope = .simd,
                    } });
                    try self.emitWarpCombineFloat(combined, other, acc, op_kind, kind);
                    try self.push(.{ .mov_imm = .{ .dst = off_reg, .value = offset } });
                    try self.push(.{ .icmpsel_rr = .{
                        .dst = acc,
                        .a = lane_id,
                        .b = off_reg,
                        .cmp = .uge,
                        .true_reg = combined,
                        .false_reg = acc,
                    } });
                }
                if (!inclusive) {
                    const ident = subgroup.floatIdentityBits(op_kind, floatFormatForKind(kind)) orelse return self.refuseOp(op.op.name.name, "warp_scan_float_op");
                    try self.push(.{ .simd_shuffle_imm = .{ .dst = other, .src = acc, .lane = 1, .mode = .up, .scope = .simd } });
                    try self.push(.{ .mov_imm = .{ .dst = combined, .value = @truncate(ident) } });
                    try self.push(.{ .mov_imm = .{ .dst = off_reg, .value = 0 } });
                    try self.push(.{ .icmpsel_rr = .{
                        .dst = acc,
                        .a = lane_id,
                        .b = off_reg,
                        .cmp = .eq,
                        .true_reg = combined,
                        .false_reg = other,
                    } });
                }
                try self.bind(result, floatValueForKind(kind, acc));
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitAlloc(self: *Emitter, op: MemrefDialect.AllocOp) abi.Error!void {
        if (op.getDynamicSize() != null) return self.refuseOp(op.op.name.name, "dynamic_shared_unsupported");
        const result = op.getResult();
        const info = memrefInfo(result.type) orelse return error.InvalidArtifact;
        if (info.addr_space != .shared) return self.refuseSpace(op.op.name.name, "shared_alloc_only");
        const size = info.size orelse return error.InvalidArtifact;
        const elem_bytes = elementByteSize(info.element);
        const bytes64 = std.math.mul(u64, size, elem_bytes) catch return error.InvalidArtifact;
        const bytes = std.math.cast(u32, bytes64) orelse return error.InvalidArtifact;
        if (bytes == 0) return error.InvalidArtifact;
        var alignment = std.math.cast(u32, info.alignment orelse elem_bytes) orelse return error.InvalidArtifact;
        if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
        alignment = @max(alignment, @max(elem_bytes, 4));
        const offset = try alignForwardU32(self.static_shared_bytes, alignment);
        self.static_shared_bytes = std.math.add(u32, offset, bytes) catch return error.InvalidArtifact;

        const id = self.next_shared_id;
        self.next_shared_id += 1;
        self.shared_allocs.put(self.allocator, id, .{
            .byte_offset = offset,
            .element = info.element,
            .extent = @intCast(size),
        }) catch return error.OutOfMemory;
        try self.bindPinned(result, .{ .shared = id });
    }

    fn sharedElementIndex(self: *Emitter, alloc: SharedAllocation, idx_reg: agx.Reg) abi.Error!struct { reg: agx.Reg, owned: bool } {
        const elem_bytes = elementByteSize(alloc.element);
        if (alloc.byte_offset == 0) return .{ .reg = idx_reg, .owned = false };
        const elem_off = alloc.byte_offset / elem_bytes;
        const tmp = try self.alloc1();
        if (elem_off <= 127) {
            try self.push(.{ .iadd_ri = .{ .dst = tmp, .a = idx_reg, .imm = @intCast(elem_off) } });
        } else {
            const c = try self.alloc1();
            defer self.regs.free1(c);
            try self.push(.{ .mov_imm = .{ .dst = c, .value = elem_off } });
            try self.push(.{ .iadd_rr = .{ .dst = tmp, .a = idx_reg, .b = c } });
        }
        return .{ .reg = tmp, .owned = true };
    }

    fn collectLocalAllocaUses(
        block: *ir.Block,
        disqualified: *std.AutoHashMapUnmanaged(*const ir.Value, void),
        allocator: Allocator,
    ) abi.Error!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            const is_load = std.mem.eql(u8, op.name.name, MemrefDialect.LoadOp.operation_name);
            const is_store = std.mem.eql(u8, op.name.name, MemrefDialect.StoreOp.operation_name);
            for (op.operands.items, 0..) |operand, idx| {
                const ok = (is_load and idx == 0) or (is_store and idx == 1);
                if (!ok and memrefInfo(operand.value.type) != null) {
                    disqualified.put(allocator, operand.value, {}) catch return error.OutOfMemory;
                }
            }
            for (op.regions.items) |*region| {
                var blocks = region.getBlocks();
                while (blocks.next()) |child| {
                    try collectLocalAllocaUses(child, disqualified, allocator);
                }
            }
        }
    }

    const PromotableAlloca = struct {
        val: *const ir.Value,
        weight: u32,
    };

    fn collectSize1Allocas(
        self: *Emitter,
        block: *ir.Block,
        loop_depth: u32,
        disqualified: *const std.AutoHashMapUnmanaged(*const ir.Value, void),
        next_idx: *usize,
    ) abi.Error!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            if (std.mem.eql(u8, op.name.name, MemrefDialect.AllocaOp.operation_name)) {
                const alloca_op = MemrefDialect.AllocaOp{ .op = op };
                if (alloca_op.getDynamicSize() == null) {
                    const res = alloca_op.getResult();
                    if (!disqualified.contains(res)) {
                        if (memrefInfo(res.type)) |info| {
                            if (info.addr_space == .local and info.size == 1) {
                                const is_1reg = switch (info.element) {
                                    .bool, .index, .i8, .u8, .i16, .u16, .i32, .u32, .f16, .bf16, .f32 => true,
                                    else => false,
                                };
                                const idx = next_idx.*;
                                next_idx.* += 1;
                                self.local_alloca_info.put(self.allocator, res, .{
                                    .idx = idx,
                                    .def_loop_depth = loop_depth,
                                    .can_promote = is_1reg,
                                }) catch return error.OutOfMemory;
                            }
                        }
                    }
                }
            }
            const child_depth = if (std.mem.eql(u8, op.name.name, ScfDialect.ForOp.operation_name) or
                std.mem.eql(u8, op.name.name, ScfDialect.WhileOp.operation_name))
                loop_depth + 1
            else
                loop_depth;
            for (op.regions.items) |*region| {
                var blocks = region.getBlocks();
                while (blocks.next()) |child| {
                    try self.collectSize1Allocas(child, child_depth, disqualified, next_idx);
                }
            }
        }
    }

    fn analyzeAllocaInitBlock(
        self: *Emitter,
        block: *ir.Block,
        loop_depth: u32,
        init_flags: []bool,
    ) abi.Error!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            const name = op.name.name;
            if (std.mem.eql(u8, name, MemrefDialect.AllocaOp.operation_name)) {
                const alloca_op = MemrefDialect.AllocaOp{ .op = op };
                if (self.local_alloca_info.get(alloca_op.getResult())) |info| {
                    init_flags[info.idx] = false;
                }
            } else if (std.mem.eql(u8, name, MemrefDialect.LoadOp.operation_name)) {
                const load_op = MemrefDialect.LoadOp{ .op = op };
                if (self.local_alloca_info.getPtr(load_op.getMemref())) |info| {
                    if (!init_flags[info.idx]) info.needs_zero_init = true;
                    if (loop_depth > info.def_loop_depth) info.spans_loop = true;
                }
            } else if (std.mem.eql(u8, name, MemrefDialect.StoreOp.operation_name)) {
                const store_op = MemrefDialect.StoreOp{ .op = op };
                if (self.local_alloca_info.getPtr(store_op.getMemref())) |info| {
                    init_flags[info.idx] = true;
                    if (loop_depth > info.def_loop_depth) info.spans_loop = true;
                }
            } else if (std.mem.eql(u8, name, ScfDialect.IfOp.operation_name)) {
                const if_op = ScfDialect.IfOp{ .op = op };
                const saved = self.allocator.dupe(bool, init_flags) catch return error.OutOfMemory;
                defer self.allocator.free(saved);
                try self.analyzeAllocaInitBlock(if_op.getThenBlock(), loop_depth, init_flags);
                if (if_op.getElseBlock()) |else_block| {
                    const else_flags = self.allocator.dupe(bool, saved) catch return error.OutOfMemory;
                    defer self.allocator.free(else_flags);
                    try self.analyzeAllocaInitBlock(else_block, loop_depth, else_flags);
                    for (init_flags, else_flags) |*dst, e| {
                        dst.* = dst.* and e;
                    }
                } else {
                    @memcpy(init_flags, saved);
                }
            } else if (std.mem.eql(u8, name, ScfDialect.ForOp.operation_name)) {
                const saved = self.allocator.dupe(bool, init_flags) catch return error.OutOfMemory;
                defer self.allocator.free(saved);
                for (op.regions.items) |*region| {
                    var blocks = region.getBlocks();
                    while (blocks.next()) |child| {
                        try self.analyzeAllocaInitBlock(child, loop_depth + 1, init_flags);
                    }
                }
                @memcpy(init_flags, saved);
            } else if (std.mem.eql(u8, name, ScfDialect.WhileOp.operation_name)) {
                const saved = self.allocator.dupe(bool, init_flags) catch return error.OutOfMemory;
                defer self.allocator.free(saved);
                for (op.regions.items) |*region| {
                    var blocks = region.getBlocks();
                    while (blocks.next()) |child| {
                        try self.analyzeAllocaInitBlock(child, loop_depth + 1, init_flags);
                    }
                }
                @memcpy(init_flags, saved);
            } else if (op.regions.items.len > 0) {
                const saved = self.allocator.dupe(bool, init_flags) catch return error.OutOfMemory;
                defer self.allocator.free(saved);
                for (op.regions.items) |*region| {
                    var blocks = region.getBlocks();
                    while (blocks.next()) |child| {
                        @memcpy(init_flags, saved);
                        try self.analyzeAllocaInitBlock(child, loop_depth, init_flags);
                    }
                }
                @memcpy(init_flags, saved);
            }
        }
    }

    fn selectPromotedAllocas(self: *Emitter, entry_block: *ir.Block) abi.Error!void {
        var disqualified: std.AutoHashMapUnmanaged(*const ir.Value, void) = .{};
        defer disqualified.deinit(self.allocator);
        try collectLocalAllocaUses(entry_block, &disqualified, self.allocator);

        var count: usize = 0;
        try self.collectSize1Allocas(entry_block, 0, &disqualified, &count);
        if (count == 0) return;

        const init_flags = self.allocator.alloc(bool, count) catch return error.OutOfMemory;
        defer self.allocator.free(init_flags);
        @memset(init_flags, false);
        try self.analyzeAllocaInitBlock(entry_block, 0, init_flags);

        if (self.cf_headroom > default_cf_headroom_regs) return;

        var outer_candidates: std.ArrayListUnmanaged(PromotableAlloca) = .empty;
        defer outer_candidates.deinit(self.allocator);

        var it = self.local_alloca_info.iterator();
        while (it.next()) |entry| {
            const info = entry.value_ptr;
            if (!info.can_promote) continue;
            const rem = self.regs.remaining(entry.key_ptr.*) orelse 0;
            if (rem == 0) continue;
            if (!info.spans_loop or info.def_loop_depth > 0) {
                info.ephemeral = true;
                info.promote = true;
            } else {
                const w = self.regs.weight(entry.key_ptr.*);
                if (w >= 4) {
                    outer_candidates.append(self.allocator, .{ .val = entry.key_ptr.*, .weight = w }) catch return error.OutOfMemory;
                }
            }
        }

        var picked: usize = 0;
        while (picked < max_promoted_locals and picked < outer_candidates.items.len) : (picked += 1) {
            var best_idx: usize = picked;
            var j: usize = picked + 1;
            while (j < outer_candidates.items.len) : (j += 1) {
                if (outer_candidates.items[j].weight > outer_candidates.items[best_idx].weight) {
                    best_idx = j;
                }
            }
            if (best_idx != picked) {
                const tmp = outer_candidates.items[picked];
                outer_candidates.items[picked] = outer_candidates.items[best_idx];
                outer_candidates.items[best_idx] = tmp;
            }
            if (self.local_alloca_info.getPtr(outer_candidates.items[picked].val)) |info| {
                info.promote = true;
            }
        }
    }

    fn emitAlloca(self: *Emitter, op: MemrefDialect.AllocaOp) abi.Error!void {
        if (op.getDynamicSize() != null) return self.refuseOp(op.op.name.name, "dynamic_local_alloca");
        const result = op.getResult();
        const info = memrefInfo(result.type) orelse return error.InvalidArtifact;
        if (info.addr_space != .local) return self.refuseSpace(op.op.name.name, "non_local_alloca");
        const size = info.size orelse return error.InvalidArtifact;
        const alloca_info = self.local_alloca_info.get(result);
        const needs_zero_init = if (alloca_info) |ai| ai.needs_zero_init else true;
        const want_promote = if (alloca_info) |ai| ai.promote else false;
        const reg_margin: u32 = if (alloca_info != null and alloca_info.?.ephemeral) 2 else 4;
        if (size == 1 and want_promote and self.regs.freeCount() > self.cf_headroom + reg_margin) {
            if (self.regs.allocForCount(1)) |reg| {
                if (needs_zero_init) {
                    try self.push(.{ .mov_imm = .{ .dst = reg, .value = 0 } });
                }
                const id = self.next_local_id;
                self.next_local_id += 1;
                self.local_allocs.put(self.allocator, id, .{
                    .byte_offset = 0,
                    .element = info.element,
                    .extent = 1,
                    .reg = reg,
                    .def_loop_depth = self.regs.loop_depth,
                    .def_cf_depth = self.regs.cf_depth,
                }) catch return error.OutOfMemory;
                try self.bindPinned(result, .{ .local = id });
                return;
            }
        }
        const elem_bytes = elementByteSize(info.element);
        const bytes64 = std.math.mul(u64, size, elem_bytes) catch return error.InvalidArtifact;
        const bytes = std.math.cast(u32, bytes64) orelse return self.refuseSpace(op.op.name.name, "local_frame_exceeded");
        var alignment = std.math.cast(u32, info.alignment orelse elem_bytes) orelse return error.InvalidArtifact;
        if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
        alignment = @max(alignment, @max(elem_bytes, 4));
        const base = try self.allocFrameSlot(@max(bytes, 1), alignment);

        if (size == 1 and needs_zero_init) {
            self.uses_stack_ops = true;
            const width = try memWidthForKind(self, info.element, op.op.name.name);
            const elem_idx = base / elem_bytes;
            if (width == .u64) {
                const zero = try self.alloc2();
                defer self.regs.free2(zero);
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = zero + 1, .value = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = stack_idx_reg, .value = elem_idx } });
                try self.push(.{ .stack_store = .{ .val = zero, .index = stack_idx_reg, .width = .u64 } });
            } else {
                const zero = try self.alloc1();
                defer self.regs.free1(zero);
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = stack_idx_reg, .value = elem_idx } });
                try self.push(.{ .stack_store = .{ .val = zero, .index = stack_idx_reg, .width = width } });
            }
        }

        const id = self.next_local_id;
        self.next_local_id += 1;
        self.local_allocs.put(self.allocator, id, .{
            .byte_offset = base,
            .element = info.element,
            .extent = std.math.cast(u32, size) orelse return error.InvalidArtifact,
            .def_loop_depth = self.regs.loop_depth,
            .def_cf_depth = self.regs.cf_depth,
        }) catch return error.OutOfMemory;
        try self.bindPinned(result, .{ .local = id });
    }

    fn localElementIndex(self: *Emitter, alloc: LocalAllocation, idx_reg: agx.Reg) abi.Error!agx.Reg {
        const elem_bytes = elementByteSize(alloc.element);
        const elem_off = alloc.byte_offset / elem_bytes;
        if (elem_off == 0) {
            try self.push(.{ .iadd_ri = .{ .dst = stack_idx_reg, .a = idx_reg, .imm = 0 } });
        } else if (elem_off <= 127) {
            try self.push(.{ .iadd_ri = .{ .dst = stack_idx_reg, .a = idx_reg, .imm = @intCast(elem_off) } });
        } else {
            const c = try self.alloc1();
            defer self.regs.free1(c);
            try self.push(.{ .mov_imm = .{ .dst = c, .value = elem_off } });
            try self.push(.{ .iadd_rr = .{ .dst = stack_idx_reg, .a = idx_reg, .b = c } });
        }
        return stack_idx_reg;
    }

    fn scalarValueForKind32(kind: ScalarKind, reg: agx.Reg) abi.Error!Value {
        return switch (kind) {
            .bool => .{ .bool_reg = reg },
            .f16 => .{ .f16 = reg },
            .bf16 => .{ .bf16 = reg },
            .f32 => .{ .f32 = reg },
            .i8, .i16, .i32 => .{ .s32 = reg },
            .u8, .u16, .u32, .index => .{ .u32 = reg },
            else => error.InvalidArtifact,
        };
    }

    fn emitLoad(self: *Emitter, op: MemrefDialect.LoadOp) abi.Error!void {
        const result = op.getResult();
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.op.name.name);
        if (kind != info.element) return error.InvalidArtifact;
        const width = try memWidthForKind(self, kind, op.op.name.name);
        const mem_val = try self.require(op.getMemref());

        if (mem_val == .local) {
            const alloc = self.local_allocs.get(mem_val.local) orelse return error.InvalidArtifact;
            if (alloc.reg) |local_reg| {
                const dst = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = dst, .a = local_reg, .imm = 0 } });
                try self.bind(result, try scalarValueForKind32(kind, dst));
                return;
            }
            self.uses_stack_ops = true;
            const raw_idx = try self.lookupRaw(op.getIndex());
            const eff_idx: agx.Reg = if (raw_idx == .const_val) blk: {
                const elem_bytes = elementByteSize(alloc.element);
                const elem_off = alloc.byte_offset / elem_bytes + @as(u32, @truncate(raw_idx.const_val.bits));
                try self.push(.{ .mov_imm = .{ .dst = stack_idx_reg, .value = elem_off } });
                break :blk stack_idx_reg;
            } else try self.localElementIndex(alloc, try self.asU32(try self.require(op.getIndex())));
            if (width == .u64) {
                const pair = try self.alloc2();
                try self.push(.{ .stack_load = .{ .dst = pair, .index = eff_idx, .width = .u64 } });
                try self.bind(result, if (kind == .i64) .{ .i64 = pair } else .{ .u64 = pair });
            } else {
                const dst = try self.alloc1();
                try self.push(.{ .stack_load = .{ .dst = dst, .index = eff_idx, .width = width } });
                try self.bindLoaded32(result, kind, dst);
            }
            return;
        }

        const idx_reg = try self.asU32(try self.require(op.getIndex()));

        switch (mem_val) {
            .buf_u => |base_u| {
                if (width == .u64) {
                    const pair = try self.alloc2();
                    try self.push(.{ .device_load_indexed = .{ .dst = pair, .base_u = base_u, .index = idx_reg, .width = .u64 } });
                    try self.bind(result, if (kind == .i64) .{ .i64 = pair } else .{ .u64 = pair });
                } else {
                    const dst = try self.alloc1();
                    try self.push(.{ .device_load_indexed = .{ .dst = dst, .base_u = base_u, .index = idx_reg, .width = width } });
                    try self.bindLoaded32(result, kind, dst);
                }
            },
            .shared => |shared_id| {
                const alloc = self.shared_allocs.get(shared_id) orelse return error.InvalidArtifact;
                const u_zero = self.u_tg_zero orelse return error.InvalidArtifact;
                const base_u_half: u8 = u_zero * 2;
                const eff_idx = try self.sharedElementIndex(alloc, idx_reg);
                defer if (eff_idx.owned) self.regs.free1(eff_idx.reg);
                if (width == .u64) {
                    const pair = try self.alloc2();
                    try self.push(.{ .local_load = .{ .dst = pair, .base_u_half = base_u_half, .index = eff_idx.reg, .width = .u64 } });
                    try self.bind(result, if (kind == .i64) .{ .i64 = pair } else .{ .u64 = pair });
                } else {
                    const dst = try self.alloc1();
                    try self.push(.{ .local_load = .{ .dst = dst, .base_u_half = base_u_half, .index = eff_idx.reg, .width = width } });
                    try self.bindLoaded32(result, kind, dst);
                }
            },
            else => return error.InvalidArtifact,
        }
    }

    fn bindLoaded32(self: *Emitter, result: *ir.Value, kind: ScalarKind, reg: agx.Reg) abi.Error!void {
        switch (kind) {
            .bool => {
                const mask = try self.alloc1();
                defer self.regs.free1(mask);
                const zero = try self.alloc1();
                defer self.regs.free1(zero);
                try self.push(.{ .mov_imm = .{ .dst = mask, .value = 0xff } });
                try self.push(.{ .bitop = .{ .dst = reg, .a = reg, .b = mask, .op = .@"and" } });
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .icmpsel_imm = .{ .dst = reg, .a = reg, .b = zero, .cmp = .ne } });
                try self.bind(result, .{ .bool_reg = reg });
            },
            .f16 => try self.bind(result, .{ .f16 = reg }),
            .bf16 => try self.bind(result, .{ .bf16 = reg }),
            .f32 => try self.bind(result, .{ .f32 = reg }),
            .i8, .i16, .i32 => try self.bind(result, .{ .s32 = reg }),
            .u8, .u16, .u32, .index => try self.bind(result, .{ .u32 = reg }),
            else => return error.InvalidArtifact,
        }
    }

    fn emitStore(self: *Emitter, op: MemrefDialect.StoreOp) abi.Error!void {
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, op.getValue().type, op.op.name.name);
        if (kind != info.element) return error.InvalidArtifact;
        const width = try memWidthForKind(self, kind, op.op.name.name);
        const mem_val = try self.require(op.getMemref());

        if (mem_val == .local) {
            const alloc = self.local_allocs.get(mem_val.local) orelse return error.InvalidArtifact;
            if (alloc.reg) |local_reg| {
                const raw_val = try self.lookupRaw(op.getValue());
                if (raw_val == .const_val) {
                    const imm: u32 = if (kind == .bool) (if (raw_val.const_val.bits != 0) 1 else 0) else @truncate(raw_val.const_val.bits);
                    try self.push(.{ .mov_imm = .{ .dst = local_reg, .value = imm } });
                } else {
                    const src_val = try self.require(op.getValue());
                    const src_r = if (kind == .bool) try self.asBool(src_val) else try self.asAny32(src_val);
                    try self.push(.{ .iadd_ri = .{ .dst = local_reg, .a = src_r, .imm = 0 } });
                }
                return;
            }
            self.uses_stack_ops = true;
            const raw_idx = try self.lookupRaw(op.getIndex());
            const src_val = try self.require(op.getValue());
            const eff_idx: agx.Reg = if (raw_idx == .const_val) blk: {
                const elem_bytes = elementByteSize(alloc.element);
                const elem_off = alloc.byte_offset / elem_bytes + @as(u32, @truncate(raw_idx.const_val.bits));
                try self.push(.{ .mov_imm = .{ .dst = stack_idx_reg, .value = elem_off } });
                break :blk stack_idx_reg;
            } else try self.localElementIndex(alloc, try self.asU32(try self.require(op.getIndex())));
            if (width == .u64) {
                const pair = try self.asU64(src_val);
                try self.push(.{ .stack_store = .{ .val = pair, .index = eff_idx, .width = .u64 } });
            } else {
                const reg = try self.asAny32(src_val);
                try self.push(.{ .stack_store = .{ .val = reg, .index = eff_idx, .width = width } });
            }
            return;
        }

        const idx_reg = try self.asU32(try self.require(op.getIndex()));
        const src_val = try self.require(op.getValue());

        switch (mem_val) {
            .buf_u => |base_u| {
                if (width == .u64) {
                    const pair = try self.asU64(src_val);
                    try self.push(.{ .device_store_indexed = .{ .val = pair, .base_u = base_u, .index = idx_reg, .width = .u64 } });
                } else {
                    const reg = try self.asAny32(src_val);
                    try self.push(.{ .device_store_indexed = .{ .val = reg, .base_u = base_u, .index = idx_reg, .width = width } });
                }
            },
            .shared => |shared_id| {
                const alloc = self.shared_allocs.get(shared_id) orelse return error.InvalidArtifact;
                const u_zero = self.u_tg_zero orelse return error.InvalidArtifact;
                const base_u_half: u8 = u_zero * 2;
                const eff_idx = try self.sharedElementIndex(alloc, idx_reg);
                defer if (eff_idx.owned) self.regs.free1(eff_idx.reg);
                if (width == .u64) {
                    const pair = try self.asU64(src_val);
                    try self.push(.{ .local_store = .{ .val = pair, .base_u_half = base_u_half, .index = eff_idx.reg, .width = .u64 } });
                } else {
                    const reg = try self.asAny32(src_val);
                    try self.push(.{ .local_store = .{ .val = reg, .base_u_half = base_u_half, .index = eff_idx.reg, .width = width } });
                }
            },
            else => return error.InvalidArtifact,
        }
    }

    fn emitDeviceElemPtr(self: *Emitter, base_u: agx.UniformReg, idx_reg: agx.Reg, shift: u5) abi.Error!agx.Reg {
        const ptr = try self.alloc2();
        const off_lo = try self.alloc1();
        defer self.regs.free1(off_lo);
        const off_hi = try self.alloc1();
        defer self.regs.free1(off_hi);
        const base_lo = try self.alloc1();
        defer self.regs.free1(base_lo);
        const carry = try self.alloc1();
        defer self.regs.free1(carry);

        if (shift == 0) {
            try self.push(.{ .iadd_ri = .{ .dst = off_lo, .a = idx_reg, .imm = 0 } });
            try self.push(.{ .mov_imm = .{ .dst = off_hi, .value = 0 } });
        } else {
            try self.push(.{ .shl_ri = .{ .dst = off_lo, .a = idx_reg, .shift = shift } });
            try self.push(.{ .lsr_ri = .{ .dst = off_hi, .a = idx_reg, .shift = @intCast(32 - @as(u32, shift)) } });
        }
        try self.push(.{ .mov_unif = .{ .dst = base_lo, .src = base_u } });
        try self.push(.{ .iadd_rr = .{ .dst = ptr, .a = base_lo, .b = off_lo } });
        try self.push(.{ .icmpsel_imm = .{ .dst = carry, .a = ptr, .b = base_lo, .cmp = .ult } });
        try self.push(.{ .iadd_ru = .{ .dst = ptr + 1, .u = base_u + 1, .b = off_hi } });
        try self.push(.{ .iadd_rr = .{ .dst = ptr + 1, .a = ptr + 1, .b = carry } });
        return ptr;
    }

    fn atomicOpForRmw(kind: AtomicRmwKind, scalar: ScalarKind) ?agx.AtomicOp {
        const is_signed = (scalar == .i32);
        return switch (scalar) {
            .index, .i32, .u32 => switch (kind) {
                .add => .add,
                .min => if (is_signed) .smin else .umin,
                .max => if (is_signed) .smax else .umax,
                .bit_and => .@"and",
                .bit_or => .@"or",
                .bit_xor => .xor,
                .exchange => .xchg,
            },
            .f32 => switch (kind) {
                .add => .fadd,
                else => null,
            },
            else => null,
        };
    }

    fn emitAtomicRmw(self: *Emitter, op: MemrefDialect.AtomicRmwOp) abi.Error!void {
        const result = op.getResult();
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.op.name.name);
        if (kind != info.element) return error.InvalidArtifact;
        const rmw_kind = op.getKind() orelse return error.InvalidArtifact;
        const agx_op = atomicOpForRmw(rmw_kind, kind) orelse return self.refuseOp(op.op.name.name, "unsupported_atomic_rmw");
        const mem_val = try self.require(op.getMemref());
        const idx_reg = try self.asU32(try self.require(op.getIndex()));
        const val_reg = try self.asAny32(try self.require(op.getValue()));

        switch (mem_val) {
            .buf_u => |base_u| {
                self.uses_device_atomics = true;
                const ptr = try self.emitDeviceElemPtr(base_u, idx_reg, 2);
                defer self.regs.free2(ptr);
                const val_copy = try self.alloc1();
                defer self.regs.free1(val_copy);
                try self.push(.{ .iadd_ri = .{ .dst = val_copy, .a = val_reg, .imm = 0 } });
                const out = try self.alloc1();
                try self.push(.{ .device_atomic_ptr = .{ .dst = out, .base = ptr, .val = val_copy, .op = agx_op } });
                try self.bindAtomicResult(result, kind, out);
            },
            .shared => |shared_id| {
                if (agx_op == .fadd) return self.refuseOp(op.op.name.name, "shared_f32_atomic_unsupported");
                const alloc = self.shared_allocs.get(shared_id) orelse return error.InvalidArtifact;
                const u_zero = self.u_tg_zero orelse return error.InvalidArtifact;
                const eff_idx = try self.sharedElementIndex(alloc, idx_reg);
                defer if (eff_idx.owned) self.regs.free1(eff_idx.reg);
                const out = try self.alloc1();
                try self.push(.{ .local_atomic = .{
                    .dst = out,
                    .base_u = u_zero,
                    .val = val_reg,
                    .index = eff_idx.reg,
                    .op = agx_op,
                } });
                try self.bindAtomicResult(result, kind, out);
            },
            else => return error.InvalidArtifact,
        }
    }

    fn emitAtomicCas(self: *Emitter, op: MemrefDialect.AtomicCasOp) abi.Error!void {
        const result = op.getResult();
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.op.name.name);
        if (kind != info.element) return error.InvalidArtifact;
        switch (kind) {
            .index, .i32, .u32 => {},
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
        const mem_val = try self.require(op.getMemref());
        const idx_reg = try self.asU32(try self.require(op.getIndex()));
        const expected = try self.asAny32(try self.require(op.getExpected()));
        const desired = try self.asAny32(try self.require(op.getDesired()));

        const cas_pair = try self.alloc2();
        defer self.regs.free2(cas_pair);
        try self.push(.{ .iadd_ri = .{ .dst = cas_pair, .a = desired, .imm = 0 } });
        try self.push(.{ .iadd_ri = .{ .dst = cas_pair + 1, .a = expected, .imm = 0 } });

        switch (mem_val) {
            .buf_u => |base_u| {
                self.uses_device_atomics = true;
                const ptr = try self.emitDeviceElemPtr(base_u, idx_reg, 2);
                defer self.regs.free2(ptr);
                const out = try self.alloc1();
                try self.push(.{ .device_atomic_ptr = .{ .dst = out, .base = ptr, .val = cas_pair, .op = .cas } });
                try self.bindAtomicResult(result, kind, out);
            },
            .shared => |shared_id| {
                const alloc = self.shared_allocs.get(shared_id) orelse return error.InvalidArtifact;
                const u_zero = self.u_tg_zero orelse return error.InvalidArtifact;
                const eff_idx = try self.sharedElementIndex(alloc, idx_reg);
                defer if (eff_idx.owned) self.regs.free1(eff_idx.reg);
                const out = try self.alloc1();
                try self.push(.{ .local_atomic = .{
                    .dst = out,
                    .base_u = u_zero,
                    .val = cas_pair,
                    .index = eff_idx.reg,
                    .op = .cas,
                } });
                try self.bindAtomicResult(result, kind, out);
            },
            else => return error.InvalidArtifact,
        }
    }

    fn bindAtomicResult(self: *Emitter, result: *ir.Value, kind: ScalarKind, reg: agx.Reg) abi.Error!void {
        switch (kind) {
            .f32 => try self.bind(result, .{ .f32 = reg }),
            .i32 => try self.bind(result, .{ .s32 = reg }),
            .u32, .index => try self.bind(result, .{ .u32 = reg }),
            else => return error.InvalidArtifact,
        }
    }

    fn emitConstant(self: *Emitter, op: ArithDialect.ConstantOp) abi.Error!void {
        const result = op.getResult();
        const kind = try scalarKind(self, result.type, op.op.name.name);
        switch (kind) {
            .bool => {
                const attr = op.op.getAttrAs(ir.Attribute.BoolAttr, "value") orelse return error.InvalidArtifact;
                try self.bindPinned(result, .{ .const_val = .{
                    .kind = .bool_reg,
                    .bits = if (attr.getValue()) 1 else 0,
                } });
            },
            .index, .u32 => {
                const val = op.getIntValue() orelse return error.InvalidArtifact;
                const bits: u32 = @truncate(@as(u64, @bitCast(val)));
                try self.bindPinned(result, .{ .const_val = .{ .kind = .u32, .bits = bits } });
            },
            .u8 => {
                const val = op.getIntValue() orelse return error.InvalidArtifact;
                const bits: u32 = @as(u8, @truncate(@as(u64, @bitCast(val))));
                try self.bindPinned(result, .{ .const_val = .{ .kind = .u32, .bits = bits } });
            },
            .u16 => {
                const val = op.getIntValue() orelse return error.InvalidArtifact;
                const bits: u32 = @as(u16, @truncate(@as(u64, @bitCast(val))));
                try self.bindPinned(result, .{ .const_val = .{ .kind = .u32, .bits = bits } });
            },
            .i8 => {
                const val = op.getIntValue() orelse return error.InvalidArtifact;
                const ext: i32 = @as(i8, @truncate(val));
                try self.bindPinned(result, .{ .const_val = .{ .kind = .s32, .bits = @as(u32, @bitCast(ext)) } });
            },
            .i16 => {
                const val = op.getIntValue() orelse return error.InvalidArtifact;
                const ext: i32 = @as(i16, @truncate(val));
                try self.bindPinned(result, .{ .const_val = .{ .kind = .s32, .bits = @as(u32, @bitCast(ext)) } });
            },
            .i32 => {
                const val = op.getIntValue() orelse return error.InvalidArtifact;
                const bits: u32 = @truncate(@as(u64, @bitCast(val)));
                try self.bindPinned(result, .{ .const_val = .{ .kind = .s32, .bits = bits } });
            },
            .i64, .u64 => {
                const val = op.getIntValue() orelse return error.InvalidArtifact;
                const bits: u64 = @bitCast(val);
                try self.bindPinned(result, .{ .const_val = .{
                    .kind = if (kind == .i64) .i64 else .u64,
                    .bits = bits,
                } });
            },
            .f32 => {
                const val = op.getFloatValue() orelse return error.InvalidArtifact;
                const bits = dialects.arith.scalar.float32Bits(val);
                try self.bindPinned(result, .{ .const_val = .{ .kind = .f32, .bits = bits } });
            },
            .f16 => {
                const val = op.getFloatValue() orelse return error.InvalidArtifact;
                const bits = dialects.arith.scalar.float16Bits(val);
                try self.bindPinned(result, .{ .const_val = .{ .kind = .f16, .bits = bits } });
            },
            .bf16 => {
                const val = op.getFloatValue() orelse return error.InvalidArtifact;
                const bits = dialects.arith.scalar.bfloat16Bits(val);
                try self.bindPinned(result, .{ .const_val = .{ .kind = .bf16, .bits = bits } });
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitAdd64(self: *Emitter, dst: agx.Reg, a: agx.Reg, b: agx.Reg) abi.Error!void {
        const lo = try self.alloc1();
        defer self.regs.free1(lo);
        const carry = try self.alloc1();
        defer self.regs.free1(carry);
        const hi = try self.alloc1();
        defer self.regs.free1(hi);
        try self.push(.{ .iadd_rr = .{ .dst = lo, .a = a, .b = b } });
        try self.push(.{ .icmpsel_imm = .{ .dst = carry, .a = lo, .b = a, .cmp = .ult } });
        try self.push(.{ .iadd_rr = .{ .dst = hi, .a = a + 1, .b = b + 1 } });
        try self.push(.{ .iadd_rr = .{ .dst = dst + 1, .a = hi, .b = carry } });
        try self.push(.{ .iadd_ri = .{ .dst = dst, .a = lo, .imm = 0 } });
    }

    fn emitAdd(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const raw_lhs = try self.lookupRaw(op.operands.items[0].value);
                const raw_rhs = try self.lookupRaw(op.operands.items[1].value);
                if (raw_rhs == .const_val and raw_rhs.const_val.bits <= 127) {
                    const lhs = try self.require(op.operands.items[0].value);
                    const out = try self.alloc1();
                    try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asU32(lhs), .imm = @intCast(raw_rhs.const_val.bits) } });
                    try self.bind(result, intValueForKind(kind, out));
                    return;
                }
                if (raw_lhs == .const_val and raw_lhs.const_val.bits <= 127) {
                    const rhs = try self.require(op.operands.items[1].value);
                    const out = try self.alloc1();
                    try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asU32(rhs), .imm = @intCast(raw_lhs.const_val.bits) } });
                    try self.bind(result, intValueForKind(kind, out));
                    return;
                }
                if (raw_lhs == .unif_scalar and raw_lhs.unif_scalar.kind.regCount() == 1) {
                    const rhs = try self.require(op.operands.items[1].value);
                    const out = try self.alloc1();
                    try self.push(.{ .iadd_ru = .{ .dst = out, .u = raw_lhs.unif_scalar.u_slot, .b = try self.asU32(rhs) } });
                    try self.bind(result, intValueForKind(kind, out));
                    return;
                }
                if (raw_rhs == .unif_scalar and raw_rhs.unif_scalar.kind.regCount() == 1) {
                    const lhs = try self.require(op.operands.items[0].value);
                    const out = try self.alloc1();
                    try self.push(.{ .iadd_ru = .{ .dst = out, .u = raw_rhs.unif_scalar.u_slot, .b = try self.asU32(lhs) } });
                    try self.bind(result, intValueForKind(kind, out));
                    return;
                }
            },
            else => {},
        }
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .f16 => {
                const out = try self.alloc1();
                try self.push(.{ .fadd_f16 = .{ .dst = out, .a = try self.asF16(lhs), .b = try self.asF16(rhs) } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const out = try self.alloc1();
                try self.push(.{ .fadd_bf16 = .{ .dst = out, .a = try self.asBf16(lhs), .b = try self.asBf16(rhs) } });
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .fadd = .{ .dst = out, .a = try self.asF32(lhs), .b = try self.asF32(rhs) } });
                try self.bind(result, .{ .f32 = out });
            },
            .i64, .u64 => {
                const out = try self.alloc2();
                try self.emitAdd64(out, try self.asU64(lhs), try self.asU64(rhs));
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd_rr = .{ .dst = out, .a = try self.asU32(lhs), .b = try self.asU32(rhs) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitSub(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .f16 => {
                const out = try self.alloc1();
                try self.push(.{ .fsub_f16 = .{ .dst = out, .a = try self.asF16(lhs), .b = try self.asF16(rhs) } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const out = try self.alloc1();
                try self.push(.{ .fsub_bf16 = .{ .dst = out, .a = try self.asBf16(lhs), .b = try self.asBf16(rhs) } });
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .fsub = .{ .dst = out, .a = try self.asF32(lhs), .b = try self.asF32(rhs) } });
                try self.bind(result, .{ .f32 = out });
            },
            .i64, .u64 => {
                const out = try self.alloc2();
                try self.push(.{ .isub64_rr = .{ .dst = out, .a = try self.asU64(lhs), .b = try self.asU64(rhs) } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .isub_rr = .{ .dst = out, .a = try self.asU32(lhs), .b = try self.asU32(rhs) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitMul(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .f16 => {
                const out = try self.alloc1();
                try self.push(.{ .fmul_f16 = .{ .dst = out, .a = try self.asF16(lhs), .b = try self.asF16(rhs) } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const out = try self.alloc1();
                try self.push(.{ .fmul_bf16 = .{ .dst = out, .a = try self.asBf16(lhs), .b = try self.asBf16(rhs) } });
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .fmul = .{ .dst = out, .a = try self.asF32(lhs), .b = try self.asF32(rhs) } });
                try self.bind(result, .{ .f32 = out });
            },
            .i64, .u64 => {
                const a = try self.asU64(lhs);
                const b = try self.asU64(rhs);
                const out = try self.alloc2();
                try self.push(.{ .umul_wide = .{ .dst = out, .a = a, .b = b } });
                try self.push(.{ .imad = .{ .dst = out + 1, .a = a, .b = b + 1, .c = out + 1 } });
                try self.push(.{ .imad = .{ .dst = out + 1, .a = a + 1, .b = b, .c = out + 1 } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .imul = .{ .dst = out, .a = try self.asU32(lhs), .b = try self.asU32(rhs) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitUmulhi(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .index => {
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = out, .value = 0 } });
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .u8, .i16, .u16 => {
                const shift: u5 = if (kind == .i8 or kind == .u8) 8 else 16;
                const mask_val: u32 = if (kind == .i8 or kind == .u8) 0xff else 0xffff;
                const mask = try self.alloc1();
                defer self.regs.free1(mask);
                const a = try self.alloc1();
                defer self.regs.free1(a);
                const b = try self.alloc1();
                defer self.regs.free1(b);
                const prod = try self.alloc1();
                defer self.regs.free1(prod);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = mask, .value = mask_val } });
                try self.push(.{ .bitop = .{ .dst = a, .a = try self.asU32(lhs), .b = mask, .op = .@"and" } });
                try self.push(.{ .bitop = .{ .dst = b, .a = try self.asU32(rhs), .b = mask, .op = .@"and" } });
                try self.push(.{ .imul = .{ .dst = prod, .a = a, .b = b } });
                try self.push(.{ .lsr_ri = .{ .dst = out, .a = prod, .shift = shift } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u32, .i32 => {
                const pair = try self.alloc2();
                defer self.regs.free2(pair);
                const out = try self.alloc1();
                try self.push(.{ .umul_wide = .{ .dst = pair, .a = try self.asU32(lhs), .b = try self.asU32(rhs) } });
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = pair + 1, .imm = 0 } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64, .i64 => {
                const a = try self.asU64(lhs);
                const b = try self.asU64(rhs);
                const p00 = try self.alloc2();
                defer self.regs.free2(p00);
                const p01 = try self.alloc2();
                defer self.regs.free2(p01);
                const tmp = try self.alloc2();
                defer self.regs.free2(tmp);
                const out = try self.alloc2();
                try self.push(.{ .umul_wide = .{ .dst = p00, .a = a, .b = b } });
                try self.push(.{ .umul_wide = .{ .dst = p01, .a = a, .b = b + 1 } });
                try self.push(.{ .iadd_ri = .{ .dst = tmp, .a = p00 + 1, .imm = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = tmp + 1, .value = 0 } });
                try self.emitAdd64(p01, p01, tmp);
                try self.push(.{ .umul_wide = .{ .dst = p00, .a = a + 1, .b = b } });
                try self.push(.{ .iadd_ri = .{ .dst = tmp, .a = p01, .imm = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = tmp + 1, .value = 0 } });
                try self.emitAdd64(p00, p00, tmp);
                try self.push(.{ .umul_wide = .{ .dst = out, .a = a + 1, .b = b + 1 } });
                try self.push(.{ .iadd_ri = .{ .dst = tmp, .a = p01 + 1, .imm = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = tmp + 1, .value = 0 } });
                try self.emitAdd64(out, out, tmp);
                try self.push(.{ .iadd_ri = .{ .dst = tmp, .a = p00 + 1, .imm = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = tmp + 1, .value = 0 } });
                try self.emitAdd64(out, out, tmp);
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitUdivRem32(self: *Emitter, num_in: agx.Reg, den_in: agx.Reg) abi.Error!DivRem {
        const quot = try self.alloc1();
        const rem = try self.alloc1();
        const num = try self.alloc1();
        defer self.regs.free1(num);
        const cnt = try self.alloc1();
        defer self.regs.free1(cnt);
        const top = try self.alloc1();
        defer self.regs.free1(top);
        const ge = try self.alloc1();
        defer self.regs.free1(ge);
        const diff = try self.alloc1();
        defer self.regs.free1(diff);
        const one = try self.alloc1();
        defer self.regs.free1(one);

        try self.push(.{ .mov_imm = .{ .dst = quot, .value = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = rem, .value = 0 } });
        try self.push(.{ .iadd_ri = .{ .dst = num, .a = num_in, .imm = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = cnt, .value = 32 } });
        try self.push(.{ .mov_imm = .{ .dst = one, .value = 1 } });

        const head_lbl = self.freshLabel();
        try self.push(.push_loop);
        try self.pushLabel(head_lbl);
        try self.push(.{ .lsr_ri = .{ .dst = top, .a = num, .shift = 31 } });
        try self.push(.{ .shl_ri = .{ .dst = num, .a = num, .shift = 1 } });
        try self.push(.{ .shl_ri = .{ .dst = rem, .a = rem, .shift = 1 } });
        try self.push(.{ .bitop = .{ .dst = rem, .a = rem, .b = top, .op = .@"or" } });
        try self.push(.{ .icmpsel_imm = .{ .dst = ge, .a = rem, .b = den_in, .cmp = .uge } });
        try self.push(.{ .isub_rr = .{ .dst = diff, .a = rem, .b = den_in } });
        try self.push(.{ .icmpsel_rr = .{ .dst = rem, .a = rem, .b = den_in, .cmp = .uge, .true_reg = diff, .false_reg = rem } });
        try self.push(.{ .shl_ri = .{ .dst = quot, .a = quot, .shift = 1 } });
        try self.push(.{ .bitop = .{ .dst = quot, .a = quot, .b = ge, .op = .@"or" } });
        try self.push(.{ .isub_rr = .{ .dst = cnt, .a = cnt, .b = one } });
        try self.push(.{ .cmp_zero_p0 = .{ .src = cnt } });
        try self.push(.{ .while_exec = .{ .invert = true } });
        try self.pushJmpAny(head_lbl);
        try self.push(.{ .pop_exec = .{ .depth = 2 } });
        return .{ .quot = quot, .rem = rem };
    }

    fn emitSdivRem32(self: *Emitter, a_in: agx.Reg, b_in: agx.Reg) abi.Error!DivRem {
        const neg_a = try self.alloc1();
        defer self.regs.free1(neg_a);
        const neg_b = try self.alloc1();
        defer self.regs.free1(neg_b);
        const abs_a = try self.alloc1();
        defer self.regs.free1(abs_a);
        const abs_b = try self.alloc1();
        defer self.regs.free1(abs_b);
        const zero = try self.alloc1();
        defer self.regs.free1(zero);

        try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
        try self.push(.{ .ineg = .{ .dst = neg_a, .src = a_in } });
        try self.push(.{ .icmpsel_rr = .{ .dst = abs_a, .a = a_in, .b = zero, .cmp = .slt, .true_reg = neg_a, .false_reg = a_in } });
        try self.push(.{ .ineg = .{ .dst = neg_b, .src = b_in } });
        try self.push(.{ .icmpsel_rr = .{ .dst = abs_b, .a = b_in, .b = zero, .cmp = .slt, .true_reg = neg_b, .false_reg = b_in } });

        const ures = try self.emitUdivRem32(abs_a, abs_b);
        const xor_ab = try self.alloc1();
        defer self.regs.free1(xor_ab);
        const nq = try self.alloc1();
        defer self.regs.free1(nq);
        const nr = try self.alloc1();
        defer self.regs.free1(nr);

        try self.push(.{ .bitop = .{ .dst = xor_ab, .a = a_in, .b = b_in, .op = .xor } });
        try self.push(.{ .ineg = .{ .dst = nq, .src = ures.quot } });
        try self.push(.{ .icmpsel_rr = .{ .dst = ures.quot, .a = xor_ab, .b = zero, .cmp = .slt, .true_reg = nq, .false_reg = ures.quot } });
        try self.push(.{ .ineg = .{ .dst = nr, .src = ures.rem } });
        try self.push(.{ .icmpsel_rr = .{ .dst = ures.rem, .a = a_in, .b = zero, .cmp = .slt, .true_reg = nr, .false_reg = ures.rem } });
        return ures;
    }

    fn emitUdivRem64InPlace(self: *Emitter, num: agx.Reg, den_in: agx.Reg) abi.Error!DivRem {
        const quot = try self.alloc2();
        const rem = try self.alloc2();
        const diff = try self.alloc2();
        defer self.regs.free2(diff);
        const cnt = try self.alloc1();
        defer self.regs.free1(cnt);
        const top = try self.alloc1();
        defer self.regs.free1(top);
        const ge = try self.alloc1();
        defer self.regs.free1(ge);
        const t0 = try self.alloc1();
        defer self.regs.free1(t0);

        try self.push(.{ .mov_imm = .{ .dst = quot, .value = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = quot + 1, .value = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = rem, .value = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = rem + 1, .value = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = cnt, .value = 64 } });

        const head_lbl = self.freshLabel();
        try self.push(.push_loop);
        try self.pushLabel(head_lbl);
        try self.push(.{ .lsr_ri = .{ .dst = top, .a = num + 1, .shift = 31 } });
        try self.push(.{ .lsr_ri = .{ .dst = t0, .a = num, .shift = 31 } });
        try self.push(.{ .shl_ri = .{ .dst = num + 1, .a = num + 1, .shift = 1 } });
        try self.push(.{ .bitop = .{ .dst = num + 1, .a = num + 1, .b = t0, .op = .@"or" } });
        try self.push(.{ .shl_ri = .{ .dst = num, .a = num, .shift = 1 } });
        try self.push(.{ .lsr_ri = .{ .dst = t0, .a = rem, .shift = 31 } });
        try self.push(.{ .shl_ri = .{ .dst = rem + 1, .a = rem + 1, .shift = 1 } });
        try self.push(.{ .bitop = .{ .dst = rem + 1, .a = rem + 1, .b = t0, .op = .@"or" } });
        try self.push(.{ .shl_ri = .{ .dst = rem, .a = rem, .shift = 1 } });
        try self.push(.{ .bitop = .{ .dst = rem, .a = rem, .b = top, .op = .@"or" } });
        try self.push(.{ .icmpsel_imm = .{ .dst = ge, .a = rem + 1, .b = den_in + 1, .cmp = .ugt } });
        try self.push(.{ .icmpsel_imm = .{ .dst = t0, .a = rem, .b = den_in, .cmp = .uge } });
        try self.push(.{ .icmpsel_rr = .{ .dst = ge, .a = rem + 1, .b = den_in + 1, .cmp = .eq, .true_reg = t0, .false_reg = ge } });
        try self.push(.{ .isub64_rr = .{ .dst = diff, .a = rem, .b = den_in } });
        try self.push(.{ .mov_imm = .{ .dst = t0, .value = 0 } });
        try self.push(.{ .icmpsel_rr = .{ .dst = rem, .a = ge, .b = t0, .cmp = .ne, .true_reg = diff, .false_reg = rem } });
        try self.push(.{ .icmpsel_rr = .{ .dst = rem + 1, .a = ge, .b = t0, .cmp = .ne, .true_reg = diff + 1, .false_reg = rem + 1 } });
        try self.push(.{ .lsr_ri = .{ .dst = t0, .a = quot, .shift = 31 } });
        try self.push(.{ .shl_ri = .{ .dst = quot + 1, .a = quot + 1, .shift = 1 } });
        try self.push(.{ .bitop = .{ .dst = quot + 1, .a = quot + 1, .b = t0, .op = .@"or" } });
        try self.push(.{ .shl_ri = .{ .dst = quot, .a = quot, .shift = 1 } });
        try self.push(.{ .bitop = .{ .dst = quot, .a = quot, .b = ge, .op = .@"or" } });
        try self.push(.{ .mov_imm = .{ .dst = t0, .value = 1 } });
        try self.push(.{ .isub_rr = .{ .dst = cnt, .a = cnt, .b = t0 } });
        try self.push(.{ .cmp_zero_p0 = .{ .src = cnt } });
        try self.push(.{ .while_exec = .{ .invert = true } });
        try self.pushJmpAny(head_lbl);
        try self.push(.{ .pop_exec = .{ .depth = 2 } });
        return .{ .quot = quot, .rem = rem };
    }

    fn emitUdivRem64(self: *Emitter, num_in: agx.Reg, den_in: agx.Reg) abi.Error!DivRem {
        const num = try self.alloc2();
        defer self.regs.free2(num);
        try self.push(.{ .iadd_ri = .{ .dst = num, .a = num_in, .imm = 0 } });
        try self.push(.{ .iadd_ri = .{ .dst = num + 1, .a = num_in + 1, .imm = 0 } });
        return self.emitUdivRem64InPlace(num, den_in);
    }

    fn emitSdivRem64(self: *Emitter, a_in: agx.Reg, b_in: agx.Reg) abi.Error!DivRem {
        const abs_a = try self.alloc2();
        var abs_a_live = true;
        defer if (abs_a_live) self.regs.free2(abs_a);
        const abs_b = try self.alloc2();
        var abs_b_live = true;
        defer if (abs_b_live) self.regs.free2(abs_b);

        {
            const zero = try self.alloc2();
            defer self.regs.free2(zero);
            const neg = try self.alloc2();
            defer self.regs.free2(neg);
            try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
            try self.push(.{ .mov_imm = .{ .dst = zero + 1, .value = 0 } });
            try self.push(.{ .isub64_rr = .{ .dst = neg, .a = zero, .b = a_in } });
            try self.push(.{ .icmpsel_rr = .{ .dst = abs_a, .a = a_in + 1, .b = zero, .cmp = .slt, .true_reg = neg, .false_reg = a_in } });
            try self.push(.{ .icmpsel_rr = .{ .dst = abs_a + 1, .a = a_in + 1, .b = zero, .cmp = .slt, .true_reg = neg + 1, .false_reg = a_in + 1 } });
            try self.push(.{ .isub64_rr = .{ .dst = neg, .a = zero, .b = b_in } });
            try self.push(.{ .icmpsel_rr = .{ .dst = abs_b, .a = b_in + 1, .b = zero, .cmp = .slt, .true_reg = neg, .false_reg = b_in } });
            try self.push(.{ .icmpsel_rr = .{ .dst = abs_b + 1, .a = b_in + 1, .b = zero, .cmp = .slt, .true_reg = neg + 1, .false_reg = b_in + 1 } });
        }

        const ures = try self.emitUdivRem64InPlace(abs_a, abs_b);
        self.regs.free2(abs_b);
        abs_b_live = false;
        self.regs.free2(abs_a);
        abs_a_live = false;

        const zero = try self.alloc2();
        defer self.regs.free2(zero);
        const neg = try self.alloc2();
        defer self.regs.free2(neg);
        const xor_hi = try self.alloc1();
        defer self.regs.free1(xor_hi);

        try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = zero + 1, .value = 0 } });
        try self.push(.{ .bitop = .{ .dst = xor_hi, .a = a_in + 1, .b = b_in + 1, .op = .xor } });
        try self.push(.{ .isub64_rr = .{ .dst = neg, .a = zero, .b = ures.quot } });
        try self.push(.{ .icmpsel_rr = .{ .dst = ures.quot, .a = xor_hi, .b = zero, .cmp = .slt, .true_reg = neg, .false_reg = ures.quot } });
        try self.push(.{ .icmpsel_rr = .{ .dst = ures.quot + 1, .a = xor_hi, .b = zero, .cmp = .slt, .true_reg = neg + 1, .false_reg = ures.quot + 1 } });
        try self.push(.{ .isub64_rr = .{ .dst = neg, .a = zero, .b = ures.rem } });
        try self.push(.{ .icmpsel_rr = .{ .dst = ures.rem, .a = a_in + 1, .b = zero, .cmp = .slt, .true_reg = neg, .false_reg = ures.rem } });
        try self.push(.{ .icmpsel_rr = .{ .dst = ures.rem + 1, .a = a_in + 1, .b = zero, .cmp = .slt, .true_reg = neg + 1, .false_reg = ures.rem + 1 } });
        return ures;
    }

    fn emitFdiv32(self: *Emitter, a: agx.Reg, b: agx.Reg) abi.Error!agx.Reg {
        const y = try self.alloc1();
        defer self.regs.free1(y);
        const neg_b = try self.alloc1();
        defer self.regs.free1(neg_b);
        const sign_mask = try self.alloc1();
        defer self.regs.free1(sign_mask);
        const one = try self.alloc1();
        defer self.regs.free1(one);
        const err_r = try self.alloc1();
        defer self.regs.free1(err_r);
        const q = try self.alloc1();

        try self.push(.{ .funary = .{ .dst = y, .src = b, .op = .rcp } });
        try self.push(.{ .mov_imm = .{ .dst = sign_mask, .value = 0x8000_0000 } });
        try self.push(.{ .bitop = .{ .dst = neg_b, .a = b, .b = sign_mask, .op = .xor } });
        try self.push(.{ .mov_imm = .{ .dst = one, .value = 0x3f80_0000 } });
        try self.push(.{ .ffma = .{ .dst = err_r, .a = neg_b, .b = y, .c = one } });
        try self.push(.{ .ffma = .{ .dst = y, .a = y, .b = err_r, .c = y } });
        try self.push(.{ .fmul = .{ .dst = q, .a = a, .b = y } });
        try self.push(.{ .ffma = .{ .dst = err_r, .a = neg_b, .b = q, .c = a } });
        try self.push(.{ .ffma = .{ .dst = q, .a = err_r, .b = y, .c = q } });
        return q;
    }

    fn emitDiv(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .f16 => {
                const a32 = try self.alloc1();
                defer self.regs.free1(a32);
                const b32 = try self.alloc1();
                defer self.regs.free1(b32);
                try self.push(.{ .cvt_f16_f32 = .{ .dst = a32, .src = try self.asF16(lhs) } });
                try self.push(.{ .cvt_f16_f32 = .{ .dst = b32, .src = try self.asF16(rhs) } });
                const q32 = try self.emitFdiv32(a32, b32);
                defer self.regs.free1(q32);
                const out = try self.alloc1();
                try self.push(.{ .cvt_f32_f16 = .{ .dst = out, .src = q32 } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const a32 = try self.alloc1();
                defer self.regs.free1(a32);
                const b32 = try self.alloc1();
                defer self.regs.free1(b32);
                try self.push(.{ .shl_ri = .{ .dst = a32, .a = try self.asBf16(lhs), .shift = 16 } });
                try self.push(.{ .shl_ri = .{ .dst = b32, .a = try self.asBf16(rhs), .shift = 16 } });
                const q32 = try self.emitFdiv32(a32, b32);
                defer self.regs.free1(q32);
                const out = try self.alloc1();
                try self.push(.{ .f32_to_bf16 = .{ .dst = out, .src = q32 } });
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const q = try self.emitFdiv32(try self.asF32(lhs), try self.asF32(rhs));
                try self.bind(result, .{ .f32 = q });
            },
            .index, .u8, .u16, .u32 => {
                const res = try self.emitUdivRem32(try self.asU32(lhs), try self.asU32(rhs));
                self.regs.free1(res.rem);
                try self.bind(result, intValueForKind(kind, res.quot));
            },
            .i8, .i16, .i32 => {
                const res = try self.emitSdivRem32(try self.asU32(lhs), try self.asU32(rhs));
                self.regs.free1(res.rem);
                try self.bind(result, intValueForKind(kind, res.quot));
            },
            .u64 => {
                const res = try self.emitUdivRem64(try self.asU64(lhs), try self.asU64(rhs));
                self.regs.free2(res.rem);
                try self.bind(result, .{ .u64 = res.quot });
            },
            .i64 => {
                const res = try self.emitSdivRem64(try self.asU64(lhs), try self.asU64(rhs));
                self.regs.free2(res.rem);
                try self.bind(result, .{ .i64 = res.quot });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitRem(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .index, .u8, .u16, .u32 => {
                const res = try self.emitUdivRem32(try self.asU32(lhs), try self.asU32(rhs));
                self.regs.free1(res.quot);
                try self.bind(result, intValueForKind(kind, res.rem));
            },
            .i8, .i16, .i32 => {
                const res = try self.emitSdivRem32(try self.asU32(lhs), try self.asU32(rhs));
                self.regs.free1(res.quot);
                try self.bind(result, intValueForKind(kind, res.rem));
            },
            .u64 => {
                const res = try self.emitUdivRem64(try self.asU64(lhs), try self.asU64(rhs));
                self.regs.free2(res.quot);
                try self.bind(result, .{ .u64 = res.rem });
            },
            .i64 => {
                const res = try self.emitSdivRem64(try self.asU64(lhs), try self.asU64(rhs));
                self.regs.free2(res.quot);
                try self.bind(result, .{ .i64 = res.rem });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitNeg(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const src = try self.require(op.operands.items[0].value);
        switch (kind) {
            .f16 => {
                const mask = try self.alloc1();
                defer self.regs.free1(mask);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = mask, .value = 0x8000 } });
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asF16(src), .b = mask, .op = .xor } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const mask = try self.alloc1();
                defer self.regs.free1(mask);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = mask, .value = 0x8000 } });
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asBf16(src), .b = mask, .op = .xor } });
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const mask = try self.alloc1();
                defer self.regs.free1(mask);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = mask, .value = 0x8000_0000 } });
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asF32(src), .b = mask, .op = .xor } });
                try self.bind(result, .{ .f32 = out });
            },
            .i64, .u64 => {
                const zero = try self.alloc2();
                defer self.regs.free2(zero);
                const out = try self.alloc2();
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .mov_imm = .{ .dst = zero + 1, .value = 0 } });
                try self.push(.{ .isub64_rr = .{ .dst = out, .a = zero, .b = try self.asU64(src) } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .ineg = .{ .dst = out, .src = try self.asU32(src) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitAbs(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const src = try self.require(op.operands.items[0].value);
        switch (kind) {
            .f16 => {
                const mask = try self.alloc1();
                defer self.regs.free1(mask);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = mask, .value = 0x7fff } });
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asF16(src), .b = mask, .op = .@"and" } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const mask = try self.alloc1();
                defer self.regs.free1(mask);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = mask, .value = 0x7fff } });
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asBf16(src), .b = mask, .op = .@"and" } });
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const mask = try self.alloc1();
                defer self.regs.free1(mask);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = mask, .value = 0x7fff_ffff } });
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asF32(src), .b = mask, .op = .@"and" } });
                try self.bind(result, .{ .f32 = out });
            },
            .index, .u8, .u16, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asU32(src), .imm = 0 } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64 => {
                const a = try self.asU64(src);
                const out = try self.alloc2();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = a, .imm = 0 } });
                try self.push(.{ .iadd_ri = .{ .dst = out + 1, .a = a + 1, .imm = 0 } });
                try self.bind(result, .{ .u64 = out });
            },
            .i8, .i16, .i32 => {
                const a = try self.asU32(src);
                const neg = try self.alloc1();
                defer self.regs.free1(neg);
                const out = try self.alloc1();
                try self.push(.{ .ineg = .{ .dst = neg, .src = a } });
                try self.push(.{ .minmax = .{ .dst = out, .a = a, .b = neg, .op = .smax } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64 => {
                const a = try self.asU64(src);
                const sign = try self.alloc2();
                defer self.regs.free2(sign);
                const xored = try self.alloc2();
                defer self.regs.free2(xored);
                const out = try self.alloc2();
                try self.push(.{ .asr_ri = .{ .dst = sign, .a = a + 1, .shift = 31 } });
                try self.push(.{ .iadd_ri = .{ .dst = sign + 1, .a = sign, .imm = 0 } });
                try self.push(.{ .bitop = .{ .dst = xored, .a = a, .b = sign, .op = .xor } });
                try self.push(.{ .bitop = .{ .dst = xored + 1, .a = a + 1, .b = sign + 1, .op = .xor } });
                try self.push(.{ .isub64_rr = .{ .dst = out, .a = xored, .b = sign } });
                try self.bind(result, .{ .i64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitExactFloatMinMax(self: *Emitter, a: agx.Reg, b: agx.Reg, is_max: bool) abi.Error!agx.Reg {
        const mag_mask = try self.alloc1();
        defer self.regs.free1(mag_mask);
        const inf_bits = try self.alloc1();
        defer self.regs.free1(inf_bits);
        const sign_bit = try self.alloc1();
        defer self.regs.free1(sign_bit);
        const zero = try self.alloc1();
        defer self.regs.free1(zero);
        const a_nan = try self.alloc1();
        defer self.regs.free1(a_nan);
        const b_nan = try self.alloc1();
        defer self.regs.free1(b_nan);
        const a_key = try self.alloc1();
        defer self.regs.free1(a_key);
        const b_key = try self.alloc1();
        defer self.regs.free1(b_key);
        const tmp = try self.alloc1();
        defer self.regs.free1(tmp);
        const out = try self.alloc1();

        try self.push(.{ .mov_imm = .{ .dst = mag_mask, .value = 0x7fff_ffff } });
        try self.push(.{ .mov_imm = .{ .dst = inf_bits, .value = 0x7f80_0000 } });
        try self.push(.{ .mov_imm = .{ .dst = sign_bit, .value = 0x8000_0000 } });
        try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });

        try self.push(.{ .bitop = .{ .dst = tmp, .a = a, .b = mag_mask, .op = .@"and" } });
        try self.push(.{ .icmpsel_imm = .{ .dst = a_nan, .a = tmp, .b = inf_bits, .cmp = .ugt } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = b, .b = mag_mask, .op = .@"and" } });
        try self.push(.{ .icmpsel_imm = .{ .dst = b_nan, .a = tmp, .b = inf_bits, .cmp = .ugt } });

        try self.push(.{ .lsr_ri = .{ .dst = tmp, .a = a, .shift = 31 } });
        try self.push(.{ .ineg = .{ .dst = tmp, .src = tmp } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = tmp, .b = sign_bit, .op = .@"or" } });
        try self.push(.{ .bitop = .{ .dst = a_key, .a = a, .b = tmp, .op = .xor } });

        try self.push(.{ .lsr_ri = .{ .dst = tmp, .a = b, .shift = 31 } });
        try self.push(.{ .ineg = .{ .dst = tmp, .src = tmp } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = tmp, .b = sign_bit, .op = .@"or" } });
        try self.push(.{ .bitop = .{ .dst = b_key, .a = b, .b = tmp, .op = .xor } });

        const first = if (is_max) b else a;
        const second = if (is_max) a else b;
        try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = a_key, .b = b_key, .cmp = .ule, .true_reg = first, .false_reg = second } });
        try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = b_nan, .b = zero, .cmp = .ne, .true_reg = a, .false_reg = out } });
        try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = a_nan, .b = zero, .cmp = .ne, .true_reg = b, .false_reg = out } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = a_nan, .b = b_nan, .op = .@"and" } });
        try self.push(.{ .mov_imm = .{ .dst = a_key, .value = @truncate(dialects.arith.canonicalNanBits(.f32)) } });
        try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = tmp, .b = zero, .cmp = .ne, .true_reg = a_key, .false_reg = out } });
        return out;
    }

    fn emitExactFloatMinMax16(
        self: *Emitter,
        a: agx.Reg,
        b: agx.Reg,
        is_max: bool,
        inf_imm: u32,
        canon_imm: u32,
    ) abi.Error!agx.Reg {
        const low_mask = try self.alloc1();
        defer self.regs.free1(low_mask);
        const a16 = try self.alloc1();
        defer self.regs.free1(a16);
        const b16 = try self.alloc1();
        defer self.regs.free1(b16);
        const mag_mask = try self.alloc1();
        defer self.regs.free1(mag_mask);
        const inf_bits = try self.alloc1();
        defer self.regs.free1(inf_bits);
        const sign_bit = try self.alloc1();
        defer self.regs.free1(sign_bit);
        const zero = try self.alloc1();
        defer self.regs.free1(zero);
        const a_nan = try self.alloc1();
        defer self.regs.free1(a_nan);
        const b_nan = try self.alloc1();
        defer self.regs.free1(b_nan);
        const a_key = try self.alloc1();
        defer self.regs.free1(a_key);
        const b_key = try self.alloc1();
        defer self.regs.free1(b_key);
        const tmp = try self.alloc1();
        defer self.regs.free1(tmp);
        const out = try self.alloc1();

        try self.push(.{ .mov_imm = .{ .dst = low_mask, .value = 0xffff } });
        try self.push(.{ .bitop = .{ .dst = a16, .a = a, .b = low_mask, .op = .@"and" } });
        try self.push(.{ .bitop = .{ .dst = b16, .a = b, .b = low_mask, .op = .@"and" } });
        try self.push(.{ .mov_imm = .{ .dst = mag_mask, .value = 0x7fff } });
        try self.push(.{ .mov_imm = .{ .dst = inf_bits, .value = inf_imm } });
        try self.push(.{ .mov_imm = .{ .dst = sign_bit, .value = 0x8000 } });
        try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });

        try self.push(.{ .bitop = .{ .dst = tmp, .a = a16, .b = mag_mask, .op = .@"and" } });
        try self.push(.{ .icmpsel_imm = .{ .dst = a_nan, .a = tmp, .b = inf_bits, .cmp = .ugt } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = b16, .b = mag_mask, .op = .@"and" } });
        try self.push(.{ .icmpsel_imm = .{ .dst = b_nan, .a = tmp, .b = inf_bits, .cmp = .ugt } });

        try self.push(.{ .lsr_ri = .{ .dst = tmp, .a = a16, .shift = 15 } });
        try self.push(.{ .ineg = .{ .dst = tmp, .src = tmp } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = tmp, .b = sign_bit, .op = .@"or" } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = tmp, .b = low_mask, .op = .@"and" } });
        try self.push(.{ .bitop = .{ .dst = a_key, .a = a16, .b = tmp, .op = .xor } });

        try self.push(.{ .lsr_ri = .{ .dst = tmp, .a = b16, .shift = 15 } });
        try self.push(.{ .ineg = .{ .dst = tmp, .src = tmp } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = tmp, .b = sign_bit, .op = .@"or" } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = tmp, .b = low_mask, .op = .@"and" } });
        try self.push(.{ .bitop = .{ .dst = b_key, .a = b16, .b = tmp, .op = .xor } });

        const first = if (is_max) b16 else a16;
        const second = if (is_max) a16 else b16;
        try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = a_key, .b = b_key, .cmp = .ule, .true_reg = first, .false_reg = second } });
        try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = b_nan, .b = zero, .cmp = .ne, .true_reg = a16, .false_reg = out } });
        try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = a_nan, .b = zero, .cmp = .ne, .true_reg = b16, .false_reg = out } });
        try self.push(.{ .bitop = .{ .dst = tmp, .a = a_nan, .b = b_nan, .op = .@"and" } });
        try self.push(.{ .mov_imm = .{ .dst = a_key, .value = canon_imm } });
        try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = tmp, .b = zero, .cmp = .ne, .true_reg = a_key, .false_reg = out } });
        return out;
    }

    fn emitExactFloatMinMaxKind(self: *Emitter, a: agx.Reg, b: agx.Reg, kind: ScalarKind, is_max: bool) abi.Error!agx.Reg {
        switch (kind) {
            .f32 => return self.emitExactFloatMinMax(a, b, is_max),
            .f16 => return self.emitExactFloatMinMax16(a, b, is_max, 0x7c00, @truncate(dialects.arith.canonicalNanBits(.f16))),
            .bf16 => return self.emitExactFloatMinMax16(a, b, is_max, 0x7f80, @truncate(dialects.arith.canonicalNanBits(.bf16))),
            else => unreachable,
        }
    }

    fn emitMinMaxOp(self: *Emitter, op: *ir.Operation, is_max: bool) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .f16, .bf16, .f32 => {
                const out = try self.emitExactFloatMinMaxKind(
                    try self.asFloatReg(lhs, kind),
                    try self.asFloatReg(rhs, kind),
                    kind,
                    is_max,
                );
                try self.bind(result, floatValueForKind(kind, out));
            },
            .index, .u8, .u16, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .minmax = .{
                    .dst = out,
                    .a = try self.asU32(lhs),
                    .b = try self.asU32(rhs),
                    .op = if (is_max) .umax else .umin,
                } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i8, .i16, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .minmax = .{
                    .dst = out,
                    .a = try self.asU32(lhs),
                    .b = try self.asU32(rhs),
                    .op = if (is_max) .smax else .smin,
                } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const a = try self.asU64(lhs);
                const b = try self.asU64(rhs);
                const pred: agx.IntCmp = if (kind == .i64)
                    (if (is_max) .sgt else .slt)
                else
                    (if (is_max) .ugt else .ult);
                const cond = try self.emitCmp64(a, b, pred);
                defer self.regs.free1(cond);
                const zero = try self.alloc1();
                defer self.regs.free1(zero);
                const out = try self.alloc2();
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = cond, .b = zero, .cmp = .ne, .true_reg = a, .false_reg = b } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out + 1, .a = cond, .b = zero, .cmp = .ne, .true_reg = a + 1, .false_reg = b + 1 } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitMin(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitMinMaxOp(op, false);
    }

    fn emitMax(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitMinMaxOp(op, true);
    }

    fn emitBitBinary(self: *Emitter, op: *ir.Operation, bit_op: agx.BitOp) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .bool => {
                const out = try self.alloc1();
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asBool(lhs), .b = try self.asBool(rhs), .op = bit_op } });
                try self.bind(result, .{ .bool_reg = out });
            },
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asU32(lhs), .b = try self.asU32(rhs), .op = bit_op } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const a = try self.asU64(lhs);
                const b = try self.asU64(rhs);
                const out = try self.alloc2();
                try self.push(.{ .bitop = .{ .dst = out, .a = a, .b = b, .op = bit_op } });
                try self.push(.{ .bitop = .{ .dst = out + 1, .a = a + 1, .b = b + 1, .op = bit_op } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitAnd(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitBitBinary(op, .@"and");
    }

    fn emitOr(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitBitBinary(op, .@"or");
    }

    fn emitXor(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitBitBinary(op, .xor);
    }

    fn emitNot(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const src = try self.require(op.operands.items[0].value);
        switch (kind) {
            .bool => {
                const one = try self.alloc1();
                defer self.regs.free1(one);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = one, .value = 1 } });
                try self.push(.{ .bitop = .{ .dst = out, .a = try self.asBool(src), .b = one, .op = .xor } });
                try self.bind(result, .{ .bool_reg = out });
            },
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const a = try self.asU32(src);
                const out = try self.alloc1();
                try self.push(.{ .bitop = .{ .dst = out, .a = a, .b = a, .op = .not_a } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const a = try self.asU64(src);
                const out = try self.alloc2();
                try self.push(.{ .bitop = .{ .dst = out, .a = a, .b = a, .op = .not_a } });
                try self.push(.{ .bitop = .{ .dst = out + 1, .a = a + 1, .b = a + 1, .op = .not_a } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitShift64(self: *Emitter, a: agx.Reg, s: agx.Reg, kind: enum { shl, lsr, asr }) abi.Error!agx.Reg {
        const out = try self.alloc2();
        const c32 = try self.alloc1();
        defer self.regs.free1(c32);
        const zero = try self.alloc1();
        defer self.regs.free1(zero);
        const inv = try self.alloc1();
        defer self.regs.free1(inv);
        const s_hi = try self.alloc1();
        defer self.regs.free1(s_hi);
        const t0 = try self.alloc1();
        defer self.regs.free1(t0);
        const t1 = try self.alloc1();
        defer self.regs.free1(t1);
        const cross = try self.alloc1();
        defer self.regs.free1(cross);
        const big = try self.alloc1();
        defer self.regs.free1(big);

        try self.push(.{ .mov_imm = .{ .dst = c32, .value = 32 } });
        try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
        try self.push(.{ .isub_rr = .{ .dst = inv, .a = c32, .b = s } });
        try self.push(.{ .isub_rr = .{ .dst = s_hi, .a = s, .b = c32 } });

        switch (kind) {
            .shl => {
                try self.push(.{ .shl_rr = .{ .dst = t0, .a = a, .shift = s } });
                try self.push(.{ .shl_rr = .{ .dst = t1, .a = a + 1, .shift = s } });
                try self.push(.{ .lsr_rr = .{ .dst = cross, .a = a, .shift = inv } });
                try self.push(.{ .icmpsel_rr = .{ .dst = cross, .a = s, .b = zero, .cmp = .eq, .true_reg = zero, .false_reg = cross } });
                try self.push(.{ .bitop = .{ .dst = t1, .a = t1, .b = cross, .op = .@"or" } });
                try self.push(.{ .shl_rr = .{ .dst = big, .a = a, .shift = s_hi } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = s, .b = c32, .cmp = .ult, .true_reg = t0, .false_reg = zero } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out + 1, .a = s, .b = c32, .cmp = .ult, .true_reg = t1, .false_reg = big } });
            },
            .lsr => {
                try self.push(.{ .lsr_rr = .{ .dst = t0, .a = a, .shift = s } });
                try self.push(.{ .lsr_rr = .{ .dst = t1, .a = a + 1, .shift = s } });
                try self.push(.{ .shl_rr = .{ .dst = cross, .a = a + 1, .shift = inv } });
                try self.push(.{ .icmpsel_rr = .{ .dst = cross, .a = s, .b = zero, .cmp = .eq, .true_reg = zero, .false_reg = cross } });
                try self.push(.{ .bitop = .{ .dst = t0, .a = t0, .b = cross, .op = .@"or" } });
                try self.push(.{ .lsr_rr = .{ .dst = big, .a = a + 1, .shift = s_hi } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = s, .b = c32, .cmp = .ult, .true_reg = t0, .false_reg = big } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out + 1, .a = s, .b = c32, .cmp = .ult, .true_reg = t1, .false_reg = zero } });
            },
            .asr => {
                try self.push(.{ .lsr_rr = .{ .dst = t0, .a = a, .shift = s } });
                try self.push(.{ .asr_rr = .{ .dst = t1, .a = a + 1, .shift = s } });
                try self.push(.{ .shl_rr = .{ .dst = cross, .a = a + 1, .shift = inv } });
                try self.push(.{ .icmpsel_rr = .{ .dst = cross, .a = s, .b = zero, .cmp = .eq, .true_reg = zero, .false_reg = cross } });
                try self.push(.{ .bitop = .{ .dst = t0, .a = t0, .b = cross, .op = .@"or" } });
                try self.push(.{ .asr_rr = .{ .dst = big, .a = a + 1, .shift = s_hi } });
                try self.push(.{ .asr_ri = .{ .dst = inv, .a = a + 1, .shift = 31 } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = s, .b = c32, .cmp = .ult, .true_reg = t0, .false_reg = big } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out + 1, .a = s, .b = c32, .cmp = .ult, .true_reg = t1, .false_reg = inv } });
            },
        }
        return out;
    }

    fn emitShl(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const raw_rhs = try self.lookupRaw(op.operands.items[1].value);
        if (raw_rhs == .const_val and raw_rhs.const_val.bits < 32) {
            switch (kind) {
                .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                    const lhs = try self.require(op.operands.items[0].value);
                    const out = try self.alloc1();
                    try self.push(.{ .shl_ri = .{ .dst = out, .a = try self.asU32(lhs), .shift = @intCast(raw_rhs.const_val.bits) } });
                    try self.bind(result, intValueForKind(kind, out));
                    return;
                },
                else => {},
            }
        }
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .i64, .u64 => {
                const out = try self.emitShift64(try self.asU64(lhs), try self.asU64(rhs), .shl);
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .index => {
                const a = try self.asU32(lhs);
                const s = try self.asU32(rhs);
                const out = try self.alloc1();
                const c32 = try self.alloc1();
                defer self.regs.free1(c32);
                const zero = try self.alloc1();
                defer self.regs.free1(zero);
                try self.push(.{ .shl_rr = .{ .dst = out, .a = a, .shift = s } });
                try self.push(.{ .mov_imm = .{ .dst = c32, .value = 32 } });
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = s, .b = c32, .cmp = .ult, .true_reg = out, .false_reg = zero } });
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .u8, .i16, .u16, .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .shl_rr = .{ .dst = out, .a = try self.asU32(lhs), .shift = try self.asU32(rhs) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitShr(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const raw_rhs = try self.lookupRaw(op.operands.items[1].value);
        if (raw_rhs == .const_val and raw_rhs.const_val.bits < 32) {
            switch (kind) {
                .i8, .i16, .i32 => {
                    const lhs = try self.require(op.operands.items[0].value);
                    const out = try self.alloc1();
                    try self.push(.{ .asr_ri = .{ .dst = out, .a = try self.asU32(lhs), .shift = @intCast(raw_rhs.const_val.bits) } });
                    try self.bind(result, intValueForKind(kind, out));
                    return;
                },
                else => {},
            }
        }
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .i64 => {
                const out = try self.emitShift64(try self.asU64(lhs), try self.asU64(rhs), .asr);
                try self.bind(result, .{ .i64 = out });
            },
            .i8, .i16, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .asr_rr = .{ .dst = out, .a = try self.asU32(lhs), .shift = try self.asU32(rhs) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitUshr(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const raw_rhs = try self.lookupRaw(op.operands.items[1].value);
        if (raw_rhs == .const_val and raw_rhs.const_val.bits < 32) {
            const shift: u5 = @intCast(raw_rhs.const_val.bits);
            switch (kind) {
                .index, .u8, .u16, .u32, .i32 => {
                    const lhs = try self.require(op.operands.items[0].value);
                    const out = try self.alloc1();
                    try self.push(.{ .lsr_ri = .{ .dst = out, .a = try self.asU32(lhs), .shift = shift } });
                    try self.bind(result, intValueForKind(kind, out));
                    return;
                },
                .i8, .i16 => {
                    const lhs = try self.require(op.operands.items[0].value);
                    const bits: u5 = if (kind == .i8) 8 else 16;
                    const masked = try self.narrowRegister(try self.asU32(lhs), bits, false);
                    defer self.regs.free1(masked);
                    const out = try self.alloc1();
                    try self.push(.{ .lsr_ri = .{ .dst = out, .a = masked, .shift = shift } });
                    try self.bind(result, intValueForKind(kind, out));
                    return;
                },
                else => {},
            }
        }
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .i64, .u64 => {
                const out = try self.emitShift64(try self.asU64(lhs), try self.asU64(rhs), .lsr);
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .index => {
                const a = try self.asU32(lhs);
                const s = try self.asU32(rhs);
                const out = try self.alloc1();
                const c32 = try self.alloc1();
                defer self.regs.free1(c32);
                const zero = try self.alloc1();
                defer self.regs.free1(zero);
                try self.push(.{ .lsr_rr = .{ .dst = out, .a = a, .shift = s } });
                try self.push(.{ .mov_imm = .{ .dst = c32, .value = 32 } });
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = s, .b = c32, .cmp = .ult, .true_reg = out, .false_reg = zero } });
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .i16 => {
                const bits: u5 = if (kind == .i8) 8 else 16;
                const masked = try self.narrowRegister(try self.asU32(lhs), bits, false);
                defer self.regs.free1(masked);
                const out = try self.alloc1();
                try self.push(.{ .lsr_rr = .{ .dst = out, .a = masked, .shift = try self.asU32(rhs) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u8, .u16, .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .lsr_rr = .{ .dst = out, .a = try self.asU32(lhs), .shift = try self.asU32(rhs) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitCmp64(self: *Emitter, a: agx.Reg, b: agx.Reg, cmp: agx.IntCmp) abi.Error!agx.Reg {
        const out = try self.alloc1();
        switch (cmp) {
            .eq => {
                const lo = try self.alloc1();
                defer self.regs.free1(lo);
                const hi = try self.alloc1();
                defer self.regs.free1(hi);
                try self.push(.{ .icmpsel_imm = .{ .dst = lo, .a = a, .b = b, .cmp = .eq } });
                try self.push(.{ .icmpsel_imm = .{ .dst = hi, .a = a + 1, .b = b + 1, .cmp = .eq } });
                try self.push(.{ .bitop = .{ .dst = out, .a = lo, .b = hi, .op = .@"and" } });
            },
            .ne => {
                const lo = try self.alloc1();
                defer self.regs.free1(lo);
                const hi = try self.alloc1();
                defer self.regs.free1(hi);
                try self.push(.{ .icmpsel_imm = .{ .dst = lo, .a = a, .b = b, .cmp = .ne } });
                try self.push(.{ .icmpsel_imm = .{ .dst = hi, .a = a + 1, .b = b + 1, .cmp = .ne } });
                try self.push(.{ .bitop = .{ .dst = out, .a = lo, .b = hi, .op = .@"or" } });
            },
            .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge => {
                const hi_strict: agx.IntCmp = switch (cmp) {
                    .ult, .ule => .ult,
                    .ugt, .uge => .ugt,
                    .slt, .sle => .slt,
                    .sgt, .sge => .sgt,
                    else => unreachable,
                };
                const lo_cmp: agx.IntCmp = switch (cmp) {
                    .ult, .slt => .ult,
                    .ule, .sle => .ule,
                    .ugt, .sgt => .ugt,
                    .uge, .sge => .uge,
                    else => unreachable,
                };
                const hs = try self.alloc1();
                defer self.regs.free1(hs);
                const he = try self.alloc1();
                defer self.regs.free1(he);
                const lc = try self.alloc1();
                defer self.regs.free1(lc);
                const tie = try self.alloc1();
                defer self.regs.free1(tie);
                try self.push(.{ .icmpsel_imm = .{ .dst = hs, .a = a + 1, .b = b + 1, .cmp = hi_strict } });
                try self.push(.{ .icmpsel_imm = .{ .dst = he, .a = a + 1, .b = b + 1, .cmp = .eq } });
                try self.push(.{ .icmpsel_imm = .{ .dst = lc, .a = a, .b = b, .cmp = lo_cmp } });
                try self.push(.{ .bitop = .{ .dst = tie, .a = he, .b = lc, .op = .@"and" } });
                try self.push(.{ .bitop = .{ .dst = out, .a = hs, .b = tie, .op = .@"or" } });
            },
        }
        return out;
    }

    fn intCmpFor(pred: CmpPredicate, scalar: ScalarKind) agx.IntCmp {
        const unsigned = dialects.arith.predicate.unsignedOrder(pred, scalar) orelse false;
        return switch (pred) {
            .eq => .eq,
            .ne => .ne,
            .lt, .slt, .ult => if (unsigned) .ult else .slt,
            .le, .sle, .ule => if (unsigned) .ule else .sle,
            .gt, .sgt, .ugt => if (unsigned) .ugt else .sgt,
            .ge, .sge, .uge => if (unsigned) .uge else .sge,
        };
    }

    fn floatCmpFor(pred: CmpPredicate) ?agx.FloatCmp {
        return switch (pred) {
            .eq => .eq,
            .ne => .ne,
            .lt => .lt,
            .le => .le,
            .gt => .gt,
            .ge => .ge,
            else => null,
        };
    }

    fn emitCompare(self: *Emitter, op: ArithDialect.CmpOp) abi.Error!void {
        const pred = op.getPredicate() orelse return error.InvalidArtifact;
        const lhs_ir = op.op.getOperand(0) orelse return error.InvalidArtifact;
        const rhs_ir = op.op.getOperand(1) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, lhs_ir.type, op.op.name.name);
        const lhs = try self.require(lhs_ir);
        const rhs = try self.require(rhs_ir);
        switch (kind) {
            .f16 => {
                const fcmp = floatCmpFor(pred) orelse return error.InvalidArtifact;
                const out = try self.alloc1();
                try self.push(.{ .fcmpsel_f16_imm = .{ .dst = out, .a = try self.asF16(lhs), .b = try self.asF16(rhs), .cmp = fcmp } });
                try self.push(.{ .mov_zero_hi = .{ .dst = out } });
                try self.bind(op.getResult(), .{ .bool_reg = out });
            },
            .bf16 => {
                const fcmp = floatCmpFor(pred) orelse return error.InvalidArtifact;
                const out = try self.alloc1();
                try self.push(.{ .fcmpsel_bf16_imm = .{ .dst = out, .a = try self.asBf16(lhs), .b = try self.asBf16(rhs), .cmp = fcmp } });
                try self.push(.{ .mov_zero_hi = .{ .dst = out } });
                try self.bind(op.getResult(), .{ .bool_reg = out });
            },
            .f32 => {
                const fcmp = floatCmpFor(pred) orelse return error.InvalidArtifact;
                const out = try self.alloc1();
                try self.push(.{ .fcmpsel_imm = .{ .dst = out, .a = try self.asF32(lhs), .b = try self.asF32(rhs), .cmp = fcmp } });
                try self.bind(op.getResult(), .{ .bool_reg = out });
            },
            .i64, .u64 => {
                const icmp = intCmpFor(pred, kind);
                const out = try self.emitCmp64(try self.asU64(lhs), try self.asU64(rhs), icmp);
                try self.bind(op.getResult(), .{ .bool_reg = out });
            },
            .bool, .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const icmp = intCmpFor(pred, kind);
                const a_raw = try self.asAny32(lhs);
                const b_raw = try self.asAny32(rhs);
                const unsigned = dialects.arith.predicate.unsignedOrder(pred, kind) orelse false;
                if ((kind == .i8 or kind == .i16) and unsigned) {
                    const bits: u5 = if (kind == .i8) 8 else 16;
                    const au = try self.narrowRegister(a_raw, bits, false);
                    defer self.regs.free1(au);
                    const bu = try self.narrowRegister(b_raw, bits, false);
                    defer self.regs.free1(bu);
                    const out = try self.alloc1();
                    try self.push(.{ .icmpsel_imm = .{ .dst = out, .a = au, .b = bu, .cmp = icmp } });
                    try self.bind(op.getResult(), .{ .bool_reg = out });
                } else if ((kind == .u8 or kind == .u16) and !unsigned and pred != .eq and pred != .ne) {
                    const bits: u5 = if (kind == .u8) 8 else 16;
                    const as = try self.narrowRegister(a_raw, bits, true);
                    defer self.regs.free1(as);
                    const bs = try self.narrowRegister(b_raw, bits, true);
                    defer self.regs.free1(bs);
                    const out = try self.alloc1();
                    try self.push(.{ .icmpsel_imm = .{ .dst = out, .a = as, .b = bs, .cmp = icmp } });
                    try self.bind(op.getResult(), .{ .bool_reg = out });
                } else {
                    const out = try self.alloc1();
                    try self.push(.{ .icmpsel_imm = .{ .dst = out, .a = a_raw, .b = b_raw, .cmp = icmp } });
                    try self.bind(op.getResult(), .{ .bool_reg = out });
                }
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitSelect(self: *Emitter, op: ArithDialect.SelectOp) abi.Error!void {
        const result = op.getResult();
        const kind = try scalarKind(self, result.type, op.op.name.name);
        if (op.getTrueValue() == op.getFalseValue()) {
            const src = try self.require(op.getTrueValue());
            if (kind == .i64 or kind == .u64) {
                const a = try self.asU64(src);
                const out = try self.alloc2();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = a, .imm = 0 } });
                try self.push(.{ .iadd_ri = .{ .dst = out + 1, .a = a + 1, .imm = 0 } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            } else {
                const out = try self.alloc1();
                const src_r = if (kind == .bool) try self.asBool(src) else try self.asAny32(src);
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = src_r, .imm = 0 } });
                try self.bind(result, try scalarValueForKind32(kind, out));
            }
            return;
        }
        if (kind == .bool) {
            const raw_t = try self.lookupRaw(op.getTrueValue());
            const raw_f = try self.lookupRaw(op.getFalseValue());
            if (raw_f == .const_val and raw_f.const_val.bits == 0) {
                const cond = try self.asBool(try self.require(op.getCondition()));
                const tv_r = try self.asBool(try self.require(op.getTrueValue()));
                const out = try self.alloc1();
                try self.push(.{ .bitop = .{ .dst = out, .a = cond, .b = tv_r, .op = .@"and" } });
                try self.bind(result, .{ .bool_reg = out });
                return;
            }
            if (raw_t == .const_val and raw_t.const_val.bits != 0) {
                const cond = try self.asBool(try self.require(op.getCondition()));
                const fv_r = try self.asBool(try self.require(op.getFalseValue()));
                const out = try self.alloc1();
                try self.push(.{ .bitop = .{ .dst = out, .a = cond, .b = fv_r, .op = .@"or" } });
                try self.bind(result, .{ .bool_reg = out });
                return;
            }
        }
        const cond = try self.asBool(try self.require(op.getCondition()));
        const tv = try self.require(op.getTrueValue());
        const fv = try self.require(op.getFalseValue());
        const zero = try self.alloc1();
        defer self.regs.free1(zero);
        try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
        switch (kind) {
            .i64, .u64 => {
                const a = try self.asU64(tv);
                const b = try self.asU64(fv);
                const out = try self.alloc2();
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = cond, .b = zero, .cmp = .ne, .true_reg = a, .false_reg = b } });
                try self.push(.{ .icmpsel_rr = .{ .dst = out + 1, .a = cond, .b = zero, .cmp = .ne, .true_reg = a + 1, .false_reg = b + 1 } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f16 => {
                const out = try self.alloc1();
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = cond, .b = zero, .cmp = .ne, .true_reg = try self.asF16(tv), .false_reg = try self.asF16(fv) } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const out = try self.alloc1();
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = cond, .b = zero, .cmp = .ne, .true_reg = try self.asBf16(tv), .false_reg = try self.asBf16(fv) } });
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = cond, .b = zero, .cmp = .ne, .true_reg = try self.asF32(tv), .false_reg = try self.asF32(fv) } });
                try self.bind(result, .{ .f32 = out });
            },
            .bool => {
                const out = try self.alloc1();
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = cond, .b = zero, .cmp = .ne, .true_reg = try self.asBool(tv), .false_reg = try self.asBool(fv) } });
                try self.bind(result, .{ .bool_reg = out });
            },
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .icmpsel_rr = .{ .dst = out, .a = cond, .b = zero, .cmp = .ne, .true_reg = try self.asU32(tv), .false_reg = try self.asU32(fv) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitCast(self: *Emitter, op: ArithDialect.CastOp) abi.Error!void {
        const result = op.getResult();
        const dst_kind = try scalarKind(self, result.type, op.op.name.name);
        const src_ir = op.getInput();
        const src_kind = try scalarKind(self, src_ir.type, op.op.name.name);
        const src_val = try self.require(src_ir);

        if (dst_kind == src_kind) {
            const copy = try self.allocLike(src_val);
            try self.emitMove(copy, src_val);
            try self.bind(result, copy);
            return;
        }

        const dst_is_float = (dst_kind == .f16 or dst_kind == .bf16 or dst_kind == .f32);
        const src_is_float = (src_kind == .f16 or src_kind == .bf16 or src_kind == .f32);
        const dst_is_64 = (dst_kind == .i64 or dst_kind == .u64);
        const src_is_64 = (src_kind == .i64 or src_kind == .u64);

        if (src_is_float and dst_is_float) {
            const src_r = try self.asFloatReg(src_val, src_kind);
            const out = try self.alloc1();
            if (src_kind == .f16 and dst_kind == .f32) {
                try self.push(.{ .cvt_f16_f32 = .{ .dst = out, .src = src_r } });
            } else if (src_kind == .f32 and dst_kind == .f16) {
                try self.push(.{ .cvt_f32_f16 = .{ .dst = out, .src = src_r } });
            } else if (src_kind == .bf16 and dst_kind == .f32) {
                try self.push(.{ .shl_ri = .{ .dst = out, .a = src_r, .shift = 16 } });
            } else if (src_kind == .f32 and dst_kind == .bf16) {
                try self.push(.{ .f32_to_bf16 = .{ .dst = out, .src = src_r } });
            } else if (src_kind == .f16 and dst_kind == .bf16) {
                try self.push(.{ .f16_to_bf16 = .{ .dst = out, .src = src_r } });
            } else if (src_kind == .bf16 and dst_kind == .f16) {
                try self.push(.{ .bf16_to_f16 = .{ .dst = out, .src = src_r } });
            } else {
                unreachable;
            }
            try self.bind(result, floatValueForKind(dst_kind, out));
            return;
        }

        if (!src_is_float and dst_is_float) {
            if (src_is_64) return self.refuseType(op.op.name.name, "i64_to_float_unsupported");
            const out = try self.alloc1();
            const src_r = try self.asAny32(src_val);
            switch (dst_kind) {
                .f32 => {
                    if (isSignedInt(src_kind)) {
                        try self.push(.{ .cvt_f32_s32 = .{ .dst = out, .src = src_r } });
                    } else {
                        try self.push(.{ .cvt_f32_u32 = .{ .dst = out, .src = src_r } });
                    }
                    try self.bind(result, .{ .f32 = out });
                },
                .f16 => {
                    if (isSignedInt(src_kind)) {
                        try self.push(.{ .s32_to_f16 = .{ .dst = out, .src = src_r } });
                    } else {
                        try self.push(.{ .u32_to_f16 = .{ .dst = out, .src = src_r } });
                    }
                    try self.bind(result, .{ .f16 = out });
                },
                .bf16 => {
                    const f32_tmp = try self.alloc1();
                    defer self.regs.free1(f32_tmp);
                    if (isSignedInt(src_kind)) {
                        try self.push(.{ .cvt_f32_s32 = .{ .dst = f32_tmp, .src = src_r } });
                    } else {
                        try self.push(.{ .cvt_f32_u32 = .{ .dst = f32_tmp, .src = src_r } });
                    }
                    try self.push(.{ .f32_to_bf16 = .{ .dst = out, .src = f32_tmp } });
                    try self.bind(result, .{ .bf16 = out });
                },
                else => unreachable,
            }
            return;
        }

        if (src_is_float and !dst_is_float) {
            if (dst_is_64 or dst_kind == .bool) return self.refuseType(op.op.name.name, "float_to_64_or_bool_unsupported");
            const out = try self.alloc1();
            switch (src_kind) {
                .f32 => {
                    const src_r = try self.asF32(src_val);
                    if (isSignedInt(dst_kind)) {
                        try self.push(.{ .cvt_s32_f32 = .{ .dst = out, .src = src_r } });
                    } else {
                        try self.push(.{ .cvt_u32_f32 = .{ .dst = out, .src = src_r } });
                    }
                },
                .f16 => {
                    const src_r = try self.asF16(src_val);
                    if (isSignedInt(dst_kind)) {
                        try self.push(.{ .f16_to_s32 = .{ .dst = out, .src = src_r } });
                    } else {
                        try self.push(.{ .f16_to_u32 = .{ .dst = out, .src = src_r } });
                    }
                },
                .bf16 => {
                    const f32_tmp = try self.alloc1();
                    defer self.regs.free1(f32_tmp);
                    try self.push(.{ .shl_ri = .{ .dst = f32_tmp, .a = try self.asBf16(src_val), .shift = 16 } });
                    if (isSignedInt(dst_kind)) {
                        try self.push(.{ .cvt_s32_f32 = .{ .dst = out, .src = f32_tmp } });
                    } else {
                        try self.push(.{ .cvt_u32_f32 = .{ .dst = out, .src = f32_tmp } });
                    }
                },
                else => unreachable,
            }
            try self.bind(result, intValueForKind(dst_kind, out));
            return;
        }

        if (dst_kind == .bool) {
            const zero = try self.alloc1();
            defer self.regs.free1(zero);
            const out = try self.alloc1();
            try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
            if (src_is_64) {
                const pair = try self.asU64(src_val);
                const ored = try self.alloc1();
                defer self.regs.free1(ored);
                try self.push(.{ .bitop = .{ .dst = ored, .a = pair, .b = pair + 1, .op = .@"or" } });
                try self.push(.{ .icmpsel_imm = .{ .dst = out, .a = ored, .b = zero, .cmp = .ne } });
            } else {
                try self.push(.{ .icmpsel_imm = .{ .dst = out, .a = try self.asAny32(src_val), .b = zero, .cmp = .ne } });
            }
            try self.bind(result, .{ .bool_reg = out });
            return;
        }

        if (!src_is_64 and dst_is_64) {
            const src_r = try self.asAny32(src_val);
            const out = try self.alloc2();
            try self.push(.{ .iadd_ri = .{ .dst = out, .a = src_r, .imm = 0 } });
            if (isSignedInt(src_kind)) {
                try self.push(.{ .asr_ri = .{ .dst = out + 1, .a = src_r, .shift = 31 } });
            } else {
                try self.push(.{ .mov_imm = .{ .dst = out + 1, .value = 0 } });
            }
            try self.bind(result, if (dst_kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            return;
        }

        if (src_is_64 and !dst_is_64) {
            const pair = try self.asU64(src_val);
            const out = try self.alloc1();
            try self.push(.{ .iadd_ri = .{ .dst = out, .a = pair, .imm = 0 } });
            try self.bind(result, intValueForKind(dst_kind, out));
            return;
        }

        if (src_is_64 and dst_is_64) {
            const pair = try self.asU64(src_val);
            const out = try self.alloc2();
            try self.push(.{ .iadd_ri = .{ .dst = out, .a = pair, .imm = 0 } });
            try self.push(.{ .iadd_ri = .{ .dst = out + 1, .a = pair + 1, .imm = 0 } });
            try self.bind(result, if (dst_kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            return;
        }

        const src_r = try self.asAny32(src_val);
        const out = try self.alloc1();
        try self.push(.{ .iadd_ri = .{ .dst = out, .a = src_r, .imm = 0 } });
        try self.bind(result, intValueForKind(dst_kind, out));
    }

    fn emitBitcast(self: *Emitter, op: ArithDialect.BitcastOp) abi.Error!void {
        const result = op.getResult();
        const dst_kind = try scalarKind(self, result.type, op.op.name.name);
        const src_kind = try scalarKind(self, op.getInput().type, op.op.name.name);
        if (elementByteSize(dst_kind) != elementByteSize(src_kind)) return error.InvalidArtifact;
        const src_val = try self.require(op.getInput());
        switch (dst_kind) {
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asAny32(src_val), .imm = 0 } });
                try self.bind(result, .{ .f32 = out });
            },
            .i32, .u32, .index => {
                const out = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asAny32(src_val), .imm = 0 } });
                try self.bind(result, intValueForKind(dst_kind, out));
            },
            .i64, .u64 => {
                const pair = try self.asU64(src_val);
                const out = try self.alloc2();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = pair, .imm = 0 } });
                try self.push(.{ .iadd_ri = .{ .dst = out + 1, .a = pair + 1, .imm = 0 } });
                try self.bind(result, if (dst_kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f16 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asAny32(src_val), .imm = 0 } });
                try self.push(.{ .mov_zero_hi = .{ .dst = out } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asAny32(src_val), .imm = 0 } });
                try self.push(.{ .mov_zero_hi = .{ .dst = out } });
                try self.bind(result, .{ .bf16 = out });
            },
            .i16, .u16 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asAny32(src_val), .imm = 0 } });
                try self.bind(result, intValueForKind(dst_kind, out));
            },
            .i8, .u8 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = try self.asAny32(src_val), .imm = 0 } });
                try self.bind(result, intValueForKind(dst_kind, out));
            },
            else => return self.refuseType(op.op.name.name, @tagName(dst_kind)),
        }
    }

    fn emitFma(self: *Emitter, op: ArithDialect.FmaOp) abi.Error!void {
        const result = op.getResult();
        const kind = try scalarKind(self, result.type, op.op.name.name);
        switch (kind) {
            .f16 => {
                const a = try self.asF16(try self.require(op.getA()));
                const b = try self.asF16(try self.require(op.getB()));
                const c = try self.asF16(try self.require(op.getC()));
                const out = try self.alloc1();
                try self.push(.{ .ffma_f16 = .{ .dst = out, .a = a, .b = b, .c = c } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const a = try self.asBf16(try self.require(op.getA()));
                const b = try self.asBf16(try self.require(op.getB()));
                const c = try self.asBf16(try self.require(op.getC()));
                const out = try self.alloc1();
                try self.push(.{ .ffma_bf16 = .{ .dst = out, .a = a, .b = b, .c = c } });
                try self.bind(result, .{ .bf16 = out });
            },
            .f32 => {
                const a = try self.asF32(try self.require(op.getA()));
                const b = try self.asF32(try self.require(op.getB()));
                const c = try self.asF32(try self.require(op.getC()));
                const out = try self.alloc1();
                try self.push(.{ .ffma = .{ .dst = out, .a = a, .b = b, .c = c } });
                try self.bind(result, .{ .f32 = out });
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitSqrt32(self: *Emitter, x: agx.Reg) abi.Error!agx.Reg {
        const inv = try self.alloc1();
        defer self.regs.free1(inv);
        const out = try self.alloc1();
        try self.push(.{ .funary = .{ .dst = inv, .src = x, .op = .sqrt_rsqrt } });
        try self.push(.{ .fmul = .{ .dst = out, .a = inv, .b = x } });
        return out;
    }

    fn emitSqrt(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const src = try self.require(op.operands.items[0].value);
        switch (kind) {
            .f32 => {
                const out = try self.emitSqrt32(try self.asF32(src));
                try self.bind(result, .{ .f32 = out });
            },
            .f16 => {
                const x32 = try self.alloc1();
                defer self.regs.free1(x32);
                try self.push(.{ .cvt_f16_f32 = .{ .dst = x32, .src = try self.asF16(src) } });
                const r32 = try self.emitSqrt32(x32);
                defer self.regs.free1(r32);
                const out = try self.alloc1();
                try self.push(.{ .cvt_f32_f16 = .{ .dst = out, .src = r32 } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const x32 = try self.alloc1();
                defer self.regs.free1(x32);
                try self.push(.{ .shl_ri = .{ .dst = x32, .a = try self.asBf16(src), .shift = 16 } });
                const r32 = try self.emitSqrt32(x32);
                defer self.regs.free1(r32);
                const out = try self.alloc1();
                try self.push(.{ .f32_to_bf16 = .{ .dst = out, .src = r32 } });
                try self.bind(result, .{ .bf16 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitUnaryFloat(self: *Emitter, op: *ir.Operation, uo: agx.UnaryFloatOp) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const src = try self.require(op.operands.items[0].value);
        switch (kind) {
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .funary = .{ .dst = out, .src = try self.asF32(src), .op = uo } });
                try self.bind(result, .{ .f32 = out });
            },
            .f16 => {
                const out = try self.alloc1();
                try self.push(.{ .funary_f16 = .{ .dst = out, .src = try self.asF16(src), .op = uo } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const x32 = try self.alloc1();
                defer self.regs.free1(x32);
                try self.push(.{ .shl_ri = .{ .dst = x32, .a = try self.asBf16(src), .shift = 16 } });
                const r32 = try self.alloc1();
                defer self.regs.free1(r32);
                try self.push(.{ .funary = .{ .dst = r32, .src = x32, .op = uo } });
                const out = try self.alloc1();
                try self.push(.{ .f32_to_bf16 = .{ .dst = out, .src = r32 } });
                try self.bind(result, .{ .bf16 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitExp2(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitUnaryFloat(op, .exp2);
    }

    fn emitLog2(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitUnaryFloat(op, .log2);
    }

    fn emitFloor(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitUnaryFloat(op, .floor);
    }

    fn emitTrunc(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitUnaryFloat(op, .trunc);
    }

    fn emitRound32(self: *Emitter, x: agx.Reg) abi.Error!agx.Reg {
        const mag_mask = try self.alloc1();
        defer self.regs.free1(mag_mask);
        const sign_mask = try self.alloc1();
        defer self.regs.free1(sign_mask);
        const abs_val = try self.alloc1();
        defer self.regs.free1(abs_val);
        const trunc_val = try self.alloc1();
        defer self.regs.free1(trunc_val);
        const frac = try self.alloc1();
        defer self.regs.free1(frac);
        const half = try self.alloc1();
        defer self.regs.free1(half);
        const one = try self.alloc1();
        defer self.regs.free1(one);
        const zero = try self.alloc1();
        defer self.regs.free1(zero);
        const addend = try self.alloc1();
        defer self.regs.free1(addend);
        const sign = try self.alloc1();
        defer self.regs.free1(sign);
        const out = try self.alloc1();

        try self.push(.{ .mov_imm = .{ .dst = mag_mask, .value = 0x7fff_ffff } });
        try self.push(.{ .mov_imm = .{ .dst = sign_mask, .value = 0x8000_0000 } });
        try self.push(.{ .mov_imm = .{ .dst = half, .value = 0x3f00_0000 } });
        try self.push(.{ .mov_imm = .{ .dst = one, .value = 0x3f80_0000 } });
        try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
        try self.push(.{ .bitop = .{ .dst = abs_val, .a = x, .b = mag_mask, .op = .@"and" } });
        try self.push(.{ .funary = .{ .dst = trunc_val, .src = abs_val, .op = .trunc } });
        try self.push(.{ .fsub = .{ .dst = frac, .a = abs_val, .b = trunc_val } });
        try self.push(.{ .fcmpsel_rr = .{ .dst = addend, .a = frac, .b = half, .cmp = .ge, .true_reg = one, .false_reg = zero } });
        try self.push(.{ .fadd = .{ .dst = trunc_val, .a = trunc_val, .b = addend } });
        try self.push(.{ .bitop = .{ .dst = sign, .a = x, .b = sign_mask, .op = .@"and" } });
        try self.push(.{ .bitop = .{ .dst = trunc_val, .a = trunc_val, .b = mag_mask, .op = .@"and" } });
        try self.push(.{ .bitop = .{ .dst = out, .a = trunc_val, .b = sign, .op = .@"or" } });
        return out;
    }

    fn emitRound(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        const src = try self.require(op.operands.items[0].value);
        switch (kind) {
            .f32 => {
                const out = try self.emitRound32(try self.asF32(src));
                try self.bind(result, .{ .f32 = out });
            },
            .f16 => {
                const x32 = try self.alloc1();
                defer self.regs.free1(x32);
                try self.push(.{ .cvt_f16_f32 = .{ .dst = x32, .src = try self.asF16(src) } });
                const r32 = try self.emitRound32(x32);
                defer self.regs.free1(r32);
                const out = try self.alloc1();
                try self.push(.{ .cvt_f32_f16 = .{ .dst = out, .src = r32 } });
                try self.bind(result, .{ .f16 = out });
            },
            .bf16 => {
                const x32 = try self.alloc1();
                defer self.regs.free1(x32);
                try self.push(.{ .shl_ri = .{ .dst = x32, .a = try self.asBf16(src), .shift = 16 } });
                const r32 = try self.emitRound32(x32);
                defer self.regs.free1(r32);
                const out = try self.alloc1();
                try self.push(.{ .f32_to_bf16 = .{ .dst = out, .src = r32 } });
                try self.bind(result, .{ .bf16 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    pub fn freeTempValue(self: *Emitter, val: Value) void {
        switch (val) {
            .spill => |slot| self.recycleSpillSlot(slot),
            else => self.regs.freeValue(val),
        }
    }

    fn materializeReg(self: *Emitter, val: Value) abi.Error!struct { reg: agx.Reg, width: u8, temp: bool } {
        switch (val) {
            .spill => |slot| {
                const reg = try self.allocForWidth(slot.kind.regCount());
                try self.emitStackLoadSlot(reg, slot);
                return .{ .reg = reg, .width = slot.kind.regCount(), .temp = true };
            },
            .const_val => |c| {
                const reg = try self.allocForWidth(c.kind.regCount());
                try self.emitConstIntoReg(reg, c);
                return .{ .reg = reg, .width = c.kind.regCount(), .temp = true };
            },
            .unif_scalar => |u| {
                const reg = try self.allocForWidth(u.kind.regCount());
                try self.emitUnifIntoReg(reg, u);
                return .{ .reg = reg, .width = u.kind.regCount(), .temp = true };
            },
            else => {
                const span = valueRegSpan(val) orelse return error.InvalidArtifact;
                return .{ .reg = span.base, .width = span.kind.regCount(), .temp = false };
            },
        }
    }

    fn emitCondValToP0(self: *Emitter, cond_val: Value) abi.Error!void {
        const m = try self.materializeReg(cond_val);
        defer if (m.temp) self.regs.freeSpan(m.reg, m.width);
        try self.push(.{ .cmp_zero_p0 = .{ .src = m.reg } });
    }

    fn countUsesOfValueInOp(target: *const ir.Value, op: *ir.Operation) u32 {
        var count: u32 = 0;
        for (op.operands.items) |operand| {
            if (operand.value == target) count += 1;
        }
        for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |block| {
                var ops = block.getOperations();
                while (ops.next()) |child| {
                    count += countUsesOfValueInOp(target, child);
                }
            }
        }
        return count;
    }

    fn isPureIfOp(op: *ir.Operation, budget: *u32) bool {
        const name = op.name.name;
        if (std.mem.eql(u8, name, ScfDialect.YieldOp.operation_name) or
            std.mem.eql(u8, name, ArithDialect.ConstantOp.operation_name))
        {
            return true;
        }
        if (std.mem.eql(u8, name, ScfDialect.IfOp.operation_name)) {
            return isPureIfConvertibleOp(ScfDialect.IfOp{ .op = op }, budget);
        }
        if (budget.* == 0) return false;
        budget.* -= 1;
        if (std.mem.eql(u8, name, MemrefDialect.LoadOp.operation_name)) {
            const load = MemrefDialect.LoadOp{ .op = op };
            const info = memrefInfo(load.getMemref().type) orelse return false;
            return info.addr_space == .local and info.size == 1;
        }
        inline for (.{
            ArithDialect.AddOp.operation_name,
            ArithDialect.SubOp.operation_name,
            ArithDialect.MulOp.operation_name,
            ArithDialect.UmulhiOp.operation_name,
            ArithDialect.NegOp.operation_name,
            ArithDialect.AbsOp.operation_name,
            ArithDialect.MinOp.operation_name,
            ArithDialect.MaxOp.operation_name,
            ArithDialect.AndOp.operation_name,
            ArithDialect.OrOp.operation_name,
            ArithDialect.XorOp.operation_name,
            ArithDialect.NotOp.operation_name,
            ArithDialect.ShlOp.operation_name,
            ArithDialect.ShrOp.operation_name,
            ArithDialect.UshrOp.operation_name,
            ArithDialect.CmpOp.operation_name,
            ArithDialect.SelectOp.operation_name,
            ArithDialect.CastOp.operation_name,
            ArithDialect.BitcastOp.operation_name,
            ArithDialect.FmaOp.operation_name,
        }) |allowed| {
            if (std.mem.eql(u8, name, allowed)) return true;
        }
        return false;
    }

    fn isPureIfBlock(block: *ir.Block, budget: *u32) bool {
        var ops = block.getOperations();
        while (ops.next()) |child| {
            if (!isPureIfOp(child, budget)) return false;
        }
        return true;
    }

    fn isPureIfConvertibleOp(op: ScfDialect.IfOp, budget: *u32) bool {
        if (op.op.results.items.len == 0 or op.op.results.items.len > 2) return false;
        for (op.op.results.items) |res| {
            const k = scalar_kinds.kindFromType(res.type) orelse return false;
            if (k == .i64 or k == .u64) return false;
        }
        const then_block = op.getThenBlock();
        const else_block = op.getElseBlock() orelse return false;
        return isPureIfBlock(then_block, budget) and isPureIfBlock(else_block, budget);
    }

    fn emitBranchlessIf(self: *Emitter, op: ScfDialect.IfOp, plan: *control.If) abi.Error!void {
        const otherwise = &(plan.otherwise.?);
        try plan.then.body.emit(self);
        try otherwise.body.emit(self);

        for (op.op.results.items, 0..) |*res, idx| {
            const kind = try scalarKind(self, res.type, op.op.name.name);
            const tv_ir = plan.then.yielded[idx];
            const fv_ir = otherwise.yielded[idx];
            const raw_t = try self.lookupRaw(tv_ir);
            const raw_f = try self.lookupRaw(fv_ir);

            if (tv_ir == fv_ir) {
                const src = try self.require(tv_ir);
                const out = try self.alloc1();
                const src_r = if (kind == .bool) try self.asBool(src) else try self.asAny32(src);
                try self.push(.{ .iadd_ri = .{ .dst = out, .a = src_r, .imm = 0 } });
                try self.bind(res, try scalarValueForKind32(kind, out));
            } else if (kind == .bool and raw_f == .const_val and raw_f.const_val.bits == 0) {
                const cond_r = try self.asBool(try self.require(plan.condition));
                const tv_r = try self.asBool(try self.require(tv_ir));
                const out = try self.alloc1();
                try self.push(.{ .bitop = .{ .dst = out, .a = cond_r, .b = tv_r, .op = .@"and" } });
                try self.bind(res, .{ .bool_reg = out });
            } else if (kind == .bool and raw_t == .const_val and raw_t.const_val.bits != 0) {
                const cond_r = try self.asBool(try self.require(plan.condition));
                const fv_r = try self.asBool(try self.require(fv_ir));
                const out = try self.alloc1();
                try self.push(.{ .bitop = .{ .dst = out, .a = cond_r, .b = fv_r, .op = .@"or" } });
                try self.bind(res, .{ .bool_reg = out });
            } else {
                const cond_r = try self.asBool(try self.require(plan.condition));
                const tv_val = try self.require(tv_ir);
                const fv_val = try self.require(fv_ir);
                const tv_r = if (kind == .bool) try self.asBool(tv_val) else try self.asAny32(tv_val);
                const fv_r = if (kind == .bool) try self.asBool(fv_val) else try self.asAny32(fv_val);
                const zero = try self.alloc1();
                defer self.regs.free1(zero);
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                try self.push(.{ .icmpsel_rr = .{
                    .dst = out,
                    .a = cond_r,
                    .b = zero,
                    .cmp = .ne,
                    .true_reg = tv_r,
                    .false_reg = fv_r,
                } });
                try self.bind(res, try scalarValueForKind32(kind, out));
            }
            self.regs.endOp();
        }

        try self.releaseValueUse(plan.condition);
        for (plan.then.yielded) |yv| try self.releaseValueUse(yv);
        for (otherwise.yielded) |yv| try self.releaseValueUse(yv);
    }

    fn isBranchlessVoidIf(self: *const Emitter, op: ScfDialect.IfOp) bool {
        if (op.op.results.items.len != 0 or op.getElseBlock() != null) return false;
        const then_block = op.getThenBlock();
        var budget: u32 = 10;
        var stored: [2]?*const ir.Value = @splat(null);
        var store_count: usize = 0;
        var ops = then_block.getOperations();
        while (ops.next()) |child| {
            const name = child.name.name;
            if (std.mem.eql(u8, name, ScfDialect.YieldOp.operation_name) or
                std.mem.eql(u8, name, ArithDialect.ConstantOp.operation_name))
            {
                continue;
            }
            if (std.mem.eql(u8, name, MemrefDialect.StoreOp.operation_name)) {
                if (store_count >= 2 or budget == 0) return false;
                budget -= 1;
                const st = MemrefDialect.StoreOp{ .op = child };
                const mem = st.getMemref();
                const kind = scalar_kinds.kindFromType(st.getValue().type) orelse return false;
                if (kind == .i64 or kind == .u64) return false;
                const binding = self.regs.values.get(mem) orelse return false;
                if (binding.val != .local) return false;
                const alloc = self.local_allocs.get(binding.val.local) orelse return false;
                if (alloc.reg == null) return false;
                for (stored[0..store_count]) |prev| {
                    if (prev == mem) return false;
                }
                stored[store_count] = mem;
                store_count += 1;
                continue;
            }
            if (std.mem.eql(u8, name, MemrefDialect.LoadOp.operation_name)) {
                const ld = MemrefDialect.LoadOp{ .op = child };
                for (stored[0..store_count]) |prev| {
                    if (prev == ld.getMemref()) return false;
                }
            }
            if (!isPureIfOp(child, &budget)) return false;
        }
        return store_count >= 1;
    }

    fn emitBranchlessVoidIf(self: *Emitter, plan: *control.If) abi.Error!void {
        while (plan.then.body.next()) |child| {
            if (std.mem.eql(u8, child.name.name, MemrefDialect.StoreOp.operation_name)) {
                const st = MemrefDialect.StoreOp{ .op = child };
                const binding = self.regs.values.get(st.getMemref()) orelse return error.InvalidArtifact;
                const alloc = self.local_allocs.get(binding.val.local) orelse return error.InvalidArtifact;
                const local_reg = alloc.reg orelse return error.InvalidArtifact;
                const kind = try scalarKind(self, st.getValue().type, child.name.name);
                const cond_r = try self.asBool(try self.require(plan.condition));
                const raw_val = try self.lookupRaw(st.getValue());
                if (kind == .bool and raw_val == .const_val and raw_val.const_val.bits != 0) {
                    try self.push(.{ .bitop = .{ .dst = local_reg, .a = local_reg, .b = cond_r, .op = .@"or" } });
                } else if (raw_val == .const_val) {
                    const imm: u32 = if (kind == .bool) 0 else @truncate(raw_val.const_val.bits);
                    const zero = try self.alloc1();
                    defer self.regs.free1(zero);
                    try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                    if (imm == 0) {
                        try self.push(.{ .icmpsel_rr = .{
                            .dst = local_reg,
                            .a = cond_r,
                            .b = zero,
                            .cmp = .ne,
                            .true_reg = zero,
                            .false_reg = local_reg,
                        } });
                    } else {
                        const tmp = try self.alloc1();
                        defer self.regs.free1(tmp);
                        try self.push(.{ .mov_imm = .{ .dst = tmp, .value = imm } });
                        try self.push(.{ .icmpsel_rr = .{
                            .dst = local_reg,
                            .a = cond_r,
                            .b = zero,
                            .cmp = .ne,
                            .true_reg = tmp,
                            .false_reg = local_reg,
                        } });
                    }
                } else {
                    const src_val = try self.require(st.getValue());
                    const src_r = if (kind == .bool) try self.asBool(src_val) else try self.asAny32(src_val);
                    const zero = try self.alloc1();
                    defer self.regs.free1(zero);
                    try self.push(.{ .mov_imm = .{ .dst = zero, .value = 0 } });
                    try self.push(.{ .icmpsel_rr = .{
                        .dst = local_reg,
                        .a = cond_r,
                        .b = zero,
                        .cmp = .ne,
                        .true_reg = src_r,
                        .false_reg = local_reg,
                    } });
                }
                self.regs.endOp();
                try self.releaseOpOperands(child);
            } else {
                try self.emitOperation(child);
            }
        }
        try self.releaseValueUse(plan.condition);
    }

    fn countUsesOfValueInBlock(target: *const ir.Value, block: *ir.Block) u32 {
        var count: u32 = 0;
        var ops = block.getOperations();
        while (ops.next()) |child| {
            count += countUsesOfValueInOp(target, child);
        }
        return count;
    }

    fn adjustRefCount(map: *std.AutoHashMapUnmanaged(*const ir.Value, u32), allocator: Allocator, key: *const ir.Value, delta: i32) abi.Error!void {
        if (delta == 0) return;
        if (delta > 0) {
            const gop = map.getOrPut(allocator, key) catch return error.OutOfMemory;
            if (gop.found_existing) {
                gop.value_ptr.* += @intCast(delta);
            } else {
                gop.value_ptr.* = @intCast(delta);
            }
        } else {
            const sub: u32 = @intCast(-delta);
            if (map.getPtr(key)) |ptr| {
                if (ptr.* <= sub) {
                    _ = map.remove(key);
                } else {
                    ptr.* -= sub;
                }
            }
        }
    }

    fn emitIf(self: *Emitter, op: ScfDialect.IfOp) abi.Error!void {
        var plan = control.If.of(op) catch return error.InvalidArtifact;
        var if_budget: u32 = 28;
        if (isPureIfConvertibleOp(op, &if_budget)) {
            return self.emitBranchlessIf(op, &plan);
        }
        if (self.isBranchlessVoidIf(op)) {
            return self.emitBranchlessVoidIf(&plan);
        }
        if (!agx_spec.canEnterBranch(self.exec_depth)) return self.refuseControl(op.op.name.name, "exec_stack_nesting_limit");

        const n_res = op.op.results.items.len;
        const result_vals = self.allocator.alloc(Value, n_res) catch return error.OutOfMemory;
        defer self.allocator.free(result_vals);
        const reused_origins = self.allocator.alloc(?*const ir.Value, n_res) catch return error.OutOfMemory;
        defer self.allocator.free(reused_origins);
        const reused_loop_acc = self.allocator.alloc(bool, n_res) catch return error.OutOfMemory;
        defer self.allocator.free(reused_loop_acc);
        const reused_borrowed = self.allocator.alloc(bool, n_res) catch return error.OutOfMemory;
        defer self.allocator.free(reused_borrowed);
        const assigned = self.allocator.alloc(bool, n_res) catch return error.OutOfMemory;
        defer self.allocator.free(assigned);
        @memset(reused_origins, null);
        @memset(reused_loop_acc, false);
        @memset(reused_borrowed, false);
        @memset(assigned, false);

        for (op.op.results.items, 0..) |*res, idx| {
            const want_kind = try self.spillKindForIrType(res.type, op.op.name.name);
            var reused: ?*const ir.Value = null;
            var borrowed_match = false;
            const candidates = [_]?*const ir.Value{
                if (plan.otherwise) |*oth| (if (idx < oth.yielded.len) oth.yielded[idx] else null) else null,
                if (idx < plan.then.yielded.len) plan.then.yielded[idx] else null,
            };
            for (candidates) |maybe_orig| {
                const orig = maybe_orig orelse continue;
                if (orig == plan.condition) continue;
                const b = self.regs.values.get(orig) orelse continue;
                if (isVirtualValue(b.val)) continue;
                if (b.def_loop_depth != self.regs.loop_depth) continue;
                var already_claimed = false;
                for (0..idx) |prev_idx| {
                    if (!assigned[prev_idx]) continue;
                    if (reused_origins[prev_idx] == orig or sameStorage(result_vals[prev_idx], b.val)) {
                        already_claimed = true;
                        break;
                    }
                }
                if (already_claimed) continue;
                const orig_kind = valueSpillKind(b.val) orelse continue;
                if (orig_kind != want_kind) continue;
                const else_hold = self.outer_else_uses.get(orig) orelse 0;
                const rem = self.regs.remaining(orig) orelse continue;
                if (rem < else_hold or (rem - else_hold) != countUsesOfValueInOp(orig, op.op)) continue;
                const is_direct = (b.lifetime == .normal or b.lifetime == .accumulator) and b.def_cf_depth == self.regs.cf_depth and else_hold == 0;
                const is_borrowed = !is_direct and (b.lifetime == .borrowed or (self.active_coalesced.get(orig) orelse 0) > 0);
                if (!is_direct and !is_borrowed) continue;
                reused = orig;
                borrowed_match = is_borrowed;
                break;
            }
            if (reused) |orig| {
                const b_ptr = self.regs.values.getPtr(orig).?;
                const is_loop_acc = b_ptr.lifetime == .accumulator;
                if (!borrowed_match and !is_loop_acc) b_ptr.lifetime = .pinned;
                result_vals[idx] = b_ptr.val;
                reused_origins[idx] = orig;
                reused_loop_acc[idx] = is_loop_acc;
                reused_borrowed[idx] = borrowed_match;
                assigned[idx] = true;
            }
        }

        const pending_indices = self.allocator.alloc(usize, n_res) catch return error.OutOfMemory;
        defer self.allocator.free(pending_indices);
        var pending_count: usize = 0;
        for (0..n_res) |idx| {
            if (!assigned[idx]) {
                pending_indices[pending_count] = idx;
                pending_count += 1;
            }
        }
        var pi: usize = 0;
        while (pi < pending_count) : (pi += 1) {
            var best: usize = pi;
            var best_w = self.regs.weight(&op.op.results.items[pending_indices[pi]]);
            var pj: usize = pi + 1;
            while (pj < pending_count) : (pj += 1) {
                const w = self.regs.weight(&op.op.results.items[pending_indices[pj]]);
                if (w > best_w) {
                    best = pj;
                    best_w = w;
                }
            }
            if (best != pi) {
                const tmp = pending_indices[pi];
                pending_indices[pi] = pending_indices[best];
                pending_indices[best] = tmp;
            }
            const idx = pending_indices[pi];
            const want_kind = try self.spillKindForIrType(op.op.results.items[idx].type, op.op.name.name);
            result_vals[idx] = try self.allocCarriedForKind(want_kind);
            assigned[idx] = true;
        }

        try self.regs.reserve(self, self.cf_headroom);

        const cond_reg = try self.asBool(try self.require(plan.condition));
        try self.push(.{ .cmp_zero_p0 = .{ .src = cond_reg } });
        self.regs.endOp();
        try self.releaseValueUse(plan.condition);

        const else_deltas = self.allocator.alloc(u32, n_res) catch return error.OutOfMemory;
        defer self.allocator.free(else_deltas);
        @memset(else_deltas, 0);
        const maybe_else_block = op.getElseBlock();
        for (reused_origins, 0..) |maybe_orig, idx| {
            if (maybe_orig) |orig| {
                try adjustRefCount(&self.active_coalesced, self.allocator, orig, 1);
                if (maybe_else_block) |else_block| {
                    else_deltas[idx] = countUsesOfValueInBlock(orig, else_block);
                }
            }
        }
        var active_tracked = true;
        var else_tracked = false;
        errdefer {
            if (else_tracked) {
                for (reused_origins, else_deltas) |maybe_orig, delta| {
                    if (maybe_orig) |orig| {
                        adjustRefCount(&self.outer_else_uses, self.allocator, orig, -@as(i32, @intCast(delta))) catch {};
                    }
                }
            }
            if (active_tracked) {
                for (reused_origins) |maybe_orig| {
                    if (maybe_orig) |orig| {
                        adjustRefCount(&self.active_coalesced, self.allocator, orig, -1) catch {};
                    }
                }
            }
        }

        self.exec_depth += 1;
        self.regs.cf_depth += 1;
        var depth_pushed = true;
        errdefer if (depth_pushed) {
            self.exec_depth -= 1;
            self.regs.cf_depth -= 1;
        };

        const else_lbl = self.freshLabel();
        const end_lbl = self.freshLabel();

        try self.push(.{ .if_exec = .{ .invert = true } });

        if (plan.otherwise) |*otherwise| {
            try self.pushJmpNone(else_lbl);
            for (reused_origins, else_deltas) |maybe_orig, delta| {
                if (maybe_orig) |orig| {
                    try adjustRefCount(&self.outer_else_uses, self.allocator, orig, @intCast(delta));
                }
            }
            else_tracked = true;
            try self.regs.emitArm(self, &plan.then, result_vals);
            for (reused_origins, else_deltas) |maybe_orig, delta| {
                if (maybe_orig) |orig| {
                    try adjustRefCount(&self.outer_else_uses, self.allocator, orig, -@as(i32, @intCast(delta)));
                }
            }
            else_tracked = false;
            try self.pushLabel(else_lbl);
            try self.push(.else_exec);
            try self.pushJmpNone(end_lbl);
            try self.regs.emitArm(self, otherwise, result_vals);
            try self.pushLabel(end_lbl);
        } else {
            try self.pushJmpNone(end_lbl);
            try self.regs.emitArm(self, &plan.then, result_vals);
            try self.pushLabel(end_lbl);
        }

        try self.push(.{ .pop_exec = .{ .depth = 1 } });

        for (reused_origins) |maybe_orig| {
            if (maybe_orig) |orig| {
                try adjustRefCount(&self.active_coalesced, self.allocator, orig, -1);
            }
        }
        active_tracked = false;

        self.exec_depth -= 1;
        self.regs.cf_depth -= 1;
        depth_pushed = false;
        self.flushDeferredLocals();

        for (reused_origins, reused_loop_acc, reused_borrowed, result_vals) |maybe_orig, is_loop_acc, is_borrowed, val| {
            if (maybe_orig) |orig| {
                if (!is_borrowed) {
                    if (!is_loop_acc) {
                        if (self.regs.values.getPtr(orig)) |b_ptr| {
                            b_ptr.lifetime = .normal;
                        }
                    }
                    self.regs.clearOwnerSpan(orig, val);
                }
            }
        }
        for (op.op.results.items, reused_loop_acc, reused_borrowed, result_vals) |*res, is_loop_acc, is_borrowed, val| {
            if (is_borrowed) {
                try self.regs.bind(res, val, .borrowed);
            } else if (is_loop_acc) {
                try self.regs.bind(res, val, .accumulator);
            } else {
                try self.bind(res, val);
            }
        }
    }

    fn emitForCondToP0(
        self: *Emitter,
        induction: Value,
        upper_copy: Value,
        is_64: bool,
        is_signed: bool,
    ) abi.Error!void {
        const ind_m = try self.materializeReg(induction);
        defer if (ind_m.temp) self.regs.freeSpan(ind_m.reg, ind_m.width);
        const up_m = try self.materializeReg(upper_copy);
        defer if (up_m.temp) self.regs.freeSpan(up_m.reg, up_m.width);

        const cont_reg = if (is_64)
            try self.emitCmp64(ind_m.reg, up_m.reg, if (is_signed) .slt else .ult)
        else blk: {
            const r = try self.alloc1();
            try self.push(.{ .icmpsel_imm = .{
                .dst = r,
                .a = ind_m.reg,
                .b = up_m.reg,
                .cmp = if (is_signed) .slt else .ult,
            } });
            break :blk r;
        };
        try self.push(.{ .cmp_zero_p0 = .{ .src = cont_reg } });
        self.regs.free1(cont_reg);
    }

    fn emitFor(self: *Emitter, op: ScfDialect.ForOp) abi.Error!void {
        if (!agx_spec.canEnterLoop(self.exec_depth)) return self.refuseControl(op.op.name.name, "exec_stack_nesting_limit");
        var plan = control.For.of(op) catch return error.InvalidArtifact;
        const iv_kind = try scalarKind(self, op.getLowerBound().type, op.op.name.name);
        const is_64 = switch (iv_kind) {
            .index, .i32, .u32 => false,
            .i64, .u64 => true,
            else => return self.refuseType(op.op.name.name, @tagName(iv_kind)),
        };
        const is_signed = (iv_kind == .i32 or iv_kind == .i64);

        const induction = try self.allocCarriedForType(op.getLowerBound().type, op.op.name.name);
        try self.emitMove(induction, try self.lookupRaw(op.getLowerBound()));
        try self.releaseValueUse(op.getLowerBound());

        const upper_copy = try self.allocCarriedForType(op.getUpperBound().type, op.op.name.name);
        defer self.freeTempValue(upper_copy);
        try self.emitMove(upper_copy, try self.lookupRaw(op.getUpperBound()));
        try self.releaseValueUse(op.getUpperBound());

        const raw_step = try self.lookupRaw(op.getStep());
        const const_step_imm: ?u7 = if (!is_64 and raw_step == .const_val and raw_step.const_val.bits <= 127)
            @intCast(raw_step.const_val.bits)
        else
            null;
        const step_copy: ?Value = if (const_step_imm != null) null else blk: {
            const sc = try self.allocCarriedForType(op.getStep().type, op.op.name.name);
            try self.emitMove(sc, raw_step);
            break :blk sc;
        };
        defer if (step_copy) |sc| self.freeTempValue(sc);
        try self.releaseValueUse(op.getStep());

        const accumulators = self.allocator.alloc(Value, plan.inits.len) catch return error.OutOfMemory;
        defer self.allocator.free(accumulators);
        const acc_order = self.allocator.alloc(usize, plan.inits.len) catch return error.OutOfMemory;
        defer self.allocator.free(acc_order);
        for (0..plan.inits.len) |idx| acc_order[idx] = idx;
        var ai: usize = 0;
        while (ai < acc_order.len) : (ai += 1) {
            var best: usize = ai;
            var best_w = self.regs.weight(plan.carried[acc_order[ai]]);
            var aj: usize = ai + 1;
            while (aj < acc_order.len) : (aj += 1) {
                const w = self.regs.weight(plan.carried[acc_order[aj]]);
                if (w > best_w) {
                    best = aj;
                    best_w = w;
                }
            }
            if (best != ai) {
                const tmp = acc_order[ai];
                acc_order[ai] = acc_order[best];
                acc_order[best] = tmp;
            }
            const idx = acc_order[ai];
            const init_arg = plan.inits[idx];
            accumulators[idx] = try self.allocCarriedForType(init_arg.type, op.op.name.name);
            try self.emitMove(accumulators[idx], try self.lookupRaw(init_arg));
            try self.releaseValueUse(init_arg);
        }

        try self.regs.reserve(self, self.cf_headroom);

        self.regs.enterLoop();
        self.exec_depth += agx_spec.loop_reconvergence_slots;
        try self.bindPinned(plan.induction, induction);
        for (plan.carried, accumulators) |block_arg, acc| {
            try self.regs.bind(block_arg, acc, .accumulator);
        }

        const head_lbl = self.freshLabel();
        const exit_lbl = self.freshLabel();

        try self.emitForCondToP0(induction, upper_copy, is_64, is_signed);
        try self.push(.{ .if_exec = .{ .invert = true } });
        try self.pushJmpNone(exit_lbl);
        try self.push(.push_loop);
        try self.pushLabel(head_lbl);

        try self.regs.emitArm(self, &plan.body, accumulators);

        {
            const ind_m = try self.materializeReg(induction);
            defer if (ind_m.temp) self.regs.freeSpan(ind_m.reg, ind_m.width);
            if (const_step_imm) |imm| {
                try self.push(.{ .iadd_ri = .{ .dst = ind_m.reg, .a = ind_m.reg, .imm = imm } });
            } else {
                const step_m = try self.materializeReg(step_copy.?);
                defer if (step_m.temp) self.regs.freeSpan(step_m.reg, step_m.width);
                if (is_64) {
                    try self.emitAdd64(ind_m.reg, ind_m.reg, step_m.reg);
                } else {
                    try self.push(.{ .iadd_rr = .{ .dst = ind_m.reg, .a = ind_m.reg, .b = step_m.reg } });
                }
            }
            if (induction == .spill) {
                try self.emitStackStoreSlot(ind_m.reg, induction.spill);
            }
        }
        try self.emitForCondToP0(induction, upper_copy, is_64, is_signed);
        try self.push(.{ .while_exec = .{ .invert = true } });
        try self.pushJmpAny(head_lbl);
        try self.push(.{ .pop_exec = .{ .depth = 2 } });
        try self.pushLabel(exit_lbl);
        try self.push(.{ .pop_exec = .{ .depth = 1 } });

        self.exec_depth -= agx_spec.loop_reconvergence_slots;
        self.regs.leaveLoop();
        self.freeBoundValue(plan.induction, induction);
        self.regs.flushDeferred(self);
        self.flushDeferredLocals();

        for (op.op.results.items, accumulators) |*res, acc| {
            try self.bind(res, acc);
        }
    }

    fn emitWhile(self: *Emitter, op: ScfDialect.WhileOp) abi.Error!void {
        if (!agx_spec.canEnterLoop(self.exec_depth)) return self.refuseControl(op.op.name.name, "exec_stack_nesting_limit");
        var plan = control.While.of(op) catch return error.InvalidArtifact;

        var carries: std.ArrayListUnmanaged(Value) = .empty;
        defer carries.deinit(self.allocator);
        for (plan.inits) |init_val| {
            const carry = try self.allocCarriedForType(init_val.type, op.op.name.name);
            try self.emitMove(carry, try self.lookupRaw(init_val));
            carries.append(self.allocator, carry) catch return error.OutOfMemory;
        }
        for (plan.inits) |init_val| try self.releaseValueUse(init_val);

        var alias_exits = (plan.exits.len == plan.before_arguments.len and op.op.results.items.len == plan.exits.len);
        if (alias_exits) {
            for (plan.exits, plan.before_arguments) |ex, ba| {
                if (ex != ba) {
                    alias_exits = false;
                    break;
                }
            }
        }

        var exits: std.ArrayListUnmanaged(Value) = .empty;
        defer exits.deinit(self.allocator);
        if (alias_exits) {
            exits.appendSlice(self.allocator, carries.items) catch return error.OutOfMemory;
        } else {
            for (op.op.results.items) |*res| {
                const exit_val = try self.allocCarriedForType(res.type, op.op.name.name);
                exits.append(self.allocator, exit_val) catch return error.OutOfMemory;
            }
        }

        const cond_copy = try self.allocCarriedForKind(.bool_reg);
        defer self.freeTempValue(cond_copy);

        try self.regs.reserve(self, self.cf_headroom);

        self.regs.enterLoop();
        self.exec_depth += agx_spec.loop_reconvergence_slots;
        for (plan.before_arguments, carries.items) |before_arg, carry| {
            try self.bindPinned(before_arg, carry);
        }

        const head_lbl = self.freshLabel();
        const skip_after_lbl = self.freshLabel();

        try self.push(.push_loop);
        try self.pushLabel(head_lbl);

        try plan.before.emit(self);

        if (!alias_exits) {
            try self.emitParallelMoves(exits.items, plan.exits);
            self.regs.endOp();
        }
        const cond_reg = try self.asBool(try self.require(plan.condition));
        try self.emitMove(cond_copy, .{ .bool_reg = cond_reg });
        self.regs.endOp();
        try self.releaseValueUse(plan.condition);
        for (plan.exits) |arg| try self.releaseValueUse(arg);

        try self.emitCondValToP0(cond_copy);
        try self.push(.{ .if_exec = .{ .invert = true } });
        try self.pushJmpNone(skip_after_lbl);

        for (plan.after_arguments, exits.items) |after_arg, exit_val| {
            try self.bindPinned(after_arg, exit_val);
        }
        try self.regs.emitArm(self, &plan.after, carries.items);

        try self.pushLabel(skip_after_lbl);
        try self.push(.{ .pop_exec = .{ .depth = 1 } });
        try self.emitCondValToP0(cond_copy);
        try self.push(.{ .while_exec = .{ .invert = true } });
        try self.pushJmpAny(head_lbl);
        try self.push(.{ .pop_exec = .{ .depth = 2 } });

        self.exec_depth -= agx_spec.loop_reconvergence_slots;
        self.regs.leaveLoop();
        if (!alias_exits) {
            for (plan.before_arguments, carries.items) |before_arg, c| {
                self.freeBoundValue(before_arg, c);
            }
        } else {
            for (plan.before_arguments, carries.items) |before_arg, c| {
                self.regs.clearOwnerSpan(before_arg, c);
            }
        }
        self.regs.flushDeferred(self);
        self.flushDeferredLocals();

        for (op.op.results.items, exits.items) |*res, exit_val| {
            try self.bind(res, exit_val);
        }
    }

    pub fn emitParallelMoves(self: *Emitter, destinations: []const Value, sources: []const *ir.Value) abi.Error!void {
        try self.regs.moves(self, destinations, sources);
    }

    pub fn emitMove(self: *Emitter, dst: Value, src: Value) abi.Error!void {
        if (src == .const_val) {
            const c = src.const_val;
            if (dst == .spill) {
                const d = dst.spill;
                const width = d.kind.regCount();
                if (width != c.kind.regCount()) return error.InvalidArtifact;
                const tmp = try self.allocForWidth(width);
                defer self.regs.freeSpan(tmp, width);
                try self.emitConstIntoReg(tmp, c);
                try self.emitStackStoreSlot(tmp, d);
                return;
            }
            const span = valueRegSpan(dst) orelse return error.InvalidArtifact;
            if (span.kind.regCount() != c.kind.regCount()) return error.InvalidArtifact;
            try self.emitConstIntoReg(span.base, c);
            return;
        }
        if (src == .unif_scalar) {
            const u = src.unif_scalar;
            if (dst == .spill) {
                const d = dst.spill;
                const width = d.kind.regCount();
                if (width != u.kind.regCount()) return error.InvalidArtifact;
                const tmp = try self.allocForWidth(width);
                defer self.regs.freeSpan(tmp, width);
                try self.emitUnifIntoReg(tmp, u);
                try self.emitStackStoreSlot(tmp, d);
                return;
            }
            const span = valueRegSpan(dst) orelse return error.InvalidArtifact;
            if (span.kind.regCount() != u.kind.regCount()) return error.InvalidArtifact;
            try self.emitUnifIntoReg(span.base, u);
            return;
        }
        if (dst == .spill and src == .spill) {
            const d = dst.spill;
            const s = src.spill;
            if (d.frame_offset == s.frame_offset) return;
            const width = d.kind.regCount();
            const tmp = try self.allocForWidth(width);
            defer self.regs.freeSpan(tmp, width);
            try self.emitStackLoadSlot(tmp, s);
            try self.emitStackStoreSlot(tmp, d);
            return;
        }
        if (dst == .spill) {
            const d = dst.spill;
            const span = valueRegSpan(src) orelse return error.InvalidArtifact;
            if (span.kind.regCount() != d.kind.regCount()) return error.InvalidArtifact;
            try self.emitStackStoreSlot(span.base, d);
            return;
        }
        if (src == .spill) {
            const s = src.spill;
            const span = valueRegSpan(dst) orelse return error.InvalidArtifact;
            if (span.kind.regCount() != s.kind.regCount()) return error.InvalidArtifact;
            try self.emitStackLoadSlot(span.base, s);
            return;
        }
        switch (dst) {
            .bool_reg => |d| {
                const s = try self.asBool(src);
                if (d != s) try self.push(.{ .iadd_ri = .{ .dst = d, .a = s, .imm = 0 } });
            },
            .u32, .s32 => |d| {
                const s = try self.asU32(src);
                if (d != s) try self.push(.{ .iadd_ri = .{ .dst = d, .a = s, .imm = 0 } });
            },
            .f16 => |d| {
                const s = try self.asF16(src);
                if (d != s) try self.push(.{ .iadd_ri = .{ .dst = d, .a = s, .imm = 0 } });
            },
            .bf16 => |d| {
                const s = try self.asBf16(src);
                if (d != s) try self.push(.{ .iadd_ri = .{ .dst = d, .a = s, .imm = 0 } });
            },
            .f32 => |d| {
                const s = try self.asF32(src);
                if (d != s) try self.push(.{ .iadd_ri = .{ .dst = d, .a = s, .imm = 0 } });
            },
            .u64, .i64 => |d| {
                const s = try self.asU64(src);
                if (d != s) {
                    try self.push(.{ .iadd_ri = .{ .dst = d, .a = s, .imm = 0 } });
                    try self.push(.{ .iadd_ri = .{ .dst = d + 1, .a = s + 1, .imm = 0 } });
                }
            },
            .buf_u, .shared, .local, .spill, .const_val, .unif_scalar => return error.InvalidArtifact,
        }
    }

    fn asBool(self: *Emitter, val: Value) abi.Error!agx.Reg {
        return switch (val) {
            .bool_reg => |r| r,
            else => self.refuseType("metal_agx", "expected_bool"),
        };
    }

    fn asU32(self: *Emitter, val: Value) abi.Error!agx.Reg {
        return switch (val) {
            .u32, .s32 => |r| r,
            else => self.refuseType("metal_agx", "expected_i32"),
        };
    }

    fn asF16(self: *Emitter, val: Value) abi.Error!agx.Reg {
        return switch (val) {
            .f16 => |r| r,
            else => self.refuseType("metal_agx", "expected_f16"),
        };
    }

    fn asBf16(self: *Emitter, val: Value) abi.Error!agx.Reg {
        return switch (val) {
            .bf16 => |r| r,
            else => self.refuseType("metal_agx", "expected_bf16"),
        };
    }

    fn asF32(self: *Emitter, val: Value) abi.Error!agx.Reg {
        return switch (val) {
            .f32 => |r| r,
            else => self.refuseType("metal_agx", "expected_f32"),
        };
    }

    fn asFloatReg(self: *Emitter, val: Value, kind: ScalarKind) abi.Error!agx.Reg {
        return switch (kind) {
            .f16 => self.asF16(val),
            .bf16 => self.asBf16(val),
            .f32 => self.asF32(val),
            else => self.refuseType("metal_agx", @tagName(kind)),
        };
    }

    fn asU64(self: *Emitter, val: Value) abi.Error!agx.Reg {
        return switch (val) {
            .u64, .i64 => |r| r,
            else => self.refuseType("metal_agx", "expected_i64"),
        };
    }

    fn asAny32(self: *Emitter, val: Value) abi.Error!agx.Reg {
        return switch (val) {
            .bool_reg, .u32, .s32, .f16, .bf16, .f32 => |r| r,
            else => self.refuseType("metal_agx", "expected_32bit_value"),
        };
    }
};

fn floatValueForKind(kind: ScalarKind, reg: agx.Reg) Value {
    return switch (kind) {
        .f16 => .{ .f16 = reg },
        .bf16 => .{ .bf16 = reg },
        .f32 => .{ .f32 = reg },
        else => unreachable,
    };
}

fn intValueForKind(kind: ScalarKind, reg: agx.Reg) Value {
    return switch (kind) {
        .i8, .i16, .i32 => .{ .s32 = reg },
        .index, .u8, .u16, .u32 => .{ .u32 = reg },
        else => unreachable,
    };
}

fn scalarKind(self: *Emitter, typ: ir.Type, op_name: []const u8) abi.Error!ScalarKind {
    return scalar_kinds.kindFromType(typ) orelse self.refuseType(op_name, "unsupported_scalar_type");
}

fn elementByteSize(kind: ScalarKind) u32 {
    return gpu_layout.scalarByteSize(.metal, kind);
}

fn memWidthForKind(self: *Emitter, kind: ScalarKind, op_name: []const u8) abi.Error!agx.MemWidth {
    return switch (kind) {
        .bool, .i8, .u8 => .u8,
        .i16, .u16, .f16, .bf16 => .u16,
        .index, .i32, .u32, .f32 => .u32,
        .i64, .u64 => .u64,
        else => self.refuseType(op_name, @tagName(kind)),
    };
}

fn memrefInfo(typ: ir.Type) ?MemrefInfo {
    return simt.decodeMemref(typ, scalar_kinds, null);
}

fn isFloatTransportOp(op: *ir.Operation) bool {
    const name = op.name.name;
    inline for (.{
        "builtin.module",
        "func.func",
        "func.return",
        "arith.constant",
        "arith.bitcast",
        "arith.select",
        "arith.min",
        "arith.max",
        "memref.alloc",
        "memref.alloca",
        "memref.load",
        "memref.store",
        "memref.atomic_cas",
        "scf.if",
        "scf.for",
        "scf.while",
        "scf.yield",
        "scf.condition",
        "gpu.shfl_sync",
    }) |allowed| {
        if (std.mem.eql(u8, name, allowed)) return true;
    }
    const combiner = if (std.mem.eql(u8, name, GpuDialect.WarpReduceOp.operation_name))
        (GpuDialect.WarpReduceOp{ .op = op }).getOpKind()
    else if (std.mem.eql(u8, name, GpuDialect.WarpScanOp.operation_name))
        (GpuDialect.WarpScanOp{ .op = op }).getOpKind()
    else
        null;
    if (combiner) |kind| return kind == .min or kind == .max;
    return false;
}

fn validateNumerics(module: *ir.Operation, refusal: ?*abi.Refusal) abi.Error!void {
    const policy = module.getContext().arithmetic_policy;
    const Check = struct {
        policy: ir.interfaces.effects.ArithmeticPolicy,
        refusal: ?*abi.Refusal,

        fn checkType(self: *const @This(), op: *ir.Operation, typ: ir.Type) abi.Error!void {
            const op_name = op.name.name;
            const raw_kind = dialects.arith.scalarKindFromType(typ) orelse blk: {
                const name = typ.getDialectTypeName() orelse return;
                if (!std.mem.eql(u8, name, MemrefDialect.name)) return;
                const params = MemrefDialect.parseMemrefParams(typ.getDialectParamKey() orelse return) orelse return;
                break :blk dialects.arith.scalarKindFromTypeName(params.element_type_name) orelse return;
            };
            if (!dialects.arith.scalarKindIsFloat(raw_kind)) return;
            if (raw_kind == .f64) {
                return abi.Refusal.refuse(
                    self.refusal,
                    abi.Refusal.init(.element_type, op_name, .{ .name = .init(@tagName(raw_kind)) }, .plain),
                );
            }
            if (!self.policy.permitsFloatingValues()) {
                return abi.Refusal.refuse(
                    self.refusal,
                    abi.Refusal.init(.float_control, op_name, .{ .name = .init("floating_environment") }, .plain),
                );
            }
            if (std.mem.eql(u8, op_name, ArithDialect.DivOp.operation_name) and self.policy.division == .correctly_rounded) {
                return abi.Refusal.refuse(
                    self.refusal,
                    abi.Refusal.init(.float_control, op_name, .{ .name = .init("division.correctly_rounded") }, .plain),
                );
            }
            if (std.mem.eql(u8, op_name, ArithDialect.SqrtOp.operation_name) and self.policy.square_root == .correctly_rounded) {
                return abi.Refusal.refuse(
                    self.refusal,
                    abi.Refusal.init(.float_control, op_name, .{ .name = .init("square_root.correctly_rounded") }, .plain),
                );
            }
            if ((std.mem.eql(u8, op_name, ArithDialect.Exp2Op.operation_name) or std.mem.eql(u8, op_name, ArithDialect.Log2Op.operation_name)) and
                (self.policy.library == .correctly_rounded or self.policy.f32_transcendental == .faithful))
            {
                return abi.Refusal.refuse(
                    self.refusal,
                    abi.Refusal.init(.float_control, op_name, .{ .name = .init("unqualified.faithful") }, .plain),
                );
            }
            if (!isFloatTransportOp(op)) {
                if (self.policy.subnormals == .preserve) {
                    return abi.Refusal.refuse(
                        self.refusal,
                        abi.Refusal.init(.float_control, op_name, .{ .name = .init("subnormals.preserve") }, .plain),
                    );
                }
                if (self.policy.f32_basic == .strict) {
                    return abi.Refusal.refuse(
                        self.refusal,
                        abi.Refusal.init(.float_control, op_name, .{ .name = .init("unqualified.nearest_even") }, .plain),
                    );
                }
            }
        }

        fn visit(self: *@This(), op: *ir.Operation) abi.Error!ir.WalkResult {
            for (op.operands.items) |operand| {
                try self.checkType(op, operand.value.type);
            }
            for (op.results.items) |result| {
                try self.checkType(op, result.type);
            }
            for (op.regions.items) |*region| {
                var blocks = region.getBlocks();
                while (blocks.next()) |block| {
                    for (block.arguments.items) |arg| {
                        try self.checkType(op, arg.type);
                    }
                }
            }
            return .advance;
        }
    };
    var check = Check{ .policy = policy, .refusal = refusal };
    _ = module.walk(.{ .order = .pre_order }, &check, Check.visit) catch |err| return switch (err) {
        error.UnsupportedOperation => error.UnsupportedOperation,
        error.CapabilityMismatch => error.CapabilityMismatch,
        error.OutOfMemory => error.OutOfMemory,
        else => error.InvalidArtifact,
    };
}
