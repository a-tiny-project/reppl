const std = @import("std");
const isa = @import("isa");
const sass = isa.sass;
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
const nvptx = @import("root.zig");
const cubin_f64_math = @import("cubin_f64_math.zig");
const gpu = @import("dialects").gpu;
const subgroup = @import("../subgroup.zig");
const gpu_layout = @import("../layout.zig");

const ir = choir_pkg.ir;
const dialects = choir_pkg.dialects;

const Allocator = std.mem.Allocator;
const ArithDialect = dialects.ArithDialect;
const CmpPredicate = dialects.arith.CmpPredicate;
const arith_names = dialects.arith.type_names;
const BuiltinDialect = dialects.BuiltinDialect;
const FuncDialect = dialects.FuncDialect;
const MemrefDialect = dialects.MemrefDialect;
const NvptxDialect = nvptx.NvptxDialect;
const ScfDialect = dialects.ScfDialect;
const ScalarKind = dialects.arith.ScalarKind;

const scalar_kinds = dialects.arith.ScalarSet.init(&.{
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
    .f64,
    .index,
    .bool,
});

const sass_spec = simt.targetSpec(.sass);

comptime {
    std.debug.assert(sass_spec.max_local_frame_bytes == sass.cubin.max_local_memory_per_thread);
    std.debug.assert(sass_spec.max_reconvergence_depth == sass_spec.registers.barriers);
}

pub const EmitOptions = struct {
    sm_version: u8 = sass.cubin.sm89,
};

pub fn emitCubin(
    result_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusal: ?*abi.Refusal,
) abi.Error![]u8 {
    return emitCubinRecording(result_allocator, result_allocator, entry_name, module, .{}, refusal, null, null);
}

pub fn emitCubinRecording(
    result_allocator: Allocator,
    working_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    options: EmitOptions,
    refusal: ?*abi.Refusal,
    cause: ?*?@import("passes").PassCause,
    facts: ?*?abi.body.EmissionResources,
) abi.Error![]u8 {
    if (cause) |slot| slot.* = null;
    if (facts) |slot| slot.* = null;
    const arch = sass.Arch.fromSmVersion(options.sm_version) orelse {
        return abi.Refusal.refuse(
            refusal,
            abi.Refusal.init(.feature, "cuda_cubin", .{ .name = .init("sm_80..sm_120") }, .plain),
        );
    };
    try @import("../root.zig").numerics.requireModule(working_allocator, .ptx, module, .{}, refusal, null);
    try @import("../root.zig").requirements.enterRecording(module, .ptx, cause);
    try control.validateTargetModule(working_allocator, module, .{}, refusal);

    var emitter = Emitter.init(working_allocator, arch, entry_name, module, refusal);
    defer emitter.deinit();
    const bytes = try emitter.emit(result_allocator);
    if (facts) |slot| slot.* = emitter.statistics();
    return bytes;
}

const RegPool = registers.File(Value, simt.registerLayout(.sass));

fn spillWidth(kind: SpillKind) sass.MemWidth {
    return switch (kind.regCount()) {
        1 => .b32,
        2 => .b64,
        4 => .b128,
        else => unreachable,
    };
}

const Value = union(enum) {
    bool_reg: sass.Reg,
    u32: sass.Reg,
    s32: sass.Reg,
    u64: sass.Reg,
    i64: sass.Reg,
    f32: sass.Reg,
    f32x4: sass.Reg,
    f64: sass.Reg,
    ptr: sass.Reg,
    shared: u32,
    local: u32,
    spill: SpillSlot,

    pub fn same(a: Value, b: Value) bool {
        return switch (a) {
            .bool_reg => |r| b == .bool_reg and b.bool_reg == r,
            .u32, .s32 => |r| (b == .u32 and b.u32 == r) or (b == .s32 and b.s32 == r),
            .u64, .i64 => |r| (b == .u64 and b.u64 == r) or (b == .i64 and b.i64 == r),
            .f32 => |r| b == .f32 and b.f32 == r,
            .f32x4 => |r| b == .f32x4 and b.f32x4 == r,
            .f64 => |r| b == .f64 and b.f64 == r,
            .spill => |s| b == .spill and b.spill.frame_offset == s.frame_offset,
            .ptr, .shared, .local => false,
        };
    }

    pub fn reloadKind(self: Value) ?SpillKind {
        return switch (self) {
            .spill => |slot| slot.kind,
            else => null,
        };
    }
};

fn valueSpillKind(val: Value) ?SpillKind {
    return if (valueRegSpan(val)) |s| s.kind else val.reloadKind();
}

const SharedAllocation = struct {
    extent: u32,
    byte_offset: u32,
    is_dynamic: bool,
};

const LocalAllocation = struct {
    extent: u32,
    byte_offset: u32,
    element: ScalarKind,
};

const LocalAddress = struct {
    reg: sass.Reg,
    offset: i24,
    is_temp: bool,
};

const HoistedMmaA = struct {
    vals: [4]*const ir.Value,
    packed_base: sass.Reg,
};

const HoistedMmaB = struct {
    vals: [2]*const ir.Value,
    packed_base: sass.Reg,
};

const ActiveForMma = struct {
    cf_depth: u32,
    carried: []const *ir.Value,
    yielded: []const *ir.Value,
    hoisted_a: []const HoistedMmaA,
    hoisted_b: []const HoistedMmaB,
};

const Emitter = struct {
    allocator: Allocator,
    arch: sass.Arch,
    entry_name: []const u8,
    module: *ir.Operation,
    refusals: simt.Refusals,
    items: std.ArrayListUnmanaged(sass.scoreboard.Item) = .empty,
    params: std.ArrayListUnmanaged(sass.cubin.Parameter) = .empty,
    constant3: std.ArrayListUnmanaged(u8) = .empty,
    exp_const3_offset: ?u32 = null,
    log_const3_offset: ?u32 = null,
    parameter_size: u16 = 0,
    regs: RegPool,
    shared_allocs: std.AutoHashMapUnmanaged(u32, SharedAllocation) = .{},
    next_shared_id: u32 = 0,
    local_allocs: std.AutoHashMapUnmanaged(u32, LocalAllocation) = .{},
    next_local_id: u32 = 0,
    frame: simt.Frame,
    total_static_shared: u32 = 0,
    static_shared_bytes: u32 = 0,
    static_shared_align: u32 = 16,
    dynamic_shared_base: u32 = 0,
    dynamic_shared_bytes: u32 = 0,
    dynamic_shared_align: u32 = 0,
    next_label: u32 = 1,
    barrier_depth: u8 = 0,
    requires_strict_reconvergence: bool = false,
    active_for_mma: ?ActiveForMma = null,
    emission_facts: abi.body.EmissionResources = .{ .target = .ptx },

    const OperationHandler = *const fn (*Emitter, *ir.Operation) abi.Error!void;
    const cf_headroom_regs: u32 = sass_spec.cf_headroom_regs;

    fn init(
        allocator: Allocator,
        arch: sass.Arch,
        entry_name: []const u8,
        module: *ir.Operation,
        refusal: ?*abi.Refusal,
    ) Emitter {
        return .{
            .allocator = allocator,
            .regs = .{ .allocator = allocator },
            .frame = simt.Frame.initForTarget(allocator, .sass),
            .arch = arch,
            .entry_name = entry_name,
            .module = module,
            .refusals = .{ .slot = refusal },
        };
    }

    fn deinit(self: *Emitter) void {
        self.regs.deinit();
        self.frame.deinit();
        self.local_allocs.deinit(self.allocator);
        self.shared_allocs.deinit(self.allocator);
        self.constant3.deinit(self.allocator);
        self.params.deinit(self.allocator);
        self.items.deinit(self.allocator);
    }

    fn statistics(self: *const Emitter) abi.body.EmissionResources {
        var result = self.emission_facts;
        result.virtual_words = self.regs.high_water;
        result.virtual_predicates = sass_spec.registers.predicates;
        return result;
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

    fn refuseFeature(self: *Emitter, op_name: []const u8, detail: []const u8) abi.Error {
        return self.refusals.feature(op_name, detail);
    }

    fn emitLoadCbank32(self: *Emitter, dst: sass.Reg, offset: u16) abi.Error!void {
        if (self.arch.supportsCbankAlu()) {
            try self.push(.{ .mov_cbank = .{ .dst = dst, .cbank = .{ .offset = offset } } });
        } else {
            try self.push(.{ .ldc = .{ .dst = dst, .base = sass.rz, .cbank = .{ .offset = offset }, .width = .b32 } });
        }
    }

    pub fn allocFrameSlot(self: *Emitter, bytes: u32, alignment: u32) abi.Error!u32 {
        return self.frame.allocSlot(bytes, alignment, self.refusals);
    }

    pub fn allocSpillSlot(self: *Emitter, kind: SpillKind) abi.Error!u32 {
        return self.frame.allocSpill(kind, self.refusals);
    }

    pub fn emitStackStoreSlot(self: *Emitter, reg: sass.Reg, slot: SpillSlot) abi.Error!void {
        try self.push(.{ .stl = .{
            .addr = 1,
            .offset = @intCast(slot.frame_offset),
            .src = reg,
            .width = spillWidth(slot.kind),
        } });
    }

    pub fn freeBoundValue(self: *Emitter, owner: *const ir.Value, val: Value) void {
        self.regs.clearOwnerSpan(owner, val);
        self.regs.freeValue(val);
    }

    pub fn alloc1(self: *Emitter) abi.Error!sass.Reg {
        if (try self.regs.acquire(self, 1)) |r| return r;
        return self.refuseOp("cuda_cubin", "register_budget_exceeded");
    }

    pub fn alloc2(self: *Emitter) abi.Error!sass.Reg {
        if (try self.regs.acquire(self, 2)) |r| return r;
        return self.refuseOp("cuda_cubin", "register_pair_budget_exceeded");
    }

    pub fn tryAlloc2(self: *Emitter) abi.Error!?sass.Reg {
        return self.regs.acquire(self, 2);
    }

    fn ensureConst3Table(self: *Emitter, slot: *?u32, words: []const u64) abi.Error!u32 {
        if (slot.*) |off| return off;
        const rem = self.constant3.items.len % 8;
        if (rem != 0) try self.constant3.appendNTimes(self.allocator, 0, 8 - rem);
        const off: u32 = @intCast(self.constant3.items.len);
        var buf: [8]u8 = undefined;
        for (words) |w| {
            std.mem.writeInt(u64, &buf, w, .little);
            try self.constant3.appendSlice(self.allocator, &buf);
        }
        slot.* = off;
        return off;
    }

    fn alloc4(self: *Emitter) abi.Error!sass.Reg {
        if (try self.regs.acquire(self, 4)) |r| return r;
        return self.refuseOp("cuda_cubin", "register_quad_budget_exceeded");
    }

    pub fn allocForWidth(self: *Emitter, width: u8) abi.Error!sass.Reg {
        return switch (width) {
            1 => self.alloc1(),
            2 => self.alloc2(),
            4 => self.alloc4(),
            else => error.InvalidArtifact,
        };
    }

    fn spillKindForIrType(self: *Emitter, typ: ir.Type, op_name: []const u8) abi.Error!SpillKind {
        if (isVec4F32Type(typ)) return .f32x4;
        if (memrefInfo(typ) != null) return self.refuseOp("cuda_cubin", "non_value_carried_type");
        const kind = try computeKind(self, typ, op_name);
        return switch (kind) {
            .bool => .bool_reg,
            .u32 => .u32,
            .i32 => .s32,
            .u64 => .u64,
            .i64 => .i64,
            .f32 => .f32,
            .f64 => .f64,
            else => self.refuseType(op_name, @tagName(kind)),
        };
    }

    fn allocRegForKind(self: *Emitter, kind: SpillKind) abi.Error!Value {
        const reg = try self.allocForWidth(kind.regCount());
        return kind.makeValue(Value, reg);
    }

    fn allocCarriedForKind(self: *Emitter, kind: SpillKind) abi.Error!Value {
        return self.regs.carried(self, kind, cf_headroom_regs);
    }

    fn allocCarriedForType(self: *Emitter, typ: ir.Type, op_name: []const u8) abi.Error!Value {
        const kind = try self.spillKindForIrType(typ, op_name);
        return self.allocCarriedForKind(kind);
    }

    pub fn allocTempNoSpill(self: *Emitter, val: Value) abi.Error!Value {
        const kind = valueSpillKind(val) orelse return self.refuseOp("cuda_cubin", "non_value_carried_type");
        return self.regs.temporary(self, kind);
    }

    pub fn push(self: *Emitter, inst: sass.Inst) abi.Error!void {
        self.items.append(self.allocator, .{ .inst = inst }) catch return error.OutOfMemory;
    }

    pub fn pushLabel(self: *Emitter, label: u32) abi.Error!void {
        self.items.append(self.allocator, .{ .label = label }) catch return error.OutOfMemory;
    }

    pub fn pushBra(self: *Emitter, guard: sass.Guard, target: u32) abi.Error!void {
        self.items.append(self.allocator, .{ .bra_label = .{ .guard = guard, .target = target } }) catch return error.OutOfMemory;
    }

    fn pushBssy(self: *Emitter, bar: sass.BarrierReg, target: u32) abi.Error!void {
        self.items.append(self.allocator, .{ .bssy_label = .{ .bar = bar, .target = target } }) catch return error.OutOfMemory;
    }

    fn acquireBarrier(self: *Emitter, op_name: []const u8) abi.Error!?sass.BarrierReg {
        if (sass_spec.canEnterBranch(self.barrier_depth)) {
            const bar: sass.BarrierReg = @intCast(self.barrier_depth);
            self.barrier_depth += 1;
            return bar;
        }
        if (self.requires_strict_reconvergence) {
            return self.refuseControl(op_name, "barrier_nesting_limit");
        }
        return null;
    }

    fn releaseBarrier(self: *Emitter, bar: ?sass.BarrierReg) abi.Error!void {
        const reg = bar orelse return;
        self.barrier_depth -= 1;
        try self.push(.{ .bsync = .{ .bar = reg } });
    }

    pub fn freshLabel(self: *Emitter) u32 {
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

    pub fn emitReload(self: *Emitter, reg: sass.Reg, val: Value) abi.Error!void {
        const slot = val.spill;
        try self.push(.{ .ldl = .{
            .dst = reg,
            .addr = 1,
            .offset = @intCast(slot.frame_offset),
            .width = spillWidth(slot.kind),
        } });
    }

    pub fn observeOp(self: *Emitter, op: *ir.Operation) void {
        if (std.mem.eql(u8, op.name.name, NvptxDialect.ActiveMaskOp.operation_name) or
            std.mem.eql(u8, op.name.name, NvptxDialect.MmaSyncOp.operation_name))
        {
            self.requires_strict_reconvergence = true;
        }
    }

    fn releaseOpOperands(self: *Emitter, op: *ir.Operation) abi.Error!void {
        for (op.operands.items) |operand| {
            try self.releaseValueUse(operand.value);
        }
    }

    pub fn releaseValueUse(self: *Emitter, value: *const ir.Value) abi.Error!void {
        const val = try self.regs.release(value) orelse return;
        self.freeBoundValue(value, val);
    }

    fn prescanShared(self: *Emitter, block: *ir.Block) abi.Error!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            if (std.mem.eql(u8, op.name.name, MemrefDialect.AllocOp.operation_name)) {
                const alloc_op = MemrefDialect.AllocOp{ .op = op };
                const info = memrefInfo(alloc_op.getResult().type) orelse return error.InvalidArtifact;
                if (info.addr_space == .shared) {
                    const size = info.size orelse return error.InvalidArtifact;
                    const bytes64 = std.math.mul(u64, size, elementByteSize(info.element)) catch return error.InvalidArtifact;
                    const bytes = std.math.cast(u32, bytes64) orelse return error.InvalidArtifact;
                    if (bytes == 0) return error.InvalidArtifact;
                    var alignment = std.math.cast(u32, info.alignment orelse elementByteSize(info.element)) orelse return error.InvalidArtifact;
                    if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
                    if (info.element == .f32) alignment = @max(alignment, 16);
                    if (alloc_op.getDynamicSize() != null) {
                        const dyn_off = try dynamicSharedByteOffset(op);
                        if (dyn_off % alignment != 0) return error.InvalidArtifact;
                        self.dynamic_shared_align = @max(self.dynamic_shared_align, alignment);
                    } else {
                        self.static_shared_align = @max(self.static_shared_align, alignment);
                        const aligned_off = try alignForwardU32(self.static_shared_bytes, alignment);
                        self.static_shared_bytes = std.math.add(u32, aligned_off, bytes) catch return error.InvalidArtifact;
                    }
                }
            }
            for (op.regions.items) |*region| {
                var blocks = region.getBlocks();
                while (blocks.next()) |child| {
                    try self.prescanShared(child);
                }
            }
        }
    }

    fn emit(self: *Emitter, result_allocator: Allocator) abi.Error![]u8 {
        const func = try self.findKernelFunction();
        const entry_block = func.getEntryBlock();

        try self.regs.countUses(self, entry_block, 0);
        try self.prescanShared(entry_block);
        self.total_static_shared = self.static_shared_bytes;
        self.dynamic_shared_base = if (self.dynamic_shared_align != 0)
            try alignForwardU32(self.total_static_shared, self.dynamic_shared_align)
        else
            self.total_static_shared;
        self.static_shared_bytes = 0;

        try self.emitLoadCbank32(1, self.arch.stackPointerCbankOffset());
        const sp_adjust_idx = self.items.items.len;
        try self.push(.{ .nop = .{} });
        try self.push(.{ .uldc = .{ .dst = 4, .cbank = .{ .offset = self.arch.globalDescCbankOffset() }, .is_64 = true } });

        try self.emitParameterLoads(func);
        try self.emitBlock(entry_block);

        if (self.items.items.len == 0 or !isTerminalExit(self.items.items[self.items.items.len - 1])) {
            try self.push(.{ .exit = .{} });
        }

        const final_frame_size = if (self.frame.bytes == 0)
            0
        else
            try alignForwardU32(self.frame.bytes, 16);
        if (final_frame_size > sass_spec.max_local_frame_bytes) {
            return self.refuseSpace("cuda_cubin", "local_frame_exceeded");
        }
        if (final_frame_size > 0) {
            const neg_frame: i32 = -@as(i32, @intCast(final_frame_size));
            self.items.items[sp_adjust_idx] = .{
                .inst = .{
                    .iadd3_imm = .{
                        .dst = 1,
                        .ra = 1,
                        .imm = @bitCast(neg_frame),
                        .rc = sass.rz,
                    },
                },
            };
        } else {
            _ = self.items.orderedRemove(sp_adjust_idx);
        }

        var assembled = sass.assembleForArch(self.allocator, self.arch, self.items.items, true) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.CompilationFailed,
        };
        defer assembled.deinit(self.allocator);

        const code = assembled.codeBytes(self.allocator) catch return error.OutOfMemory;
        defer self.allocator.free(code);

        const base_static_shared = @max(self.total_static_shared, self.static_shared_bytes);
        const final_static_shared = if (self.dynamic_shared_align != 0)
            try alignForwardU32(base_static_shared, self.dynamic_shared_align)
        else
            base_static_shared;
        const final_static_align = if (self.dynamic_shared_align != 0)
            @max(self.static_shared_align, self.dynamic_shared_align)
        else
            self.static_shared_align;
        self.emission_facts.static_shared_bytes_bound = final_static_shared;
        self.emission_facts.dynamic_shared_bytes_minimum = self.dynamic_shared_bytes;

        return sass.cubin.emit(result_allocator, .{
            .entry = self.entry_name,
            .sm_version = self.arch.smVersion(),
            .code = code,
            .registers = assembled.registers,
            .barriers = assembled.barriers,
            .static_shared_bytes = final_static_shared,
            .static_shared_align = final_static_align,
            .frame_size = final_frame_size,
            .min_stack_size = final_frame_size,
            .constant3 = self.constant3.items,
            .parameters = self.params.items,
            .parameter_size = self.parameter_size,
            .exit_offsets = assembled.exit_offsets,
        }) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.CompilationFailed,
        };
    }

    fn isTerminalExit(item: sass.scoreboard.Item) bool {
        return switch (item) {
            .inst => |inst| switch (inst) {
                .exit => |e| e.guard.pred == sass.pt and !e.guard.negated,
                else => false,
            },
            else => false,
        };
    }

    fn findKernelFunction(self: *Emitter) abi.Error!FuncDialect.FuncOp {
        return control.findKernelFunction(self.module, self.entry_name);
    }

    fn emitParameterLoads(self: *Emitter, func: FuncDialect.FuncOp) abi.Error!void {
        const args = func.getArguments();
        var cursor: u32 = 0;
        for (args) |arg| {
            const size = try parameterByteSize(self, arg.type);
            cursor = std.mem.alignForward(u32, cursor, size);
            const off16 = std.math.cast(u16, cursor) orelse return error.InvalidArtifact;
            const size16 = std.math.cast(u16, size) orelse return error.InvalidArtifact;
            cursor = std.math.add(u32, cursor, size) catch return error.InvalidArtifact;

            self.params.append(self.allocator, .{ .offset = off16, .size = size16 }) catch return error.OutOfMemory;
            self.emission_facts.parameter_bytes = cursor;
            self.emission_facts.parameter_alignment = @max(self.emission_facts.parameter_alignment, size);

            const cbank_off: u16 = std.math.add(u16, self.arch.parameterBaseOffset(), off16) catch return error.InvalidArtifact;
            if (self.regs.remaining(arg) == null) continue;

            if (memrefInfo(arg.type)) |memref| {
                if (!isKernelParameterAddressSpace(memref.addr_space)) {
                    return self.refuseSpace("func.func", "parameter_address_space");
                }
                const r = try self.alloc2();
                try self.emitLoadCbank32(r, cbank_off);
                try self.emitLoadCbank32(r + 1, cbank_off + 4);
                try self.bind(arg, .{ .ptr = r });
                self.regs.endOp();
                continue;
            }
            const kind = try scalarKind(self, arg.type, "func.func");
            switch (kind) {
                .i64 => {
                    const r = try self.alloc2();
                    try self.emitLoadCbank32(r, cbank_off);
                    try self.emitLoadCbank32(r + 1, cbank_off + 4);
                    try self.bind(arg, .{ .i64 = r });
                },
                .u64 => {
                    const r = try self.alloc2();
                    try self.emitLoadCbank32(r, cbank_off);
                    try self.emitLoadCbank32(r + 1, cbank_off + 4);
                    try self.bind(arg, .{ .u64 = r });
                },
                .f64 => {
                    const r = try self.alloc2();
                    try self.emitLoadCbank32(r, cbank_off);
                    try self.emitLoadCbank32(r + 1, cbank_off + 4);
                    try self.bind(arg, .{ .f64 = r });
                },
                .u8, .u16, .u32 => {
                    const r = try self.alloc1();
                    try self.emitLoadCbank32(r, cbank_off);
                    try self.bind(arg, .{ .u32 = r });
                },
                .i8, .i16, .i32 => {
                    const r = try self.alloc1();
                    try self.emitLoadCbank32(r, cbank_off);
                    try self.bind(arg, .{ .s32 = r });
                },
                .f32 => {
                    const r = try self.alloc1();
                    try self.emitLoadCbank32(r, cbank_off);
                    try self.bind(arg, .{ .f32 = r });
                },
                .index, .bool, .f16, .bf16 => return self.refuseType("func.func", @tagName(kind)),
            }
            self.regs.endOp();
        }
        self.parameter_size = std.math.cast(u16, cursor) orelse return error.InvalidArtifact;
    }

    fn emitBlock(self: *Emitter, block: *ir.Block) abi.Error!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            try self.emitOperation(op);
        }
    }

    pub fn emitOperation(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const handler = operation_emitters.get(op.name.name) orelse {
            return self.refuseOp(op.name.name, "unsupported_sass_operation");
        };
        try handler(self, op);
        for (op.results.items) |*result| {
            try self.narrowResult(op, result);
            self.regs.discardUnused(self, result);
        }
        if (!control.isStructured(op.name.name)) {
            try self.releaseOpOperands(op);
        }
        self.regs.endOp();
    }

    fn narrowResult(self: *Emitter, op: *ir.Operation, result: *ir.Value) abi.Error!void {
        const kind = scalar_kinds.kindFromType(result.type) orelse return;
        if (kind == .f16 or kind == .bf16) {
            inline for (.{
                NvptxDialect.LoadGlobalOp.operation_name,
                NvptxDialect.LoadSharedOp.operation_name,
                NvptxDialect.LoadLocalOp.operation_name,
                ArithDialect.SelectOp.operation_name,
                ArithDialect.NegOp.operation_name,
                ArithDialect.AbsOp.operation_name,
                ScfDialect.IfOp.operation_name,
                ScfDialect.ForOp.operation_name,
                ScfDialect.WhileOp.operation_name,
            }) |name| if (std.mem.eql(u8, op.name.name, name)) return;
            if (std.mem.eql(u8, op.name.name, ArithDialect.CastOp.operation_name) and
                op.operands.items[0].value.type.eql(result.type)) return;
            const orig = try self.lookupRaw(result);
            const input = try self.require(result);
            const f32_reg = try self.asF32(input);
            const rounded = if (kind == .bf16) blk: {
                const bits = try self.emitF32ToBf16Bits(f32_reg);
                defer self.regs.free1(bits);
                break :blk try self.emitBf16BitsToF32(bits);
            } else blk: {
                const half = try self.alloc1();
                defer self.regs.free1(half);
                const out = try self.alloc1();
                try self.push(.{ .f2fp_f32_to_f16 = .{ .dst = half, .src = f32_reg } });
                try self.push(.{ .hadd2_f16_to_f32 = .{ .dst = out, .src = half } });
                break :blk out;
            };
            if (orig != .spill) self.freeBoundValue(result, orig);
            try self.bind(result, .{ .f32 = rounded });
            return;
        }
        const bits = gpu_layout.narrowIntegerBits(kind) orelse return;
        const orig = try self.lookupRaw(result);
        const input = try self.require(result);
        const reg = try self.asU32(input);
        const out = try self.narrowRegister(reg, bits, kind == .i8 or kind == .i16);
        if (orig != .spill) self.freeBoundValue(result, orig);
        try self.bind(result, intValueForKind(kind, out));
    }

    fn narrowRegister(self: *Emitter, input: sass.Reg, bits: u5, signed: bool) abi.Error!sass.Reg {
        const out = try self.alloc1();
        if (signed) {
            const shift: u32 = 32 - @as(u32, bits);
            const tmp = try self.alloc1();
            defer self.regs.free1(tmp);
            try self.push(.{ .shf_imm = .{ .dst = tmp, .ra = input, .shift = shift, .rc = sass.rz, .mode = .l_u32 } });
            try self.push(.{ .shf_imm = .{ .dst = out, .ra = sass.rz, .shift = shift, .rc = tmp, .mode = .r_s32_hi } });
        } else {
            const mask: u32 = (@as(u32, 1) << bits) - 1;
            try self.push(.{ .lop3_imm = .{ .dst = out, .ra = input, .imm = mask, .rc = sass.rz, .lut = 0xc0 } });
        }
        return out;
    }

    const operation_emitters = std.StaticStringMap(OperationHandler).initComptime(.{
        .{ FuncDialect.ReturnOp.operation_name, rawHandler(emitReturn) },
        .{ NvptxDialect.ThreadIdxOp.operation_name, wrappedHandler(NvptxDialect.ThreadIdxOp, emitTid) },
        .{ NvptxDialect.BlockIdxOp.operation_name, wrappedHandler(NvptxDialect.BlockIdxOp, emitCtaid) },
        .{ NvptxDialect.BlockDimOp.operation_name, wrappedHandler(NvptxDialect.BlockDimOp, emitNtid) },
        .{ NvptxDialect.GridDimOp.operation_name, wrappedHandler(NvptxDialect.GridDimOp, emitNctaid) },
        .{ NvptxDialect.LaneIdOp.operation_name, rawHandler(emitLaneId) },
        .{ NvptxDialect.WarpIdOp.operation_name, rawHandler(emitWarpId) },
        .{ NvptxDialect.Barrier0Op.operation_name, rawHandler(emitBarrier0) },
        .{ NvptxDialect.BarrierSyncOp.operation_name, wrappedHandler(NvptxDialect.BarrierSyncOp, emitBarrierSync) },
        .{ NvptxDialect.WarpBarrierAllOp.operation_name, rawHandler(emitWarpBarrierAll) },
        .{ NvptxDialect.SyncWarpOp.operation_name, wrappedHandler(NvptxDialect.SyncWarpOp, emitSyncWarp) },
        .{ NvptxDialect.FenceDeviceOp.operation_name, wrappedHandler(NvptxDialect.FenceDeviceOp, emitFence) },
        .{ NvptxDialect.ActiveMaskOp.operation_name, wrappedHandler(NvptxDialect.ActiveMaskOp, emitActiveMask) },
        .{ NvptxDialect.AllSyncOp.operation_name, wrappedHandler(NvptxDialect.AllSyncOp, emitAllSync) },
        .{ NvptxDialect.AnySyncOp.operation_name, wrappedHandler(NvptxDialect.AnySyncOp, emitAnySync) },
        .{ NvptxDialect.BallotSyncOp.operation_name, wrappedHandler(NvptxDialect.BallotSyncOp, emitBallotSync) },
        .{ NvptxDialect.ShflSyncOp.operation_name, wrappedHandler(NvptxDialect.ShflSyncOp, emitShflSync) },
        .{ NvptxDialect.WarpReduceOp.operation_name, wrappedHandler(NvptxDialect.WarpReduceOp, emitWarpReduce) },
        .{ NvptxDialect.WarpScanOp.operation_name, wrappedHandler(NvptxDialect.WarpScanOp, emitWarpScan) },
        .{ NvptxDialect.LoadGlobalOp.operation_name, wrappedHandler(NvptxDialect.LoadGlobalOp, emitGlobalLoad) },
        .{ NvptxDialect.StoreGlobalOp.operation_name, wrappedHandler(NvptxDialect.StoreGlobalOp, emitGlobalStore) },
        .{ NvptxDialect.LoadSharedOp.operation_name, wrappedHandler(NvptxDialect.LoadSharedOp, emitSharedLoadOp) },
        .{ NvptxDialect.StoreSharedOp.operation_name, wrappedHandler(NvptxDialect.StoreSharedOp, emitSharedStoreOp) },
        .{ NvptxDialect.AtomicGlobalOp.operation_name, wrappedHandler(NvptxDialect.AtomicGlobalOp, emitAtomicGlobal) },
        .{ NvptxDialect.AtomicSharedOp.operation_name, wrappedHandler(NvptxDialect.AtomicSharedOp, emitAtomicShared) },
        .{ NvptxDialect.AtomicCasGlobalOp.operation_name, wrappedHandler(NvptxDialect.AtomicCasGlobalOp, emitAtomicCasGlobal) },
        .{ NvptxDialect.AtomicCasSharedOp.operation_name, wrappedHandler(NvptxDialect.AtomicCasSharedOp, emitAtomicCasShared) },
        .{ NvptxDialect.CpAsyncSharedOp.operation_name, wrappedHandler(NvptxDialect.CpAsyncSharedOp, emitCpAsyncShared) },
        .{ NvptxDialect.CpAsyncCommitOp.operation_name, wrappedHandler(NvptxDialect.CpAsyncCommitOp, emitCpAsyncCommit) },
        .{ NvptxDialect.CpAsyncWaitOp.operation_name, wrappedHandler(NvptxDialect.CpAsyncWaitOp, emitCpAsyncWait) },
        .{ NvptxDialect.MmaSyncOp.operation_name, wrappedHandler(NvptxDialect.MmaSyncOp, emitMmaSync) },
        .{ NvptxDialect.ClockOp.operation_name, rawHandler(emitClock) },
        .{ NvptxDialect.GlobalTimerOp.operation_name, rawHandler(emitGlobalTimer) },
        .{ MemrefDialect.AllocOp.operation_name, wrappedHandler(MemrefDialect.AllocOp, emitAlloc) },
        .{ MemrefDialect.AllocaOp.operation_name, wrappedHandler(MemrefDialect.AllocaOp, emitAlloca) },
        .{ NvptxDialect.LoadLocalOp.operation_name, wrappedHandler(NvptxDialect.LoadLocalOp, emitLocalLoadOp) },
        .{ NvptxDialect.StoreLocalOp.operation_name, wrappedHandler(NvptxDialect.StoreLocalOp, emitLocalStoreOp) },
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
        .{ ArithDialect.PopCountOp.operation_name, rawHandler(emitPopCount) },
        .{ ArithDialect.ShlOp.operation_name, rawHandler(emitShl) },
        .{ ArithDialect.ShrOp.operation_name, rawHandler(emitShr) },
        .{ ArithDialect.UshrOp.operation_name, rawHandler(emitUshr) },
        .{ ArithDialect.CmpOp.operation_name, wrappedHandler(ArithDialect.CmpOp, emitCompare) },
        .{ ArithDialect.SelectOp.operation_name, rawHandler(emitSelect) },
        .{ ArithDialect.CastOp.operation_name, wrappedHandler(ArithDialect.CastOp, emitCast) },
        .{ ArithDialect.BitcastOp.operation_name, rawHandler(emitBitcast) },
        .{ ArithDialect.FmaOp.operation_name, rawHandler(emitFma) },
        .{ ArithDialect.SqrtOp.operation_name, rawHandler(emitSqrt) },
        .{ ArithDialect.Exp2Op.operation_name, rawHandler(emitExp2) },
        .{ ArithDialect.Log2Op.operation_name, rawHandler(emitLog2) },
        .{ ArithDialect.SinOp.operation_name, rawHandler(emitSin) },
        .{ ArithDialect.CosOp.operation_name, rawHandler(emitCos) },
        .{ ArithDialect.TanhOp.operation_name, rawHandler(emitTanh) },
        .{ ArithDialect.ExpOp.operation_name, rawHandler(emitExp) },
        .{ ArithDialect.LogOp.operation_name, rawHandler(emitLog) },
        .{ ArithDialect.FloorOp.operation_name, rawHandler(emitFloor) },
        .{ ArithDialect.TruncOp.operation_name, rawHandler(emitTrunc) },
        .{ ArithDialect.RoundOp.operation_name, rawHandler(emitRound) },
        .{ ArithDialect.Tf32RoundOp.operation_name, rawHandler(emitTf32Round) },
        .{ ArithDialect.ExtractOp.operation_name, rawHandler(emitVecExtract) },
        .{ ArithDialect.SplatOp.operation_name, rawHandler(emitVecSplat) },
        .{ ArithDialect.InsertOp.operation_name, rawHandler(emitVecInsert) },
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

    fn emitReturn(self: *Emitter, _: *ir.Operation) abi.Error!void {
        try self.push(.{ .exit = .{} });
    }

    fn emitClock(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .u64, .i64 => {
                const out = try self.alloc2();
                try self.push(.{ .cs2r = .{ .dst = out, .sr = .clock_lo, .is_64 = true } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .cs2r = .{ .dst = out, .sr = .clock_lo, .is_64 = false } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitGlobalTimer(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .u64, .i64 => {
                const out = try self.alloc2();
                try self.push(.{ .cs2r = .{ .dst = out, .sr = .globaltimer_lo, .is_64 = true } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .cs2r = .{ .dst = out, .sr = .globaltimer_lo, .is_64 = false } });
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn bindBuiltinU32(self: *Emitter, result: *ir.Value, reg32: sass.Reg) abi.Error!void {
        const kind = try scalarKind(self, result.type, "nvptx.builtin");
        if (kind == .u64 or kind == .i64) {
            const pair = try self.alloc2();
            try self.push(.{ .mov_reg = .{ .dst = pair, .src = reg32 } });
            try self.push(.{ .mov_reg = .{ .dst = pair + 1, .src = sass.rz } });
            self.regs.free1(reg32);
            try self.bind(result, if (kind == .i64) .{ .i64 = pair } else .{ .u64 = pair });
        } else {
            try self.bind(result, .{ .u32 = reg32 });
        }
    }

    fn emitTid(self: *Emitter, op: NvptxDialect.ThreadIdxOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const sr: sass.SpecialReg = switch (dim) {
            .x => .tid_x,
            .y => .tid_y,
            .z => .tid_z,
        };
        const out = try self.alloc1();
        try self.push(.{ .s2r = .{ .dst = out, .sr = sr } });
        try self.bindBuiltinU32(op.getResult(), out);
    }

    fn emitCtaid(self: *Emitter, op: NvptxDialect.BlockIdxOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const sr: sass.SpecialReg = switch (dim) {
            .x => .ctaid_x,
            .y => .ctaid_y,
            .z => .ctaid_z,
        };
        const out = try self.alloc1();
        try self.push(.{ .s2r = .{ .dst = out, .sr = sr } });
        try self.bindBuiltinU32(op.getResult(), out);
    }

    fn emitNtid(self: *Emitter, op: NvptxDialect.BlockDimOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const offset: u16 = self.arch.blockDimCbankBase() + switch (dim) {
            .x => @as(u16, 0),
            .y => @as(u16, 4),
            .z => @as(u16, 8),
        };
        const out = try self.alloc1();
        try self.emitLoadCbank32(out, offset);
        try self.bindBuiltinU32(op.getResult(), out);
    }

    fn emitNctaid(self: *Emitter, op: NvptxDialect.GridDimOp) abi.Error!void {
        const dim = op.getDimension() orelse return error.InvalidArtifact;
        const offset: u16 = self.arch.gridDimCbankBase() + switch (dim) {
            .x => @as(u16, 0),
            .y => @as(u16, 4),
            .z => @as(u16, 8),
        };
        const out = try self.alloc1();
        try self.emitLoadCbank32(out, offset);
        try self.bindBuiltinU32(op.getResult(), out);
    }

    fn emitLaneId(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const out = try self.alloc1();
        try self.push(.{ .s2r = .{ .dst = out, .sr = .laneid } });
        try self.bindBuiltinU32(op.getResult(0) orelse return error.InvalidArtifact, out);
    }

    fn emitWarpId(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const tz = try self.alloc1();
        defer self.regs.free1(tz);
        const ty = try self.alloc1();
        defer self.regs.free1(ty);
        const tx = try self.alloc1();
        defer self.regs.free1(tx);
        const acc = try self.alloc1();
        defer self.regs.free1(acc);
        const out = try self.alloc1();
        try self.push(.{ .s2r = .{ .dst = tz, .sr = .tid_z } });
        try self.push(.{ .s2r = .{ .dst = ty, .sr = .tid_y } });
        try self.push(.{ .s2r = .{ .dst = tx, .sr = .tid_x } });
        const bdim_base = self.arch.blockDimCbankBase();
        if (self.arch.supportsCbankAlu()) {
            try self.push(.{ .imad_cbank = .{ .dst = acc, .ra = tz, .cbank = .{ .offset = bdim_base + 4 }, .rc = ty } });
            try self.push(.{ .imad_cbank = .{ .dst = acc, .ra = acc, .cbank = .{ .offset = bdim_base }, .rc = tx } });
        } else {
            const dim_tmp = try self.alloc1();
            defer self.regs.free1(dim_tmp);
            try self.emitLoadCbank32(dim_tmp, bdim_base + 4);
            try self.push(.{ .imad_reg = .{ .dst = acc, .ra = tz, .rb = dim_tmp, .rc = ty } });
            try self.emitLoadCbank32(dim_tmp, bdim_base);
            try self.push(.{ .imad_reg = .{ .dst = acc, .ra = acc, .rb = dim_tmp, .rc = tx } });
        }
        try self.push(.{ .shf_imm = .{ .dst = out, .ra = sass.rz, .shift = 5, .rc = acc, .mode = .r_u32_hi } });
        try self.bindBuiltinU32(op.getResult(0) orelse return error.InvalidArtifact, out);
    }

    fn emitBarrier0(self: *Emitter, _: *ir.Operation) abi.Error!void {
        try self.push(.{ .bar_sync = .{ .barrier_id = 0 } });
    }

    fn emitBarrierSync(self: *Emitter, op: NvptxDialect.BarrierSyncOp) abi.Error!void {
        const val = constantIntValue(op.op.operands.items[0].value) orelse {
            return self.refuseOp(op.op.name.name, "dynamic_barrier_id");
        };
        if (val < 0 or val > 15) return self.refuseOp(op.op.name.name, "barrier_id_out_of_range");
        try self.push(.{ .bar_sync = .{ .barrier_id = @intCast(val) } });
    }

    fn emitWarpBarrierAll(self: *Emitter, _: *ir.Operation) abi.Error!void {
        try self.push(.{ .warpsync_imm = .{ .mask = 0xffff_ffff } });
    }

    fn emitSyncWarp(self: *Emitter, op: NvptxDialect.SyncWarpOp) abi.Error!void {
        if (constantIntValue(op.getMask())) |v| {
            try self.push(.{ .warpsync_imm = .{ .mask = @truncate(@as(u64, @bitCast(v))) } });
            return;
        }
        const mask = try self.asU32(try self.require(op.getMask()));
        try self.push(.{ .warpsync_reg = .{ .mask = mask } });
    }

    fn emitFence(self: *Emitter, op: NvptxDialect.FenceDeviceOp) abi.Error!void {
        const scope: sass.MembarScope = if (op.getScope()) |s| switch (s) {
            .block => .sc_cta,
            .system => .sc_sys,
            else => .sc_gpu,
        } else .sc_gpu;
        try self.push(.{ .membar = .{ .scope = scope } });
        if (scope != .sc_cta) {
            try self.push(.{ .errbar = .{} });
            try self.push(.{ .cctl_ivall = .{} });
        }
    }

    fn emitActiveMask(self: *Emitter, op: NvptxDialect.ActiveMaskOp) abi.Error!void {
        const out = try self.alloc1();
        try self.push(.{ .vote = .{ .mode = .any, .dst = out, .pred_dst = sass.pt, .pred_src = sass.PredArg.true_pred } });
        try self.bind(op.getResult(), .{ .u32 = out });
    }

    fn emitPredToBoolReg(self: *Emitter, pred: sass.Pred, dst: sass.Reg) abi.Error!void {
        try self.push(.{ .sel_imm = .{ .dst = dst, .ra = sass.rz, .imm = 1, .pred = sass.PredArg.not(pred) } });
    }

    fn emitBoolRegToPred(self: *Emitter, reg: sass.Reg, pred: sass.Pred) abi.Error!void {
        try self.push(.{ .isetp_reg = .{ .pd0 = pred, .ra = reg, .rb = sass.rz, .cmp = .ne, .signed = false } });
    }

    fn emitAllSync(self: *Emitter, op: NvptxDialect.AllSyncOp) abi.Error!void {
        try self.emitWarpSyncOperand(op.getMask());
        const pred_reg = try self.asBool(try self.require(op.getPredicate()));
        try self.emitBoolRegToPred(pred_reg, 0);
        try self.push(.{ .vote = .{ .mode = .all, .dst = sass.rz, .pred_dst = 1, .pred_src = sass.PredArg.of(0) } });
        const out = try self.alloc1();
        try self.emitPredToBoolReg(1, out);
        try self.bind(op.getResult(), .{ .bool_reg = out });
    }

    fn emitAnySync(self: *Emitter, op: NvptxDialect.AnySyncOp) abi.Error!void {
        try self.emitWarpSyncOperand(op.getMask());
        const pred_reg = try self.asBool(try self.require(op.getPredicate()));
        try self.emitBoolRegToPred(pred_reg, 0);
        try self.push(.{ .vote = .{ .mode = .any, .dst = sass.rz, .pred_dst = 1, .pred_src = sass.PredArg.of(0) } });
        const out = try self.alloc1();
        try self.emitPredToBoolReg(1, out);
        try self.bind(op.getResult(), .{ .bool_reg = out });
    }

    fn emitBallotSync(self: *Emitter, op: NvptxDialect.BallotSyncOp) abi.Error!void {
        try self.emitWarpSyncOperand(op.getMask());
        const pred_reg = try self.asBool(try self.require(op.getPredicate()));
        try self.emitBoolRegToPred(pred_reg, 0);
        const out = try self.alloc1();
        try self.push(.{ .vote = .{ .mode = .any, .dst = out, .pred_dst = sass.pt, .pred_src = sass.PredArg.of(0) } });
        try self.bind(op.getResult(), .{ .u32 = out });
    }

    fn emitWarpSyncOperand(self: *Emitter, mask_val: *ir.Value) abi.Error!void {
        if (constantIntValue(mask_val)) |v| {
            try self.push(.{ .warpsync_imm = .{ .mask = @truncate(@as(u64, @bitCast(v))) } });
            return;
        }
        const mask = try self.asU32(try self.require(mask_val));
        try self.push(.{ .warpsync_reg = .{ .mask = mask } });
    }

    fn sassShflMode(mode: gpu.ShuffleMode) sass.ShflMode {
        return switch (mode) {
            .sync => .idx,
            .up => .up,
            .down => .down,
            .xor => .bfly,
        };
    }

    fn emitShflSync(self: *Emitter, op: NvptxDialect.ShflSyncOp) abi.Error!void {
        try self.emitWarpSyncOperand(op.getMask());
        const result = op.getResult();
        const lane_reg = try self.asU32(try self.require(op.getLaneOrDelta()));
        const shfl_mode = op.getMode() orelse return error.InvalidArtifact;
        const mode = sassShflMode(shfl_mode);
        const clamp: u13 = if (shfl_mode == .up) 0 else 31;
        const src = try self.require(op.getSrc());
        const kind = try scalarKind(self, result.type, op.op.name.name);
        switch (kind) {
            .i8, .i16, .i32, .u8, .u16, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .shfl_reg_imm = .{ .mode = mode, .pred_dst = sass.pt, .dst = out, .src = try self.asU32(src), .lane = lane_reg, .clamp = clamp } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .shfl_reg_imm = .{ .mode = mode, .pred_dst = sass.pt, .dst = out, .src = try self.asF32(src), .lane = lane_reg, .clamp = clamp } });
                try self.bind(result, .{ .f32 = out });
            },
            .i64, .u64 => {
                const s = try self.asU64(src);
                const out = try self.alloc2();
                try self.push(.{ .shfl_reg_imm = .{ .mode = mode, .pred_dst = sass.pt, .dst = out, .src = s, .lane = lane_reg, .clamp = clamp } });
                try self.push(.{ .shfl_reg_imm = .{ .mode = mode, .pred_dst = sass.pt, .dst = out + 1, .src = s + 1, .lane = lane_reg, .clamp = clamp } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f64 => {
                const s = try self.asF64(src);
                const out = try self.alloc2();
                try self.push(.{ .shfl_reg_imm = .{ .mode = mode, .pred_dst = sass.pt, .dst = out, .src = s, .lane = lane_reg, .clamp = clamp } });
                try self.push(.{ .shfl_reg_imm = .{ .mode = mode, .pred_dst = sass.pt, .dst = out + 1, .src = s + 1, .lane = lane_reg, .clamp = clamp } });
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn requireFullWarpMask(self: *Emitter, op_name: []const u8, mask: *ir.Value) abi.Error!void {
        const v = constantIntValue(mask) orelse return self.refuseOp(op_name, "dynamic_warp_mask");
        if (v != -1) return self.refuseOp(op_name, "partial_warp_mask");
    }

    fn emitWarpReduce(self: *Emitter, op: NvptxDialect.WarpReduceOp) abi.Error!void {
        try self.requireFullWarpMask(op.op.name.name, op.getMask());
        try self.push(.{ .warpsync_imm = .{ .mask = 0xffff_ffff } });
        const result = op.getResult();
        const value = try self.require(op.getValue());
        const op_kind = op.getOpKind() orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.op.name.name);
        switch (kind) {
            .i8, .i16, .i32, .u8, .u16, .u32 => {
                const acc = try self.alloc1();
                try self.push(.{ .mov_reg = .{ .dst = acc, .src = try self.asU32(value) } });
                const other = try self.alloc1();
                defer self.regs.free1(other);
                const signed = dialects.arith.scalarKindIsSignedInteger(kind);
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .bfly, .pred_dst = sass.pt, .dst = other, .src = acc, .lane = @intCast(delta), .clamp = 31 } });
                    try self.emitWarpIntCombine32(sass.Guard.always, acc, other, op_kind, signed);
                }
                try self.bind(result, intValueForKind(kind, acc));
            },
            .f32 => {
                const acc = try self.alloc1();
                try self.push(.{ .mov_reg = .{ .dst = acc, .src = try self.asF32(value) } });
                const other = try self.alloc1();
                defer self.regs.free1(other);
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .bfly, .pred_dst = sass.pt, .dst = other, .src = acc, .lane = @intCast(delta), .clamp = 31 } });
                    try self.emitWarpF32Combine(sass.Guard.always, acc, other, op_kind);
                }
                try self.bind(result, .{ .f32 = acc });
            },
            .i64, .u64 => {
                const acc = try self.alloc2();
                const s = try self.asU64(value);
                try self.push(.{ .mov_reg = .{ .dst = acc, .src = s } });
                try self.push(.{ .mov_reg = .{ .dst = acc + 1, .src = s + 1 } });
                const other = try self.alloc2();
                defer self.regs.free2(other);
                const signed = kind == .i64;
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .bfly, .pred_dst = sass.pt, .dst = other, .src = acc, .lane = @intCast(delta), .clamp = 31 } });
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .bfly, .pred_dst = sass.pt, .dst = other + 1, .src = acc + 1, .lane = @intCast(delta), .clamp = 31 } });
                    try self.emitWarpIntCombine64(null, acc, other, op_kind, signed);
                }
                try self.bind(result, if (signed) .{ .i64 = acc } else .{ .u64 = acc });
            },
            .f64 => {
                const acc = try self.alloc2();
                const s = try self.asF64(value);
                try self.push(.{ .mov_reg = .{ .dst = acc, .src = s } });
                try self.push(.{ .mov_reg = .{ .dst = acc + 1, .src = s + 1 } });
                const other = try self.alloc2();
                defer self.regs.free2(other);
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .bfly, .pred_dst = sass.pt, .dst = other, .src = acc, .lane = @intCast(delta), .clamp = 31 } });
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .bfly, .pred_dst = sass.pt, .dst = other + 1, .src = acc + 1, .lane = @intCast(delta), .clamp = 31 } });
                    try self.emitWarpF64Combine(null, acc, other, op_kind);
                }
                if (op_kind == .min or op_kind == .max) try self.emitF64CanonicalNan(acc);
                try self.bind(result, .{ .f64 = acc });
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitWarpScan(self: *Emitter, op: NvptxDialect.WarpScanOp) abi.Error!void {
        try self.requireFullWarpMask(op.op.name.name, op.getMask());
        try self.push(.{ .warpsync_imm = .{ .mask = 0xffff_ffff } });
        const result = op.getResult();
        const value = try self.require(op.getValue());
        const op_kind = op.getOpKind() orelse return error.InvalidArtifact;
        const inclusive = op.isInclusive();
        const kind = try scalarKind(self, result.type, op.op.name.name);
        switch (kind) {
            .i8, .i16, .i32, .u8, .u16, .u32 => {
                const acc = try self.alloc1();
                try self.push(.{ .mov_reg = .{ .dst = acc, .src = try self.asU32(value) } });
                const other = try self.alloc1();
                defer self.regs.free1(other);
                const signed = dialects.arith.scalarKindIsSignedInteger(kind);
                inline for (subgroup.warp_scan_offsets) |offset| {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = 0, .dst = other, .src = acc, .lane = @intCast(offset), .clamp = 0 } });
                    try self.emitWarpIntCombine32(sass.Guard.ifTrue(0), acc, other, op_kind, signed);
                }
                if (!inclusive) {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = 0, .dst = other, .src = acc, .lane = 1, .clamp = 0 } });
                    const ident = intIdentity32(op_kind, signed);
                    try self.push(.{ .mov_imm = .{ .dst = acc, .imm = ident } });
                    try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(0), .dst = acc, .src = other } });
                }
                try self.bind(result, intValueForKind(kind, acc));
            },
            .f32 => {
                const acc = try self.alloc1();
                try self.push(.{ .mov_reg = .{ .dst = acc, .src = try self.asF32(value) } });
                const other = try self.alloc1();
                defer self.regs.free1(other);
                inline for (subgroup.warp_scan_offsets) |offset| {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = 0, .dst = other, .src = acc, .lane = @intCast(offset), .clamp = 0 } });
                    try self.emitWarpF32Combine(sass.Guard.ifTrue(0), acc, other, op_kind);
                }
                if (!inclusive) {
                    const ident = subgroup.floatIdentityBits(op_kind, .f32) orelse return self.refuseOp(op.op.name.name, "warp_scan_f32_op");
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = 0, .dst = other, .src = acc, .lane = 1, .clamp = 0 } });
                    try self.push(.{ .mov_imm = .{ .dst = acc, .imm = @truncate(ident) } });
                    try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(0), .dst = acc, .src = other } });
                }
                try self.bind(result, .{ .f32 = acc });
            },
            .i64, .u64 => {
                const acc = try self.alloc2();
                const s = try self.asU64(value);
                try self.push(.{ .mov_reg = .{ .dst = acc, .src = s } });
                try self.push(.{ .mov_reg = .{ .dst = acc + 1, .src = s + 1 } });
                const other = try self.alloc2();
                defer self.regs.free2(other);
                const signed = kind == .i64;
                inline for (subgroup.warp_scan_offsets) |offset| {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = 2, .dst = other, .src = acc, .lane = @intCast(offset), .clamp = 0 } });
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = sass.pt, .dst = other + 1, .src = acc + 1, .lane = @intCast(offset), .clamp = 0 } });
                    try self.emitWarpIntCombine64(2, acc, other, op_kind, signed);
                }
                if (!inclusive) {
                    const ident = intIdentity64(op_kind, signed);
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = 2, .dst = other, .src = acc, .lane = 1, .clamp = 0 } });
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = sass.pt, .dst = other + 1, .src = acc + 1, .lane = 1, .clamp = 0 } });
                    try self.emitMovImm64(acc, ident);
                    try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(2), .dst = acc, .src = other } });
                    try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(2), .dst = acc + 1, .src = other + 1 } });
                }
                try self.bind(result, if (signed) .{ .i64 = acc } else .{ .u64 = acc });
            },
            .f64 => {
                const acc = try self.alloc2();
                const s = try self.asF64(value);
                try self.push(.{ .mov_reg = .{ .dst = acc, .src = s } });
                try self.push(.{ .mov_reg = .{ .dst = acc + 1, .src = s + 1 } });
                const other = try self.alloc2();
                defer self.regs.free2(other);
                inline for (subgroup.warp_scan_offsets) |offset| {
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = 2, .dst = other, .src = acc, .lane = @intCast(offset), .clamp = 0 } });
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = sass.pt, .dst = other + 1, .src = acc + 1, .lane = @intCast(offset), .clamp = 0 } });
                    try self.emitWarpF64Combine(2, acc, other, op_kind);
                }
                if (!inclusive) {
                    const ident = subgroup.floatIdentityBits(op_kind, .f64) orelse return self.refuseOp(op.op.name.name, "warp_scan_f64_op");
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = 2, .dst = other, .src = acc, .lane = 1, .clamp = 0 } });
                    try self.push(.{ .shfl_imm_imm = .{ .mode = .up, .pred_dst = sass.pt, .dst = other + 1, .src = acc + 1, .lane = 1, .clamp = 0 } });
                    try self.emitMovImm64(acc, ident);
                    try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(2), .dst = acc, .src = other } });
                    try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(2), .dst = acc + 1, .src = other + 1 } });
                }
                try self.bind(result, .{ .f64 = acc });
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitWarpIntCombine32(self: *Emitter, guard: sass.Guard, acc: sass.Reg, other: sass.Reg, op_kind: gpu.WarpOpKind, signed: bool) abi.Error!void {
        switch (op_kind) {
            .add => try self.push(.{ .iadd3_reg = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other } }),
            .min => try self.push(.{ .imnmx = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other, .signed = signed, .is_max = false } }),
            .max => try self.push(.{ .imnmx = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other, .signed = signed, .is_max = true } }),
            .and_ => try self.push(.{ .lop3_reg = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other, .lut = 0xc0 } }),
            .or_ => try self.push(.{ .lop3_reg = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other, .lut = 0xfc } }),
            .xor => try self.push(.{ .lop3_reg = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other, .lut = 0x3c } }),
        }
    }

    fn emitWarpF32Combine(self: *Emitter, guard: sass.Guard, acc: sass.Reg, other: sass.Reg, op_kind: gpu.WarpOpKind) abi.Error!void {
        switch (op_kind) {
            .add => try self.push(.{ .fadd_reg = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other } }),
            .min => try self.push(.{ .fmnmx = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other, .is_max = false } }),
            .max => try self.push(.{ .fmnmx = .{ .guard = guard, .dst = acc, .ra = acc, .rb = other, .is_max = true } }),
            .and_, .or_, .xor => return self.refuseOp("nvptx.warp", "bitwise_float_warp_op"),
        }
    }

    fn emitWarpIntCombine64(self: *Emitter, pred: ?sass.Pred, acc: sass.Reg, other: sass.Reg, op_kind: gpu.WarpOpKind, signed: bool) abi.Error!void {
        const tmp = try self.alloc2();
        defer self.regs.free2(tmp);
        switch (op_kind) {
            .add => try self.emitAdd64(tmp, acc, other),
            .min => try self.emitMinMax64(tmp, acc, other, signed, false),
            .max => try self.emitMinMax64(tmp, acc, other, signed, true),
            .and_ => {
                try self.push(.{ .lop3_reg = .{ .dst = tmp, .ra = acc, .rb = other, .lut = 0xc0 } });
                try self.push(.{ .lop3_reg = .{ .dst = tmp + 1, .ra = acc + 1, .rb = other + 1, .lut = 0xc0 } });
            },
            .or_ => {
                try self.push(.{ .lop3_reg = .{ .dst = tmp, .ra = acc, .rb = other, .lut = 0xfc } });
                try self.push(.{ .lop3_reg = .{ .dst = tmp + 1, .ra = acc + 1, .rb = other + 1, .lut = 0xfc } });
            },
            .xor => {
                try self.push(.{ .lop3_reg = .{ .dst = tmp, .ra = acc, .rb = other, .lut = 0x3c } });
                try self.push(.{ .lop3_reg = .{ .dst = tmp + 1, .ra = acc + 1, .rb = other + 1, .lut = 0x3c } });
            },
        }
        const guard = if (pred) |p| sass.Guard.ifTrue(p) else sass.Guard.always;
        try self.push(.{ .mov_reg = .{ .guard = guard, .dst = acc, .src = tmp } });
        try self.push(.{ .mov_reg = .{ .guard = guard, .dst = acc + 1, .src = tmp + 1 } });
    }

    fn emitWarpF64Combine(self: *Emitter, pred: ?sass.Pred, acc: sass.Reg, other: sass.Reg, op_kind: gpu.WarpOpKind) abi.Error!void {
        const tmp = try self.alloc2();
        defer self.regs.free2(tmp);
        switch (op_kind) {
            .add => try self.push(.{ .dadd = .{ .dst = tmp, .ra = acc, .rb = other } }),
            .min => try self.emitF64MinMax(tmp, acc, other, false),
            .max => try self.emitF64MinMax(tmp, acc, other, true),
            .and_, .or_, .xor => return self.refuseOp("nvptx.warp", "bitwise_f64_warp_op"),
        }
        const guard = if (pred) |p| sass.Guard.ifTrue(p) else sass.Guard.always;
        try self.push(.{ .mov_reg = .{ .guard = guard, .dst = acc, .src = tmp } });
        try self.push(.{ .mov_reg = .{ .guard = guard, .dst = acc + 1, .src = tmp + 1 } });
    }

    fn emitF64MinMax(self: *Emitter, dst: sass.Reg, a: sass.Reg, b: sass.Reg, is_max: bool) abi.Error!void {
        try self.push(.{ .dsetp = .{ .pd0 = 0, .pd1 = 1, .ra = a, .rb = b, .cmp = if (is_max) .max else .min } });
        try self.push(.{ .sel_reg = .{ .dst = dst, .ra = a, .rb = b, .pred = sass.PredArg.of(0) } });
        try self.push(.{ .sel_reg = .{ .dst = dst + 1, .ra = a + 1, .rb = b + 1, .pred = sass.PredArg.of(0) } });
    }

    fn emitF64CanonicalNan(self: *Emitter, reg: sass.Reg) abi.Error!void {
        try self.push(.{ .dsetp = .{ .pd0 = 0, .ra = reg, .rb = reg, .cmp = .nan } });
        const bits = dialects.arith.canonicalNanBits(.f64);
        try self.push(.{ .mov_imm = .{ .guard = sass.Guard.ifTrue(0), .dst = reg, .imm = @truncate(bits) } });
        try self.push(.{ .mov_imm = .{ .guard = sass.Guard.ifTrue(0), .dst = reg + 1, .imm = @truncate(bits >> 32) } });
    }

    fn emitAlloc(self: *Emitter, op: MemrefDialect.AllocOp) abi.Error!void {
        const result = op.getResult();
        const info = memrefInfo(result.type) orelse return error.InvalidArtifact;
        if (info.addr_space != .shared) return self.refuseSpace(op.op.name.name, "non_shared_alloc");
        const size = info.size orelse return error.InvalidArtifact;
        const bytes64 = std.math.mul(u64, size, elementByteSize(info.element)) catch return error.InvalidArtifact;
        const bytes = std.math.cast(u32, bytes64) orelse return error.InvalidArtifact;
        if (bytes == 0) return error.InvalidArtifact;
        var alignment = std.math.cast(u32, info.alignment orelse elementByteSize(info.element)) orelse return error.InvalidArtifact;
        if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
        if (info.element == .f32) alignment = @max(alignment, 16);

        const id = self.next_shared_id;
        self.next_shared_id += 1;

        if (op.getDynamicSize() != null) {
            const dyn_off = try dynamicSharedByteOffset(op.op);
            if (dyn_off % alignment != 0) return error.InvalidArtifact;
            const extent = std.math.add(u32, dyn_off, bytes) catch return error.InvalidArtifact;
            self.dynamic_shared_bytes = @max(self.dynamic_shared_bytes, extent);
            self.dynamic_shared_align = @max(self.dynamic_shared_align, alignment);
            const final_off = std.math.add(u32, self.dynamic_shared_base, dyn_off) catch return error.InvalidArtifact;
            self.shared_allocs.put(self.allocator, id, .{
                .extent = std.math.cast(u32, size) orelse return error.InvalidArtifact,
                .byte_offset = final_off,
                .is_dynamic = true,
            }) catch return error.OutOfMemory;
        } else {
            self.static_shared_align = @max(self.static_shared_align, alignment);
            const base = try alignForwardU32(self.static_shared_bytes, alignment);
            self.static_shared_bytes = std.math.add(u32, base, bytes) catch return error.InvalidArtifact;
            self.shared_allocs.put(self.allocator, id, .{
                .extent = std.math.cast(u32, size) orelse return error.InvalidArtifact,
                .byte_offset = base,
                .is_dynamic = false,
            }) catch return error.OutOfMemory;
        }
        try self.bind(result, .{ .shared = id });
    }

    fn emitAlloca(self: *Emitter, op: MemrefDialect.AllocaOp) abi.Error!void {
        if (op.getDynamicSize() != null) return self.refuseOp(op.op.name.name, "dynamic_local_alloca");
        const result = op.getResult();
        const info = memrefInfo(result.type) orelse return error.InvalidArtifact;
        if (info.addr_space != .local) return self.refuseSpace(op.op.name.name, "non_local_alloca");
        const size = info.size orelse return error.InvalidArtifact;
        const bytes64 = std.math.mul(u64, size, elementByteSize(info.element)) catch return error.InvalidArtifact;
        const bytes = std.math.cast(u32, bytes64) orelse return self.refuseSpace(op.op.name.name, "local_frame_exceeded");
        var alignment = std.math.cast(u32, info.alignment orelse elementByteSize(info.element)) orelse return error.InvalidArtifact;
        if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
        if (info.element == .f32) alignment = @max(alignment, 16);

        const base = try self.allocFrameSlot(@max(bytes, 1), alignment);
        if (size == 1) {
            switch (elementByteSize(info.element)) {
                1 => try self.push(.{ .stl = .{ .addr = 1, .offset = @intCast(base), .src = sass.rz, .width = .u8 } }),
                2 => try self.push(.{ .stl = .{ .addr = 1, .offset = @intCast(base), .src = sass.rz, .width = .u16 } }),
                4 => try self.push(.{ .stl = .{ .addr = 1, .offset = @intCast(base), .src = sass.rz, .width = .b32 } }),
                8 => {
                    try self.push(.{ .stl = .{ .addr = 1, .offset = @intCast(base), .src = sass.rz, .width = .b32 } });
                    try self.push(.{ .stl = .{ .addr = 1, .offset = @intCast(base + 4), .src = sass.rz, .width = .b32 } });
                },
                else => return error.InvalidArtifact,
            }
        }

        const id = self.next_local_id;
        self.next_local_id += 1;
        self.local_allocs.put(self.allocator, id, .{
            .extent = std.math.cast(u32, size) orelse return error.InvalidArtifact,
            .byte_offset = base,
            .element = info.element,
        }) catch return error.OutOfMemory;
        try self.bind(result, .{ .local = id });
    }

    fn emitLocalAddr(self: *Emitter, local_id: u32, index_val: *ir.Value, element: ScalarKind, count: u32) abi.Error!LocalAddress {
        const alloc = self.local_allocs.get(local_id) orelse return error.InvalidArtifact;
        const elem_bytes: u32 = elementByteSize(element);
        if (constantIntValue(index_val)) |c| {
            if (alloc.extent < count or c < 0 or @as(u64, @intCast(c)) > alloc.extent - count) {
                try self.push(.{ .trap = .{} });
                return .{ .reg = 1, .offset = 0, .is_temp = false };
            }
            const scaled = std.math.mul(u64, @as(u64, @intCast(c)), elem_bytes) catch return error.InvalidArtifact;
            const total = std.math.add(u64, alloc.byte_offset, scaled) catch return error.InvalidArtifact;
            if (total <= std.math.maxInt(i24)) {
                return .{ .reg = 1, .offset = @intCast(total), .is_temp = false };
            }
        }
        const idx = try self.require(index_val);
        if (alloc.extent < count) {
            try self.push(.{ .trap = .{} });
        } else {
            const bound: u64 = alloc.extent - count;
            switch (idx) {
                .u32, .s32 => |r| {
                    if (bound <= std.math.maxInt(u32)) {
                        const ok_lbl = self.freshLabel();
                        try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = r, .imm = @intCast(bound), .cmp = .gt, .signed = false } });
                        try self.pushBra(sass.Guard.ifFalse(0), ok_lbl);
                        try self.push(.{ .trap = .{} });
                        try self.pushLabel(ok_lbl);
                    }
                },
                .u64, .i64 => |r| {
                    const b_reg = try self.alloc2();
                    defer self.regs.free2(b_reg);
                    const ok_lbl = self.freshLabel();
                    try self.emitMovImm64(b_reg, bound);
                    try self.emitInt64Cmp(0, r, b_reg, .gt, false);
                    try self.pushBra(sass.Guard.ifFalse(0), ok_lbl);
                    try self.push(.{ .trap = .{} });
                    try self.pushLabel(ok_lbl);
                },
                else => return self.refuseType("memref.local", "unsupported_index_kind"),
            }
        }
        const idx32: sass.Reg = switch (idx) {
            .u32, .s32, .u64, .i64 => |r| r,
            else => return error.InvalidArtifact,
        };
        const addr = try self.alloc1();
        try self.push(.{ .imad_imm = .{ .dst = addr, .ra = idx32, .imm = elem_bytes, .rc = 1 } });
        if (alloc.byte_offset <= std.math.maxInt(i24)) {
            return .{ .reg = addr, .offset = @intCast(alloc.byte_offset), .is_temp = true };
        }
        try self.push(.{ .iadd3_imm = .{ .dst = addr, .ra = addr, .imm = alloc.byte_offset, .rc = sass.rz } });
        return .{ .reg = addr, .offset = 0, .is_temp = true };
    }

    fn emitLocalLoadOp(self: *Emitter, op: NvptxDialect.LoadLocalOp) abi.Error!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const local_id = switch (memref) {
            .local => |id| id,
            else => return error.InvalidArtifact,
        };
        if (info.addr_space != .local) return error.InvalidArtifact;

        if (isVec4F32Type(op.getResult().type)) {
            if (info.element != .f32) return self.refuseType(op.op.name.name, "vec4_element");
            const addr = try self.emitLocalAddr(local_id, op.getIndex(), info.element, 4);
            defer if (addr.is_temp) self.regs.free1(addr.reg);
            const base = try self.alloc4();
            try self.push(.{ .ldl = .{ .dst = base, .addr = addr.reg, .offset = addr.offset, .width = .b128 } });
            try self.bind(op.getResult(), .{ .f32x4 = base });
            return;
        }

        const addr = try self.emitLocalAddr(local_id, op.getIndex(), info.element, 1);
        defer if (addr.is_temp) self.regs.free1(addr.reg);
        switch (info.element) {
            .i8 => {
                const out = try self.alloc1();
                try self.push(.{ .ldl = .{ .dst = out, .addr = addr.reg, .offset = addr.offset, .width = .s8 } });
                try self.bind(op.getResult(), .{ .s32 = out });
            },
            .u8 => {
                const out = try self.alloc1();
                try self.push(.{ .ldl = .{ .dst = out, .addr = addr.reg, .offset = addr.offset, .width = .u8 } });
                try self.bind(op.getResult(), .{ .u32 = out });
            },
            .i16 => {
                const out = try self.alloc1();
                try self.push(.{ .ldl = .{ .dst = out, .addr = addr.reg, .offset = addr.offset, .width = .s16 } });
                try self.bind(op.getResult(), .{ .s32 = out });
            },
            .u16 => {
                const out = try self.alloc1();
                try self.push(.{ .ldl = .{ .dst = out, .addr = addr.reg, .offset = addr.offset, .width = .u16 } });
                try self.bind(op.getResult(), .{ .u32 = out });
            },
            .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .ldl = .{ .dst = out, .addr = addr.reg, .offset = addr.offset, .width = .b32 } });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .i64, .u64 => {
                const out = try self.alloc2();
                try self.push(.{ .ldl = .{ .dst = out, .addr = addr.reg, .offset = addr.offset, .width = .b64 } });
                try self.bind(op.getResult(), if (info.element == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .ldl = .{ .dst = out, .addr = addr.reg, .offset = addr.offset, .width = .b32 } });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.push(.{ .ldl = .{ .dst = out, .addr = addr.reg, .offset = addr.offset, .width = .b64 } });
                try self.bind(op.getResult(), .{ .f64 = out });
            },
            .f16 => {
                const bits = try self.alloc1();
                defer self.regs.free1(bits);
                try self.push(.{ .ldl = .{ .dst = bits, .addr = addr.reg, .offset = addr.offset, .width = .u16 } });
                const out = try self.alloc1();
                try self.push(.{ .hadd2_f16_to_f32 = .{ .dst = out, .src = bits } });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .bf16 => {
                const bits = try self.alloc1();
                defer self.regs.free1(bits);
                try self.push(.{ .ldl = .{ .dst = bits, .addr = addr.reg, .offset = addr.offset, .width = .u16 } });
                try self.bind(op.getResult(), .{ .f32 = try self.emitBf16BitsToF32(bits) });
            },
            .bool => {
                const byte = try self.alloc1();
                defer self.regs.free1(byte);
                try self.push(.{ .ldl = .{ .dst = byte, .addr = addr.reg, .offset = addr.offset, .width = .u8 } });
                try self.push(.{ .isetp_reg = .{ .pd0 = 0, .ra = byte, .rb = sass.rz, .cmp = .ne, .signed = false } });
                const out = try self.alloc1();
                try self.emitPredToBoolReg(0, out);
                try self.bind(op.getResult(), .{ .bool_reg = out });
            },
            .index => unreachable,
        }
    }

    fn emitLocalStoreOp(self: *Emitter, op: NvptxDialect.StoreLocalOp) abi.Error!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const local_id = switch (memref) {
            .local => |id| id,
            else => return error.InvalidArtifact,
        };
        if (info.addr_space != .local) return error.InvalidArtifact;
        const val = try self.require(op.getValue());

        if (val == .f32x4) {
            if (info.element != .f32) return self.refuseType(op.op.name.name, "vec4_element");
            const addr = try self.emitLocalAddr(local_id, op.getIndex(), info.element, 4);
            defer if (addr.is_temp) self.regs.free1(addr.reg);
            try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = val.f32x4, .width = .b128 } });
            return;
        }

        const addr = try self.emitLocalAddr(local_id, op.getIndex(), info.element, 1);
        defer if (addr.is_temp) self.regs.free1(addr.reg);
        switch (info.element) {
            .i8, .u8 => try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = try self.asU32(val), .width = .u8 } }),
            .i16, .u16 => try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = try self.asU32(val), .width = .u16 } }),
            .i32, .u32 => try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = try self.asU32(val), .width = .b32 } }),
            .i64, .u64 => try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = try self.asU64(val), .width = .b64 } }),
            .f32 => try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = try self.asF32(val), .width = .b32 } }),
            .f64 => try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = try self.asF64(val), .width = .b64 } }),
            .f16 => {
                const half = try self.alloc1();
                defer self.regs.free1(half);
                try self.push(.{ .f2fp_f32_to_f16 = .{ .dst = half, .src = try self.asF32(val) } });
                try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = half, .width = .u16 } });
            },
            .bf16 => {
                const bits = try self.emitF32ToBf16Bits(try self.asF32(val));
                defer self.regs.free1(bits);
                try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = bits, .width = .u16 } });
            },
            .bool => try self.push(.{ .stl = .{ .addr = addr.reg, .offset = addr.offset, .src = try self.asBool(val), .width = .u8 } }),
            .index => unreachable,
        }
    }

    fn emitCpAsyncShared(self: *Emitter, op: NvptxDialect.CpAsyncSharedOp) abi.Error!void {
        const bytes = op.getBytes() orelse return error.InvalidArtifact;
        const width: sass.LdgstsWidth = switch (bytes) {
            4 => .b32,
            8 => .b64,
            16 => .b128,
            else => return self.refuseOp(op.op.name.name, "unsupported_cp_async_bytes"),
        };
        const bypass = bytes == 16;

        const dst = try self.require(op.getDst());
        const dst_info = memrefInfo(op.getDst().type) orelse return error.InvalidArtifact;
        if (dst_info.addr_space != .shared) return error.InvalidArtifact;
        const shared_id = switch (dst) {
            .shared => |id| id,
            else => return error.InvalidArtifact,
        };
        const elements = std.math.divCeil(u32, bytes, elementByteSize(dst_info.element)) catch return error.InvalidArtifact;
        const dst_addr = try self.emitSharedAddr(shared_id, op.getDstIndex(), dst_info.element, elements);
        defer self.regs.free1(dst_addr);

        const src = try self.require(op.getSrc());
        const src_info = memrefInfo(op.getSrc().type) orelse return error.InvalidArtifact;
        if (!isKernelParameterAddressSpace(src_info.addr_space)) return error.InvalidArtifact;
        const src_ptr = switch (src) {
            .ptr => |r| r,
            else => return error.InvalidArtifact,
        };
        const src_addr = try self.emitPointerAddr(src_ptr, op.getSrcIndex(), src_info.element);
        defer self.regs.free2(src_addr);

        try self.push(.{ .ldgsts = .{
            .dst_addr = dst_addr,
            .src_addr = src_addr,
            .width = width,
            .bypass = bypass,
        } });
    }

    fn emitCpAsyncCommit(self: *Emitter, _: NvptxDialect.CpAsyncCommitOp) abi.Error!void {
        try self.push(.{ .ldgdepbar = .{ .sb = 0 } });
    }

    fn emitCpAsyncWait(self: *Emitter, op: NvptxDialect.CpAsyncWaitOp) abi.Error!void {
        const groups = op.getGroups() orelse return error.InvalidArtifact;
        if (groups > 63) return self.refuseOp(op.op.name.name, "cp_async_wait_groups_out_of_range");
        try self.push(.{ .depbar_le = .{ .sb = 0, .count = @intCast(groups) } });
    }

    fn isContiguousAligned(regs: []const sass.Reg, alignment: u8) bool {
        if (regs.len == 0) return false;
        const base = regs[0];
        if (base % alignment != 0) return false;
        for (regs, 0..) |r, idx| {
            if (r != base + @as(sass.Reg, @intCast(idx))) return false;
        }
        return true;
    }

    fn asMmaWordReg(self: *Emitter, op_name: []const u8, val: Value) abi.Error!sass.Reg {
        return switch (val) {
            .f32, .u32, .s32 => |r| r,
            else => self.refuseType(op_name, "unsupported_mma_operand"),
        };
    }

    fn emitMmaSync(self: *Emitter, op: NvptxDialect.MmaSyncOp) abi.Error!void {
        const shape = op.getShape() orelse return error.InvalidArtifact;
        const precision = op.getPrecision() orelse return error.InvalidArtifact;
        const acc = precision.accCount();
        if (op.op.operands.items.len != 6 + acc or op.op.getNumResults() != acc) {
            return error.InvalidArtifact;
        }

        const Dispatch = union(enum) {
            hmma: sass.HmmaMode,
            qmma: sass.QmmaMode,
        };
        const dispatch: Dispatch = switch (precision) {
            .tf32_f32 => blk: {
                if (shape.m != 16 or shape.n != 8 or shape.k != 8) {
                    return self.refuseOp(op.op.name.name, "unsupported_mma_shape");
                }
                break :blk .{ .hmma = .m16n8k8_f32_tf32 };
            },
            .f16_f32 => blk: {
                if (shape.m != 16 or shape.n != 8 or shape.k != 16) {
                    return self.refuseOp(op.op.name.name, "unsupported_mma_shape");
                }
                break :blk .{ .hmma = .m16n8k16_f32_f16 };
            },
            .bf16_f32 => blk: {
                if (shape.m != 16 or shape.n != 8 or shape.k != 16) {
                    return self.refuseOp(op.op.name.name, "unsupported_mma_shape");
                }
                break :blk .{ .hmma = .m16n8k16_f32_bf16 };
            },
            .f16_f16 => blk: {
                if (shape.m != 16 or shape.n != 8 or shape.k != 16) {
                    return self.refuseOp(op.op.name.name, "unsupported_mma_shape");
                }
                break :blk .{ .hmma = .m16n8k16_f16 };
            },
            .e4m3_f16,
            .e5m2_f16,
            .e4m3_e5m2_f16,
            .e5m2_e4m3_f16,
            .e4m3_f32,
            .e5m2_f32,
            .e4m3_e5m2_f32,
            .e5m2_e4m3_f32,
            => blk: {
                if (shape.m != 16 or shape.n != 8 or shape.k != 32) {
                    return self.refuseOp(op.op.name.name, "unsupported_mma_shape");
                }
                if (!self.arch.supportsQmma16832()) {
                    return self.refuseFeature(op.op.name.name, "qmma_16832");
                }
                const qmode: sass.QmmaMode = switch (precision) {
                    .e4m3_f16 => .m16n8k32_f16_e4m3_e4m3,
                    .e5m2_f16 => .m16n8k32_f16_e5m2_e5m2,
                    .e4m3_e5m2_f16 => .m16n8k32_f16_e4m3_e5m2,
                    .e5m2_e4m3_f16 => .m16n8k32_f16_e5m2_e4m3,
                    .e4m3_f32 => .m16n8k32_f32_e4m3_e4m3,
                    .e5m2_f32 => .m16n8k32_f32_e5m2_e5m2,
                    .e4m3_e5m2_f32 => .m16n8k32_f32_e4m3_e5m2,
                    .e5m2_e4m3_f32 => .m16n8k32_f32_e5m2_e4m3,
                    else => unreachable,
                };
                break :blk .{ .qmma = qmode };
            },
        };

        var a_vals: [4]*const ir.Value = undefined;
        for (0..4) |i| a_vals[i] = op.getOperandValue(i);
        var b_vals: [2]*const ir.Value = undefined;
        for (0..2) |i| b_vals[i] = op.getOperandValue(4 + i);

        var hoisted_ra: ?sass.Reg = null;
        var hoisted_rb: ?sass.Reg = null;
        if (self.active_for_mma) |active| {
            for (active.hoisted_a) |entry| {
                if (std.mem.eql(*const ir.Value, &entry.vals, &a_vals)) {
                    hoisted_ra = entry.packed_base;
                    break;
                }
            }
            for (active.hoisted_b) |entry| {
                if (std.mem.eql(*const ir.Value, &entry.vals, &b_vals)) {
                    hoisted_rb = entry.packed_base;
                    break;
                }
            }
        }

        var temp_a: ?sass.Reg = null;
        defer if (temp_a) |r| self.regs.free4(r);
        const ra: sass.Reg = if (hoisted_ra) |r| r else blk_a: {
            var a_regs: [4]sass.Reg = undefined;
            for (0..4) |i| {
                a_regs[i] = try self.asMmaWordReg(op.op.name.name, try self.require(op.getOperandValue(i)));
            }
            if (isContiguousAligned(&a_regs, 4)) break :blk_a a_regs[0];
            const quad = try self.alloc4();
            temp_a = quad;
            for (a_regs, 0..) |src_reg, i| {
                try self.push(.{ .mov_reg = .{ .dst = quad + @as(sass.Reg, @intCast(i)), .src = src_reg } });
            }
            break :blk_a quad;
        };

        var temp_b: ?sass.Reg = null;
        defer if (temp_b) |r| self.regs.free2(r);
        const rb: sass.Reg = if (hoisted_rb) |r| r else blk_b: {
            var b_regs: [2]sass.Reg = undefined;
            for (0..2) |i| {
                b_regs[i] = try self.asMmaWordReg(op.op.name.name, try self.require(op.getOperandValue(4 + i)));
            }
            if (isContiguousAligned(&b_regs, 2)) break :blk_b b_regs[0];
            const pair = try self.alloc2();
            temp_b = pair;
            try self.push(.{ .mov_reg = .{ .dst = pair, .src = b_regs[0] } });
            try self.push(.{ .mov_reg = .{ .dst = pair + 1, .src = b_regs[1] } });
            break :blk_b pair;
        };

        var c_regs: [4]sass.Reg = undefined;
        for (0..acc) |i| {
            const val = try self.require(op.getOperandValue(6 + i));
            c_regs[i] = if (precision.isF16Acc())
                try self.asU32(val)
            else
                try self.asF32(val);
        }

        var temp_c: ?sass.Reg = null;
        defer if (temp_c) |r| {
            if (acc == 2) self.regs.free2(r) else self.regs.free4(r);
        };
        const rc: sass.Reg = if (isContiguousAligned(c_regs[0..acc], @intCast(acc)))
            c_regs[0]
        else blk: {
            const packed_c = if (acc == 2) try self.alloc2() else try self.alloc4();
            temp_c = packed_c;
            for (c_regs[0..acc], 0..) |src_reg, i| {
                try self.push(.{ .mov_reg = .{ .dst = packed_c + @as(sass.Reg, @intCast(i)), .src = src_reg } });
            }
            break :blk packed_c;
        };

        var reuse_carried = false;
        if (temp_c == null) {
            if (self.active_for_mma) |active| {
                if (self.regs.cf_depth == active.cf_depth and active.carried.len >= acc and active.yielded.len == active.carried.len) {
                    var k: usize = 0;
                    while (k + acc <= active.carried.len) : (k += 1) {
                        var matches = true;
                        for (0..acc) |i| {
                            const c_val = op.getOperandValue(6 + i);
                            const res = op.op.getResult(i) orelse {
                                matches = false;
                                break;
                            };
                            if (c_val != active.carried[k + i] or res != active.yielded[k + i]) {
                                matches = false;
                                break;
                            }
                            if ((self.regs.remaining(c_val) orelse 0) != 1) {
                                matches = false;
                                break;
                            }
                        }
                        if (matches) {
                            reuse_carried = true;
                            break;
                        }
                    }
                }
            }
        }

        const d_base = if (reuse_carried)
            rc
        else if (acc == 2)
            try self.alloc2()
        else
            try self.alloc4();
        switch (dispatch) {
            .hmma => |mode| try self.push(.{ .hmma = .{
                .dst = d_base,
                .ra = ra,
                .rb = rb,
                .rc = rc,
                .mode = mode,
            } }),
            .qmma => |mode| try self.push(.{ .qmma = .{
                .dst = d_base,
                .ra = ra,
                .rb = rb,
                .rc = rc,
                .mode = mode,
            } }),
        }

        for (0..acc) |i| {
            const res = op.op.getResult(i) orelse return error.InvalidArtifact;
            const d_reg = d_base + @as(sass.Reg, @intCast(i));
            const bound_val: Value = if (precision.isF16Acc()) blk_v: {
                const kind = try scalarKind(self, res.type, op.op.name.name);
                if (kind != .u32 and kind != .i32) return self.refuseType(op.op.name.name, @tagName(kind));
                break :blk_v intValueForKind(kind, d_reg);
            } else .{ .f32 = d_reg };
            if (reuse_carried) {
                try self.bindPinned(res, bound_val);
            } else {
                try self.bind(res, bound_val);
            }
        }
    }

    fn emitPointerAddr(self: *Emitter, ptr_reg: sass.Reg, index_val: *ir.Value, element: ScalarKind) abi.Error!sass.Reg {
        const bytes: u32 = elementByteSize(element);
        const addr = try self.alloc2();
        const idx = try self.require(index_val);
        switch (idx) {
            .u32 => |r| try self.push(.{ .imad_wide_imm = .{ .dst = addr, .ra = r, .imm = bytes, .rc = ptr_reg, .signed = false } }),
            .s32 => |r| try self.push(.{ .imad_wide_imm = .{ .dst = addr, .ra = r, .imm = bytes, .rc = ptr_reg, .signed = true } }),
            .u64, .i64 => |r| {
                const scaled = try self.alloc2();
                defer self.regs.free2(scaled);
                try self.push(.{ .imad_wide_imm = .{ .dst = scaled, .ra = r, .imm = bytes, .rc = sass.rz, .signed = false } });
                try self.push(.{ .imad_imm = .{ .dst = scaled + 1, .ra = r + 1, .imm = bytes, .rc = scaled + 1, .signed = false } });
                try self.emitAdd64(addr, ptr_reg, scaled);
            },
            else => return self.refuseType("memref.address", "unsupported_index_kind"),
        }
        return addr;
    }

    fn emitSharedAddr(self: *Emitter, shared_id: u32, index_val: *ir.Value, element: ScalarKind, count: u32) abi.Error!sass.Reg {
        const alloc = self.shared_allocs.get(shared_id) orelse return error.InvalidArtifact;
        const idx = try self.require(index_val);
        if (alloc.extent < count) {
            try self.push(.{ .trap = .{} });
        } else {
            const bound: u64 = alloc.extent - count;
            switch (idx) {
                .u32, .s32 => |r| {
                    if (bound <= std.math.maxInt(u32)) {
                        const ok_lbl = self.freshLabel();
                        try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = r, .imm = @intCast(bound), .cmp = .gt, .signed = false } });
                        try self.pushBra(sass.Guard.ifFalse(0), ok_lbl);
                        try self.push(.{ .trap = .{} });
                        try self.pushLabel(ok_lbl);
                    }
                },
                .u64, .i64 => |r| {
                    const b_reg = try self.alloc2();
                    defer self.regs.free2(b_reg);
                    const ok_lbl = self.freshLabel();
                    try self.emitMovImm64(b_reg, bound);
                    try self.emitInt64Cmp(0, r, b_reg, .gt, false);
                    try self.pushBra(sass.Guard.ifFalse(0), ok_lbl);
                    try self.push(.{ .trap = .{} });
                    try self.pushLabel(ok_lbl);
                },
                else => return self.refuseType("memref.shared", "unsupported_index_kind"),
            }
        }
        const idx32: sass.Reg = switch (idx) {
            .u32, .s32, .u64, .i64 => |r| r,
            else => return error.InvalidArtifact,
        };
        const bytes: u32 = elementByteSize(element);
        const addr = try self.alloc1();
        if (alloc.byte_offset != 0) {
            const base = try self.alloc1();
            defer self.regs.free1(base);
            try self.push(.{ .mov_imm = .{ .dst = base, .imm = alloc.byte_offset } });
            try self.push(.{ .imad_imm = .{ .dst = addr, .ra = idx32, .imm = bytes, .rc = base } });
        } else {
            try self.push(.{ .imad_imm = .{ .dst = addr, .ra = idx32, .imm = bytes, .rc = sass.rz } });
        }
        return addr;
    }

    fn emitGlobalLoad(self: *Emitter, op: NvptxDialect.LoadGlobalOp) abi.Error!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const ptr_reg = switch (memref) {
            .ptr => |r| r,
            else => return error.InvalidArtifact,
        };
        if (!isKernelParameterAddressSpace(info.addr_space)) return error.InvalidArtifact;
        const addr = try self.emitPointerAddr(ptr_reg, op.getIndex(), info.element);
        defer self.regs.free2(addr);

        if (op.getOrdering()) |ord| {
            if (ord == .seq_cst) {
                try self.push(.{ .membar = .{ .scope = .sc_gpu } });
                try self.push(.{ .errbar = .{} });
            }
            switch (info.element) {
                .i32, .u32 => {
                    const out = try self.alloc1();
                    try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .b32, .strong_gpu = true } });
                    if (ord == .acquire or ord == .seq_cst) try self.push(.{ .cctl_ivall = .{} });
                    try self.bind(op.getResult(), intValueForKind(info.element, out));
                },
                .i64, .u64 => {
                    const out = try self.alloc2();
                    try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .b64, .strong_gpu = true } });
                    if (ord == .acquire or ord == .seq_cst) try self.push(.{ .cctl_ivall = .{} });
                    try self.bind(op.getResult(), if (info.element == .i64) .{ .i64 = out } else .{ .u64 = out });
                },
                else => return self.refuseType(op.op.name.name, "ordered_load_type"),
            }
            return;
        }

        if (isVec4F32Type(op.getResult().type)) {
            if (info.element != .f32) return self.refuseType(op.op.name.name, "vec4_element");
            const base = try self.alloc4();
            try self.push(.{ .ldg = .{ .dst = base, .addr = addr, .width = .b128 } });
            try self.bind(op.getResult(), .{ .f32x4 = base });
            return;
        }

        switch (info.element) {
            .i8 => {
                const out = try self.alloc1();
                try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .s8 } });
                try self.bind(op.getResult(), .{ .s32 = out });
            },
            .u8 => {
                const out = try self.alloc1();
                try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .u8 } });
                try self.bind(op.getResult(), .{ .u32 = out });
            },
            .i16 => {
                const out = try self.alloc1();
                try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .s16 } });
                try self.bind(op.getResult(), .{ .s32 = out });
            },
            .u16 => {
                const out = try self.alloc1();
                try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .u16 } });
                try self.bind(op.getResult(), .{ .u32 = out });
            },
            .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .b32 } });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .i64, .u64 => {
                const out = try self.alloc2();
                try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .b64 } });
                try self.bind(op.getResult(), if (info.element == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .b32 } });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.push(.{ .ldg = .{ .dst = out, .addr = addr, .width = .b64 } });
                try self.bind(op.getResult(), .{ .f64 = out });
            },
            .f16 => {
                const bits = try self.alloc1();
                defer self.regs.free1(bits);
                try self.push(.{ .ldg = .{ .dst = bits, .addr = addr, .width = .u16 } });
                const out = try self.alloc1();
                try self.push(.{ .hadd2_f16_to_f32 = .{ .dst = out, .src = bits } });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .bf16 => {
                const bits = try self.alloc1();
                defer self.regs.free1(bits);
                try self.push(.{ .ldg = .{ .dst = bits, .addr = addr, .width = .u16 } });
                try self.bind(op.getResult(), .{ .f32 = try self.emitBf16BitsToF32(bits) });
            },
            .bool => {
                const byte = try self.alloc1();
                defer self.regs.free1(byte);
                try self.push(.{ .ldg = .{ .dst = byte, .addr = addr, .width = .u8 } });
                try self.push(.{ .isetp_reg = .{ .pd0 = 0, .ra = byte, .rb = sass.rz, .cmp = .ne, .signed = false } });
                const out = try self.alloc1();
                try self.emitPredToBoolReg(0, out);
                try self.bind(op.getResult(), .{ .bool_reg = out });
            },
            .index => unreachable,
        }
    }

    fn emitGlobalStore(self: *Emitter, op: NvptxDialect.StoreGlobalOp) abi.Error!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const ptr_reg = switch (memref) {
            .ptr => |r| r,
            else => return error.InvalidArtifact,
        };
        if (!isKernelParameterAddressSpace(info.addr_space)) return error.InvalidArtifact;
        const addr = try self.emitPointerAddr(ptr_reg, op.getIndex(), info.element);
        defer self.regs.free2(addr);
        const val = try self.require(op.getValue());

        if (op.getOrdering()) |ord| {
            if (ord == .release or ord == .seq_cst) {
                try self.push(.{ .membar = .{ .scope = if (ord == .seq_cst) .sc_gpu else .all_gpu } });
                try self.push(.{ .errbar = .{} });
            }
            switch (info.element) {
                .i32, .u32 => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asU32(val), .width = .b32, .strong_gpu = true } }),
                .i64, .u64 => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asU64(val), .width = .b64, .strong_gpu = true } }),
                else => return self.refuseType(op.op.name.name, "ordered_store_type"),
            }
            return;
        }

        if (val == .f32x4) {
            if (info.element != .f32) return self.refuseType(op.op.name.name, "vec4_element");
            try self.push(.{ .stg = .{ .addr = addr, .src = val.f32x4, .width = .b128 } });
            return;
        }

        switch (info.element) {
            .i8, .u8 => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asU32(val), .width = .u8 } }),
            .i16, .u16 => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asU32(val), .width = .u16 } }),
            .i32, .u32 => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asU32(val), .width = .b32 } }),
            .i64, .u64 => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asU64(val), .width = .b64 } }),
            .f32 => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asF32(val), .width = .b32 } }),
            .f64 => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asF64(val), .width = .b64 } }),
            .f16 => {
                const half = try self.alloc1();
                defer self.regs.free1(half);
                try self.push(.{ .f2fp_f32_to_f16 = .{ .dst = half, .src = try self.asF32(val) } });
                try self.push(.{ .stg = .{ .addr = addr, .src = half, .width = .u16 } });
            },
            .bf16 => {
                const bits = try self.emitF32ToBf16Bits(try self.asF32(val));
                defer self.regs.free1(bits);
                try self.push(.{ .stg = .{ .addr = addr, .src = bits, .width = .u16 } });
            },
            .bool => try self.push(.{ .stg = .{ .addr = addr, .src = try self.asBool(val), .width = .u8 } }),
            .index => unreachable,
        }
    }

    fn emitSharedLoadOp(self: *Emitter, op: NvptxDialect.LoadSharedOp) abi.Error!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const shared_id = switch (memref) {
            .shared => |id| id,
            else => return error.InvalidArtifact,
        };
        if (info.addr_space != .shared) return error.InvalidArtifact;

        if (isVec4F32Type(op.getResult().type)) {
            if (info.element != .f32) return self.refuseType(op.op.name.name, "vec4_element");
            const addr = try self.emitSharedAddr(shared_id, op.getIndex(), info.element, 4);
            defer self.regs.free1(addr);
            const base = try self.alloc4();
            try self.push(.{ .lds = .{ .dst = base, .addr = addr, .width = .b128 } });
            try self.bind(op.getResult(), .{ .f32x4 = base });
            return;
        }

        const addr = try self.emitSharedAddr(shared_id, op.getIndex(), info.element, 1);
        defer self.regs.free1(addr);
        switch (info.element) {
            .i8 => {
                const out = try self.alloc1();
                try self.push(.{ .lds = .{ .dst = out, .addr = addr, .width = .s8 } });
                try self.bind(op.getResult(), .{ .s32 = out });
            },
            .u8 => {
                const out = try self.alloc1();
                try self.push(.{ .lds = .{ .dst = out, .addr = addr, .width = .u8 } });
                try self.bind(op.getResult(), .{ .u32 = out });
            },
            .i16 => {
                const out = try self.alloc1();
                try self.push(.{ .lds = .{ .dst = out, .addr = addr, .width = .s16 } });
                try self.bind(op.getResult(), .{ .s32 = out });
            },
            .u16 => {
                const out = try self.alloc1();
                try self.push(.{ .lds = .{ .dst = out, .addr = addr, .width = .u16 } });
                try self.bind(op.getResult(), .{ .u32 = out });
            },
            .i32, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .lds = .{ .dst = out, .addr = addr, .width = .b32 } });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .i64, .u64 => {
                const out = try self.alloc2();
                try self.push(.{ .lds = .{ .dst = out, .addr = addr, .width = .b64 } });
                try self.bind(op.getResult(), if (info.element == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .lds = .{ .dst = out, .addr = addr, .width = .b32 } });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.push(.{ .lds = .{ .dst = out, .addr = addr, .width = .b64 } });
                try self.bind(op.getResult(), .{ .f64 = out });
            },
            .f16 => {
                const bits = try self.alloc1();
                defer self.regs.free1(bits);
                try self.push(.{ .lds = .{ .dst = bits, .addr = addr, .width = .u16 } });
                const out = try self.alloc1();
                try self.push(.{ .hadd2_f16_to_f32 = .{ .dst = out, .src = bits } });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .bf16 => {
                const bits = try self.alloc1();
                defer self.regs.free1(bits);
                try self.push(.{ .lds = .{ .dst = bits, .addr = addr, .width = .u16 } });
                try self.bind(op.getResult(), .{ .f32 = try self.emitBf16BitsToF32(bits) });
            },
            .bool => {
                const byte = try self.alloc1();
                defer self.regs.free1(byte);
                try self.push(.{ .lds = .{ .dst = byte, .addr = addr, .width = .u8 } });
                try self.push(.{ .isetp_reg = .{ .pd0 = 0, .ra = byte, .rb = sass.rz, .cmp = .ne, .signed = false } });
                const out = try self.alloc1();
                try self.emitPredToBoolReg(0, out);
                try self.bind(op.getResult(), .{ .bool_reg = out });
            },
            .index => unreachable,
        }
    }

    fn emitSharedStoreOp(self: *Emitter, op: NvptxDialect.StoreSharedOp) abi.Error!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const shared_id = switch (memref) {
            .shared => |id| id,
            else => return error.InvalidArtifact,
        };
        if (info.addr_space != .shared) return error.InvalidArtifact;
        const val = try self.require(op.getValue());

        if (val == .f32x4) {
            if (info.element != .f32) return self.refuseType(op.op.name.name, "vec4_element");
            const addr = try self.emitSharedAddr(shared_id, op.getIndex(), info.element, 4);
            defer self.regs.free1(addr);
            try self.push(.{ .sts = .{ .addr = addr, .src = val.f32x4, .width = .b128 } });
            return;
        }

        const addr = try self.emitSharedAddr(shared_id, op.getIndex(), info.element, 1);
        defer self.regs.free1(addr);
        switch (info.element) {
            .i8, .u8 => try self.push(.{ .sts = .{ .addr = addr, .src = try self.asU32(val), .width = .u8 } }),
            .i16, .u16 => try self.push(.{ .sts = .{ .addr = addr, .src = try self.asU32(val), .width = .u16 } }),
            .i32, .u32 => try self.push(.{ .sts = .{ .addr = addr, .src = try self.asU32(val), .width = .b32 } }),
            .i64, .u64 => try self.push(.{ .sts = .{ .addr = addr, .src = try self.asU64(val), .width = .b64 } }),
            .f32 => try self.push(.{ .sts = .{ .addr = addr, .src = try self.asF32(val), .width = .b32 } }),
            .f64 => try self.push(.{ .sts = .{ .addr = addr, .src = try self.asF64(val), .width = .b64 } }),
            .f16 => {
                const half = try self.alloc1();
                defer self.regs.free1(half);
                try self.push(.{ .f2fp_f32_to_f16 = .{ .dst = half, .src = try self.asF32(val) } });
                try self.push(.{ .sts = .{ .addr = addr, .src = half, .width = .u16 } });
            },
            .bf16 => {
                const bits = try self.emitF32ToBf16Bits(try self.asF32(val));
                defer self.regs.free1(bits);
                try self.push(.{ .sts = .{ .addr = addr, .src = bits, .width = .u16 } });
            },
            .bool => try self.push(.{ .sts = .{ .addr = addr, .src = try self.asBool(val), .width = .u8 } }),
            .index => unreachable,
        }
    }

    fn sassAtomicOp(kind: dialects.AtomicRmwKind) sass.AtomicOp {
        return switch (kind) {
            .add => .add,
            .min => .min,
            .max => .max,
            .bit_and => .@"and",
            .bit_or => .@"or",
            .bit_xor => .xor,
            .exchange => .exch,
        };
    }

    fn emitAtomicGlobal(self: *Emitter, op: NvptxDialect.AtomicGlobalOp) abi.Error!void {
        const kind = op.getKind() orelse return error.InvalidArtifact;
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const ptr_reg = switch (memref) {
            .ptr => |r| r,
            else => return error.InvalidArtifact,
        };
        if (!isKernelParameterAddressSpace(info.addr_space)) return error.InvalidArtifact;
        const addr = try self.emitPointerAddr(ptr_reg, op.getIndex(), info.element);
        defer self.regs.free2(addr);
        const atom_op = sassAtomicOp(kind);
        const no_uses = op.getResult().hasNoUses();

        switch (info.element) {
            .f32 => {
                if (kind != .add) return self.refuseOp(op.op.name.name, "f32_atomic_kind");
                const src = try self.asF32(try self.require(op.getValue()));
                if (no_uses) {
                    try self.push(.{ .redg = .{ .addr = addr, .src = src, .op = .add, .ty = .f32_ftz_rn } });
                    return;
                }
                const out = try self.alloc1();
                try self.push(.{ .atomg = .{ .dst = out, .addr = addr, .src = src, .op = .add, .ty = .f32_ftz_rn } });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .i32, .u32 => {
                const ty: sass.AtomicType = if (info.element == .i32 and (kind == .min or kind == .max)) .s32 else .u32;
                const src = try self.asU32(try self.require(op.getValue()));
                if (no_uses and kind != .exchange) {
                    try self.push(.{ .redg = .{ .addr = addr, .src = src, .op = atom_op, .ty = ty } });
                    return;
                }
                const out = try self.alloc1();
                try self.push(.{ .atomg = .{ .dst = out, .addr = addr, .src = src, .op = atom_op, .ty = ty } });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .u64 => {
                const src = try self.asU64(try self.require(op.getValue()));
                const out = try self.alloc2();
                try self.push(.{ .atomg = .{ .dst = out, .addr = addr, .src = src, .op = atom_op, .ty = .u64 } });
                try self.bind(op.getResult(), .{ .u64 = out });
            },
            else => return self.refuseType(op.op.name.name, @tagName(info.element)),
        }
    }

    fn emitAtomicShared(self: *Emitter, op: NvptxDialect.AtomicSharedOp) abi.Error!void {
        const kind = op.getKind() orelse return error.InvalidArtifact;
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const shared_id = switch (memref) {
            .shared => |id| id,
            else => return error.InvalidArtifact,
        };
        if (info.addr_space != .shared) return error.InvalidArtifact;
        const addr = try self.emitSharedAddr(shared_id, op.getIndex(), info.element, 1);
        defer self.regs.free1(addr);
        const atom_op = sassAtomicOp(kind);

        switch (info.element) {
            .f32 => {
                if (kind != .add) return self.refuseOp(op.op.name.name, "f32_shared_atomic_kind");
                const bar = try self.acquireBarrier(op.op.name.name);
                const delta = try self.asF32(try self.require(op.getValue()));
                const old_val = try self.alloc1();
                const sum_val = try self.alloc1();
                defer self.regs.free1(sum_val);
                const cas_res = try self.alloc1();
                defer self.regs.free1(cas_res);
                const retry_lbl = self.freshLabel();
                const sync_lbl = self.freshLabel();
                const after_lbl = self.freshLabel();
                if (bar) |reg| try self.pushBssy(reg, after_lbl);
                try self.pushLabel(retry_lbl);
                try self.push(.{ .lds = .{ .dst = old_val, .addr = addr, .width = .b32 } });
                try self.push(.{ .fadd_reg = .{ .dst = sum_val, .ra = old_val, .rb = delta } });
                try self.push(.{ .atoms_cas = .{ .dst = cas_res, .addr = addr, .expected = old_val, .desired = sum_val, .spin = true } });
                try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = cas_res, .imm = 1, .cmp = .eq } });
                try self.pushBra(sass.Guard.ifFalse(0), retry_lbl);
                try self.pushLabel(sync_lbl);
                try self.releaseBarrier(bar);
                try self.pushLabel(after_lbl);
                try self.bind(op.getResult(), .{ .f32 = old_val });
            },
            .i32, .u32 => {
                const ty: sass.SharedAtomicType = if (info.element == .i32 and (kind == .min or kind == .max)) .s32 else .u32;
                const src = try self.asU32(try self.require(op.getValue()));
                const out = try self.alloc1();
                try self.push(.{ .atoms = .{ .dst = out, .addr = addr, .src = src, .op = atom_op, .ty = ty } });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .u64, .i64 => {
                const src = try self.asU64(try self.require(op.getValue()));
                if (kind == .exchange) {
                    const out = try self.alloc2();
                    try self.push(.{ .atoms = .{ .dst = out, .addr = addr, .src = src, .op = .exch, .ty = .u64 } });
                    try self.bind(op.getResult(), if (info.element == .i64) .{ .i64 = out } else .{ .u64 = out });
                    return;
                }
                const bar = try self.acquireBarrier(op.op.name.name);
                const old_val = try self.alloc2();
                const new_val = try self.alloc2();
                defer self.regs.free2(new_val);
                const cas_res = try self.alloc2();
                defer self.regs.free2(cas_res);
                const retry_lbl = self.freshLabel();
                const sync_lbl = self.freshLabel();
                const after_lbl = self.freshLabel();
                if (bar) |reg| try self.pushBssy(reg, after_lbl);
                try self.pushLabel(retry_lbl);
                try self.push(.{ .lds = .{ .dst = old_val, .addr = addr, .width = .b64 } });
                switch (kind) {
                    .add => try self.emitAdd64(new_val, old_val, src),
                    .min => try self.emitMinMax64(new_val, old_val, src, info.element == .i64, false),
                    .max => try self.emitMinMax64(new_val, old_val, src, info.element == .i64, true),
                    .bit_and => {
                        try self.push(.{ .lop3_reg = .{ .dst = new_val, .ra = old_val, .rb = src, .lut = 0xc0 } });
                        try self.push(.{ .lop3_reg = .{ .dst = new_val + 1, .ra = old_val + 1, .rb = src + 1, .lut = 0xc0 } });
                    },
                    .bit_or => {
                        try self.push(.{ .lop3_reg = .{ .dst = new_val, .ra = old_val, .rb = src, .lut = 0xfc } });
                        try self.push(.{ .lop3_reg = .{ .dst = new_val + 1, .ra = old_val + 1, .rb = src + 1, .lut = 0xfc } });
                    },
                    .bit_xor => {
                        try self.push(.{ .lop3_reg = .{ .dst = new_val, .ra = old_val, .rb = src, .lut = 0x3c } });
                        try self.push(.{ .lop3_reg = .{ .dst = new_val + 1, .ra = old_val + 1, .rb = src + 1, .lut = 0x3c } });
                    },
                    .exchange => unreachable,
                }
                try self.push(.{ .atoms_cas = .{
                    .dst = cas_res,
                    .addr = addr,
                    .expected = old_val,
                    .desired = new_val,
                    .is_64 = true,
                    .spin = true,
                } });
                try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = cas_res, .imm = 1, .cmp = .eq, .signed = false } });
                try self.push(.{ .isetp_reg = .{
                    .pd0 = 0,
                    .ra = cas_res + 1,
                    .rb = sass.rz,
                    .cmp = .eq,
                    .signed = false,
                    .bool_op = .@"and",
                    .pc = sass.PredArg.of(0),
                } });
                try self.pushBra(sass.Guard.ifFalse(0), retry_lbl);
                try self.pushLabel(sync_lbl);
                try self.releaseBarrier(bar);
                try self.pushLabel(after_lbl);
                try self.bind(op.getResult(), if (info.element == .i64) .{ .i64 = old_val } else .{ .u64 = old_val });
            },
            else => return self.refuseType(op.op.name.name, @tagName(info.element)),
        }
    }

    fn emitAtomicCasGlobal(self: *Emitter, op: NvptxDialect.AtomicCasGlobalOp) abi.Error!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const ptr_reg = switch (memref) {
            .ptr => |r| r,
            else => return error.InvalidArtifact,
        };
        if (!isKernelParameterAddressSpace(info.addr_space)) return error.InvalidArtifact;
        const addr = try self.emitPointerAddr(ptr_reg, op.getIndex(), info.element);
        defer self.regs.free2(addr);

        if (op.getOrdering()) |ord| {
            if (ord == .seq_cst or ord == .release or ord == .acq_rel) {
                try self.push(.{ .membar = .{ .scope = .sc_gpu } });
                try self.push(.{ .errbar = .{} });
            }
        }
        switch (info.element) {
            .i32, .u32 => {
                const exp = try self.asU32(try self.require(op.getExpected()));
                const des = try self.asU32(try self.require(op.getDesired()));
                const out = try self.alloc1();
                try self.push(.{ .atomg_cas = .{ .dst = out, .addr = addr, .expected = exp, .desired = des, .is_64 = false } });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .i64, .u64 => {
                const exp = try self.asU64(try self.require(op.getExpected()));
                const des = try self.asU64(try self.require(op.getDesired()));
                const out = try self.alloc2();
                try self.push(.{ .atomg_cas = .{ .dst = out, .addr = addr, .expected = exp, .desired = des, .is_64 = true } });
                try self.bind(op.getResult(), if (info.element == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.op.name.name, @tagName(info.element)),
        }
        if (op.getOrdering()) |ord| {
            if (ord == .acquire or ord == .acq_rel or ord == .seq_cst) {
                try self.push(.{ .cctl_ivall = .{} });
            }
        }
    }

    fn emitAtomicCasShared(self: *Emitter, op: NvptxDialect.AtomicCasSharedOp) abi.Error!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const shared_id = switch (memref) {
            .shared => |id| id,
            else => return error.InvalidArtifact,
        };
        if (info.addr_space != .shared) return error.InvalidArtifact;
        const addr = try self.emitSharedAddr(shared_id, op.getIndex(), info.element, 1);
        defer self.regs.free1(addr);

        if (op.getOrdering()) |ord| {
            if (ord == .seq_cst or ord == .release or ord == .acq_rel) {
                try self.push(.{ .membar = .{ .scope = .sc_cta } });
            }
        }
        switch (info.element) {
            .i32, .u32 => {
                const exp = try self.asU32(try self.require(op.getExpected()));
                const des = try self.asU32(try self.require(op.getDesired()));
                const out = try self.alloc1();
                try self.push(.{ .atoms_cas = .{ .dst = out, .addr = addr, .expected = exp, .desired = des, .is_64 = false } });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .i64, .u64 => {
                const exp = try self.asU64(try self.require(op.getExpected()));
                const des = try self.asU64(try self.require(op.getDesired()));
                const out = try self.alloc2();
                try self.push(.{ .atoms_cas = .{ .dst = out, .addr = addr, .expected = exp, .desired = des, .is_64 = true } });
                try self.bind(op.getResult(), if (info.element == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.op.name.name, @tagName(info.element)),
        }
    }

    pub fn emitMovImm64(self: *Emitter, dst: sass.Reg, bits: u64) abi.Error!void {
        try self.push(.{ .mov_imm = .{ .dst = dst, .imm = @truncate(bits) } });
        try self.push(.{ .mov_imm = .{ .dst = dst + 1, .imm = @truncate(bits >> 32) } });
    }

    fn emitConstant(self: *Emitter, op: ArithDialect.ConstantOp) abi.Error!void {
        const result = op.getResult();
        const kind = try computeKind(self, result.type, op.op.name.name);
        switch (kind) {
            .i32 => {
                const v = op.getIntValue() orelse return error.InvalidArtifact;
                const narrowed = std.math.cast(i32, v) orelse return error.InvalidArtifact;
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = out, .imm = @bitCast(narrowed) } });
                try self.bind(result, .{ .s32 = out });
            },
            .u32 => {
                const v = op.getIntValue() orelse return error.InvalidArtifact;
                const bits: u32 = if (v < 0)
                    @bitCast(std.math.cast(i32, v) orelse return error.InvalidArtifact)
                else
                    std.math.cast(u32, v) orelse return error.InvalidArtifact;
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = out, .imm = bits } });
                try self.bind(result, .{ .u32 = out });
            },
            .i64, .u64 => {
                const v = op.getIntValue() orelse return error.InvalidArtifact;
                const out = try self.alloc2();
                try self.emitMovImm64(out, @bitCast(v));
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const v = op.getFloatValue() orelse return error.InvalidArtifact;
                const orig_kind = try scalarKind(self, result.type, op.op.name.name);
                const canonical = switch (orig_kind) {
                    .f16 => @as(f64, @floatCast(@as(f16, @floatCast(v)))),
                    .bf16 => dialects.arith.scalar.roundBfloat(v),
                    else => v,
                };
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = out, .imm = dialects.arith.scalar.float32Bits(canonical) } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const v = op.getFloatValue() orelse return error.InvalidArtifact;
                const out = try self.alloc2();
                try self.emitMovImm64(out, @bitCast(v));
                try self.bind(result, .{ .f64 = out });
            },
            .bool => {
                const attr = op.op.getAttrAs(ir.Attribute.BoolAttr, "value") orelse return error.InvalidArtifact;
                const out = try self.alloc1();
                try self.push(.{ .mov_imm = .{ .dst = out, .imm = if (attr.getValue()) 1 else 0 } });
                try self.bind(result, .{ .bool_reg = out });
            },
            else => return self.refuseType(op.op.name.name, @tagName(kind)),
        }
    }

    fn emitAdd64(self: *Emitter, dst: sass.Reg, a: sass.Reg, b: sass.Reg) abi.Error!void {
        try self.push(.{ .iadd3_reg = .{ .dst = dst, .carry_out = 0, .ra = a, .rb = b } });
        try self.push(.{ .iadd3_x_reg = .{ .dst = dst + 1, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(0) } });
    }

    fn emitSub64(self: *Emitter, dst: sass.Reg, a: sass.Reg, b: sass.Reg) abi.Error!void {
        try self.push(.{ .iadd3_reg = .{ .dst = dst, .carry_out = 0, .ra = a, .rb = b, .neg_rb = true } });
        try self.push(.{ .iadd3_x_reg = .{ .dst = dst + 1, .ra = a + 1, .rb = b + 1, .carry_in = sass.PredArg.of(0), .neg_rb = true } });
    }

    fn emitMul64(self: *Emitter, dst: sass.Reg, a: sass.Reg, b: sass.Reg) abi.Error!void {
        try self.push(.{ .imad_wide_reg = .{ .dst = dst, .ra = a, .rb = b, .rc = sass.rz, .signed = false } });
        try self.push(.{ .imad_reg = .{ .dst = dst + 1, .ra = a, .rb = b + 1, .rc = dst + 1, .signed = false } });
        try self.push(.{ .imad_reg = .{ .dst = dst + 1, .ra = a + 1, .rb = b, .rc = dst + 1, .signed = false } });
    }

    fn emitAdd(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd3_reg = .{ .dst = out, .ra = try self.asU32(lhs), .rb = try self.asU32(rhs) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64, .i64 => {
                const out = try self.alloc2();
                try self.emitAdd64(out, try self.asU64(lhs), try self.asU64(rhs));
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .fadd_reg = .{ .dst = out, .ra = try self.asF32(lhs), .rb = try self.asF32(rhs) } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.push(.{ .dadd = .{ .dst = out, .ra = try self.asF64(lhs), .rb = try self.asF64(rhs) } });
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitSub(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd3_reg = .{ .dst = out, .ra = try self.asU32(lhs), .rb = try self.asU32(rhs), .neg_rb = true } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64, .i64 => {
                const out = try self.alloc2();
                try self.emitSub64(out, try self.asU64(lhs), try self.asU64(rhs));
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .fadd_reg = .{ .dst = out, .ra = try self.asF32(lhs), .rb = try self.asF32(rhs), .mod_rb = .{ .neg = true } } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.push(.{ .dadd = .{ .dst = out, .ra = try self.asF64(lhs), .rb = try self.asF64(rhs), .mod_rb = .{ .neg = true } } });
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitMul(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .imad_reg = .{ .dst = out, .ra = try self.asU32(lhs), .rb = try self.asU32(rhs), .rc = sass.rz } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64, .i64 => {
                const out = try self.alloc2();
                try self.emitMul64(out, try self.asU64(lhs), try self.asU64(rhs));
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .fmul_reg = .{ .dst = out, .ra = try self.asF32(lhs), .rb = try self.asF32(rhs) } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.push(.{ .dmul = .{ .dst = out, .ra = try self.asF64(lhs), .rb = try self.asF64(rhs) } });
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitUmulhi(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .i8, .u8, .i16, .u16 => {
                const bits = gpu_layout.narrowIntegerBits(kind).?;
                const a = try self.narrowRegister(try self.asU32(lhs), bits, false);
                defer self.regs.free1(a);
                const b = try self.narrowRegister(try self.asU32(rhs), bits, false);
                defer self.regs.free1(b);
                const product = try self.alloc1();
                defer self.regs.free1(product);
                const out = try self.alloc1();
                try self.push(.{ .imad_reg = .{ .dst = product, .ra = a, .rb = b, .rc = sass.rz, .signed = false } });
                try self.push(.{ .shf_imm = .{ .dst = out, .ra = sass.rz, .shift = bits, .rc = product, .mode = .r_u32_hi } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .imad_hi_reg = .{ .dst = out, .ra = try self.asU32(lhs), .rb = try self.asU32(rhs), .rc = sass.rz, .signed = false } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64, .i64 => {
                const a = try self.asU64(lhs);
                const b = try self.asU64(rhs);
                const p0 = try self.alloc2();
                defer self.regs.free2(p0);
                const p1 = try self.alloc2();
                defer self.regs.free2(p1);
                const p2 = try self.alloc2();
                defer self.regs.free2(p2);
                const p3 = try self.alloc2();
                defer self.regs.free2(p3);
                const mid = try self.alloc2();
                defer self.regs.free2(mid);
                const carry = try self.alloc1();
                defer self.regs.free1(carry);
                const out = try self.alloc2();

                try self.push(.{ .imad_wide_reg = .{ .dst = p0, .ra = a, .rb = b, .rc = sass.rz } });
                try self.push(.{ .imad_wide_reg = .{ .dst = p1, .ra = a, .rb = b + 1, .rc = sass.rz } });
                try self.push(.{ .imad_wide_reg = .{ .dst = p2, .ra = a + 1, .rb = b, .rc = sass.rz } });
                try self.push(.{ .imad_wide_reg = .{ .dst = p3, .ra = a + 1, .rb = b + 1, .rc = sass.rz } });

                try self.push(.{ .iadd3_reg = .{ .dst = mid, .carry_out = 0, .ra = p1, .rb = p0 + 1 } });
                try self.push(.{ .iadd3_x_reg = .{ .dst = mid + 1, .ra = p1 + 1, .rb = sass.rz, .carry_in = sass.PredArg.of(0) } });
                try self.push(.{ .iadd3_reg = .{ .dst = mid, .carry_out = 0, .ra = mid, .rb = p2 } });
                try self.push(.{ .iadd3_x_reg = .{ .dst = mid + 1, .carry_out = 1, .ra = mid + 1, .rb = p2 + 1, .carry_in = sass.PredArg.of(0) } });
                try self.emitPredToBoolReg(1, carry);

                try self.push(.{ .iadd3_reg = .{ .dst = out, .carry_out = 0, .ra = p3, .rb = mid + 1 } });
                try self.push(.{ .iadd3_x_reg = .{ .dst = out + 1, .ra = p3 + 1, .rb = carry, .carry_in = sass.PredArg.of(0) } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitUnsignedDivRem32(self: *Emitter, n_reg: sass.Reg, d_reg: sass.Reg, want_rem: bool) abi.Error!sass.Reg {
        const quot = try self.alloc1();
        const rem = try self.alloc1();
        const bit = try self.alloc1();
        defer self.regs.free1(bit);
        const extracted = try self.alloc1();
        defer self.regs.free1(extracted);
        const one_bit = try self.alloc1();
        defer self.regs.free1(one_bit);

        try self.push(.{ .mov_imm = .{ .dst = quot, .imm = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = rem, .imm = 0 } });
        try self.push(.{ .mov_imm = .{ .dst = bit, .imm = 31 } });

        const head = self.freshLabel();
        const done = self.freshLabel();
        try self.pushLabel(head);
        try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = bit, .imm = 0, .cmp = .lt, .signed = true } });
        try self.pushBra(sass.Guard.ifTrue(0), done);

        try self.push(.{ .shf_imm = .{ .dst = rem, .ra = rem, .shift = 1, .rc = sass.rz, .mode = .l_u32 } });
        try self.push(.{ .shf_reg = .{ .dst = extracted, .ra = sass.rz, .shift = bit, .rc = n_reg, .mode = .r_u32_hi } });
        try self.push(.{ .lop3_imm = .{ .dst = extracted, .ra = extracted, .imm = 1, .lut = 0xc0 } });
        try self.push(.{ .lop3_reg = .{ .dst = rem, .ra = rem, .rb = extracted, .lut = 0xfc } });
        try self.push(.{ .isetp_reg = .{ .pd1 = sass.pt, .pd0 = 1, .ra = rem, .rb = d_reg, .cmp = .ge, .signed = false } });
        try self.push(.{ .iadd3_reg = .{ .guard = sass.Guard.ifTrue(1), .dst = rem, .ra = rem, .rb = d_reg, .neg_rb = true } });
        try self.push(.{ .mov_imm = .{ .guard = sass.Guard.ifTrue(1), .dst = one_bit, .imm = 1 } });
        try self.push(.{ .shf_reg = .{ .guard = sass.Guard.ifTrue(1), .dst = one_bit, .ra = one_bit, .shift = bit, .rc = sass.rz, .mode = .l_u32 } });
        try self.push(.{ .lop3_reg = .{ .guard = sass.Guard.ifTrue(1), .dst = quot, .ra = quot, .rb = one_bit, .lut = 0xfc } });
        try self.push(.{ .iadd3_imm = .{ .dst = bit, .ra = bit, .imm = @bitCast(@as(i32, -1)) } });
        try self.pushBra(sass.Guard.always, head);
        try self.pushLabel(done);

        if (want_rem) {
            self.regs.free1(quot);
            return rem;
        }
        self.regs.free1(rem);
        return quot;
    }

    fn emitUnsignedDivRem64(self: *Emitter, n_reg: sass.Reg, d_reg: sass.Reg, want_rem: bool) abi.Error!sass.Reg {
        const quot = try self.alloc2();
        const rem = try self.alloc2();
        const bit = try self.alloc1();
        defer self.regs.free1(bit);
        const bit_lo = try self.alloc1();
        defer self.regs.free1(bit_lo);
        const mask = try self.alloc2();
        defer self.regs.free2(mask);
        const shifted_rem = try self.alloc2();
        defer self.regs.free2(shifted_rem);
        const one64 = try self.alloc2();
        defer self.regs.free2(one64);

        try self.emitMovImm64(quot, 0);
        try self.emitMovImm64(rem, 0);
        try self.emitMovImm64(one64, 1);
        try self.push(.{ .mov_imm = .{ .dst = bit, .imm = 63 } });

        const head = self.freshLabel();
        const done = self.freshLabel();
        try self.pushLabel(head);
        try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = bit, .imm = 0, .cmp = .lt, .signed = true } });
        try self.pushBra(sass.Guard.ifTrue(0), done);

        try self.push(.{ .shf_imm = .{ .dst = shifted_rem + 1, .ra = rem, .shift = 1, .rc = rem + 1, .mode = .l_u64_hi } });
        try self.push(.{ .shf_imm = .{ .dst = shifted_rem, .ra = rem, .shift = 1, .rc = sass.rz, .mode = .l_u32 } });
        try self.push(.{ .shf_reg = .{ .dst = bit_lo, .ra = n_reg, .shift = bit, .rc = n_reg + 1, .mode = .r_u64 } });
        try self.push(.{ .lop3_imm = .{ .dst = bit_lo, .ra = bit_lo, .imm = 1, .lut = 0xc0 } });
        try self.push(.{ .lop3_reg = .{ .dst = rem, .ra = shifted_rem, .rb = bit_lo, .lut = 0xfc } });
        try self.push(.{ .mov_reg = .{ .dst = rem + 1, .src = shifted_rem + 1 } });

        try self.emitInt64Cmp(1, rem, d_reg, .ge, false);
        try self.emitSub64(shifted_rem, rem, d_reg);
        try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(1), .dst = rem, .src = shifted_rem } });
        try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(1), .dst = rem + 1, .src = shifted_rem + 1 } });

        try self.push(.{ .shf_reg = .{ .dst = mask + 1, .ra = one64, .shift = bit, .rc = one64 + 1, .mode = .l_u64_hi } });
        try self.push(.{ .shf_reg = .{ .dst = mask, .ra = one64, .shift = bit, .rc = sass.rz, .mode = .l_u32 } });
        try self.push(.{ .lop3_reg = .{ .guard = sass.Guard.ifTrue(1), .dst = quot, .ra = quot, .rb = mask, .lut = 0xfc } });
        try self.push(.{ .lop3_reg = .{ .guard = sass.Guard.ifTrue(1), .dst = quot + 1, .ra = quot + 1, .rb = mask + 1, .lut = 0xfc } });

        try self.push(.{ .iadd3_imm = .{ .dst = bit, .ra = bit, .imm = @bitCast(@as(i32, -1)) } });
        try self.pushBra(sass.Guard.always, head);
        try self.pushLabel(done);

        if (want_rem) {
            self.regs.free2(quot);
            return rem;
        }
        self.regs.free2(rem);
        return quot;
    }

    fn f64Pow2Bits(comptime exp: i16) u64 {
        const biased: u64 = @intCast(1023 + exp);
        return biased << 52;
    }

    fn emitF64Div(self: *Emitter, dst: sass.Reg, a: sass.Reg, b: sass.Reg) abi.Error!void {
        const a_s = try self.alloc2();
        defer self.regs.free2(a_s);
        const b_s = try self.alloc2();
        defer self.regs.free2(b_s);
        const y = try self.alloc2();
        defer self.regs.free2(y);
        const e = try self.alloc2();
        defer self.regs.free2(e);
        const one = try self.alloc2();
        defer self.regs.free2(one);
        const zero = try self.alloc2();
        defer self.regs.free2(zero);
        const inf = try self.alloc2();
        defer self.regs.free2(inf);
        const abs_tmp = try self.alloc2();
        defer self.regs.free2(abs_tmp);
        const neg_b = try self.alloc2();
        defer self.regs.free2(neg_b);
        const q = try self.alloc2();
        defer self.regs.free2(q);
        const r = try self.alloc2();
        defer self.regs.free2(r);

        try self.emitMovImm64(one, f64Pow2Bits(0));
        try self.emitMovImm64(zero, 0);
        try self.emitMovImm64(inf, @bitCast(std.math.inf(f64)));

        try self.push(.{ .mov_reg = .{ .dst = abs_tmp, .src = b } });
        try self.push(.{ .lop3_imm = .{ .dst = abs_tmp + 1, .ra = b + 1, .imm = 0x7fff_ffff, .lut = 0xc0 } });
        try self.push(.{ .dsetp = .{ .pd0 = 2, .ra = abs_tmp, .rb = zero, .cmp = .gt } });
        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = abs_tmp, .rb = inf, .cmp = .lt } });
        try self.push(.{ .plop3 = .{ .pd0 = 2, .pa = sass.PredArg.of(2), .pb = sass.PredArg.of(3), .lut = 0xc0 } });

        try self.push(.{ .mov_reg = .{ .dst = neg_b, .src = a } });
        try self.push(.{ .lop3_imm = .{ .dst = neg_b + 1, .ra = a + 1, .imm = 0x7fff_ffff, .lut = 0xc0 } });

        try self.push(.{ .mov_reg = .{ .dst = r, .src = one } });
        try self.push(.{ .mov_reg = .{ .dst = r + 1, .src = one + 1 } });
        try self.emitMovImm64(e, f64Pow2Bits(-900));
        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = abs_tmp, .rb = e, .cmp = .lt, .pc = sass.PredArg.of(2) } });
        try self.push(.{ .dsetp = .{ .pd0 = 4, .ra = neg_b, .rb = e, .cmp = .lt, .pc = sass.PredArg.of(2) } });
        try self.emitMovImm64(e, f64Pow2Bits(900));
        try self.push(.{ .dsetp = .{ .pd0 = 5, .ra = abs_tmp, .rb = e, .cmp = .lt, .pc = sass.PredArg.of(2) } });
        try self.push(.{ .plop3 = .{ .pd0 = 4, .pa = sass.PredArg.of(4), .pb = sass.PredArg.of(5), .lut = 0xc0 } });
        try self.push(.{ .plop3 = .{ .pd0 = 3, .pa = sass.PredArg.of(3), .pb = sass.PredArg.of(4), .lut = 0xfc } });
        try self.emitMovImm64(q, f64Pow2Bits(104));
        try self.push(.{ .sel_reg = .{ .dst = r, .ra = q, .rb = r, .pred = sass.PredArg.of(3) } });
        try self.push(.{ .sel_reg = .{ .dst = r + 1, .ra = q + 1, .rb = r + 1, .pred = sass.PredArg.of(3) } });

        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = abs_tmp, .rb = e, .cmp = .gt, .pc = sass.PredArg.of(2) } });
        try self.push(.{ .dsetp = .{ .pd0 = 4, .ra = neg_b, .rb = e, .cmp = .gt, .pc = sass.PredArg.of(2) } });
        try self.push(.{ .dsetp = .{ .pd0 = 4, .ra = neg_b, .rb = inf, .cmp = .lt, .bool_op = .@"and", .pc = sass.PredArg.of(4) } });
        try self.emitMovImm64(e, f64Pow2Bits(-900));
        try self.push(.{ .dsetp = .{ .pd0 = 5, .ra = abs_tmp, .rb = e, .cmp = .gt, .pc = sass.PredArg.of(2) } });
        try self.push(.{ .plop3 = .{ .pd0 = 4, .pa = sass.PredArg.of(4), .pb = sass.PredArg.of(5), .lut = 0xc0 } });
        try self.push(.{ .plop3 = .{ .pd0 = 3, .pa = sass.PredArg.of(3), .pb = sass.PredArg.of(4), .lut = 0xfc } });
        try self.emitMovImm64(q, f64Pow2Bits(-104));
        try self.push(.{ .sel_reg = .{ .dst = r, .ra = q, .rb = r, .pred = sass.PredArg.of(3) } });
        try self.push(.{ .sel_reg = .{ .dst = r + 1, .ra = q + 1, .rb = r + 1, .pred = sass.PredArg.of(3) } });

        try self.push(.{ .dmul = .{ .dst = a_s, .ra = a, .rb = r } });
        try self.push(.{ .dmul = .{ .dst = b_s, .ra = b, .rb = r } });

        try self.push(.{ .mov_reg = .{ .dst = neg_b, .src = b_s } });
        try self.push(.{ .lop3_imm = .{ .dst = neg_b + 1, .ra = b_s + 1, .imm = 0x8000_0000, .lut = 0x3c } });

        try self.push(.{ .sel_imm = .{ .dst = y, .ra = sass.rz, .imm = 1, .pred = sass.PredArg.not(2) } });
        try self.push(.{ .mufu = .{ .dst = y + 1, .src = b_s + 1, .op = .rcp64h } });

        try self.push(.{ .mov_reg = .{ .dst = abs_tmp, .src = y } });
        try self.push(.{ .lop3_imm = .{ .dst = abs_tmp + 1, .ra = y + 1, .imm = 0x7fff_ffff, .lut = 0xc0 } });
        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = abs_tmp, .rb = zero, .cmp = .gt } });
        try self.push(.{ .dsetp = .{ .pd0 = 4, .ra = abs_tmp, .rb = inf, .cmp = .lt } });
        try self.push(.{ .plop3 = .{ .pd0 = 2, .pa = sass.PredArg.of(2), .pb = sass.PredArg.of(3), .pc = sass.PredArg.of(4), .lut = 0x80 } });

        inline for (0..2) |_| {
            try self.push(.{ .dfma = .{ .guard = sass.Guard.ifTrue(2), .dst = e, .ra = neg_b, .rb = y, .rc = one } });
            try self.push(.{ .dfma = .{ .guard = sass.Guard.ifTrue(2), .dst = e, .ra = e, .rb = e, .rc = e } });
            try self.push(.{ .dfma = .{ .guard = sass.Guard.ifTrue(2), .dst = y, .ra = y, .rb = e, .rc = y } });
        }
        try self.push(.{ .dmul = .{ .dst = q, .ra = a_s, .rb = y } });
        try self.push(.{ .mov_reg = .{ .dst = abs_tmp, .src = a_s } });
        try self.push(.{ .lop3_imm = .{ .dst = abs_tmp + 1, .ra = a_s + 1, .imm = 0x7fff_ffff, .lut = 0xc0 } });
        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = abs_tmp, .rb = zero, .cmp = .gt } });
        try self.push(.{ .dsetp = .{ .pd0 = 4, .ra = abs_tmp, .rb = inf, .cmp = .lt } });
        try self.push(.{ .plop3 = .{ .pd0 = 2, .pa = sass.PredArg.of(2), .pb = sass.PredArg.of(3), .pc = sass.PredArg.of(4), .lut = 0x80 } });
        try self.push(.{ .mov_reg = .{ .dst = abs_tmp, .src = q } });
        try self.push(.{ .lop3_imm = .{ .dst = abs_tmp + 1, .ra = q + 1, .imm = 0x7fff_ffff, .lut = 0xc0 } });
        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = abs_tmp, .rb = inf, .cmp = .lt } });
        try self.push(.{ .plop3 = .{ .pd0 = 2, .pa = sass.PredArg.of(2), .pb = sass.PredArg.of(3), .lut = 0xc0 } });
        try self.push(.{ .dfma = .{ .guard = sass.Guard.ifTrue(2), .dst = r, .ra = q, .rb = neg_b, .rc = a_s } });
        try self.push(.{ .dfma = .{ .guard = sass.Guard.ifTrue(2), .dst = q, .ra = r, .rb = y, .rc = q } });
        try self.push(.{ .mov_reg = .{ .dst = dst, .src = q } });
        try self.push(.{ .mov_reg = .{ .dst = dst + 1, .src = q + 1 } });
    }

    fn emitF64Sqrt(self: *Emitter, dst: sass.Reg, x: sass.Reg) abi.Error!void {
        const x_s = try self.alloc2();
        defer self.regs.free2(x_s);
        const post = try self.alloc2();
        defer self.regs.free2(post);
        const y = try self.alloc2();
        defer self.regs.free2(y);
        const half = try self.alloc2();
        defer self.regs.free2(half);
        const three_halves = try self.alloc2();
        defer self.regs.free2(three_halves);
        const neg_half_x = try self.alloc2();
        defer self.regs.free2(neg_half_x);
        const t = try self.alloc2();
        defer self.regs.free2(t);
        const s = try self.alloc2();
        defer self.regs.free2(s);
        const neg_s = try self.alloc2();
        defer self.regs.free2(neg_s);
        const d = try self.alloc2();
        defer self.regs.free2(d);
        const zero = try self.alloc2();
        defer self.regs.free2(zero);
        const inf = try self.alloc2();
        defer self.regs.free2(inf);

        try self.emitMovImm64(zero, 0);
        try self.emitMovImm64(half, f64Pow2Bits(-1));
        try self.emitMovImm64(three_halves, @bitCast(@as(f64, 1.5)));
        try self.emitMovImm64(inf, @bitCast(std.math.inf(f64)));

        try self.push(.{ .dsetp = .{ .pd0 = 2, .ra = x, .rb = zero, .cmp = .gt } });
        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = x, .rb = inf, .cmp = .lt } });
        try self.push(.{ .plop3 = .{ .pd0 = 2, .pa = sass.PredArg.of(2), .pb = sass.PredArg.of(3), .lut = 0xc0 } });

        try self.emitMovImm64(t, f64Pow2Bits(0));
        try self.emitMovImm64(post, f64Pow2Bits(0));
        try self.emitMovImm64(d, f64Pow2Bits(-900));
        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = x, .rb = d, .cmp = .lt, .pc = sass.PredArg.of(2) } });
        try self.emitMovImm64(s, f64Pow2Bits(104));
        try self.push(.{ .sel_reg = .{ .dst = t, .ra = s, .rb = t, .pred = sass.PredArg.of(3) } });
        try self.push(.{ .sel_reg = .{ .dst = t + 1, .ra = s + 1, .rb = t + 1, .pred = sass.PredArg.of(3) } });
        try self.emitMovImm64(s, f64Pow2Bits(-52));
        try self.push(.{ .sel_reg = .{ .dst = post, .ra = s, .rb = post, .pred = sass.PredArg.of(3) } });
        try self.push(.{ .sel_reg = .{ .dst = post + 1, .ra = s + 1, .rb = post + 1, .pred = sass.PredArg.of(3) } });

        try self.emitMovImm64(d, f64Pow2Bits(900));
        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = x, .rb = d, .cmp = .gt, .pc = sass.PredArg.of(2) } });
        try self.emitMovImm64(s, f64Pow2Bits(-104));
        try self.push(.{ .sel_reg = .{ .dst = t, .ra = s, .rb = t, .pred = sass.PredArg.of(3) } });
        try self.push(.{ .sel_reg = .{ .dst = t + 1, .ra = s + 1, .rb = t + 1, .pred = sass.PredArg.of(3) } });
        try self.emitMovImm64(s, f64Pow2Bits(52));
        try self.push(.{ .sel_reg = .{ .dst = post, .ra = s, .rb = post, .pred = sass.PredArg.of(3) } });
        try self.push(.{ .sel_reg = .{ .dst = post + 1, .ra = s + 1, .rb = post + 1, .pred = sass.PredArg.of(3) } });

        try self.push(.{ .dmul = .{ .dst = x_s, .ra = x, .rb = t } });

        try self.push(.{ .mov_imm = .{ .dst = y, .imm = 0 } });
        try self.push(.{ .mufu = .{ .dst = y + 1, .src = x_s + 1, .op = .rsq64h } });

        try self.push(.{ .dmul = .{ .guard = sass.Guard.ifTrue(2), .dst = neg_half_x, .ra = x_s, .rb = half } });
        try self.push(.{ .lop3_imm = .{ .guard = sass.Guard.ifTrue(2), .dst = neg_half_x + 1, .ra = neg_half_x + 1, .imm = 0x8000_0000, .lut = 0x3c } });
        inline for (0..3) |_| {
            try self.push(.{ .dmul = .{ .guard = sass.Guard.ifTrue(2), .dst = t, .ra = y, .rb = y } });
            try self.push(.{ .dfma = .{ .guard = sass.Guard.ifTrue(2), .dst = t, .ra = neg_half_x, .rb = t, .rc = three_halves } });
            try self.push(.{ .dmul = .{ .guard = sass.Guard.ifTrue(2), .dst = y, .ra = y, .rb = t } });
        }
        try self.push(.{ .dmul = .{ .guard = sass.Guard.ifTrue(2), .dst = s, .ra = x_s, .rb = y } });
        try self.push(.{ .dmul = .{ .guard = sass.Guard.ifTrue(2), .dst = t, .ra = half, .rb = y } });
        try self.push(.{ .mov_reg = .{ .guard = sass.Guard.ifTrue(2), .dst = neg_s, .src = s } });
        try self.push(.{ .lop3_imm = .{ .guard = sass.Guard.ifTrue(2), .dst = neg_s + 1, .ra = s + 1, .imm = 0x8000_0000, .lut = 0x3c } });
        try self.push(.{ .dfma = .{ .guard = sass.Guard.ifTrue(2), .dst = d, .ra = s, .rb = neg_s, .rc = x_s } });
        try self.push(.{ .dfma = .{ .guard = sass.Guard.ifTrue(2), .dst = s, .ra = t, .rb = d, .rc = s } });
        try self.push(.{ .dmul = .{ .guard = sass.Guard.ifTrue(2), .dst = s, .ra = s, .rb = post } });

        try self.push(.{ .dsetp = .{ .pd0 = 3, .ra = x, .rb = zero, .cmp = .eq } });
        try self.push(.{ .dsetp = .{ .pd0 = 4, .ra = x, .rb = inf, .cmp = .eq } });
        try self.push(.{ .plop3 = .{ .pd0 = 3, .pa = sass.PredArg.of(3), .pb = sass.PredArg.of(4), .lut = 0xfc } });
        const nan_bits = dialects.arith.canonicalNanBits(.f64);
        try self.emitMovImm64(dst, nan_bits);
        try self.push(.{ .sel_reg = .{ .dst = dst, .ra = x, .rb = dst, .pred = sass.PredArg.of(3) } });
        try self.push(.{ .sel_reg = .{ .dst = dst + 1, .ra = x + 1, .rb = dst + 1, .pred = sass.PredArg.of(3) } });
        try self.push(.{ .sel_reg = .{ .dst = dst, .ra = s, .rb = dst, .pred = sass.PredArg.of(2) } });
        try self.push(.{ .sel_reg = .{ .dst = dst + 1, .ra = s + 1, .rb = dst + 1, .pred = sass.PredArg.of(2) } });
    }

    fn emitDiv(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitDivOrRem(op, false);
    }

    fn emitRem(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitDivOrRem(op, true);
    }

    fn emitDivOrRem(self: *Emitter, op: *ir.Operation, want_rem: bool) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .u32 => {
                const out = try self.emitUnsignedDivRem32(try self.asU32(lhs), try self.asU32(rhs), want_rem);
                try self.bind(result, .{ .u32 = out });
            },
            .i32 => {
                const a = try self.asU32(lhs);
                const b = try self.asU32(rhs);
                const ua = try self.alloc1();
                defer self.regs.free1(ua);
                const ub = try self.alloc1();
                defer self.regs.free1(ub);
                try self.push(.{ .iabs = .{ .dst = ua, .src = a } });
                try self.push(.{ .iabs = .{ .dst = ub, .src = b } });
                const mag = try self.emitUnsignedDivRem32(ua, ub, want_rem);
                if (want_rem) {
                    try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = a, .imm = 0, .cmp = .lt, .signed = true } });
                } else {
                    const x = try self.alloc1();
                    defer self.regs.free1(x);
                    try self.push(.{ .lop3_reg = .{ .dst = x, .ra = a, .rb = b, .lut = 0x3c } });
                    try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = x, .imm = 0, .cmp = .lt, .signed = true } });
                }
                try self.push(.{ .iadd3_reg = .{ .guard = sass.Guard.ifTrue(0), .dst = mag, .ra = sass.rz, .rb = mag, .neg_rb = true } });
                try self.bind(result, .{ .s32 = mag });
            },
            .u64 => {
                const out = try self.emitUnsignedDivRem64(try self.asU64(lhs), try self.asU64(rhs), want_rem);
                try self.bind(result, .{ .u64 = out });
            },
            .i64 => {
                const a = try self.asU64(lhs);
                const b = try self.asU64(rhs);
                const ua = try self.alloc2();
                defer self.regs.free2(ua);
                const ub = try self.alloc2();
                defer self.regs.free2(ub);
                try self.emitAbs64(ua, a);
                try self.emitAbs64(ub, b);
                const mag = try self.emitUnsignedDivRem64(ua, ub, want_rem);
                const neg = try self.alloc2();
                defer self.regs.free2(neg);
                const zero = try self.alloc2();
                defer self.regs.free2(zero);
                try self.emitMovImm64(zero, 0);
                try self.emitSub64(neg, zero, mag);
                if (want_rem) {
                    try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = a + 1, .imm = 0, .cmp = .lt, .signed = true } });
                } else {
                    const x = try self.alloc1();
                    defer self.regs.free1(x);
                    try self.push(.{ .lop3_reg = .{ .dst = x, .ra = a + 1, .rb = b + 1, .lut = 0x3c } });
                    try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = x, .imm = 0, .cmp = .lt, .signed = true } });
                }
                try self.push(.{ .sel_reg = .{ .dst = mag, .ra = neg, .rb = mag, .pred = sass.PredArg.of(0) } });
                try self.push(.{ .sel_reg = .{ .dst = mag + 1, .ra = neg + 1, .rb = mag + 1, .pred = sass.PredArg.of(0) } });
                try self.bind(result, .{ .i64 = mag });
            },
            .f32 => {
                if (want_rem) return self.refuseOp(op.name.name, "f32_rem");
                const a = try self.asF32(lhs);
                const b = try self.asF32(rhs);
                const out = try self.alloc1();
                if (op.getContext().arithmetic_policy.division == .approximate) {
                    const rcp = try self.alloc1();
                    defer self.regs.free1(rcp);
                    try self.push(.{ .mufu = .{ .dst = rcp, .src = b, .op = .rcp } });
                    try self.push(.{ .fmul_reg = .{ .dst = out, .ra = a, .rb = rcp } });
                } else {
                    const da = try self.alloc2();
                    defer self.regs.free2(da);
                    const db = try self.alloc2();
                    defer self.regs.free2(db);
                    const dq = try self.alloc2();
                    defer self.regs.free2(dq);
                    try self.push(.{ .f2f = .{ .dst = da, .src = a, .src_width = .f32, .dst_width = .f64 } });
                    try self.push(.{ .f2f = .{ .dst = db, .src = b, .src_width = .f32, .dst_width = .f64 } });
                    try self.emitF64Div(dq, da, db);
                    try self.push(.{ .f2f = .{ .dst = out, .src = dq, .src_width = .f64, .dst_width = .f32 } });
                }
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                if (want_rem) return self.refuseOp(op.name.name, "f64_rem");
                const out = try self.alloc2();
                try self.emitF64Div(out, try self.asF64(lhs), try self.asF64(rhs));
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitAbs64(self: *Emitter, dst: sass.Reg, src: sass.Reg) abi.Error!void {
        const neg = try self.alloc2();
        defer self.regs.free2(neg);
        const zero = try self.alloc2();
        defer self.regs.free2(zero);
        try self.emitMovImm64(zero, 0);
        try self.emitSub64(neg, zero, src);
        try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = src + 1, .imm = 0, .cmp = .lt, .signed = true } });
        try self.push(.{ .sel_reg = .{ .dst = dst, .ra = neg, .rb = src, .pred = sass.PredArg.of(0) } });
        try self.push(.{ .sel_reg = .{ .dst = dst + 1, .ra = neg + 1, .rb = src + 1, .pred = sass.PredArg.of(0) } });
    }

    fn emitNeg(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .iadd3_reg = .{ .dst = out, .ra = sass.rz, .rb = try self.asU32(input), .neg_rb = true } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64, .i64 => {
                const out = try self.alloc2();
                const zero = try self.alloc2();
                defer self.regs.free2(zero);
                try self.emitMovImm64(zero, 0);
                try self.emitSub64(out, zero, try self.asU64(input));
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .lop3_imm = .{ .dst = out, .ra = try self.asF32(input), .imm = 0x8000_0000, .lut = 0x3c } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const s = try self.asF64(input);
                const out = try self.alloc2();
                try self.push(.{ .mov_reg = .{ .dst = out, .src = s } });
                try self.push(.{ .lop3_imm = .{ .dst = out + 1, .ra = s + 1, .imm = 0x8000_0000, .lut = 0x3c } });
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitAbs(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .iabs = .{ .dst = out, .src = try self.asU32(input) } });
                try self.bind(result, .{ .s32 = out });
            },
            .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .mov_reg = .{ .dst = out, .src = try self.asU32(input) } });
                try self.bind(result, .{ .u32 = out });
            },
            .i64 => {
                const out = try self.alloc2();
                try self.emitAbs64(out, try self.asU64(input));
                try self.bind(result, .{ .i64 = out });
            },
            .u64 => {
                const s = try self.asU64(input);
                const out = try self.alloc2();
                try self.push(.{ .mov_reg = .{ .dst = out, .src = s } });
                try self.push(.{ .mov_reg = .{ .dst = out + 1, .src = s + 1 } });
                try self.bind(result, .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .lop3_imm = .{ .dst = out, .ra = try self.asF32(input), .imm = 0x7fff_ffff, .lut = 0xc0 } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const s = try self.asF64(input);
                const out = try self.alloc2();
                try self.push(.{ .mov_reg = .{ .dst = out, .src = s } });
                try self.push(.{ .lop3_imm = .{ .dst = out + 1, .ra = s + 1, .imm = 0x7fff_ffff, .lut = 0xc0 } });
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitMinMax64(self: *Emitter, dst: sass.Reg, a: sass.Reg, b: sass.Reg, signed: bool, is_max: bool) abi.Error!void {
        try self.emitInt64Cmp(0, a, b, if (is_max) .gt else .lt, signed);
        try self.push(.{ .sel_reg = .{ .dst = dst, .ra = a, .rb = b, .pred = sass.PredArg.of(0) } });
        try self.push(.{ .sel_reg = .{ .dst = dst + 1, .ra = a + 1, .rb = b + 1, .pred = sass.PredArg.of(0) } });
    }

    fn emitMin(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitMinOrMax(op, false);
    }

    fn emitMax(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitMinOrMax(op, true);
    }

    fn emitMinOrMax(self: *Emitter, op: *ir.Operation, is_max: bool) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .imnmx = .{ .dst = out, .ra = try self.asU32(lhs), .rb = try self.asU32(rhs), .signed = kind == .i32, .is_max = is_max } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64, .i64 => {
                const out = try self.alloc2();
                try self.emitMinMax64(out, try self.asU64(lhs), try self.asU64(rhs), kind == .i64, is_max);
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .fmnmx = .{ .dst = out, .ra = try self.asF32(lhs), .rb = try self.asF32(rhs), .is_max = is_max } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.emitF64MinMax(out, try self.asF64(lhs), try self.asF64(rhs), is_max);
                try self.emitF64CanonicalNan(out);
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitAnd(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitBitwiseLut(op, 0xc0);
    }

    fn emitOr(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitBitwiseLut(op, 0xfc);
    }

    fn emitXor(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitBitwiseLut(op, 0x3c);
    }

    fn emitBitwiseLut(self: *Emitter, op: *ir.Operation, lut: u8) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .bool => {
                const out = try self.alloc1();
                try self.push(.{ .lop3_reg = .{ .dst = out, .ra = try self.asBool(lhs), .rb = try self.asBool(rhs), .lut = lut } });
                try self.bind(result, .{ .bool_reg = out });
            },
            .i8, .i16, .i32, .u8, .u16, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .lop3_reg = .{ .dst = out, .ra = try self.asU32(lhs), .rb = try self.asU32(rhs), .lut = lut } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const a = try self.asU64(lhs);
                const b = try self.asU64(rhs);
                const out = try self.alloc2();
                try self.push(.{ .lop3_reg = .{ .dst = out, .ra = a, .rb = b, .lut = lut } });
                try self.push(.{ .lop3_reg = .{ .dst = out + 1, .ra = a + 1, .rb = b + 1, .lut = lut } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitNot(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .bool => {
                const out = try self.alloc1();
                try self.push(.{ .lop3_imm = .{ .dst = out, .ra = try self.asBool(input), .imm = 1, .lut = 0x3c } });
                try self.bind(result, .{ .bool_reg = out });
            },
            .i8, .i16, .i32, .u8, .u16, .u32 => {
                const out = try self.alloc1();
                try self.push(.{ .lop3_reg = .{ .dst = out, .ra = sass.rz, .rb = try self.asU32(input), .lut = 0x33 } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const a = try self.asU64(input);
                const out = try self.alloc2();
                try self.push(.{ .lop3_reg = .{ .dst = out, .ra = sass.rz, .rb = a, .lut = 0x33 } });
                try self.push(.{ .lop3_reg = .{ .dst = out + 1, .ra = sass.rz, .rb = a + 1, .lut = 0x33 } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitPopCount(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .i8, .i16, .i32, .u8, .u16, .u32 => {
                const raw = try self.asU32(input);
                const out = try self.alloc1();
                if (gpu_layout.narrowIntegerBits(kind)) |bits| {
                    const masked = try self.narrowRegister(raw, bits, false);
                    defer self.regs.free1(masked);
                    try self.push(.{ .popc = .{ .dst = out, .src = masked } });
                } else {
                    try self.push(.{ .popc = .{ .dst = out, .src = raw } });
                }
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const a = try self.asU64(input);
                const c0 = try self.alloc1();
                defer self.regs.free1(c0);
                const c1 = try self.alloc1();
                defer self.regs.free1(c1);
                const out = try self.alloc2();
                try self.push(.{ .popc = .{ .dst = c0, .src = a } });
                try self.push(.{ .popc = .{ .dst = c1, .src = a + 1 } });
                try self.push(.{ .iadd3_reg = .{ .dst = out, .ra = c0, .rb = c1 } });
                try self.push(.{ .mov_reg = .{ .dst = out + 1, .src = sass.rz } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitShl(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitShiftOp(op, .shl);
    }

    fn emitShr(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitShiftOp(op, .shr_s);
    }

    fn emitUshr(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitShiftOp(op, .shr_u);
    }

    const ShiftKind = enum { shl, shr_s, shr_u };

    fn emitShiftOp(self: *Emitter, op: *ir.Operation, shift_kind: ShiftKind) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .i8, .u8, .i16, .u16, .i32, .u32 => {
                const raw = try self.asU32(try self.require(op.operands.items[0].value));
                const width = if (shift_kind == .shl) null else gpu_layout.narrowIntegerBits(kind);
                const narrowed = if (width) |bits| try self.narrowRegister(raw, bits, shift_kind == .shr_s) else null;
                defer if (narrowed) |r| self.regs.free1(r);
                const val = narrowed orelse raw;
                const sh = try self.asU32(try self.require(op.operands.items[1].value));
                const out = try self.alloc1();
                switch (shift_kind) {
                    .shl => try self.push(.{ .shf_reg = .{ .dst = out, .ra = val, .shift = sh, .rc = sass.rz, .mode = .l_u32 } }),
                    .shr_s => try self.push(.{ .shf_reg = .{ .dst = out, .ra = sass.rz, .shift = sh, .rc = val, .mode = .r_s32_hi } }),
                    .shr_u => try self.push(.{ .shf_reg = .{ .dst = out, .ra = sass.rz, .shift = sh, .rc = val, .mode = .r_u32_hi } }),
                }
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const a = try self.asU64(try self.require(op.operands.items[0].value));
                const sh64 = try self.asU64(try self.require(op.operands.items[1].value));
                const out = try self.alloc2();
                switch (shift_kind) {
                    .shl => {
                        try self.push(.{ .shf_reg = .{ .dst = out + 1, .ra = a, .shift = sh64, .rc = a + 1, .mode = .l_u64_hi } });
                        try self.push(.{ .shf_reg = .{ .dst = out, .ra = a, .shift = sh64, .rc = sass.rz, .mode = .l_u32 } });
                    },
                    .shr_u => {
                        try self.push(.{ .shf_reg = .{ .dst = out, .ra = a, .shift = sh64, .rc = a + 1, .mode = .r_u64 } });
                        try self.push(.{ .shf_reg = .{ .dst = out + 1, .ra = sass.rz, .shift = sh64, .rc = a + 1, .mode = .r_u32_hi } });
                    },
                    .shr_s => {
                        try self.push(.{ .shf_reg = .{ .dst = out, .ra = a, .shift = sh64, .rc = a + 1, .mode = .r_s64 } });
                        try self.push(.{ .shf_reg = .{ .dst = out + 1, .ra = sass.rz, .shift = sh64, .rc = a + 1, .mode = .r_s32_hi } });
                    },
                }
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    pub fn emitInt64Cmp(self: *Emitter, pred_dst: sass.Pred, a: sass.Reg, b: sass.Reg, cmp: sass.IntCmp, signed: bool) abi.Error!void {
        switch (cmp) {
            .eq => {
                try self.push(.{ .isetp_reg = .{ .pd0 = pred_dst, .ra = a, .rb = b, .cmp = .eq, .signed = false } });
                try self.push(.{ .isetp_reg = .{ .pd0 = pred_dst, .ra = a + 1, .rb = b + 1, .cmp = .eq, .signed = false, .bool_op = .@"and", .pc = sass.PredArg.of(pred_dst) } });
            },
            .ne => {
                try self.push(.{ .isetp_reg = .{ .pd0 = pred_dst, .ra = a, .rb = b, .cmp = .ne, .signed = false } });
                try self.push(.{ .isetp_reg = .{ .pd0 = pred_dst, .ra = a + 1, .rb = b + 1, .cmp = .ne, .signed = false, .bool_op = .@"or", .pc = sass.PredArg.of(pred_dst) } });
            },
            else => {
                try self.push(.{ .isetp_reg = .{ .pd0 = pred_dst, .ra = a, .rb = b, .cmp = cmp, .signed = false } });
                try self.push(.{ .isetp_reg = .{ .pd0 = pred_dst, .ra = a + 1, .rb = b + 1, .cmp = cmp, .signed = signed, .ex = sass.PredArg.of(pred_dst) } });
            },
        }
    }

    fn emitCompare(self: *Emitter, op: ArithDialect.CmpOp) abi.Error!void {
        const result = op.getResult();
        var lhs = try self.require(op.op.operands.items[0].value);
        var rhs = try self.require(op.op.operands.items[1].value);
        const pred = op.getPredicate() orelse return error.InvalidArtifact;
        const operand_kind = try scalarKind(self, op.op.operands.items[0].value.type, op.op.name.name);

        var tmp_l: ?sass.Reg = null;
        var tmp_r: ?sass.Reg = null;
        defer if (tmp_l) |r| self.regs.free1(r);
        defer if (tmp_r) |r| self.regs.free1(r);

        if (gpu_layout.narrowIntegerBits(operand_kind)) |width| {
            const unsigned = dialects.arith.predicate.unsignedOrder(pred, operand_kind) orelse
                (operand_kind == .u8 or operand_kind == .u16);
            tmp_l = try self.narrowRegister(try self.asU32(lhs), width, !unsigned);
            tmp_r = try self.narrowRegister(try self.asU32(rhs), width, !unsigned);
            lhs = .{ .u32 = tmp_l.? };
            rhs = .{ .u32 = tmp_r.? };
        }

        var cmp_kind = try computeKind(self, op.op.operands.items[0].value.type, op.op.name.name);
        if (dialects.arith.predicate.unsignedOrder(pred, cmp_kind)) |unsigned| {
            cmp_kind = switch (cmp_kind) {
                .i32, .u32 => if (unsigned) .u32 else .i32,
                .i64, .u64 => if (unsigned) .u64 else .i64,
                else => return self.refuseType(op.op.name.name, @tagName(cmp_kind)),
            };
        }

        switch (cmp_kind) {
            .u32, .i32 => try self.push(.{ .isetp_reg = .{
                .pd0 = 0,
                .ra = try self.asU32(lhs),
                .rb = try self.asU32(rhs),
                .cmp = sassIntCmp(pred),
                .signed = cmp_kind == .i32,
            } }),
            .u64, .i64 => try self.emitInt64Cmp(0, try self.asU64(lhs), try self.asU64(rhs), sassIntCmp(pred), cmp_kind == .i64),
            .f32 => try self.push(.{ .fsetp_reg = .{
                .pd0 = 0,
                .ra = try self.asF32(lhs),
                .rb = try self.asF32(rhs),
                .cmp = sassFloatCmp(pred),
            } }),
            .f64 => try self.push(.{ .dsetp = .{
                .pd0 = 0,
                .ra = try self.asF64(lhs),
                .rb = try self.asF64(rhs),
                .cmp = sassDoubleCmp(pred),
            } }),
            else => return self.refuseType(op.op.name.name, @tagName(cmp_kind)),
        }
        const out = try self.alloc1();
        try self.emitPredToBoolReg(0, out);
        try self.bind(result, .{ .bool_reg = out });
    }

    fn emitSelect(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const cond_reg = try self.asBool(try self.require(op.operands.items[0].value));
        const t_val = try self.require(op.operands.items[1].value);
        const f_val = try self.require(op.operands.items[2].value);
        try self.emitBoolRegToPred(cond_reg, 0);

        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .bool => {
                const out = try self.alloc1();
                try self.push(.{ .sel_reg = .{ .dst = out, .ra = try self.asBool(t_val), .rb = try self.asBool(f_val), .pred = sass.PredArg.of(0) } });
                try self.bind(result, .{ .bool_reg = out });
            },
            .u32, .i32 => {
                const out = try self.alloc1();
                try self.push(.{ .sel_reg = .{ .dst = out, .ra = try self.asU32(t_val), .rb = try self.asU32(f_val), .pred = sass.PredArg.of(0) } });
                try self.bind(result, intValueForKind(kind, out));
            },
            .u64, .i64 => {
                const a = try self.asU64(t_val);
                const b = try self.asU64(f_val);
                const out = try self.alloc2();
                try self.push(.{ .sel_reg = .{ .dst = out, .ra = a, .rb = b, .pred = sass.PredArg.of(0) } });
                try self.push(.{ .sel_reg = .{ .dst = out + 1, .ra = a + 1, .rb = b + 1, .pred = sass.PredArg.of(0) } });
                try self.bind(result, if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .sel_reg = .{ .dst = out, .ra = try self.asF32(t_val), .rb = try self.asF32(f_val), .pred = sass.PredArg.of(0) } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const a = try self.asF64(t_val);
                const b = try self.asF64(f_val);
                const out = try self.alloc2();
                try self.push(.{ .sel_reg = .{ .dst = out, .ra = a, .rb = b, .pred = sass.PredArg.of(0) } });
                try self.push(.{ .sel_reg = .{ .dst = out + 1, .ra = a + 1, .rb = b + 1, .pred = sass.PredArg.of(0) } });
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitCast(self: *Emitter, op: ArithDialect.CastOp) abi.Error!void {
        const input = try self.require(op.getInput());
        const source_kind = try scalarKind(self, op.getInput().type, op.op.name.name);
        const result = op.getResult();
        const raw_dst_kind = try scalarKind(self, result.type, op.op.name.name);
        if (nvptx.ptx.narrowConversionRefusal(source_kind, raw_dst_kind)) |reason| {
            return self.refuseType(op.op.name.name, reason);
        }
        const dst_kind = try computeKind(self, result.type, op.op.name.name);
        switch (dst_kind) {
            .u32, .i32 => {
                const out = try self.alloc1();
                switch (input) {
                    .u32, .s32 => |r| try self.push(.{ .mov_reg = .{ .dst = out, .src = r } }),
                    .u64, .i64 => |r| try self.push(.{ .mov_reg = .{ .dst = out, .src = r } }),
                    .bool_reg => |r| try self.push(.{ .mov_reg = .{ .dst = out, .src = r } }),
                    .f32 => |r| try self.push(.{ .f2i = .{ .dst = out, .src = r, .src_width = .f32, .dst_kind = if (dst_kind == .i32) .s32 else .u32, .round = .trunc } }),
                    .f64 => |r| try self.push(.{ .f2i = .{ .dst = out, .src = r, .src_width = .f64, .dst_kind = if (dst_kind == .i32) .s32 else .u32, .round = .trunc } }),
                    else => return self.refuseType(op.op.name.name, "cast_to_32"),
                }
                try self.bind(result, intValueForKind(dst_kind, out));
            },
            .u64, .i64 => {
                const out = try self.alloc2();
                switch (input) {
                    .s32 => |r| {
                        try self.push(.{ .mov_reg = .{ .dst = out, .src = r } });
                        try self.push(.{ .shf_imm = .{ .dst = out + 1, .ra = sass.rz, .shift = 31, .rc = r, .mode = .r_s32_hi } });
                    },
                    .u32, .bool_reg => |r| {
                        try self.push(.{ .mov_reg = .{ .dst = out, .src = r } });
                        try self.push(.{ .mov_reg = .{ .dst = out + 1, .src = sass.rz } });
                    },
                    .u64, .i64 => |r| {
                        try self.push(.{ .mov_reg = .{ .dst = out, .src = r } });
                        try self.push(.{ .mov_reg = .{ .dst = out + 1, .src = r + 1 } });
                    },
                    .f32 => |r| try self.push(.{ .f2i = .{ .dst = out, .src = r, .src_width = .f32, .dst_kind = if (dst_kind == .i64) .s64 else .u64, .round = .trunc } }),
                    .f64 => |r| try self.push(.{ .f2i = .{ .dst = out, .src = r, .src_width = .f64, .dst_kind = if (dst_kind == .i64) .s64 else .u64, .round = .trunc } }),
                    else => return self.refuseType(op.op.name.name, "cast_to_64"),
                }
                try self.bind(result, if (dst_kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            .f32 => {
                const out = try self.alloc1();
                switch (input) {
                    .u32 => |r| try self.push(.{ .i2fp_f32 = .{ .dst = out, .src = r, .signed = false } }),
                    .s32 => |r| try self.push(.{ .i2fp_f32 = .{ .dst = out, .src = r, .signed = true } }),
                    .u64, .i64 => |r| try self.push(.{ .i2f = .{ .dst = out, .src = r, .src_kind = if (source_kind == .i64) .s64 else .u64, .dst_width = .f32 } }),
                    .f32 => |r| try self.push(.{ .mov_reg = .{ .dst = out, .src = r } }),
                    .f64 => |r| try self.push(.{ .f2f = .{ .dst = out, .src = r, .src_width = .f64, .dst_width = .f32 } }),
                    else => return self.refuseType(op.op.name.name, "cast_to_f32"),
                }
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                switch (input) {
                    .u32 => |r| try self.push(.{ .i2f = .{ .dst = out, .src = r, .src_kind = .u32, .dst_width = .f64 } }),
                    .s32 => |r| try self.push(.{ .i2f = .{ .dst = out, .src = r, .src_kind = .s32, .dst_width = .f64 } }),
                    .u64, .i64 => |r| try self.push(.{ .i2f = .{ .dst = out, .src = r, .src_kind = if (source_kind == .i64) .s64 else .u64, .dst_width = .f64 } }),
                    .f32 => |r| try self.push(.{ .f2f = .{ .dst = out, .src = r, .src_width = .f32, .dst_width = .f64 } }),
                    .f64 => |r| {
                        try self.push(.{ .mov_reg = .{ .dst = out, .src = r } });
                        try self.push(.{ .mov_reg = .{ .dst = out + 1, .src = r + 1 } });
                    },
                    else => return self.refuseType(op.op.name.name, "cast_to_f64"),
                }
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.op.name.name, @tagName(dst_kind)),
        }
    }

    fn emitBitcast(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try scalarKind(self, result.type, op.name.name);
        switch (kind) {
            .i8, .i16, .i32, .u8, .u16, .u32, .f32 => {
                const src = switch (input) {
                    .u32, .s32, .f32 => |r| r,
                    else => return self.refuseType(op.name.name, "bitcast_32"),
                };
                const out = try self.alloc1();
                try self.push(.{ .mov_reg = .{ .dst = out, .src = src } });
                try self.bind(result, if (kind == .f32) .{ .f32 = out } else intValueForKind(kind, out));
            },
            .i64, .u64, .f64 => {
                const src = switch (input) {
                    .u64, .i64, .f64 => |r| r,
                    else => return self.refuseType(op.name.name, "bitcast_64"),
                };
                const out = try self.alloc2();
                try self.push(.{ .mov_reg = .{ .dst = out, .src = src } });
                try self.push(.{ .mov_reg = .{ .dst = out + 1, .src = src + 1 } });
                try self.bind(result, if (kind == .f64) .{ .f64 = out } else if (kind == .i64) .{ .i64 = out } else .{ .u64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitFma(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const a = try self.require(op.operands.items[0].value);
        const b = try self.require(op.operands.items[1].value);
        const c = try self.require(op.operands.items[2].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .ffma_reg = .{ .dst = out, .ra = try self.asF32(a), .rb = try self.asF32(b), .rc = try self.asF32(c) } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.push(.{ .dfma = .{ .dst = out, .ra = try self.asF64(a), .rb = try self.asF64(b), .rc = try self.asF64(c) } });
                try self.emitF64CanonicalNan(out);
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitSqrt(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .f32 => {
                const x = try self.asF32(input);
                const out = try self.alloc1();
                if (op.getContext().arithmetic_policy.square_root == .approximate) {
                    try self.push(.{ .mufu = .{ .dst = out, .src = x, .op = .sqrt } });
                } else {
                    const dx = try self.alloc2();
                    defer self.regs.free2(dx);
                    const ds = try self.alloc2();
                    defer self.regs.free2(ds);
                    try self.push(.{ .f2f = .{ .dst = dx, .src = x, .src_width = .f32, .dst_width = .f64 } });
                    try self.emitF64Sqrt(ds, dx);
                    try self.push(.{ .f2f = .{ .dst = out, .src = ds, .src_width = .f64, .dst_width = .f32 } });
                }
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.emitF64Sqrt(out, try self.asF64(input));
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitExp2(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try computeKind(self, result.type, op.name.name)) != .f32) {
            return self.refuseType(op.name.name, "requires_f32");
        }
        const x = try self.asF32(try self.require(op.operands.items[0].value));
        const adj = try self.alloc1();
        defer self.regs.free1(adj);
        const out = try self.alloc1();
        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = x, .imm_bits = @bitCast(@as(f32, -126.0)), .cmp = .geu } });
        try self.push(.{ .mov_reg = .{ .dst = adj, .src = x } });
        try self.push(.{ .fmul_imm = .{ .guard = sass.Guard.ifFalse(0), .dst = adj, .ra = x, .imm_bits = @bitCast(@as(f32, 0.5)) } });
        try self.push(.{ .mufu = .{ .dst = out, .src = adj, .op = .ex2 } });
        try self.push(.{ .fmul_reg = .{ .guard = sass.Guard.ifFalse(0), .dst = out, .ra = out, .rb = out } });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitLog2(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try computeKind(self, result.type, op.name.name)) != .f32) {
            return self.refuseType(op.name.name, "requires_f32");
        }
        const x = try self.asF32(try self.require(op.operands.items[0].value));
        const scaled = try self.alloc1();
        defer self.regs.free1(scaled);
        const chosen = try self.alloc1();
        defer self.regs.free1(chosen);
        const out = try self.alloc1();
        try self.push(.{ .fmul_imm = .{ .dst = scaled, .ra = x, .imm_bits = @bitCast(@as(f32, 0x1p24)) } });
        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = x, .imm_bits = 0x0080_0000, .cmp = .geu, .mod_ra = .{ .abs = true } } });
        try self.push(.{ .fsel_reg = .{ .dst = chosen, .ra = scaled, .rb = x, .pred = sass.PredArg.not(0) } });
        try self.push(.{ .mufu = .{ .dst = out, .src = chosen, .op = .lg2 } });
        try self.push(.{ .fadd_imm = .{ .guard = sass.Guard.ifFalse(0), .dst = out, .ra = out, .imm_bits = @bitCast(@as(f32, -24.0)) } });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitSin(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitF32Mufu(op, .sin, true);
    }

    fn emitCos(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitF32Mufu(op, .cos, true);
    }

    fn emitTanh(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try computeKind(self, result.type, op.name.name)) != .f32) {
            return self.refuseType(op.name.name, "f32_tanh_only");
        }
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const abs_x = try self.alloc1();
        defer self.regs.free1(abs_x);
        const clamped = try self.alloc1();
        defer self.regs.free1(clamped);
        const tmp = try self.alloc1();
        defer self.regs.free1(tmp);
        const sign = try self.alloc1();
        defer self.regs.free1(sign);
        const wide = try self.alloc2();
        defer self.regs.free2(wide);
        const y = try self.alloc2();
        defer self.regs.free2(y);
        const kf_biased = try self.alloc2();
        defer self.regs.free2(kf_biased);
        const kf = try self.alloc2();
        defer self.regs.free2(kf);
        const r = try self.alloc2();
        defer self.regs.free2(r);
        const poly = try self.alloc2();
        defer self.regs.free2(poly);
        const c64 = try self.alloc2();
        defer self.regs.free2(c64);
        const num = try self.alloc2();
        defer self.regs.free2(num);
        const den = try self.alloc2();
        defer self.regs.free2(den);
        const q = try self.alloc2();
        defer self.regs.free2(q);
        const out = try self.alloc1();

        try self.push(.{ .lop3_imm = .{ .dst = abs_x, .ra = input, .imm = 0x7fff_ffff, .lut = 0xc0 } });
        try self.push(.{ .mov_imm = .{ .dst = tmp, .imm = @bitCast(@as(f32, 10.0)) } });
        try self.push(.{ .fmnmx = .{ .dst = clamped, .ra = abs_x, .rb = tmp, .is_max = false } });
        try self.push(.{ .f2f = .{ .dst = wide, .src = clamped, .src_width = .f32, .dst_width = .f64 } });
        try self.emitMovImm64(c64, @bitCast(@as(f64, -2.0)));
        try self.push(.{ .dmul = .{ .dst = y, .ra = wide, .rb = c64 } });
        try self.emitMovImm64(c64, @bitCast(@as(f64, 1.0 / std.math.ln2)));
        try self.emitMovImm64(kf, @bitCast(@as(f64, 0x1.8p52)));
        try self.push(.{ .dfma = .{ .dst = kf_biased, .ra = y, .rb = c64, .rc = kf } });
        try self.emitMovImm64(c64, @bitCast(@as(f64, -0x1.8p52)));
        try self.push(.{ .dadd = .{ .dst = kf, .ra = kf_biased, .rb = c64 } });
        try self.emitMovImm64(c64, 0xbfe6_2e42_fefa_39ef);
        try self.push(.{ .dfma = .{ .dst = r, .ra = kf, .rb = c64, .rc = y } });
        try self.emitMovImm64(c64, 0xbc7a_bc9e_3b39_803f);
        try self.push(.{ .dfma = .{ .dst = r, .ra = kf, .rb = c64, .rc = r } });

        try self.emitMovImm64(poly, @bitCast(tanh_exp_coefficients[0]));
        for (tanh_exp_coefficients[1..]) |coef| {
            try self.emitMovImm64(c64, @bitCast(coef));
            try self.push(.{ .dfma = .{ .dst = poly, .ra = poly, .rb = r, .rc = c64 } });
        }

        try self.push(.{ .shf_imm = .{ .dst = tmp, .ra = kf_biased, .shift = 20, .rc = sass.rz, .mode = .l_u32 } });
        try self.push(.{ .iadd3_reg = .{ .dst = poly + 1, .ra = poly + 1, .rb = tmp } });
        try self.emitMovImm64(c64, @bitCast(@as(f64, 1.0)));
        try self.push(.{ .dadd = .{ .dst = num, .ra = c64, .rb = poly, .mod_rb = .{ .neg = true } } });
        try self.push(.{ .dadd = .{ .dst = den, .ra = c64, .rb = poly } });
        try self.emitF64Div(q, num, den);
        try self.push(.{ .f2f = .{ .dst = out, .src = q, .src_width = .f64, .dst_width = .f32 } });

        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = abs_x, .imm_bits = @bitCast(@as(f32, 0x1p-12)), .cmp = .lt } });
        try self.push(.{ .sel_reg = .{ .dst = out, .ra = abs_x, .rb = out, .pred = sass.PredArg.of(0) } });
        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = abs_x, .imm_bits = @bitCast(@as(f32, 10.0)), .cmp = .ge } });
        try self.push(.{ .sel_imm = .{ .dst = out, .ra = out, .imm = 0x3f80_0000, .pred = sass.PredArg.not(0) } });
        try self.push(.{ .lop3_imm = .{ .dst = sign, .ra = input, .imm = 0x8000_0000, .lut = 0xc0 } });
        try self.push(.{ .lop3_reg = .{ .dst = out, .ra = out, .rb = sign, .lut = 0xfc } });
        try self.push(.{ .fsetp_reg = .{ .pd0 = 0, .ra = input, .rb = input, .cmp = .nan } });
        try self.push(.{ .sel_imm = .{ .dst = out, .ra = out, .imm = @intCast(dialects.arith.canonicalNanBits(.f32)), .pred = sass.PredArg.not(0) } });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitTf32Round(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try computeKind(self, result.type, op.name.name)) != .f32) {
            return self.refuseType(op.name.name, "requires_f32");
        }
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const tmp = try self.alloc1();
        defer self.regs.free1(tmp);
        const out = try self.alloc1();

        try self.push(.{ .fsetp_imm = .{
            .pd0 = 0,
            .ra = input,
            .imm_bits = 0x7f80_0000,
            .cmp = .geu,
            .mod_ra = .{ .abs = true },
        } });
        try self.push(.{ .iadd3_imm = .{
            .dst = tmp,
            .ra = input,
            .imm = 0x1000,
        } });
        try self.push(.{ .sel_reg = .{
            .dst = tmp,
            .ra = tmp,
            .rb = input,
            .pred = sass.PredArg.not(0),
        } });
        try self.push(.{ .lop3_imm = .{
            .dst = out,
            .ra = tmp,
            .imm = 0xffff_e000,
            .lut = 0xc0,
        } });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitF32Mufu(self: *Emitter, op: *ir.Operation, mufu_op: sass.MufuOp, scale_turns: bool) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try computeKind(self, result.type, op.name.name)) != .f32) {
            return self.refuseType(op.name.name, "requires_f32");
        }
        const x = try self.asF32(try self.require(op.operands.items[0].value));
        const out = try self.alloc1();
        if (scale_turns) {
            const turns = try self.alloc1();
            defer self.regs.free1(turns);
            try self.push(.{ .fmul_imm = .{ .dst = turns, .ra = x, .imm_bits = 0x3e22_f983, .round = .rz } });
            try self.push(.{ .mufu = .{ .dst = out, .src = turns, .op = mufu_op } });
        } else {
            try self.push(.{ .mufu = .{ .dst = out, .src = x, .op = mufu_op } });
        }
        try self.bind(result, .{ .f32 = out });
    }

    fn emitF32Polynomial(self: *Emitter, coefficients: []const f32, at: sass.Reg) abi.Error!sass.Reg {
        const acc = try self.alloc1();
        const coef = try self.alloc1();
        defer self.regs.free1(coef);
        try self.push(.{ .mov_imm = .{ .dst = acc, .imm = @bitCast(coefficients[0]) } });
        for (coefficients[1..]) |c| {
            try self.push(.{ .mov_imm = .{ .dst = coef, .imm = @bitCast(c) } });
            try self.push(.{ .ffma_reg = .{ .dst = acc, .ra = acc, .rb = at, .rc = coef } });
        }
        return acc;
    }

    fn emitExp(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try computeKind(self, result.type, op.name.name);
        if (kind == .f64) {
            const input = try self.asF64(try self.require(op.operands.items[0].value));
            const table_offset = try self.ensureConst3Table(&self.exp_const3_offset, cubin_f64_math.exp_constants);
            const out = try self.alloc2();
            errdefer self.regs.free2(out);
            try cubin_f64_math.emitExp(self, input, out, table_offset);
            try self.bind(result, .{ .f64 = out });
            return;
        }
        if (kind != .f32) {
            return self.refuseType(op.name.name, @tagName(kind));
        }
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const c = try self.alloc1();
        defer self.regs.free1(c);
        const clamped = try self.alloc1();
        defer self.regs.free1(clamped);
        const multiple = try self.alloc1();
        defer self.regs.free1(multiple);
        const reduced = try self.alloc1();
        defer self.regs.free1(reduced);
        const integer = try self.alloc1();
        defer self.regs.free1(integer);
        const lower = try self.alloc1();
        defer self.regs.free1(lower);
        const upper = try self.alloc1();
        defer self.regs.free1(upper);
        const out = try self.alloc1();

        try self.push(.{ .mov_imm = .{ .dst = c, .imm = @bitCast(@as(f32, -105.0)) } });
        try self.push(.{ .fmnmx = .{ .dst = clamped, .ra = input, .rb = c, .is_max = true } });
        try self.push(.{ .mov_imm = .{ .dst = c, .imm = @bitCast(@as(f32, 90.0)) } });
        try self.push(.{ .fmnmx = .{ .dst = clamped, .ra = clamped, .rb = c, .is_max = false } });
        try self.push(.{ .mov_imm = .{ .dst = c, .imm = @bitCast(@as(f32, 0x1.8p23)) } });
        try self.push(.{ .ffma_imm = .{ .dst = multiple, .ra = clamped, .imm_bits = @bitCast(@as(f32, 0x1.715476p0)), .rc = c } });
        try self.push(.{ .fadd_imm = .{ .dst = multiple, .ra = multiple, .imm_bits = @bitCast(@as(f32, -0x1.8p23)) } });
        try self.push(.{ .ffma_imm = .{ .dst = reduced, .ra = multiple, .imm_bits = @bitCast(@as(f32, -0x1.62e430p-1)), .rc = clamped } });
        try self.push(.{ .ffma_imm = .{ .dst = reduced, .ra = multiple, .imm_bits = @bitCast(@as(f32, 0x1.05c610p-29)), .rc = reduced } });

        const poly = try self.emitF32Polynomial(&exp_coefficients, reduced);
        defer self.regs.free1(poly);

        try self.push(.{ .f2i = .{ .dst = integer, .src = multiple, .src_width = .f32, .dst_kind = .s32, .round = .trunc } });
        try self.push(.{ .shf_imm = .{ .dst = lower, .ra = sass.rz, .shift = 1, .rc = integer, .mode = .r_s32_hi } });
        try self.push(.{ .iadd3_reg = .{ .dst = upper, .ra = integer, .rb = lower, .neg_rb = true } });
        try self.push(.{ .iadd3_imm = .{ .dst = lower, .ra = lower, .imm = 127 } });
        try self.push(.{ .shf_imm = .{ .dst = lower, .ra = lower, .shift = 23, .rc = sass.rz, .mode = .l_u32 } });
        try self.push(.{ .iadd3_imm = .{ .dst = upper, .ra = upper, .imm = 127 } });
        try self.push(.{ .shf_imm = .{ .dst = upper, .ra = upper, .shift = 23, .rc = sass.rz, .mode = .l_u32 } });
        try self.push(.{ .fmul_reg = .{ .dst = out, .ra = poly, .rb = lower } });
        try self.push(.{ .fmul_reg = .{ .dst = out, .ra = out, .rb = upper } });
        try self.push(.{ .fsetp_reg = .{ .pd0 = 0, .ra = input, .rb = input, .cmp = .nan } });
        try self.push(.{ .sel_reg = .{ .dst = out, .ra = input, .rb = out, .pred = sass.PredArg.of(0) } });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitLog(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try computeKind(self, result.type, op.name.name);
        if (kind == .f64) {
            const input = try self.asF64(try self.require(op.operands.items[0].value));
            const table_offset = try self.ensureConst3Table(&self.log_const3_offset, cubin_f64_math.log_constants);
            const out = try self.alloc2();
            errdefer self.regs.free2(out);
            try cubin_f64_math.emitLog(self, input, out, table_offset);
            try self.bind(result, .{ .f64 = out });
            return;
        }
        if (kind != .f32) {
            return self.refuseType(op.name.name, @tagName(kind));
        }
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const normal = try self.alloc1();
        defer self.regs.free1(normal);
        const adjustment = try self.alloc1();
        defer self.regs.free1(adjustment);
        const offset = try self.alloc1();
        defer self.regs.free1(offset);
        const exp_bits = try self.alloc1();
        defer self.regs.free1(exp_bits);
        const sig = try self.alloc1();
        defer self.regs.free1(sig);
        const multiple = try self.alloc1();
        defer self.regs.free1(multiple);
        const fraction = try self.alloc1();
        defer self.regs.free1(fraction);
        const square = try self.alloc1();
        defer self.regs.free1(square);
        const out = try self.alloc1();

        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = input, .imm_bits = 0x0080_0000, .cmp = .lt } });
        try self.push(.{ .fmul_imm = .{ .dst = normal, .ra = input, .imm_bits = @bitCast(@as(f32, 0x1p23)) } });
        try self.push(.{ .sel_reg = .{ .dst = normal, .ra = normal, .rb = input, .pred = sass.PredArg.of(0) } });
        try self.push(.{ .mov_imm = .{ .dst = adjustment, .imm = @bitCast(@as(f32, -23.0)) } });
        try self.push(.{ .sel_imm = .{ .dst = adjustment, .ra = adjustment, .imm = 0, .pred = sass.PredArg.of(0) } });
        try self.push(.{ .iadd3_imm = .{ .dst = offset, .ra = normal, .imm = @bitCast(@as(i32, -1059760811)) } });
        try self.push(.{ .lop3_imm = .{ .dst = exp_bits, .ra = offset, .imm = 0xff80_0000, .lut = 0xc0 } });
        try self.push(.{ .iadd3_reg = .{ .dst = sig, .ra = normal, .rb = exp_bits, .neg_rb = true } });
        try self.push(.{ .shf_imm = .{ .dst = exp_bits, .ra = sass.rz, .shift = 23, .rc = exp_bits, .mode = .r_s32_hi } });
        try self.push(.{ .i2fp_f32 = .{ .dst = multiple, .src = exp_bits, .signed = true } });
        try self.push(.{ .fadd_reg = .{ .dst = multiple, .ra = multiple, .rb = adjustment } });
        try self.push(.{ .fadd_imm = .{ .dst = fraction, .ra = sig, .imm_bits = @bitCast(@as(f32, -1.0)) } });
        try self.push(.{ .fmul_reg = .{ .dst = square, .ra = fraction, .rb = fraction } });

        const poly = try self.emitF32Polynomial(&log_coefficients, fraction);
        defer self.regs.free1(poly);

        try self.push(.{ .ffma_reg = .{ .dst = out, .ra = poly, .rb = square, .rc = fraction } });
        try self.push(.{ .ffma_imm = .{ .dst = out, .ra = multiple, .imm_bits = @bitCast(@as(f32, 0x1.62e430p-1)), .rc = out } });

        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = input, .imm_bits = 0, .cmp = .eq } });
        try self.push(.{ .mov_imm = .{ .guard = sass.Guard.ifTrue(0), .dst = out, .imm = 0xff80_0000 } });
        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = input, .imm_bits = 0x7f80_0000, .cmp = .eq } });
        try self.push(.{ .mov_imm = .{ .guard = sass.Guard.ifTrue(0), .dst = out, .imm = 0x7f80_0000 } });
        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = input, .imm_bits = 0, .cmp = .ltu } });
        try self.push(.{ .mov_imm = .{ .guard = sass.Guard.ifTrue(0), .dst = out, .imm = 0x7fff_ffff } });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitFloor(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitFloatIntegral(op, .floor);
    }

    fn emitTrunc(self: *Emitter, op: *ir.Operation) abi.Error!void {
        try self.emitFloatIntegral(op, .trunc);
    }

    fn emitFloatIntegral(self: *Emitter, op: *ir.Operation, round: sass.FloatIntRound) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try computeKind(self, result.type, op.name.name);
        switch (kind) {
            .f32 => {
                const out = try self.alloc1();
                try self.push(.{ .frnd = .{ .dst = out, .src = try self.asF32(input), .width = .f32, .round = round } });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = try self.alloc2();
                try self.push(.{ .frnd = .{ .dst = out, .src = try self.asF64(input), .width = .f64, .round = round } });
                try self.bind(result, .{ .f64 = out });
            },
            else => return self.refuseType(op.name.name, @tagName(kind)),
        }
    }

    fn emitRound(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try computeKind(self, result.type, op.name.name)) != .f32) {
            return self.refuseType(op.name.name, "f32_round_only");
        }
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const abs_val = try self.alloc1();
        defer self.regs.free1(abs_val);
        const trunc_val = try self.alloc1();
        defer self.regs.free1(trunc_val);
        const frac = try self.alloc1();
        defer self.regs.free1(frac);
        const sign = try self.alloc1();
        defer self.regs.free1(sign);
        const out = try self.alloc1();

        try self.push(.{ .lop3_imm = .{ .dst = abs_val, .ra = input, .imm = 0x7fff_ffff, .lut = 0xc0 } });
        try self.push(.{ .frnd = .{ .dst = trunc_val, .src = abs_val, .width = .f32, .round = .trunc } });
        try self.push(.{ .fadd_reg = .{ .dst = frac, .ra = abs_val, .rb = trunc_val, .mod_rb = .{ .neg = true } } });
        try self.push(.{ .fsetp_imm = .{ .pd0 = 0, .ra = frac, .imm_bits = 0x3f00_0000, .cmp = .ge } });
        try self.push(.{ .fadd_imm = .{ .guard = sass.Guard.ifTrue(0), .dst = trunc_val, .ra = trunc_val, .imm_bits = 0x3f80_0000 } });
        try self.push(.{ .lop3_imm = .{ .dst = sign, .ra = input, .imm = 0x8000_0000, .lut = 0xc0 } });
        try self.push(.{ .lop3_imm = .{ .dst = trunc_val, .ra = trunc_val, .imm = 0x7fff_ffff, .lut = 0xc0 } });
        try self.push(.{ .lop3_reg = .{ .dst = out, .ra = trunc_val, .rb = sign, .lut = 0xfc } });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitVecExtract(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const extract = ArithDialect.ExtractOp{ .op = op };
        const vec = try self.require(extract.getVector());
        if (vec != .f32x4) return self.refuseType(op.name.name, "requires_f32x4");
        const lane_idx = extract.getIndex() orelse return error.InvalidArtifact;
        if (lane_idx < 0 or lane_idx > 3) return error.InvalidArtifact;
        const out = try self.alloc1();
        try self.push(.{ .mov_reg = .{ .dst = out, .src = vec.f32x4 + @as(sass.Reg, @intCast(lane_idx)) } });
        try self.bind(op.getResult(0) orelse return error.InvalidArtifact, .{ .f32 = out });
    }

    fn emitVecSplat(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if (!isVec4F32Type(result.type)) return self.refuseType(op.name.name, "requires_f32x4");
        const src = try self.asF32(try self.require(op.operands.items[0].value));
        const base = try self.alloc4();
        var lane: sass.Reg = 0;
        while (lane < 4) : (lane += 1) {
            try self.push(.{ .mov_reg = .{ .dst = base + lane, .src = src } });
        }
        try self.bind(result, .{ .f32x4 = base });
    }

    fn emitVecInsert(self: *Emitter, op: *ir.Operation) abi.Error!void {
        const insert = ArithDialect.InsertOp{ .op = op };
        const vec = try self.require(insert.getVector());
        if (vec != .f32x4) return self.refuseType(op.name.name, "requires_f32x4");
        const scalar = try self.asF32(try self.require(insert.getScalar()));
        const lane_idx = insert.getIndex() orelse return error.InvalidArtifact;
        if (lane_idx < 0 or lane_idx > 3) return error.InvalidArtifact;
        const target: sass.Reg = @intCast(lane_idx);
        const base = try self.alloc4();
        var lane: sass.Reg = 0;
        while (lane < 4) : (lane += 1) {
            const src = if (lane == target) scalar else vec.f32x4 + lane;
            try self.push(.{ .mov_reg = .{ .dst = base + lane, .src = src } });
        }
        try self.bind(op.getResult(0) orelse return error.InvalidArtifact, .{ .f32x4 = base });
    }

    fn emitIf(self: *Emitter, op: ScfDialect.IfOp) abi.Error!void {
        const bar = try self.acquireBarrier(op.op.name.name);
        var plan = control.If.of(op) catch return error.InvalidArtifact;

        var result_vals: std.ArrayListUnmanaged(Value) = .empty;
        defer result_vals.deinit(self.allocator);
        for (op.op.results.items) |*res| {
            const slot = try self.allocCarriedForType(res.type, op.op.name.name);
            result_vals.append(self.allocator, slot) catch return error.OutOfMemory;
        }
        self.regs.endOp();
        try self.regs.reserve(self, cf_headroom_regs);

        const cond_reg = try self.asBool(try self.require(plan.condition));

        const else_lbl = self.freshLabel();
        const merge_lbl = self.freshLabel();
        const after_lbl = self.freshLabel();

        if (bar) |reg| try self.pushBssy(reg, after_lbl);
        try self.emitBoolRegToPred(cond_reg, 0);
        try self.releaseValueUse(plan.condition);
        self.regs.endOp();

        self.regs.cf_depth += 1;
        if (plan.otherwise) |*otherwise| {
            try self.pushBra(sass.Guard.ifFalse(0), else_lbl);
            try self.regs.emitArm(self, &plan.then, result_vals.items);
            try self.pushBra(sass.Guard.always, merge_lbl);
            try self.pushLabel(else_lbl);
            try self.regs.emitArm(self, otherwise, result_vals.items);
        } else {
            try self.pushBra(sass.Guard.ifFalse(0), merge_lbl);
            try self.regs.emitArm(self, &plan.then, result_vals.items);
        }
        self.regs.cf_depth -= 1;

        try self.pushLabel(merge_lbl);
        try self.releaseBarrier(bar);
        try self.pushLabel(after_lbl);

        for (op.op.results.items, result_vals.items) |*res, val| {
            try self.bind(res, val);
        }
    }

    fn emitFor(self: *Emitter, op: ScfDialect.ForOp) abi.Error!void {
        const bar = try self.acquireBarrier(op.op.name.name);
        var plan = control.For.of(op) catch return error.InvalidArtifact;
        const iv_kind = try computeKind(self, op.getLowerBound().type, op.op.name.name);
        const is_64 = switch (iv_kind) {
            .i32, .u32 => false,
            .i64, .u64 => true,
            else => return self.refuseType(op.op.name.name, @tagName(iv_kind)),
        };
        const is_signed = (iv_kind == .i32 or iv_kind == .i64);
        const iv_spill_kind: SpillKind = if (is_64)
            (if (is_signed) .i64 else .u64)
        else
            (if (is_signed) .s32 else .u32);

        const induction = try self.allocRegForKind(iv_spill_kind);
        try self.emitMove(induction, try self.lookupRaw(op.getLowerBound()));
        self.regs.endOp();

        const upper_copy = try self.allocRegForKind(iv_spill_kind);
        defer self.regs.freeValue(upper_copy);
        try self.emitMove(upper_copy, try self.lookupRaw(op.getUpperBound()));
        self.regs.endOp();

        const step_copy = try self.allocRegForKind(iv_spill_kind);
        defer self.regs.freeValue(step_copy);
        try self.emitMove(step_copy, try self.lookupRaw(op.getStep()));
        self.regs.endOp();

        const accumulators = try self.allocator.alloc(Value, plan.inits.len);
        defer self.allocator.free(accumulators);
        const acc_group_len = try self.allocator.alloc(u8, plan.inits.len);
        defer self.allocator.free(acc_group_len);
        @memset(acc_group_len, 0);

        var acc_scan = plan.body.body;
        while (acc_scan.next()) |body_op| {
            if (!std.mem.eql(u8, body_op.name.name, NvptxDialect.MmaSyncOp.operation_name)) continue;
            const mma = NvptxDialect.MmaSyncOp{ .op = body_op };
            const prec = mma.getPrecision() orelse continue;
            const acc = prec.accCount();
            if (body_op.operands.items.len != 6 + acc or body_op.getNumResults() != acc) continue;
            if (plan.carried.len < acc or plan.body.yielded.len != plan.carried.len) continue;
            var k: usize = 0;
            while (k + acc <= plan.carried.len) : (k += 1) {
                var matches = true;
                for (0..acc) |j| {
                    if (acc_group_len[k + j] != 0) {
                        matches = false;
                        break;
                    }
                    const c_val = mma.getOperandValue(6 + j);
                    const res = body_op.getResult(j) orelse {
                        matches = false;
                        break;
                    };
                    if (c_val != plan.carried[k + j] or res != plan.body.yielded[k + j]) {
                        matches = false;
                        break;
                    }
                    if ((self.regs.remaining(c_val) orelse 0) != 1) {
                        matches = false;
                        break;
                    }
                }
                if (matches) {
                    acc_group_len[k] = @intCast(acc);
                    for (1..acc) |j| acc_group_len[k + j] = 1;
                    break;
                }
            }
        }

        var init_idx: usize = 0;
        while (init_idx < plan.inits.len) {
            const g_len = acc_group_len[init_idx];
            if (g_len == 2 or g_len == 4) {
                var same_word_kind = true;
                const first_kind = try self.spillKindForIrType(plan.inits[init_idx].type, op.op.name.name);
                if (first_kind.regCount() != 1) {
                    same_word_kind = false;
                } else {
                    for (1..g_len) |j| {
                        const k_j = try self.spillKindForIrType(plan.inits[init_idx + j].type, op.op.name.name);
                        if (k_j != first_kind) {
                            same_word_kind = false;
                            break;
                        }
                    }
                }
                if (same_word_kind and self.regs.freeCount() >= cf_headroom_regs + g_len) {
                    const aligned_base = if (g_len == 2) self.regs.allocForCount(2) else self.regs.allocForCount(4);
                    if (aligned_base) |base| {
                        for (0..g_len) |j| {
                            accumulators[init_idx + j] = first_kind.makeValue(Value, base + @as(sass.Reg, @intCast(j)));
                            try self.emitMove(accumulators[init_idx + j], try self.lookupRaw(plan.inits[init_idx + j]));
                            self.regs.endOp();
                        }
                        init_idx += g_len;
                        continue;
                    }
                }
            }
            accumulators[init_idx] = try self.allocCarriedForType(plan.inits[init_idx].type, op.op.name.name);
            try self.emitMove(accumulators[init_idx], try self.lookupRaw(plan.inits[init_idx]));
            self.regs.endOp();
            init_idx += 1;
        }

        try self.releaseValueUse(op.getLowerBound());
        try self.releaseValueUse(op.getUpperBound());
        try self.releaseValueUse(op.getStep());
        for (plan.inits) |init_arg| try self.releaseValueUse(init_arg);
        self.regs.endOp();
        try self.regs.reserve(self, cf_headroom_regs);

        var hoisted_a: std.ArrayListUnmanaged(HoistedMmaA) = .empty;
        defer hoisted_a.deinit(self.allocator);
        var hoisted_b: std.ArrayListUnmanaged(HoistedMmaB) = .empty;
        defer hoisted_b.deinit(self.allocator);
        var hoist_scan = plan.body.body;
        while (hoist_scan.next()) |body_op| {
            if (!std.mem.eql(u8, body_op.name.name, NvptxDialect.MmaSyncOp.operation_name)) continue;
            const mma = NvptxDialect.MmaSyncOp{ .op = body_op };
            if (body_op.operands.items.len < 6) continue;

            var a_vals: [4]*const ir.Value = undefined;
            var a_regs: [4]sass.Reg = undefined;
            var a_invar = true;
            for (0..4) |j| {
                a_vals[j] = mma.getOperandValue(j);
                const binding = self.regs.values.get(a_vals[j]) orelse {
                    a_invar = false;
                    break;
                };
                a_regs[j] = switch (binding.val) {
                    .u32, .s32, .f32 => |r| r,
                    else => {
                        a_invar = false;
                        break;
                    },
                };
            }
            if (a_invar and !isContiguousAligned(&a_regs, 4)) {
                var already = false;
                for (hoisted_a.items) |prev| {
                    if (std.mem.eql(*const ir.Value, &prev.vals, &a_vals)) {
                        already = true;
                        break;
                    }
                }
                if (!already and self.regs.freeCount() >= cf_headroom_regs + 8) {
                    if (self.regs.allocForCount(4)) |quad| {
                        for (a_regs, 0..) |src_reg, j| {
                            try self.push(.{ .mov_reg = .{ .dst = quad + @as(sass.Reg, @intCast(j)), .src = src_reg } });
                        }
                        hoisted_a.append(self.allocator, .{ .vals = a_vals, .packed_base = quad }) catch return error.OutOfMemory;
                    }
                }
            }

            var b_vals: [2]*const ir.Value = undefined;
            var b_regs: [2]sass.Reg = undefined;
            var b_invar = true;
            for (0..2) |j| {
                b_vals[j] = mma.getOperandValue(4 + j);
                const binding = self.regs.values.get(b_vals[j]) orelse {
                    b_invar = false;
                    break;
                };
                b_regs[j] = switch (binding.val) {
                    .u32, .s32, .f32 => |r| r,
                    else => {
                        b_invar = false;
                        break;
                    },
                };
            }
            if (b_invar and !isContiguousAligned(&b_regs, 2)) {
                var already = false;
                for (hoisted_b.items) |prev| {
                    if (std.mem.eql(*const ir.Value, &prev.vals, &b_vals)) {
                        already = true;
                        break;
                    }
                }
                if (!already and self.regs.freeCount() >= cf_headroom_regs + 4) {
                    if (self.regs.allocForCount(2)) |pair| {
                        try self.push(.{ .mov_reg = .{ .dst = pair, .src = b_regs[0] } });
                        try self.push(.{ .mov_reg = .{ .dst = pair + 1, .src = b_regs[1] } });
                        hoisted_b.append(self.allocator, .{ .vals = b_vals, .packed_base = pair }) catch return error.OutOfMemory;
                    }
                }
            }
        }

        self.regs.enterLoop();
        const prev_for_mma = self.active_for_mma;
        self.active_for_mma = .{
            .cf_depth = self.regs.cf_depth,
            .carried = plan.carried,
            .yielded = plan.body.yielded,
            .hoisted_a = hoisted_a.items,
            .hoisted_b = hoisted_b.items,
        };
        defer self.active_for_mma = prev_for_mma;
        try self.bindPinned(plan.induction, induction);
        for (plan.carried, accumulators) |block_arg, acc| {
            try self.bindPinned(block_arg, acc);
        }

        const head_lbl = self.freshLabel();
        const done_lbl = self.freshLabel();
        const after_lbl = self.freshLabel();

        if (bar) |reg| try self.pushBssy(reg, after_lbl);
        try self.pushLabel(head_lbl);
        if (is_64) {
            try self.emitInt64Cmp(0, try self.asU64(induction), try self.asU64(upper_copy), .ge, true);
        } else {
            try self.push(.{ .isetp_reg = .{ .pd0 = 0, .ra = try self.asU32(induction), .rb = try self.asU32(upper_copy), .cmp = .ge, .signed = true } });
        }
        try self.pushBra(sass.Guard.ifTrue(0), done_lbl);

        try plan.body.body.emit(self);
        self.active_for_mma = prev_for_mma;
        try self.regs.emitYield(self, &plan.body, accumulators);

        if (is_64) {
            const iv64 = try self.asU64(induction);
            try self.emitAdd64(iv64, iv64, try self.asU64(step_copy));
        } else {
            const iv32 = try self.asU32(induction);
            try self.push(.{ .iadd3_reg = .{ .dst = iv32, .ra = iv32, .rb = try self.asU32(step_copy) } });
        }
        try self.pushBra(sass.Guard.always, head_lbl);
        try self.pushLabel(done_lbl);
        try self.releaseBarrier(bar);
        try self.pushLabel(after_lbl);

        for (hoisted_a.items) |entry| self.regs.free4(entry.packed_base);
        for (hoisted_b.items) |entry| self.regs.free2(entry.packed_base);

        self.regs.leaveLoop();
        self.freeBoundValue(plan.induction, induction);
        _ = self.regs.values.remove(plan.induction);
        for (plan.carried) |block_arg| _ = self.regs.values.remove(block_arg);
        self.regs.flushDeferred(self);

        for (op.op.results.items, accumulators) |*res, acc| {
            try self.bind(res, acc);
        }
    }

    fn emitWhile(self: *Emitter, op: ScfDialect.WhileOp) abi.Error!void {
        const bar = try self.acquireBarrier(op.op.name.name);
        var plan = control.While.of(op) catch return error.InvalidArtifact;

        var carries: std.ArrayListUnmanaged(Value) = .empty;
        defer carries.deinit(self.allocator);
        for (plan.inits) |init_val| {
            const carry = try self.allocCarriedForType(init_val.type, op.op.name.name);
            try self.emitMove(carry, try self.lookupRaw(init_val));
            carries.append(self.allocator, carry) catch return error.OutOfMemory;
            self.regs.endOp();
        }
        var exits: std.ArrayListUnmanaged(Value) = .empty;
        defer exits.deinit(self.allocator);
        for (op.op.results.items) |*res| {
            const exit_slot = try self.allocCarriedForType(res.type, op.op.name.name);
            exits.append(self.allocator, exit_slot) catch return error.OutOfMemory;
            self.regs.endOp();
        }
        for (plan.inits) |init_val| try self.releaseValueUse(init_val);
        self.regs.endOp();
        try self.regs.reserve(self, cf_headroom_regs);

        self.regs.enterLoop();
        for (plan.before_arguments, carries.items) |before_arg, carry| {
            try self.bindPinned(before_arg, carry);
        }

        const head_lbl = self.freshLabel();
        const done_lbl = self.freshLabel();
        const after_lbl = self.freshLabel();

        if (bar) |reg| try self.pushBssy(reg, after_lbl);
        try self.pushLabel(head_lbl);

        try plan.before.emit(self);

        try self.emitParallelMoves(exits.items, plan.exits);
        const cond_reg = try self.asBool(try self.require(plan.condition));
        try self.emitBoolRegToPred(cond_reg, 0);
        try self.releaseValueUse(plan.condition);
        for (plan.exits) |arg| try self.releaseValueUse(arg);
        self.regs.endOp();
        try self.pushBra(sass.Guard.ifFalse(0), done_lbl);

        for (plan.after_arguments, exits.items) |after_arg, exit_val| {
            try self.bindPinned(after_arg, exit_val);
        }
        try self.regs.emitArm(self, &plan.after, carries.items);

        try self.pushBra(sass.Guard.always, head_lbl);
        try self.pushLabel(done_lbl);
        try self.releaseBarrier(bar);
        try self.pushLabel(after_lbl);

        self.regs.leaveLoop();
        for (plan.before_arguments, carries.items) |before_arg, c| {
            self.freeBoundValue(before_arg, c);
            _ = self.regs.values.remove(before_arg);
        }
        for (plan.after_arguments) |after_arg| _ = self.regs.values.remove(after_arg);
        self.regs.flushDeferred(self);

        for (op.op.results.items, exits.items) |*res, exit_val| {
            try self.bind(res, exit_val);
        }
    }

    pub fn freeTempValue(self: *Emitter, val: Value) void {
        self.regs.freeValue(val);
    }

    pub fn emitParallelMoves(self: *Emitter, destinations: []const Value, sources: []const *ir.Value) abi.Error!void {
        if (destinations.len != 0) try self.regs.reserve(self, 8);
        try self.regs.moves(self, destinations, sources);
    }

    pub fn emitMove(self: *Emitter, dst: Value, src: Value) abi.Error!void {
        if (dst == .spill) {
            const dst_slot = dst.spill;
            if (src == .spill) {
                const src_slot = src.spill;
                if (src_slot.frame_offset == dst_slot.frame_offset) return;
                const width = dst_slot.kind.regCount();
                if (self.regs.allocForCount(width)) |tmp_reg| {
                    defer self.regs.freeSpan(tmp_reg, width);
                    try self.push(.{ .ldl = .{
                        .dst = tmp_reg,
                        .addr = 1,
                        .offset = @intCast(src_slot.frame_offset),
                        .width = spillWidth(src_slot.kind),
                    } });
                    try self.push(.{ .stl = .{
                        .addr = 1,
                        .offset = @intCast(dst_slot.frame_offset),
                        .src = tmp_reg,
                        .width = spillWidth(dst_slot.kind),
                    } });
                } else {
                    const word = try self.alloc1();
                    defer self.regs.free1(word);
                    var i: u32 = 0;
                    while (i < width) : (i += 1) {
                        const byte_off = i * 4;
                        try self.push(.{ .ldl = .{
                            .dst = word,
                            .addr = 1,
                            .offset = @intCast(src_slot.frame_offset + byte_off),
                            .width = .b32,
                        } });
                        try self.push(.{ .stl = .{
                            .addr = 1,
                            .offset = @intCast(dst_slot.frame_offset + byte_off),
                            .src = word,
                            .width = .b32,
                        } });
                    }
                }
                return;
            }
            const src_span = valueRegSpan(src) orelse return self.refuseOp("cuda_cubin", "move_non_scalar");
            if (src_span.kind.regCount() != dst_slot.kind.regCount()) return error.InvalidArtifact;
            try self.push(.{ .stl = .{
                .addr = 1,
                .offset = @intCast(dst_slot.frame_offset),
                .src = src_span.base,
                .width = spillWidth(dst_slot.kind),
            } });
            return;
        }
        if (src == .spill) {
            const src_slot = src.spill;
            const dst_span = valueRegSpan(dst) orelse return self.refuseOp("cuda_cubin", "move_non_scalar");
            if (dst_span.kind.regCount() != src_slot.kind.regCount()) return error.InvalidArtifact;
            try self.push(.{ .ldl = .{
                .dst = dst_span.base,
                .addr = 1,
                .offset = @intCast(src_slot.frame_offset),
                .width = spillWidth(src_slot.kind),
            } });
            return;
        }
        switch (dst) {
            .bool_reg => |d| try self.push(.{ .mov_reg = .{ .dst = d, .src = try self.asBool(src) } }),
            .u32, .s32 => |d| try self.push(.{ .mov_reg = .{ .dst = d, .src = try self.asU32(src) } }),
            .u64, .i64 => |d| {
                const s = try self.asU64(src);
                try self.push(.{ .mov_reg = .{ .dst = d, .src = s } });
                try self.push(.{ .mov_reg = .{ .dst = d + 1, .src = s + 1 } });
            },
            .f32 => |d| try self.push(.{ .mov_reg = .{ .dst = d, .src = try self.asF32(src) } }),
            .f32x4 => |d| {
                if (src != .f32x4) return error.InvalidArtifact;
                var lane: sass.Reg = 0;
                while (lane < 4) : (lane += 1) {
                    try self.push(.{ .mov_reg = .{ .dst = d + lane, .src = src.f32x4 + lane } });
                }
            },
            .f64 => |d| {
                const s = try self.asF64(src);
                try self.push(.{ .mov_reg = .{ .dst = d, .src = s } });
                try self.push(.{ .mov_reg = .{ .dst = d + 1, .src = s + 1 } });
            },
            .ptr, .shared, .local, .spill => return self.refuseOp("cuda_cubin", "move_non_scalar"),
        }
    }

    fn emitBf16BitsToF32(self: *Emitter, bits: sass.Reg) abi.Error!sass.Reg {
        const out = try self.alloc1();
        try self.push(.{ .shf_imm = .{ .dst = out, .ra = bits, .shift = 16, .rc = sass.rz, .mode = .l_u32 } });
        return out;
    }

    fn emitF32ToBf16Bits(self: *Emitter, f32_reg: sass.Reg) abi.Error!sass.Reg {
        const mag = try self.alloc1();
        defer self.regs.free1(mag);
        const upper = try self.alloc1();
        defer self.regs.free1(upper);
        const parity = try self.alloc1();
        defer self.regs.free1(parity);
        const rounded = try self.alloc1();
        defer self.regs.free1(rounded);
        const quiet = try self.alloc1();
        defer self.regs.free1(quiet);
        const out = try self.alloc1();

        try self.push(.{ .lop3_imm = .{ .dst = mag, .ra = f32_reg, .imm = 0x7fff_ffff, .lut = 0xc0 } });
        try self.push(.{ .isetp_imm = .{ .pd0 = 0, .ra = mag, .imm = 0x7f80_0000, .cmp = .gt, .signed = false } });
        try self.push(.{ .shf_imm = .{ .dst = upper, .ra = sass.rz, .shift = 16, .rc = f32_reg, .mode = .r_u32_hi } });
        try self.push(.{ .lop3_imm = .{ .dst = parity, .ra = upper, .imm = 1, .lut = 0xc0 } });
        try self.push(.{ .iadd3_imm = .{ .dst = rounded, .ra = f32_reg, .imm = 0x7fff, .rc = parity } });
        try self.push(.{ .shf_imm = .{ .dst = rounded, .ra = sass.rz, .shift = 16, .rc = rounded, .mode = .r_u32_hi } });
        try self.push(.{ .lop3_imm = .{ .dst = quiet, .ra = upper, .imm = 0x40, .lut = 0xfc } });
        try self.push(.{ .sel_reg = .{ .dst = out, .ra = quiet, .rb = rounded, .pred = sass.PredArg.of(0) } });
        return out;
    }

    fn asU32(_: *Emitter, val: Value) abi.Error!sass.Reg {
        return switch (val) {
            .u32, .s32 => |r| r,
            else => error.InvalidArtifact,
        };
    }

    fn asU64(_: *Emitter, val: Value) abi.Error!sass.Reg {
        return switch (val) {
            .u64, .i64 => |r| r,
            else => error.InvalidArtifact,
        };
    }

    fn asF32(_: *Emitter, val: Value) abi.Error!sass.Reg {
        return switch (val) {
            .f32 => |r| r,
            else => error.InvalidArtifact,
        };
    }

    fn asF64(_: *Emitter, val: Value) abi.Error!sass.Reg {
        return switch (val) {
            .f64 => |r| r,
            else => error.InvalidArtifact,
        };
    }

    fn asBool(_: *Emitter, val: Value) abi.Error!sass.Reg {
        return switch (val) {
            .bool_reg => |r| r,
            else => error.InvalidArtifact,
        };
    }
};

const MemrefInfo = simt.MemrefInfo;
const alignForwardU32 = simt.alignForwardU32;
const isVec4F32Type = simt.isVec4F32Type;
const isKernelParameterAddressSpace = simt.isDeviceParameterSpace;
const dynamicSharedByteOffset = simt.dynamicSharedByteOffset;
const constantIntValue = simt.constantIntValue;
const intIdentity32 = simt.intIdentity32;

fn physicalKind(kind: ScalarKind) ScalarKind {
    return if (kind == .index) gpu_layout.indexKind(.ptx) else kind;
}

fn scalarKind(emitter: *Emitter, typ: ir.Type, op_name: []const u8) abi.Error!ScalarKind {
    const raw = scalar_kinds.kindFromType(typ) orelse return emitter.refuseType(op_name, "unsupported_scalar");
    return physicalKind(raw);
}

fn computeKind(emitter: *Emitter, typ: ir.Type, op_name: []const u8) abi.Error!ScalarKind {
    const kind = try scalarKind(emitter, typ, op_name);
    return switch (kind) {
        .i8, .i16 => .i32,
        .u8, .u16 => .u32,
        .f16, .bf16 => .f32,
        else => kind,
    };
}

fn parameterByteSize(emitter: *Emitter, typ: ir.Type) abi.Error!u32 {
    if (memrefInfo(typ)) |memref| {
        if (!isKernelParameterAddressSpace(memref.addr_space)) {
            return emitter.refuseSpace("func.func", "parameter_address_space");
        }
        return 8;
    }
    const kind = try scalarKind(emitter, typ, "func.func");
    return switch (kind) {
        .i64, .u64, .f64 => 8,
        .i8, .i16, .i32, .u8, .u16, .u32, .f32 => 4,
        .index, .bool, .f16, .bf16 => emitter.refuseType("func.func", @tagName(kind)),
    };
}

fn memrefInfo(typ: ir.Type) ?MemrefInfo {
    return simt.decodeMemref(typ, scalar_kinds, .ptx);
}

fn elementByteSize(kind: ScalarKind) u32 {
    return gpu_layout.scalarByteSize(.ptx, kind);
}

fn intValueForKind(kind: ScalarKind, reg: sass.Reg) Value {
    return switch (kind) {
        .i8, .i16, .i32 => .{ .s32 = reg },
        .u8, .u16, .u32 => .{ .u32 = reg },
        else => unreachable,
    };
}

fn sassIntCmp(pred: CmpPredicate) sass.IntCmp {
    return switch (pred) {
        .eq => .eq,
        .ne => .ne,
        .lt, .slt, .ult => .lt,
        .le, .sle, .ule => .le,
        .gt, .sgt, .ugt => .gt,
        .ge, .sge, .uge => .ge,
    };
}

fn sassFloatCmp(pred: CmpPredicate) sass.FloatCmp {
    return switch (pred) {
        .eq => .eq,
        .ne => .neu,
        .lt, .slt, .ult => .lt,
        .le, .sle, .ule => .le,
        .gt, .sgt, .ugt => .gt,
        .ge, .sge, .uge => .ge,
    };
}

fn sassDoubleCmp(pred: CmpPredicate) sass.DoubleCmp {
    return switch (pred) {
        .eq => .eq,
        .ne => .neu,
        .lt, .slt, .ult => .lt,
        .le, .sle, .ule => .le,
        .gt, .sgt, .ugt => .gt,
        .ge, .sge, .uge => .ge,
    };
}

fn intIdentity64(op_kind: gpu.WarpOpKind, signed: bool) u64 {
    return switch (op_kind) {
        .add, .or_, .xor => 0,
        .and_ => std.math.maxInt(u64),
        .max => if (signed) (@as(u64, 1) << 63) else 0,
        .min => if (signed) std.math.maxInt(i64) else std.math.maxInt(u64),
    };
}

const exp_coefficients = [_]f32{ 0x1.6ad158p-10, 0x1.123f30p-7, 0x1.55584ep-5, 0x1.55548ap-3, 0x1.fffffcp-2, 1.0, 1.0 };
const tanh_exp_coefficients = [_]f64{
    1.0 / 479001600.0,
    1.0 / 39916800.0,
    1.0 / 3628800.0,
    1.0 / 362880.0,
    1.0 / 40320.0,
    1.0 / 5040.0,
    1.0 / 720.0,
    1.0 / 120.0,
    1.0 / 24.0,
    1.0 / 6.0,
    1.0 / 2.0,
    1.0,
    1.0,
};
const log_coefficients = [_]f32{
    -0x1.07e4a6p-3,
    0x1.1e75c0p-3,
    -0x1.f32312p-4,
    0x1.1ed3f2p-3,
    -0x1.559d04p-3,
    0x1.99d05ep-3,
    -0x1.fffef6p-3,
    0x1.555506p-2,
    -0x1.000000p-1,
};
