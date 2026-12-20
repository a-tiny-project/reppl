const std = @import("std");
const abi = @import("gpu_abi");
const choir_pkg = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
    pub const passes = @import("passes");
};
const lowering = @import("lowering.zig");

const Allocator = std.mem.Allocator;
const ir = choir_pkg.ir;
const dialects = choir_pkg.dialects;
const passes = choir_pkg.passes;
const ArithDialect = dialects.ArithDialect;
const BuiltinDialect = dialects.BuiltinDialect;
const FuncDialect = dialects.FuncDialect;
const GpuDialect = dialects.gpu.GpuDialect;
const MemrefDialect = dialects.MemrefDialect;
const ScfDialect = dialects.ScfDialect;

pub const Error = error{MalformedControl};

pub const Uniformity = enum(u8) {
    workgroup,
    warp,
    divergent,

    pub fn join(a: Uniformity, b: Uniformity) Uniformity {
        return @fromBackingInt(@intCast(@max(@backingInt(a), @backingInt(b))));
    }
};

pub const ValidateError = Error || error{
    BarrierInWhile,
    NestingExceeded,
    NonUniformBarrier,
    OutOfMemory,
};

pub const Policy = struct {
    allow_barrier_in_while: bool = true,
    require_uniform_barriers: bool = true,
    max_nesting: ?u32 = null,
};

pub const LegalizeOptions = struct {
    promote_single_cell_allocas: bool = true,
    if_convert_pure_int_ifs: bool = true,
};

pub const LegalizeError = error{
    OutOfMemory,
    CompilationFailed,
};

pub const IfBranch = enum {
    then,
    otherwise,
};

pub fn isLoop(name: []const u8) bool {
    return std.mem.eql(u8, name, ScfDialect.ForOp.operation_name) or
        std.mem.eql(u8, name, ScfDialect.WhileOp.operation_name);
}

pub fn isStructured(name: []const u8) bool {
    return std.mem.eql(u8, name, ScfDialect.IfOp.operation_name) or isLoop(name);
}

pub fn findKernelFunction(module: *ir.Operation, entry_name: []const u8) abi.Error!FuncDialect.FuncOp {
    if (!std.mem.eql(u8, module.name.name, BuiltinDialect.ModuleOp.operation_name)) {
        return error.InvalidArtifact;
    }
    const region = module.getRegion(0) orelse return error.InvalidArtifact;
    const block = region.getEntryBlock() orelse return error.InvalidArtifact;
    var ops = block.getOperations();
    while (ops.next()) |op| {
        if (!std.mem.eql(u8, op.name.name, FuncDialect.FuncOp.operation_name)) continue;
        const func = FuncDialect.FuncOp{ .op = op };
        if (!func.isKernel()) continue;
        const name = func.getName() orelse return error.InvalidArtifact;
        if (std.mem.eql(u8, name, entry_name)) return func;
    }
    return error.InvalidArtifact;
}

pub const Body = struct {
    ops: ir.Block.OperationIterator,
    terminator: ?*ir.Operation,

    pub fn emit(self: *Body, target: anytype) !void {
        while (self.next()) |op| try target.emitOperation(op);
    }

    pub fn next(self: *Body) ?*ir.Operation {
        const op = self.ops.next() orelse return null;
        return if (op == self.terminator) null else op;
    }
};

pub const Arm = struct {
    body: Body,
    yielded: []const *ir.Value,
};

fn terminal(block: *ir.Block, name: []const u8) Error!?*ir.Operation {
    var ops = block.getOperations();
    while (ops.next()) |op| {
        if (!std.mem.eql(u8, op.name.name, name)) continue;
        if (op.next_op != null) return error.MalformedControl;
        return op;
    }
    return null;
}

fn arm(block: *ir.Block, count: usize) Error!Arm {
    const yield = try terminal(block, ScfDialect.YieldOp.operation_name);
    const yielded: []const *ir.Value = if (yield) |op| (ScfDialect.YieldOp{ .op = op }).getOperands() else &.{};
    if (yield == null and count != 0) return error.MalformedControl;
    if (yielded.len != count) return error.MalformedControl;
    return .{ .body = .{ .ops = block.getOperations(), .terminator = yield }, .yielded = yielded };
}

pub const If = struct {
    condition: *ir.Value,
    then: Arm,
    otherwise: ?Arm,

    pub fn of(op: ScfDialect.IfOp) Error!If {
        const count = op.getNumResults();
        const otherwise = op.getElseBlock();
        if (otherwise == null and count != 0) return error.MalformedControl;
        return .{
            .condition = op.getCondition(),
            .then = try arm(op.getThenBlock(), count),
            .otherwise = if (otherwise) |block| try arm(block, count) else null,
        };
    }
};

pub const For = struct {
    inits: []const *ir.Value,
    induction: *ir.Value,
    carried: []const *ir.Value,
    body: Arm,

    pub fn of(op: ScfDialect.ForOp) Error!For {
        const inits = op.getInitArgs();
        if (op.op.results.items.len != inits.len) return error.MalformedControl;
        const block = op.getBodyBlock();
        if (block.arguments.items.len != inits.len + 1) return error.MalformedControl;
        return .{
            .inits = inits,
            .induction = op.getInductionVar(),
            .carried = op.getIterArgs(),
            .body = try arm(block, inits.len),
        };
    }
};

pub const While = struct {
    inits: []const *ir.Value,
    before_arguments: []*ir.Value,
    before: Body,
    condition: *ir.Value,
    exits: []const *ir.Value,
    after_arguments: []*ir.Value,
    after: Arm,

    pub fn of(op: ScfDialect.WhileOp) Error!While {
        const inits = op.op.getOperandValues();
        const before = op.getBeforeBlock();
        const after = op.getAfterBlock();
        if (op.op.results.items.len != inits.len) return error.MalformedControl;
        if (before.arguments.items.len != inits.len) return error.MalformedControl;
        if (after.arguments.items.len != inits.len) return error.MalformedControl;
        const stop = try terminal(before, ScfDialect.ConditionOp.operation_name) orelse return error.MalformedControl;
        const condition = ScfDialect.ConditionOp{ .op = stop };
        const exits = condition.getArgs();
        if (exits.len != inits.len) return error.MalformedControl;
        if (try terminal(after, ScfDialect.YieldOp.operation_name) == null) return error.MalformedControl;
        return .{
            .inits = inits,
            .before_arguments = before.arguments.items,
            .before = .{ .ops = before.getOperations(), .terminator = stop },
            .condition = condition.getCondition(),
            .exits = exits,
            .after_arguments = after.arguments.items,
            .after = try arm(after, inits.len),
        };
    }
};

fn hasDeinit(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .@"struct", .@"union", .@"enum", .@"opaque" => @hasDecl(T, "deinit"),
        else => false,
    };
}

pub fn lowerIf(emitter: anytype, op: ScfDialect.IfOp) !void {
    var plan = If.of(op) catch return emitter.malformedControl();
    var state = try emitter.beginIf(op, &plan);
    defer if (comptime hasDeinit(@TypeOf(state))) state.deinit(emitter.allocator);
    try emitter.emitIfArm(&state, .then, &plan.then);
    if (plan.otherwise) |*otherwise| {
        try emitter.beginElse(&state);
        try emitter.emitIfArm(&state, .otherwise, otherwise);
    }
    try emitter.endIf(op, &plan, &state);
}

pub fn lowerFor(emitter: anytype, op: ScfDialect.ForOp) !void {
    var plan = For.of(op) catch return emitter.malformedControl();
    var state = try emitter.beginFor(op, &plan);
    defer if (comptime hasDeinit(@TypeOf(state))) state.deinit(emitter.allocator);
    try emitter.emitForBody(&state, &plan.body);
    try emitter.endFor(op, &plan, &state);
}

pub fn lowerWhile(emitter: anytype, op: ScfDialect.WhileOp) !void {
    var plan = While.of(op) catch return emitter.malformedControl();
    var state = try emitter.beginWhile(op, &plan);
    defer if (comptime hasDeinit(@TypeOf(state))) state.deinit(emitter.allocator);
    try emitter.emitWhileBefore(&state, &plan);
    try emitter.emitWhileAfter(&state, &plan);
    try emitter.endWhile(op, &plan, &state);
}

pub fn validateModule(module: *ir.Operation, policy: Policy) ValidateError!void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    return validateModuleWithAllocator(arena.allocator(), module, policy);
}

pub fn validateTargetModule(
    allocator: Allocator,
    module: *ir.Operation,
    policy: Policy,
    refusal: ?*abi.Refusal,
) abi.Error!void {
    validateModuleWithAllocator(allocator, module, policy) catch |err| return switch (err) {
        error.BarrierInWhile, error.NonUniformBarrier => abi.Refusal.refuse(
            refusal,
            abi.Refusal.init(
                .control_flow,
                GpuDialect.BarrierOp.operation_name,
                .{ .name = .init(@errorName(err)) },
                .plain,
            ),
        ),
        error.MalformedControl, error.NestingExceeded => error.InvalidArtifact,
        error.OutOfMemory => error.OutOfMemory,
    };
}

pub fn validateModuleWithAllocator(
    allocator: Allocator,
    module: *ir.Operation,
    policy: Policy,
) ValidateError!void {
    const region = module.getRegion(0) orelse return;
    const block = region.getEntryBlock() orelse return;
    var ops = block.getOperations();
    while (ops.next()) |op| {
        const is_func = op.isOp(FuncDialect.FuncOp) or
            std.mem.eql(u8, op.name.name, GpuDialect.FuncOp.operation_name) or
            std.mem.eql(u8, op.name.name, "spirv.func");
        if (!is_func) continue;
        const func_region = op.getRegion(0) orelse continue;
        const entry = func_region.getEntryBlock() orelse continue;
        var validator = UniformityValidator{
            .allocator = allocator,
            .policy = policy,
        };
        defer validator.deinit();
        for (entry.arguments.items) |arg| {
            try validator.setUniformity(arg, .workgroup);
        }
        try validator.walkBlock(entry, 0, 0, .workgroup, true);
    }
}

pub fn validateBlock(block: *ir.Block, policy: Policy, depth: u32, while_depth: u32) ValidateError!void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    var validator = UniformityValidator{
        .allocator = arena.allocator(),
        .policy = policy,
    };
    defer validator.deinit();
    for (block.arguments.items) |arg| {
        try validator.setUniformity(arg, .workgroup);
    }
    try validator.walkBlock(block, depth, while_depth, .workgroup, true);
}

const UniformityValidator = struct {
    allocator: Allocator,
    policy: Policy,
    values: std.AutoHashMapUnmanaged(*const ir.Value, Uniformity) = .empty,

    fn deinit(self: *UniformityValidator) void {
        self.values.deinit(self.allocator);
    }

    fn setUniformity(self: *UniformityValidator, val: *const ir.Value, u: Uniformity) ValidateError!void {
        self.values.put(self.allocator, val, u) catch return error.OutOfMemory;
    }

    fn joinUniformity(self: *UniformityValidator, val: *const ir.Value, u: Uniformity) ValidateError!bool {
        const gop = self.values.getOrPut(self.allocator, val) catch return error.OutOfMemory;
        if (!gop.found_existing) {
            gop.value_ptr.* = u;
            return true;
        }
        const merged = gop.value_ptr.*.join(u);
        if (merged == gop.value_ptr.*) return false;
        gop.value_ptr.* = merged;
        return true;
    }

    fn valueUniformity(self: *const UniformityValidator, val: *const ir.Value) Uniformity {
        return self.values.get(val) orelse .divergent;
    }

    fn operandsUniformity(self: *const UniformityValidator, op: *ir.Operation) Uniformity {
        var acc: Uniformity = .workgroup;
        for (op.getOperandValues()) |operand| {
            acc = acc.join(self.valueUniformity(operand));
        }
        return acc;
    }

    fn memrefAddressSpace(typ: ir.Type) ?dialects.AddressSpace {
        const type_name = typ.getDialectTypeName() orelse return null;
        if (!std.mem.eql(u8, type_name, MemrefDialect.name)) return null;
        const params = MemrefDialect.parseMemrefParams(typ.getDialectParamKey() orelse return null) orelse return null;
        return params.addr_space;
    }

    fn classifyOpUniformity(self: *const UniformityValidator, op: *ir.Operation, control_u: Uniformity) Uniformity {
        const name = op.name.name;
        if (std.mem.eql(u8, name, ArithDialect.ConstantOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.BlockIdxOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.BlockDimOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.GridDimOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.GetGlobalOp.operation_name) or
            std.mem.eql(u8, name, "spirv.constant") or
            std.mem.eql(u8, name, "spirv.workgroup_id") or
            std.mem.eql(u8, name, "spirv.workgroup_size") or
            std.mem.eql(u8, name, "spirv.num_workgroups"))
        {
            return .workgroup;
        }
        if (std.mem.eql(u8, name, GpuDialect.WarpIdOp.operation_name)) {
            return .warp;
        }
        if (std.mem.eql(u8, name, GpuDialect.ThreadIdxOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.GlobalIdxOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.LaneIdOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.ClockOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.GlobalTimerOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.ActiveMaskOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.ShflSyncOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.WarpScanOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.MatchAnyOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.MatchAllOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.AtomicLoadOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.AtomicAddOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.AtomicMaxOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.AtomicCasOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.AllocaOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.AtomicRmwOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.AtomicLoadOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.AtomicCasOp.operation_name) or
            std.mem.eql(u8, name, "spirv.local_invocation_id") or
            std.mem.eql(u8, name, "spirv.global_invocation_id") or
            std.mem.eql(u8, name, "spirv.active_mask") or
            std.mem.eql(u8, name, "spirv.shfl_sync") or
            std.mem.eql(u8, name, "spirv.warp_scan"))
        {
            return .divergent;
        }
        if (std.mem.eql(u8, name, GpuDialect.AllSyncOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.AnySyncOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.BallotSyncOp.operation_name) or
            std.mem.eql(u8, name, GpuDialect.WarpReduceOp.operation_name) or
            std.mem.eql(u8, name, "spirv.all_sync") or
            std.mem.eql(u8, name, "spirv.any_sync") or
            std.mem.eql(u8, name, "spirv.ballot_sync") or
            std.mem.eql(u8, name, "spirv.warp_reduce"))
        {
            return control_u.join(.warp);
        }
        if (std.mem.eql(u8, name, MemrefDialect.AllocOp.operation_name)) {
            const res = op.getResult(0) orelse return .divergent;
            const space = memrefAddressSpace(res.type) orelse return .divergent;
            return if (space == .local) .divergent else .workgroup;
        }
        if (std.mem.eql(u8, name, MemrefDialect.LoadOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.LoadTensorOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.MaskedLoadOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.GatherOp.operation_name))
        {
            const memref_val = op.getOperand(0) orelse return .divergent;
            if (memrefAddressSpace(memref_val.type)) |space| {
                if (space == .local) return .divergent;
            }
            return self.operandsUniformity(op);
        }
        if (op.getNumOperands() == 0) return .divergent;
        if (std.mem.startsWith(u8, name, "arith.") or
            std.mem.startsWith(u8, name, "math.") or
            std.mem.startsWith(u8, name, "vector.") or
            std.mem.startsWith(u8, name, "index.") or
            std.mem.eql(u8, name, MemrefDialect.SubviewOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.ViewOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.TransposeOp.operation_name) or
            std.mem.eql(u8, name, MemrefDialect.AsBytesOp.operation_name) or
            (std.mem.startsWith(u8, name, "spirv.") and !std.mem.startsWith(u8, name, "spirv.atomic")))
        {
            return self.operandsUniformity(op);
        }
        return .divergent;
    }

    fn requiredBarrierUniformity(op: *ir.Operation) ?Uniformity {
        const name = op.name.name;
        if (std.mem.eql(u8, name, GpuDialect.BarrierOp.operation_name)) {
            const scope = (GpuDialect.BarrierOp{ .op = op }).getScope() orelse .block;
            return if (scope == .warp) .warp else .workgroup;
        }
        if (std.mem.eql(u8, name, "spirv.barrier")) {
            return .workgroup;
        }
        if (std.mem.eql(u8, name, GpuDialect.SyncWarpOp.operation_name) or
            std.mem.eql(u8, name, "spirv.sync_warp"))
        {
            return .warp;
        }
        return null;
    }

    fn walkBlock(
        self: *UniformityValidator,
        block: *ir.Block,
        depth: u32,
        while_depth: u32,
        control_u: Uniformity,
        check_barriers: bool,
    ) ValidateError!void {
        var ops = block.getOperations();
        while (ops.next()) |op| {
            const name = op.name.name;
            if (check_barriers) {
                if (!self.policy.allow_barrier_in_while and while_depth != 0 and
                    (std.mem.eql(u8, name, GpuDialect.BarrierOp.operation_name) or
                        std.mem.eql(u8, name, "spirv.barrier")))
                {
                    return error.BarrierInWhile;
                }
                if (self.policy.require_uniform_barriers) {
                    if (requiredBarrierUniformity(op)) |required| {
                        if (@backingInt(control_u) > @backingInt(required)) {
                            return error.NonUniformBarrier;
                        }
                    }
                }
            }
            if (op.isOp(ScfDialect.IfOp)) {
                const next_depth = depth + 1;
                if (check_barriers) {
                    if (self.policy.max_nesting) |limit| if (next_depth > limit) return error.NestingExceeded;
                }
                const if_op = ScfDialect.IfOp{ .op = op };
                const plan = try If.of(if_op);
                const branch_u = control_u.join(self.valueUniformity(plan.condition));
                try self.walkBlock(if_op.getThenBlock(), next_depth, while_depth, branch_u, check_barriers);
                if (if_op.getElseBlock()) |else_block| {
                    try self.walkBlock(else_block, next_depth, while_depth, branch_u, check_barriers);
                }
                for (op.results.items, 0..) |*res, idx| {
                    var res_u = branch_u;
                    if (idx < plan.then.yielded.len) {
                        res_u = res_u.join(self.valueUniformity(plan.then.yielded[idx]));
                    }
                    if (plan.otherwise) |otherwise| {
                        if (idx < otherwise.yielded.len) {
                            res_u = res_u.join(self.valueUniformity(otherwise.yielded[idx]));
                        }
                    }
                    _ = try self.joinUniformity(res, res_u);
                }
            } else if (op.isOp(ScfDialect.ForOp)) {
                const next_depth = depth + 1;
                if (check_barriers) {
                    if (self.policy.max_nesting) |limit| if (next_depth > limit) return error.NestingExceeded;
                }
                const for_op = ScfDialect.ForOp{ .op = op };
                const plan = try For.of(for_op);
                const bounds_u = self.valueUniformity(for_op.getLowerBound())
                    .join(self.valueUniformity(for_op.getUpperBound()))
                    .join(self.valueUniformity(for_op.getStep()));
                const loop_u = control_u.join(bounds_u);
                try self.setUniformity(plan.induction, loop_u);
                for (plan.carried, plan.inits) |carried, init_val| {
                    _ = try self.joinUniformity(carried, loop_u.join(self.valueUniformity(init_val)));
                }
                var iter: usize = 0;
                while (iter < plan.carried.len + 2) : (iter += 1) {
                    try self.walkBlock(for_op.getBodyBlock(), next_depth, while_depth, loop_u, false);
                    var changed = false;
                    for (plan.carried, plan.body.yielded) |carried, yielded| {
                        if (try self.joinUniformity(carried, self.valueUniformity(yielded))) {
                            changed = true;
                        }
                    }
                    if (!changed) break;
                }
                if (check_barriers) {
                    try self.walkBlock(for_op.getBodyBlock(), next_depth, while_depth, loop_u, true);
                }
                for (op.results.items, plan.carried) |*res, carried| {
                    _ = try self.joinUniformity(res, self.valueUniformity(carried));
                }
            } else if (op.isOp(ScfDialect.WhileOp)) {
                const next_depth = depth + 1;
                if (check_barriers) {
                    if (self.policy.max_nesting) |limit| if (next_depth > limit) return error.NestingExceeded;
                }
                const while_op = ScfDialect.WhileOp{ .op = op };
                const plan = try While.of(while_op);
                for (plan.before_arguments, plan.inits) |arg, init_val| {
                    _ = try self.joinUniformity(arg, control_u.join(self.valueUniformity(init_val)));
                }
                var loop_u = control_u;
                var iter: usize = 0;
                while (iter < plan.before_arguments.len + 3) : (iter += 1) {
                    try self.walkBlock(while_op.getBeforeBlock(), next_depth, while_depth + 1, loop_u, false);
                    var changed = false;
                    const cond_u = self.valueUniformity(plan.condition);
                    const next_loop_u = loop_u.join(cond_u);
                    if (next_loop_u != loop_u) {
                        loop_u = next_loop_u;
                        changed = true;
                    }
                    for (plan.after_arguments, plan.exits) |after_arg, exit_val| {
                        if (try self.joinUniformity(after_arg, loop_u.join(self.valueUniformity(exit_val)))) {
                            changed = true;
                        }
                    }
                    try self.walkBlock(while_op.getAfterBlock(), next_depth, while_depth + 1, loop_u, false);
                    for (plan.before_arguments, plan.after.yielded) |before_arg, yielded| {
                        if (try self.joinUniformity(before_arg, loop_u.join(self.valueUniformity(yielded)))) {
                            changed = true;
                        }
                    }
                    if (!changed) break;
                }
                if (check_barriers) {
                    try self.walkBlock(while_op.getBeforeBlock(), next_depth, while_depth + 1, loop_u, true);
                    try self.walkBlock(while_op.getAfterBlock(), next_depth, while_depth + 1, loop_u, true);
                }
                for (op.results.items, plan.exits) |*res, exit_val| {
                    _ = try self.joinUniformity(res, loop_u.join(self.valueUniformity(exit_val)));
                }
            } else if (op.results.items.len != 0) {
                const u = self.classifyOpUniformity(op, control_u);
                for (op.results.items) |*res| {
                    _ = try self.joinUniformity(res, u);
                }
            }
        }
    }
};

pub fn prepareStructuredModule(
    allocator: Allocator,
    module: *ir.Operation,
    options: LegalizeOptions,
    out_cause: ?*?passes.PassCause,
) LegalizeError!void {
    if (options.promote_single_cell_allocas) {
        try sinkSingleCellAllocas(allocator, module);
        try runStructuredCleanup(allocator, module, out_cause);
        if (try seedRemainingSingleCellAllocas(allocator, module)) {
            try runStructuredCleanup(allocator, module, out_cause);
        }
        eraseUnusedSingleCellAllocas(module);
    }
    if (options.if_convert_pure_int_ifs) {
        if (try ifConvertPureScfIf(module)) {
            try runStructuredCleanup(allocator, module, out_cause);
        }
    }
}

fn setupError(err: anyerror) LegalizeError {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => error.CompilationFailed,
    };
}

fn runStructuredCleanup(
    allocator: Allocator,
    module: *ir.Operation,
    out_cause: ?*?passes.PassCause,
) LegalizeError!void {
    const ctx = module.getContext();
    var pm = passes.PassManager.init(allocator);
    defer pm.deinit();
    pm.enableVerifier();
    pm.addPass(passes.promotion.createMemoryPromotionPass()) catch |err| return setupError(err);
    pm.addPass(passes.createCanonicalizationPass()) catch |err| return setupError(err);
    pm.addPass(passes.createConstantFoldingPass()) catch |err| return setupError(err);
    pm.addPass(passes.createDeadCodeEliminationPass()) catch |err| return setupError(err);
    switch (pm.run(module, ctx)) {
        .success => {},
        .failure => |failure| {
            lowering.recordPassFailure(
                module,
                &pm,
                failure,
                passes.promotion.memory_promotion_pass_name,
                out_cause,
            );
            return error.CompilationFailed;
        },
    }
}

fn singleCellLocalAllocaElementType(alloca: *ir.Operation) ?ir.Type {
    if (!alloca.isOp(MemrefDialect.AllocaOp)) return null;
    if (alloca.operands.items.len != 0) return null;
    const result = alloca.getResult(0) orelse return null;
    const params = result.type.getDialectParamKey() orelse return null;
    const parsed = MemrefDialect.parseMemrefParams(params) orelse return null;
    if (parsed.size != 1 or parsed.addr_space != .local) return null;
    return alloca.context.getDialectTypeFromName(parsed.element_type_name) catch null;
}

fn allocaUsesPromotable(alloca: *ir.Operation) bool {
    const cell = alloca.getResult(0) orelse return false;
    var use = cell.first_use;
    while (use) |operand| : (use = operand.next_use) {
        const owner: *ir.Operation = @ptrCast(@alignCast(operand.owner));
        const idx_pos: usize = if (owner.isOp(MemrefDialect.LoadOp) and operand.operand_number == 0)
            1
        else if (owner.isOp(MemrefDialect.StoreOp) and operand.operand_number == 1)
            2
        else
            return false;
        const idx_val = owner.getOperand(idx_pos) orelse return false;
        const def = idx_val.getDefiningOp() orelse return false;
        const def_op: *ir.Operation = @ptrCast(@alignCast(def));
        if (!def_op.isOp(ArithDialect.ConstantOp)) return false;
        if (((ArithDialect.ConstantOp{ .op = def_op }).getIntValue() orelse return false) != 0) return false;
    }
    return true;
}

fn collectBlockChain(
    allocator: Allocator,
    start_block: *ir.Block,
    stop_block: *ir.Block,
    out: *std.ArrayListUnmanaged(*ir.Block),
) !void {
    out.clearRetainingCapacity();
    var cursor: ?*ir.Block = start_block;
    while (cursor) |block| {
        try out.append(allocator, block);
        if (block == stop_block) break;
        const parent_op = block.getParentOperation() orelse break;
        cursor = parent_op.getBlock();
    }
    std.mem.reverse(*ir.Block, out.items);
}

fn blockCrossesLoop(from_block: *ir.Block, to_block: *ir.Block) bool {
    var cursor: ?*ir.Block = to_block;
    while (cursor) |block| {
        if (block == from_block) return false;
        const parent_op = block.getParentOperation() orelse return true;
        if (parent_op.isOp(ScfDialect.ForOp) or parent_op.isOp(ScfDialect.WhileOp)) return true;
        cursor = parent_op.getBlock();
    }
    return true;
}

fn cellSelfContainedInOps(cell: *ir.Value, start: ?*ir.Operation, defined_in: bool) struct { ok: bool, defined: bool } {
    var defined = defined_in;
    var cursor = start;
    while (cursor) |op| : (cursor = op.next_op) {
        if (op.isOp(MemrefDialect.LoadOp) and op.getOperand(0) == cell) {
            if (!defined) return .{ .ok = false, .defined = false };
        } else if (op.isOp(MemrefDialect.StoreOp) and op.getOperand(1) == cell) {
            defined = true;
        } else if (op.regions.items.len != 0) {
            if (op.isOp(ScfDialect.IfOp)) {
                const if_op = ScfDialect.IfOp{ .op = op };
                const then_first: ?*ir.Operation = @ptrCast(@alignCast(if_op.getThenBlock().operations.head));
                const then_res = cellSelfContainedInOps(cell, then_first, defined);
                if (!then_res.ok) return .{ .ok = false, .defined = false };
                var else_def = defined;
                if (if_op.getElseBlock()) |else_block| {
                    const else_first: ?*ir.Operation = @ptrCast(@alignCast(else_block.operations.head));
                    const else_res = cellSelfContainedInOps(cell, else_first, defined);
                    if (!else_res.ok) return .{ .ok = false, .defined = false };
                    else_def = else_res.defined;
                }
                defined = then_res.defined and else_def;
            } else if (op.isOp(ScfDialect.ForOp)) {
                const body = (ScfDialect.ForOp{ .op = op }).getBodyBlock();
                const body_first: ?*ir.Operation = @ptrCast(@alignCast(body.operations.head));
                const body_res = cellSelfContainedInOps(cell, body_first, defined);
                if (!body_res.ok) return .{ .ok = false, .defined = false };
            } else if (op.isOp(ScfDialect.WhileOp)) {
                const while_op = ScfDialect.WhileOp{ .op = op };
                const before_first: ?*ir.Operation = @ptrCast(@alignCast(while_op.getBeforeBlock().operations.head));
                const before_res = cellSelfContainedInOps(cell, before_first, defined);
                if (!before_res.ok) return .{ .ok = false, .defined = false };
                const after_first: ?*ir.Operation = @ptrCast(@alignCast(while_op.getAfterBlock().operations.head));
                const after_res = cellSelfContainedInOps(cell, after_first, before_res.defined);
                if (!after_res.ok) return .{ .ok = false, .defined = false };
                defined = before_res.defined;
            } else {
                return .{ .ok = false, .defined = false };
            }
        }
    }
    return .{ .ok = true, .defined = defined };
}

fn collectAllocasInBlock(
    allocator: Allocator,
    block: *ir.Block,
    out: *std.ArrayListUnmanaged(*ir.Operation),
) !void {
    var cursor: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
    while (cursor) |op| {
        const next = op.next_op;
        if (singleCellLocalAllocaElementType(op) != null) try out.append(allocator, op);
        for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |nested| try collectAllocasInBlock(allocator, nested, out);
        }
        cursor = next;
    }
}

fn sinkSingleCellAllocas(allocator: Allocator, module: *ir.Operation) LegalizeError!void {
    const region = module.getRegion(0) orelse return;
    const mod_block = region.getEntryBlock() orelse return;
    var allocas: std.ArrayListUnmanaged(*ir.Operation) = .empty;
    defer allocas.deinit(allocator);
    var shared: std.ArrayListUnmanaged(*ir.Block) = .empty;
    defer shared.deinit(allocator);
    var chain: std.ArrayListUnmanaged(*ir.Block) = .empty;
    defer chain.deinit(allocator);

    var funcs = mod_block.getOperations();
    while (funcs.next()) |func_op| {
        if (!func_op.isOp(FuncDialect.FuncOp)) continue;
        const func_region = func_op.getRegion(0) orelse continue;
        const entry = func_region.getEntryBlock() orelse continue;
        allocas.clearRetainingCapacity();
        collectAllocasInBlock(allocator, entry, &allocas) catch return error.OutOfMemory;
        for (allocas.items) |alloca| {
            const cell = alloca.getResult(0) orelse continue;
            if (cell.first_use == null) {
                alloca.erase();
                continue;
            }
            if (!allocaUsesPromotable(alloca)) continue;
            const orig_block = alloca.getBlock() orelse continue;
            const first_owner: *ir.Operation = @ptrCast(@alignCast(cell.first_use.?.owner));
            const first_block = first_owner.getBlock() orelse continue;
            collectBlockChain(allocator, first_block, orig_block, &shared) catch return error.OutOfMemory;
            if (shared.items.len == 0 or shared.items[0] != orig_block) continue;
            var use = cell.first_use.?.next_use;
            while (use) |operand| : (use = operand.next_use) {
                const owner: *ir.Operation = @ptrCast(@alignCast(operand.owner));
                const use_block = owner.getBlock() orelse {
                    shared.clearRetainingCapacity();
                    break;
                };
                collectBlockChain(allocator, use_block, orig_block, &chain) catch return error.OutOfMemory;
                var common: usize = 0;
                const limit = @min(shared.items.len, chain.items.len);
                while (common < limit and shared.items[common] == chain.items[common]) : (common += 1) {}
                shared.shrinkRetainingCapacity(common);
                if (shared.items.len <= 1) break;
            }
            if (shared.items.len <= 1) continue;
            const target_block = shared.items[shared.items.len - 1];
            if (target_block == orig_block) continue;
            if (blockCrossesLoop(orig_block, target_block)) {
                const target_first: ?*ir.Operation = @ptrCast(@alignCast(target_block.operations.head));
                if (!cellSelfContainedInOps(cell, target_first, false).ok) continue;
            }
            const dest_first: ?*ir.Operation = @ptrCast(@alignCast(target_block.operations.head));
            if (dest_first) |first_op| {
                alloca.moveBefore(first_op) catch return error.OutOfMemory;
            } else {
                alloca.moveToEnd(target_block) catch return error.OutOfMemory;
            }
        }
    }
}

fn seedRemainingSingleCellAllocas(allocator: Allocator, module: *ir.Operation) LegalizeError!bool {
    const region = module.getRegion(0) orelse return false;
    const mod_block = region.getEntryBlock() orelse return false;
    const ctx = module.getContext();
    var allocas: std.ArrayListUnmanaged(*ir.Operation) = .empty;
    defer allocas.deinit(allocator);
    var seeded = false;

    var funcs = mod_block.getOperations();
    while (funcs.next()) |func_op| {
        if (!func_op.isOp(FuncDialect.FuncOp)) continue;
        const func_region = func_op.getRegion(0) orelse continue;
        const entry = func_region.getEntryBlock() orelse continue;
        allocas.clearRetainingCapacity();
        collectAllocasInBlock(allocator, entry, &allocas) catch return error.OutOfMemory;
        for (allocas.items) |alloca| {
            const elem_type = singleCellLocalAllocaElementType(alloca) orelse continue;
            const cell = alloca.getResult(0) orelse continue;
            if (cell.first_use == null) continue;
            if (!allocaUsesPromotable(alloca)) continue;
            const block = alloca.getBlock() orelse continue;
            const loc = alloca.getLoc();
            const type_name = elem_type.getDialectTypeName() orelse continue;
            const kind = dialects.arith.scalarKindFromTypeName(type_name) orelse continue;
            const index_type = ArithDialect.getIndexType(ctx) catch return error.OutOfMemory;
            const zero_idx = ArithDialect.ConstantOp.createInt(ctx, loc, index_type, 0) catch return error.OutOfMemory;
            const zero_val = if (dialects.arith.types.scalarDescriptor(kind).class == .float)
                ArithDialect.ConstantOp.createFloat(ctx, loc, elem_type, 0.0) catch return error.OutOfMemory
            else if (kind == .bool)
                ArithDialect.ConstantOp.createBool(ctx, loc, false) catch return error.OutOfMemory
            else
                ArithDialect.ConstantOp.createInt(ctx, loc, elem_type, 0) catch return error.OutOfMemory;
            const store_op = MemrefDialect.StoreOp.create(
                ctx,
                loc,
                zero_val.getResult(),
                cell,
                zero_idx.getResult(),
            ) catch return error.OutOfMemory;
            if (alloca.next_op) |after| {
                block.addOperation(zero_idx.op) catch return error.OutOfMemory;
                zero_idx.op.moveBefore(after) catch return error.OutOfMemory;
                block.addOperation(zero_val.op) catch return error.OutOfMemory;
                zero_val.op.moveBefore(after) catch return error.OutOfMemory;
                block.addOperation(store_op.op) catch return error.OutOfMemory;
                store_op.op.moveBefore(after) catch return error.OutOfMemory;
            } else {
                block.addOperation(zero_idx.op) catch return error.OutOfMemory;
                block.addOperation(zero_val.op) catch return error.OutOfMemory;
                block.addOperation(store_op.op) catch return error.OutOfMemory;
            }
            seeded = true;
        }
    }
    return seeded;
}

fn eraseUnusedSingleCellAllocas(module: *ir.Operation) void {
    const region = module.getRegion(0) orelse return;
    const mod_block = region.getEntryBlock() orelse return;
    var funcs = mod_block.getOperations();
    while (funcs.next()) |func_op| {
        if (!func_op.isOp(FuncDialect.FuncOp)) continue;
        const func_region = func_op.getRegion(0) orelse continue;
        const entry = func_region.getEntryBlock() orelse continue;
        eraseUnusedAllocasInBlock(entry);
    }
}

fn eraseUnusedAllocasInBlock(block: *ir.Block) void {
    var cursor: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
    while (cursor) |op| {
        const next = op.next_op;
        if (singleCellLocalAllocaElementType(op) != null) {
            if (op.getResult(0)) |cell| {
                if (cell.first_use == null) {
                    op.erase();
                    cursor = next;
                    continue;
                }
            }
        }
        for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |nested| eraseUnusedAllocasInBlock(nested);
        }
        cursor = next;
    }
}

fn ifConvertPureScfIf(module: *ir.Operation) LegalizeError!bool {
    const region = module.getRegion(0) orelse return false;
    const mod_block = region.getEntryBlock() orelse return false;
    var changed = false;
    var funcs = mod_block.getOperations();
    while (funcs.next()) |func_op| {
        if (!func_op.isOp(FuncDialect.FuncOp)) continue;
        const func_region = func_op.getRegion(0) orelse continue;
        const entry = func_region.getEntryBlock() orelse continue;
        if (try ifConvertBlock(entry)) changed = true;
    }
    return changed;
}

fn ifConvertBlock(block: *ir.Block) LegalizeError!bool {
    var changed = false;
    var cursor: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
    while (cursor) |op| {
        const next = op.next_op;
        for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |nested| {
                if (try ifConvertBlock(nested)) changed = true;
            }
        }
        if (op.isOp(ScfDialect.IfOp)) {
            if (try tryIfConvertOp(block, op)) changed = true;
        }
        cursor = next;
    }
    return changed;
}

fn singleRegionBlock(region: *ir.Region) ?*ir.Block {
    var blocks = region.getBlocks();
    const first = blocks.next() orelse return null;
    if (blocks.next() != null) return null;
    return first;
}

fn tryIfConvertOp(parent_block: *ir.Block, if_op: *ir.Operation) LegalizeError!bool {
    if (if_op.operands.items.len != 1) return false;
    const then_region = if_op.getRegion(0) orelse return false;
    const then_block = singleRegionBlock(then_region) orelse return false;
    const else_block: ?*ir.Block = if (if_op.getRegion(1)) |else_region|
        singleRegionBlock(else_region) orelse return false
    else
        null;

    if (if_op.results.items.len == 0) {
        if (blockHasOnlyYield(then_block) and (else_block == null or blockHasOnlyYield(else_block.?))) {
            if_op.erase();
            return true;
        }
        return false;
    }

    const eb = else_block orelse return false;
    const then_yield = blockPureIntYield(then_block) orelse return false;
    const else_yield = blockPureIntYield(eb) orelse return false;
    if (then_yield.yield.operands.items.len != if_op.results.items.len) return false;
    if (else_yield.yield.operands.items.len != if_op.results.items.len) return false;
    if (then_yield.op_count + else_yield.op_count > 64) return false;

    for (if_op.results.items) |*res| {
        const kind = dialects.arith.scalarKindFromType(res.type) orelse return false;
        if (dialects.arith.scalarKindIsFloat(kind)) return false;
    }

    try moveNonYieldOpsBefore(then_block, if_op);
    try moveNonYieldOpsBefore(eb, if_op);

    const ctx = if_op.getContext();
    const cond = if_op.getOperand(0) orelse return false;
    for (if_op.results.items, 0..) |*res, i| {
        const then_val = then_yield.yield.getOperand(i) orelse return false;
        const else_val = else_yield.yield.getOperand(i) orelse return false;
        if (then_val == else_val) {
            res.replaceAllUsesWith(then_val);
        } else {
            const sel = ArithDialect.SelectOp.create(ctx, if_op.location, cond, then_val, else_val) catch return error.OutOfMemory;
            parent_block.addOperation(sel.op) catch return error.OutOfMemory;
            sel.op.moveBefore(if_op) catch return error.CompilationFailed;
            res.replaceAllUsesWith(sel.getResult());
        }
    }
    if_op.erase();
    return true;
}

fn blockHasOnlyYield(block: *ir.Block) bool {
    var it = block.getOperations();
    while (it.next()) |op| {
        if (!op.isOp(ScfDialect.YieldOp)) return false;
    }
    return true;
}

const PureYieldInfo = struct {
    yield: *ir.Operation,
    op_count: usize,
};

fn blockPureIntYield(block: *ir.Block) ?PureYieldInfo {
    var yield_op: ?*ir.Operation = null;
    var count: usize = 0;
    var it = block.getOperations();
    while (it.next()) |op| {
        if (op.isOp(ScfDialect.YieldOp)) {
            if (yield_op != null) return null;
            yield_op = op;
            continue;
        }
        if (!isUnconditionallyPureIntOp(op)) return null;
        count += 1;
    }
    return .{
        .yield = yield_op orelse return null,
        .op_count = count,
    };
}

fn isUnconditionallyPureIntOp(op: *ir.Operation) bool {
    if (op.regions.items.len != 0) return false;
    for (op.operands.items) |operand| {
        const kind = dialects.arith.scalarKindFromType(operand.value.type) orelse return false;
        if (dialects.arith.scalarKindIsFloat(kind)) return false;
    }
    for (op.results.items) |res| {
        const kind = dialects.arith.scalarKindFromType(res.type) orelse return false;
        if (dialects.arith.scalarKindIsFloat(kind)) return false;
    }
    if (op.isOp(ArithDialect.ConstantOp) or
        op.isOp(ArithDialect.AddOp) or
        op.isOp(ArithDialect.SubOp) or
        op.isOp(ArithDialect.MulOp) or
        op.isOp(ArithDialect.UmulhiOp) or
        op.isOp(ArithDialect.AndOp) or
        op.isOp(ArithDialect.OrOp) or
        op.isOp(ArithDialect.XorOp) or
        op.isOp(ArithDialect.NotOp) or
        op.isOp(ArithDialect.CmpOp) or
        op.isOp(ArithDialect.SelectOp) or
        op.isOp(ArithDialect.MinOp) or
        op.isOp(ArithDialect.MaxOp) or
        op.isOp(ArithDialect.NegOp) or
        op.isOp(ArithDialect.AbsOp) or
        op.isOp(ArithDialect.CastOp) or
        op.isOp(ArithDialect.BitcastOp))
    {
        return true;
    }
    if (op.isOp(ArithDialect.ShlOp) or op.isOp(ArithDialect.ShrOp) or op.isOp(ArithDialect.UshrOp)) {
        if (op.operands.items.len != 2 or op.results.items.len != 1) return false;
        const kind = dialects.arith.scalarKindFromType(op.results.items[0].type) orelse return false;
        return shiftAmountUnconditionallyInBounds(op.operands.items[1].value, dialects.arith.scalarBitWidth(kind));
    }
    return false;
}

fn shiftAmountUnconditionallyInBounds(val: *ir.Value, bit_width: u8) bool {
    const def_ptr = val.getDefiningOp() orelse return false;
    const def: *ir.Operation = @ptrCast(@alignCast(def_ptr));
    if (def.isOp(ArithDialect.ConstantOp)) {
        const c = (ArithDialect.ConstantOp{ .op = def }).getIntValue() orelse return false;
        return c >= 0 and c < bit_width;
    }
    if (def.isOp(ArithDialect.AndOp) and def.operands.items.len == 2) {
        inline for (0..2) |idx| {
            if (def.operands.items[idx].value.getDefiningOp()) |mask_ptr| {
                const mask_op: *ir.Operation = @ptrCast(@alignCast(mask_ptr));
                if (mask_op.isOp(ArithDialect.ConstantOp)) {
                    if ((ArithDialect.ConstantOp{ .op = mask_op }).getIntValue()) |mask| {
                        if (mask >= 0 and mask < bit_width) return true;
                    }
                }
            }
        }
    }
    return false;
}

fn moveNonYieldOpsBefore(source: *ir.Block, anchor: *ir.Operation) LegalizeError!void {
    var cursor: ?*ir.Operation = @ptrCast(@alignCast(source.operations.head));
    while (cursor) |op| {
        const next = op.next_op;
        if (!op.isOp(ScfDialect.YieldOp)) {
            op.moveBefore(anchor) catch return error.CompilationFailed;
        }
        cursor = next;
    }
}
