const std = @import("std");
const choir = @import("choir");

const dialect = @import("dialect.zig");
const hoist = @import("hoist.zig");
const data_owner = @import("data/root.zig");
const signature = @import("signature.zig");
const closure_owner = @import("closure_plan.zig");
const weight_owner = @import("weight.zig");
const Emission = @import("emission.zig").Emission;

const types = @import("conversion/types.zig");
const buffer_placement = @import("conversion/buffer_placement.zig");
const inlining_mod = @import("conversion/inlining.zig");
const context = @import("conversion/context.zig");
const weight_status = @import("conversion/weight_status.zig");
const data_closures = @import("conversion/data_closures.zig");
pub const removeEmptyShapeChains = data_closures.removeEmptyShapeChains;
pub const isWrittenRoll = data_closures.isWrittenRoll;
const emit_lanes = @import("conversion/emit_lanes.zig");
const emit_scalar = @import("conversion/emit_scalar.zig");
const emit_core = @import("conversion/emit_core.zig");
const hybrid_mod = @import("conversion/hybrid.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const BuiltinDialect = choir.dialects.BuiltinDialect;
const FuncDialect = choir.dialects.FuncDialect;
const MemrefDialect = choir.dialects.MemrefDialect;

pub const default_closure_heap_bytes = types.default_closure_heap_bytes;
pub const closure_frame_words = types.closure_frame_words;
pub const uniform_symbol = types.uniform_symbol;
pub const word_symbol = types.word_symbol;
pub const entry_symbol = types.entry_symbol;
pub const hold_symbol = types.hold_symbol;
pub const stagedLanes = types.stagedLanes;
pub const max_loop_lanes = types.max_loop_lanes;
pub const Error = types.Error;
pub const carried_mnemonics = types.carried_mnemonics;
pub const reduction_partials = types.reduction_partials;
pub const Discharge = types.Discharge;
pub const Precision = types.Precision;
pub const Options = types.Options;
pub const Search = types.Search;
pub const max_status_words = types.max_status_words;
pub const Reason = types.Reason;
pub const lost_flag = types.lost_flag;
pub const ArenaPlace = types.ArenaPlace;
pub const Workspace = types.Workspace;
pub const Image = types.Image;
pub const scratchBytes = inlining_mod.scratchBytes;

const Conversion = context.Conversion;
const Frame = inlining_mod.Frame;
const OutlinedHelpers = inlining_mod.OutlinedHelpers;
const Value = types.Value;

pub fn step(self: *Conversion) Error!void {
    const inlining = self.inlining.work;
    std.debug.assert(inlining.depth > 0);
    const frame = &inlining.frames.at(inlining.depth - 1).*;
    if (frame.pending) |passed| try inlining.retire(passed, frame.environment);
    const op = frame.operations.next() orelse return Error.MalformedModule;
    if (self.data.closure_plan != null and frame.closure_mark == null) {
        frame.closure_mark = try self.words().load(frame.target, try self.globalView(frame.target, self.data.closure_cursor));
    }
    frame.pending = op;
    frame.stepping = try weight_status.activity(self, frame, op);
    inlining.placement.begin(op, frame.environment);
    const name = op.name.name;
    if (std.mem.eql(u8, name, "church.real_widen")) {
        const operand = op.getOperand(0) orelse return Error.MalformedModule;
        const result = op.getResult(0) orelse return Error.MalformedModule;
        const from = signature.Numeric.of(try signature.keyOf(operand)) orelse return Error.MalformedModule;
        const to = signature.Numeric.of(try signature.keyOf(result)) orelse return Error.MalformedModule;
        if (!from.widensTo(to)) return Error.MalformedModule;
    }
    if (try signature.numericLiteralValid(self.scratch(), op) == false) {
        try weight_status.latchStatus(
            self,
            frame,
            try self.emptyLane(frame.target, .boolean, false),
            .numerical,
        );
    }
    const mnemonic = weight_owner.parseMnemonic(name) orelse return Error.MnemonicNotCarried;
    switch (try weight_owner.rule(mnemonic, op, self.status.weights)) {
        .linear, .structural, .reduce => {},
        else => |wide| return weight_status.stepWeight(self, frame, op, wide),
    }
    const environment = frame.environment;
    const relayed = try weight_status.relays(self, frame, op);
    const built: *ir.Operation = switch (mnemonic) {
        .state_loop => {
            if (try hybrid_mod.tryOffload(self, frame, op, .state_loop, step)) return;
            return emit_core.stepLoop(self, frame, op);
        },
        .yield => {
            try emit_core.stepYield(self, frame, op);
            return inlining.retire(op, environment);
        },
        .nat_add => return emit_scalar.emitNatAdd(self, frame, op),
        .nat_mul => return emit_scalar.emitNatMul(self, frame, op),
        .nat_floor => return emit_scalar.emitNatFloor(self, frame, op),
        .fail => return weight_status.emitFail(self, frame, op),
        .real_classify => return weight_status.emitGuard(self, frame, op),
        .lam => return if (self.data.closure_plan != null) data_closures.emitClosure(self, frame, op) else inlining_mod.emitLam(inlining, frame, op),
        .app => return if (self.data.closure_plan != null) data_closures.emitClosureApp(self, frame, op) else inlining_mod.emitApp(inlining, frame, op),
        .unit => {
            const result = op.getResult(0) orelse return Error.MalformedModule;
            return inlining.bind(&frame.environment, result, try Value.fromLanes(&.{}));
        },
        .pair => return emit_core.emitPair(self, frame, op),
        .first, .second => return emit_core.emitProjection(self, frame, op),
        .inl, .inr => return emit_core.emitInjection(self, frame, op),
        .select => return emit_core.emitSelect(self, frame, op),
        .case, .value_case => return emit_core.emitCase(self, frame, op),
        .real_widen => {
            const value = try inlining.scalar(environment, op, 0);
            if (!value.type.eql(self.ir.real)) return Error.MalformedModule;
            const result = op.getResult(0) orelse return Error.MalformedModule;
            return inlining.bind(&frame.environment, result, .{ .scalar = value });
        },
        .ret => {
            const value = try inlining.operand(environment, op, 0);
            const result = op.getResult(0) orelse return Error.MalformedModule;
            return inlining.bind(&frame.environment, result, value);
        },
        .data_chain => return stepDataChain(self, frame, op),
        .data_roll => return stepData(self, frame, op, .roll),
        .data_unroll => return stepData(self, frame, op, .unroll),
        .data_fold => return stepData(self, frame, op, .fold),
        .positions => return data_closures.stepPositions(self, frame, op),
        .shape_chain => return data_closures.stepShapeChain(self, frame, op),
        .tabulate => {
            if (self.lanes.arena_allocator != null and signature.holdsHead(try signature.keyOf(op.getResult(0) orelse return Error.MalformedModule), .arrow))
                return emit_lanes.laneTable(self, frame, op);
            if (try hybrid_mod.tryOffload(self, frame, op, .tabulate, step)) return;
            return emit_core.emitMap(self, frame, op, false);
        },
        .vmap => {
            if (try hybrid_mod.tryOffload(self, frame, op, .vmap, step)) return;
            return emit_core.emitMap(self, frame, op, true);
        },
        .tensor_index => return emit_core.emitTensorIndex(self, frame, op),
        .dot_general => {
            if (try hybrid_mod.tryOffload(self, frame, op, .dot_general, step)) return;
            return emit_core.emitDotGeneral(self, frame, op);
        },
        .scatter_add => {
            if (try hybrid_mod.tryOffload(self, frame, op, .scatter_add, step)) return;
            return emit_core.emitScatterAdd(self, frame, op);
        },
        .index_add => return emit_scalar.emitIndexArith(self, frame, op, true),
        .index_sub => return emit_scalar.emitIndexArith(self, frame, op, false),
        .index_eq => return emit_scalar.emitIndexEq(self, frame, op),
        .index => return emit_scalar.emitIndex(self, frame, op),
        .tensor => return emit_core.emitTensorLiteral(self, frame, op),
        .categorical => {
            if (try hybrid_mod.tryOffload(self, frame, op, .categorical, step)) return;
            return emit_core.emitCategorical(self, frame, op);
        },
        .require_positive_total => {
            if (try hybrid_mod.tryOffload(self, frame, op, .require_positive_total, step)) return;
            return emit_core.emitRequirePositiveTotal(self, frame, op);
        },
        .reduce_sum => {
            if (try hybrid_mod.tryOffload(self, frame, op, .reduce_sum, step)) return;
            return emit_core.emitReduce(self, frame, op, .sum);
        },
        .reduce_max => {
            if (try hybrid_mod.tryOffload(self, frame, op, .reduce_max, step)) return;
            return emit_core.emitReduce(self, frame, op, .max);
        },
        .reduce_min => {
            if (try hybrid_mod.tryOffload(self, frame, op, .reduce_min, step)) return;
            return emit_core.emitReduce(self, frame, op, .min);
        },
        .reduce_prod => {
            if (try hybrid_mod.tryOffload(self, frame, op, .reduce_prod, step)) return;
            return emit_core.emitReduce(self, frame, op, .prod);
        },
        .uniform => if (self.lanes.arena_allocator != null or self.core.addressed_draws) {
            const source = op.getResult(0) orelse return Error.MalformedModule;
            return inlining.bind(&frame.environment, source, .{ .scalar = try emit_lanes.drawUniform(self, frame.target) });
        } else try emit_scalar.emitUniform(self, frame),
        .real_exp => try emit_scalar.emitAnalytic(self, frame, op, .exp),
        .real_log => try emit_scalar.emitAnalytic(self, frame, op, .log),
        .real_lgamma => try emit_scalar.emitAnalytic(self, frame, op, .lgamma),
        .real_log1p => try emit_scalar.emitAnalytic(self, frame, op, .log1p),
        .real_sin => try emit_scalar.emitAnalytic(self, frame, op, .sin),
        .real_cos => try emit_scalar.emitAnalytic(self, frame, op, .cos),
        .real_normal_cdf => try emit_scalar.emitAnalytic(self, frame, op, .normal_cdf),
        .real_log_normal_cdf => try emit_scalar.emitAnalytic(self, frame, op, .log_normal_cdf),
        .real_tanh => try emit_scalar.emitAnalytic(self, frame, op, .tanh),
        .real_logistic => try emit_scalar.emitAnalytic(self, frame, op, .logistic),
        .real_sqrt => try emit_scalar.emitAnalytic(self, frame, op, .sqrt),
        .real_pi => try emit_scalar.emitAnalytic(self, frame, op, .pi),
        .real_add => try emit_scalar.emitBinary(self, frame, op, .add),
        .real_mul => try emit_scalar.emitBinary(self, frame, op, .mul),
        .real_sub => try emit_scalar.emitBinary(self, frame, op, .sub),
        .real_div => try emit_scalar.emitBinary(self, frame, op, .div),
        .real, .nnreal, .positive, .interval => try emit_scalar.realLiteral(self, op),
        .bool => try emit_scalar.boolLiteral(self, op),
        .nat => try emit_scalar.natLiteral(self, op),
        .atom => try emit_scalar.atomLiteral(self, op),
        .nat_to_real => try emit_scalar.emitNatToReal(self, frame, op),
        .nat_sub => try emit_scalar.emitNatSub(self, frame, op),
        .nat_div => try emit_scalar.emitNatDiv(self, frame, op),
        .nat_mod => try emit_scalar.emitNatMod(self, frame, op),
        .nat_lt => try emit_scalar.emitNatLt(self, frame, op),
        .atom_eq => try emit_scalar.emitAtomEq(self, frame, op),
        .real_lt => try emit_scalar.emitRealLt(self, frame, op),
        .real_neg => try emit_scalar.emitRealNeg(self, frame, op),
        .to_nnreal => try emit_scalar.emitToNnreal(self, frame, op),
    };
    const emitted = try self.place(frame.target, built);
    const source = op.getResult(0) orelse return Error.MalformedModule;
    const value = Value{ .scalar = emitted };
    try weight_status.latchProductLost(self, frame, op, value.scalar);
    if (weight_status.numericProducer(name, self.status.weights) and !relayed) {
        try weight_status.checkNumericResult(self, frame, try signature.keyOf(source), value);
    }
    try inlining.bind(&frame.environment, source, value);
}

pub fn stepData(self: *Conversion, frame: *Frame, op: *ir.Operation, kind: data_closures.DataStep) Error!void {
    if (self.lanes.arena_allocator != null) return switch (kind) {
        .roll => data_closures.writtenRoll(self, frame, op),
        .fold => emit_lanes.laneFold(self, frame, op),
        .unroll => Error.TensorBesideMemory,
    };
    if (op.getNumRegions() != 0 or op.getNumResults() != 1) return Error.MalformedModule;
    if (op.getNumOperands() != @as(usize, if (kind == .fold) 2 else 1)) return Error.MalformedModule;
    const arena = self.data.arena orelse return switch (kind) {
        .roll => data_closures.writtenRoll(self, frame, op),
        .fold => emit_core.emitStaticWordFold(self, frame, op),
        .unroll => Error.DataPolicyMissing,
    };
    switch (kind) {
        .roll => try data_closures.emitRoll(self, frame, op, arena),
        .unroll => try data_closures.emitUnroll(self, frame, op, arena),
        .fold => try data_closures.emitDataFold(self, frame, op, arena),
    }
}

pub fn stepDataChain(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return emit_lanes.laneChain(self, frame, op);
    if (op.getNumOperands() != 3 or op.getNumResults() != 1) return Error.MalformedModule;
    try data_closures.emitDataChain(self, frame, op, self.data.arena orelse return Error.DataPolicyMissing);
}

pub fn lowerLanesBody(
    ctx: *ir.Context,
    module_allocator: std.mem.Allocator,
    program: *ir.Block,
    converted_body: *ir.Block,
    entry: *ir.Block,
    shape: signature.Signature,
    input: *ir.Value,
    image: ?Image,
    allocator: std.mem.Allocator,
    options: Options,
) Error!u32 {
    inlining_mod.arms_storage = .{};
    inlining_mod.owners_storage = .{};
    defer inlining_mod.arms_storage.deinit(module_allocator);
    defer inlining_mod.owners_storage.deinit(module_allocator);
    try inlining_mod.markArms(module_allocator, program, &inlining_mod.arms_storage, &inlining_mod.owners_storage);
    const real = ArithDialect.getScalarType(ctx, if (options.precision == .f32) .f32 else .f64) catch return Error.OutOfMemory;
    const natural = ArithDialect.getScalarType(ctx, .u64) catch return Error.OutOfMemory;
    const index = ArithDialect.getIndexType(ctx) catch return Error.OutOfMemory;
    var workspace: Workspace = .{ .budget = 0 };
    var emission = Emission{ .allocator = converted_body.allocator };
    defer emission.deinit();
    var literal_use: signature.LiteralUse = .{};
    var conv = Conversion{
        .ir = .{
            .ctx = ctx,
            .module = converted_body,
            .entry = entry,
            .signature = shape,
            .input = input,
            .output = input,
            .work = input,
            .chain = input,
            .workspace = &workspace,
            .real = real,
            .precision = options.precision,
            .natural = natural,
            .index = index,
            .emission = &emission,
            .literals = &literal_use,
        },
        .inlining = .{
            .work = &inlining_mod.inlining_storage,
            .arms = &inlining_mod.arms_storage,
        },
        .status = .{
            .weights = options.weights,
        },
        .data = .{
            .data_policy = null,
        },
        .lanes = .{
            .arena_allocator = allocator,
            .image = image,
        },
    };
    try inlining_mod.inlining_storage.begin(converted_body.allocator);
    defer inlining_mod.inlining_storage.end();
    conv.data.fold_count = 0;
    inlining_mod.inlining_storage.placement.reset(options.reuse);
    try emit_lanes.enterLanes(&conv, program);
    while (true) {
        if (conv.inlining.work.depth == 0) return conv.lanes.draw_site;
        try step(&conv);
    }
}

pub fn convert(ctx: *ir.Context, module: *ir.Operation, workspace: *Workspace) Error!*ir.Operation {
    return convertWith(ctx, module, workspace, .{});
}

pub const HybridResult = struct {
    module: *ir.Operation,
    offloaded_count: usize,
    draw_sites: u32,
    applied: Options,
};

pub fn convertWith(
    ctx: *ir.Context,
    module: *ir.Operation,
    workspace: *Workspace,
    options: Options,
) Error!*ir.Operation {
    return convertInner(ctx, module, workspace, options, false, null);
}

pub fn convertAddressed(
    ctx: *ir.Context,
    module: *ir.Operation,
    workspace: *Workspace,
    options: Options,
) Error!*ir.Operation {
    return convertInner(ctx, module, workspace, options, true, null);
}

pub fn convertHybrid(
    ctx: *ir.Context,
    module: *ir.Operation,
    workspace: *Workspace,
    allocator: std.mem.Allocator,
    options: Options,
) Error!HybridResult {
    const body = try signature.programBlock(try signature.programOf(module));
    var hybrid_state = try hybrid_mod.HybridState.init(allocator, body, options.precision);
    defer hybrid_state.deinit();
    const out = try convertInner(ctx, module, workspace, options, true, &hybrid_state);
    return .{
        .module = out,
        .offloaded_count = hybrid_state.offloaded_count,
        .draw_sites = workspace.draw_sites,
        .applied = options,
    };
}

fn convertInner(
    ctx: *ir.Context,
    module: *ir.Operation,
    workspace: *Workspace,
    options: Options,
    addressed_draws: bool,
    hybrid_state: ?*hybrid_mod.HybridState,
) Error!*ir.Operation {
    const loc = ir.Location.getUnknown();
    const body = try signature.programBlock(try signature.programOf(module));
    const shape = try signature.of(module.allocator, module);
    defer shape.deinit(module.allocator);
    if (options.hoist) _ = try hoist.run(body.allocator, body);
    const needs_closures = try closure_owner.needed(body);
    if (hybrid_state != null) {
        try hoist.projections(body, .hybrid);
    } else if (needs_closures) {
        try hoist.projections(body, .{ .captures = options.weights });
    }
    inlining_mod.arms_storage = .{};
    inlining_mod.owners_storage = .{};
    defer inlining_mod.arms_storage.deinit(module.allocator);
    defer inlining_mod.owners_storage.deinit(module.allocator);
    try inlining_mod.markArms(module.allocator, body, &inlining_mod.arms_storage, &inlining_mod.owners_storage);
    const real = ArithDialect.getScalarType(ctx, .f64) catch return Error.OutOfMemory;
    const natural = ArithDialect.getScalarType(ctx, .u64) catch return Error.OutOfMemory;
    const index = ArithDialect.getIndexType(ctx) catch return Error.OutOfMemory;
    const words = MemrefDialect.getMemrefTypeDynamic(ctx, natural, .host) catch
        return Error.OutOfMemory;
    const converted = BuiltinDialect.ModuleOp.create(ctx, loc) catch return Error.OutOfMemory;
    errdefer converted.op.erase();
    const parameters = [_]@TypeOf(words){ words, words, words, words, words };
    const count: usize = if (options.held) 5 else 4;
    const function = FuncDialect.FuncOp.create(
        ctx,
        loc,
        entry_symbol,
        parameters[0..count],
        &.{},
    ) catch
        return Error.OutOfMemory;
    converted.getBodyBlock().addOperation(function.op) catch return Error.OutOfMemory;
    const entry = function.getEntryBlock();
    const buffers = entry.arguments.items;
    if (buffers.len != count) return Error.MalformedModule;
    workspace.need = 0;
    workspace.sum = 0;
    workspace.refused = null;
    workspace.status = null;
    workspace.data_exhausted = null;
    workspace.data_input = null;
    workspace.hybrid_exhausted = null;
    workspace.draw_sites = 0;
    workspace.closure_exhausted = null;
    workspace.closure_heap_exhausted = null;
    workspace.closure_heap_bytes = workspace.closure_heap;
    workspace.closure_frame_bytes = workspace.closure_frames;
    const source_program = try signature.programOf(module);
    if (source_program.getAttr("closure_heap_bytes") != null) {
        const attribute = source_program.getAttrAs(ir.Attribute.IntegerAttr, "closure_heap_bytes") orelse return Error.MalformedModule;
        const value = attribute.getValue();
        if (value < 0) return Error.MalformedModule;
        workspace.closure_heap_bytes = std.math.cast(u64, value) orelse return Error.MalformedModule;
    }
    if (workspace.closure_heap_bytes % @sizeOf(u64) != 0 or workspace.closure_heap_bytes > std.math.maxInt(i64)) return Error.MalformedModule;
    if (source_program.getAttr("closure_frame_bytes") != null) {
        const attribute = source_program.getAttrAs(ir.Attribute.IntegerAttr, "closure_frame_bytes") orelse return Error.MalformedModule;
        const value = attribute.getValue();
        if (value < 0) return Error.MalformedModule;
        workspace.closure_frame_bytes = std.math.cast(u64, value) orelse return Error.MalformedModule;
    }
    if (workspace.closure_frame_bytes % @sizeOf(u64) != 0 or workspace.closure_frame_bytes > std.math.maxInt(i64)) return Error.MalformedModule;
    var closures: ?closure_owner.Plan = if (needs_closures) try closure_owner.Plan.initWithHeld(converted.op.allocator, body, options.weights, options.held) else null;
    defer if (closures) |*held| held.deinit();
    var outlined = try OutlinedHelpers.init(converted.op.allocator, body, options.reuse, if (closures) |*held| held else null);
    defer outlined.deinit();
    const source_status = try weight_status.statusRequired(body, options.weights);
    const positive = closures != null or source_status or hybrid_state != null;
    var emission = Emission{ .allocator = converted.op.allocator };
    defer emission.deinit();
    var literal_use: signature.LiteralUse = .{};
    var conversion = Conversion{
        .ir = .{
            .ctx = ctx,
            .module = converted.getBodyBlock(),
            .entry = entry,
            .signature = shape,
            .input = buffers[0],
            .output = buffers[1],
            .work = buffers[2],
            .chain = buffers[3],
            .held = if (options.held) buffers[4] else null,
            .workspace = workspace,
            .real = real,
            .natural = natural,
            .index = index,
            .emission = &emission,
            .literals = &literal_use,
        },
        .inlining = .{
            .work = &inlining_mod.inlining_storage,
            .arms = &inlining_mod.arms_storage,
        },
        .status = .{
            .weights = options.weights,
            .discharge = options.discharge,
            .relay = options.relay,
        },
        .data = .{
            .outlined = &outlined,
            .closure_plan = if (closures) |*held| held else null,
            .compact_arena = options.compact_arena,
            .data_policy = try data_owner.Policy.parse(try signature.programOf(module)),
        },
        .core = .{
            .search = options.categorical,
            .addressed_draws = addressed_draws,
        },
        .hybrid = hybrid_state,
    };
    try inlining_mod.inlining_storage.begin(converted.op.allocator);
    defer inlining_mod.inlining_storage.end();
    conversion.data.fold_count = 0;
    conversion.data.chain_count = 0;
    inlining_mod.inlining_storage.placement.reset(options.reuse);
    if (positive) workspace.status = try signature.hostSize((try conversion.reserve(max_status_words)).word);
    if (hybrid_state != null) {
        const exh_word = (try conversion.reserve(1)).word;
        workspace.hybrid_exhausted = try signature.hostSize(exh_word);
        try conversion.words().store(entry, try conversion.naturalConstant(entry, 0), try conversion.globalView(entry, exh_word));
    }
    if (closures != null) {
        conversion.data.closure_cursor = (try conversion.reserve(1)).word;
        conversion.data.closure_frames = (try conversion.reserve(1)).word;
        workspace.closure_exhausted = try signature.hostSize((try conversion.reserve(2)).word);
        workspace.closure_heap_exhausted = try signature.hostSize((try conversion.reserve(2)).word);
        conversion.data.closure_heap = (try conversion.reserve(workspace.closure_heap_bytes / @sizeOf(u64))).word;
        try conversion.words().store(entry, try conversion.naturalConstant(entry, 0), try conversion.globalView(entry, workspace.closure_heap_exhausted.? + 1));
        const weight_slot = (try conversion.reserve(1)).word;
        conversion.status.weight_slot = .{ .word = weight_slot, .index = try conversion.indexConstant(entry, weight_slot) };
        try conversion.words().store(entry, try conversion.naturalConstant(entry, conversion.data.closure_heap), try conversion.globalView(entry, conversion.data.closure_cursor));
        try conversion.words().store(entry, try conversion.naturalConstant(entry, 0), try conversion.globalView(entry, conversion.data.closure_frames));
    }
    try emit_core.enter(&conversion, body);
    while (true) {
        if (conversion.inlining.work.depth == 0) {
            try data_closures.compileClosures(&conversion, options.reuse, step);
            workspace.draw_sites = conversion.lanes.draw_site;
            if (workspace.need > workspace.budget) {
                workspace.refused = .{ .in_use = 0, .request = workspace.need };
                return Error.TensorStorageExceeded;
            }
            return converted.op;
        }
        try step(&conversion);
    }
}

fn configureTarget(target: *choir.passes.ConversionTarget) anyerror!void {
    try target.addIllegalDialect(dialect.ChurchDialect.name);
    try target.addLegalDialect("arith");
    try target.addLegalDialect("func");
    try target.addLegalDialect("scf");
    try target.addLegalDialect("memref");
    try target.addLegalDialect("builtin");
}

pub const registration = choir.extensions.ConversionRegistration{
    .name = "church-to-core",
    .configure_target = configureTarget,
};

pub const testing = if (@import("builtin").is_test) struct {
    pub const loop_control_count = types.loop_control_values;
    pub const ArmsType = inlining_mod.Arms;
    pub const OwnersType = inlining_mod.Owners;
    pub const PlacementType = buffer_placement.Placement;
    pub const FrameType = inlining_mod.Frame;
    pub const WorklistType = inlining_mod.Worklist;
    pub const InliningType = inlining_mod.Inlining;
    pub const GuardType = types.Guard;
    pub const ConversionType = Conversion;
    pub const readRealValue = types.realValue;
    pub const readBoundOf = types.boundOf;
    pub const readNativeType = types.nativeType;
    pub const emitEndLoop = types.endLoop;
    pub const stepOne = step;

    pub fn inliningStorage() *inlining_mod.Inlining {
        return &inlining_mod.inlining_storage;
    }
} else struct {};
