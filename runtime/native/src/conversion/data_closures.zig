const std = @import("std");
const choir = @import("choir");
const engine = @import("../engine.zig");
const context = @import("context.zig");
const inlining_mod = @import("inlining.zig");
const buffer_placement = @import("buffer_placement.zig");
const dialect = @import("../dialect.zig");
const data_owner = @import("../data/root.zig");
const signature = @import("../signature.zig");
const internal_layout = @import("../internal_layout.zig");
const closure_owner = @import("../closure_plan.zig");

const conv_types = @import("types.zig");
const emit_lanes = @import("emit_lanes.zig");
const weight_status = @import("weight_status.zig");
const chain_write = @import("chain_write.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const ScfDialect = choir.dialects.ScfDialect;

const Conversion = context.Conversion;
const Frame = inlining_mod.Frame;
const OutlinedHelpers = inlining_mod.OutlinedHelpers;
const Placement = buffer_placement.Placement;

const Error = conv_types.Error;
const View = conv_types.View;
const Value = conv_types.Value;
const Environment = conv_types.Environment;
const Closure = conv_types.Closure;
const DataTurn = conv_types.DataTurn;
const ChainTurn = conv_types.ChainTurn;
const Site = conv_types.Site;
const Sites = conv_types.Sites;
const ChainSite = conv_types.ChainSite;
const ChainSites = conv_types.ChainSites;
const LoopCompaction = conv_types.LoopCompaction;
const Attempt = conv_types.Attempt;
const Laid = conv_types.Laid;
const Coordinates = conv_types.Coordinates;
const Into = conv_types.Into;
const LayerNode = conv_types.LayerNode;
const max_components = conv_types.max_components;
const closure_alloc_symbol = conv_types.closure_alloc_symbol;
const runningWord = conv_types.runningWord;
const declarationOf = conv_types.declarationOf;
const rollOne = conv_types.rollOne;
const nativeType = conv_types.nativeType;
const emitAttemptYield = conv_types.emitAttemptYield;
const loseExhausted = conv_types.loseExhausted;
const endLoop = conv_types.endLoop;
const place = conv_types.place;

pub fn ensureClosureAllocHelper(self: *Conversion) Error!void {
    const outlined = self.data.outlined orelse return;
    if (outlined.closure_alloc_defined) return;
    outlined.closure_alloc_defined = true;
    const boolean = try nativeType(self.ir.ctx, .boolean);
    const function = FuncDialect.FuncOp.create(
        self.ir.ctx,
        .unknown,
        closure_alloc_symbol,
        &.{ self.ir.work.type, boolean, self.ir.natural, self.ir.natural },
        &.{self.ir.natural},
    ) catch return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const entry = function.getEntryBlock();
    const args = entry.arguments.items;
    var helper = self.*;
    helper.ir.entry = entry;
    helper.ir.work = args[0];
    helper.ir.input = args[0];
    helper.ir.output = args[0];
    helper.data.closure_frame = null;
    helper.status.linear_written = 0;
    const active = args[1];
    const site_words = args[2];
    const code_id = args[3];
    const cursor = try helper.globalView(entry, self.data.closure_cursor);
    const top = try helper.words().load(entry, cursor);
    const heap_words = self.ir.workspace.closure_heap_bytes / @sizeOf(u64);
    const limit = try helper.naturalConstant(entry, self.data.closure_heap + heap_words);
    const room = try helper.place(entry, (ArithDialect.SubOp.create(self.ir.ctx, .unknown, limit, top) catch return Error.OutOfMemory).op);
    const fits = try helper.compareLanes(entry, .ule, site_words, room);
    const go = try helper.both(entry, active, fits);
    const branch = ScfDialect.IfOp.create(self.ir.ctx, .unknown, go, &.{self.ir.natural}) catch return Error.OutOfMemory;
    entry.addOperation(branch.op) catch return Error.OutOfMemory;
    const then = branch.getThenBlock();
    const into = try helper.handleView(then, top);
    try helper.words().store(then, code_id, into);
    const next = try helper.place(then, (ArithDialect.AddOp.create(self.ir.ctx, .unknown, top, site_words) catch return Error.OutOfMemory).op);
    try helper.words().store(then, next, cursor);
    try endLoop(self.ir.ctx, then, &.{top});
    const other = branch.getElseBlock() orelse return Error.MalformedModule;
    const exhausted = try helper.both(other, active, try helper.place(other, (ArithDialect.NotOp.create(self.ir.ctx, .unknown, fits) catch return Error.OutOfMemory).op));
    const refusal = ScfDialect.IfOp.create(self.ir.ctx, .unknown, exhausted, &.{}) catch return Error.OutOfMemory;
    other.addOperation(refusal.op) catch return Error.OutOfMemory;
    const refused = refusal.getThenBlock();
    const exhausted_word = self.ir.workspace.closure_heap_exhausted orelse return Error.MalformedModule;
    const used = try helper.place(refused, (ArithDialect.SubOp.create(self.ir.ctx, .unknown, top, try helper.naturalConstant(refused, self.data.closure_heap)) catch return Error.OutOfMemory).op);
    const bytes = try helper.place(refused, (ArithDialect.MulOp.create(self.ir.ctx, .unknown, used, try helper.naturalConstant(refused, @sizeOf(u64))) catch return Error.OutOfMemory).op);
    const requested = try helper.place(refused, (ArithDialect.MulOp.create(self.ir.ctx, .unknown, site_words, try helper.naturalConstant(refused, @sizeOf(u64))) catch return Error.OutOfMemory).op);
    try helper.words().store(refused, bytes, try helper.globalView(refused, exhausted_word));
    try helper.words().store(refused, requested, try helper.globalView(refused, exhausted_word + 1));
    try endLoop(self.ir.ctx, refused, &.{});
    try endLoop(self.ir.ctx, refusal.getElseBlock() orelse return Error.MalformedModule, &.{});
    const candidate = try helper.choose(other, exhausted, try helper.naturalConstant(other, runningWord(.closure_storage)), try helper.naturalConstant(other, 0));
    try weight_status.latchWord(&helper, other, candidate);
    try endLoop(self.ir.ctx, other, &.{try helper.naturalConstant(other, 0)});
    const ret = FuncDialect.ReturnOp.create(self.ir.ctx, .unknown, &.{branch.getResult(0).?}) catch return Error.OutOfMemory;
    entry.addOperation(ret.op) catch return Error.OutOfMemory;
}

fn captureValue(self: *Conversion, frame: *Frame, capture: closure_owner.Capture) Error!Value {
    const held = try self.inlining.work.lookup(frame.environment, capture.source);
    if (!capture.split) return held;
    if (held != .split) return Error.MalformedModule;
    return self.ir.parts[1];
}

fn writeCaptures(self: *Conversion, frame: *Frame, lifted: *const closure_owner.Lifted, then: *ir.Block, into: View) Error!void {
    var copied = lifted.env_words;
    for (lifted.captures) |capture| {
        const held = try captureValue(self, frame, capture);
        const slot = try self.at(then, into, capture.offset);
        if (!capture.pointed) {
            try weight_status.write(self, then, held, capture.key, slot);
            continue;
        }
        const home = if (held.view.lasting) held.view else copy: {
            const to = try self.at(then, into, copied);
            try weight_status.write(self, then, held, capture.key, to);
            copied += try self.widthOf(capture.key);
            break :copy to;
        };
        try self.words().store(then, try self.place(then, (ArithDialect.CastOp.create(self.ir.ctx, .unknown, home.offset, self.ir.natural) catch return Error.OutOfMemory).op), slot);
    }
}

pub fn emitClosure(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const plan = self.data.closure_plan orelse return Error.MalformedModule;
    const lifted = plan.materialize(op) orelse return Error.MalformedModule;
    const target = frame.target;
    var site_words = lifted.env_words;
    for (lifted.captures) |capture| {
        if (!capture.pointed) continue;
        const held = try captureValue(self, frame, capture);
        if (held != .view) return Error.MalformedModule;
        if (!held.view.lasting) site_words = try signature.total(site_words, try self.widthOf(capture.key));
    }
    const active = try weight_status.executionOpen(self, frame);
    const handle: *ir.Value = if (self.data.outlined != null and self.data.outlined.?.outline_closure_alloc) allocated: {
        _ = try signature.bytesOf(site_words);
        try ensureClosureAllocHelper(self);
        const open = active orelse try self.emptyLane(target, .boolean, true);
        const call = FuncDialect.CallOp.create(
            self.ir.ctx,
            .unknown,
            closure_alloc_symbol,
            &.{ self.ir.work, open, try self.naturalConstant(target, site_words), try self.naturalConstant(target, lifted.code_id) },
            &.{self.ir.natural},
        ) catch return Error.OutOfMemory;
        const allocated_handle = try self.place(target, call.op);
        if (lifted.captures.len != 0) {
            const ok = try self.compareLanes(target, .ne, allocated_handle, try self.naturalConstant(target, 0));
            const branch = ScfDialect.IfOp.create(self.ir.ctx, .unknown, ok, &.{}) catch return Error.OutOfMemory;
            target.addOperation(branch.op) catch return Error.OutOfMemory;
            const then = branch.getThenBlock();
            const into = try self.handleView(then, allocated_handle);
            try writeCaptures(self, frame, lifted, then, into);
            try endLoop(self.ir.ctx, then, &.{});
            try endLoop(self.ir.ctx, branch.getElseBlock() orelse return Error.MalformedModule, &.{});
        }
        break :allocated allocated_handle;
    } else inlined: {
        const cursor = try self.globalView(target, self.data.closure_cursor);
        const top = try self.words().load(target, cursor);
        const heap_words = self.ir.workspace.closure_heap_bytes / @sizeOf(u64);
        const available = try self.compareLanes(target, .ule, top, try self.naturalConstant(target, self.data.closure_heap + heap_words - @min(site_words, heap_words)));
        const fits = if (site_words > heap_words) try self.emptyLane(target, .boolean, false) else available;
        const go = if (active) |open| try self.both(target, open, fits) else fits;
        const branch = ScfDialect.IfOp.create(self.ir.ctx, .unknown, go, &.{self.ir.natural}) catch return Error.OutOfMemory;
        target.addOperation(branch.op) catch return Error.OutOfMemory;
        const then = branch.getThenBlock();
        const into = try self.handleView(then, top);
        try self.words().store(then, try self.naturalConstant(then, lifted.code_id), into);
        try writeCaptures(self, frame, lifted, then, into);
        const next = try self.place(then, (ArithDialect.AddOp.create(self.ir.ctx, .unknown, top, try self.naturalConstant(then, site_words)) catch return Error.OutOfMemory).op);
        try self.words().store(then, next, cursor);
        try endLoop(self.ir.ctx, then, &.{top});
        const other = branch.getElseBlock() orelse return Error.MalformedModule;
        const exhausted = if (active) |open| try self.both(other, open, try self.place(other, (ArithDialect.NotOp.create(self.ir.ctx, .unknown, fits) catch return Error.OutOfMemory).op)) else try self.place(other, (ArithDialect.NotOp.create(self.ir.ctx, .unknown, fits) catch return Error.OutOfMemory).op);
        const refusal = ScfDialect.IfOp.create(self.ir.ctx, .unknown, exhausted, &.{}) catch return Error.OutOfMemory;
        other.addOperation(refusal.op) catch return Error.OutOfMemory;
        const refused = refusal.getThenBlock();
        const exhausted_word = self.ir.workspace.closure_heap_exhausted orelse return Error.MalformedModule;
        const used = try self.place(refused, (ArithDialect.SubOp.create(self.ir.ctx, .unknown, top, try self.naturalConstant(refused, self.data.closure_heap)) catch return Error.OutOfMemory).op);
        const bytes = try self.place(refused, (ArithDialect.MulOp.create(self.ir.ctx, .unknown, used, try self.naturalConstant(refused, @sizeOf(u64))) catch return Error.OutOfMemory).op);
        try self.words().store(refused, bytes, try self.globalView(refused, exhausted_word));
        try self.words().store(refused, try self.naturalConstant(refused, try signature.bytesOf(site_words)), try self.globalView(refused, exhausted_word + 1));
        try endLoop(self.ir.ctx, refused, &.{});
        try endLoop(self.ir.ctx, refusal.getElseBlock() orelse return Error.MalformedModule, &.{});
        const candidate = try self.choose(other, exhausted, try self.naturalConstant(other, runningWord(.closure_storage)), try self.naturalConstant(other, 0));
        try weight_status.latchWord(self, other, candidate);
        try endLoop(self.ir.ctx, other, &.{try self.naturalConstant(other, 0)});
        break :inlined branch.getResult(0).?;
    };
    const result = op.getResult(0) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = handle });
    if (frame.latched) |held| {
        const stored = try self.words().load(target, try self.globalView(target, self.ir.workspace.status orelse return Error.MalformedModule));
        frame.latched = try weight_status.firstReason(self, target, held, stored);
    }
}

pub fn emitClosureApp(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const function = try self.inlining.work.operand(frame.environment, op, 0);
    const argument = try self.inlining.work.operand(frame.environment, op, 1);
    const key = try signature.keyOf(op.getOperand(0) orelse return Error.MalformedModule);
    const value = try callClosure(self, frame, function, argument, key);
    try self.inlining.work.bind(&frame.environment, op.getResult(0) orelse return Error.MalformedModule, value);
}

fn closureArity(self: *const Conversion) usize {
    return if (self.ir.held == null) 6 else 7;
}

pub fn callClosure(self: *Conversion, frame: *Frame, function: Value, argument: Value, key: []const u8) Error!Value {
    const dispatcher = self.data.closure_plan.?.invoke(key) orelse return Error.MalformedModule;
    const parts = try signature.split(key, .arrow);
    const target = frame.target;
    const handle = switch (function) {
        .scalar => |value| value,
        else => return Error.MalformedModule,
    };
    const passed = try self.allocate(target, parts[0]);
    const answer = try self.allocate(target, parts[1]);
    try weight_status.write(self, target, argument, parts[0], passed);
    try self.clear(target, answer, try self.widthOf(parts[1]));
    const active = try weight_status.executionOpen(self, frame);
    const carried = frame.latched != null;
    if (frame.latched) |held| try weight_status.latchWord(self, target, held);
    const boolean = try nativeType(self.ir.ctx, .boolean);
    const open = active orelse try self.emptyLane(target, .boolean, true);
    const operands = [_]*ir.Value{ self.ir.work, self.ir.chain, open, handle, passed.offset, answer.offset, self.ir.held orelse self.ir.work };
    const call = FuncDialect.CallOp.create(self.ir.ctx, .unknown, dispatcher.name, operands[0..closureArity(self)], &.{boolean}) catch return Error.OutOfMemory;
    const live = try self.place(target, call.op);
    if (frame.live) |previous| frame.live = try self.both(target, previous, live);
    if (carried) frame.latched = try self.words().load(target, try self.globalView(target, self.ir.workspace.status orelse return Error.MalformedModule));
    self.inlining.work.holdExhaustion();
    return weight_status.read(self, target, answer, parts[1]);
}

pub fn compileClosures(self: *Conversion, reuse: bool, comptime stepFn: fn (*Conversion) Error!void) Error!void {
    const plan = self.data.closure_plan orelse return;
    const allocator = self.ir.module.allocator;
    const main_placement = allocator.create(Placement) catch return Error.OutOfMemory;
    defer allocator.destroy(main_placement);
    main_placement.* = self.inlining.work.placement;
    const main_need = self.ir.workspace.need;
    const main_sum = self.ir.workspace.sum;
    var widest: u64 = 0;
    while (plan.next()) |lifted| {
        const boolean = try nativeType(self.ir.ctx, .boolean);
        const parameters = [_]ir.Type{ self.ir.work.type, self.ir.chain.type, self.ir.natural, self.ir.index, self.ir.index, self.ir.index, self.ir.work.type };
        const function = FuncDialect.FuncOp.create(self.ir.ctx, .unknown, lifted.helper_name, parameters[0..closureArity(self)], &.{boolean}) catch return Error.OutOfMemory;
        ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
        self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
        const entry = function.getEntryBlock();
        const args = entry.arguments.items;
        var helper = self.*;
        helper.ir.entry = entry;
        helper.ir.work = args[0];
        helper.ir.chain = args[1];
        helper.ir.input = args[0];
        helper.ir.output = args[0];
        helper.data.closure_frame = args[5];
        helper.ir.held = if (self.ir.held != null) args[6] else null;
        helper.ir.applied_entry = true;
        helper.core.prefix_count = 0;
        helper.core.fused_count = 0;
        helper.data.fold_count = 0;
        helper.data.chain_count = 0;
        helper.status.linear_written = 0;
        if (helper.core.addressed_draws) {
            helper.lanes.draw_key = .{
                try helper.loadWord(entry, helper.ir.chain, try helper.indexConstant(entry, 0)),
                try helper.loadWord(entry, helper.ir.chain, try helper.indexConstant(entry, 1)),
            };
            helper.lanes.draw_invocation = try helper.loadWord(entry, helper.ir.chain, try helper.indexConstant(entry, 2));
            helper.lanes.occurrence = .{};
        }
        const parts = try signature.split(lifted.key, .arrow);
        helper.data.closure_result = .{ .key = parts[1], .to = .{ .buffer = args[0], .offset = args[4] } };
        if (self.status.weight_slot) |slot| helper.status.weight_slot = .{ .word = slot.word, .index = try helper.indexConstant(entry, slot.word) };
        if (self.data.arena) |arena| {
            const arena_place = self.ir.workspace.data_arena orelse return Error.MalformedModule;
            helper.data.arena = .{
                .words = helper.words(),
                .base = try helper.globalView(entry, arena_place.word),
                .ceiling = try helper.globalView(entry, self.data.arena_ceiling),
                .exhausted = try helper.globalView(entry, self.ir.workspace.data_exhausted orelse return Error.MalformedModule),
                .input = if (self.ir.workspace.data_input) |word| try helper.globalView(entry, word) else null,
                .capacity = arena.capacity,
            };
        }
        self.inlining.work.restart();
        if (self.ir.emission) |e| e.expressions.clearRetainingCapacity();
        self.inlining.work.placement.reset(reuse);
        self.ir.workspace.need = 0;
        self.ir.workspace.sum = 0;
        var environment: Environment = null;
        const captures = try helper.handleView(entry, args[2]);
        for (lifted.captures) |capture| {
            const slot = try helper.at(entry, captures, capture.offset);
            const from = if (capture.pointed) pointed: {
                var view = try helper.handleView(entry, try helper.words().load(entry, slot));
                view.lasting = true;
                break :pointed view;
            } else slot;
            const stored = try weight_status.read(&helper, entry, from, capture.key);
            const source: Value = if (capture.split) joined: {
                const left = (try signature.split(try signature.keyOf(capture.source), .product))[0];
                const layout = try signature.boundary(helper.scratch(), left);
                const held = helper.ir.held orelse return Error.MalformedModule;
                helper.ir.parts = .{ try @import("emit_core.zig").heldPart(&helper, held, left, &layout), stored };
                break :joined .split;
            } else stored;
            try self.inlining.work.bind(&environment, capture.source, source);
        }
        if (lifted.body.arguments.items.len != 1) return Error.MalformedModule;
        const argument = try weight_status.read(&helper, entry, .{ .buffer = args[0], .offset = args[3] }, parts[0]);
        try self.inlining.work.push(.{ .body = lifted.body, .environment = environment }, argument, null, entry, false, try helper.emptyLane(entry, .boolean, true));
        while (true) {
            if (self.inlining.work.depth == 0) break;
            try stepFn(&helper);
        }
        lifted.frame_words = self.inlining.work.placement.high;
        widest = @max(widest, lifted.frame_words);
        self.status.helpers = helper.status.helpers;
        self.core.declared_uniform = helper.core.declared_uniform;
        self.core.declared_word = helper.core.declared_word;
        self.status.declared_lgamma = helper.status.declared_lgamma;
        self.data.declared_compact_arena = helper.data.declared_compact_arena;
        self.core.scan_defined = helper.core.scan_defined;
        self.core.guide_defined = helper.core.guide_defined;
        self.core.target_defined = helper.core.target_defined;
        self.lanes.draw_site = helper.lanes.draw_site;
    }
    self.inlining.work.placement = main_placement.*;
    self.ir.workspace.need = main_need;
    self.ir.workspace.sum = main_sum;
    self.inlining.work.placement.retire();
    const frames = if (widest == 0) 0 else self.ir.workspace.closure_frame_bytes / @sizeOf(u64);
    const stack = try self.reserve(frames);
    for (plan.dispatchers) |dispatcher| {
        if (dispatcher.invoked) {
            if (self.ir.emission) |e| e.expressions.clearRetainingCapacity();
            _ = self.inlining.work.metadata.reset(.retain_capacity);
            try compileDispatcher(self, dispatcher, stack.word, frames);
        }
    }
}

pub fn compileDispatcher(self: *Conversion, dispatcher: closure_owner.Dispatcher, stack: u64, frames: u64) Error!void {
    const boolean = try nativeType(self.ir.ctx, .boolean);
    const parameters = [_]ir.Type{ self.ir.work.type, self.ir.chain.type, boolean, self.ir.natural, self.ir.index, self.ir.index, self.ir.work.type };
    const function = FuncDialect.FuncOp.create(self.ir.ctx, .unknown, dispatcher.name, parameters[0..closureArity(self)], &.{boolean}) catch return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    var emit = self.*;
    const entry = function.getEntryBlock();
    const args = entry.arguments.items;
    emit.ir.work = args[0];
    emit.ir.chain = args[1];
    emit.ir.held = if (self.ir.held != null) args[6] else null;
    const active = args[2];
    const handle = args[3];
    const used_at = try emit.globalView(entry, self.data.closure_frames);
    const used = try emit.words().load(entry, used_at);
    const valid = try emit.both(entry, active, try emit.compareLanes(entry, .ne, handle, try emit.naturalConstant(entry, 0)));
    const branch = ScfDialect.IfOp.create(self.ir.ctx, .unknown, valid, &.{boolean}) catch return Error.OutOfMemory;
    entry.addOperation(branch.op) catch return Error.OutOfMemory;
    const then = branch.getThenBlock();
    if (self.core.addressed_draws) {
        const inv_idx = try emit.indexConstant(then, 2);
        const cur_inv = try emit.loadWord(then, emit.ir.chain, inv_idx);
        const next_inv = try emit.place(then, (ArithDialect.AddOp.create(self.ir.ctx, .unknown, cur_inv, try emit.naturalConstant(then, 1)) catch return Error.OutOfMemory).op);
        try emit.storeWord(then, next_inv, emit.ir.chain, inv_idx);
    }
    const code = try emit.words().load(then, try emit.handleView(then, handle));
    const used_index = try emit.place(then, (ArithDialect.CastOp.create(self.ir.ctx, .unknown, used, self.ir.index) catch return Error.OutOfMemory).op);
    const base = try emit.indexSum(then, try emit.indexConstant(then, stack), used_index);
    const live = try dispatchAmong(&emit, then, self.data.closure_plan.?.lifted, .{
        .key = dispatcher.key,
        .code = code,
        .used = used,
        .used_at = used_at,
        .frames = frames,
        .arguments = &.{ args[0], args[1], args[3], args[4], args[5] },
        .base = base,
    });
    try endLoop(self.ir.ctx, then, &.{live});
    const other = branch.getElseBlock() orelse return Error.MalformedModule;
    const candidate = try emit.choose(other, active, try emit.naturalConstant(other, runningWord(.closure_storage)), try emit.naturalConstant(other, 0));
    try weight_status.latchWord(&emit, other, candidate);
    const kept = try emit.place(other, (ArithDialect.NotOp.create(self.ir.ctx, .unknown, active) catch return Error.OutOfMemory).op);
    try endLoop(self.ir.ctx, other, &.{kept});
    const ret = FuncDialect.ReturnOp.create(self.ir.ctx, .unknown, &.{branch.getResult(0).?}) catch return Error.OutOfMemory;
    entry.addOperation(ret.op) catch return Error.OutOfMemory;
}

pub const Dispatch = struct {
    key: []const u8,
    code: *ir.Value,
    used: *ir.Value,
    used_at: View,
    frames: u64,
    arguments: []const *ir.Value,
    base: *ir.Value,

    fn takes(self: Dispatch, lifted: closure_owner.Lifted) bool {
        return lifted.retained and std.mem.eql(u8, self.key, lifted.key);
    }
};

pub fn dispatchAmong(self: *Conversion, target: *ir.Block, among: []const closure_owner.Lifted, dispatch: Dispatch) Error!*ir.Value {
    var count: usize = 0;
    for (among) |lifted| count += @intFromBool(dispatch.takes(lifted));
    const boolean = try nativeType(self.ir.ctx, .boolean);
    if (count == 0) {
        try weight_status.latchWord(self, target, try self.naturalConstant(target, runningWord(.closure_storage)));
        return self.emptyLane(target, .boolean, false);
    }
    if (count == 1) {
        const lifted = for (among) |lifted| {
            if (dispatch.takes(lifted)) break lifted;
        } else unreachable;
        const chosen = try self.compareLanes(target, .eq, dispatch.code, try self.naturalConstant(target, lifted.code_id));
        const framed = lifted.frame_words != 0;
        const fits = if (!framed)
            null
        else if (lifted.frame_words > dispatch.frames)
            try self.emptyLane(target, .boolean, false)
        else
            try self.compareLanes(target, .ule, dispatch.used, try self.naturalConstant(target, dispatch.frames - lifted.frame_words));
        const arm = ScfDialect.IfOp.create(self.ir.ctx, .unknown, if (fits) |room| try self.both(target, chosen, room) else chosen, &.{boolean}) catch return Error.OutOfMemory;
        target.addOperation(arm.op) catch return Error.OutOfMemory;
        const body = arm.getThenBlock();
        if (framed) {
            const next = try self.place(body, (ArithDialect.AddOp.create(self.ir.ctx, .unknown, dispatch.used, try self.naturalConstant(body, lifted.frame_words)) catch return Error.OutOfMemory).op);
            try self.words().store(body, next, dispatch.used_at);
        }
        const arguments = dispatch.arguments;
        const operands = [_]*ir.Value{ arguments[0], arguments[1], arguments[2], arguments[3], arguments[4], dispatch.base, self.ir.held orelse self.ir.work };
        const call = FuncDialect.CallOp.create(self.ir.ctx, .unknown, lifted.helper_name, operands[0..closureArity(self)], &.{boolean}) catch return Error.OutOfMemory;
        const returned = try self.place(body, call.op);
        if (framed) try self.words().store(body, dispatch.used, dispatch.used_at);
        try endLoop(self.ir.ctx, body, &.{returned});
        const other = arm.getElseBlock() orelse return Error.MalformedModule;
        if (fits != null) {
            const exhausted_word = self.ir.workspace.closure_exhausted orelse return Error.MalformedModule;
            const bytes = try self.place(other, (ArithDialect.MulOp.create(self.ir.ctx, .unknown, dispatch.used, try self.naturalConstant(other, @sizeOf(u64))) catch return Error.OutOfMemory).op);
            try self.words().store(other, bytes, try self.globalView(other, exhausted_word));
            try self.words().store(other, try self.naturalConstant(other, try signature.bytesOf(lifted.frame_words)), try self.globalView(other, exhausted_word + 1));
        }
        const storage = try self.naturalConstant(other, runningWord(.closure_storage));
        const reason = if (fits != null) try self.choose(other, chosen, try self.naturalConstant(other, runningWord(.closure_frames)), storage) else storage;
        try weight_status.latchWord(self, other, reason);
        try endLoop(self.ir.ctx, other, &.{try self.emptyLane(other, .boolean, false)});
        return arm.getResult(0).?;
    }
    var seen: usize = 0;
    var last: u64 = 0;
    const split = for (among, 0..) |lifted, index| {
        if (!dispatch.takes(lifted)) continue;
        std.debug.assert(lifted.code_id > last);
        last = lifted.code_id;
        if (seen == count / 2) break index;
        seen += 1;
    } else unreachable;
    const below = try self.compareLanes(target, .ult, dispatch.code, try self.naturalConstant(target, among[split].code_id));
    const branch = ScfDialect.IfOp.create(self.ir.ctx, .unknown, below, &.{boolean}) catch return Error.OutOfMemory;
    target.addOperation(branch.op) catch return Error.OutOfMemory;
    const low = branch.getThenBlock();
    try endLoop(self.ir.ctx, low, &.{try dispatchAmong(self, low, among[0..split], dispatch)});
    const high = branch.getElseBlock() orelse return Error.MalformedModule;
    try endLoop(self.ir.ctx, high, &.{try dispatchAmong(self, high, among[split..], dispatch)});
    return branch.getResult(0).?;
}

pub const DataStep = enum { roll, unroll, fold };

pub fn isWrittenRoll(op: *ir.Operation) Error!bool {
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const layer_key = try signature.keyOf(op.getOperand(0) orelse return Error.MalformedModule);
    const layer_root = signature.Root.of(layer_key) catch return false;
    if (!layer_root.is(.sum) or !std.mem.eql(u8, layer_root.children[0], "unit")) return false;
    const cell_root = signature.Root.of(layer_root.children[1]) catch return false;
    if (!cell_root.is(.product) or signature.holdsHead(cell_root.children[0], .data)) return false;
    if (!std.mem.eql(u8, cell_root.children[1], try signature.keyOf(result))) return false;
    return true;
}

fn checkWrittenUses(result: *ir.Value) Error!void {
    var uses = result.useIterator();
    while (uses.next()) |use| {
        const user: *ir.Operation = @ptrCast(@alignCast(use.owner));
        if (std.mem.eql(u8, user.name.name, "church.data_fold") and use.operand_number == 1) continue;
        if (std.mem.eql(u8, user.name.name, "church.pair") and use.operand_number == 1) {
            const pair_res = user.getResult(0) orelse return Error.DataPolicyMissing;
            var p_uses = pair_res.useIterator();
            while (p_uses.next()) |pu| {
                const p_user: *ir.Operation = @ptrCast(@alignCast(pu.owner));
                if (!std.mem.eql(u8, p_user.name.name, "church.inr") or pu.operand_number != 0) return Error.DataPolicyMissing;
                const inr_res = p_user.getResult(0) orelse return Error.DataPolicyMissing;
                var i_uses = inr_res.useIterator();
                while (i_uses.next()) |iu| {
                    const i_user: *ir.Operation = @ptrCast(@alignCast(iu.owner));
                    if (!std.mem.eql(u8, i_user.name.name, "church.data_roll") or iu.operand_number != 0) return Error.DataPolicyMissing;
                }
            }
            continue;
        }
        return Error.DataPolicyMissing;
    }
}

pub fn writtenRoll(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    const inlining = self.inlining.work;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const lanes = self.lanes.arena_allocator != null;
    const refused = if (lanes) Error.TensorBesideMemory else Error.DataPolicyMissing;
    if (!try isWrittenRoll(op)) return refused;
    if (!lanes) try checkWrittenUses(result);
    const layer = switch (try inlining.operand(frame.environment, op, 0)) {
        .injected => |held| held,
        else => return refused,
    };
    if (std.mem.eql(u8, layer.op.name.name, "church.inl")) {
        return inlining.bind(&frame.environment, result, .{ .list = .{} });
    }
    const cell = switch (try inlining.operand(layer.environment, layer.op, 0)) {
        .pair => |held| held,
        else => return refused,
    };
    const rest = switch (try inlining.operand(cell.environment, cell.op, 1)) {
        .list => |held| held,
        else => return refused,
    };
    const element = try inlining.operand(cell.environment, cell.op, 0);
    return inlining.bind(&frame.environment, result, .{ .list = try rest.prepend(self.scratch(), element) });
}

pub fn stepPositions(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (op.getNumOperands() != 0 or op.getNumRegions() != 0 or op.getNumResults() != 1) return Error.MalformedModule;
    const result = op.getResult(0).?;
    const declaration = try declarationOf(self.ir.module.allocator, try signature.keyOf(result), self.status.weights);
    const shape = try data_owner.chain.shapeOf(self.scratch(), &declaration);
    if (self.lanes.arena_allocator != null or self.data.arena == null) {
        try checkWrittenUses(result);
        return self.inlining.work.bind(&frame.environment, result, .{ .list = .{ .positions = shape } });
    }
    const arena = self.data.arena.?;
    const target = frame.target;
    const live = frame.live orelse return Error.MalformedModule;
    const tags = declaration.tagsOf(declaration.root);
    const empty = &declaration.slice()[tags.first];
    const cell = &declaration.slice()[tags.first + 1];
    const active = try weight_status.executionOpen(self, frame);
    self.inlining.work.holdExhaustion();
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    const none = try arena.roll(target, empty, tags.first, Coordinates{ .words = o.words, .held = &.{} }, &.{}, active);
    const width = 3 + shape.rank;
    const start = try self.scratch().alloc(*ir.Value, width);
    const types = try self.scratch().alloc(ir.Type, width);
    const count = try o.nat(shape.entries());
    start[0] = if (active) |open| try o.pick(open, count, try o.nat(0)) else count;
    start[1] = none.offset;
    start[2] = none.fits;
    for (shape.axes(), start[3..width]) |extent, *coordinate| coordinate.* = try o.nat(extent -| 1);
    for (types[0..width], start[0..width]) |*held, value| held.* = value.type;
    const loop = try o.loop(start[0..width], types[0..width]);
    const before = o.in(loop.getBeforeBlock());
    const asked = before.block.arguments.items;
    try before.condition(
        try before.op(ArithDialect.AndOp, try before.cmp(.ne, asked[0], try before.nat(0)), asked[2]),
        asked,
    );
    const inside = o.in(loop.getAfterBlock());
    const held = inside.block.arguments.items;
    const made = try arena.roll(
        inside.block,
        cell,
        tags.first + 1,
        Coordinates{ .words = o.words, .held = held[3..width] },
        &.{held[1]},
        active,
    );
    const next = try self.scratch().alloc(*ir.Value, width);
    next[0] = try inside.minus(held[0], 1);
    next[1] = made.offset;
    next[2] = made.fits;
    var borrow = try inside.flag(true);
    var axis = shape.rank;
    while (axis > 0) {
        axis -= 1;
        const digit = held[3 + axis];
        const first = try inside.is(digit, 0);
        const stepped = try inside.pick(first, try inside.nat(shape.axes()[axis] -| 1), try inside.minus(digit, 1));
        next[3 + axis] = try inside.pick(borrow, stepped, digit);
        borrow = try inside.op(ArithDialect.AndOp, borrow, first);
    }
    try inside.yield(next[0..width]);
    const fits = loop.op.getResult(2) orelse return Error.MalformedModule;
    const kept = if (active) |open| try o.pick(open, fits, try o.flag(true)) else fits;
    frame.live = try o.op(ArithDialect.AndOp, live, kept);
    const head = loop.op.getResult(1) orelse return Error.MalformedModule;
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = head });
}

pub const ChainStep = struct { body: *ir.Block, region: data_owner.chain.Region };

pub fn chainStep(op: *ir.Operation, region_index: usize) Error!ChainStep {
    const region = op.getRegion(region_index) orelse return Error.DataChainRegionsMalformed;
    if (!region.hasOneBlock()) return Error.DataChainRegionsMalformed;
    const body = region.getEntryBlock() orelse return Error.DataChainRegionsMalformed;
    if (body.arguments.items.len != 1) return Error.DataChainRegionsMalformed;
    var operations = body.getOperations();
    while (operations.next()) |operation| {
        if (!std.mem.eql(u8, operation.name.name, dialect.ChurchDialect.YieldOp.operation_name)) continue;
        if (operation.getNumOperands() != 1 or operation.getNumResults() != 0 or operation.getNumRegions() != 0 or operations.next() != null) return Error.DataChainRegionsMalformed;
        return .{ .body = body, .region = .{
            .argument = try signature.keyOf(body.arguments.items[0]),
            .result = try signature.keyOf(operation.getOperand(0).?),
            .admitted = true,
        } };
    }
    return Error.DataChainRegionsMalformed;
}

const ChainStorage = struct {
    captures: View,
    state: View,
};

fn startChain(self: *Conversion, frame: *Frame, op: *ir.Operation, open: *conv_types.OpenChain, field_lanes: ?u64) Error!ChainStorage {
    const target = frame.target;
    const storage: ChainStorage = if (field_lanes) |lanes| block: {
        const prefix = try signature.total(open.capture_lanes, lanes);
        const captures = try self.allocateLanes(target, try signature.total(prefix, open.state_lanes));
        break :block .{ .captures = captures, .state = try self.at(target, captures, prefix) };
    } else .{
        .state = try self.allocateLanes(target, open.state_lanes),
        .captures = try self.allocateLanes(target, open.capture_lanes),
    };
    const base: usize = if (open.over == .shape) 0 else 1;
    const initial = try self.inlining.work.operand(frame.environment, op, base);
    const captured = try self.inlining.work.operand(frame.environment, op, base + 1);
    const state = try weight_status.storedValue(self, frame, open.state_key, initial, .call);
    const captures = try weight_status.storedValue(self, frame, open.capture_key, captured, .call);
    try weight_status.write(self, target, state, open.state_key, storage.state);
    try weight_status.write(self, target, captures, open.capture_key, storage.captures);
    open.compaction = try prepareChainCompaction(self, target, op, open.state_key, storage.state);
    if (frame.latched) |held| {
        try weight_status.latchWord(self, target, held);
        frame.latched = try self.naturalConstant(target, runningWord(.none));
    }
    return storage;
}

pub fn emitDataChain(self: *Conversion, frame: *Frame, op: *ir.Operation, arena: data_owner.Arena) Error!void {
    try self.inlining.work.chains.ensure(self.inlining.work.allocator, self.data.chain_count);
    const index = self.data.chain_count;
    const open = &self.inlining.work.chains.at(index).*;
    const target = frame.target;
    const live = frame.live orelse return Error.MalformedModule;
    const result = op.getResult(0).?;
    const root_key = try signature.keyOf(op.getOperand(0).?);
    const state_key = try signature.keyOf(result);
    const capture_key = try signature.keyOf(op.getOperand(2).?);
    if (!std.mem.eql(u8, state_key, try signature.keyOf(op.getOperand(1).?))) return Error.MalformedModule;
    const declaration = try declarationOf(self.ir.module.allocator, root_key, self.status.weights);
    const allocator = self.ir.module.allocator;
    const regions = try allocator.alloc(?data_owner.chain.Region, declaration.constructor_count);
    defer allocator.free(regions);
    @memset(regions, null);
    open.bodies = try allocator.alloc(*ir.Block, declaration.constructor_count);
    open.sites = try allocator.alloc(ChainSite, declaration.constructor_count);
    var region_index: usize = 0;
    var callback: usize = 0;
    for (declaration.slice(), 0..) |constructor, tag| {
        if (constructor.child_count == 0) continue;
        if (constructor.child_count != 1) return Error.DataChainBranchingRefused;
        const entered = try chainStep(op, region_index);
        region_index += 1;
        callback = tag;
        regions[tag] = entered.region;
        open.bodies[tag] = entered.body;
    }
    if (region_index != op.getNumRegions()) return Error.DataChainRegionsMalformed;
    open.over = .{ .list = try data_owner.chain.Plan.initIn(self.ir.module.allocator, root_key, state_key, capture_key, regions[0..declaration.constructor_count], self.status.weights) };
    open.write = if (region_index == 1 and self.lanes.arena_allocator == null)
        try chain_write.find(self.scratch(), open.bodies[callback], null, state_key)
    else
        null;
    const plan = &open.over.list;
    open.state_lanes = plan.state.lanes;
    open.capture_lanes = plan.capture.lanes;
    open.guarded = true;
    open.state_key = state_key;
    open.capture_key = capture_key;
    open.environment = frame.environment;
    open.site_count = 0;
    const lanes = if (open.write != null) declaration.slice()[callback].field_lanes else null;
    const storage = try startChain(self, frame, op, open, lanes);
    self.inlining.work.holdExhaustion();
    const active = try weight_status.executionOpen(self, frame);
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    const walk: data_owner.chain.Walk = .{ .arena = arena, .plan = plan, .state = storage.state, .captures = storage.captures };
    const root = try self.inlining.work.scalar(frame.environment, op, 0);
    const answer = try walk.emit(target, root, active, ChainSites{ .open = open });
    const kept = if (active) |held| try o.pick(held, answer.live, try o.flag(true)) else answer.live;
    frame.live = try o.op(ArithDialect.AndOp, live, kept);
    try self.inlining.work.bind(&frame.environment, result, try weight_status.read(self, target, storage.state, state_key));
    if (open.site_count == 0) return;
    open.occurrence = self.lanes.occurrence;
    self.data.chain_count += 1;
    try pushChainSite(self, index, 0);
}

const ShapeStep = struct {
    body: *ir.Block,
    state: []const u8,
    captures: []const u8,
    positions: data_owner.chain.Positions,
};

fn shapeStep(allocator: std.mem.Allocator, op: *ir.Operation, mode: signature.Mode) Error!ShapeStep {
    if (op.getNumOperands() != 2 or op.getNumResults() != 1 or op.getNumRegions() != 1) return Error.MalformedModule;
    const state = try signature.keyOf(op.getResult(0).?);
    const captures = try signature.keyOf(op.getOperand(1).?);
    if (!std.mem.eql(u8, state, try signature.keyOf(op.getOperand(0).?))) return Error.MalformedModule;
    const entered = try chainStep(op, 0);
    return .{
        .body = entered.body,
        .state = state,
        .captures = captures,
        .positions = try data_owner.chain.Positions.initIn(allocator, state, captures, entered.region, mode),
    };
}

pub fn removeEmptyShapeChains(allocator: std.mem.Allocator, module: *ir.Operation) Error!bool {
    var changed = false;
    var walk = signature.Walk.init(try signature.programBlock(try signature.programOf(module)));
    while (try walk.next()) |event| switch (event) {
        .visit => {},
        .leave => |region| {
            const op = region.owner orelse continue;
            if (!std.mem.eql(u8, op.name.name, dialect.ChurchDialect.ShapeChainOp.operation_name)) continue;
            const loop = try shapeStep(allocator, op, .wide);
            defer loop.positions.capture.deinit(allocator);
            defer loop.positions.state.deinit(allocator);
            defer loop.positions.shape.deinit(allocator);
            if (loop.positions.shape.entries() != 0) continue;
            if (try signature.contributesToSignature(allocator, loop.body)) continue;
            op.getResult(0).?.replaceAllUsesWith(op.getOperand(0).?);
            op.erase();
            changed = true;
        },
    };
    return changed;
}

pub fn stepShapeChain(self: *Conversion, frame: *Frame, op: *ir.Operation) Error!void {
    if (self.lanes.arena_allocator != null) return Error.TensorBesideMemory;
    const entered = try shapeStep(self.scratch(), op, self.status.weights);
    try self.inlining.work.chains.ensure(self.inlining.work.allocator, self.data.chain_count);
    const index = self.data.chain_count;
    const open = &self.inlining.work.chains.at(index).*;
    const target = frame.target;
    const result = op.getResult(0).?;
    const state_key = entered.state;
    const capture_key = entered.captures;
    open.over = .{ .shape = entered.positions };
    const positions = &open.over.shape;
    open.write = try chain_write.find(self.scratch(), entered.body, positions.cell.field, state_key);
    open.bodies = try self.ir.module.allocator.alloc(*ir.Block, data_owner.chain.Positions.tag + 1);
    open.sites = try self.ir.module.allocator.alloc(ChainSite, 1);
    open.bodies[data_owner.chain.Positions.tag] = entered.body;
    open.state_lanes = positions.state.lanes;
    open.capture_lanes = positions.capture.lanes;
    open.guarded = frame.live != null;
    open.state_key = state_key;
    open.capture_key = capture_key;
    open.environment = frame.environment;
    open.site_count = 0;
    const storage = try startChain(self, frame, op, open, positions.cell.field_lanes);
    const field = try self.at(target, storage.captures, open.capture_lanes);
    const active = try weight_status.executionOpen(self, frame);
    const count: data_owner.chain.Count = .{
        .words = self.words(),
        .positions = positions,
        .field = field,
        .state = storage.state,
        .captures = storage.captures,
    };
    const answer = try count.emit(target, active, ChainSites{ .open = open });
    if (frame.live) |live| {
        const o: data_owner.Ops = .{ .words = self.words(), .block = target };
        const kept = if (active) |held| try o.pick(held, answer.live, try o.flag(true)) else answer.live;
        frame.live = try o.op(ArithDialect.AndOp, live, kept);
    }
    try self.inlining.work.bind(&frame.environment, result, try weight_status.read(self, target, storage.state, state_key));
    if (open.site_count == 0) return;
    open.occurrence = self.lanes.occurrence;
    self.data.chain_count += 1;
    try pushChainSite(self, index, 0);
}

pub fn pushChainSite(self: *Conversion, chain: usize, site: u8) Error!void {
    const open = &self.inlining.work.chains.at(chain).*;
    const held = open.sites[site];
    const body = open.bodies[held.node.tag];
    const key = try signature.keyOf(body.arguments.items[0]);
    const argument = if (open.over == .shape) held.node.captures else block: {
        const shared = open.write != null;
        const packed_step = if (shared) held.node.captures else try self.allocateLanes(held.block, open.capture_lanes + held.node.constructor.field_lanes + open.state_lanes);
        if (!shared) try self.copy(held.block, held.node.captures, packed_step, open.capture_lanes, null);
        const field = try self.at(held.block, packed_step, open.capture_lanes);
        try self.copy(held.block, held.node.field, field, held.node.constructor.field_lanes, null);
        if (!shared) {
            const state = try self.at(held.block, field, held.node.constructor.field_lanes);
            try self.copy(held.block, held.node.state, state, open.state_lanes, null);
        }
        break :block packed_step;
    };
    if (self.core.addressed_draws) {
        const bound: u64 = switch (open.over) {
            .list => block: {
                const policy = self.data.data_policy orelse return Error.DataPolicyMissing;
                const capacity = policy.input_words orelse policy.words;
                break :block capacity / held.node.constructor.width + 1;
            },
            .shape => |positions| positions.shape.entries(),
        };
        self.lanes.occurrence = try emit_lanes.occurrenceAfter(
            self,
            held.block,
            open.occurrence,
            held.node.step,
            bound,
        );
    }
    try self.inlining.work.push(.{ .body = body, .environment = open.environment }, try weight_status.read(self, held.block, argument, key), null, held.block, false, if (open.guarded) held.live else null);
    self.inlining.work.frames.at(self.inlining.work.depth - 1).*.chain = .{ .chain = @intCast(chain), .site = site };
}

pub fn chainYield(self: *Conversion, turn: ChainTurn, target: *ir.Block, value: Value, live: ?*ir.Value) Error!void {
    const open = &self.inlining.work.chains.at(turn.chain).*;
    if (self.core.addressed_draws) self.lanes.occurrence = open.occurrence;
    const held = open.sites[turn.site];
    try weight_status.write(self, target, value, open.state_key, held.node.state);
    if (open.compaction) |comp| {
        try maybeCompactChain(self, comp, target, live orelse if (open.guarded) held.live else null);
    }
    try endLoop(self.ir.ctx, target, &.{live orelse held.live});
    if (turn.site + 1 < open.site_count) return pushChainSite(self, turn.chain, turn.site + 1);
    std.debug.assert(turn.chain + 1 == self.data.chain_count);
    self.data.chain_count -= 1;
}

pub fn arenaForHelper(self: *const Conversion, helper: *Conversion, entry: *ir.Block) Error!data_owner.Arena {
    const arena = self.data.arena orelse return Error.DataPolicyMissing;
    const arena_place = self.ir.workspace.data_arena orelse return Error.MalformedModule;
    return .{
        .words = helper.words(),
        .base = try helper.globalView(entry, arena_place.word),
        .ceiling = try helper.globalView(entry, self.data.arena_ceiling),
        .exhausted = try helper.globalView(entry, self.ir.workspace.data_exhausted orelse return Error.MalformedModule),
        .input = if (self.ir.workspace.data_input) |word| try helper.globalView(entry, word) else null,
        .capacity = arena.capacity,
    };
}

pub fn ensureRollHelper(
    self: *Conversion,
    data_key: []const u8,
    layer_key: []const u8,
    declaration: *const data_owner.Declaration,
    layer: *const data_owner.layout.Layer,
    is_view: bool,
) Error![]const u8 {
    const outlined = self.data.outlined orelse return Error.MalformedModule;
    if (outlined.findRoll(data_key, layer_key, is_view)) |found| return found.name;
    const held = outlined.arena.allocator();
    const name = std.fmt.allocPrint(held, "church_data_roll_{d}", .{outlined.rolls.items.len}) catch return Error.OutOfMemory;
    const boolean = try nativeType(self.ir.ctx, .boolean);
    const param_count: usize = if (is_view) 4 else 2 + @as(usize, @intCast(layer.lanes));
    const param_types = self.scratch().alloc(ir.Type, param_count) catch return Error.OutOfMemory;
    param_types[0] = self.ir.work.type;
    param_types[1] = boolean;
    if (is_view) {
        param_types[2] = self.ir.work.type;
        param_types[3] = self.ir.index;
    } else {
        for (param_types[2..]) |*t| t.* = self.ir.natural;
    }
    const function = FuncDialect.FuncOp.create(self.ir.ctx, .unknown, name, param_types, &.{self.ir.natural}) catch return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const entry = function.getEntryBlock();
    const args = entry.arguments.items;
    var helper = self.*;
    helper.ir.entry = entry;
    helper.ir.work = args[0];
    helper.ir.input = args[0];
    helper.ir.output = args[0];
    helper.data.closure_frame = null;
    helper.status.linear_written = 0;
    const helper_arena = try arenaForHelper(self, &helper, entry);
    helper.data.arena = helper_arena;
    const active_arg = args[1];
    const laid: Laid = if (is_view)
        .{ .view = .{ .buffer = args[2], .offset = args[3] } }
    else blk: {
        var held_laid: Laid = .{ .words = .{ .len = @intCast(layer.lanes) } };
        for (args[2..], 0..) |arg, idx| held_laid.words.items[idx] = arg;
        break :blk held_laid;
    };
    const o: data_owner.Ops = .{ .words = helper.words(), .block = entry };
    const first = declaration.tagsOf(declaration.root).first;
    var chain: data_owner.Chain = .{ .ops = o };
    for (0..layer.count - 1) |index| {
        const word = try laid.wordAt(chain.ops, layer.tag_at[index]);
        const then = try chain.open(
            try chain.ops.is(word, 0),
            &.{ self.ir.natural, boolean },
        );
        const made = try rollOne(
            helper.scratch(),
            then,
            helper_arena,
            declaration,
            first + index,
            &laid,
            layer.part_at[index],
            active_arg,
        );
        try then.yield(&made);
    }
    const last = layer.count - 1;
    const made = try rollOne(
        helper.scratch(),
        chain.ops,
        helper_arena,
        declaration,
        first + last,
        &laid,
        layer.part_at[last],
        active_arg,
    );
    const rolled = try chain.close(&made);
    const kept = try o.pick(active_arg, rolled[1], try o.flag(true));
    const offset = try o.pick(active_arg, rolled[0], try o.nat(0));
    const encoded = try o.pick(kept, offset, try o.nat(std.math.maxInt(u64)));
    const ret = FuncDialect.ReturnOp.create(self.ir.ctx, .unknown, &.{encoded}) catch return Error.OutOfMemory;
    entry.addOperation(ret.op) catch return Error.OutOfMemory;
    outlined.rolls.append(held, .{
        .data_key = held.dupe(u8, data_key) catch return Error.OutOfMemory,
        .layer_key = held.dupe(u8, layer_key) catch return Error.OutOfMemory,
        .is_view = is_view,
        .name = name,
    }) catch return Error.OutOfMemory;
    return name;
}

pub fn emitRoll(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    arena: data_owner.Arena,
) Error!void {
    const target = frame.target;
    const live = frame.live orelse return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const data_key = try signature.keyOf(result);
    const declaration = try declarationOf(self.ir.module.allocator, data_key, self.status.weights);
    defer declaration.deinit(self.ir.module.allocator);
    const key = try signature.keyOf(op.getOperand(0) orelse return Error.MalformedModule);
    const offsets = try self.scratch().alloc(u64, declaration.sort_count);
    @memset(offsets, 1);
    const layer = try declaration.layerOf(self.ir.module.allocator, declaration.root, offsets);
    defer layer.deinit(self.ir.module.allocator);
    if (layer.lanes != try self.widthOf(key)) return Error.MalformedModule;
    const value = try weight_status.storedValue(
        self,
        frame,
        key,
        try self.inlining.work.operand(frame.environment, op, 0),
        .call,
    );
    const laid = try laidOf(self, target, value, key);
    const active = try weight_status.executionOpen(self, frame);
    self.inlining.work.holdExhaustion();
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    if (layer.count > 0 and self.data.outlined != null) {
        const rolls = try self.data.outlined.?.rollCount(self.scratch(), data_key, key);
        if ((self.data.closure_plan != null and rolls >= 2) or rolls >= 128) {
            const is_view = laid == .view;
            const helper_name = try ensureRollHelper(self, data_key, key, &declaration, &layer, is_view);
            const active_val = active orelse try o.flag(true);
            const arg_count: usize = if (is_view) 4 else 2 + laid.words.len;
            const call_args = self.scratch().alloc(*ir.Value, arg_count) catch return Error.OutOfMemory;
            call_args[0] = self.ir.work;
            call_args[1] = active_val;
            if (is_view) {
                call_args[2] = laid.view.buffer;
                call_args[3] = laid.view.offset;
            } else {
                @memcpy(call_args[2..], laid.words.items[0..laid.words.len]);
            }
            const call = FuncDialect.CallOp.create(self.ir.ctx, .unknown, helper_name, call_args, &.{self.ir.natural}) catch return Error.OutOfMemory;
            const encoded = try self.place(target, call.op);
            const kept = try o.cmp(.ult, encoded, try o.nat(@as(u64, 1) << 63));
            frame.live = try o.op(ArithDialect.AndOp, live, kept);
            try self.inlining.work.bind(&frame.environment, result, .{ .scalar = encoded });
            return;
        }
    }
    var rolled: [2]*ir.Value = .{ try o.nat(0), try o.flag(false) };
    if (layer.count > 0) {
        const first = declaration.tagsOf(declaration.root).first;
        var chain: data_owner.Chain = .{ .ops = o };
        for (0..layer.count - 1) |index| {
            const word = try laid.wordAt(chain.ops, layer.tag_at[index]);
            const then = try chain.open(
                try chain.ops.is(word, 0),
                &.{ self.ir.natural, rolled[1].type },
            );
            const made = try rollOne(
                self.scratch(),
                then,
                arena,
                &declaration,
                first + index,
                &laid,
                layer.part_at[index],
                active,
            );
            try then.yield(&made);
        }
        const last = layer.count - 1;
        const made = try rollOne(
            self.scratch(),
            chain.ops,
            arena,
            &declaration,
            first + last,
            &laid,
            layer.part_at[last],
            active,
        );
        rolled = try chain.close(&made);
    }
    const kept = if (active) |open|
        try o.pick(open, rolled[1], try o.flag(true))
    else
        rolled[1];
    frame.live = try o.op(ArithDialect.AndOp, live, kept);
    try self.inlining.work.bind(&frame.environment, result, .{ .scalar = rolled[0] });
}

pub fn emitUnroll(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    arena: data_owner.Arena,
) Error!void {
    const target = frame.target;
    const key = try signature.keyOf(op.getOperand(0) orelse return Error.MalformedModule);
    const declaration = try declarationOf(self.ir.module.allocator, key, self.status.weights);
    defer declaration.deinit(self.ir.module.allocator);
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const offset = try self.inlining.work.scalar(frame.environment, op, 0);
    const offsets = try self.scratch().alloc(u64, declaration.sort_count);
    @memset(offsets, 1);
    const layer = try declaration.layerOf(self.ir.module.allocator, declaration.root, offsets);
    defer layer.deinit(self.ir.module.allocator);
    const value = try layerValue(self, target, try signature.keyOf(result), .{
        .declaration = &declaration,
        .sort = declaration.root,
        .layer = &layer,
        .arena = arena,
        .at = try arena.node(target, offset),
        .tag = null,
        .results = null,
    }, try weight_status.executionOpen(self, frame));
    try self.inlining.work.bind(&frame.environment, result, value);
}

pub fn layerValue(
    self: *Conversion,
    target: *ir.Block,
    key: []const u8,
    node: LayerNode,
    active: ?*ir.Value,
) Error!Value {
    const layout = try self.layoutOf(key);
    if (layout.lanes != node.layer.lanes) return Error.MalformedModule;
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    if (layout.bearing()) {
        const to = try self.allocate(target, key);
        const guard = if (active) |open| try o.branch(open, &.{}) else null;
        const inside = if (guard) |held| o.in(held.getThenBlock()) else o;
        try layerWords(self, inside, node, .{ .view = to });
        if (guard) |held| {
            try inside.yield(&.{});
            const otherwise = held.getElseBlock() orelse return Error.MalformedModule;
            try self.clear(otherwise, to, node.layer.lanes);
            try o.in(otherwise).yield(&.{});
        }
        return .{ .view = to };
    }
    const flat = try layout.flat();
    std.debug.assert(flat.len == node.layer.lanes);
    var laid: [max_components]*ir.Value = undefined;
    if (active) |open| {
        var types: [max_components]ir.Type = @splat(self.ir.natural);
        const guard = try o.branch(open, types[0..flat.len]);
        const inside = o.in(guard.getThenBlock());
        try layerWords(self, inside, node, .{ .words = laid[0..flat.len] });
        try inside.yield(laid[0..flat.len]);
        const otherwise = o.in(guard.getElseBlock() orelse return Error.MalformedModule);
        const zero = try otherwise.nat(0);
        for (laid[0..flat.len]) |*word| word.* = zero;
        try otherwise.yield(laid[0..flat.len]);
        for (laid[0..flat.len], 0..) |*word, position| word.* = guard.op.getResult(position).?;
    } else try layerWords(self, o, node, .{ .words = laid[0..flat.len] });
    var lanes: [max_components]*ir.Value = undefined;
    for (flat.slice(), laid[0..flat.len], lanes[0..flat.len]) |kind, word, *lane| {
        lane.* = try self.laneOf(target, word, kind);
    }
    return Value.fromLanes(lanes[0..flat.len]);
}

pub fn layerWords(self: *Conversion, o: data_owner.Ops, node: LayerNode, into: Into) Error!void {
    const layer = node.layer;
    const first = node.declaration.tagsOf(node.sort).first;
    const tag = node.tag orelse try node.arena.tag(o.block, node.at);
    for (0..layer.count -| 1) |index| {
        const after = try o.cmp(.ugt, tag, try o.nat(first + index));
        try into.put(o, layer.tag_at[index], try self.wordOf(o.block, after, .boolean));
    }
    var part: [max_components]*ir.Value = undefined;
    var types: [max_components]ir.Type = @splat(self.ir.natural);
    for (0..layer.count) |index| {
        const constructor = &node.declaration.slice()[first + index];
        const width = try signature.hostSize(try node.partWidth(constructor));
        const start = layer.part_at[index];
        if (layer.count == 1) {
            try node.partWords(o, constructor, try into.from(o, start));
            continue;
        }
        const spot = try into.from(o, start);
        if (spot == .words and (width > part.len or width > spot.words.len)) return Error.MalformedModule;
        const results: []const ir.Type = if (spot == .view) &.{} else types[0..width];
        const branch = try o.branch(try o.is(tag, first + index), results);
        const then = o.in(branch.getThenBlock());
        const otherwise = o.in(branch.getElseBlock() orelse return Error.MalformedModule);
        switch (spot) {
            .view => |place_at| {
                try node.partWords(then, constructor, .{ .view = place_at });
                try then.yield(&.{});
                try self.clear(otherwise.block, place_at, width);
                try otherwise.yield(&.{});
            },
            .words => |held| {
                try node.partWords(then, constructor, .{ .words = part[0..width] });
                try then.yield(part[0..width]);
                const zero = try otherwise.nat(0);
                for (part[0..width]) |*word| word.* = zero;
                try otherwise.yield(part[0..width]);
                for (held[0..width], 0..) |*word, position| {
                    word.* = branch.op.getResult(position).?;
                }
            },
        }
    }
}

pub fn laidOf(self: *Conversion, target: *ir.Block, value: Value, key: []const u8) Error!Laid {
    switch (value) {
        .view => |from| return .{ .view = from },
        .scalar, .pack => {},
        else => return Error.MalformedModule,
    }
    const layout = try self.layoutOf(key);
    if (layout.bearing()) return Error.MalformedModule;
    const flat = try layout.flat();
    var storage: [max_components]*ir.Value = undefined;
    const lanes = try value.flatten(&storage);
    if (lanes.len != flat.len) return Error.MalformedModule;
    var laid: Laid = .{ .words = .{ .len = lanes.len } };
    for (lanes, flat.slice(), laid.words.items[0..lanes.len]) |lane, kind, *word| {
        word.* = try self.wordOf(target, lane, kind);
    }
    return laid;
}

pub fn ensureFoldHelper(
    self: *Conversion,
    value_key: []const u8,
    algebra_key: []const u8,
    result_key: []const u8,
) Error!*const OutlinedHelpers.FoldEntry {
    const outlined = self.data.outlined orelse return Error.MalformedModule;
    if (outlined.findFold(value_key, algebra_key)) |found| return found;
    const held = outlined.arena.allocator();
    const name = std.fmt.allocPrint(held, "church_data_fold_{d}", .{outlined.folds.items.len}) catch return Error.OutOfMemory;
    const declaration = try declarationOf(self.ir.module.allocator, value_key, self.status.weights);
    defer declaration.deinit(self.ir.module.allocator);
    const boolean = try nativeType(self.ir.ctx, .boolean);
    const param_count: usize = closureArity(self) + declaration.sort_count;
    const param_types = self.scratch().alloc(ir.Type, param_count) catch return Error.OutOfMemory;
    param_types[0] = self.ir.work.type;
    param_types[1] = self.ir.chain.type;
    param_types[2] = boolean;
    param_types[3] = self.ir.natural;
    param_types[4] = self.ir.index;
    param_types[5] = self.ir.index;
    if (self.ir.held) |buffer| param_types[6] = buffer.type;
    for (param_types[closureArity(self)..]) |*t| t.* = self.ir.natural;
    const function = FuncDialect.FuncOp.create(self.ir.ctx, .unknown, name, param_types, &.{boolean}) catch return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(function.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(function.op) catch return Error.OutOfMemory;
    const entry = function.getEntryBlock();
    const args = entry.arguments.items;

    const saved_placement = self.inlining.work.placement;
    const saved_need = self.ir.workspace.need;
    const saved_sum = self.ir.workspace.sum;
    self.inlining.work.placement = .{};
    self.inlining.work.placement.open(self.ir.module.allocator);
    self.inlining.work.placement.reset(outlined.reuse);
    self.ir.workspace.need = 0;
    self.ir.workspace.sum = 0;
    defer {
        self.inlining.work.placement.close();
        self.inlining.work.placement = saved_placement;
        self.ir.workspace.need = saved_need;
        self.ir.workspace.sum = saved_sum;
    }

    var helper = self.*;
    helper.ir.entry = entry;
    helper.ir.work = args[0];
    helper.ir.chain = args[1];
    helper.ir.input = args[0];
    helper.ir.output = args[0];
    helper.data.closure_frame = args[5];
    helper.ir.held = if (self.ir.held != null) args[6] else null;
    helper.ir.applied_entry = true;
    helper.core.prefix_count = 0;
    helper.core.fused_count = 0;
    helper.data.chain_count = 0;
    helper.status.linear_written = 0;
    helper.data.closure_result = null;
    if (helper.core.addressed_draws) {
        helper.lanes.draw_key = .{
            try helper.loadWord(entry, helper.ir.chain, try helper.indexConstant(entry, 0)),
            try helper.loadWord(entry, helper.ir.chain, try helper.indexConstant(entry, 1)),
        };
        helper.lanes.draw_invocation = try helper.loadWord(entry, helper.ir.chain, try helper.indexConstant(entry, 2));
        helper.lanes.occurrence = .{};
    }
    if (self.status.weight_slot) |slot| helper.status.weight_slot = .{ .word = slot.word, .index = try helper.indexConstant(entry, slot.word) };
    const helper_arena = try arenaForHelper(self, &helper, entry);
    helper.data.arena = helper_arena;

    try self.inlining.work.folds.ensure(self.inlining.work.allocator, helper.data.fold_count);
    const index = helper.data.fold_count;
    const open = &self.inlining.work.folds.at(index).*;
    open.declaration = declaration;
    open.closures = try helper.scratch().alloc(Closure, declaration.sort_count);
    open.functions = try helper.scratch().alloc(Value, declaration.sort_count);
    open.arrows = try helper.scratch().alloc([]const u8, declaration.sort_count);
    open.layers = try helper.scratch().alloc([]const u8, declaration.sort_count);
    open.results = try helper.scratch().alloc([]const u8, declaration.sort_count);
    open.sites = try helper.scratch().alloc(Site, declaration.constructor_count);
    open.child_lanes = try helper.scratch().alloc(u64, declaration.sort_count);
    @memset(open.child_lanes, 0);
    var rest = algebra_key;
    var widest: u64 = 0;
    for (0..declaration.sort_count) |sort| {
        var arrow = rest;
        if (sort + 1 < declaration.sort_count) {
            const parts = try signature.split(rest, .product);
            arrow, rest = parts;
        }
        open.functions[sort] = .{ .scalar = args[closureArity(self) + sort] };
        open.arrows[sort] = arrow;
        open.layers[sort], open.results[sort] = try signature.split(arrow, .arrow);
        open.child_lanes[sort] = try helper.widthOf(open.results[sort]);
        widest = @max(widest, open.child_lanes[sort]);
    }
    if (!std.mem.eql(u8, open.results[declaration.root], result_key)) {
        return Error.MalformedModule;
    }
    open.walk = .{
        .arena = helper_arena,
        .declaration = &open.declaration,
        .result_lanes = widest,
        .turns = .{ .buffer = helper.ir.work, .offset = args[4] },
    };
    open.site_count = 0;
    const o: data_owner.Ops = .{ .words = helper.words(), .block = entry };
    const root = try o.pick(args[2], args[3], try o.nat(0));
    helper.data.fold_count += 1;
    const folded = try open.walk.emit(entry, root, args[2], Sites{ .open = open });
    std.debug.assert(open.site_count > 0);
    open.occurrence = helper.lanes.occurrence;
    try pushSite(&helper, index, 0);
    const kept = try o.pick(args[2], folded.live, try o.flag(true));
    const ret = FuncDialect.ReturnOp.create(self.ir.ctx, .unknown, &.{kept}) catch return Error.OutOfMemory;
    entry.addOperation(ret.op) catch return Error.OutOfMemory;

    const frame_words = self.inlining.work.placement.high;
    self.status.helpers = helper.status.helpers;
    self.core.declared_uniform = helper.core.declared_uniform;
    self.core.declared_word = helper.core.declared_word;
    self.status.declared_lgamma = helper.status.declared_lgamma;
    self.data.declared_compact_arena = helper.data.declared_compact_arena;
    self.core.scan_defined = helper.core.scan_defined;
    self.core.guide_defined = helper.core.guide_defined;
    self.core.target_defined = helper.core.target_defined;
    self.lanes.draw_site = helper.lanes.draw_site;

    outlined.folds.append(held, .{
        .value_key = held.dupe(u8, value_key) catch return Error.OutOfMemory,
        .algebra_key = held.dupe(u8, algebra_key) catch return Error.OutOfMemory,
        .name = name,
        .frame_words = frame_words,
    }) catch return Error.OutOfMemory;
    return &outlined.folds.items[outlined.folds.items.len - 1];
}

pub fn emitDataFold(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    arena: data_owner.Arena,
) Error!void {
    const target = frame.target;
    const inlining = self.inlining.work;
    const live = frame.live orelse return Error.MalformedModule;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const result_key = try signature.keyOf(result);
    const algebra_value = op.getOperand(0) orelse return Error.MalformedModule;
    const algebra_key = try signature.keyOf(algebra_value);
    const value_key = try signature.keyOf(op.getOperand(1) orelse return Error.MalformedModule);
    if (self.data.closure_plan != null and self.data.outlined != null and try self.data.outlined.?.foldCount(self.scratch(), value_key, algebra_key) >= 2) {
        const declaration = try declarationOf(self.ir.module.allocator, value_key, self.status.weights);
        defer declaration.deinit(self.ir.module.allocator);
        if (declaration.root == data_owner.layout.empty_sort) {
            const empty = try weight_status.zeroValue(self, target, result_key);
            return inlining.bind(&frame.environment, result, empty);
        }
        const fold_entry = try ensureFoldHelper(self, value_key, algebra_key, result_key);
        var algebra = try inlining.operand(frame.environment, op, 0);
        var rest = algebra_key;
        var widest: u64 = 0;
        const call_args = self.scratch().alloc(*ir.Value, closureArity(self) + declaration.sort_count) catch return Error.OutOfMemory;
        for (0..declaration.sort_count) |sort| {
            var arrow = rest;
            var part = algebra;
            if (sort + 1 < declaration.sort_count) {
                const parts = try signature.split(rest, .product);
                arrow, rest = parts;
                var storage: [max_components]*ir.Value = undefined;
                const lanes = try algebra.flatten(&storage);
                const left = (try internal_layout.flatOf(self.scratch(), parts[0], self.status.weights)).len;
                part = try Value.fromLanes(lanes[0..left]);
                algebra = try Value.fromLanes(lanes[left..]);
            }
            call_args[closureArity(self) + sort] = switch (part) {
                .scalar => |v| v,
                else => return Error.MalformedModule,
            };
            const arrow_parts = try signature.split(arrow, .arrow);
            widest = @max(widest, try self.widthOf(arrow_parts[1]));
        }
        const turns = try data_owner.fold.turnWords(&declaration, arena.capacity, widest);
        const total_lanes = try signature.total(turns, fold_entry.frame_words);
        const buf = try self.allocateLanes(target, total_lanes);
        const frame_offset = try self.indexSum(target, buf.offset, try self.indexConstant(target, turns));
        if (frame.latched) |held| {
            try weight_status.latchWord(self, target, held);
            frame.latched = try self.naturalConstant(target, runningWord(.none));
        }
        inlining.holdExhaustion();
        const o: data_owner.Ops = .{ .words = self.words(), .block = target };
        const offset = try inlining.scalar(frame.environment, op, 1);
        const active = try weight_status.executionOpen(self, frame);
        const boolean = try nativeType(self.ir.ctx, .boolean);
        call_args[0] = self.ir.work;
        call_args[1] = self.ir.chain;
        call_args[2] = active orelse try o.flag(true);
        call_args[3] = offset;
        call_args[4] = buf.offset;
        call_args[5] = frame_offset;
        if (self.ir.held) |buffer| call_args[6] = buffer;
        const call = FuncDialect.CallOp.create(self.ir.ctx, .unknown, fold_entry.name, call_args, &.{boolean}) catch return Error.OutOfMemory;
        const kept = try self.place(target, call.op);
        frame.live = try o.op(ArithDialect.AndOp, live, kept);
        const value = try weight_status.read(self, target, .{ .buffer = self.ir.work, .offset = buf.offset }, result_key);
        return inlining.bind(&frame.environment, result, value);
    }
    try self.inlining.work.folds.ensure(self.inlining.work.allocator, self.data.fold_count);
    const index = self.data.fold_count;
    const open = &self.inlining.work.folds.at(index).*;
    open.declaration = try declarationOf(self.ir.module.allocator, value_key, self.status.weights);
    const declaration = &open.declaration;
    if (declaration.root == data_owner.layout.empty_sort) {
        const empty = try weight_status.zeroValue(self, target, result_key);
        return inlining.bind(&frame.environment, result, empty);
    }
    open.closures = try self.scratch().alloc(Closure, declaration.sort_count);
    open.functions = try self.scratch().alloc(Value, declaration.sort_count);
    open.arrows = try self.scratch().alloc([]const u8, declaration.sort_count);
    open.layers = try self.scratch().alloc([]const u8, declaration.sort_count);
    open.results = try self.scratch().alloc([]const u8, declaration.sort_count);
    open.sites = try self.scratch().alloc(Site, declaration.constructor_count);
    open.child_lanes = try self.scratch().alloc(u64, declaration.sort_count);
    @memset(open.child_lanes, 0);
    var algebra = try inlining.operand(frame.environment, op, 0);
    var rest = algebra_key;
    var widest: u64 = 0;
    for (0..declaration.sort_count) |sort| {
        var arrow = rest;
        var part = algebra;
        if (sort + 1 < declaration.sort_count) {
            const parts = try signature.split(rest, .product);
            arrow, rest = parts;
            if (self.data.closure_plan != null) {
                var storage: [max_components]*ir.Value = undefined;
                const lanes = try algebra.flatten(&storage);
                const left = (try internal_layout.flatOf(self.scratch(), parts[0], self.status.weights)).len;
                part = try Value.fromLanes(lanes[0..left]);
                algebra = try Value.fromLanes(lanes[left..]);
            } else {
                const deferred = switch (algebra) {
                    .pair => |held| held,
                    else => return Error.MalformedModule,
                };
                part = try inlining.operand(deferred.environment, deferred.op, 0);
                algebra = try inlining.operand(deferred.environment, deferred.op, 1);
            }
        }
        open.functions[sort] = part;
        open.arrows[sort] = arrow;
        if (self.data.closure_plan == null) open.closures[sort] = switch (part) {
            .closure => |closure| closure,
            else => return Error.MalformedModule,
        };
        open.layers[sort], open.results[sort] = try signature.split(arrow, .arrow);
        open.child_lanes[sort] = try self.widthOf(open.results[sort]);
        widest = @max(widest, open.child_lanes[sort]);
    }
    if (!std.mem.eql(u8, open.results[declaration.root], result_key)) {
        return Error.MalformedModule;
    }
    const turns = try data_owner.fold.turnWords(declaration, arena.capacity, widest);
    open.walk = .{
        .arena = arena,
        .declaration = declaration,
        .result_lanes = widest,
        .turns = try self.allocateLanes(target, turns),
    };
    open.site_count = 0;
    if (frame.latched) |held| {
        try weight_status.latchWord(self, target, held);
        frame.latched = try self.naturalConstant(target, runningWord(.none));
    }
    inlining.holdExhaustion();
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    const offset = try inlining.scalar(frame.environment, op, 1);
    const active = try weight_status.executionOpen(self, frame);
    const root = if (active) |held| try o.pick(held, offset, try o.nat(0)) else offset;
    self.data.fold_count += 1;
    const folded = try open.walk.emit(target, root, active, Sites{ .open = open });
    std.debug.assert(open.site_count > 0);
    const kept = if (active) |held|
        try o.pick(held, folded.live, try o.flag(true))
    else
        folded.live;
    frame.live = try o.op(ArithDialect.AndOp, live, kept);
    const value = try weight_status.read(self, target, folded.result, result_key);
    try inlining.bind(&frame.environment, result, value);
    open.occurrence = self.lanes.occurrence;
    try pushSite(self, index, 0);
}

pub fn pushSite(self: *Conversion, fold: usize, site: u8) Error!void {
    const open = &self.inlining.work.folds.at(fold).*;
    const held = open.sites[site];
    const sort = held.node.sort;
    const layer = try open.declaration.layerOf(self.ir.module.allocator, sort, open.child_lanes);
    defer layer.deinit(self.ir.module.allocator);
    const argument = try layerValue(self, held.block, open.layers[sort], .{
        .declaration = &open.declaration,
        .sort = sort,
        .layer = &layer,
        .arena = open.walk.arena,
        .at = held.node.at,
        .tag = held.node.tag,
        .results = .{ .node = held.node, .lanes = open.child_lanes },
    }, null);
    if (self.core.addressed_draws) {
        const max_turns = open.walk.arena.capacity + 1;
        self.lanes.occurrence = if (held.node.turns) |turns|
            try emit_lanes.occurrenceAfterDynamic(self, held.block, open.occurrence, held.node.step, turns, max_turns)
        else
            try emit_lanes.occurrenceAfter(self, held.block, open.occurrence, held.node.step, max_turns);
    }
    if (self.data.closure_plan != null) {
        var frame = Frame{ .operations = undefined, .environment = null, .destination = null, .target = held.block, .live = held.live };
        const value = try callClosure(self, &frame, open.functions[sort], argument, open.arrows[sort]);
        return dataYield(self, .{ .fold = @intCast(fold), .site = site }, held.block, value, frame.live);
    }
    try self.inlining.work.push(open.closures[sort], argument, null, held.block, false, held.live);
    const top = &self.inlining.work.frames.at(self.inlining.work.depth - 1).*;
    top.data = .{ .fold = @intCast(fold), .site = site };
}

pub fn dataYield(
    self: *Conversion,
    turn: DataTurn,
    target: *ir.Block,
    value: Value,
    live: ?*ir.Value,
) Error!void {
    const open = &self.inlining.work.folds.at(turn.fold).*;
    if (self.core.addressed_draws) self.lanes.occurrence = open.occurrence;
    const held = open.sites[turn.site];
    try weight_status.write(self, target, value, open.resultOf(turn.site), held.node.out);
    try endLoop(self.ir.ctx, target, &.{live orelse held.live});
    if (turn.site + 1 < open.site_count) return pushSite(self, turn.fold, turn.site + 1);
    std.debug.assert(turn.fold + 1 == self.data.fold_count);
    self.data.fold_count -= 1;
}

pub fn regionsMayRoll(op: *ir.Operation) Error!bool {
    var walk = signature.Walk.under(op);
    while (try walk.next()) |reached| {
        const inner = switch (reached) {
            .visit => |visited| visited,
            .leave => continue,
        };
        if (std.mem.eql(u8, inner.name.name, dialect.ChurchDialect.DataRollOp.operation_name) or
            std.mem.eql(u8, inner.name.name, dialect.ChurchDialect.AppOp.operation_name))
        {
            return true;
        }
    }
    return false;
}

pub fn scanBlockCompaction(self: *Conversion, block: *ir.Block, max_entries: *usize, max_frames: *usize) Error!void {
    var operations = block.getOperations();
    while (operations.next()) |op| {
        const name = op.name.name;
        const is_chain = std.mem.eql(u8, name, dialect.ChurchDialect.DataChainOp.operation_name) or
            std.mem.eql(u8, name, dialect.ChurchDialect.ShapeChainOp.operation_name);
        const is_loop = std.mem.eql(u8, name, dialect.ChurchDialect.StateLoopOp.operation_name);
        if ((is_chain or is_loop) and (try regionsMayRoll(op))) {
            const state_val = if (is_chain) op.getResult(0) else op.getOperand(0);
            if (state_val) |val| {
                if (signature.keyOf(val)) |state_key| {
                    if (data_owner.compact.compilePlan(self.scratch(), state_key, self.status.weights)) |plan| {
                        if (plan.holds_data) {
                            max_entries.* = @max(max_entries.*, plan.entries);
                            max_frames.* = @max(max_frames.*, plan.max_frames);
                        }
                    } else |_| {}
                } else |_| {}
            }
        }
        for (0..op.getNumRegions()) |r_idx| {
            const region = op.getRegion(r_idx).?;
            var blocks = region.getBlocks();
            while (blocks.next()) |nested| {
                try scanBlockCompaction(self, nested, max_entries, max_frames);
            }
        }
    }
}

pub fn reserveCompactScratch(self: *Conversion, body: *ir.Block, capacity: u64) Error!void {
    var max_entries: usize = 0;
    var max_frames: usize = 0;
    try scanBlockCompaction(self, body, &max_entries, &max_frames);
    if (max_entries == 0) return;
    const needed = try data_owner.compact.scratchWords(capacity, max_entries, max_frames);
    if (needed == 0) return;
    const placed = try self.reserve(needed);
    if (placed.slot) |slot| self.inlining.work.placement.pin(slot);
    self.data.compact_scratch_word = placed.word;
    self.data.compact_scratch_words = needed;
}

pub fn prepareChainCompaction(
    self: *Conversion,
    target: *ir.Block,
    op: *ir.Operation,
    state_key: []const u8,
    state: View,
) Error!?LoopCompaction {
    if (!self.data.compact_arena or self.lanes.arena_allocator != null) return null;
    const arena = self.data.arena orelse return null;
    if (arena.capacity == 0) return null;
    if (!(try regionsMayRoll(op))) return null;
    return try emitLoopCompactionSetup(self, target, arena, state_key, state, 0);
}

pub fn prepareStateLoopCompaction(
    self: *Conversion,
    target: *ir.Block,
    op: *ir.Operation,
    state_key: []const u8,
    state_flat_len: usize,
) Error!?LoopCompaction {
    if (!self.data.compact_arena or self.lanes.arena_allocator != null) return null;
    const arena = self.data.arena orelse return null;
    if (arena.capacity == 0) return null;
    if (!(try regionsMayRoll(op))) return null;
    const plan = try data_owner.compact.compilePlan(self.scratch(), state_key, self.status.weights);
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    const pin = try o.load(arena.base);
    if (!plan.holds_data) {
        return .{ .pin = pin, .holds_data = false };
    }
    const state_layout = try internal_layout.layoutIn(self.scratch(), state_key, self.status.weights);
    const state_placed = try self.reserve(state_layout.lanes);
    if (state_placed.slot) |slot| self.inlining.work.placement.pin(slot);
    const state_view = try self.placedView(target, state_placed);
    return try emitLoopCompactionFromPlan(self, target, arena, pin, plan, state_key, state_view, state_flat_len);
}

pub fn emitLoopCompactionSetup(
    self: *Conversion,
    target: *ir.Block,
    arena: data_owner.Arena,
    state_key: []const u8,
    state_view: View,
    state_flat_len: usize,
) Error!LoopCompaction {
    const plan = try data_owner.compact.compilePlan(self.scratch(), state_key, self.status.weights);
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    const pin = try o.load(arena.base);
    if (!plan.holds_data) {
        return .{ .pin = pin, .holds_data = false };
    }
    return emitLoopCompactionFromPlan(self, target, arena, pin, plan, state_key, state_view, state_flat_len);
}

pub fn emitLoopCompactionFromPlan(
    self: *Conversion,
    target: *ir.Block,
    _: data_owner.Arena,
    pin: *ir.Value,
    plan: data_owner.compact.Plan,
    state_key: []const u8,
    state_view: View,
    state_flat_len: usize,
) Error!LoopCompaction {
    const arena_place = self.ir.workspace.data_arena orelse return Error.MalformedModule;
    try self.declareCompactArena();
    const meta_lanes: u64 = data_owner.compact.runtime_header_words + plan.words.len;
    const meta_placed = try self.reserve(meta_lanes);
    if (meta_placed.slot) |slot| self.inlining.work.placement.pin(slot);
    const meta = try self.placedView(target, meta_placed);
    const loc = ir.Location.getUnknown();
    const meta_cast = ArithDialect.CastOp.create(self.ir.ctx, loc, meta.offset, self.ir.natural) catch
        return Error.OutOfMemory;
    const meta_offset = try self.place(target, meta_cast.op);
    const state_cast = ArithDialect.CastOp.create(self.ir.ctx, loc, state_view.offset, self.ir.natural) catch
        return Error.OutOfMemory;
    const state_offset = try self.place(target, state_cast.op);
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    try o.store(try o.nat(arena_place.word), meta);
    try o.store(pin, try o.past(meta, 1));
    try o.store(pin, try o.past(meta, 2));
    try o.store(state_offset, try o.past(meta, 3));
    try o.store(try o.nat(self.data.compact_scratch_word), try o.past(meta, 4));
    try o.store(try o.nat(self.data.compact_scratch_words), try o.past(meta, 5));
    for (plan.words, 0..) |word, idx| {
        try o.store(
            try o.nat(word),
            try o.past(meta, data_owner.compact.runtime_header_words + idx),
        );
    }
    return .{
        .pin = pin,
        .holds_data = true,
        .meta = meta,
        .meta_offset = meta_offset,
        .state_view = state_view,
        .state_key = state_key,
        .state_flat_len = state_flat_len,
    };
}

pub fn compactionCondition(
    self: *Conversion,
    target: *ir.Block,
    arena: data_owner.Arena,
    comp: LoopCompaction,
    active: ?*ir.Value,
) Error!*ir.Value {
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    const top = try o.load(arena.base);
    const ceiling = try o.load(arena.ceiling);
    const clean_top = if (comp.holds_data) try o.load(try o.past(comp.meta, 2)) else comp.pin;
    const has_dirty = try o.cmp(.ugt, top, clean_top);
    const safe_dirty = try o.pick(has_dirty, try o.op(ArithDialect.SubOp, top, clean_top), try o.nat(0));
    const has_used = try o.cmp(.ugt, top, comp.pin);
    const safe_used = try o.pick(has_used, try o.op(ArithDialect.SubOp, top, comp.pin), try o.nat(0));
    const has_avail = try o.cmp(.ugt, ceiling, comp.pin);
    const safe_avail = try o.pick(has_avail, try o.op(ArithDialect.SubOp, ceiling, comp.pin), try o.nat(0));
    const min_dirty = try o.cmp(.uge, safe_dirty, try o.nat(64));
    const quarter = try o.op(ArithDialect.UshrOp, safe_avail, try o.nat(2));
    const eighth = try o.op(ArithDialect.UshrOp, safe_avail, try o.nat(3));
    const over_quarter = try o.cmp(.uge, safe_used, quarter);
    const over_eighth = try o.cmp(.uge, safe_dirty, eighth);
    var cond = try o.op(ArithDialect.AndOp, has_dirty, min_dirty);
    cond = try o.op(ArithDialect.AndOp, cond, over_quarter);
    cond = try o.op(ArithDialect.AndOp, cond, over_eighth);
    if (active) |flag| cond = try o.op(ArithDialect.AndOp, flag, cond);
    return cond;
}

pub fn maybeCompactChain(
    self: *Conversion,
    comp: LoopCompaction,
    target: *ir.Block,
    live: ?*ir.Value,
) Error!void {
    const arena = self.data.arena orelse return;
    const cond = try compactionCondition(self, target, arena, comp, live);
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    const branch = try o.branch(cond, &.{});
    const then_o = o.in(branch.getThenBlock());
    if (comp.holds_data) {
        const call = FuncDialect.CallOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            engine.compact_arena_symbol,
            &.{ self.ir.work, comp.meta_offset },
            &.{},
        ) catch return Error.OutOfMemory;
        then_o.block.addOperation(call.op) catch return Error.OutOfMemory;
    } else {
        try then_o.store(comp.pin, arena.base);
    }
    try then_o.yield(&.{});
    const else_o = o.in(branch.getElseBlock() orelse return Error.MalformedModule);
    try else_o.yield(&.{});
}

pub fn maybeResetAttemptArena(
    self: *Conversion,
    target: *ir.Block,
    comp: LoopCompaction,
    live: *ir.Value,
    accepted: *ir.Value,
) Error!void {
    if (comp.holds_data) return;
    const arena = self.data.arena orelse return;
    const o: data_owner.Ops = .{ .words = self.words(), .block = target };
    const not_accepted = try o.pick(accepted, try o.flag(false), try o.flag(true));
    const continuing = try o.op(ArithDialect.AndOp, live, not_accepted);
    const cond = try compactionCondition(self, target, arena, comp, continuing);
    const branch = try o.branch(cond, &.{});
    const then_o = o.in(branch.getThenBlock());
    try then_o.store(comp.pin, arena.base);
    try then_o.yield(&.{});
    const else_o = o.in(branch.getElseBlock() orelse return Error.MalformedModule);
    try else_o.yield(&.{});
}

pub fn emitAttemptYieldWithCompaction(
    self: *Conversion,
    target: *ir.Block,
    attempt: Attempt,
    live: *ir.Value,
    value: Value,
) Error!void {
    const comp = attempt.compaction orelse return emitAttemptYield(self.ir.ctx, target, attempt, live, value);
    const loc = ir.Location.getUnknown();
    var lanes: [max_components + 1]*ir.Value = undefined;
    const outcome = try value.flatten(lanes[1..][0..max_components]);
    const tag = try nativeType(self.ir.ctx, .boolean);
    if (outcome.len == 0 or !outcome[0].type.eql(tag)) return Error.MalformedModule;
    const natural = try nativeType(self.ir.ctx, .natural);
    const one = ArithDialect.ConstantOp.createInt(self.ir.ctx, loc, natural, 1) catch
        return Error.OutOfMemory;
    target.addOperation(one.op) catch return Error.OutOfMemory;
    const next = ArithDialect.AddOp.create(self.ir.ctx, loc, attempt.counter, one.getResult()) catch
        return Error.OutOfMemory;
    target.addOperation(next.op) catch return Error.OutOfMemory;
    lanes[0], lanes[1] = try loseExhausted(self.ir.ctx, target, attempt, live, next.getResult(), lanes[1]);
    if (!comp.holds_data) {
        try maybeResetAttemptArena(self, target, comp, live, lanes[1]);
    } else if (comp.state_flat_len > 0) {
        const arena = self.data.arena orelse return Error.MalformedModule;
        const o: data_owner.Ops = .{ .words = self.words(), .block = target };
        const not_accepted = try o.pick(lanes[1], try o.flag(false), try o.flag(true));
        const continuing = try o.op(ArithDialect.AndOp, live, not_accepted);
        const cond = try compactionCondition(self, target, arena, comp, continuing);
        var state_types: [max_components]ir.Type = undefined;
        for (0..comp.state_flat_len) |idx| state_types[idx] = lanes[2 + idx].type;
        const branch = try o.branch(cond, state_types[0..comp.state_flat_len]);
        const then_block = branch.getThenBlock();
        const state_val = try Value.fromLanes(lanes[2 .. 2 + comp.state_flat_len]);
        try weight_status.write(self, then_block, state_val, comp.state_key, comp.state_view);
        const call = FuncDialect.CallOp.create(
            self.ir.ctx,
            loc,
            engine.compact_arena_symbol,
            &.{ self.ir.work, comp.meta_offset },
            &.{},
        ) catch return Error.OutOfMemory;
        then_block.addOperation(call.op) catch return Error.OutOfMemory;
        const rebased = try weight_status.read(self, then_block, comp.state_view, comp.state_key);
        var rebased_buf: [max_components]*ir.Value = undefined;
        const rebased_lanes = try rebased.flatten(&rebased_buf);
        if (rebased_lanes.len != comp.state_flat_len) return Error.MalformedModule;
        try o.in(then_block).yield(rebased_lanes);
        const else_block = branch.getElseBlock() orelse return Error.MalformedModule;
        try o.in(else_block).yield(lanes[2 .. 2 + comp.state_flat_len]);
        for (0..comp.state_flat_len) |idx| {
            lanes[2 + idx] = branch.getResult(idx) orelse return Error.MalformedModule;
        }
    }
    const yielded = ScfDialect.YieldOp.create(self.ir.ctx, loc, lanes[0 .. 1 + outcome.len]) catch
        return Error.OutOfMemory;
    target.addOperation(yielded.op) catch return Error.OutOfMemory;
}
