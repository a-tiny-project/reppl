const std = @import("std");
const choir = @import("choir");
const accy = @import("accy");
const context = @import("context.zig");
const inlining_mod = @import("inlining.zig");
const conv_types = @import("types.zig");
const emit_lanes = @import("emit_lanes.zig");
const weight_status = @import("weight_status.zig");
const reduction_pass = @import("reduction.zig");
const signature = @import("../signature.zig");
const internal_layout = @import("../internal_layout.zig");
const weight_owner = @import("../weight.zig");
const closure_owner = @import("../closure_plan.zig");
const Emission = @import("../emission.zig").Emission;

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const BuiltinDialect = choir.dialects.BuiltinDialect;
const FuncDialect = choir.dialects.FuncDialect;
const MemrefDialect = choir.dialects.MemrefDialect;
const ScfDialect = choir.dialects.ScfDialect;
const AccyDialect = accy.choir.AccyDialect;
const LaneDialect = accy.choir.lane.LaneDialect;

const Conversion = context.Conversion;
const Frame = inlining_mod.Frame;
const Inlining = inlining_mod.Inlining;
const Arms = inlining_mod.Arms;
const Owners = inlining_mod.Owners;

const Error = conv_types.Error;
const Value = conv_types.Value;
const Environment = conv_types.Environment;
const Cell = conv_types.Cell;
const max_components = conv_types.max_components;
const lost_flag = conv_types.lost_flag;
const runningWord = conv_types.runningWord;
const declarationOf = conv_types.declarationOf;
const definedUnder = conv_types.definedUnder;
const loopBound = conv_types.loopBound;
const unbounded_attempts = conv_types.unbounded_attempts;
const maskOf = conv_types.maskOf;
const nativeType = conv_types.nativeType;
const endLoop = conv_types.endLoop;

const sub_dead_flag: u64 = 16;

pub const CachedFlatList = struct {
    block: *ir.Block,
    handle: *ir.Value,
    elem_key: []const u8,
    flat_buffer: *ir.Value,
    flat_offset: *ir.Value,
    flat_tensor_ty: ir.Type,
    length: *ir.Value,
    max_len: u64,
    field_lanes: u64,
    after_op: *ir.Operation,
};

pub const HybridState = struct {
    allocator: std.mem.Allocator,
    precision: conv_types.Precision = .f64,
    offloaded_count: usize = 0,
    has_dynamic_roll: bool = false,
    flat_cache: std.ArrayListUnmanaged(CachedFlatList) = .empty,

    pub fn init(allocator: std.mem.Allocator, body: *ir.Block, precision: conv_types.Precision) Error!HybridState {
        var has_roll = false;
        var walk = signature.Walk.init(body);
        while (try walk.next()) |step| switch (step) {
            .visit => |op| {
                const m = weight_owner.parseMnemonic(op.name.name) orelse continue;
                if (m == .data_roll or m == .positions) {
                    has_roll = true;
                    break;
                }
            },
            .leave => {},
        };
        return .{
            .allocator = allocator,
            .precision = precision,
            .has_dynamic_roll = has_roll,
        };
    }

    pub fn deinit(self: *HybridState) void {
        for (self.flat_cache.items) |entry| {
            self.allocator.free(entry.elem_key);
        }
        self.flat_cache.deinit(self.allocator);
    }

    fn lookupFlatList(self: *const HybridState, block: *ir.Block, handle: *ir.Value, elem_key: []const u8, max_len: u64) ?CachedFlatList {
        var i = self.flat_cache.items.len;
        while (i > 0) {
            i -= 1;
            const entry = self.flat_cache.items[i];
            if (entry.block != block or entry.handle != handle or entry.max_len != max_len) continue;
            if (!std.mem.eql(u8, entry.elem_key, elem_key)) continue;
            if (!arenaCompactedSince(entry.after_op)) return entry;
        }
        return null;
    }

    fn recordFlatList(self: *HybridState, entry: CachedFlatList) Error!void {
        self.flat_cache.append(self.allocator, entry) catch return Error.OutOfMemory;
    }
};

fn arenaCompactedSince(after_op: *ir.Operation) bool {
    var cur = after_op.next_op;
    while (cur) |raw| {
        const op: *ir.Operation = @ptrCast(@alignCast(raw));
        cur = op.next_op;
        if (op.getNumRegions() != 0) return true;
        if (std.mem.eql(u8, op.name.name, FuncDialect.CallOp.operation_name)) return true;
    }
    return false;
}

const FlatListInfo = struct {
    nil_tag: usize,
    cons_tag: usize,
    field_lanes: u64,
    child_offset: u64,
    width: u64,
    max_len: u64,
    elem_key: []const u8,
};

fn flatListInfo(self: *Conversion, alloc: std.mem.Allocator, key: []const u8) Error!?FlatListInfo {
    const policy = self.data.data_policy orelse return null;
    if (self.data.arena == null) return null;
    const decl = declarationOf(alloc, key, self.status.weights) catch return null;
    if (decl.sort_count != 1 or decl.constructor_count != 2) return null;
    var nil_tag: ?usize = null;
    var cons_tag: ?usize = null;
    for (decl.slice(), 0..) |ctor, tag| {
        if (ctor.child_count == 0 and ctor.field_lanes == 0) {
            nil_tag = tag;
        } else if (ctor.child_count == 1) {
            cons_tag = tag;
        } else {
            return null;
        }
    }
    const nil_t = nil_tag orelse return null;
    const cons_t = cons_tag orelse return null;
    const cons = decl.slice()[cons_t];
    if (signature.holdsHead(cons.field, .data) or signature.holdsHead(cons.field, .arrow)) return null;
    const cap = if (!self.hybrid.?.has_dynamic_roll and policy.input_words != null)
        policy.input_words.?
    else
        policy.words;
    const max_len = cap / cons.width;
    const elem_key = alloc.dupe(u8, cons.field) catch return Error.OutOfMemory;
    return .{
        .nil_tag = nil_t,
        .cons_tag = cons_t,
        .field_lanes = cons.field_lanes,
        .child_offset = cons.childAt(0),
        .width = cons.width,
        .max_len = max_len,
        .elem_key = elem_key,
    };
}

const CaptureKind = enum {
    scalar,
    view,
    flat_list,
    closure,
    pair,
    injected,
    list,
    split,
    table,
};

const CaptureEntry = struct {
    source: *ir.Value,
    env: Environment,
    key: []const u8,
    kind: CaptureKind,
    value: Value,
    flat_info: ?FlatListInfo = null,
    scalar_word_offset: u64 = 0,
    scalar_word_count: u64 = 0,
    param_index: ?usize = null,
    length_word_offset: u64 = 0,
    host_flat_buffer: ?*ir.Value = null,
    host_flat_offset: ?*ir.Value = null,
    host_flat_tensor_ty: ?ir.Type = null,
};

const SubAnalysis = struct {
    captures: std.ArrayListUnmanaged(CaptureEntry) = .empty,
    has_draws: bool = false,
    has_categorical: bool = false,
    has_live_ops: bool = false,
};

fn isWrittenDataOp(op: *ir.Operation) Error!bool {
    const mnemonic = weight_owner.parseMnemonic(op.name.name) orelse return false;
    switch (mnemonic) {
        .inl, .inr, .pair => return true,
        .data_roll => {
            const result = op.getResult(0) orelse return Error.MalformedModule;
            const operand = op.getOperand(0) orelse return Error.MalformedModule;
            const layer = signature.Root.of(try signature.keyOf(operand)) catch return false;
            if (!layer.is(.sum) or !std.mem.eql(u8, layer.children[0], "unit")) return false;
            const cell = signature.Root.of(layer.children[1]) catch return false;
            if (!cell.is(.product) or signature.holdsHead(cell.children[0], .data)) return false;
            if (!std.mem.eql(u8, cell.children[1], try signature.keyOf(result))) return false;
            return true;
        },
        else => return false,
    }
}

fn findCapture(list: []const CaptureEntry, source: *ir.Value, env: Environment) ?usize {
    for (list, 0..) |entry, idx| {
        if (entry.source == source and entry.env == env) return idx;
    }
    return null;
}

fn analyzeValueForOffload(
    self: *Conversion,
    alloc: std.mem.Allocator,
    root_op: *ir.Operation,
    src: *ir.Value,
    env: Environment,
    user_op: *ir.Operation,
    operand_idx: usize,
    analysis: *SubAnalysis,
) Error!bool {
    const val = self.inlining.work.lookup(env, src) catch return false;
    const key = signature.keyOf(src) catch return false;
    if (findCapture(analysis.captures.items, src, env)) |existing_idx| {
        if (analysis.captures.items[existing_idx].kind == .flat_list) {
            return flatListUseValid(self, user_op, operand_idx, env);
        }
        return true;
    }
    switch (val) {
        .closure => |cl| {
            analysis.captures.append(alloc, .{
                .source = src,
                .env = env,
                .key = key,
                .kind = .closure,
                .value = val,
            }) catch return Error.OutOfMemory;
            return analyzeBlockForOffload(self, alloc, root_op, cl.body, cl.environment, analysis);
        },
        .table => |tbl| {
            analysis.captures.append(alloc, .{
                .source = src,
                .env = env,
                .key = key,
                .kind = .table,
                .value = val,
            }) catch return Error.OutOfMemory;
            return analyzeBlockForOffload(self, alloc, root_op, tbl.body, tbl.environment, analysis);
        },
        .pair => |def| {
            analysis.captures.append(alloc, .{
                .source = src,
                .env = env,
                .key = key,
                .kind = .pair,
                .value = val,
            }) catch return Error.OutOfMemory;
            const op0 = def.op.getOperand(0) orelse return false;
            const op1 = def.op.getOperand(1) orelse return false;
            if (!try analyzeValueForOffload(self, alloc, root_op, op0, def.environment, def.op, 0, analysis)) return false;
            return analyzeValueForOffload(self, alloc, root_op, op1, def.environment, def.op, 1, analysis);
        },
        .injected => |def| {
            analysis.captures.append(alloc, .{
                .source = src,
                .env = env,
                .key = key,
                .kind = .injected,
                .value = val,
            }) catch return Error.OutOfMemory;
            const op0 = def.op.getOperand(0) orelse return false;
            return analyzeValueForOffload(self, alloc, root_op, op0, def.environment, def.op, 0, analysis);
        },
        .list => |list| {
            var cur = list.head;
            while (cur) |cell| : (cur = cell.rest) {
                switch (cell.element) {
                    .scalar, .pack => {},
                    else => return false,
                }
            }
            analysis.captures.append(alloc, .{
                .source = src,
                .env = env,
                .key = key,
                .kind = .list,
                .value = val,
            }) catch return Error.OutOfMemory;
            return true;
        },
        .split => return false,
        .scalar, .pack => {
            if (signature.holdsHead(key, .arrow)) return false;
            if (signature.holdsHead(key, .data)) {
                if (!flatListUseValid(self, user_op, operand_idx, env)) return false;
                const info = (try flatListInfo(self, alloc, key)) orelse return false;
                analysis.captures.append(alloc, .{
                    .source = src,
                    .env = env,
                    .key = key,
                    .kind = .flat_list,
                    .value = val,
                    .flat_info = info,
                }) catch return Error.OutOfMemory;
                return true;
            }
            const flat = internal_layout.flatOf(self.scratch(), key, self.status.weights) catch return false;
            analysis.captures.append(alloc, .{
                .source = src,
                .env = env,
                .key = key,
                .kind = .scalar,
                .value = val,
                .scalar_word_count = flat.len,
            }) catch return Error.OutOfMemory;
            return true;
        },
        .view => {
            if (signature.holdsHead(key, .arrow) or signature.holdsHead(key, .data)) return false;
            analysis.captures.append(alloc, .{
                .source = src,
                .env = env,
                .key = key,
                .kind = .view,
                .value = val,
            }) catch return Error.OutOfMemory;
            return true;
        },
        .leaves, .flat_list => return false,
    }
}

fn flatListUseValid(self: *Conversion, user_op: *ir.Operation, operand_idx: usize, env: Environment) bool {
    const m = weight_owner.parseMnemonic(user_op.name.name) orelse return false;
    switch (m) {
        .data_fold => {
            if (operand_idx != 1) return false;
            const res = user_op.getResult(0) orelse return false;
            const res_key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(res_key, .data) or signature.holdsHead(res_key, .arrow)) return false;
            const alg = user_op.getOperand(0) orelse return false;
            if (alg.getDefiningOp()) |def_raw| {
                const def_op: *ir.Operation = @ptrCast(@alignCast(def_raw));
                if (weight_owner.parseMnemonic(def_op.name.name) == .lam) return true;
            }
            const bound = self.inlining.work.lookup(env, alg) catch return false;
            return bound == .closure;
        },
        .data_chain => {
            if (operand_idx != 0) return false;
            const res = user_op.getResult(0) orelse return false;
            const res_key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(res_key, .data) or signature.holdsHead(res_key, .arrow)) return false;
            const cap = user_op.getOperand(2) orelse return false;
            const cap_key = signature.keyOf(cap) catch return false;
            if (signature.holdsHead(cap_key, .data) or signature.holdsHead(cap_key, .arrow)) return false;
            return true;
        },
        else => return false,
    }
}

fn analyzeOpTree(
    self: *Conversion,
    alloc: std.mem.Allocator,
    root_op: *ir.Operation,
    op: *ir.Operation,
    env: Environment,
    scope_op: *ir.Operation,
    analysis: *SubAnalysis,
) Error!bool {
    const mnemonic = weight_owner.parseMnemonic(op.name.name) orelse return false;
    switch (mnemonic) {
        .data_unroll, .positions, .shape_chain, .real_lgamma, .real_log1p => return false,
        .uniform => analysis.has_draws = true,
        .categorical => {
            if (self.ir.signature.applied) return false;
            analysis.has_draws = true;
            analysis.has_categorical = true;
            if (op.getOperand(0)) |weights| {
                if (try maskOf(weights)) |compare| {
                    const bound_val = compare.getOperand(1) orelse return false;
                    if (!definedUnder(scope_op, bound_val)) {
                        if (!try analyzeValueForOffload(self, alloc, root_op, bound_val, env, compare, 1, analysis)) return false;
                    }
                }
            }
        },
        .fail => analysis.has_live_ops = true,
        .state_loop => {
            const bound = loopBound(op) catch return false;
            if (bound == unbounded_attempts) return false;
            const state_op = op.getOperand(0) orelse return false;
            const state_key = signature.keyOf(state_op) catch return false;
            if (signature.holdsHead(state_key, .data) or signature.holdsHead(state_key, .arrow)) return false;
            analysis.has_live_ops = true;
        },
        .data_roll => {
            if (!try isWrittenDataOp(op)) return false;
        },
        .data_fold => {
            const res = op.getResult(0) orelse return false;
            const res_key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(res_key, .data) or signature.holdsHead(res_key, .arrow)) return false;
            const alg = op.getOperand(0) orelse return false;
            var alg_is_lam = false;
            if (alg.getDefiningOp()) |def_raw| {
                const def_op: *ir.Operation = @ptrCast(@alignCast(def_raw));
                if (weight_owner.parseMnemonic(def_op.name.name) == .lam) alg_is_lam = true;
            }
            if (!alg_is_lam) {
                if (definedUnder(scope_op, alg)) return false;
                const bound = self.inlining.work.lookup(env, alg) catch return false;
                if (bound != .closure) return false;
            }
        },
        .data_chain => {
            const list_arg = op.getOperand(0) orelse return false;
            if (definedUnder(scope_op, list_arg)) return false;
            const res = op.getResult(0) orelse return false;
            const res_key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(res_key, .data) or signature.holdsHead(res_key, .arrow)) return false;
            const cap = op.getOperand(2) orelse return false;
            const cap_key = signature.keyOf(cap) catch return false;
            if (signature.holdsHead(cap_key, .data) or signature.holdsHead(cap_key, .arrow)) return false;
        },
        else => {},
    }

    const written = try isWrittenDataOp(op);
    for (0..op.getNumResults()) |idx| {
        const res = op.getResult(idx) orelse return false;
        const rkey = signature.keyOf(res) catch return false;
        if (!written and signature.holdsHead(rkey, .data)) return false;
    }

    for (op.getOperandValues(), 0..) |operand, idx| {
        if (!definedUnder(scope_op, operand)) {
            if (!try analyzeValueForOffload(self, alloc, root_op, operand, env, op, idx, analysis)) return false;
        }
    }

    for (0..op.getNumRegions()) |idx| {
        const region = op.getRegion(idx) orelse return false;
        if (!region.hasOneBlock()) return false;
        const block = region.getEntryBlock() orelse return false;
        for (block.arguments.items) |arg| {
            const akey = signature.keyOf(arg) catch return false;
            if (signature.holdsHead(akey, .data) and mnemonic != .lam) return false;
            if (signature.holdsHead(akey, .arrow) and mnemonic != .lam) return false;
        }
        if (try closure_owner.firstUnknown(block) != null) return false;
        var ops = block.getOperations();
        while (ops.next()) |inner| {
            if (!try analyzeOpTree(self, alloc, root_op, inner, env, scope_op, analysis)) return false;
        }
    }
    return true;
}

fn analyzeBlockForOffload(
    self: *Conversion,
    alloc: std.mem.Allocator,
    root_op: *ir.Operation,
    block: *ir.Block,
    env: Environment,
    analysis: *SubAnalysis,
) Error!bool {
    if (try closure_owner.firstUnknown(block) != null) return false;
    const parent = block.getParentOperation() orelse return false;
    var ops = block.getOperations();
    while (ops.next()) |inner| {
        if (!try analyzeOpTree(self, alloc, root_op, inner, env, parent, analysis)) return false;
    }
    return true;
}

fn isOffloadCandidate(self: *Conversion, frame: *Frame, op: *ir.Operation, mnemonic: weight_owner.Mnemonic) Error!bool {
    switch (mnemonic) {
        .tabulate, .vmap => {
            const res = op.getResult(0) orelse return false;
            const key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(key, .arrow) or signature.holdsHead(key, .data)) return false;
            const tensor = (signature.tensorOf(self.scratch(), key) catch return false) orelse return false;
            if (tensor.shape.entries() == 0) return false;
            if ((self.widthOf(key) catch return false) == 0) return false;
            if (mnemonic == .vmap) {
                const src_val = self.inlining.work.operand(frame.environment, op, 0) catch return false;
                if (src_val != .view) return false;
            }
            return true;
        },
        .reduce_sum, .reduce_max, .reduce_min, .reduce_prod => {
            const operand = op.getOperand(0) orelse return false;
            const res = op.getResult(0) orelse return false;
            const res_key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(res_key, .arrow) or signature.holdsHead(res_key, .data)) return false;
            const src_val = self.inlining.work.operand(frame.environment, op, 0) catch return false;
            if (src_val != .view) return false;
            const key = signature.keyOf(operand) catch return false;
            const tensor = (signature.tensorOf(self.scratch(), key) catch return false) orelse return false;
            if (tensor.shape.entries() == 0) return false;
            if ((self.widthOf(res_key) catch return false) == 0) return false;
            return true;
        },
        .categorical => {
            if (self.ir.signature.applied) return false;
            const operand = op.getOperand(0) orelse return false;
            const src_val = self.inlining.work.operand(frame.environment, op, 0) catch return false;
            if (src_val != .view) return false;
            _ = reduction_pass.categoricalLanes(self, operand) catch return false;
            return true;
        },
        .require_positive_total => {
            const operand = op.getOperand(0) orelse return false;
            const src_val = self.inlining.work.operand(frame.environment, op, 0) catch return false;
            if (src_val != .view) return false;
            const key = signature.keyOf(operand) catch return false;
            const tensor = (signature.tensorOf(self.scratch(), key) catch return false) orelse return false;
            if (tensor.shape.entries() == 0) return false;
            return true;
        },
        .dot_general => {
            const res = op.getResult(0) orelse return false;
            const res_key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(res_key, .arrow) or signature.holdsHead(res_key, .data)) return false;
            const tensor = (signature.tensorOf(self.scratch(), res_key) catch return false) orelse return false;
            if (tensor.shape.entries() == 0) return false;
            if ((self.widthOf(res_key) catch return false) == 0) return false;
            return true;
        },
        .scatter_add => {
            const res = op.getResult(0) orelse return false;
            const res_key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(res_key, .arrow) or signature.holdsHead(res_key, .data)) return false;
            const base_tensor = (signature.tensorOf(self.scratch(), res_key) catch return false) orelse return false;
            if (base_tensor.shape.entries() == 0) return false;
            const upd_op = op.getOperand(2) orelse return false;
            const upd_key = signature.keyOf(upd_op) catch return false;
            const upd_tensor = (signature.tensorOf(self.scratch(), upd_key) catch return false) orelse return false;
            if (upd_tensor.shape.entries() == 0) return false;
            return true;
        },
        .state_loop => {
            if (frame.live == null) return false;
            const bound = loopBound(op) catch return false;
            if (bound == unbounded_attempts or bound <= 0) return false;
            const res = op.getResult(0) orelse return false;
            const res_key = signature.keyOf(res) catch return false;
            if (signature.holdsHead(res_key, .arrow) or signature.holdsHead(res_key, .data)) return false;
            const state_op = op.getOperand(0) orelse return false;
            const state_key = signature.keyOf(state_op) catch return false;
            if (signature.holdsHead(state_key, .arrow) or signature.holdsHead(state_key, .data)) return false;
            if (!signature.holdsHead(state_key, .tensor) and !signature.holdsHead(res_key, .tensor)) return false;
            if ((self.widthOf(res_key) catch return false) == 0) return false;
            return true;
        },
        else => return false,
    }
}

fn emitFlattenList(
    self: *Conversion,
    frame: *Frame,
    handle: *ir.Value,
    info: FlatListInfo,
    active: ?*ir.Value,
) Error!struct { flat_buffer: *ir.Value, flat_offset: *ir.Value, flat_tensor_ty: ir.Type, length: *ir.Value } {
    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const hybrid = self.hybrid.?;
    if (hybrid.lookupFlatList(target, handle, info.elem_key, info.max_len)) |cached| {
        return .{
            .flat_buffer = cached.flat_buffer,
            .flat_offset = cached.flat_offset,
            .flat_tensor_ty = cached.flat_tensor_ty,
            .length = cached.length,
        };
    }
    const arena = self.data.arena orelse return Error.DataPolicyMissing;
    const flat_words = @max(info.max_len * info.field_lanes, 1);
    const flat_view = try self.allocateLanes(target, flat_words);
    const used = try self.words().load(target, arena.base);
    const active_flag = active orelse try self.emptyLane(target, .boolean, true);
    const zero = try self.naturalConstant(target, 0);
    const bool_ty = try nativeType(ctx, .boolean);

    const loop = ScfDialect.WhileOp.create(
        ctx,
        loc,
        &.{ handle, zero, active_flag },
        &.{ self.ir.natural, self.ir.natural, bool_ty },
    ) catch return Error.OutOfMemory;
    target.addOperation(loop.op) catch return Error.OutOfMemory;

    const before = loop.getBeforeBlock();
    const b_cur = before.arguments.items[0];
    const b_ok = before.arguments.items[2];
    const b_in_bounds = try self.compareLanes(before, .ult, b_cur, used);
    const b_check = try self.both(before, b_ok, b_in_bounds);
    const b_if = ScfDialect.IfOp.create(ctx, loc, b_check, &.{bool_ty}) catch return Error.OutOfMemory;
    before.addOperation(b_if.op) catch return Error.OutOfMemory;
    const b_then = b_if.getThenBlock();
    const b_node = try arena.node(b_then, b_cur);
    const b_tag = try arena.tag(b_then, b_node);
    const b_is_cons = try self.compareLanes(b_then, .eq, b_tag, try self.naturalConstant(b_then, info.cons_tag));
    try endLoop(ctx, b_then, &.{b_is_cons});
    const b_else = b_if.getElseBlock() orelse return Error.MalformedModule;
    try endLoop(ctx, b_else, &.{try self.emptyLane(b_else, .boolean, false)});
    before.addOperation((ScfDialect.ConditionOp.create(ctx, loc, b_if.getResult(0).?, before.arguments.items) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;

    const after = loop.getAfterBlock();
    const a_cur = after.arguments.items[0];
    const a_cnt = after.arguments.items[1];
    const a_end = try self.place(after, (ArithDialect.AddOp.create(ctx, loc, a_cur, try self.naturalConstant(after, info.width)) catch return Error.OutOfMemory).op);
    const a_fits_arena = try self.compareLanes(after, .ule, a_end, used);
    const a_fits_cap = try self.compareLanes(after, .ult, a_cnt, try self.naturalConstant(after, info.max_len));
    const a_can = try self.both(after, a_fits_arena, a_fits_cap);
    const a_if = ScfDialect.IfOp.create(ctx, loc, a_can, &.{ self.ir.natural, self.ir.natural, bool_ty }) catch return Error.OutOfMemory;
    after.addOperation(a_if.op) catch return Error.OutOfMemory;
    const a_then = a_if.getThenBlock();
    const a_node = try arena.node(a_then, a_cur);
    if (info.field_lanes > 0) {
        const dst_off_nat = try self.place(a_then, (ArithDialect.MulOp.create(ctx, loc, a_cnt, try self.naturalConstant(a_then, info.field_lanes)) catch return Error.OutOfMemory).op);
        const dst_off_idx = try self.place(a_then, (ArithDialect.CastOp.create(ctx, loc, dst_off_nat, self.ir.index) catch return Error.OutOfMemory).op);
        const dst_base = try self.indexSum(a_then, flat_view.offset, dst_off_idx);
        for (0..try signature.hostSize(info.field_lanes)) |lane| {
            const w = try self.loadWord(a_then, a_node.buffer, try self.shifted(a_then, a_node.offset, 1 + lane));
            try self.storeWord(a_then, w, flat_view.buffer, try self.shifted(a_then, dst_base, lane));
        }
    }
    const next_cur = try self.loadWord(a_then, a_node.buffer, try self.shifted(a_then, a_node.offset, info.child_offset));
    const next_cnt = try self.place(a_then, (ArithDialect.AddOp.create(ctx, loc, a_cnt, try self.naturalConstant(a_then, 1)) catch return Error.OutOfMemory).op);
    try endLoop(ctx, a_then, &.{ next_cur, next_cnt, try self.emptyLane(a_then, .boolean, true) });
    const a_else = a_if.getElseBlock() orelse return Error.MalformedModule;
    try endLoop(ctx, a_else, &.{ a_cur, a_cnt, try self.emptyLane(a_else, .boolean, false) });
    try endLoop(ctx, after, &.{ a_if.getResult(0).?, a_if.getResult(1).?, a_if.getResult(2).? });

    const final_cur = loop.op.getResult(0).?;
    const final_cnt = loop.op.getResult(1).?;
    const final_ok = loop.op.getResult(2).?;
    if (frame.live) |live| {
        const need_check = try self.both(target, active_flag, final_ok);
        const nil_if = ScfDialect.IfOp.create(ctx, loc, need_check, &.{bool_ty}) catch return Error.OutOfMemory;
        target.addOperation(nil_if.op) catch return Error.OutOfMemory;
        const n_then = nil_if.getThenBlock();
        const in_b = try self.compareLanes(n_then, .ult, final_cur, used);
        const tag_if = ScfDialect.IfOp.create(ctx, loc, in_b, &.{bool_ty}) catch return Error.OutOfMemory;
        n_then.addOperation(tag_if.op) catch return Error.OutOfMemory;
        const t_then = tag_if.getThenBlock();
        const t_node = try arena.node(t_then, final_cur);
        const t_tag = try arena.tag(t_then, t_node);
        const is_nil = try self.compareLanes(t_then, .eq, t_tag, try self.naturalConstant(t_then, info.nil_tag));
        try endLoop(ctx, t_then, &.{is_nil});
        const t_else = tag_if.getElseBlock() orelse return Error.MalformedModule;
        try endLoop(ctx, t_else, &.{try self.emptyLane(t_else, .boolean, false)});
        try endLoop(ctx, n_then, &.{tag_if.getResult(0).?});
        const n_else = nil_if.getElseBlock() orelse return Error.MalformedModule;
        const inactive = try self.place(n_else, (ArithDialect.NotOp.create(ctx, loc, active_flag) catch return Error.OutOfMemory).op);
        try endLoop(ctx, n_else, &.{inactive});
        frame.live = try self.both(target, live, nil_if.getResult(0).?);
    }

    const flat_extent = std.math.cast(i64, flat_words) orelse return Error.ShapeOverflow;
    const flat_tensor_ty = accy.choir.accyTensorType(ctx, .u64, &.{flat_extent}) catch return Error.OutOfMemory;
    const after_op: *ir.Operation = if (target.operations.tail) |t| @ptrCast(@alignCast(t)) else loop.op;
    const elem_key_owned = hybrid.allocator.dupe(u8, info.elem_key) catch return Error.OutOfMemory;
    try hybrid.recordFlatList(.{
        .block = target,
        .handle = handle,
        .elem_key = elem_key_owned,
        .flat_buffer = flat_view.buffer,
        .flat_offset = flat_view.offset,
        .flat_tensor_ty = flat_tensor_ty,
        .length = final_cnt,
        .max_len = info.max_len,
        .field_lanes = info.field_lanes,
        .after_op = after_op,
    });
    return .{
        .flat_buffer = flat_view.buffer,
        .flat_offset = flat_view.offset,
        .flat_tensor_ty = flat_tensor_ty,
        .length = final_cnt,
    };
}

fn isZeroConstantI1(val: *ir.Value) bool {
    const def_raw = val.getDefiningOp() orelse return false;
    const def_op: *ir.Operation = @ptrCast(@alignCast(def_raw));
    if (!std.mem.eql(u8, def_op.name.name, AccyDialect.ConstantOp.operation_name)) return false;
    const slice = (AccyDialect.ConstantOp{ .op = def_op }).getPayload() orelse return false;
    return slice.len == 1 and slice[0] == 0;
}

fn bindSubCaptures(
    sub: *Conversion,
    sub_entry: *ir.Block,
    captures: []const CaptureEntry,
    scalar_param: ?*ir.Value,
    param_values: []const *ir.Value,
    host_env: Environment,
    sub_env: *Environment,
) Error!void {
    for (captures) |cap| {
        if (cap.env != host_env) continue;
        try bindOneCapture(sub, sub_entry, captures, cap, scalar_param, param_values, sub_env);
    }
}

fn bindOneCapture(
    sub: *Conversion,
    sub_entry: *ir.Block,
    captures: []const CaptureEntry,
    cap: CaptureEntry,
    scalar_param: ?*ir.Value,
    param_values: []const *ir.Value,
    sub_env: *Environment,
) Error!void {
    if (sub.inlining.work.lookup(sub_env.*, cap.source)) |_| {
        return;
    } else |_| {}
    switch (cap.kind) {
        .scalar => {
            if (cap.scalar_word_count == 0) {
                try sub.inlining.work.bind(sub_env, cap.source, try Value.fromLanes(&.{}));
                return;
            }
            const pkt = scalar_param orelse return Error.MalformedModule;
            const base = try sub.naturalConstant(sub_entry, cap.scalar_word_offset);
            const val = try emit_lanes.readInternalWords(sub, sub_entry, pkt, base, cap.key);
            try sub.inlining.work.bind(sub_env, cap.source, val);
        },
        .view => {
            const width = try sub.widthOf(cap.key);
            if (width == 0) {
                try sub.inlining.work.bind(sub_env, cap.source, try sub.zeroOf(sub_entry, cap.key));
                return;
            }
            const p_idx = cap.param_index orelse return Error.MalformedModule;
            const base = try sub.naturalConstant(sub_entry, 0);
            const val = try emit_lanes.readInternalWords(sub, sub_entry, param_values[p_idx], base, cap.key);
            try sub.inlining.work.bind(sub_env, cap.source, val);
        },
        .flat_list => {
            const info = cap.flat_info orelse return Error.MalformedModule;
            const p_idx = cap.param_index orelse return Error.MalformedModule;
            const pkt = scalar_param orelse return Error.MalformedModule;
            const len_val = try sub.place(sub_entry, (LaneDialect.ReadOp.create(
                sub.ir.ctx,
                .unknown,
                pkt,
                &.{try sub.naturalConstant(sub_entry, cap.length_word_offset)},
                sub.ir.natural,
            ) catch return Error.OutOfMemory).op);
            try sub.inlining.work.bind(sub_env, cap.source, .{ .flat_list = .{
                .elements = param_values[p_idx],
                .length = len_val,
                .max_len = info.max_len,
                .field_lanes = info.field_lanes,
                .elem_key = info.elem_key,
            } });
        },
        .closure => {
            const cl = cap.value.closure;
            var cl_env: Environment = null;
            try bindSubCaptures(sub, sub_entry, captures, scalar_param, param_values, cl.environment, &cl_env);
            try sub.inlining.work.bind(sub_env, cap.source, .{ .closure = .{ .body = cl.body, .environment = cl_env } });
        },
        .table => {
            const tbl = cap.value.table;
            var tbl_env: Environment = null;
            try bindSubCaptures(sub, sub_entry, captures, scalar_param, param_values, tbl.environment, &tbl_env);
            try sub.inlining.work.bind(sub_env, cap.source, .{ .table = .{ .body = tbl.body, .environment = tbl_env } });
        },
        .pair => {
            const def = cap.value.pair;
            var pair_env: Environment = null;
            try bindSubCaptures(sub, sub_entry, captures, scalar_param, param_values, def.environment, &pair_env);
            try sub.inlining.work.bind(sub_env, cap.source, .{ .pair = .{ .op = def.op, .environment = pair_env } });
        },
        .injected => {
            const def = cap.value.injected;
            var inj_env: Environment = null;
            try bindSubCaptures(sub, sub_entry, captures, scalar_param, param_values, def.environment, &inj_env);
            try sub.inlining.work.bind(sub_env, cap.source, .{ .injected = .{ .op = def.op, .environment = inj_env } });
        },
        .list => {
            const sub_head = try rebuildWrittenList(sub, sub_entry, cap.value.list.head, scalar_param, cap.scalar_word_offset, cap.key);
            try sub.inlining.work.bind(sub_env, cap.source, .{ .list = .{ .head = sub_head, .positions = cap.value.list.positions } });
        },
        .split => {
            try sub.inlining.work.bind(sub_env, cap.source, .split);
        },
    }
}

fn rebuildWrittenList(
    sub: *Conversion,
    sub_entry: *ir.Block,
    head: ?*const Cell,
    scalar_param: ?*ir.Value,
    word_offset: u64,
    list_key: []const u8,
) Error!?*const Cell {
    const cell = head orelse return null;
    const decl = try declarationOf(sub.scratch(), list_key, sub.status.weights);
    var elem_key: []const u8 = "unit";
    for (decl.slice()) |ctor| {
        if (ctor.child_count == 1) {
            elem_key = ctor.field;
            break;
        }
    }
    const elem_words = try sub.widthOf(elem_key);
    const rest = try rebuildWrittenList(sub, sub_entry, cell.rest, scalar_param, word_offset + elem_words, list_key);
    const elem_val = if (elem_words == 0)
        try Value.fromLanes(&.{})
    else blk: {
        const pkt = scalar_param orelse return Error.MalformedModule;
        break :blk try emit_lanes.readInternalWords(sub, sub_entry, pkt, try sub.naturalConstant(sub_entry, word_offset), elem_key);
    };
    const made = sub.scratch().create(Cell) catch return Error.OutOfMemory;
    made.* = .{ .element = elem_val, .rest = rest, .length = cell.length };
    return made;
}

fn packWrittenListWords(
    self: *Conversion,
    target: *ir.Block,
    head: ?*const Cell,
    list_key: []const u8,
    words_out: *std.ArrayListUnmanaged(*ir.Value),
    alloc: std.mem.Allocator,
) Error!void {
    const cell = head orelse return;
    const decl = try declarationOf(self.scratch(), list_key, self.status.weights);
    var elem_key: []const u8 = "unit";
    for (decl.slice()) |ctor| {
        if (ctor.child_count == 1) {
            elem_key = ctor.field;
            break;
        }
    }
    const flat = try internal_layout.flatOf(self.scratch(), elem_key, self.status.weights);
    var storage: [max_components]*ir.Value = undefined;
    const lanes = try cell.element.flatten(&storage);
    if (lanes.len != flat.len) return Error.MalformedModule;
    for (lanes, flat.slice()) |lane, kind| {
        const w = try self.wordOf(target, lane, kind);
        words_out.append(alloc, w) catch return Error.OutOfMemory;
    }
    try packWrittenListWords(self, target, cell.rest, list_key, words_out, alloc);
}

fn writtenListWordCount(self: *Conversion, list: conv_types.WrittenList, list_key: []const u8) Error!u64 {
    if (list.head == null) return 0;
    const decl = try declarationOf(self.scratch(), list_key, self.status.weights);
    var elem_key: []const u8 = "unit";
    for (decl.slice()) |ctor| {
        if (ctor.child_count == 1) {
            elem_key = ctor.field;
            break;
        }
    }
    const elem_words = try self.widthOf(elem_key);
    return signature.product(elem_words, list.storedLength());
}

pub fn tryOffload(
    self: *Conversion,
    frame: *Frame,
    op: *ir.Operation,
    mnemonic: weight_owner.Mnemonic,
    comptime stepFn: fn (*Conversion) Error!void,
) Error!bool {
    const hybrid = self.hybrid orelse return false;
    if (self.lanes.arena_allocator != null) return false;
    if (!try isOffloadCandidate(self, frame, op, mnemonic)) return false;

    var arena_state = std.heap.ArenaAllocator.init(hybrid.allocator);
    defer arena_state.deinit();
    const sub_alloc = arena_state.allocator();

    var analysis = SubAnalysis{};
    if (!try analyzeOpTree(self, sub_alloc, op, op, frame.environment, op, &analysis)) return false;

    const ctx = self.ir.ctx;
    const loc = ir.Location.getUnknown();
    const target = frame.target;
    const result = op.getResult(0) orelse return Error.MalformedModule;
    const result_key = try signature.keyOf(result);

    var scalar_word_total: u64 = 0;
    for (analysis.captures.items) |*cap| {
        if (cap.kind == .flat_list) {
            cap.length_word_offset = scalar_word_total;
            scalar_word_total += 1;
        } else if (cap.kind == .scalar) {
            cap.scalar_word_offset = scalar_word_total;
            scalar_word_total += cap.scalar_word_count;
        } else if (cap.kind == .list) {
            cap.scalar_word_offset = scalar_word_total;
            scalar_word_total = try signature.total(scalar_word_total, try writtenListWordCount(self, cap.value.list, cap.key));
        }
    }

    var draw_word_offset: ?u64 = null;
    if (analysis.has_draws) {
        draw_word_offset = scalar_word_total;
        scalar_word_total += 3;
    }

    var occ_word_offset: ?u64 = null;
    if (analysis.has_draws and self.lanes.occurrence.value != null) {
        occ_word_offset = scalar_word_total;
        scalar_word_total += 1;
    }

    var lost_word_offset: ?u64 = null;
    if (analysis.has_categorical) {
        lost_word_offset = scalar_word_total;
        scalar_word_total += 1;
    }

    var param_types: std.ArrayListUnmanaged(ir.Type) = .empty;
    var scalar_param_idx: ?usize = null;
    if (scalar_word_total > 0) {
        const pkt_extent = std.math.cast(i64, scalar_word_total) orelse return Error.ShapeOverflow;
        const pkt_ty = accy.choir.accyTensorType(ctx, .u64, &.{pkt_extent}) catch return Error.OutOfMemory;
        scalar_param_idx = param_types.items.len;
        param_types.append(sub_alloc, pkt_ty) catch return Error.OutOfMemory;
    }

    for (analysis.captures.items) |*cap| {
        if (cap.kind == .view) {
            const width = try self.widthOf(cap.key);
            if (width == 0) continue;
            const extent = std.math.cast(i64, width) orelse return Error.ShapeOverflow;
            const tensor_ty = accy.choir.accyTensorType(ctx, .u64, &.{extent}) catch return Error.OutOfMemory;
            cap.param_index = param_types.items.len;
            param_types.append(sub_alloc, tensor_ty) catch return Error.OutOfMemory;
        } else if (cap.kind == .flat_list) {
            const info = cap.flat_info orelse return Error.MalformedModule;
            const flat_words = @max(info.max_len * info.field_lanes, 1);
            const flat_extent = std.math.cast(i64, flat_words) orelse return Error.ShapeOverflow;
            const flat_ty = accy.choir.accyTensorType(ctx, .u64, &.{flat_extent}) catch return Error.OutOfMemory;
            cap.param_index = param_types.items.len;
            param_types.append(sub_alloc, flat_ty) catch return Error.OutOfMemory;
        }
    }

    const is_require_pos = mnemonic == .require_positive_total;
    const out_words: u64 = if (is_require_pos) 1 else @max(try self.widthOf(result_key), 1);
    const out_extent = std.math.cast(i64, out_words) orelse return Error.ShapeOverflow;
    const out_tensor_ty = accy.choir.accyTensorType(ctx, .u64, &.{out_extent}) catch return Error.OutOfMemory;
    const status_tensor_ty = accy.choir.accyTensorType(ctx, .u64, &.{}) catch return Error.OutOfMemory;

    const temp_mod = BuiltinDialect.ModuleOp.create(ctx, loc) catch return Error.OutOfMemory;
    defer temp_mod.op.erase();
    const sub_sym = "hybrid_sub";
    const sub_fn = FuncDialect.FuncOp.create(
        ctx,
        loc,
        sub_sym,
        param_types.items,
        &.{ out_tensor_ty, status_tensor_ty },
    ) catch return Error.OutOfMemory;
    temp_mod.getBodyBlock().addOperation(sub_fn.op) catch return Error.OutOfMemory;
    const sub_entry = sub_fn.getEntryBlock();

    var sub_arms: Arms = .{};
    var sub_owners: Owners = .{};
    defer sub_arms.deinit(sub_alloc);
    defer sub_owners.deinit(sub_alloc);
    for (0..op.getNumRegions()) |idx| {
        const rblock = op.getRegion(idx).?.getEntryBlock() orelse return Error.MalformedModule;
        try inlining_mod.markArms(sub_alloc, rblock, &sub_arms, &sub_owners);
    }

    var sub_inlining: Inlining = .{};
    try sub_inlining.begin(sub_alloc);
    defer sub_inlining.end();
    sub_inlining.placement.reset(false);

    var sub_workspace: conv_types.Workspace = .{ .budget = 0 };
    var sub_emission = Emission{ .allocator = sub_alloc };
    defer sub_emission.deinit();
    var sub_literals = self.ir.literals.*;

    const sub_real = ArithDialect.getScalarType(
        ctx,
        if (hybrid.precision == .f32) .f32 else .f64,
    ) catch return Error.OutOfMemory;
    const dummy_input = if (sub_entry.arguments.items.len > 0) sub_entry.arguments.items[0] else self.ir.input;
    var sub = Conversion{
        .ir = .{
            .ctx = ctx,
            .module = temp_mod.getBodyBlock(),
            .entry = sub_entry,
            .signature = self.ir.signature,
            .input = dummy_input,
            .output = dummy_input,
            .work = dummy_input,
            .chain = dummy_input,
            .workspace = &sub_workspace,
            .real = sub_real,
            .precision = hybrid.precision,
            .natural = self.ir.natural,
            .index = self.ir.index,
            .emission = &sub_emission,
            .literals = &sub_literals,
        },
        .inlining = .{
            .work = &sub_inlining,
            .arms = &sub_arms,
            .owners = &sub_owners,
        },
        .status = .{
            .weights = self.status.weights,
        },
        .data = .{
            .data_policy = null,
        },
        .lanes = .{
            .arena_allocator = sub_alloc,
            .draw_site = self.lanes.draw_site,
            .occurrence = .{ .value = null, .extent = self.lanes.occurrence.extent },
        },
        .hybrid = null,
    };

    const scalar_param = if (scalar_param_idx) |idx| sub_entry.arguments.items[idx] else null;
    if (draw_word_offset) |off| {
        const pkt = scalar_param orelse return Error.MalformedModule;
        sub.lanes.draw_key = .{
            try sub.place(sub_entry, (LaneDialect.ReadOp.create(ctx, loc, pkt, &.{try sub.naturalConstant(sub_entry, off)}, sub.ir.natural) catch return Error.OutOfMemory).op),
            try sub.place(sub_entry, (LaneDialect.ReadOp.create(ctx, loc, pkt, &.{try sub.naturalConstant(sub_entry, off + 1)}, sub.ir.natural) catch return Error.OutOfMemory).op),
        };
        sub.lanes.draw_invocation = try sub.place(sub_entry, (LaneDialect.ReadOp.create(ctx, loc, pkt, &.{try sub.naturalConstant(sub_entry, off + 2)}, sub.ir.natural) catch return Error.OutOfMemory).op);
    }
    if (occ_word_offset) |off| {
        const pkt = scalar_param orelse return Error.MalformedModule;
        sub.lanes.occurrence.value = try sub.place(sub_entry, (LaneDialect.ReadOp.create(ctx, loc, pkt, &.{try sub.naturalConstant(sub_entry, off)}, sub.ir.natural) catch return Error.OutOfMemory).op);
    }

    const init_latched: *ir.Value = if (lost_word_offset) |off| blk: {
        const pkt = scalar_param orelse return Error.MalformedModule;
        break :blk try sub.place(sub_entry, (LaneDialect.ReadOp.create(ctx, loc, pkt, &.{try sub.naturalConstant(sub_entry, off)}, sub.ir.natural) catch return Error.OutOfMemory).op);
    } else try sub.naturalConstant(sub_entry, runningWord(.none));

    var sub_env: Environment = null;
    try bindSubCaptures(&sub, sub_entry, analysis.captures.items, scalar_param, sub_entry.arguments.items, frame.environment, &sub_env);

    sub_inlining.frames.at(0).* = .{
        .operations = .{ .current = op },
        .environment = sub_env,
        .destination = null,
        .target = sub_entry,
        .live = if (frame.live != null or analysis.has_live_ops) try sub.emptyLane(sub_entry, .boolean, true) else null,
        .latched = init_latched,
    };
    sub_inlining.depth = 1;

    try stepFn(&sub);
    while (sub_inlining.depth > 1) {
        try stepFn(&sub);
    }

    const done_frame = &sub_inlining.frames.at(0).*;
    const out_words_val: *ir.Value = if (is_require_pos)
        try sub.place(sub_entry, (LaneDialect.SplatOp.create(ctx, loc, try sub.naturalConstant(sub_entry, 0), out_tensor_ty) catch return Error.OutOfMemory).op)
    else blk: {
        const sub_result = try sub_inlining.lookup(done_frame.environment, result);
        break :blk try emit_lanes.writeInternalWords(&sub, sub_entry, result_key, sub_result);
    };

    var status_val = done_frame.latched orelse try sub.naturalConstant(sub_entry, runningWord(.none));
    if (done_frame.live) |sub_live| {
        const with_dead = try sub.place(sub_entry, (ArithDialect.OrOp.create(ctx, loc, status_val, try sub.naturalConstant(sub_entry, sub_dead_flag)) catch return Error.OutOfMemory).op);
        status_val = try sub.choose(sub_entry, sub_live, status_val, with_dead);
    }
    sub_entry.addOperation((FuncDialect.ReturnOp.create(ctx, loc, &.{ out_words_val, status_val }) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;

    const lifted = accy.choir.lane.lift(sub_alloc, ctx, temp_mod.op, sub_sym) catch |err| switch (err) {
        error.OutOfMemory => return Error.OutOfMemory,
        else => return false,
    };
    defer lifted.deinit();

    const HostTensorArg = struct {
        buffer: *ir.Value,
        offset: *ir.Value,
        tensor_ty: ir.Type,
    };
    const active = try weight_status.executionOpen(self, frame);
    var scalar_words: std.ArrayListUnmanaged(*ir.Value) = .empty;
    var host_tensor_args: std.ArrayListUnmanaged(HostTensorArg) = .empty;

    for (analysis.captures.items) |*cap| {
        if (cap.kind == .flat_list) {
            const info = cap.flat_info orelse return Error.MalformedModule;
            const handle = switch (cap.value) {
                .scalar => |v| v,
                else => return Error.MalformedModule,
            };
            const flattened = try emitFlattenList(self, frame, handle, info, active);
            cap.host_flat_buffer = flattened.flat_buffer;
            cap.host_flat_offset = flattened.flat_offset;
            cap.host_flat_tensor_ty = flattened.flat_tensor_ty;
            scalar_words.append(sub_alloc, flattened.length) catch return Error.OutOfMemory;
        } else if (cap.kind == .scalar) {
            if (cap.scalar_word_count > 0) {
                const flat = try internal_layout.flatOf(self.scratch(), cap.key, self.status.weights);
                var storage: [max_components]*ir.Value = undefined;
                const lanes = try cap.value.flatten(&storage);
                if (lanes.len != flat.len) return Error.MalformedModule;
                for (lanes, flat.slice()) |lane, kind| {
                    const w = try self.wordOf(target, lane, kind);
                    scalar_words.append(sub_alloc, w) catch return Error.OutOfMemory;
                }
            }
        } else if (cap.kind == .list) {
            try packWrittenListWords(self, target, cap.value.list.head, cap.key, &scalar_words, sub_alloc);
        }
    }

    if (analysis.has_draws) {
        scalar_words.append(sub_alloc, self.lanes.draw_key[0]) catch return Error.OutOfMemory;
        scalar_words.append(sub_alloc, self.lanes.draw_key[1]) catch return Error.OutOfMemory;
        scalar_words.append(sub_alloc, self.lanes.draw_invocation) catch return Error.OutOfMemory;
    }

    if (analysis.has_draws and self.lanes.occurrence.value != null) {
        scalar_words.append(sub_alloc, self.lanes.occurrence.value.?) catch return Error.OutOfMemory;
    }

    if (analysis.has_categorical) {
        const lost_bit = try weight_status.lostHeld(self, frame);
        const lost_word = try self.choose(
            target,
            lost_bit,
            try self.naturalConstant(target, lost_flag),
            try self.naturalConstant(target, 0),
        );
        scalar_words.append(sub_alloc, lost_word) catch return Error.OutOfMemory;
    }

    if (scalar_words.items.len != scalar_word_total) return Error.MalformedModule;
    if (scalar_words.items.len > 0) {
        const pkt_words = scalar_words.items.len;
        const pkt_view = try self.allocateLanes(target, pkt_words);
        for (scalar_words.items, 0..) |w, idx| {
            try self.storeWord(target, w, pkt_view.buffer, try self.shifted(target, pkt_view.offset, idx));
        }
        host_tensor_args.append(sub_alloc, .{
            .buffer = pkt_view.buffer,
            .offset = pkt_view.offset,
            .tensor_ty = param_types.items[scalar_param_idx.?],
        }) catch return Error.OutOfMemory;
    }

    for (analysis.captures.items) |cap| {
        if (cap.kind == .view) {
            const width = try self.widthOf(cap.key);
            if (width == 0) continue;
            const view = cap.value.view;
            host_tensor_args.append(sub_alloc, .{
                .buffer = view.buffer,
                .offset = view.offset,
                .tensor_ty = param_types.items[cap.param_index.?],
            }) catch return Error.OutOfMemory;
        } else if (cap.kind == .flat_list) {
            host_tensor_args.append(sub_alloc, .{
                .buffer = cap.host_flat_buffer orelse return Error.MalformedModule,
                .offset = cap.host_flat_offset orelse return Error.MalformedModule,
                .tensor_ty = cap.host_flat_tensor_ty orelse return Error.MalformedModule,
            }) catch return Error.OutOfMemory;
        }
    }

    const lifted_fn_op = ir.SymbolTable.lookupSymbolIn(lifted.choir_module, sub_sym) orelse return Error.MalformedModule;
    const lifted_fn = FuncDialect.FuncOp{ .op = lifted_fn_op };
    const lifted_block = lifted_fn.getEntryBlock();
    const lifted_ret: *ir.Operation = @ptrCast(@alignCast(lifted_block.getTerminator() orelse return Error.MalformedModule));

    if (lifted_block.arguments.items.len != host_tensor_args.items.len) return Error.MalformedModule;

    const lifted_out = lifted_ret.getOperand(0) orelse return Error.MalformedModule;
    const lifted_status = lifted_ret.getOperand(1) orelse return Error.MalformedModule;
    const lifted_exhausted = lifted_ret.getOperand(2) orelse return Error.MalformedModule;
    const has_exh = !isZeroConstantI1(lifted_exhausted);

    const status_tmp = try self.allocateLanes(target, 1);
    const exh_tmp: ?conv_types.View = if (has_exh) try self.allocateLanes(target, 1) else null;
    const out_bearing = !is_require_pos and (try self.layoutOf(result_key)).bearing();
    const out_view: ?conv_types.View = if (is_require_pos)
        null
    else if (out_bearing)
        try self.allocate(target, result_key)
    else
        try self.allocateLanes(target, out_words);

    var helper_param_types: std.ArrayListUnmanaged(ir.Type) = .empty;
    var helper_call_args: std.ArrayListUnmanaged(*ir.Value) = .empty;
    for (host_tensor_args.items) |arg| {
        helper_param_types.append(sub_alloc, arg.buffer.type) catch return Error.OutOfMemory;
        helper_param_types.append(sub_alloc, arg.offset.type) catch return Error.OutOfMemory;
        helper_call_args.append(sub_alloc, arg.buffer) catch return Error.OutOfMemory;
        helper_call_args.append(sub_alloc, arg.offset) catch return Error.OutOfMemory;
    }
    const status_arg_idx = helper_param_types.items.len;
    helper_param_types.append(sub_alloc, status_tmp.buffer.type) catch return Error.OutOfMemory;
    helper_param_types.append(sub_alloc, status_tmp.offset.type) catch return Error.OutOfMemory;
    helper_call_args.append(sub_alloc, status_tmp.buffer) catch return Error.OutOfMemory;
    helper_call_args.append(sub_alloc, status_tmp.offset) catch return Error.OutOfMemory;

    const exh_arg_idx: ?usize = if (exh_tmp) |ev| idx: {
        const i = helper_param_types.items.len;
        helper_param_types.append(sub_alloc, ev.buffer.type) catch return Error.OutOfMemory;
        helper_param_types.append(sub_alloc, ev.offset.type) catch return Error.OutOfMemory;
        helper_call_args.append(sub_alloc, ev.buffer) catch return Error.OutOfMemory;
        helper_call_args.append(sub_alloc, ev.offset) catch return Error.OutOfMemory;
        break :idx i;
    } else null;

    const out_arg_idx: ?usize = if (out_view) |ov| idx: {
        const i = helper_param_types.items.len;
        helper_param_types.append(sub_alloc, ov.buffer.type) catch return Error.OutOfMemory;
        helper_param_types.append(sub_alloc, ov.offset.type) catch return Error.OutOfMemory;
        helper_call_args.append(sub_alloc, ov.buffer) catch return Error.OutOfMemory;
        helper_call_args.append(sub_alloc, ov.offset) catch return Error.OutOfMemory;
        break :idx i;
    } else null;

    var helper_name_buf: [64]u8 = undefined;
    const helper_name = std.fmt.bufPrint(&helper_name_buf, "church_hybrid_offload_{d}", .{hybrid.offloaded_count}) catch return Error.OutOfMemory;
    const helper_fn = FuncDialect.FuncOp.create(ctx, loc, helper_name, helper_param_types.items, &.{}) catch return Error.OutOfMemory;
    ir.SymbolTable.setSymbolVisibility(helper_fn.op, .private) catch return Error.OutOfMemory;
    self.ir.module.addOperation(helper_fn.op) catch return Error.OutOfMemory;
    const helper_block = helper_fn.getEntryBlock();
    const helper_args = helper_block.arguments.items;

    for (host_tensor_args.items, 0..) |arg, idx| {
        const ld = MemrefDialect.LoadTensorOp.create(ctx, loc, helper_args[2 * idx], helper_args[2 * idx + 1], arg.tensor_ty) catch return Error.OutOfMemory;
        helper_block.addOperation(ld.op) catch return Error.OutOfMemory;
        lifted_block.arguments.items[idx].replaceAllUsesWith(ld.getResult());
    }

    var cur_op = lifted_block.operations.head;
    while (cur_op) |raw| {
        const move_op: *ir.Operation = @ptrCast(@alignCast(raw));
        cur_op = move_op.next_op;
        if (move_op == lifted_ret) break;
        move_op.moveToEnd(helper_block) catch return Error.OutOfMemory;
    }

    if (exh_arg_idx) |idx| {
        const exh_u64_ty = accy.choir.accyTensorType(ctx, .u64, &.{}) catch return Error.OutOfMemory;
        const zero_bytes = [_]u8{ 0, 0, 0, 0, 0, 0, 0, 0 };
        const one_bytes = [_]u8{ 1, 0, 0, 0, 0, 0, 0, 0 };
        const c0 = try self.place(helper_block, (AccyDialect.ConstantOp.create(ctx, loc, &zero_bytes, exh_u64_ty) catch return Error.OutOfMemory).op);
        const c1 = try self.place(helper_block, (AccyDialect.ConstantOp.create(ctx, loc, &one_bytes, exh_u64_ty) catch return Error.OutOfMemory).op);
        const exh_u64 = try self.place(helper_block, (AccyDialect.SelectOp.create(ctx, loc, lifted_exhausted, c1, c0) catch return Error.OutOfMemory).op);
        const exh_store = MemrefDialect.StoreTensorOp.create(ctx, loc, exh_u64, helper_args[idx], helper_args[idx + 1]) catch return Error.OutOfMemory;
        helper_block.addOperation(exh_store.op) catch return Error.OutOfMemory;
    }

    const status_store = MemrefDialect.StoreTensorOp.create(ctx, loc, lifted_status, helper_args[status_arg_idx], helper_args[status_arg_idx + 1]) catch return Error.OutOfMemory;
    helper_block.addOperation(status_store.op) catch return Error.OutOfMemory;

    if (out_arg_idx) |idx| {
        const out_store = MemrefDialect.StoreTensorOp.create(ctx, loc, lifted_out, helper_args[idx], helper_args[idx + 1]) catch return Error.OutOfMemory;
        helper_block.addOperation(out_store.op) catch return Error.OutOfMemory;
    }
    helper_block.addOperation((FuncDialect.ReturnOp.create(ctx, loc, &.{}) catch return Error.OutOfMemory).op) catch return Error.OutOfMemory;

    const call_op = FuncDialect.CallOp.create(ctx, loc, helper_name, helper_call_args.items, &.{}) catch return Error.OutOfMemory;
    target.addOperation(call_op.op) catch return Error.OutOfMemory;

    if (exh_tmp) |ev| {
        const exh_word = try self.loadWord(target, ev.buffer, ev.offset);
        const gated_exh = if (active) |mask|
            try self.choose(target, mask, exh_word, try self.naturalConstant(target, 0))
        else
            exh_word;
        if (self.ir.workspace.hybrid_exhausted) |slot_word| {
            const slot_view = try self.globalView(target, slot_word);
            const prev = try self.words().load(target, slot_view);
            const merged = try self.place(target, (ArithDialect.OrOp.create(ctx, loc, prev, gated_exh) catch return Error.OutOfMemory).op);
            try self.words().store(target, merged, slot_view);
        }
    }

    if (is_require_pos) {
        const orig_val = try self.inlining.work.operand(frame.environment, op, 0);
        try self.inlining.work.bind(&frame.environment, result, orig_val);
    } else if (out_bearing) {
        try self.inlining.work.bind(&frame.environment, result, .{ .view = out_view.? });
    } else {
        const scalar_val = try weight_status.read(self, target, out_view.?, result_key);
        try self.inlining.work.bind(&frame.environment, result, scalar_val);
    }

    const raw_status = try self.loadWord(target, status_tmp.buffer, status_tmp.offset);
    const gated_status = if (active) |mask|
        try self.choose(target, mask, raw_status, try self.naturalConstant(target, 0))
    else
        raw_status;
    if (frame.live) |live| {
        const dead_bit = try self.place(target, (ArithDialect.AndOp.create(ctx, loc, gated_status, try self.naturalConstant(target, sub_dead_flag)) catch return Error.OutOfMemory).op);
        const still_alive = try self.compareLanes(target, .eq, dead_bit, try self.naturalConstant(target, 0));
        frame.live = try self.both(target, live, still_alive);
    }
    const reason_mask = try self.place(target, (ArithDialect.ConstantOp.createInt(ctx, loc, self.ir.natural, @bitCast(~sub_dead_flag)) catch return Error.OutOfMemory).op);
    const reason_bits = try self.place(target, (ArithDialect.AndOp.create(ctx, loc, gated_status, reason_mask) catch return Error.OutOfMemory).op);
    if (frame.latched) |held| {
        frame.latched = try weight_status.firstReason(self, target, held, reason_bits);
    } else {
        try weight_status.latchWord(self, target, reason_bits);
    }

    self.lanes.draw_site = sub.lanes.draw_site;
    self.ir.literals.* = sub_literals;
    hybrid.offloaded_count += 1;
    return true;
}
