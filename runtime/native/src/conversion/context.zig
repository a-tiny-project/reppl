const std = @import("std");
const choir = @import("choir");
const accy = @import("accy");
const gpu_abi = @import("gpu_abi");
const engine = @import("../engine.zig");
const signature = @import("../signature.zig");
const internal_layout = @import("../internal_layout.zig");
const closure_owner = @import("../closure_plan.zig");
const weight_owner = @import("../weight.zig");
const data_owner = @import("../data/root.zig");
const Emission = @import("../emission.zig").Emission;

const conv_types = @import("types.zig");
const buffer_placement = @import("buffer_placement.zig");
const inlining_mod = @import("inlining.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const ScfDialect = choir.dialects.ScfDialect;
const LaneDialect = accy.choir.lane.LaneDialect;

const Error = conv_types.Error;
const Kind = conv_types.Kind;
const Mode = conv_types.Mode;
const Lane = conv_types.Lane;
const Words = conv_types.Words;
const View = conv_types.View;
const Value = conv_types.Value;
const Image = conv_types.Image;
const Workspace = conv_types.Workspace;
const Search = conv_types.Search;
const Discharge = conv_types.Discharge;
const Fused = conv_types.Fused;
const Occurrence = conv_types.Occurrence;
const Leaf = conv_types.Leaf;
const linear_notes = conv_types.linear_notes;
const max_fused = conv_types.max_fused;
const cleared_singly = conv_types.cleared_singly;
const max_partial_lanes = conv_types.max_partial_lanes;
const zeroLaneIn = conv_types.zeroLaneIn;
const nativeTypeIn = conv_types.nativeTypeIn;
const endLoop = conv_types.endLoop;

const Placed = buffer_placement.Placed;
const Inlining = inlining_mod.Inlining;
const Arms = inlining_mod.Arms;
const Owners = inlining_mod.Owners;
const OutlinedHelpers = inlining_mod.OutlinedHelpers;
const no_arms = inlining_mod.no_arms;
const owners_storage = &inlining_mod.owners_storage;

pub const IrState = struct {
    ctx: *ir.Context,
    module: *ir.Block,
    entry: *ir.Block,
    signature: signature.Signature,
    input: *ir.Value,
    output: *ir.Value,
    work: *ir.Value,
    chain: *ir.Value,
    held: ?*ir.Value = null,
    parts: [2]Value = undefined,
    workspace: *Workspace,
    argument: Value = undefined,
    real: ir.Type,
    precision: conv_types.Precision = .f64,
    natural: ir.Type,
    index: ir.Type,
    emission: ?*Emission = null,
    literals: *signature.LiteralUse,
    applied_entry: bool = false,
};

pub const InliningState = struct {
    work: *Inlining,
    arms: *const Arms = &no_arms,
    owners: *const Owners = owners_storage,
};

pub const WeightStatusState = struct {
    weights: weight_owner.Mode = .wide,
    discharge: Discharge = .none,
    relay: bool = false,
    linear_exponents: [linear_notes]*ir.Value = undefined,
    linear_written: usize = 0,
    helpers: std.EnumSet(weight_owner.Helper) = .empty,
    weight_slot: ?struct { word: u64, index: *ir.Value } = null,
    declared_lgamma: bool = false,
};

pub const DataClosureState = struct {
    outlined: ?*OutlinedHelpers = null,
    closure_plan: ?*closure_owner.Plan = null,
    closure_heap: u64 = 0,
    closure_cursor: u64 = 0,
    closure_frames: u64 = 0,
    closure_frame: ?*ir.Value = null,
    closure_result: ?struct { key: []const u8, to: View } = null,
    arena_ceiling: u64 = 0,
    data_policy: ?data_owner.Policy = null,
    arena: ?data_owner.Arena = null,
    fold_count: usize = 0,
    chain_count: usize = 0,
    compact_arena: bool = false,
    compact_scratch_word: u64 = 0,
    compact_scratch_words: u64 = 0,
    declared_compact_arena: bool = false,
};

pub const CoreEmitState = struct {
    search: Search = .binary,
    addressed_draws: bool = false,
    declared_uniform: bool = false,
    declared_word: bool = false,
    scan_defined: bool = false,
    guide_defined: bool = false,
    target_defined: bool = false,
    prefix_count: usize = 0,
    fused: [max_fused]Fused = undefined,
    fused_count: usize = 0,
};

pub const LaneState = struct {
    arena_allocator: ?std.mem.Allocator = null,
    image: ?Image = null,
    draw_key: [2]*ir.Value = undefined,
    draw_invocation: *ir.Value = undefined,
    draw_site: u32 = 0,
    occurrence: Occurrence = .{},
};

pub const Conversion = struct {
    ir: IrState,
    inlining: InliningState,
    status: WeightStatusState = .{},
    data: DataClosureState = .{},
    core: CoreEmitState = .{},
    lanes: LaneState = .{},
    hybrid: ?*@import("hybrid.zig").HybridState = null,

    pub fn absorbDeclarations(self: *Conversion, other: *const Conversion) void {
        self.status.helpers = other.status.helpers;
        self.status.declared_lgamma = other.status.declared_lgamma;
        self.data.declared_compact_arena = other.data.declared_compact_arena;
        self.core.declared_uniform = other.core.declared_uniform;
        self.core.declared_word = other.core.declared_word;
        self.core.scan_defined = other.core.scan_defined;
        self.core.guide_defined = other.core.guide_defined;
        self.core.target_defined = other.core.target_defined;
    }

    pub fn scratch(self: *const Conversion) std.mem.Allocator {
        return self.inlining.work.metadata.allocator();
    }

    pub fn place(self: *const Conversion, target: *ir.Block, op: *ir.Operation) Error!*ir.Value {
        if (self.ir.emission) |emission| return emission.place(target, op);
        return Words.place(target, op);
    }

    pub fn realDType(self: *const Conversion) gpu_abi.DType {
        return if (self.ir.precision == .f32) .f32 else .f64;
    }

    pub fn nativeType(self: *const Conversion, kind: Lane) Error!ir.Type {
        return nativeTypeIn(self.ir.ctx, kind, self.ir.precision);
    }

    pub fn emptyLane(self: *const Conversion, target: *ir.Block, kind: Lane, bit: bool) Error!*ir.Value {
        return zeroLaneIn(self.ir.emission, self.ir.ctx, target, kind, bit, self.ir.precision);
    }

    pub fn weightEmit(self: *const Conversion, target: *ir.Block) Error!weight_owner.Emit {
        var emit = try weight_owner.Emit.initWithPrecision(self.ir.ctx, target, self.ir.precision);
        emit.emission = self.ir.emission;
        return emit;
    }

    pub fn words(self: *const Conversion) Words {
        return .{ .ctx = self.ir.ctx, .natural = self.ir.natural, .index = self.ir.index, .emission = self.ir.emission };
    }

    pub fn indexConstant(self: *Conversion, target: *ir.Block, position: u64) Error!*ir.Value {
        return self.words().constant(target, self.ir.index, position);
    }

    pub fn naturalConstant(self: *Conversion, target: *ir.Block, value: u64) Error!*ir.Value {
        return self.words().constant(target, self.ir.natural, value);
    }

    pub fn orderedCompare(
        self: *Conversion,
        target: *ir.Block,
        predicate: choir.dialects.arith.CmpPredicate,
        left: *ir.Value,
        right: *ir.Value,
    ) Error!*ir.Value {
        std.debug.assert(predicate != .ne);
        const loc = ir.Location.getUnknown();
        const compared = ArithDialect.CmpOp.create(self.ir.ctx, loc, predicate, left, right) catch
            return Error.OutOfMemory;
        return self.place(target, compared.op);
    }

    pub fn realConstant(self: *Conversion, target: *ir.Block, value: f64) Error!*ir.Value {
        const constant = ArithDialect.ConstantOp.createFloat(
            self.ir.ctx,
            ir.Location.getUnknown(),
            self.ir.real,
            value,
        ) catch
            return Error.OutOfMemory;
        return self.place(target, constant.op);
    }

    pub fn exponentConstant(self: *Conversion, target: *ir.Block, value: i64) Error!*ir.Value {
        return self.place(target, (ArithDialect.ConstantOp.createInt(
            self.ir.ctx,
            ir.Location.getUnknown(),
            try self.nativeType(.exponent),
            value,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn indexSum(
        self: *Conversion,
        target: *ir.Block,
        left: *ir.Value,
        right: *ir.Value,
    ) Error!*ir.Value {
        return self.words().sum(target, left, right);
    }

    pub fn shifted(self: *Conversion, target: *ir.Block, base: *ir.Value, lanes: u64) Error!*ir.Value {
        if (lanes == 0) return base;
        return self.indexSum(target, base, try self.indexConstant(target, lanes));
    }

    pub fn scaled(self: *Conversion, target: *ir.Block, value: *ir.Value, factor: u64) Error!*ir.Value {
        if (factor == 1) return value;
        const constant = try self.indexConstant(target, factor);
        const product = ArithDialect.MulOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            value,
            constant,
        ) catch
            return Error.OutOfMemory;
        return self.place(target, product.op);
    }

    pub fn at(self: *Conversion, target: *ir.Block, view: View, lanes: u64) Error!View {
        return .{ .buffer = view.buffer, .offset = try self.shifted(target, view.offset, lanes), .lasting = view.lasting };
    }

    pub fn loadWord(
        self: *Conversion,
        target: *ir.Block,
        buffer: *ir.Value,
        index: *ir.Value,
    ) Error!*ir.Value {
        return self.words().load(target, .{ .buffer = buffer, .offset = index });
    }

    pub fn storeWord(
        self: *Conversion,
        target: *ir.Block,
        word: *ir.Value,
        buffer: *ir.Value,
        index: *ir.Value,
    ) Error!void {
        return self.words().store(target, word, .{ .buffer = buffer, .offset = index });
    }

    pub fn laneOf(self: *Conversion, target: *ir.Block, word: *ir.Value, kind: Kind) Error!*ir.Value {
        const ctx = self.ir.ctx;
        const loc = ir.Location.getUnknown();
        if (kind == .real and self.ir.precision == .f32) {
            const emit = try self.weightEmit(target);
            return emit.f64BitsToF32(word);
        }
        const op = switch (kind) {
            .natural => return word,
            .real => (ArithDialect.BitcastOp.create(ctx, loc, word, self.ir.real) catch
                return Error.OutOfMemory).op,
            .exponent => (ArithDialect.CastOp.create(
                ctx,
                loc,
                word,
                try self.nativeType(.exponent),
            ) catch return Error.OutOfMemory).op,
            .boolean => compare: {
                const zero = try self.emptyLane(target, .natural, false);
                break :compare (ArithDialect.CmpOp.create(ctx, loc, .ne, word, zero) catch
                    return Error.OutOfMemory).op;
            },
        };
        return self.place(target, op);
    }

    pub fn wordOf(self: *Conversion, target: *ir.Block, lane: *ir.Value, kind: Kind) Error!*ir.Value {
        const ctx = self.ir.ctx;
        const loc = ir.Location.getUnknown();
        if (kind == .real and self.ir.precision == .f32) {
            const emit = try self.weightEmit(target);
            return emit.f32ToF64Bits(lane);
        }
        const op = switch (kind) {
            .natural => return lane,
            .real => (ArithDialect.BitcastOp.create(ctx, loc, lane, self.ir.natural) catch
                return Error.OutOfMemory).op,
            .exponent => (ArithDialect.CastOp.create(ctx, loc, lane, self.ir.natural) catch
                return Error.OutOfMemory).op,
            .boolean => widen: {
                const one = ArithDialect.ConstantOp.createInt(ctx, loc, self.ir.natural, 1) catch
                    return Error.OutOfMemory;
                target.addOperation(one.op) catch return Error.OutOfMemory;
                const zero = try self.emptyLane(target, .natural, false);
                break :widen (ArithDialect.SelectOp.create(
                    ctx,
                    loc,
                    lane,
                    one.getResult(),
                    zero,
                ) catch
                    return Error.OutOfMemory).op;
            },
        };
        return self.place(target, op);
    }

    pub fn allocate(self: *Conversion, target: *ir.Block, key: []const u8) Error!View {
        return self.allocateLanes(target, try self.widthOf(key));
    }

    pub fn widthOf(self: *const Conversion, key: []const u8) Error!u64 {
        const layout = try internal_layout.layoutIn(self.ir.module.allocator, key, self.status.weights);
        defer layout.deinit(self.ir.module.allocator);
        return layout.lanes;
    }

    pub fn layoutOf(self: *const Conversion, key: []const u8) Error!signature.Layout {
        return internal_layout.layoutIn(self.scratch(), key, self.status.weights);
    }

    pub fn layoutIn(self: *const Conversion, key: []const u8, mode: Mode) Error!signature.Layout {
        return internal_layout.layoutIn(self.scratch(), key, mode);
    }

    pub fn weighted(self: *const Conversion, key: []const u8) Error!bool {
        const wide = try internal_layout.layoutIn(self.ir.module.allocator, key, self.status.weights);
        defer wide.deinit(self.ir.module.allocator);
        const linear = try internal_layout.layoutIn(self.ir.module.allocator, key, .linear);
        defer linear.deinit(self.ir.module.allocator);
        return wide.lanes != linear.lanes;
    }

    pub fn forUntil(self: *Conversion, target: *ir.Block, count: *ir.Value) Error!ScfDialect.ForOp {
        const loop = ScfDialect.ForOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            try self.indexConstant(target, 0),
            count,
            try self.indexConstant(target, 1),
            &.{},
            &.{},
        ) catch return Error.OutOfMemory;
        target.addOperation(loop.op) catch return Error.OutOfMemory;
        return loop;
    }

    pub fn allocateLanes(self: *Conversion, target: *ir.Block, lanes: u64) Error!View {
        return self.placedView(target, try self.reserve(lanes));
    }

    pub fn placedView(self: *Conversion, target: *ir.Block, placed: Placed) Error!View {
        const local = try self.indexConstant(target, placed.word);
        const offset = if (self.data.closure_frame) |base| try self.indexSum(target, base, local) else local;
        if (placed.slot) |slot| self.inlining.work.placement.slots[slot].base = offset;
        return .{ .buffer = self.ir.work, .offset = offset };
    }

    pub fn reserve(self: *Conversion, lanes: u64) Error!Placed {
        const request = try signature.bytesOf(lanes);
        const sum = try signature.total(self.ir.workspace.sum, request);
        const placement = &self.inlining.work.placement;
        if (lanes == 0) {
            self.ir.workspace.sum = sum;
            return .{ .word = placement.top, .slot = null };
        }
        const word = placement.take(lanes) orelse top: {
            _ = try signature.total(try signature.bytesOf(placement.top), request);
            break :top placement.grow(lanes);
        };
        self.ir.workspace.sum = sum;
        self.ir.workspace.need = try signature.bytesOf(placement.high);
        std.debug.assert(self.ir.workspace.need <= self.ir.workspace.sum);
        return .{ .word = word, .slot = try placement.record(word, lanes) };
    }

    pub fn forLoop(
        self: *Conversion,
        target: *ir.Block,
        count: u64,
        carried: []const *ir.Value,
    ) Error!ScfDialect.ForOp {
        return self.forLoopTo(target, try self.indexConstant(target, count), carried);
    }

    pub fn forLoopTo(
        self: *Conversion,
        target: *ir.Block,
        upper: *ir.Value,
        carried: []const *ir.Value,
    ) Error!ScfDialect.ForOp {
        var types: [max_partial_lanes]ir.Type = undefined;
        std.debug.assert(carried.len <= types.len);
        for (carried, types[0..carried.len]) |value, *typ| typ.* = value.type;
        const lower = try self.indexConstant(target, 0);
        const one = try self.indexConstant(target, 1);
        const loop = ScfDialect.ForOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            lower,
            upper,
            one,
            carried,
            types[0..carried.len],
        ) catch return Error.OutOfMemory;
        target.addOperation(loop.op) catch return Error.OutOfMemory;
        return loop;
    }

    pub fn copy(
        self: *Conversion,
        target: *ir.Block,
        from: View,
        to: View,
        count: u64,
        live: ?*ir.Value,
    ) Error!void {
        if (count == 0) return;
        if (live == null and from.buffer == to.buffer and from.offset == to.offset) return;
        const loop = try self.forLoop(target, count, &.{});
        const body = loop.getBodyBlock();
        const iteration = loop.getInductionVar();
        var word = try self.loadWord(
            body,
            from.buffer,
            try self.indexSum(body, from.offset, iteration),
        );
        if (live) |holds| {
            const zero = try self.emptyLane(body, .natural, false);
            const guarded = ArithDialect.SelectOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                holds,
                word,
                zero,
            ) catch
                return Error.OutOfMemory;
            word = try self.place(body, guarded.op);
        }
        try self.storeWord(body, word, to.buffer, try self.indexSum(body, to.offset, iteration));
        try endLoop(self.ir.ctx, body, &.{});
    }

    pub fn clear(self: *Conversion, target: *ir.Block, to: View, count: u64) Error!void {
        if (count <= cleared_singly) {
            const zero = try self.emptyLane(target, .natural, false);
            for (0..@intCast(count)) |word| {
                const cleared = try self.indexSum(target, to.offset, try self.indexConstant(target, word));
                try self.storeWord(target, zero, to.buffer, cleared);
            }
            return;
        }
        const loop = try self.forLoop(target, count, &.{});
        const body = loop.getBodyBlock();
        const zero = try self.emptyLane(body, .natural, false);
        try self.storeWord(
            body,
            zero,
            to.buffer,
            try self.indexSum(body, to.offset, loop.getInductionVar()),
        );
        try endLoop(self.ir.ctx, body, &.{});
    }

    pub fn viewOf(value: Value) Error!View {
        return switch (value) {
            .view => |found| found,
            else => Error.MalformedModule,
        };
    }

    pub fn compareLanes(
        self: *Conversion,
        target: *ir.Block,
        predicate: choir.dialects.arith.CmpPredicate,
        left: *ir.Value,
        right: *ir.Value,
    ) Error!*ir.Value {
        return self.place(target, (ArithDialect.CmpOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            predicate,
            left,
            right,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn globalView(self: *Conversion, target: *ir.Block, word: u64) Error!View {
        return .{ .buffer = self.ir.work, .offset = try self.indexConstant(target, word) };
    }

    pub fn handleView(self: *Conversion, target: *ir.Block, handle: *ir.Value) Error!View {
        const offset = try self.place(target, (ArithDialect.CastOp.create(self.ir.ctx, .unknown, handle, self.ir.index) catch return Error.OutOfMemory).op);
        return .{ .buffer = self.ir.work, .offset = offset };
    }

    pub fn both(
        self: *Conversion,
        target: *ir.Block,
        left: *ir.Value,
        right: *ir.Value,
    ) Error!*ir.Value {
        return self.place(target, (ArithDialect.AndOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            left,
            right,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn bothLanes(
        self: *Conversion,
        target: *ir.Block,
        left: *ir.Value,
        right: *ir.Value,
    ) Error!*ir.Value {
        return self.both(target, left, right);
    }

    pub fn eitherLane(
        self: *Conversion,
        target: *ir.Block,
        left: *ir.Value,
        right: *ir.Value,
    ) Error!*ir.Value {
        return self.place(target, (ArithDialect.OrOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            left,
            right,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn choose(
        self: *Conversion,
        target: *ir.Block,
        condition: *ir.Value,
        on_true: *ir.Value,
        on_false: *ir.Value,
    ) Error!*ir.Value {
        return self.place(target, (ArithDialect.SelectOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            condition,
            on_true,
            on_false,
        ) catch return Error.OutOfMemory).op);
    }

    pub fn leafy(self: *const Conversion, key: []const u8) bool {
        if (self.lanes.arena_allocator == null) return false;
        return signature.holdsHead(key, .tensor);
    }

    pub fn boundaryWords(self: *const Conversion, key: []const u8) Error!u64 {
        return signature.lanesOf(self.scratch(), key);
    }

    pub fn statused(self: *const Conversion) bool {
        return self.lanes.arena_allocator != null or self.ir.workspace.status != null;
    }

    pub fn openMap(
        self: *Conversion,
        target: *ir.Block,
        axes: []const u64,
        types: []const ir.Type,
    ) Error!LaneDialect.MapOp {
        const map = LaneDialect.MapOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            axes.len,
            self.ir.natural,
            types,
        ) catch return Error.OutOfMemory;
        target.addOperation(map.op) catch return Error.OutOfMemory;
        return map;
    }

    pub fn leavesOf(
        self: *Conversion,
        key: []const u8,
        prefix: []const i64,
        out: *std.ArrayList(Leaf),
    ) Error!void {
        const arena = self.lanes.arena_allocator orelse return Error.MalformedModule;

        if (!self.leafy(key)) {
            const flat = try internal_layout.flatOf(self.scratch(), key, self.status.weights);
            for (flat.slice()) |kind| {
                out.append(arena, .{ .kind = kind, .dims = prefix }) catch return Error.OutOfMemory;
            }
            return;
        }
        if (try signature.tensorOf(self.scratch(), key)) |tensor| {
            const axes = tensor.shape.axes();
            const dims = arena.alloc(i64, prefix.len + axes.len) catch return Error.OutOfMemory;
            @memcpy(dims[0..prefix.len], prefix);
            for (dims[prefix.len..], axes) |*dim, axis| dim.* = @intCast(@max(axis, 1));
            return self.leavesOf(tensor.element, dims, out);
        }
        const root = try signature.Root.of(key);
        const sum = root.is(.sum);
        if (!sum and !root.is(.product)) return Error.MalformedModule;
        const parts = root.children;
        if (sum) out.append(arena, .{ .kind = .boolean, .dims = prefix }) catch
            return Error.OutOfMemory;
        try self.leavesOf(parts[0], prefix, out);
        try self.leavesOf(parts[1], prefix, out);
    }

    pub fn leavesIn(self: *Conversion, key: []const u8, prefix: []const i64) Error![]const Leaf {
        var out: std.ArrayList(Leaf) = .empty;
        try self.leavesOf(key, prefix, &out);
        return out.items;
    }

    pub fn leafType(self: *Conversion, leaf: Leaf) Error!ir.Type {
        if (leaf.dims.len == 0) return self.nativeType(leaf.kind);
        const dtype: gpu_abi.DType = switch (leaf.kind) {
            .boolean => .i1,
            .natural => .u64,
            .real => self.realDType(),
            .exponent => .i64,
        };
        return accy.choir.accyTensorType(self.ir.ctx, dtype, leaf.dims) catch Error.OutOfMemory;
    }

    pub fn zeroLeaf(self: *Conversion, target: *ir.Block, leaf: Leaf) Error!*ir.Value {
        const zero = try self.emptyLane(target, leaf.kind, false);
        if (leaf.dims.len == 0) return zero;
        return self.place(target, (LaneDialect.SplatOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            zero,
            try self.leafType(leaf),
        ) catch return Error.OutOfMemory).op);
    }

    pub fn valueFrom(self: *Conversion, key: []const u8, lanes: []const *ir.Value) Error!Value {
        if (!self.leafy(key)) return Value.fromLanes(lanes);
        const arena = self.lanes.arena_allocator orelse return Error.MalformedModule;
        return .{ .leaves = arena.dupe(*ir.Value, lanes) catch return Error.OutOfMemory };
    }

    pub fn zeroOf(self: *Conversion, target: *ir.Block, key: []const u8) Error!Value {
        const leaves = try self.leavesIn(key, &.{});
        const lanes = try self.scratch().alloc(*ir.Value, leaves.len);
        for (leaves, lanes[0..leaves.len]) |leaf, *lane| lane.* = try self.zeroLeaf(target, leaf);
        return self.valueFrom(key, lanes[0..leaves.len]);
    }

    pub fn rowMajor(
        self: *Conversion,
        target: *ir.Block,
        coordinates: []const *ir.Value,
        axes: []const u64,
    ) Error!*ir.Value {
        var position = try self.naturalConstant(target, 0);
        for (coordinates, axes) |coordinate, extent| {
            const scaled_up = try self.place(target, (ArithDialect.MulOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                position,
                try self.naturalConstant(target, extent),
            ) catch return Error.OutOfMemory).op);
            position = try self.place(target, (ArithDialect.AddOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                scaled_up,
                coordinate,
            ) catch return Error.OutOfMemory).op);
        }
        return position;
    }

    pub fn wordAfter(
        self: *Conversion,
        target: *ir.Block,
        base: *ir.Value,
        offset: u64,
    ) Error!*ir.Value {
        if (offset == 0) return base;
        return self.place(target, (ArithDialect.AddOp.create(
            self.ir.ctx,
            ir.Location.getUnknown(),
            base,
            try self.naturalConstant(target, offset),
        ) catch return Error.OutOfMemory).op);
    }

    pub fn resultTypes(self: *Conversion, element: []const u8, axes: []const u64) Error![]const ir.Type {
        const arena = self.lanes.arena_allocator orelse return Error.MalformedModule;
        const prefix = arena.alloc(i64, axes.len) catch return Error.OutOfMemory;
        for (prefix, axes) |*dim, axis| dim.* = @intCast(axis);
        const leaves = try self.leavesIn(element, prefix);
        const types = arena.alloc(ir.Type, leaves.len) catch return Error.OutOfMemory;
        for (types, leaves) |*typ, leaf| typ.* = try self.leafType(leaf);
        return types;
    }

    pub fn readEntry(
        self: *Conversion,
        target: *ir.Block,
        held: []const *ir.Value,
        coordinates: []const *ir.Value,
        element: []const u8,
    ) Error!Value {
        const leaves = try self.leavesIn(element, &.{});
        if (leaves.len != held.len) return Error.MalformedModule;
        const lanes = try self.scratch().alloc(*ir.Value, held.len);
        for (leaves, held, lanes[0..held.len]) |leaf, table, *lane| {
            lane.* = try self.place(target, (LaneDialect.ReadOp.create(
                self.ir.ctx,
                ir.Location.getUnknown(),
                table,
                coordinates,
                try self.leafType(leaf),
            ) catch return Error.OutOfMemory).op);
        }
        return self.valueFrom(element, lanes[0..held.len]);
    }

    pub fn declareLgamma(self: *Conversion) Error!void {
        if (self.status.declared_lgamma) return;
        const declaration = FuncDialect.FuncOp.createDeclaration(
            self.ir.ctx,
            ir.Location.getUnknown(),
            engine.lgamma_symbol,
            &.{self.ir.real},
            &.{self.ir.real},
        ) catch return Error.OutOfMemory;
        self.ir.module.addOperation(declaration.op) catch return Error.OutOfMemory;
        self.status.declared_lgamma = true;
    }

    pub fn declareCompactArena(self: *Conversion) Error!void {
        if (self.data.declared_compact_arena) return;
        const declaration = FuncDialect.FuncOp.createDeclaration(
            self.ir.ctx,
            ir.Location.getUnknown(),
            engine.compact_arena_symbol,
            &.{ self.ir.work.type, self.ir.natural },
            &.{},
        ) catch return Error.OutOfMemory;
        self.ir.module.addOperation(declaration.op) catch return Error.OutOfMemory;
        self.data.declared_compact_arena = true;
    }
};
