const std = @import("std");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");
const dialect_mod = @import("dialect.zig");
const population = @import("population.zig");
const semantic = @import("semantic.zig");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const FuncDialect = choir.dialects.FuncDialect;
const ScfDialect = choir.dialects.ScfDialect;
const DType = gpu_abi.DType;
const Value = *ir.Value;
const Allocator = std.mem.Allocator;

pub const max_axes = 16;
pub const exhaustion_result_count = 1;

pub const LaneDialect = struct {
    pub const name = "lane";

    const op_templates = ir.dialects.operationTemplate.dialect(@This());

    pub const spec = ir.dialects.dialectSpec(@This(), .{});

    pub const MapOp = struct {
        op: *ir.Operation,

        const def = op_templates.explicit(@This(), .{
            .mnemonic = "map",
            .regions = 1,
            .region_names = .{"body"},
            .successors = 0,
        });
        pub const operation_spec = def.operation_spec;
        pub const operation_name = def.operation_name;
        pub const createOperation = def.createOperation;
        pub const getRegion = def.getRegion;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            rank: usize,
            coordinate: ir.Type,
            result_types: []const ir.Type,
        ) !MapOp {
            var body = ir.context.initRegion(ctx);
            defer body.deinit();
            var builder = ir.OperationBuilder.init(ctx);
            var types: [max_axes]ir.Type = undefined;
            if (rank > max_axes) return error.LaneAxesExceeded;
            @memset(types[0..rank], coordinate);
            _ = try builder.createBlockWithLoc(&body, types[0..rank], loc);
            var regions = [_]*ir.Region{&body};
            return try createOperation(ctx, loc, &.{}, result_types, &regions, &.{});
        }

        pub fn getBody(self: MapOp) *ir.Block {
            return self.getRegion("body").getEntryBlock().?;
        }
    };

    pub const WalkOp = struct {
        op: *ir.Operation,

        const def = op_templates.explicit(@This(), .{
            .mnemonic = "walk",
            .regions = 1,
            .region_names = .{"body"},
            .successors = 0,
        });
        pub const operation_spec = def.operation_spec;
        pub const operation_name = def.operation_name;
        pub const createOperation = def.createOperation;
        pub const getRegion = def.getRegion;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            position: ir.Type,
            carried: []const Value,
            rows: []const Value,
            entries: []const ir.Type,
            bound: u64,
            reverse: bool,
        ) !WalkOp {
            const admitted_bound = std.math.cast(i64, bound) orelse return Error.LaneBoundExceeded;
            if (rows.len != entries.len or carried.len + rows.len >= max_walk_values) {
                return error.MalformedLaneProgram;
            }
            var body = ir.context.initRegion(ctx);
            defer body.deinit();
            var builder = ir.OperationBuilder.init(ctx);
            var types: [max_walk_values]ir.Type = undefined;
            var operands: [max_walk_values]Value = undefined;
            var results: [max_walk_values]ir.Type = undefined;
            types[0] = position;
            for (carried, operands[0..carried.len], results[0..carried.len], 1..) |
                value,
                *operand,
                *result,
                index,
            | {
                operand.* = value;
                result.* = value.type;
                types[index] = value.type;
            }
            for (rows, entries, operands[carried.len..][0..rows.len], 0..) |
                row,
                entry,
                *operand,
                index,
            | {
                operand.* = row;
                types[1 + carried.len + index] = entry;
            }
            const arguments = 1 + carried.len + rows.len;
            _ = try builder.createBlockWithLoc(&body, types[0..arguments], loc);
            var regions = [_]*ir.Region{&body};
            const walk = try createOperation(
                ctx,
                loc,
                operands[0 .. carried.len + rows.len],
                results[0..carried.len],
                &regions,
                &.{},
            );
            errdefer walk.op.erase();
            try walk.op.setAttr(bound_attr, try ctx.getI64Attr(admitted_bound));
            if (reverse) try walk.op.setAttr(reverse_attr, try ctx.getI64Attr(1));
            return walk;
        }

        pub fn getBody(self: WalkOp) *ir.Block {
            return self.getRegion("body").getEntryBlock().?;
        }
    };

    pub const YieldOp = struct {
        op: *ir.Operation,

        const term = op_templates.explicitTerminator(@This(), .{ .mnemonic = "yield" });
        pub const operation_spec = term.operation_spec;
        pub const operation_name = term.operation_name;
        pub const createTerminator = term.createTerminator;

        pub fn create(ctx: *ir.Context, loc: ir.Location, values: []const Value) !YieldOp {
            return try createTerminator(ctx, loc, values, &.{});
        }
    };

    pub const ReadOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "read",
            .results = .{"result"},
        });
        pub const operation_name = leaf.operation_name;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            table: Value,
            coordinates: []const Value,
            result_type: ir.Type,
        ) !ReadOp {
            var operands: [max_axes + 1]Value = undefined;
            if (coordinates.len > max_axes) return error.LaneAxesExceeded;
            operands[0] = table;
            @memcpy(operands[1..][0..coordinates.len], coordinates);
            return try leaf.createLeaf(ctx, loc, operands[0 .. coordinates.len + 1], &.{result_type});
        }
    };

    pub const ReduceOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "reduce",
            .operands = 2,
            .results = .{"result"},
            .required_attrs = .{ir.dialects.attribute.string("kind")},
        });
        pub const operation_name = leaf.operation_name;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            input: Value,
            init: Value,
            kind: []const u8,
        ) !ReduceOp {
            const self = try leaf.createLeaf(ctx, loc, &.{ input, init }, &.{init.type});
            errdefer self.op.erase();
            try self.op.setAttr("kind", try ctx.getStringAttr(kind));
            return self;
        }
    };

    pub const SplatOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "splat",
            .operands = 1,
            .results = .{"result"},
        });
        pub const operation_name = leaf.operation_name;

        pub fn create(ctx: *ir.Context, loc: ir.Location, value: Value, result_type: ir.Type) !SplatOp {
            return try leaf.createLeaf(ctx, loc, &.{value}, &.{result_type});
        }
    };

    pub const CategoricalOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "categorical",
            .results = .{ "index", "zero", "failed" },
        });
        pub const operation_name = leaf.operation_name;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            rows: [4]Value,
            word: Value,
            logical: ?Value,
            natural: ir.Type,
            bit: ir.Type,
        ) !CategoricalOp {
            const operands = [_]Value{ rows[0], rows[1], rows[2], rows[3], word, logical orelse word };
            return try leaf.createLeaf(
                ctx,
                loc,
                operands[0 .. @as(usize, 5) + @intFromBool(logical != null)],
                &.{ natural, bit, bit },
            );
        }
    };

    pub const WordsOp = struct {
        op: *ir.Operation,

        pub const leaf = op_templates.explicitLeaf(@This(), .{
            .mnemonic = "words",
            .results = .{"result"},
        });
        pub const operation_name = leaf.operation_name;

        pub fn create(ctx: *ir.Context, loc: ir.Location, values: []const Value, result_type: ir.Type) !WordsOp {
            return try leaf.createLeaf(ctx, loc, values, &.{result_type});
        }
    };
};

pub fn load(ctx: *ir.Context) anyerror!void {
    try ir.dialects.loadDialectSpec(ctx, LaneDialect.spec);
}

pub const bound_attr = "lane.bound";
const reverse_attr = "lane.reverse";
const max_walk_values = 256;

pub const Error = error{
    OutOfMemory,
    LaneOperationNotLifted,
    LaneAxesExceeded,
    MalformedLaneProgram,
    LaneBoundInvalid,
    LaneBoundExceeded,
    RecursiveLaneCall,
} || anyerror;

const Index = struct {
    offset: u64 = 0,
    strides: [max_axes]u64 = @splat(0),

    fn fixed(self: Index) bool {
        for (self.strides) |stride| if (stride != 0) return false;
        return true;
    }

    fn sum(left: Index, right: Index) ?Index {
        var result: Index = .{ .offset = std.math.add(u64, left.offset, right.offset) catch return null };
        for (&result.strides, left.strides, right.strides) |*stride, one, other| {
            stride.* = std.math.add(u64, one, other) catch return null;
        }
        return result;
    }

    fn scaled(self: Index, factor: u64) ?Index {
        var result: Index = .{ .offset = std.math.mul(u64, self.offset, factor) catch return null };
        for (&result.strides, self.strides) |*stride, one| {
            stride.* = std.math.mul(u64, one, factor) catch return null;
        }
        return result;
    }

    fn greatest(self: Index, extents: []const i64) ?u64 {
        var result = self.offset;
        for (self.strides, 0..) |stride, axis| {
            if (stride == 0) continue;
            if (axis >= extents.len or extents[axis] <= 0) return null;
            const reach = std.math.mul(u64, stride, @intCast(extents[axis] - 1)) catch return null;
            result = std.math.add(u64, result, reach) catch return null;
        }
        return result;
    }
};

const Held = struct {
    value: Value,
    axes: u16 = 0,
    index: ?Index = null,
    truth: ?bool = null,
};

const Lift = struct {
    allocator: Allocator,
    arena: Allocator,
    builder: *semantic.Builder,
    function: *semantic.FunctionBuilder,
    module: *ir.Operation,
    held: std.AutoHashMapUnmanaged(*const ir.Value, Held) = .empty,
    extents: [max_axes]i64 = undefined,
    depth: u8 = 0,
    active: ?Held = null,
    exhausted: Value = undefined,
    calls: std.AutoHashMapUnmanaged(*const ir.Operation, void) = .empty,
    skipped: std.AutoHashMapUnmanaged(*const ir.Operation, void) = .empty,
    contracted_reduces: std.AutoHashMapUnmanaged(*const ir.Operation, void) = .empty,

    fn bind(self: *Lift, source: *const ir.Value, held: Held) Error!void {
        try self.held.put(self.allocator, source, held);
    }

    fn of(self: *Lift, source: *const ir.Value) Error!Held {
        return self.held.get(source) orelse Error.MalformedLaneProgram;
    }

    fn domainOf(self: *const Lift, axes: u16, buffer: *[max_axes]i64) []i64 {
        var count: usize = 0;
        for (self.extents[0..self.depth], 0..) |extent, axis| {
            if (axes & (@as(u16, 1) << @intCast(axis)) != 0) {
                buffer[count] = extent;
                count += 1;
            }
        }
        return buffer[0..count];
    }

    fn dtypeOf(_: *const Lift, typ: ir.Type) Error!DType {
        if (dialect_mod.tensorDType(typ)) |dtype| return dtype else |_| {}
        const kind = choir.dialects.arith.scalarKindFromType(typ) orelse
            return Error.LaneOperationNotLifted;
        return switch (kind) {
            .bool => .i1,
            .i8 => .i8,
            .i16 => .i16,
            .i32 => .i32,
            .i64 => .i64,
            .u8 => .u8,
            .u16 => .u16,
            .u32 => .u32,
            .u64 => .u64,
            .f16 => .f16,
            .bf16 => .bf16,
            .f32 => .f32,
            .f64 => .f64,
            .index => Error.LaneOperationNotLifted,
        };
    }

    fn ownShape(self: *Lift, typ: ir.Type) Error![]const i64 {
        if (dialect_mod.tensorDType(typ)) |_| {
            return (try dialect_mod.decodeTensorType(self.arena, typ)).dims;
        } else |_| return &.{};
    }

    fn lifted(self: *Lift, typ: ir.Type, axes: u16) Error!ir.Type {
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(axes, &buffer);
        const own = try self.ownShape(typ);
        const dims = try self.arena.alloc(i64, domain.len + own.len);
        @memcpy(dims[0..domain.len], domain);
        @memcpy(dims[domain.len..], own);
        return self.builder.tensor(try self.dtypeOf(typ), dims);
    }

    fn spread(self: *Lift, held: Held, typ: ir.Type, axes: u16) Error!Value {
        std.debug.assert(held.axes & ~axes == 0);
        if (held.axes == axes) return held.value;
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(axes, &buffer);
        const own = try self.ownShape(typ);
        const shape = try self.arena.alloc(i64, domain.len + own.len);
        @memcpy(shape[0..domain.len], domain);
        @memcpy(shape[domain.len..], own);
        const kept: u32 = @popCount(held.axes);
        const positions = try self.arena.alloc(i64, kept + own.len);
        var at: usize = 0;
        var position: i64 = 0;
        for (0..self.depth) |axis| {
            const bit = @as(u16, 1) << @intCast(axis);
            if (axes & bit == 0) continue;
            if (held.axes & bit != 0) {
                positions[at] = position;
                at += 1;
            }
            position += 1;
        }
        for (0..own.len) |index| positions[at + index] = @intCast(domain.len + index);
        return self.function.broadcastInDim(
            held.value,
            try self.lifted(typ, axes),
            shape,
            positions,
        );
    }

    fn constant(self: *Lift, typ: ir.Type, bytes: []const u8) Error!Held {
        const array = try self.lifted(typ, 0);
        return .{ .value = try self.function.constant(array, bytes) };
    }

    fn aligned(self: *Lift, sources: []const Value, out: []Value) Error!u16 {
        var axes: u16 = 0;
        for (sources) |source| axes |= (try self.of(source)).axes;
        for (sources, out[0..sources.len]) |source, *slot| {
            slot.* = try self.spread(try self.of(source), source.type, axes);
        }
        return axes;
    }

    fn operandsOf(op: *ir.Operation, out: []Value) Error![]Value {
        const count = op.getNumOperands();
        if (count > out.len) return Error.MalformedLaneProgram;
        for (out[0..count], 0..) |*slot, index| {
            slot.* = op.getOperand(index) orelse return Error.MalformedLaneProgram;
        }
        return out[0..count];
    }

    fn resultOf(op: *ir.Operation) Error!Value {
        return op.getResult(0) orelse Error.MalformedLaneProgram;
    }

    fn fallback(self: *Lift, typ: ir.Type, one: bool) Error!Held {
        const dtype = try self.dtypeOf(typ);
        var bytes: [8]u8 = @splat(0);
        if (one) switch (dtype) {
            .f64 => std.mem.writeInt(u64, &bytes, @bitCast(@as(f64, 1)), .little),
            .f32 => std.mem.writeInt(u32, bytes[0..4], @bitCast(@as(f32, 1)), .little),
            .f16 => std.mem.writeInt(u16, bytes[0..2], 0x3c00, .little),
            .bf16 => std.mem.writeInt(u16, bytes[0..2], 0x3f80, .little),
            else => bytes[0] = 1,
        };
        const scalar = try self.builder.tensor(dtype, &.{});
        const value = try self.function.constant(scalar, bytes[0..dtypeBytes(dtype)]);
        const shape = try self.ownShape(typ);
        return .{ .value = if (shape.len == 0) value else try self.function.broadcastInDim(value, try self.lifted(typ, 0), shape, &.{}) };
    }

    fn tryElementwiseActivation(self: *Lift, op: *ir.Operation, kind: Elementwise) Error!bool {
        const result = try resultOf(op);
        if ((self.dtypeOf(result.type) catch null) != .f32) return false;
        const matched: ?struct { input: Value, kind: semantic.ActivationKind } = switch (kind) {
            .max => blk: {
                const lhs = op.getOperand(0) orelse break :blk null;
                const rhs = op.getOperand(1) orelse break :blk null;
                if (isFloatConstantValue(rhs, 0.0)) break :blk .{ .input = lhs, .kind = .relu };
                if (isFloatConstantValue(lhs, 0.0)) break :blk .{ .input = rhs, .kind = .relu };
                break :blk null;
            },
            .div => blk: {
                const num = op.getOperand(0) orelse break :blk null;
                const den = op.getOperand(1) orelse break :blk null;
                if (matchOnePlusExpNeg(den)) |x| {
                    if (x == num) break :blk .{ .input = num, .kind = .silu };
                }
                break :blk null;
            },
            .mul => blk: {
                const lhs = op.getOperand(0) orelse break :blk null;
                const rhs = op.getOperand(1) orelse break :blk null;
                if (matchLogistic(rhs)) |x| {
                    if (x == lhs) break :blk .{ .input = lhs, .kind = .silu };
                }
                if (matchLogistic(lhs)) |x| {
                    if (x == rhs) break :blk .{ .input = rhs, .kind = .silu };
                }
                if (matchGeluMul(lhs, rhs)) |x| {
                    break :blk .{ .input = x, .kind = .gelu };
                }
                break :blk null;
            },
            else => null,
        };
        const hit = matched orelse return false;
        const held = self.held.get(hit.input) orelse return false;
        try self.bind(result, .{
            .value = try self.function.activation(held.value, hit.kind),
            .axes = held.axes,
        });
        return true;
    }

    fn elementwise(self: *Lift, op: *ir.Operation, kind: Elementwise) Error!void {
        if (try self.tryElementwiseActivation(op, kind)) return;
        var sources: [3]Value = undefined;
        const source = try operandsOf(op, &sources);
        var lanes: [3]Value = undefined;
        var held: [3]Held = undefined;
        var axes: u16 = 0;
        for (source, held[0..source.len], 0..) |operand, *kept, index| {
            kept.* = try self.of(operand);
            const guarded = switch (kind) {
                .div, .rem, .shl, .shr, .ushr, .sqrt, .log => true,
                else => false,
            };
            if (guarded) if (self.active) |active| {
                const one = (kind == .div or kind == .rem) and index == 1 or kind == .log;
                kept.* = try self.choose(active, kept.*, try self.fallback(operand.type, one), operand.type);
            };
            axes |= kept.axes;
        }
        for (source, held[0..source.len], lanes[0..source.len]) |operand, kept, *result| {
            result.* = try self.spread(kept, operand.type, axes);
        }
        const f = self.function;
        const value = switch (kind) {
            .add => try f.add(lanes[0], lanes[1]),
            .sub => try f.sub(lanes[0], lanes[1]),
            .mul => try f.mul(lanes[0], lanes[1]),
            .div => try f.div(lanes[0], lanes[1]),
            .rem => try f.rem(lanes[0], lanes[1]),
            .@"and" => try f.and_(lanes[0], lanes[1]),
            .@"or" => try f.or_(lanes[0], lanes[1]),
            .xor => try f.xor(lanes[0], lanes[1]),
            .shl => try f.shl(lanes[0], lanes[1]),
            .shr => try f.shr(lanes[0], lanes[1]),
            .ushr => try f.ushr(lanes[0], lanes[1]),
            .umulhi => try f.umulhi(lanes[0], lanes[1]),
            .max => try f.max(lanes[0], lanes[1]),
            .min => try f.min(lanes[0], lanes[1]),
            .not => try f.not(lanes[0]),
            .neg => try f.neg(lanes[0]),
            .abs => try f.abs(lanes[0]),
            .sqrt => try f.sqrt(lanes[0]),
            .exp => try f.exp(lanes[0]),
            .log => try f.log(lanes[0]),
            .tanh => try f.tanh(lanes[0]),
            .sin => try f.sin(lanes[0]),
            .cos => try f.cos(lanes[0]),
            .floor => try f.floor(lanes[0]),
        };
        var known: ?Index = null;
        var truth: ?bool = null;
        switch (kind) {
            .add => if (held[0].index) |left| if (held[1].index) |right| {
                known = left.sum(right);
            },
            .mul => if (held[0].index) |left| if (held[1].index) |right| {
                if (right.fixed()) known = left.scaled(right.offset) else if (left.fixed()) known = right.scaled(left.offset);
            },
            .@"and" => {
                if (held[0].truth == false or held[1].truth == false) truth = false;
                if (held[0].truth == true and held[1].truth == true) truth = true;
            },
            .@"or" => {
                if (held[0].truth == true or held[1].truth == true) truth = true;
                if (held[0].truth == false and held[1].truth == false) truth = false;
            },
            .not => if (held[0].truth) |one| {
                truth = !one;
            },
            else => {},
        }
        const result = try resultOf(op);
        if (known != null and (self.dtypeOf(result.type) catch null) != .u64) known = null;
        if (truth != null and (self.dtypeOf(result.type) catch null) != .i1) truth = null;
        try self.bind(result, .{ .value = value, .axes = axes, .index = known, .truth = truth });
    }

    fn decided(self: *Lift, left: Held, right: Held, direction: semantic.CompareDirection) ?bool {
        const one = left.index orelse return null;
        const other = right.index orelse return null;
        const extents = self.extents[0..self.depth];
        const one_most = one.greatest(extents) orelse return null;
        const other_most = other.greatest(extents) orelse return null;
        return switch (direction) {
            .lt => if (one_most < other.offset) true else if (one.offset >= other_most) false else null,
            .le => if (one_most <= other.offset) true else if (one.offset > other_most) false else null,
            .gt => if (one.offset > other_most) true else if (one_most <= other.offset) false else null,
            .ge => if (one.offset >= other_most) true else if (one_most < other.offset) false else null,
            else => null,
        };
    }

    fn compare(self: *Lift, op: *ir.Operation) Error!void {
        var sources: [2]Value = undefined;
        const source = try operandsOf(op, &sources);
        const predicate = (ArithDialect.CmpOp{ .op = op }).getPredicate() orelse
            return Error.MalformedLaneProgram;
        const dtype = try self.dtypeOf(source[0].type);
        const direction: semantic.CompareDirection = switch (predicate) {
            .eq => .eq,
            .ne => .ne,
            .lt => .lt,
            .le => .le,
            .gt => .gt,
            .ge => .ge,
            .slt, .sle, .sgt, .sge => signed: {
                if (!dtype.isSignedInt()) return Error.LaneOperationNotLifted;
                break :signed switch (predicate) {
                    .slt => .lt,
                    .sle => .le,
                    .sgt => .gt,
                    else => .ge,
                };
            },
            .ult, .ule, .ugt, .uge => unsigned: {
                if (dtype == .i64) return self.compareBits(op, predicate);
                if (!dtype.isUnsignedInt()) return Error.LaneOperationNotLifted;
                break :unsigned switch (predicate) {
                    .ult => .lt,
                    .ule => .le,
                    .ugt => .gt,
                    else => .ge,
                };
            },
        };
        var lanes: [2]Value = undefined;
        const axes = try self.aligned(source, &lanes);
        const result = try resultOf(op);
        try self.bind(result, .{
            .value = try self.function.compare(
                lanes[0],
                lanes[1],
                try self.lifted(result.type, axes),
                direction,
            ),
            .axes = axes,
            .truth = if (dtype == .u64) self.decided(try self.of(source[0]), try self.of(source[1]), direction) else null,
        });
    }

    fn compareBits(self: *Lift, op: *ir.Operation, predicate: anytype) Error!void {
        var sources: [2]Value = undefined;
        const source = try operandsOf(op, &sources);
        var lanes: [2]Value = undefined;
        const axes = try self.aligned(source, &lanes);
        var buffer: [max_axes]i64 = undefined;
        const bits = try self.builder.tensor(.u64, self.domainOf(axes, &buffer));
        const result = try resultOf(op);
        try self.bind(result, .{
            .value = try self.function.compare(
                try self.function.bitcast(lanes[0], bits, .u64),
                try self.function.bitcast(lanes[1], bits, .u64),
                try self.lifted(result.type, axes),
                switch (predicate) {
                    .ult => .lt,
                    .ule => .le,
                    .ugt => .gt,
                    .uge => .ge,
                    else => return Error.MalformedLaneProgram,
                },
            ),
            .axes = axes,
        });
    }

    fn choose(self: *Lift, condition: Held, on_true: Held, on_false: Held, typ: ir.Type) Error!Held {
        if (condition.truth) |known| return if (known) on_true else on_false;
        const axes = condition.axes | on_true.axes | on_false.axes;
        const own = try self.ownShape(typ);
        const predicate = if (own.len == 0)
            try self.spread(condition, try self.boolType(), axes)
        else
            try self.spreadOver(condition, axes, own);
        return .{
            .value = try self.function.select(
                predicate,
                try self.spread(on_true, typ, axes),
                try self.spread(on_false, typ, axes),
            ),
            .axes = axes,
        };
    }

    fn boolType(self: *Lift) Error!ir.Type {
        return ArithDialect.getScalarType(self.function.ctx, .bool);
    }

    fn spreadOver(self: *Lift, condition: Held, axes: u16, own: []const i64) Error!Value {
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(axes, &buffer);
        const shape = try self.arena.alloc(i64, domain.len + own.len);
        @memcpy(shape[0..domain.len], domain);
        @memcpy(shape[domain.len..], own);
        const positions = try self.arena.alloc(i64, @popCount(condition.axes));
        var at: usize = 0;
        var position: i64 = 0;
        for (0..self.depth) |axis| {
            const bit = @as(u16, 1) << @intCast(axis);
            if (axes & bit == 0) continue;
            if (condition.axes & bit != 0) {
                positions[at] = position;
                at += 1;
            }
            position += 1;
        }
        return self.function.broadcastInDim(
            condition.value,
            try self.builder.tensor(.i1, shape),
            shape,
            positions,
        );
    }

    fn both(self: *Lift, left: Held, right: Held) Error!Held {
        const typ = try self.boolType();
        const axes = left.axes | right.axes;
        return .{
            .value = try self.function.and_(
                try self.spread(left, typ, axes),
                try self.spread(right, typ, axes),
            ),
            .axes = axes,
        };
    }

    fn negated(self: *Lift, held: Held) Error!Held {
        return .{ .value = try self.function.not(held.value), .axes = held.axes };
    }

    fn within(self: *Lift, condition: Held) Error!Held {
        return if (self.active) |active| self.both(active, condition) else condition;
    }

    fn convertTo(self: *Lift, op: *ir.Operation) Error!void {
        const source = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        const result = try resultOf(op);
        var held = try self.of(source);
        const from = try self.dtypeOf(source.type);
        const to = try self.dtypeOf(result.type);
        if (from.isFloat() and !to.isFloat()) if (self.active) |active| {
            const zero = try self.fallback(source.type, false);
            held = try self.choose(active, held, zero, source.type);
        };
        try self.bind(result, .{
            .value = try self.function.convert(
                held.value,
                try self.lifted(result.type, held.axes),
                to,
            ),
            .axes = held.axes,
        });
    }

    fn bitcast(self: *Lift, op: *ir.Operation) Error!void {
        const source = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        const result = try resultOf(op);
        const held = try self.of(source);
        try self.bind(result, .{
            .value = try self.function.bitcast(
                held.value,
                try self.lifted(result.type, held.axes),
                try self.dtypeOf(result.type),
            ),
            .axes = held.axes,
        });
    }

    fn select(self: *Lift, op: *ir.Operation) Error!void {
        const result = try resultOf(op);
        if ((self.dtypeOf(result.type) catch null) == .f32) {
            if (matchReluSelect(op)) |input| {
                const held = try self.of(input);
                try self.bind(result, .{
                    .value = try self.function.activation(held.value, .relu),
                    .axes = held.axes,
                });
                return;
            }
        }
        try self.bind(result, try self.choose(
            try self.of(op.getOperand(0).?),
            try self.of(op.getOperand(1).?),
            try self.of(op.getOperand(2).?),
            result.type,
        ));
    }

    fn scalarConstant(self: *Lift, op: *ir.Operation) Error!void {
        const result = try resultOf(op);
        const constant_op = ArithDialect.ConstantOp{ .op = op };
        const dtype = try self.dtypeOf(result.type);
        var bytes: [8]u8 = undefined;
        const width: usize = dtypeBytes(dtype);
        if (dtype.isFloat()) {
            const value = constant_op.getFloatValue() orelse return Error.MalformedLaneProgram;
            switch (dtype) {
                .f64 => bytes = @bitCast(value),
                .f32 => std.mem.writeInt(u32, bytes[0..4], @bitCast(@as(f32, @floatCast(value))), .little),
                .f16 => std.mem.writeInt(u16, bytes[0..2], @bitCast(@as(f16, @floatCast(value))), .little),
                .bf16 => {
                    const bits: u32 = @bitCast(@as(f32, @floatCast(value)));
                    const rounded = bits + 0x7fff + ((bits >> 16) & 1);
                    std.mem.writeInt(u16, bytes[0..2], @truncate(rounded >> 16), .little);
                },
                else => return Error.LaneOperationNotLifted,
            }
        } else {
            const held = if (dtype == .i1)
                @intFromBool(ArithDialect.getBoolValue(op.getAttr("value") orelse
                    return Error.MalformedLaneProgram) orelse return Error.MalformedLaneProgram)
            else
                constant_op.getIntValue() orelse return Error.MalformedLaneProgram;
            bytes = @bitCast(@as(i64, held));
            var written = try self.constant(result.type, bytes[0..width]);
            if (dtype == .u64 and held >= 0) written.index = .{ .offset = @intCast(held) };
            if (dtype == .i1) written.truth = held != 0;
            return self.bind(result, written);
        }
        try self.bind(result, try self.constant(result.type, bytes[0..width]));
    }

    fn readPlaced(self: *Lift, held: Held, dtype: DType, remaining: []const i64, known: Index) Error!?Held {
        var found: ?u4 = null;
        for (known.strides, 0..) |stride, axis| {
            if (stride == 0) continue;
            if (stride != 1 or found != null or axis >= self.depth) return null;
            found = @intCast(axis);
        }
        const axis = found orelse return null;
        const bit = @as(u16, 1) << axis;
        if (bit & held.axes != 0 or self.extents[axis] <= 0) return null;
        const span: u64 = @intCast(self.extents[axis]);
        const extent: u64 = @intCast(remaining[0]);
        if (known.offset > extent or span > extent - known.offset) return null;

        const rest = remaining[1..];
        const kept: usize = @popCount(held.axes);
        const rank = kept + remaining.len;
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(held.axes, &buffer);
        const dims = try self.arena.alloc(i64, rank);
        @memcpy(dims[0..kept], domain);
        dims[kept] = @intCast(span);
        @memcpy(dims[kept + 1 ..], rest);
        var value = held.value;
        if (known.offset != 0 or span != extent) {
            const starts = try self.arena.alloc(i64, rank);
            const limits = try self.arena.dupe(i64, dims);
            const steps = try self.arena.alloc(i64, rank);
            @memset(starts, 0);
            @memset(steps, 1);
            starts[kept] = @intCast(known.offset);
            limits[kept] = @intCast(known.offset + span);
            value = try self.function.slice(value, try self.builder.tensor(dtype, dims), starts, limits, steps);
        }
        const target: usize = @popCount(held.axes & (bit - 1));
        if (target != kept) {
            const permutation = try self.arena.alloc(i64, rank);
            const moved = try self.arena.alloc(i64, rank);
            for (permutation, moved, 0..) |*from, *size, position| {
                const source = if (position < target or position > kept) position else if (position == target) kept else position - 1;
                from.* = @intCast(source);
                size.* = dims[source];
            }
            value = try self.function.transpose(value, try self.builder.tensor(dtype, moved), permutation);
        }
        return .{ .value = value, .axes = held.axes | bit };
    }

    fn read(self: *Lift, op: *ir.Operation) Error!void {
        const result = try resultOf(op);
        const table = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        var held = try self.of(table);
        var dtype_type = table.type;
        const own = try self.ownShape(table.type);
        const dtype = try self.dtypeOf(table.type);
        var remaining = own;
        for (1..op.getNumOperands()) |index| {
            const coordinate = op.getOperand(index).?;
            const natural = coordinate.type;
            const at = try self.of(coordinate);
            if (remaining.len == 0) return Error.MalformedLaneProgram;
            const rest = remaining[1..];
            if (at.index) |known| if (try self.readPlaced(held, dtype, remaining, known)) |placed| {
                held = placed;
                dtype_type = try self.builder.tensor(dtype, rest);
                remaining = rest;
                continue;
            };
            const outer = at.axes & held.axes == 0 and
                (held.axes == 0 or at.axes == 0 or @ctz(at.axes) > (15 - @clz(held.axes)));
            if (!outer and at.axes & ~held.axes != 0) {
                held = try self.readAcross(held, dtype_type, at, natural, rest);
                dtype_type = try self.builder.tensor(dtype, rest);
                remaining = rest;
                continue;
            }
            const disjoint_outer = at.axes & held.axes == 0 and
                (held.axes == 0 or at.axes == 0 or
                    @ctz(at.axes) > (15 - @clz(held.axes)));
            var indices = at.value;
            var batch: u32 = 0;
            var axes: u16 = held.axes | at.axes;
            if (!disjoint_outer) {
                const whole_table = try self.spread(held, dtype_type, axes);
                held = .{ .value = whole_table, .axes = axes };
                indices = try self.spread(at, natural, axes);
                batch = @popCount(axes);
            }
            var buffer: [max_axes]i64 = undefined;
            const domain = self.domainOf(axes, &buffer);
            const dims = try self.arena.alloc(i64, domain.len + rest.len);
            @memcpy(dims[0..domain.len], domain);
            @memcpy(dims[domain.len..], rest);
            const next = try self.builder.tensor(dtype, dims);
            held = .{
                .value = try self.function.gather(held.value, indices, next, .{
                    .axis = @popCount(held.axes),
                    .batch_dims = batch,
                }),
                .axes = axes,
            };
            axes = held.axes;
            dtype_type = try self.builder.tensor(dtype, rest);
            remaining = rest;
        }
        try self.bind(result, held);
    }

    fn readAcross(
        self: *Lift,
        table: Held,
        table_type: ir.Type,
        at: Held,
        natural: ir.Type,
        rest: []const i64,
    ) Error!Held {
        const shared = table.axes & at.axes;
        const table_only = table.axes & ~at.axes;
        const at_only = at.axes & ~table.axes;
        const table_rank: u32 = @popCount(table.axes);
        const at_rank: u32 = @popCount(at.axes);
        const shared_rank: u32 = @popCount(shared);
        const own = try self.ownShape(table_type);

        const table_order = try self.arena.alloc(i64, table_rank + own.len);
        const permuted_dims = try self.arena.alloc(i64, table_rank + own.len);
        var at_table: usize = 0;
        for ([_]u16{ shared, table_only }) |group| {
            for (0..self.depth) |axis| {
                const bit = @as(u16, 1) << @intCast(axis);
                if (group & bit == 0) continue;
                table_order[at_table] = @popCount(table.axes & (bit - 1));
                permuted_dims[at_table] = self.extents[axis];
                at_table += 1;
            }
        }
        for (own, 0..) |extent, index| {
            table_order[at_table + index] = @intCast(table_rank + index);
            permuted_dims[at_table + index] = extent;
        }

        const index_order = try self.arena.alloc(i64, at_rank);
        const index_dims = try self.arena.alloc(i64, at_rank);
        var at_index: usize = 0;
        for ([_]u16{ shared, at_only }) |group| {
            for (0..self.depth) |axis| {
                const bit = @as(u16, 1) << @intCast(axis);
                if (group & bit == 0) continue;
                index_order[at_index] = @popCount(at.axes & (bit - 1));
                index_dims[at_index] = self.extents[axis];
                at_index += 1;
            }
        }

        const dtype = try self.dtypeOf(table_type);
        const permuted_table = try self.function.transpose(
            table.value,
            try self.builder.tensor(dtype, permuted_dims),
            table_order,
        );
        const permuted_index = try self.function.transpose(
            at.value,
            try self.builder.tensor(try self.dtypeOf(natural), index_dims),
            index_order,
        );

        const axes = table.axes | at.axes;
        const axes_rank: u32 = @popCount(axes);
        const gathered_dims = try self.arena.alloc(i64, axes_rank + rest.len);
        @memcpy(gathered_dims[0..table_rank], permuted_dims[0..table_rank]);
        @memcpy(gathered_dims[table_rank..axes_rank], index_dims[shared_rank..]);
        @memcpy(gathered_dims[axes_rank..], rest);
        const gathered = try self.function.gather(
            permuted_table,
            permuted_index,
            try self.builder.tensor(dtype, gathered_dims),
            .{ .axis = table_rank, .batch_dims = shared_rank },
        );

        const position_of = try self.arena.alloc(i64, axes_rank + rest.len);
        var written: u32 = 0;
        for ([_]u16{ shared, table_only, at_only }) |group| {
            for (0..self.depth) |axis| {
                const bit = @as(u16, 1) << @intCast(axis);
                if (group & bit == 0) continue;
                position_of[@popCount(axes & (bit - 1))] = written;
                written += 1;
            }
        }
        for (0..rest.len) |index| position_of[axes_rank + index] = @intCast(axes_rank + index);
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(axes, &buffer);
        const final_dims = try self.arena.alloc(i64, axes_rank + rest.len);
        @memcpy(final_dims[0..domain.len], domain);
        @memcpy(final_dims[domain.len..], rest);
        return .{
            .value = try self.function.transpose(
                gathered,
                try self.builder.tensor(dtype, final_dims),
                position_of,
            ),
            .axes = axes,
        };
    }

    fn reduce(self: *Lift, op: *ir.Operation) Error!void {
        if (self.contracted_reduces.remove(op)) {
            const input = op.getOperand(0) orelse return Error.MalformedLaneProgram;
            const init = op.getOperand(1) orelse return Error.MalformedLaneProgram;
            const res = try resultOf(op);
            const dot_held = try self.of(input);
            const init_held = try self.of(init);
            const axes = dot_held.axes | init_held.axes;
            const lhs = try self.spread(dot_held, res.type, axes);
            const rhs = try self.spread(init_held, init.type, axes);
            try self.bind(res, .{
                .value = try self.function.add(lhs, rhs),
                .axes = axes,
            });
            return;
        }
        const input = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        const init = op.getOperand(1) orelse return Error.MalformedLaneProgram;
        const kind = op.getAttrAs(ir.Attribute.StringAttr, "kind") orelse
            return Error.MalformedLaneProgram;
        const held = try self.of(input);
        const start = try self.of(init);
        if (start.axes != 0) return Error.LaneOperationNotLifted;
        const own = try self.ownShape(input.type);
        if (own.len == 0) {
            const lane = try self.spread(start, input.type, held.axes);
            const name = kind.getValue();
            const f = self.function;
            try self.bind(try resultOf(op), .{
                .value = if (std.mem.eql(u8, name, "sum"))
                    try f.add(lane, held.value)
                else if (std.mem.eql(u8, name, "max"))
                    try f.max(lane, held.value)
                else if (std.mem.eql(u8, name, "min"))
                    try f.min(lane, held.value)
                else
                    return Error.LaneOperationNotLifted,
                .axes = held.axes,
            });
            return;
        }
        const first: i64 = @popCount(held.axes);
        const dims = try self.arena.alloc(i64, own.len);
        for (dims, 0..) |*dim, index| dim.* = first + @as(i64, @intCast(index));
        const result = try resultOf(op);
        try self.bind(result, .{
            .value = try self.function.reduce(
                held.value,
                start.value,
                try self.lifted(result.type, held.axes),
                kind.getValue(),
                dims,
            ),
            .axes = held.axes,
        });
    }

    fn splat(self: *Lift, op: *ir.Operation) Error!void {
        const source = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        const result = try resultOf(op);
        const held = try self.of(source);
        const own = try self.ownShape(result.type);
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(held.axes, &buffer);
        const shape = try self.arena.alloc(i64, domain.len + own.len);
        @memcpy(shape[0..domain.len], domain);
        @memcpy(shape[domain.len..], own);
        const positions = try self.arena.alloc(i64, domain.len);
        for (positions, 0..) |*position, index| position.* = @intCast(index);
        try self.bind(result, .{
            .value = try self.function.broadcastInDim(
                held.value,
                try self.lifted(result.type, held.axes),
                shape,
                positions,
            ),
            .axes = held.axes,
        });
    }

    fn categorical(self: *Lift, op: *ir.Operation) Error!void {
        var sources: [6]Value = undefined;
        const source = try operandsOf(op, &sources);
        if (source.len != 5 and source.len != 6) return Error.MalformedLaneProgram;
        const own = try self.ownShape(source[0].type);
        if (own.len != 1) return Error.MalformedLaneProgram;
        const natural = op.getResult(0).?.type;
        const width = try self.constant(natural, std.mem.asBytes(&@as(u64, @intCast(own[0]))));
        var row_axes: u16 = 0;
        var entries: [4]Value = undefined;
        for (source[0..4], &entries) |value, *entry| {
            const held = try self.of(value);
            row_axes |= held.axes;
            entry.* = held.value;
        }
        const masked = source.len == 6;
        const logical: Held = if (masked) try self.of(source[5]) else width;
        row_axes |= logical.axes;
        var buffer: [max_axes]i64 = undefined;
        if (row_axes == 0) {
            const word = try self.of(source[4]);
            const shared = try population.quantizeShared(self.builder, self.function, .{
                .significand = entries[0],
                .exponent = entries[1],
                .positive = entries[2],
                .failed = entries[3],
            }, logical.value, own[0]);
            const draws = self.domainOf(word.axes, &buffer);
            const index = try (SharedPrefixOf{
                .prefix = shared,
                .whole = if (masked) width else null,
            }).draw(self, word, natural, draws);
            try self.bind(op.getResult(0).?, .{ .value = index, .axes = word.axes });
            try self.bind(op.getResult(1).?, .{ .value = shared.zero });
            try self.bind(op.getResult(2).?, .{ .value = shared.failed });
            return;
        }
        var lanes: [6]Value = undefined;
        const axes = try self.aligned(source, lanes[0..source.len]);
        const batch = self.domainOf(axes, &buffer);
        const every = try self.spread(width, natural, axes);
        const live = if (masked) lanes[5] else every;
        const rows: population.Rows = .{
            .builder = self.builder,
            .function = self.function,
            .batch = batch,
            .width = own[0],
        };
        const quantized = try rows.quantize(.{ .wide = .{
            .significand = lanes[0],
            .exponent = lanes[1],
            .positive = lanes[2],
            .failed = lanes[3],
        } }, live);
        const drawn = try quantized.draw(lanes[4], live);
        const index = if (masked)
            try self.function.select(
                quantized.zero,
                try self.function.umulhi(lanes[4], every),
                drawn,
            )
        else
            drawn;
        try self.bind(op.getResult(0).?, .{ .value = index, .axes = axes });
        try self.bind(op.getResult(1).?, .{ .value = quantized.zero, .axes = axes });
        try self.bind(op.getResult(2).?, .{ .value = quantized.failed, .axes = axes });
    }

    const SharedPrefixOf = struct {
        prefix: population.SharedPrefix,
        whole: ?Held,

        fn draw(
            self: SharedPrefixOf,
            owner: *Lift,
            word: Held,
            natural: ir.Type,
            draws: []const i64,
        ) Error!Value {
            const drawn = try self.prefix.draw(owner.builder, owner.function, word.value, draws);
            const every = self.whole orelse return drawn;
            const widened = try owner.spread(every, natural, word.axes);
            const zero = if (draws.len == 0)
                self.prefix.zero
            else
                try owner.function.broadcast(
                    self.prefix.zero,
                    try owner.builder.tensor(.i1, draws),
                    draws,
                );
            return owner.function.select(
                zero,
                try owner.function.umulhi(word.value, widened),
                drawn,
            );
        }
    };

    fn words(self: *Lift, op: *ir.Operation) Error!void {
        const count = op.getNumOperands();
        const sources = try self.arena.alloc(Value, count);
        _ = try operandsOf(op, sources);
        const lanes = try self.arena.alloc(Value, count);
        const axes = try self.aligned(sources, lanes);
        const result = try resultOf(op);
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(axes, &buffer);
        for (sources, lanes) |source, *lane| {
            const own = try self.ownShape(source.type);
            var width: i64 = 1;
            for (own) |extent| width *= extent;
            const shape = try self.arena.alloc(i64, domain.len + 1);
            @memcpy(shape[0..domain.len], domain);
            shape[domain.len] = width;
            if (own.len == 1) continue;
            lane.* = try self.function.reshape(lane.*, try self.builder.tensor(.u64, shape), shape);
        }
        const value = if (count == 1)
            lanes[0]
        else
            try self.function.concatenate(
                lanes,
                try self.lifted(result.type, axes),
                @intCast(domain.len),
            );
        try self.bind(result, .{ .value = value, .axes = axes });
    }

    const ContractionOperand = struct {
        held: Held,
        axes: [max_axes]u8 = undefined,
        axis_count: usize = 0,
        mask: u32 = 0,

        fn dimOf(self: ContractionOperand, axis: u8) ?i64 {
            for (self.axes[0..self.axis_count], 0..) |a, idx| {
                if (a == axis) return @intCast(idx);
            }
            return null;
        }
    };

    fn resolveContractionAxis(
        self: *const Lift,
        value: Value,
        inner_args: []const Value,
        inner_shape: []const i64,
        expected_extent: i64,
    ) ?u8 {
        var current = value;
        var steps: usize = 0;
        while (steps < 8) : (steps += 1) {
            for (inner_args, 0..) |arg, idx| {
                if (current == arg) {
                    if (inner_shape[idx] != expected_extent) return null;
                    return @intCast(@as(usize, self.depth) + idx);
                }
            }
            if (self.held.get(current)) |held| {
                if (held.index) |known| {
                    if (known.offset != 0) return null;
                    var found: ?u8 = null;
                    for (known.strides, 0..) |stride, axis| {
                        if (stride == 0) continue;
                        if (stride != 1 or found != null or axis >= self.depth) return null;
                        found = @intCast(axis);
                    }
                    const axis = found orelse return null;
                    if (self.extents[axis] != expected_extent) return null;
                    return axis;
                }
            }
            const op = definingOp(current) orelse return null;
            if (!std.mem.eql(u8, op.name.name, ArithDialect.SelectOp.operation_name)) return null;
            const cond = op.getOperand(0) orelse return null;
            const on_true = op.getOperand(1) orelse return null;
            const on_false = op.getOperand(2) orelse return null;
            const cond_op = definingOp(cond) orelse return null;
            if (!std.mem.eql(u8, cond_op.name.name, ArithDialect.CmpOp.operation_name)) return null;
            const pred = (ArithDialect.CmpOp{ .op = cond_op }).getPredicate() orelse return null;
            const lhs = cond_op.getOperand(0) orelse return null;
            const rhs = cond_op.getOperand(1) orelse return null;
            if ((pred == .ult or pred == .lt) and lhs == on_true) {
                const limit = intConstantValue(rhs) orelse return null;
                if (limit >= expected_extent) {
                    current = lhs;
                    continue;
                }
            }
            if ((pred == .uge or pred == .ge) and lhs == on_false) {
                const limit = intConstantValue(rhs) orelse return null;
                if (limit >= expected_extent) {
                    current = lhs;
                    continue;
                }
            }
            return null;
        }
        return null;
    }

    fn parseContractionRead(
        self: *Lift,
        read_op: *ir.Operation,
        expected_dtype: DType,
        inner_args: []const Value,
        inner_shape: []const i64,
    ) Error!?ContractionOperand {
        const table = read_op.getOperand(0) orelse return null;
        const table_held = self.held.get(table) orelse return null;
        if ((self.dtypeOf(table.type) catch return null) != expected_dtype) return null;
        const own = self.ownShape(table.type) catch return null;
        if (read_op.getNumOperands() != own.len + 1) return null;
        const domain_rank: usize = @popCount(table_held.axes);
        if (domain_rank + own.len > max_axes) return null;
        var out: ContractionOperand = .{ .held = table_held };
        for (0..self.depth) |axis| {
            const bit = @as(u16, 1) << @intCast(axis);
            if (table_held.axes & bit == 0) continue;
            if (self.extents[axis] <= 0) return null;
            out.axes[out.axis_count] = @intCast(axis);
            out.axis_count += 1;
            out.mask |= @as(u32, 1) << @intCast(axis);
        }
        for (own, 0..) |extent, dim| {
            if (extent <= 0) return null;
            const coord = read_op.getOperand(1 + dim) orelse return null;
            const axis = self.resolveContractionAxis(coord, inner_args, inner_shape, extent) orelse return null;
            const bit = @as(u32, 1) << @intCast(axis);
            if (out.mask & bit != 0) return null;
            out.axes[out.axis_count] = axis;
            out.axis_count += 1;
            out.mask |= bit;
        }
        return out;
    }

    fn tryContractionMap(self: *Lift, inner_map: *ir.Operation) Error!bool {
        if (inner_map.getNumResults() != 1) return false;
        const inner_result = inner_map.getResult(0) orelse return false;
        if (!inner_result.hasOneUse()) return false;
        const use = inner_result.first_use orelse return false;
        if (use.operand_number != 0) return false;
        const reduce_op: *ir.Operation = @ptrCast(@alignCast(use.owner));
        if (reduce_op.parent_block != inner_map.parent_block) return false;
        if (!std.mem.eql(u8, reduce_op.name.name, LaneDialect.ReduceOp.operation_name)) return false;
        const kind = reduce_op.getAttrAs(ir.Attribute.StringAttr, "kind") orelse return false;
        if (!std.mem.eql(u8, kind.getValue(), "sum")) return false;
        const dtype = self.dtypeOf(inner_result.type) catch return false;
        if (dtype != .f32 and dtype != .f16) return false;
        const inner_body = (LaneDialect.MapOp{ .op = inner_map }).getBody();
        const k_rank = inner_body.arguments.items.len;
        if (k_rank == 0 or @as(usize, self.depth) + k_rank > max_axes) return false;
        const inner_shape = self.ownShape(inner_result.type) catch return false;
        if (inner_shape.len != k_rank) return false;
        for (inner_shape) |extent| {
            if (extent <= 0) return false;
        }
        var yield_op: ?*ir.Operation = null;
        var ops = inner_body.getOperations();
        while (ops.next()) |body_op| {
            if (body_op.getNumRegions() != 0) return false;
            if (std.mem.eql(u8, body_op.name.name, LaneDialect.YieldOp.operation_name)) {
                yield_op = body_op;
            }
        }
        const term = yield_op orelse return false;
        if (term.getNumOperands() != 1) return false;
        const prod = term.getOperand(0) orelse return false;
        const mul_op = definingOp(prod) orelse return false;
        if (!isMulOp(mul_op)) return false;
        const lhs_read = definingOp(mul_op.getOperand(0) orelse return false) orelse return false;
        const rhs_read = definingOp(mul_op.getOperand(1) orelse return false) orelse return false;
        if (!std.mem.eql(u8, lhs_read.name.name, LaneDialect.ReadOp.operation_name) or
            !std.mem.eql(u8, rhs_read.name.name, LaneDialect.ReadOp.operation_name)) return false;
        var lhs = (try self.parseContractionRead(lhs_read, dtype, inner_body.arguments.items, inner_shape)) orelse return false;
        var rhs = (try self.parseContractionRead(rhs_read, dtype, inner_body.arguments.items, inner_shape)) orelse return false;
        for (0..k_rank) |m| {
            const bit = @as(u32, 1) << @intCast(@as(usize, self.depth) + m);
            if (lhs.mask & bit == 0 or rhs.mask & bit == 0) return false;
        }
        var lhs_free_min: u8 = max_axes;
        var rhs_free_min: u8 = max_axes;
        for (lhs.axes[0..lhs.axis_count]) |a| {
            if (a < self.depth and (rhs.mask & (@as(u32, 1) << @intCast(a))) == 0) {
                lhs_free_min = @min(lhs_free_min, a);
            }
        }
        for (rhs.axes[0..rhs.axis_count]) |a| {
            if (a < self.depth and (lhs.mask & (@as(u32, 1) << @intCast(a))) == 0) {
                rhs_free_min = @min(rhs_free_min, a);
            }
        }
        if (rhs_free_min < lhs_free_min) {
            const tmp = lhs;
            lhs = rhs;
            rhs = tmp;
        }
        var batch_lhs_buf: [max_axes]i64 = undefined;
        var batch_rhs_buf: [max_axes]i64 = undefined;
        var batch_len: usize = 0;
        var contract_lhs_buf: [max_axes]i64 = undefined;
        var contract_rhs_buf: [max_axes]i64 = undefined;
        var contract_len: usize = 0;
        var out_axes_buf: [max_axes]u8 = undefined;
        var out_dims_buf: [max_axes]i64 = undefined;
        var out_len: usize = 0;
        for (0..self.depth) |axis_usize| {
            const axis: u8 = @intCast(axis_usize);
            const bit = @as(u32, 1) << @intCast(axis);
            if (lhs.mask & bit != 0 and rhs.mask & bit != 0) {
                if (self.extents[axis] <= 0) return false;
                batch_lhs_buf[batch_len] = lhs.dimOf(axis) orelse return false;
                batch_rhs_buf[batch_len] = rhs.dimOf(axis) orelse return false;
                batch_len += 1;
                out_axes_buf[out_len] = axis;
                out_dims_buf[out_len] = self.extents[axis];
                out_len += 1;
            }
        }
        for (0..k_rank) |m| {
            const axis: u8 = @intCast(@as(usize, self.depth) + m);
            contract_lhs_buf[contract_len] = lhs.dimOf(axis) orelse return false;
            contract_rhs_buf[contract_len] = rhs.dimOf(axis) orelse return false;
            contract_len += 1;
        }
        for (lhs.axes[0..lhs.axis_count]) |axis| {
            if (axis >= self.depth) continue;
            if (rhs.mask & (@as(u32, 1) << @intCast(axis)) != 0) continue;
            if (self.extents[axis] <= 0) return false;
            out_axes_buf[out_len] = axis;
            out_dims_buf[out_len] = self.extents[axis];
            out_len += 1;
        }
        for (rhs.axes[0..rhs.axis_count]) |axis| {
            if (axis >= self.depth) continue;
            if (lhs.mask & (@as(u32, 1) << @intCast(axis)) != 0) continue;
            if (self.extents[axis] <= 0) return false;
            out_axes_buf[out_len] = axis;
            out_dims_buf[out_len] = self.extents[axis];
            out_len += 1;
        }
        const out_dims = try self.arena.dupe(i64, out_dims_buf[0..out_len]);
        const dot_type = try self.builder.tensor(dtype, out_dims);
        var value = try self.function.dotGeneral(
            lhs.held.value,
            rhs.held.value,
            dot_type,
            try self.arena.dupe(i64, contract_lhs_buf[0..contract_len]),
            try self.arena.dupe(i64, contract_rhs_buf[0..contract_len]),
            try self.arena.dupe(i64, batch_lhs_buf[0..batch_len]),
            try self.arena.dupe(i64, batch_rhs_buf[0..batch_len]),
        );
        const out_mask: u16 = @intCast((lhs.mask | rhs.mask) & self.allAxes());
        var sorted = true;
        if (out_len > 1) {
            for (1..out_len) |idx| {
                if (out_axes_buf[idx] < out_axes_buf[idx - 1]) {
                    sorted = false;
                    break;
                }
            }
        }
        if (!sorted) {
            const perm = try self.arena.alloc(i64, out_len);
            const sorted_dims = try self.arena.alloc(i64, out_len);
            var pos: usize = 0;
            for (0..self.depth) |axis_usize| {
                const bit = @as(u16, 1) << @intCast(axis_usize);
                if (out_mask & bit == 0) continue;
                var found: usize = 0;
                for (out_axes_buf[0..out_len], 0..) |a, idx| {
                    if (a == axis_usize) {
                        found = idx;
                        break;
                    }
                }
                perm[pos] = @intCast(found);
                sorted_dims[pos] = self.extents[axis_usize];
                pos += 1;
            }
            value = try self.function.transpose(
                value,
                try self.builder.tensor(dtype, sorted_dims),
                perm,
            );
        }
        const dot_held: Held = .{ .value = value, .axes = out_mask };
        const init = reduce_op.getOperand(1) orelse return Error.MalformedLaneProgram;
        if (isFloatConstantValue(init, 0.0)) {
            try self.bind(try resultOf(reduce_op), dot_held);
            try self.skipped.put(self.allocator, reduce_op, {});
        } else {
            try self.bind(inner_result, dot_held);
            try self.contracted_reduces.put(self.allocator, reduce_op, {});
        }
        return true;
    }

    fn map(self: *Lift, op: *ir.Operation) Error!void {
        if (try self.tryContractionMap(op)) return;
        const body = (LaneDialect.MapOp{ .op = op }).getBody();
        const rank = body.arguments.items.len;
        const outer = self.depth;
        if (outer + rank > max_axes) return Error.LaneAxesExceeded;
        const first = op.getResult(0) orelse return Error.MalformedLaneProgram;
        const shape = try self.ownShape(first.type);
        if (shape.len < rank) return Error.MalformedLaneProgram;
        @memcpy(self.extents[outer..][0..rank], shape[0..rank]);
        self.depth += @intCast(rank);
        defer self.depth = outer;
        var domain_axes: u16 = 0;
        for (body.arguments.items, 0..) |argument, index| {
            const axis: u4 = @intCast(outer + index);
            domain_axes |= @as(u16, 1) << axis;
            const type_of = try self.builder.tensor(.u64, shape[index..][0..1]);
            var coordinate: Index = .{};
            coordinate.strides[axis] = 1;
            try self.bind(argument, .{
                .value = try self.function.iota(type_of, 0),
                .axes = @as(u16, 1) << axis,
                .index = coordinate,
            });
        }
        const yields = try self.run(body);
        const count = op.getNumResults();
        if (yields.len != count) return Error.MalformedLaneProgram;
        for (yields, 0..) |source, index| {
            const held = try self.of(source);
            const axes = held.axes | domain_axes;
            const result = op.getResult(index).?;
            try self.bind(result, .{
                .value = try self.spread(held, source.type, axes),
                .axes = axes & ~domain_axes,
            });
        }
    }

    fn run(self: *Lift, block: *ir.Block) Error![]const Value {
        var operations = block.getOperations();
        while (operations.next()) |op| {
            if (op.getNumRegions() == 0 and op.getNumResults() == 0) {
                const name = op.name.name;
                if (std.mem.eql(u8, name, LaneDialect.YieldOp.operation_name) or
                    std.mem.eql(u8, name, ScfDialect.YieldOp.operation_name) or
                    std.mem.eql(u8, name, FuncDialect.ReturnOp.operation_name) or
                    std.mem.eql(u8, name, ScfDialect.ConditionOp.operation_name))
                {
                    const operands = try self.arena.alloc(Value, op.getNumOperands());
                    return try operandsOf(op, operands);
                }
            }
            try self.lower(op);
        }
        return Error.MalformedLaneProgram;
    }

    fn branch(self: *Lift, op: *ir.Operation) Error!void {
        const typed = ScfDialect.IfOp{ .op = op };
        const condition = try self.of(typed.getCondition());
        const outer = self.active;
        defer self.active = outer;
        self.active = try self.within(condition);
        const on_true = try self.run(typed.getThenBlock());
        const taken = try self.arena.alloc(Held, on_true.len);
        for (on_true, taken) |source, *slot| slot.* = try self.of(source);
        var on_false: []const Value = &.{};
        self.active = outer;
        const refused = try self.negated(condition);
        self.active = try self.within(refused);
        if (typed.getElseBlock()) |block| on_false = try self.run(block);
        self.active = outer;
        if (on_false.len != on_true.len) return Error.MalformedLaneProgram;
        for (taken, on_false, 0..) |left, right, index| {
            const result = op.getResult(index) orelse return Error.MalformedLaneProgram;
            try self.bind(result, try self.choose(
                condition,
                left,
                try self.of(right),
                result.type,
            ));
        }
    }

    fn whole(self: *Lift, held: Held, typ: ir.Type) Error!Value {
        return self.spread(held, typ, self.allAxes());
    }

    fn allAxes(self: *const Lift) u16 {
        return @intCast((@as(u32, 1) << @intCast(self.depth)) - 1);
    }

    fn boundOf(op: *ir.Operation) Error!i64 {
        const attribute = op.getAttrAs(ir.Attribute.IntegerAttr, bound_attr) orelse
            return Error.MalformedLaneProgram;
        const value = attribute.getValue();
        if (value < 0) return Error.LaneBoundInvalid;
        return value;
    }

    fn anyLane(self: *Lift, value: Value) Error!Value {
        const shape = try dialect_mod.decodeTensorType(self.arena, value.type);
        if (shape.dims.len == 0) return value;
        const scalar = try self.builder.tensor(.i1, &.{});
        const axes = try self.arena.alloc(i64, shape.dims.len);
        for (axes, 0..) |*axis, index| axis.* = @intCast(index);
        return self.function.reduce(value, try self.function.constant(scalar, &.{0}), scalar, "max", axes);
    }

    fn recordExhaustion(self: *Lift, value: Value) Error!void {
        const held = try dialect_mod.decodeTensorType(self.arena, self.exhausted.type);
        const reached = if (held.dims.len == 0) try self.anyLane(value) else value;
        self.exhausted = try self.function.or_(self.exhausted, reached);
    }

    fn whileLoop(self: *Lift, op: *ir.Operation) Error!void {
        const typed = ScfDialect.WhileOp{ .op = op };
        const before = typed.getBeforeBlock();
        const after = typed.getAfterBlock();
        const count = op.getNumOperands();
        const all = self.allAxes();
        const bound = try boundOf(op);
        for (self.extents[0..self.depth]) |extent| {
            if (extent == 0) {
                for (0..op.getNumResults()) |index| try self.bind(op.getResult(index).?, try self.of(op.getOperand(index).?));
                return;
            }
        }
        for (before.arguments.items, 0..) |argument, index| {
            const source = op.getOperand(index) orelse return Error.MalformedLaneProgram;
            try self.bind(argument, try self.of(source));
        }
        const start = try self.run(before);
        if (start.len != count + 1) return Error.MalformedLaneProgram;
        const running = try self.within(try self.of(start[0]));
        if (bound == 0) {
            try self.recordExhaustion(try self.spread(running, start[0].type, all));
            for (0..op.getNumResults()) |index| try self.bind(op.getResult(index).?, try self.of(start[index + 1]));
            return;
        }
        const carried = try self.arena.alloc(Value, count + 2);
        for (carried[0..count], start[1..]) |*slot, source| {
            slot.* = try self.whole(try self.of(source), source.type);
        }
        carried[count] = try self.spread(running, start[0].type, all);
        const flag = try self.boolType();
        carried[count + 1] = try self.spread(try self.constant(flag, &.{0}), flag, all);
        const outer_exhausted = self.exhausted;
        var loop = try self.function.beginIterate(
            carried,
            dialect_mod.AccyDialect.IterateOp.Stacked.carries_only,
            bound,
        );
        const outer_function = self.function;
        const outer_active = self.active;
        defer {
            self.function = outer_function;
            self.active = outer_active;
        }
        self.function = loop.inner();
        self.exhausted = loop.carry(count + 1);
        const lane = Held{ .value = loop.carry(count), .axes = all };
        self.active = lane;
        for (after.arguments.items, 0..) |argument, index| {
            try self.bind(argument, .{ .value = loop.carry(index), .axes = all });
        }
        const next = try self.run(after);
        if (next.len != count) return Error.MalformedLaneProgram;
        const stepped = try self.arena.alloc(Held, count);
        for (next, stepped) |source, *slot| slot.* = try self.of(source);
        for (before.arguments.items, stepped) |argument, held| try self.bind(argument, held);
        const test_step = try self.run(before);
        const yields = try self.arena.alloc(Value, count + 2);
        for (yields[0..count], test_step[1..], 0..) |*slot, source, index| {
            const taken = try self.choose(
                lane,
                try self.of(source),
                .{ .value = loop.carry(index), .axes = all },
                source.type,
            );
            slot.* = try self.whole(taken, source.type);
        }
        const continuing = try self.both(lane, try self.of(test_step[0]));
        yields[count] = try self.spread(continuing, test_step[0].type, all);
        yields[count + 1] = self.exhausted;
        try loop.yield_(yields[count], yields, &.{});
        self.function = outer_function;
        self.exhausted = outer_exhausted;
        try self.recordExhaustion(loop.result(count + 1));
        try self.recordExhaustion(loop.result(count));
        for (0..op.getNumResults()) |index| {
            try self.bind(op.getResult(index).?, .{ .value = loop.result(index), .axes = all });
        }
    }

    fn walk(self: *Lift, op: *ir.Operation) Error!void {
        const body = (LaneDialect.WalkOp{ .op = op }).getBody();
        const count = op.getNumResults();
        const row_count = op.getNumOperands() - count;
        const all = self.allAxes();
        const bound = try boundOf(op);
        const reverse = op.getAttr(reverse_attr) != null;
        if (bound == 0) {
            for (0..count) |index| {
                try self.bind(op.getResult(index).?, try self.of(op.getOperand(index).?));
            }
            return;
        }
        const position_type = body.arguments.items[0].type;
        const carried = try self.arena.alloc(Value, count + 2);
        for (carried[0..count], 0..) |*slot, index| {
            const source = op.getOperand(index).?;
            slot.* = try self.whole(try self.of(source), source.type);
        }
        const zero = try self.constant(position_type, std.mem.asBytes(&@as(u64, 0)));
        carried[count] = try self.spread(zero, position_type, all);
        carried[count + 1] = self.exhausted;
        const rows = try self.arena.alloc(Value, row_count);
        const row_axes = try self.arena.alloc(u16, row_count);
        for (rows, row_axes, 0..) |*row, *axes, index| {
            const source = op.getOperand(count + index).?;
            const held = try self.of(source);
            axes.* = if (held.axes == 0) 0 else all;
            row.* = try self.stackedRow(
                if (held.axes == 0) held.value else try self.spread(held, source.type, all),
                source.type,
                axes.*,
                bound,
            );
        }
        var loop = try self.function.beginIterate(
            carried,
            .{ .xs = rows, .ys = &.{}, .reverse = reverse },
            bound,
        );
        const outer_function = self.function;
        defer self.function = outer_function;
        self.function = loop.inner();
        self.exhausted = loop.carry(count + 1);
        const counter = Held{ .value = loop.carry(count), .axes = all };
        const position = if (reverse) blk: {
            const last = try self.constant(position_type, std.mem.asBytes(&@as(u64, @intCast(bound - 1))));
            break :blk try self.function.sub(
                try self.spread(last, position_type, all),
                counter.value,
            );
        } else counter.value;
        try self.bind(body.arguments.items[0], .{ .value = position, .axes = all });
        for (0..count) |index| {
            try self.bind(body.arguments.items[1 + index], .{ .value = loop.carry(index), .axes = all });
        }
        for (0..row_count, row_axes) |index, axes| {
            try self.bind(body.arguments.items[1 + count + index], .{
                .value = loop.row(index),
                .axes = axes,
            });
        }
        const next = try self.run(body);
        if (next.len != count) return Error.MalformedLaneProgram;
        const yields = try self.arena.alloc(Value, count + 2);
        for (yields[0..count], next) |*slot, source| {
            slot.* = try self.whole(try self.of(source), source.type);
        }
        const one = try self.constant(position_type, std.mem.asBytes(&@as(u64, 1)));
        yields[count] = try self.function.add(counter.value, try self.spread(one, position_type, all));
        yields[count + 1] = self.exhausted;
        const keep_going = try self.function.constant(try self.builder.tensor(.i1, &.{}), &.{1});
        try loop.yield_(keep_going, yields, &.{});
        self.function = outer_function;
        self.exhausted = loop.result(count + 1);
        for (0..count) |index| {
            try self.bind(op.getResult(index).?, .{ .value = loop.result(index), .axes = all });
        }
    }

    fn stackedRow(self: *Lift, value: Value, typ: ir.Type, axes: u16, bound: i64) Error!Value {
        const own = try self.ownShape(typ);
        var leading: usize = 0;
        var held: i64 = 1;
        while (leading < own.len and held != bound) : (leading += 1) held *= own[leading];
        if (leading == 0 and own.len > 0) leading = 1;
        if (held != bound and own.len > 0 and leading > 0) {
            held = 1;
            for (own[0..leading]) |extent| held *= extent;
        }
        if (held != bound) return Error.MalformedLaneProgram;
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(axes, &buffer);
        const rest = own[leading..];
        const element = try self.dtypeOf(typ);
        const flat = try self.arena.alloc(i64, domain.len + 1 + rest.len);
        @memcpy(flat[0..domain.len], domain);
        flat[domain.len] = bound;
        @memcpy(flat[domain.len + 1 ..], rest);
        const shaped = if (leading == 1)
            value
        else
            try self.function.reshape(value, try self.builder.tensor(element, flat), flat);
        if (domain.len == 0) return shaped;
        const stacked = try self.arena.alloc(i64, flat.len);
        const order = try self.arena.alloc(i64, flat.len);
        stacked[0] = bound;
        order[0] = @intCast(domain.len);
        for (domain, stacked[1..][0..domain.len], order[1..][0..domain.len], 0..) |
            extent,
            *slot,
            *axis,
            index,
        | {
            slot.* = extent;
            axis.* = @intCast(index);
        }
        for (rest, stacked[domain.len + 1 ..], order[domain.len + 1 ..], domain.len + 1..) |
            extent,
            *slot,
            *axis,
            index,
        | {
            slot.* = extent;
            axis.* = @intCast(index);
        }
        return self.function.transpose(shaped, try self.builder.tensor(element, stacked), order);
    }

    fn call(self: *Lift, op: *ir.Operation) Error!void {
        const typed = FuncDialect.CallOp{ .op = op };
        const name = typed.getCallee() orelse return Error.MalformedLaneProgram;
        const found = ir.SymbolTable.lookupSymbolIn(self.module, name) orelse
            return Error.MalformedLaneProgram;
        const entry = try self.calls.getOrPut(self.allocator, found);
        if (entry.found_existing) return Error.RecursiveLaneCall;
        defer std.debug.assert(self.calls.remove(found));
        const callee = FuncDialect.FuncOp{ .op = found };
        if (!callee.hasBody()) return Error.LaneOperationNotLifted;
        const block = callee.getEntryBlock();
        for (block.arguments.items, 0..) |argument, index| {
            try self.bind(argument, try self.of(op.getOperand(index).?));
        }
        const answers = try self.run(block);
        for (answers, 0..) |source, index| {
            try self.bind(op.getResult(index).?, try self.of(source));
        }
    }

    fn activationOp(self: *Lift, op: *ir.Operation) Error!void {
        const input = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        const kind_name = (dialect_mod.AccyDialect.ActivationOp{ .op = op }).getKind() orelse
            return Error.MalformedLaneProgram;
        const kind = semantic.ActivationKind.fromName(kind_name) orelse
            return Error.MalformedLaneProgram;
        const held = try self.of(input);
        try self.bind(try resultOf(op), .{
            .value = try self.function.activation(held.value, kind),
            .axes = held.axes,
        });
    }

    fn reshapeOp(self: *Lift, op: *ir.Operation) Error!void {
        const input = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        const result = try resultOf(op);
        const held = try self.of(input);
        const own = try self.ownShape(result.type);
        var buffer: [max_axes]i64 = undefined;
        const domain = self.domainOf(held.axes, &buffer);
        const shape = try self.arena.alloc(i64, domain.len + own.len);
        @memcpy(shape[0..domain.len], domain);
        @memcpy(shape[domain.len..], own);
        try self.bind(result, .{
            .value = try self.function.reshape(
                held.value,
                try self.lifted(result.type, held.axes),
                shape,
            ),
            .axes = held.axes,
        });
    }

    fn dotGeneralOp(self: *Lift, op: *ir.Operation) Error!void {
        const lhs = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        const rhs = op.getOperand(1) orelse return Error.MalformedLaneProgram;
        const result = try resultOf(op);
        var lanes: [2]Value = undefined;
        const axes = try self.aligned(&.{ lhs, rhs }, &lanes);
        const domain_rank: usize = @popCount(axes);
        const shift: i64 = @intCast(domain_rank);
        const dot = dialect_mod.AccyDialect.DotGeneralOp{ .op = op };
        const orig_lhs_batch = try decodeI64List(self.arena, dot.getLhsBatchPayload() orelse return Error.MalformedLaneProgram);
        const orig_rhs_batch = try decodeI64List(self.arena, dot.getRhsBatchPayload() orelse return Error.MalformedLaneProgram);
        const orig_lhs_contract = try decodeI64List(self.arena, dot.getLhsContractPayload() orelse return Error.MalformedLaneProgram);
        const orig_rhs_contract = try decodeI64List(self.arena, dot.getRhsContractPayload() orelse return Error.MalformedLaneProgram);
        const lhs_batch = try self.arena.alloc(i64, domain_rank + orig_lhs_batch.len);
        const rhs_batch = try self.arena.alloc(i64, domain_rank + orig_rhs_batch.len);
        for (0..domain_rank) |idx| {
            lhs_batch[idx] = @intCast(idx);
            rhs_batch[idx] = @intCast(idx);
        }
        for (orig_lhs_batch, 0..) |dim, idx| lhs_batch[domain_rank + idx] = dim + shift;
        for (orig_rhs_batch, 0..) |dim, idx| rhs_batch[domain_rank + idx] = dim + shift;
        const lhs_contract = try self.arena.alloc(i64, orig_lhs_contract.len);
        const rhs_contract = try self.arena.alloc(i64, orig_rhs_contract.len);
        for (orig_lhs_contract, lhs_contract) |dim, *slot| slot.* = dim + shift;
        for (orig_rhs_contract, rhs_contract) |dim, *slot| slot.* = dim + shift;
        try self.bind(result, .{
            .value = try self.function.dotGeneral(
                lanes[0],
                lanes[1],
                try self.lifted(result.type, axes),
                lhs_contract,
                rhs_contract,
                lhs_batch,
                rhs_batch,
            ),
            .axes = axes,
        });
    }

    fn scatterAddOp(self: *Lift, op: *ir.Operation) Error!void {
        const input = op.getOperand(0) orelse return Error.MalformedLaneProgram;
        const indices = op.getOperand(1) orelse return Error.MalformedLaneProgram;
        const updates = op.getOperand(2) orelse return Error.MalformedLaneProgram;
        const result = try resultOf(op);
        const in_held = try self.of(input);
        const idx_held = try self.of(indices);
        var upd_held = try self.of(updates);
        if (self.active) |active| {
            upd_held = try self.choose(active, upd_held, try self.fallback(updates.type, false), updates.type);
        }
        const axes = in_held.axes | idx_held.axes | upd_held.axes;
        const domain_rank: i64 = @popCount(axes);
        const axis_attr = op.getAttrAs(ir.Attribute.IntegerAttr, "axis") orelse return Error.MalformedLaneProgram;
        const batch_attr = op.getAttrAs(ir.Attribute.IntegerAttr, "batch_dims") orelse return Error.MalformedLaneProgram;
        const in_val = try self.spread(in_held, input.type, axes);
        const idx_val = try self.spread(idx_held, indices.type, axes);
        const upd_val = try self.spread(upd_held, updates.type, axes);
        try self.bind(result, .{
            .value = try self.function.scatterAdd(
                in_val,
                idx_val,
                upd_val,
                try self.lifted(result.type, axes),
                .{
                    .axis = @intCast(axis_attr.getValue() + domain_rank),
                    .batch_dims = @intCast(batch_attr.getValue() + domain_rank),
                },
            ),
            .axes = axes,
        });
    }

    fn accyOperation(self: *Lift, op: *ir.Operation) Error!void {
        if (self.active != null) {
            const effects = ir.interfaces.effects;
            var declaration = try effects.inspect(self.allocator, op);
            defer declaration.deinit(self.allocator);
            if (!effects.speculate(declaration.facts, true)) return Error.LaneOperationNotLifted;
        }
        for (0..op.getNumOperands()) |index| {
            if ((try self.of(op.getOperand(index).?)).axes != 0) {
                return Error.LaneOperationNotLifted;
            }
        }
        var mapping = ir.Mapping.init(self.allocator);
        defer mapping.deinit();
        for (0..op.getNumOperands()) |index| {
            const source = op.getOperand(index).?;
            try mapping.mapValue(source, (try self.of(source)).value);
        }
        const copy = try op.cloneWithoutRegionsMapped(&mapping, .{});
        try self.function.entry.addOperation(copy);
        for (0..op.getNumResults()) |index| {
            try self.bind(op.getResult(index).?, .{ .value = copy.getResult(index).? });
        }
    }

    fn lower(self: *Lift, op: *ir.Operation) Error!void {
        if (self.skipped.remove(op)) return;
        const name = op.name.name;
        if (elementwise_ops.get(name)) |kind| return self.elementwise(op, kind);
        if (std.mem.eql(u8, name, ArithDialect.ConstantOp.operation_name)) {
            return self.scalarConstant(op);
        }
        if (std.mem.eql(u8, name, ArithDialect.CmpOp.operation_name)) return self.compare(op);
        if (std.mem.eql(u8, name, ArithDialect.SelectOp.operation_name)) return self.select(op);
        if (std.mem.eql(u8, name, ArithDialect.CastOp.operation_name) or
            std.mem.eql(u8, name, dialect_mod.AccyDialect.ConvertOp.operation_name)) return self.convertTo(op);
        if (std.mem.eql(u8, name, ArithDialect.BitcastOp.operation_name)) return self.bitcast(op);
        if (std.mem.eql(u8, name, ScfDialect.IfOp.operation_name)) return self.branch(op);
        if (std.mem.eql(u8, name, ScfDialect.WhileOp.operation_name)) return self.whileLoop(op);
        if (std.mem.eql(u8, name, FuncDialect.CallOp.operation_name)) return self.call(op);
        if (std.mem.eql(u8, name, LaneDialect.MapOp.operation_name)) return self.map(op);
        if (std.mem.eql(u8, name, LaneDialect.WalkOp.operation_name)) return self.walk(op);
        if (std.mem.eql(u8, name, LaneDialect.ReadOp.operation_name)) return self.read(op);
        if (std.mem.eql(u8, name, LaneDialect.ReduceOp.operation_name)) return self.reduce(op);
        if (std.mem.eql(u8, name, LaneDialect.SplatOp.operation_name)) return self.splat(op);
        if (std.mem.eql(u8, name, LaneDialect.WordsOp.operation_name)) return self.words(op);
        if (std.mem.eql(u8, name, LaneDialect.CategoricalOp.operation_name)) {
            return self.categorical(op);
        }
        if (std.mem.eql(u8, name, dialect_mod.AccyDialect.ActivationOp.operation_name)) {
            return self.activationOp(op);
        }
        if (std.mem.eql(u8, name, dialect_mod.AccyDialect.ReshapeOp.operation_name)) {
            return self.reshapeOp(op);
        }
        if (std.mem.eql(u8, name, dialect_mod.AccyDialect.DotGeneralOp.operation_name)) {
            return self.dotGeneralOp(op);
        }
        if (std.mem.eql(u8, name, dialect_mod.AccyDialect.ScatterAddOp.operation_name)) {
            return self.scatterAddOp(op);
        }
        if (std.mem.startsWith(u8, name, "accy.")) return self.accyOperation(op);
        return Error.LaneOperationNotLifted;
    }
};

fn dtypeBytes(dtype: DType) usize {
    return switch (dtype) {
        .i1, .i8, .u8 => 1,
        .i16, .u16, .f16, .bf16 => 2,
        .i32, .u32, .f32 => 4,
        else => 8,
    };
}

const Elementwise = enum {
    add,
    sub,
    mul,
    div,
    rem,
    @"and",
    @"or",
    xor,
    shl,
    shr,
    ushr,
    umulhi,
    max,
    min,
    not,
    neg,
    abs,
    sqrt,
    exp,
    log,
    tanh,
    sin,
    cos,
    floor,
};

const elementwise_ops = std.StaticStringMap(Elementwise).initComptime(.{
    .{ dialect_mod.AccyDialect.AddOp.operation_name, .add },
    .{ dialect_mod.AccyDialect.SubOp.operation_name, .sub },
    .{ dialect_mod.AccyDialect.MulOp.operation_name, .mul },
    .{ dialect_mod.AccyDialect.DivOp.operation_name, .div },
    .{ dialect_mod.AccyDialect.RemOp.operation_name, .rem },
    .{ dialect_mod.AccyDialect.AndOp.operation_name, .@"and" },
    .{ dialect_mod.AccyDialect.OrOp.operation_name, .@"or" },
    .{ dialect_mod.AccyDialect.XorOp.operation_name, .xor },
    .{ dialect_mod.AccyDialect.ShlOp.operation_name, .shl },
    .{ dialect_mod.AccyDialect.ShrOp.operation_name, .shr },
    .{ dialect_mod.AccyDialect.UshrOp.operation_name, .ushr },
    .{ dialect_mod.AccyDialect.UmulhiOp.operation_name, .umulhi },
    .{ dialect_mod.AccyDialect.MaxOp.operation_name, .max },
    .{ dialect_mod.AccyDialect.MinOp.operation_name, .min },
    .{ dialect_mod.AccyDialect.NotOp.operation_name, .not },
    .{ dialect_mod.AccyDialect.NegOp.operation_name, .neg },
    .{ dialect_mod.AccyDialect.AbsOp.operation_name, .abs },
    .{ dialect_mod.AccyDialect.SqrtOp.operation_name, .sqrt },
    .{ dialect_mod.AccyDialect.ExpOp.operation_name, .exp },
    .{ dialect_mod.AccyDialect.LogOp.operation_name, .log },
    .{ dialect_mod.AccyDialect.TanhOp.operation_name, .tanh },
    .{ dialect_mod.AccyDialect.SinOp.operation_name, .sin },
    .{ dialect_mod.AccyDialect.CosOp.operation_name, .cos },
    .{ dialect_mod.AccyDialect.FloorOp.operation_name, .floor },
    .{ ArithDialect.AddOp.operation_name, .add },
    .{ ArithDialect.SubOp.operation_name, .sub },
    .{ ArithDialect.MulOp.operation_name, .mul },
    .{ ArithDialect.DivOp.operation_name, .div },
    .{ ArithDialect.RemOp.operation_name, .rem },
    .{ ArithDialect.AndOp.operation_name, .@"and" },
    .{ ArithDialect.OrOp.operation_name, .@"or" },
    .{ ArithDialect.XorOp.operation_name, .xor },
    .{ ArithDialect.ShlOp.operation_name, .shl },
    .{ ArithDialect.ShrOp.operation_name, .shr },
    .{ ArithDialect.UshrOp.operation_name, .ushr },
    .{ ArithDialect.UmulhiOp.operation_name, .umulhi },
    .{ ArithDialect.MaxOp.operation_name, .max },
    .{ ArithDialect.MinOp.operation_name, .min },
    .{ ArithDialect.NotOp.operation_name, .not },
    .{ ArithDialect.NegOp.operation_name, .neg },
    .{ ArithDialect.AbsOp.operation_name, .abs },
    .{ ArithDialect.SqrtOp.operation_name, .sqrt },
    .{ ArithDialect.ExpOp.operation_name, .exp },
    .{ ArithDialect.LogOp.operation_name, .log },
    .{ ArithDialect.TanhOp.operation_name, .tanh },
    .{ ArithDialect.SinOp.operation_name, .sin },
    .{ ArithDialect.CosOp.operation_name, .cos },
    .{ ArithDialect.FloorOp.operation_name, .floor },
});

fn definingOp(value: Value) ?*ir.Operation {
    const raw = value.getDefiningOp() orelse return null;
    return @ptrCast(@alignCast(raw));
}

fn decodeI64List(arena: Allocator, bytes: []const u8) Error![]i64 {
    if (bytes.len % @sizeOf(i64) != 0) return Error.MalformedLaneProgram;
    const count = bytes.len / @sizeOf(i64);
    const values = try arena.alloc(i64, count);
    for (values, 0..) |*slot, index| {
        const offset = index * @sizeOf(i64);
        slot.* = std.mem.readInt(i64, bytes[offset..][0..@sizeOf(i64)], .little);
    }
    return values;
}

fn floatConstantValue(value: Value) ?f64 {
    const op = definingOp(value) orelse return null;
    if (std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) {
        return (ArithDialect.ConstantOp{ .op = op }).getFloatValue();
    }
    if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ConstantOp.operation_name)) {
        const payload = dialect_mod.AccyDialect.ConstantOp.leaf.getDialectAttrPayload(
            .{ .op = op },
            "payload",
        ) orelse return null;
        const dtype = dialect_mod.tensorDType(value.type) catch return null;
        return switch (dtype) {
            .f32 => if (payload.len == 4)
                @as(f64, @as(f32, @bitCast(std.mem.readInt(u32, payload[0..4], .little))))
            else
                null,
            .f64 => if (payload.len == 8)
                @as(f64, @bitCast(std.mem.readInt(u64, payload[0..8], .little)))
            else
                null,
            else => null,
        };
    }
    return null;
}

fn intConstantValue(value: Value) ?i64 {
    const op = definingOp(value) orelse return null;
    if (!std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) return null;
    return (ArithDialect.ConstantOp{ .op = op }).getIntValue();
}

fn isFloatConstantValue(value: Value, expected: f64) bool {
    const actual = floatConstantValue(value) orelse return false;
    return actual == expected;
}

fn isFloatConstantApprox(value: Value, expected: f64, tolerance: f64) bool {
    const actual = floatConstantValue(value) orelse return false;
    return @abs(actual - expected) <= tolerance;
}

fn isAddOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, ArithDialect.AddOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.AddOp.operation_name);
}

fn isMulOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, ArithDialect.MulOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.MulOp.operation_name);
}

fn isDivOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, ArithDialect.DivOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.DivOp.operation_name);
}

fn isNegOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, ArithDialect.NegOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.NegOp.operation_name);
}

fn isAbsOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, ArithDialect.AbsOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.AbsOp.operation_name);
}

fn isExpOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, ArithDialect.ExpOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.ExpOp.operation_name);
}

fn isTanhOp(op: *ir.Operation) bool {
    return std.mem.eql(u8, op.name.name, ArithDialect.TanhOp.operation_name) or
        std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.TanhOp.operation_name);
}

fn matchReluSelect(op: *ir.Operation) ?Value {
    const cond = op.getOperand(0) orelse return null;
    const on_true = op.getOperand(1) orelse return null;
    const on_false = op.getOperand(2) orelse return null;
    const cond_op = definingOp(cond) orelse return null;
    if (!std.mem.eql(u8, cond_op.name.name, ArithDialect.CmpOp.operation_name)) return null;
    const pred = (ArithDialect.CmpOp{ .op = cond_op }).getPredicate() orelse return null;
    const a = cond_op.getOperand(0) orelse return null;
    const b = cond_op.getOperand(1) orelse return null;
    if (isFloatConstantValue(on_false, 0.0)) {
        const x = on_true;
        if (a == x and isFloatConstantValue(b, 0.0) and (pred == .gt or pred == .ge)) return x;
        if (b == x and isFloatConstantValue(a, 0.0) and (pred == .lt or pred == .le)) return x;
    }
    if (isFloatConstantValue(on_true, 0.0)) {
        const x = on_false;
        if (a == x and isFloatConstantValue(b, 0.0) and (pred == .lt or pred == .le)) return x;
        if (b == x and isFloatConstantValue(a, 0.0) and (pred == .gt or pred == .ge)) return x;
    }
    return null;
}

fn matchOnePlusExpNeg(value: Value) ?Value {
    const add_op = definingOp(value) orelse return null;
    if (!isAddOp(add_op)) return null;
    const lhs = add_op.getOperand(0) orelse return null;
    const rhs = add_op.getOperand(1) orelse return null;
    const exp_val = if (isFloatConstantValue(lhs, 1.0)) rhs else if (isFloatConstantValue(rhs, 1.0)) lhs else return null;
    const exp_op = definingOp(exp_val) orelse return null;
    if (!isExpOp(exp_op)) return null;
    const neg_op = definingOp(exp_op.getOperand(0) orelse return null) orelse return null;
    if (!isNegOp(neg_op)) return null;
    return neg_op.getOperand(0);
}

fn matchCappedAbs(value: Value) ?Value {
    const op = definingOp(value) orelse return null;
    if (isAbsOp(op)) return op.getOperand(0);
    if (std.mem.eql(u8, op.name.name, ArithDialect.SelectOp.operation_name)) {
        const on_true = op.getOperand(1) orelse return null;
        const on_false = op.getOperand(2) orelse return null;
        if (floatConstantValue(on_true) != null) {
            const abs_op = definingOp(on_false) orelse return null;
            if (isAbsOp(abs_op)) return abs_op.getOperand(0);
        }
        if (floatConstantValue(on_false) != null) {
            const abs_op = definingOp(on_true) orelse return null;
            if (isAbsOp(abs_op)) return abs_op.getOperand(0);
        }
    }
    return null;
}

fn matchLogistic(value: Value) ?Value {
    const op = definingOp(value) orelse return null;
    if (isDivOp(op)) {
        const num = op.getOperand(0) orelse return null;
        const den = op.getOperand(1) orelse return null;
        if (isFloatConstantValue(num, 1.0)) {
            if (matchOnePlusExpNeg(den)) |x| return x;
        }
        if (isFloatConstantValue(den, 2.0)) {
            if (matchOnePlusHalfTanh(num)) |x| return x;
        }
    }
    if (isMulOp(op)) {
        const lhs = op.getOperand(0) orelse return null;
        const rhs = op.getOperand(1) orelse return null;
        if (isFloatConstantValue(lhs, 0.5)) return matchOnePlusHalfTanh(rhs);
        if (isFloatConstantValue(rhs, 0.5)) return matchOnePlusHalfTanh(lhs);
    }
    if (std.mem.eql(u8, op.name.name, ArithDialect.SelectOp.operation_name)) {
        const quotient_val = op.getOperand(1) orelse return null;
        const q_op = definingOp(quotient_val) orelse return null;
        if (!isDivOp(q_op)) return null;
        const num_op = definingOp(q_op.getOperand(0) orelse return null) orelse return null;
        const den_op = definingOp(q_op.getOperand(1) orelse return null) orelse return null;
        if (!std.mem.eql(u8, num_op.name.name, ArithDialect.SelectOp.operation_name)) return null;
        if (!isAddOp(den_op)) return null;
        const d0 = den_op.getOperand(0) orelse return null;
        const d1 = den_op.getOperand(1) orelse return null;
        const e_val = if (isFloatConstantValue(d0, 1.0)) d1 else if (isFloatConstantValue(d1, 1.0)) d0 else return null;
        if (num_op.getOperand(1) != e_val or !isFloatConstantValue(num_op.getOperand(2) orelse return null, 1.0)) {
            return null;
        }
        const e_op = definingOp(e_val) orelse return null;
        if (!isExpOp(e_op)) return null;
        const neg_op = definingOp(e_op.getOperand(0) orelse return null) orelse return null;
        if (!isNegOp(neg_op)) return null;
        return matchCappedAbs(neg_op.getOperand(0) orelse return null);
    }
    return null;
}

fn matchOnePlusTanh(value: Value) ?Value {
    const add_op = definingOp(value) orelse return null;
    if (!isAddOp(add_op)) return null;
    const lhs = add_op.getOperand(0) orelse return null;
    const rhs = add_op.getOperand(1) orelse return null;
    const tanh_val = if (isFloatConstantValue(lhs, 1.0)) rhs else if (isFloatConstantValue(rhs, 1.0)) lhs else return null;
    const tanh_op = definingOp(tanh_val) orelse return null;
    if (!isTanhOp(tanh_op)) return null;
    return tanh_op.getOperand(0);
}

fn matchScaled(value: Value, factor: f64, tolerance: f64) ?Value {
    const op = definingOp(value) orelse return null;
    if (!isMulOp(op)) return null;
    const a = op.getOperand(0) orelse return null;
    const b = op.getOperand(1) orelse return null;
    if (isFloatConstantApprox(a, factor, tolerance)) return b;
    if (isFloatConstantApprox(b, factor, tolerance)) return a;
    return null;
}

fn matchOnePlusHalfTanh(value: Value) ?Value {
    return matchScaled(matchOnePlusTanh(value) orelse return null, 0.5, 0);
}

fn matchCubeOf(value: Value, x: Value) bool {
    const op = definingOp(value) orelse return false;
    if (!isMulOp(op)) return false;
    const a = op.getOperand(0) orelse return false;
    const b = op.getOperand(1) orelse return false;
    const sq_val = if (a == x) b else if (b == x) a else return false;
    const sq_op = definingOp(sq_val) orelse return false;
    if (!isMulOp(sq_op)) return false;
    return sq_op.getOperand(0) == x and sq_op.getOperand(1) == x;
}

fn matchOnePlusGeluTanh(value: Value) ?Value {
    const scaled = matchOnePlusTanh(value) orelse return null;
    const polynomial = matchScaled(scaled, 0.7978845608028654, 1e-4) orelse return null;
    const sum = definingOp(polynomial) orelse return null;
    if (!isAddOp(sum)) return null;
    const a = sum.getOperand(0) orelse return null;
    const b = sum.getOperand(1) orelse return null;
    for ([_][2]Value{ .{ a, b }, .{ b, a } }) |pair| {
        const cube = matchScaled(pair[1], 0.044715, 1e-5) orelse continue;
        if (matchCubeOf(cube, pair[0])) return pair[0];
    }
    return null;
}

fn matchGeluFactors(a: Value, b: Value) ?Value {
    if (matchOnePlusGeluTanh(b) == a) return a;
    if (matchOnePlusGeluTanh(a) == b) return b;
    return null;
}

fn matchGeluMul(lhs: Value, rhs: Value) ?Value {
    for ([_][2]Value{ .{ lhs, rhs }, .{ rhs, lhs } }) |pair| {
        if (matchScaled(pair[0], 0.5, 1e-6)) |factor| {
            if (matchGeluFactors(factor, pair[1])) |x| return x;
        }
        if (!isFloatConstantApprox(pair[0], 0.5, 1e-6)) continue;
        const inner = definingOp(pair[1]) orelse continue;
        if (!isMulOp(inner)) continue;
        const a = inner.getOperand(0) orelse continue;
        const b = inner.getOperand(1) orelse continue;
        if (matchGeluFactors(a, b)) |x| return x;
    }
    return null;
}

fn pruneDeadPureAccyOps(block: *ir.Block) void {
    var cursor = block.operations.tail;
    while (cursor) |raw| {
        const op: *ir.Operation = @ptrCast(@alignCast(raw));
        cursor = op.prev_op;
        if (op.getNumRegions() > 0) {
            for (0..op.getNumRegions()) |r| {
                const region = op.getRegion(r) orelse continue;
                var b = region.blocks.head;
                while (b) |b_raw| {
                    const child: *ir.Block = @ptrCast(@alignCast(b_raw));
                    b = child.next;
                    pruneDeadPureAccyOps(child);
                }
            }
            continue;
        }
        if (op.getNumResults() == 0) continue;
        if (!std.mem.startsWith(u8, op.name.name, "accy.")) continue;
        if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.KernelCallOp.operation_name)) continue;
        var live = false;
        for (0..op.getNumResults()) |idx| {
            if (!op.getResult(idx).?.hasNoUses()) {
                live = true;
                break;
            }
        }
        if (!live) op.erase();
    }
}

pub fn lift(
    allocator: Allocator,
    ctx: *ir.Context,
    module: *ir.Operation,
    entry: []const u8,
) Error!*semantic.SemanticModule {
    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();
    const found = ir.SymbolTable.lookupSymbolIn(module, entry) orelse
        return Error.MalformedLaneProgram;
    const source = FuncDialect.FuncOp{ .op = found };
    var builder = try semantic.Builder.initBorrowing(allocator, ctx);
    errdefer builder.deinit();
    const inputs = source.getInputTypes() orelse return Error.MalformedLaneProgram;
    const original_results = source.getResultTypes();
    const results = try arena_state.allocator().alloc(ir.Type, original_results.len + exhaustion_result_count);
    @memcpy(results[0..original_results.len], original_results);
    results[original_results.len] = try builder.tensor(.i1, &.{});
    var function = try builder.beginFunction(entry, inputs, results);
    var state = Lift{
        .allocator = allocator,
        .arena = arena_state.allocator(),
        .builder = &builder,
        .function = &function,
        .module = module,
        .exhausted = try function.constant(results[original_results.len], &.{0}),
    };
    defer state.held.deinit(allocator);
    defer state.calls.deinit(allocator);
    defer state.skipped.deinit(allocator);
    defer state.contracted_reduces.deinit(allocator);
    try state.calls.put(allocator, found, {});
    const block = source.getEntryBlock();
    for (block.arguments.items, 0..) |argument, index| {
        try state.bind(argument, .{ .value = function.parameter(index) });
    }
    const answers = try state.run(block);
    const values = try state.arena.alloc(Value, answers.len + exhaustion_result_count);
    for (answers, values[0..answers.len]) |answer, *slot| {
        const held = try state.of(answer);
        if (held.axes != 0) return Error.MalformedLaneProgram;
        slot.* = held.value;
    }
    values[answers.len] = state.exhausted;
    try function.return_(values);
    pruneDeadPureAccyOps(function.entry);
    try function.finish();
    return try builder.finish();
}

fn testLaneContext(allocator: Allocator) !ir.Context {
    var ctx = try semantic.buildSemanticContext(allocator, ir.Context.Limits.testing);
    errdefer ctx.deinit(allocator);
    try choir.dialects.registerAllDialects(&ctx);
    try load(&ctx);
    return ctx;
}

fn countOpNamed(root: *ir.Operation, name: []const u8) usize {
    return ir.inspection.countOperationsNamed(root, name);
}

fn hasBroadcastWithRankAtLeast(allocator: Allocator, root: *ir.Operation, min_rank: usize) bool {
    var found = false;
    var stack: std.ArrayList(*ir.Operation) = .empty;
    defer stack.deinit(allocator);
    stack.append(allocator, root) catch return true;
    while (stack.pop()) |op| {
        if (std.mem.eql(u8, op.name.name, dialect_mod.AccyDialect.BroadcastInDimOp.operation_name)) {
            if (op.getResult(0)) |res| {
                var arena = std.heap.ArenaAllocator.init(allocator);
                defer arena.deinit();
                if (dialect_mod.decodeTensorType(arena.allocator(), res.type)) |decoded| {
                    if (decoded.dims.len >= min_rank) found = true;
                } else |_| {}
            }
        }
        for (0..op.getNumRegions()) |r| {
            const region = op.getRegion(r) orelse continue;
            var b = region.blocks.head;
            while (b) |b_raw| {
                const blk: *ir.Block = @ptrCast(@alignCast(b_raw));
                b = blk.next;
                var ops = blk.getOperations();
                while (ops.next()) |child| {
                    stack.append(allocator, child) catch return true;
                }
            }
        }
    }
    return found;
}
