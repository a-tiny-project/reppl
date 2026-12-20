const std = @import("std");
const abi = @import("gpu_abi");
const choir_pkg = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
};
const control = @import("control.zig");
const copies = @import("copies.zig");
const gpu = @import("dialects").gpu;

const ir = choir_pkg.ir;
const dialects = choir_pkg.dialects;

const Allocator = std.mem.Allocator;
const ArithDialect = dialects.ArithDialect;
const BuiltinDialect = dialects.BuiltinDialect;
const CmpPredicate = dialects.arith.CmpPredicate;
const FuncDialect = dialects.FuncDialect;
const GpuDialect = gpu.GpuDialect;
const MemrefDialect = dialects.MemrefDialect;
const ScfDialect = dialects.ScfDialect;

pub const ScalarKind = dialects.arith.ScalarKind;
pub const scalar_kinds = dialects.arith.ScalarSet.init(&.{
    .bool,
    .index,
    .i8,
    .i16,
    .i32,
    .u8,
    .u16,
    .u32,
    .i64,
    .u64,
    .f16,
    .f32,
    .f64,
});

pub const components = "xyzw";

pub const VectorShape = struct {
    element: ScalarKind,
    lanes: u32,
};

pub const MemrefInfo = struct {
    size: ?u64,
    element: ScalarKind,
    addr_space: dialects.AddressSpace,
};

pub fn scalarKind(typ: ir.Type) abi.Error!ScalarKind {
    return scalar_kinds.kindFromType(typ) orelse error.UnsupportedOperation;
}

pub fn memrefInfo(typ: ir.Type) ?MemrefInfo {
    const name = typ.getDialectTypeName() orelse return null;
    if (!std.mem.eql(u8, name, MemrefDialect.name)) return null;
    const params = MemrefDialect.parseMemrefParams(typ.getDialectParamKey() orelse return null) orelse return null;
    return .{
        .size = params.size,
        .element = scalar_kinds.kindFromTypeName(params.element_type_name) orelse return null,
        .addr_space = params.addr_space,
    };
}

pub fn dimName(dim: gpu.Dimension) []const u8 {
    return switch (dim) {
        .x => "x",
        .y => "y",
        .z => "z",
    };
}

pub const floatBits = dialects.arith.scalar.float32Bits;

pub const Extreme = enum { min, max };

pub const FloatEncoding = struct {
    float: []const u8,
    bits: []const u8,
    shift: u32,
    sign: u64,
    magnitude: u64,
    inf: u64,
    nan: u64,
};

pub fn floatEncoding(kind: ScalarKind, float: []const u8, bits: []const u8) ?FloatEncoding {
    return switch (kind) {
        .f16 => encodingOf(f16, kind, float, bits),
        .f32 => encodingOf(f32, kind, float, bits),
        else => null,
    };
}

fn encodingOf(comptime Float: type, kind: ScalarKind, float: []const u8, bits: []const u8) FloatEncoding {
    const Bits = @Int(.unsigned, @bitSizeOf(Float));
    const sign = @as(u64, 1) << (@bitSizeOf(Float) - 1);
    return .{
        .float = float,
        .bits = bits,
        .shift = @bitSizeOf(Float) - 1,
        .sign = sign,
        .magnitude = sign - 1,
        .inf = @as(Bits, @bitCast(std.math.inf(Float))),
        .nan = dialects.arith.canonicalNanBits(kind),
    };
}

fn vectorLane(index: ?i64, lanes: u32) abi.Error!u32 {
    const value = index orelse return error.InvalidArtifact;
    if (value < 0 or value >= lanes) return error.InvalidArtifact;
    return @intCast(value);
}

fn comparisonOperator(pred: CmpPredicate) []const u8 {
    return switch (pred) {
        .eq => "==",
        .ne => "!=",
        .lt, .slt, .ult => "<",
        .le, .sle, .ule => "<=",
        .gt, .sgt, .ugt => ">",
        .ge, .sge, .uge => ">=",
    };
}

fn writeLaneElement(writer: *std.Io.Writer, memref: []const u8, index: []const u8, lane: usize) std.Io.Writer.Error!void {
    if (lane == 0) return writer.print("{s}[{s}]", .{ memref, index });
    try writer.print("{s}[{s} + {d}]", .{ memref, index, lane });
}

fn named(name: []const u8, op: type) bool {
    return std.mem.eql(u8, name, op.operation_name);
}

const unary_calls = .{
    .{ ArithDialect.SqrtOp, "sqrt" },
    .{ ArithDialect.ExpOp, "exp" },
    .{ ArithDialect.LogOp, "log" },
    .{ ArithDialect.Exp2Op, "exp2" },
    .{ ArithDialect.Log2Op, "log2" },
    .{ ArithDialect.TanhOp, "tanh" },
    .{ ArithDialect.SinOp, "sin" },
    .{ ArithDialect.CosOp, "cos" },
    .{ ArithDialect.TanOp, "tan" },
    .{ ArithDialect.FloorOp, "floor" },
    .{ ArithDialect.TruncOp, "trunc" },
};

const binary_calls = .{
    .{ ArithDialect.PowOp, "pow" },
    .{ ArithDialect.Atan2Op, "atan2" },
};

const binary_operators = .{
    .{ ArithDialect.AddOp, "+" },
    .{ ArithDialect.SubOp, "-" },
    .{ ArithDialect.MulOp, "*" },
    .{ ArithDialect.DivOp, "/" },
    .{ ArithDialect.AndOp, "&" },
    .{ ArithDialect.OrOp, "|" },
    .{ ArithDialect.XorOp, "^" },
};

fn unpromotedSigned(kind: ScalarKind) bool {
    return kind == .i32 or kind == .i64;
}

fn promotedProductOverflows(kind: ScalarKind) bool {
    return kind == .u16;
}

fn canOverflow(operator: []const u8) bool {
    return std.mem.eql(u8, operator, "+") or std.mem.eql(u8, operator, "-") or std.mem.eql(u8, operator, "*");
}

pub fn Emitter(comptime Target: type) type {
    return struct {
        const Self = @This();

        pub const Error = Target.Error || std.Io.Writer.Error;

        const to_int = Target.reinterpret ++ "<" ++ Target.int ++ ">";
        const to_uint = Target.reinterpret ++ "<" ++ Target.uint ++ ">";

        allocator: Allocator,
        entry_name: []const u8,
        module: *ir.Operation,
        body: std.Io.Writer.Allocating,
        values: std.AutoHashMapUnmanaged(*const ir.Value, []const u8) = .{},
        names: std.ArrayListUnmanaged([]u8) = .empty,
        next_value: u32 = 0,
        next_loop: u32 = 0,
        next_shared: u32 = 0,
        indent: u32 = 1,
        while_depth: u32 = 0,
        state: Target.State,

        pub fn init(allocator: Allocator, entry_name: []const u8, module: *ir.Operation) Self {
            return .{
                .allocator = allocator,
                .entry_name = entry_name,
                .module = module,
                .body = std.Io.Writer.Allocating.init(allocator),
                .state = Target.State.init(allocator),
            };
        }

        pub fn deinit(self: *Self) void {
            self.values.deinit(self.allocator);
            for (self.names.items) |name| self.allocator.free(name);
            self.names.deinit(self.allocator);
            self.body.deinit();
            self.state.deinit();
        }

        pub fn findKernelFunction(self: *Self) abi.Error!FuncDialect.FuncOp {
            return control.findKernelFunction(self.module, self.entry_name);
        }

        pub fn emitBlock(self: *Self, block: *ir.Block) Error!void {
            var ops = block.getOperations();
            while (ops.next()) |op| try self.emitOperation(op);
        }

        pub fn emitOperation(self: *Self, op: *ir.Operation) Error!void {
            if (try Target.operation(self, op)) return;
            const name = op.name.name;
            if (named(name, FuncDialect.ReturnOp)) return self.line("return;", .{});
            if (named(name, ScfDialect.IfOp)) return control.lowerIf(self, .{ .op = op });
            if (named(name, ScfDialect.ForOp)) return control.lowerFor(self, .{ .op = op });
            if (named(name, ScfDialect.WhileOp)) return control.lowerWhile(self, .{ .op = op });
            if (named(name, GpuDialect.GlobalIdxOp)) return self.emitRegister(op, (GpuDialect.GlobalIdxOp{ .op = op }).getDimension(), Target.global_id);
            if (named(name, GpuDialect.ThreadIdxOp)) return self.emitRegister(op, (GpuDialect.ThreadIdxOp{ .op = op }).getDimension(), Target.thread_id);
            if (named(name, GpuDialect.BlockIdxOp)) return self.emitRegister(op, (GpuDialect.BlockIdxOp{ .op = op }).getDimension(), Target.block_id);
            if (named(name, MemrefDialect.AllocOp)) return self.emitAlloc(.{ .op = op });
            if (named(name, MemrefDialect.LoadOp)) return self.emitLoad(.{ .op = op });
            if (named(name, MemrefDialect.StoreOp)) return self.emitStore(.{ .op = op });
            if (named(name, ArithDialect.ConstantOp)) return self.emitConstant(.{ .op = op });
            inline for (binary_operators) |entry| {
                if (named(name, entry[0])) return self.emitBinary(op, entry[1]);
            }
            inline for (unary_calls) |entry| {
                if (named(name, entry[0])) return self.emitCall1(op, entry[1]);
            }
            inline for (binary_calls) |entry| {
                if (named(name, entry[0])) return self.emitCall2(op, entry[1]);
            }
            if (named(name, ArithDialect.PopCountOp)) return self.emitPopCount(op);
            if (named(name, ArithDialect.UmulhiOp)) return self.emitUmulhi(op);
            if (named(name, ArithDialect.MaxOp)) return self.emitMinMax(op, "max");
            if (named(name, ArithDialect.MinOp)) return self.emitMinMax(op, "min");
            if (named(name, ArithDialect.ShlOp)) return self.emitShift(op, "<<");
            if (named(name, ArithDialect.ShrOp)) return self.emitShift(op, ">>");
            if (named(name, ArithDialect.UshrOp)) return self.emitUnsignedShiftRight(op);
            if (named(name, ArithDialect.NegOp)) return self.emitNegate(op);
            if (named(name, ArithDialect.NotOp)) return self.emitNot(op);
            if (named(name, ArithDialect.AbsOp)) return self.emitAbs(op);
            if (named(name, ArithDialect.RoundOp)) return Target.emitRound(self, op);
            if (named(name, ArithDialect.FmaOp)) return self.emitFma(.{ .op = op });
            if (named(name, ArithDialect.CmpOp)) return self.emitCompare(.{ .op = op });
            if (named(name, ArithDialect.SelectOp)) return self.emitSelect(.{ .op = op });
            if (named(name, ArithDialect.CastOp)) return self.emitCast(.{ .op = op });
            if (named(name, ArithDialect.BitcastOp)) return self.emitBitcast(.{ .op = op });
            if (named(name, ArithDialect.SplatOp)) return self.emitSplat(op);
            if (named(name, ArithDialect.ExtractOp)) return self.emitExtract(.{ .op = op });
            if (named(name, ArithDialect.InsertOp)) return self.emitInsert(.{ .op = op });
            return error.UnsupportedOperation;
        }

        pub fn emitRegister(self: *Self, op: *ir.Operation, dimension: ?gpu.Dimension, builtin_name: []const u8) Error!void {
            const dim = dimension orelse return error.InvalidArtifact;
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const out = try self.freshValueName();
            try self.define(Target.int, out, Target.int ++ "({s}.{s})", .{ builtin_name, dimName(dim) });
            try self.bind(result, out);
        }

        fn emitAlloc(self: *Self, op: MemrefDialect.AllocOp) Error!void {
            if (op.getDynamicSize() != null) return error.UnsupportedOperation;
            const result = op.getResult();
            const info = memrefInfo(result.type) orelse return error.InvalidArtifact;
            if (info.addr_space != .shared) return error.UnsupportedOperation;
            const size = info.size orelse return error.InvalidArtifact;
            if (size == 0) return error.InvalidArtifact;
            const out = try self.freshSharedName();
            try Target.sharedArray(self, info.element, out, size);
            try self.bind(result, out);
        }

        fn vectorShape(typ: ir.Type) abi.Error!?VectorShape {
            const name = typ.getDialectTypeName() orelse return null;
            const info = dialects.arith.parseVectorTypeName(name) orelse return null;
            if (info.width < 2 or info.width > components.len) return error.UnsupportedOperation;
            const element = scalar_kinds.kindFromTypeName(info.elem_type_name) orelse
                return error.UnsupportedOperation;
            _ = try Target.scalarType(element);
            return .{ .element = element, .lanes = info.width };
        }

        fn vectorType(self: *Self, shape: VectorShape) abi.Error![]const u8 {
            const name = std.fmt.allocPrint(self.allocator, Target.vector_format, .{
                .element = try Target.scalarType(shape.element),
                .lanes = shape.lanes,
            }) catch return error.OutOfMemory;
            return self.rememberName(name);
        }

        fn emitLoad(self: *Self, op: MemrefDialect.LoadOp) Error!void {
            const result = op.getResult();
            if (try vectorShape(result.type)) |shape| return self.emitVectorLoad(op, shape);
            const out = try self.freshValueName();
            try self.define(try Target.scalarType(try scalarKind(result.type)), out, "{s}[{s}]", .{
                try self.require(op.getMemref()),
                try self.require(op.getIndex()),
            });
            try self.bind(result, out);
        }

        fn emitVectorLoad(self: *Self, op: MemrefDialect.LoadOp, shape: VectorShape) Error!void {
            const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
            if (info.element != shape.element) return error.InvalidArtifact;
            const memref = try self.require(op.getMemref());
            const index = try self.require(op.getIndex());
            const ty = try self.vectorType(shape);
            const out = try self.freshValueName();
            try self.beginDefinition(ty, out);
            try self.body.writer.print("{s}(", .{ty});
            for (0..shape.lanes) |lane| {
                if (lane != 0) try self.body.writer.writeAll(", ");
                try writeLaneElement(&self.body.writer, memref, index, lane);
            }
            try self.body.writer.writeAll(");\n");
            try self.bind(op.getResult(), out);
        }

        fn emitStore(self: *Self, op: MemrefDialect.StoreOp) Error!void {
            if (try vectorShape(op.getValue().type)) |shape| return self.emitVectorStore(op, shape);
            try self.line("{s}[{s}] = {s};", .{
                try self.require(op.getMemref()),
                try self.require(op.getIndex()),
                try self.require(op.getValue()),
            });
        }

        fn emitVectorStore(self: *Self, op: MemrefDialect.StoreOp, shape: VectorShape) Error!void {
            const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
            if (info.element != shape.element) return error.InvalidArtifact;
            const memref = try self.require(op.getMemref());
            const index = try self.require(op.getIndex());
            const value = try self.require(op.getValue());
            for (0..shape.lanes) |lane| {
                try self.writeIndent();
                try writeLaneElement(&self.body.writer, memref, index, lane);
                try self.body.writer.print(" = {s}.{c};\n", .{ value, components[lane] });
            }
        }

        fn emitConstant(self: *Self, op: ArithDialect.ConstantOp) Error!void {
            const result = op.getResult();
            const kind = try scalarKind(result.type);
            const out = try self.freshValueName();
            if (kind == .bool) {
                const bool_attr = op.op.getAttrAs(ir.Attribute.BoolAttr, "value") orelse return error.InvalidArtifact;
                try self.define("bool", out, "{s}", .{if (bool_attr.getValue()) "true" else "false"});
            } else {
                try Target.emitConstant(self, op, kind, out);
            }
            try self.bind(result, out);
        }

        fn emitSplat(self: *Self, op: *ir.Operation) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const shape = (try vectorShape(result.type)) orelse return error.UnsupportedOperation;
            const input = op.getOperand(0) orelse return error.InvalidArtifact;
            if (try scalarKind(input.type) != shape.element) return error.InvalidArtifact;
            const ty = try self.vectorType(shape);
            const out = try self.freshValueName();
            try self.define(ty, out, "{s}({s})", .{ ty, try self.require(input) });
            try self.bind(result, out);
        }

        fn emitExtract(self: *Self, op: ArithDialect.ExtractOp) Error!void {
            const vector = op.getVector();
            const shape = (try vectorShape(vector.type)) orelse return error.UnsupportedOperation;
            const result = op.getResult();
            if (try scalarKind(result.type) != shape.element) return error.InvalidArtifact;
            const lane = try vectorLane(op.getIndex(), shape.lanes);
            const out = try self.freshValueName();
            try self.define(try Target.scalarType(shape.element), out, "{s}.{c}", .{
                try self.require(vector),
                components[lane],
            });
            try self.bind(result, out);
        }

        fn emitInsert(self: *Self, op: ArithDialect.InsertOp) Error!void {
            const result = op.getResult();
            const shape = (try vectorShape(result.type)) orelse return error.UnsupportedOperation;
            const lane_value = op.getScalar();
            if (try scalarKind(lane_value.type) != shape.element) return error.InvalidArtifact;
            const lane = try vectorLane(op.getIndex(), shape.lanes);
            const source = try self.require(op.getVector());
            const ty = try self.vectorType(shape);
            const out = try self.freshValueName();
            try self.beginDefinition(ty, out);
            try self.body.writer.print("{s}(", .{ty});
            for (0..shape.lanes) |index| {
                if (index != 0) try self.body.writer.writeAll(", ");
                if (index == lane) {
                    try self.body.writer.writeAll(try self.require(lane_value));
                } else {
                    try self.body.writer.print("{s}.{c}", .{ source, components[index] });
                }
            }
            try self.body.writer.writeAll(");\n");
            try self.bind(result, out);
        }

        fn emitBinary(self: *Self, op: *ir.Operation, operator: []const u8) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const kind = try scalarKind(result.type);
            const out = try self.freshValueName();
            const lhs = try self.require(op.operands.items[0].value);
            const rhs = try self.require(op.operands.items[1].value);
            if (kind == .index and (!Target.signed_wraps or std.mem.eql(u8, operator, "/"))) {
                try self.define(Target.int, out, to_int ++ "(" ++ to_uint ++ "({s}) {s} " ++ to_uint ++ "({s}))", .{ lhs, operator, rhs });
                return self.bind(result, out);
            }
            if (!Target.signed_wraps and unpromotedSigned(kind) and canOverflow(operator)) {
                const signed = try Target.scalarType(kind);
                const unsigned = try Target.unsignedType(kind);
                try self.define(signed, out, Target.reinterpret ++ "<{s}>(" ++ Target.reinterpret ++ "<{s}>({s}) {s} " ++ Target.reinterpret ++ "<{s}>({s}))", .{
                    signed, unsigned, lhs, operator, unsigned, rhs,
                });
                return self.bind(result, out);
            }
            if (!Target.signed_wraps and promotedProductOverflows(kind) and std.mem.eql(u8, operator, "*")) {
                const narrow = try Target.scalarType(kind);
                try self.define(narrow, out, "{s}(" ++ Target.uint ++ "({s}) * " ++ Target.uint ++ "({s}))", .{ narrow, lhs, rhs });
                return self.bind(result, out);
            }
            const spelled = if (kind == .bool) Target.boolOperator(operator) else operator;
            try self.define(try Target.scalarType(kind), out, "{s} {s} {s}", .{ lhs, spelled, rhs });
            try self.bind(result, out);
        }

        fn emitPopCount(self: *Self, op: *ir.Operation) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const kind = try scalarKind(result.type);
            const bits = @import("layout.zig").narrowIntegerBits(kind) orelse return self.emitCall1(op, Target.popcount);
            const input = try self.require(op.operands.items[0].value);
            const out = try self.freshValueName();
            const mask = (@as(u32, 1) << bits) - 1;
            try self.define(try Target.scalarType(kind), out, Target.popcount ++ "(" ++ Target.uint ++ "({s}) & {d}u)", .{ input, mask });
            try self.bind(result, out);
        }

        fn emitUmulhi(self: *Self, op: *ir.Operation) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const kind = try scalarKind(result.type);
            const out = try self.freshValueName();
            if (kind == .index) {
                try self.define(Target.int, out, Target.zero_int, .{});
                return self.bind(result, out);
            }
            try Target.emitUmulhi(self, op, kind, out);
            try self.bind(result, out);
        }

        fn emitShift(self: *Self, op: *ir.Operation, operator: []const u8) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const kind = try scalarKind(result.type);
            const out = try self.freshValueName();
            if (kind == .index) return self.emitIndexShift(op, out, operator);
            const lhs = try self.require(op.operands.items[0].value);
            const rhs = try self.require(op.operands.items[1].value);
            if (!Target.signed_wraps and std.mem.eql(u8, operator, "<<") and dialects.arith.scalarKindIsSignedInteger(kind)) {
                const signed = try Target.scalarType(kind);
                const unsigned = try Target.unsignedType(kind);
                try self.define(signed, out, Target.reinterpret ++ "<{s}>({s}(" ++ Target.reinterpret ++ "<{s}>({s}) << " ++ Target.shift_count ++ "))", .{
                    signed, unsigned, unsigned, lhs, rhs,
                });
                return self.bind(result, out);
            }
            try self.define(try Target.scalarType(kind), out, "{s} {s} " ++ Target.shift_count, .{ lhs, operator, rhs });
            try self.bind(result, out);
        }

        fn emitIndexShift(self: *Self, op: *ir.Operation, out: []const u8, operator: []const u8) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            try self.define(Target.int, out, Target.index_shift_format, .{
                .lhs = try self.require(op.operands.items[0].value),
                .operator = operator,
                .rhs = try self.require(op.operands.items[1].value),
            });
            return self.bind(result, out);
        }

        fn emitUnsignedShiftRight(self: *Self, op: *ir.Operation) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const kind = try scalarKind(result.type);
            const out = try self.freshValueName();
            if (kind == .index) return self.emitIndexShift(op, out, ">>");
            try Target.emitUnsignedShiftRight(
                self,
                kind,
                out,
                try self.require(op.operands.items[0].value),
                try self.require(op.operands.items[1].value),
            );
            try self.bind(result, out);
        }

        fn emitMinMax(self: *Self, op: *ir.Operation, function_name: []const u8) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            if (try scalarKind(result.type) != .index) return self.emitCall2(op, function_name);
            const out = try self.freshValueName();
            try self.define(Target.int, out, to_int ++ "({s}(" ++ to_uint ++ "({s}), " ++ to_uint ++ "({s})))", .{
                function_name,
                try self.require(op.operands.items[0].value),
                try self.require(op.operands.items[1].value),
            });
            return self.bind(result, out);
        }

        pub fn emitExactExtreme(self: *Self, encoding: FloatEncoding, which: Extreme, lhs: []const u8, rhs: []const u8) Error![]const u8 {
            const boolean = try Target.scalarType(.bool);
            const x = try self.orderedFloat(encoding, lhs);
            const y = try self.orderedFloat(encoding, rhs);
            const first, const second = switch (which) {
                .min => .{ x.bits, y.bits },
                .max => .{ y.bits, x.bits },
            };
            const ordered = try self.freshValueName();
            try self.define(boolean, ordered, "{s} <= {s}", .{ x.key, y.key });
            const both_nan = try self.freshValueName();
            try self.define(boolean, both_nan, "{s} && {s}", .{ x.nan, y.nan });
            const canonical = try self.freshValueName();
            try self.define(encoding.bits, canonical, "{s}(0x{X}u)", .{ encoding.bits, encoding.nan });
            var chosen = try self.selectBits(encoding, ordered, first, second);
            chosen = try self.selectBits(encoding, y.nan, x.bits, chosen);
            chosen = try self.selectBits(encoding, x.nan, y.bits, chosen);
            chosen = try self.selectBits(encoding, both_nan, canonical, chosen);
            const out = try self.freshValueName();
            try self.define(encoding.float, out, Target.reinterpret ++ "<{s}>({s})", .{ encoding.float, chosen });
            return out;
        }

        const OrderedFloat = struct { bits: []const u8, nan: []const u8, key: []const u8 };

        fn orderedFloat(self: *Self, encoding: FloatEncoding, value: []const u8) Error!OrderedFloat {
            const bits = try self.freshValueName();
            try self.define(encoding.bits, bits, Target.reinterpret ++ "<{s}>({s})", .{ encoding.bits, value });
            const nan = try self.freshValueName();
            try self.define(try Target.scalarType(.bool), nan, "({s} & {s}(0x{X}u)) > {s}(0x{X}u)", .{
                bits, encoding.bits, encoding.magnitude, encoding.bits, encoding.inf,
            });
            const key = try self.freshValueName();
            try self.define(encoding.bits, key, "{s} ^ ({s}(0u - ({s} >> {d}u)) | {s}(0x{X}u))", .{
                bits, encoding.bits, bits, encoding.shift, encoding.bits, encoding.sign,
            });
            return .{ .bits = bits, .nan = nan, .key = key };
        }

        fn selectBits(self: *Self, encoding: FloatEncoding, condition: []const u8, yes: []const u8, no: []const u8) Error![]const u8 {
            const out = try self.freshValueName();
            try self.define(encoding.bits, out, Target.select_format, .{ .condition = condition, .yes = yes, .no = no });
            return out;
        }

        fn emitAbs(self: *Self, op: *ir.Operation) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            if (try scalarKind(result.type) != .index) return self.emitCall1(op, "abs");
            return self.bind(result, try self.require(op.operands.items[0].value));
        }

        fn emitNegate(self: *Self, op: *ir.Operation) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const kind = try scalarKind(result.type);
            if (kind == .u32 and !Target.negates_unsigned) return error.UnsupportedOperation;
            const out = try self.freshValueName();
            const input = try self.require(op.operands.items[0].value);
            if (kind == .index and !Target.signed_wraps) {
                try self.define(Target.int, out, to_int ++ "(0u - " ++ to_uint ++ "({s}))", .{input});
                return self.bind(result, out);
            }
            if (!Target.signed_wraps and unpromotedSigned(kind)) {
                const signed = try Target.scalarType(kind);
                const unsigned = try Target.unsignedType(kind);
                try self.define(signed, out, Target.reinterpret ++ "<{s}>({s}(0) - " ++ Target.reinterpret ++ "<{s}>({s}))", .{
                    signed, unsigned, unsigned, input,
                });
                return self.bind(result, out);
            }
            try self.define(try Target.scalarType(kind), out, "-{s}", .{input});
            try self.bind(result, out);
        }

        fn emitNot(self: *Self, op: *ir.Operation) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const kind = try scalarKind(result.type);
            const operator = switch (kind) {
                .bool => "!",
                .index, .i8, .i16, .u8, .u16, .i32, .u32, .i64, .u64 => "~",
                else => return error.UnsupportedOperation,
            };
            const out = try self.freshValueName();
            try self.define(try Target.scalarType(kind), out, "{s}{s}", .{
                operator,
                try self.require(op.operands.items[0].value),
            });
            try self.bind(result, out);
        }

        pub fn emitCall1(self: *Self, op: *ir.Operation, function_name: []const u8) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const out = try self.freshValueName();
            try self.define(try Target.scalarType(try scalarKind(result.type)), out, "{s}({s})", .{
                function_name,
                try self.require(op.operands.items[0].value),
            });
            try self.bind(result, out);
        }

        fn emitCall2(self: *Self, op: *ir.Operation, function_name: []const u8) Error!void {
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const out = try self.freshValueName();
            try self.define(try Target.scalarType(try scalarKind(result.type)), out, "{s}({s}, {s})", .{
                function_name,
                try self.require(op.operands.items[0].value),
                try self.require(op.operands.items[1].value),
            });
            try self.bind(result, out);
        }

        fn emitFma(self: *Self, op: ArithDialect.FmaOp) Error!void {
            const result = op.getResult();
            const out = try self.freshValueName();
            try self.define(try Target.scalarType(try scalarKind(result.type)), out, "fma({s}, {s}, {s})", .{
                try self.require(op.getA()),
                try self.require(op.getB()),
                try self.require(op.getC()),
            });
            try self.bind(result, out);
        }

        fn emitCompare(self: *Self, op: ArithDialect.CmpOp) Error!void {
            const out = try self.freshValueName();
            const predicate = op.getPredicate() orelse return error.InvalidArtifact;
            const lhs = op.op.getOperand(0).?;
            const rhs = op.op.getOperand(1).?;
            const scalar = try scalarKind(lhs.type);
            if (dialects.arith.predicate.unsignedOrder(predicate, scalar)) |unsigned| {
                const target = try Target.orderType(scalar, unsigned);
                const reinterpreted = Target.reinterpret ++ "<{s}>({s})";
                try self.define("bool", out, reinterpreted ++ " {s} " ++ reinterpreted, .{
                    target,
                    try self.require(lhs),
                    comparisonOperator(predicate),
                    target,
                    try self.require(rhs),
                });
                return self.bind(op.getResult(), out);
            }
            try self.define("bool", out, "{s} {s} {s}", .{
                try self.require(lhs),
                comparisonOperator(predicate),
                try self.require(rhs),
            });
            try self.bind(op.getResult(), out);
        }

        fn emitSelect(self: *Self, op: ArithDialect.SelectOp) Error!void {
            const result = op.getResult();
            const out = try self.freshValueName();
            try self.define(try Target.scalarType(try scalarKind(result.type)), out, Target.select_format, .{
                .condition = try self.require(op.getCondition()),
                .yes = try self.require(op.getTrueValue()),
                .no = try self.require(op.getFalseValue()),
            });
            try self.bind(result, out);
        }

        fn emitCast(self: *Self, op: ArithDialect.CastOp) Error!void {
            const result = op.getResult();
            const out = try self.freshValueName();
            const target = try scalarKind(result.type);
            const source = try scalarKind(op.getInput().type);
            const ty = try Target.scalarType(target);
            const input = try self.require(op.getInput());
            if (target == .index) {
                try self.define(Target.int, out, to_int ++ "(" ++ Target.uint ++ "({s}))", .{input});
            } else if (source == .index) {
                try self.define(ty, out, "{s}(" ++ to_uint ++ "({s}))", .{ ty, input });
            } else {
                try self.define(ty, out, "{s}({s})", .{ ty, input });
            }
            try self.bind(result, out);
        }

        fn emitBitcast(self: *Self, op: ArithDialect.BitcastOp) Error!void {
            const result = op.getResult();
            const out = try self.freshValueName();
            const ty = try Target.scalarType(try scalarKind(result.type));
            try self.define(ty, out, Target.reinterpret ++ "<{s}>({s})", .{ ty, try self.require(op.getInput()) });
            try self.bind(result, out);
        }

        pub fn malformedControl(_: *Self) Error {
            return error.InvalidArtifact;
        }

        fn emitArm(self: *Self, arm: *control.Arm, targets: []const []const u8) Error!void {
            while (arm.body.next()) |op| try self.emitOperation(op);
            try self.moveTuple(targets, arm.yielded);
        }

        const IfState = struct {
            names: [][]const u8,

            pub fn deinit(self: *IfState, allocator: Allocator) void {
                allocator.free(self.names);
            }
        };

        pub fn beginIf(self: *Self, op: ScfDialect.IfOp, plan: *const control.If) Error!IfState {
            const names = self.allocator.alloc([]const u8, op.getNumResults()) catch return error.OutOfMemory;
            errdefer self.allocator.free(names);
            for (op.op.results.items, names) |*result, *name| {
                name.* = try self.freshLoopName();
                try self.declare(try Target.scalarType(try scalarKind(result.type)), name.*);
                try self.body.writer.writeAll(";\n");
            }
            try self.line("if ({s}) {{", .{try self.require(plan.condition)});
            self.indent += 1;
            return .{ .names = names };
        }

        pub fn emitIfArm(self: *Self, state: *IfState, _: control.IfBranch, arm: *control.Arm) Error!void {
            try self.emitArm(arm, state.names);
            self.indent -= 1;
        }

        pub fn beginElse(self: *Self, _: *IfState) Error!void {
            try self.line("}} else {{", .{});
            self.indent += 1;
        }

        pub fn endIf(self: *Self, op: ScfDialect.IfOp, _: *const control.If, state: *IfState) Error!void {
            try self.line("}}", .{});
            for (op.op.results.items, state.names) |*result, name| try self.bind(result, name);
        }

        const WhileState = struct {
            carries: [][]const u8,
            exits: [][]const u8,

            pub fn deinit(self: *WhileState, allocator: Allocator) void {
                allocator.free(self.exits);
                allocator.free(self.carries);
            }
        };

        pub fn beginWhile(self: *Self, _: ScfDialect.WhileOp, plan: *const control.While) Error!WhileState {
            const carries = self.allocator.alloc([]const u8, plan.inits.len) catch return error.OutOfMemory;
            errdefer self.allocator.free(carries);
            const exits = self.allocator.alloc([]const u8, plan.inits.len) catch return error.OutOfMemory;
            errdefer self.allocator.free(exits);
            for (plan.inits, plan.before_arguments, carries, exits) |initial, argument, *carry, *exit| {
                const ty = try Target.scalarType(try scalarKind(initial.type));
                carry.* = try self.freshLoopName();
                try self.declare(ty, carry.*);
                try self.body.writer.print(" = {s};\n", .{try self.require(initial)});
                exit.* = try self.freshLoopName();
                try self.declare(ty, exit.*);
                try self.body.writer.writeAll(";\n");
                try self.bind(argument, carry.*);
            }
            self.while_depth += 1;
            try self.line(Target.loop_header ++ " {{", .{});
            self.indent += 1;
            return .{ .carries = carries, .exits = exits };
        }

        pub fn emitWhileBefore(self: *Self, state: *WhileState, plan: *control.While) Error!void {
            errdefer self.while_depth -= 1;
            while (plan.before.next()) |before_op| try self.emitOperation(before_op);
            try self.line("if (!({s})) {{", .{try self.require(plan.condition)});
            self.indent += 1;
            try self.moveTuple(state.exits, plan.exits);
            try self.line("break;", .{});
            self.indent -= 1;
            try self.line("}}", .{});
            for (plan.exits, plan.after_arguments) |value, argument| {
                try self.bind(argument, try self.require(value));
            }
        }

        pub fn emitWhileAfter(self: *Self, state: *WhileState, plan: *control.While) Error!void {
            errdefer self.while_depth -= 1;
            try self.emitArm(&plan.after, state.carries);
            self.indent -= 1;
            try self.line("}}", .{});
            self.while_depth -= 1;
        }

        pub fn endWhile(self: *Self, op: ScfDialect.WhileOp, _: *const control.While, state: *WhileState) Error!void {
            for (op.op.results.items, state.exits) |*result, exit| try self.bind(result, exit);
        }

        const ForState = struct {
            accumulators: [][]const u8,

            pub fn deinit(self: *ForState, allocator: Allocator) void {
                allocator.free(self.accumulators);
            }
        };

        pub fn beginFor(self: *Self, op: ScfDialect.ForOp, plan: *const control.For) Error!ForState {
            const accumulators = self.allocator.alloc([]const u8, plan.inits.len) catch return error.OutOfMemory;
            errdefer self.allocator.free(accumulators);
            for (plan.inits, plan.carried, accumulators) |initial, carried, *name| {
                name.* = try self.freshLoopName();
                try self.declare(try Target.scalarType(try scalarKind(initial.type)), name.*);
                try self.body.writer.print(" = {s};\n", .{try self.require(initial)});
                try self.bind(carried, name.*);
            }
            const iv_name = try self.freshLoopName();
            try self.bind(plan.induction, iv_name);
            const header = .{
                .iv = iv_name,
                .lower = try self.require(op.getLowerBound()),
                .upper = try self.require(op.getUpperBound()),
                .step = try self.require(op.getStep()),
            };
            if (try scalarKind(plan.induction.type) == .index) {
                try self.line(Target.index_for_format, header);
            } else {
                try self.line(Target.for_format, header);
            }
            self.indent += 1;
            return .{ .accumulators = accumulators };
        }

        pub fn emitForBody(self: *Self, state: *ForState, body: *control.Arm) Error!void {
            try self.emitArm(body, state.accumulators);
            self.indent -= 1;
        }

        pub fn endFor(self: *Self, op: ScfDialect.ForOp, _: *const control.For, state: *ForState) Error!void {
            try self.line("}}", .{});
            for (op.op.results.items, state.accumulators) |*result, name| try self.bind(result, name);
        }

        const TupleSink = struct {
            emitter: *Self,

            pub fn same(_: TupleSink, a: []const u8, b: []const u8) bool {
                return std.mem.eql(u8, a, b);
            }

            pub fn saved(self: TupleSink, value: []const u8) Error![]const u8 {
                const name = try self.emitter.freshLoopName();
                try self.emitter.line(Target.saved_prefix ++ "{s} = {s};", .{ name, value });
                return name;
            }

            pub fn copy(self: TupleSink, to: []const u8, from: []const u8) Error!void {
                try self.emitter.line("{s} = {s};", .{ to, from });
            }
        };

        fn moveTuple(self: *Self, targets: []const []const u8, values: []const *ir.Value) Error!void {
            if (values.len != targets.len) return error.InvalidArtifact;
            const sources = self.allocator.alloc([]const u8, values.len) catch return error.OutOfMemory;
            defer self.allocator.free(sources);
            for (values, sources) |value, *source| source.* = try self.require(value);
            return copies.assign([]const u8, self.allocator, TupleSink{ .emitter = self }, targets, sources);
        }

        pub fn freshValueName(self: *Self) abi.Error![]const u8 {
            const index = self.next_value;
            self.next_value += 1;
            const name = std.fmt.allocPrint(self.allocator, "v{d}", .{index}) catch return error.OutOfMemory;
            return self.rememberName(name);
        }

        fn freshLoopName(self: *Self) abi.Error![]const u8 {
            const index = self.next_loop;
            self.next_loop += 1;
            const name = std.fmt.allocPrint(self.allocator, "l{d}", .{index}) catch return error.OutOfMemory;
            return self.rememberName(name);
        }

        fn freshSharedName(self: *Self) abi.Error![]const u8 {
            const index = self.next_shared;
            self.next_shared += 1;
            const name = std.fmt.allocPrint(self.allocator, "shared{d}", .{index}) catch return error.OutOfMemory;
            return self.rememberName(name);
        }

        pub fn rememberAndBind(self: *Self, value: *const ir.Value, name: []u8) abi.Error!void {
            const owned = try self.rememberName(name);
            try self.bind(value, owned);
        }

        pub fn rememberName(self: *Self, name: []u8) abi.Error![]const u8 {
            self.names.append(self.allocator, name) catch {
                self.allocator.free(name);
                return error.OutOfMemory;
            };
            return name;
        }

        pub fn bind(self: *Self, value: *const ir.Value, name: []const u8) abi.Error!void {
            self.values.put(self.allocator, value, name) catch return error.OutOfMemory;
        }

        pub fn require(self: *Self, value: *const ir.Value) abi.Error![]const u8 {
            return self.values.get(value) orelse error.InvalidArtifact;
        }

        fn writeIndent(self: *Self) std.Io.Writer.Error!void {
            for (0..self.indent) |_| try self.body.writer.writeAll("    ");
        }

        pub fn line(self: *Self, comptime fmt: []const u8, args: anytype) std.Io.Writer.Error!void {
            try self.writeIndent();
            try self.body.writer.print(fmt, args);
            try self.body.writer.writeByte('\n');
        }

        fn beginDefinition(self: *Self, ty: []const u8, name: []const u8) std.Io.Writer.Error!void {
            try self.writeIndent();
            try self.body.writer.print(Target.define_format, .{ .ty = ty, .name = name });
        }

        pub fn define(self: *Self, ty: []const u8, name: []const u8, comptime fmt: []const u8, args: anytype) std.Io.Writer.Error!void {
            try self.beginDefinition(ty, name);
            try self.body.writer.print(fmt ++ ";\n", args);
        }

        fn declare(self: *Self, ty: []const u8, name: []const u8) std.Io.Writer.Error!void {
            try self.writeIndent();
            try self.body.writer.print(Target.variable_format, .{ .ty = ty, .name = name });
        }
    };
}
