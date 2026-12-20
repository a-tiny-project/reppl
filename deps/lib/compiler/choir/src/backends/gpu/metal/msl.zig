const std = @import("std");
const abi = @import("gpu_abi");
const choir_pkg = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
    pub const passes = @import("passes");
};

const gpu = @import("dialects").gpu;
const calls = @import("../calls.zig");
const control = @import("../control.zig");
const subgroup = @import("../subgroup.zig");
const text = @import("../text.zig");

const ir = choir_pkg.ir;
const dialects = choir_pkg.dialects;

const Allocator = std.mem.Allocator;
const ArithDialect = dialects.ArithDialect;
const AtomicRmwKind = dialects.AtomicRmwKind;
const BuiltinDialect = dialects.BuiltinDialect;
const FuncDialect = dialects.FuncDialect;
const GpuDialect = gpu.GpuDialect;
const MemrefDialect = dialects.MemrefDialect;
const Stage = gpu.Stage;
const max_locations = gpu.stage.max_locations;

const ScalarKind = text.ScalarKind;
const components = text.components;
const dimName = text.dimName;
const floatBits = text.floatBits;
const memrefInfo = text.memrefInfo;
const scalarKind = text.scalarKind;

const EmitError = RenderError || std.Io.Writer.Error;

pub const RenderError = abi.Error || gpu.stage.MemoryError || calls.SignatureError || calls.DepthError;

const Emitter = text.Emitter(Target);

const Target = struct {
    pub const Error = RenderError;
    pub const reinterpret = "as_type";
    pub const int = "int";
    pub const uint = "uint";
    pub const define_format = "const {[ty]s} {[name]s} = ";
    pub const variable_format = "{[ty]s} {[name]s}";
    pub const vector_format = "{[element]s}{[lanes]d}";
    pub const select_format = "{[condition]s} ? {[yes]s} : {[no]s}";
    pub const index_shift_format = "as_type<uint>({[rhs]s}) < 32u ? as_type<int>(as_type<uint>({[lhs]s}) {[operator]s} as_type<uint>({[rhs]s})) : 0";
    pub const for_format = "for (int {[iv]s} = {[lower]s}; {[iv]s} < {[upper]s}; {[iv]s} += {[step]s}) {{";
    pub const index_for_format = "for (int {[iv]s} = {[lower]s}; as_type<uint>({[iv]s}) < as_type<uint>({[upper]s}); {[iv]s} = as_type<int>(as_type<uint>({[iv]s}) + as_type<uint>({[step]s}))) {{";
    pub const loop_header = "while (true)";
    pub const saved_prefix = "const auto ";
    pub const zero_int = "0";
    pub const popcount = "popcount";
    pub const shift_count = "{s}";
    pub const signed_wraps = false;
    pub const negates_unsigned = true;
    pub const global_id = "choir_thread_position_in_grid";
    pub const thread_id = "choir_thread_position_in_threadgroup";
    pub const block_id = "choir_threadgroup_position_in_grid";
    pub const scalarType = mslScalarType;
    pub const unsignedType = mslUnsignedScalarType;

    pub const State = struct {
        stage: ?Stage = null,
        interface: StageInterface = .{},
        return_statement: []const u8 = "return;",

        pub fn init(_: Allocator) State {
            return .{};
        }

        pub fn deinit(_: *State) void {}
    };

    pub fn boolOperator(operator: []const u8) []const u8 {
        return operator;
    }

    pub fn orderType(scalar: ScalarKind, unsigned: bool) abi.Error![]const u8 {
        return switch (scalar) {
            .i8, .u8 => if (unsigned) "uchar" else "char",
            .i16, .u16 => if (unsigned) "ushort" else "short",
            .index, .i32, .u32 => if (unsigned) "uint" else "int",
            .i64, .u64 => if (unsigned) "ulong" else "long",
            else => error.UnsupportedOperation,
        };
    }

    pub fn sharedArray(self: *Emitter, element: ScalarKind, out: []const u8, size: u64) EmitError!void {
        try self.line("threadgroup {s} {s}[{d}];", .{ try mslScalarType(element), out, size });
    }

    pub fn operation(self: *Emitter, op: *ir.Operation) EmitError!bool {
        const name = op.name.name;
        if (!gpu.stage.admits(self.state.stage, name)) return error.UnsupportedOperation;
        if (self.state.stage != null) {
            const memref_prefix = MemrefDialect.name ++ ".";
            if (std.mem.startsWith(u8, name, memref_prefix) and
                !std.mem.eql(u8, name, MemrefDialect.AllocaOp.operation_name) and
                !std.mem.eql(u8, name, MemrefDialect.LoadOp.operation_name) and
                !std.mem.eql(u8, name, MemrefDialect.StoreOp.operation_name)) return error.UnsupportedOperation;
            if (std.mem.eql(u8, name, MemrefDialect.LoadOp.operation_name)) try requireLocal((MemrefDialect.LoadOp{ .op = op }).getMemref());
            if (std.mem.eql(u8, name, MemrefDialect.StoreOp.operation_name)) try requireLocal((MemrefDialect.StoreOp{ .op = op }).getMemref());
            if (try emitStageOperation(self, op)) return true;
        }
        if (std.mem.eql(u8, name, FuncDialect.ReturnOp.operation_name)) {
            if (self.state.stage != null) {
                try self.line("{s}", .{self.state.return_statement});
            } else if (op.getNumOperands() == 0) {
                try self.line("return;", .{});
            } else if (op.getNumOperands() == 1) {
                try self.line("return {s};", .{try self.require(op.getOperandValues()[0])});
            } else return error.UnsupportedOperation;
        } else if (std.mem.eql(u8, name, FuncDialect.CallOp.operation_name)) {
            try emitCall(self, FuncDialect.CallOp{ .op = op });
        } else if (std.mem.eql(u8, name, GpuDialect.BlockDimOp.operation_name)) {
            try self.emitRegister(op, (GpuDialect.BlockDimOp{ .op = op }).getDimension(), "choir_threads_per_threadgroup");
        } else if (std.mem.eql(u8, name, GpuDialect.GridDimOp.operation_name)) {
            const wrapped = GpuDialect.GridDimOp{ .op = op };
            try emitGridDimRegister(self, op, wrapped.getDimension() orelse return error.InvalidArtifact);
        } else if (std.mem.eql(u8, name, GpuDialect.LaneIdOp.operation_name)) {
            try emitGpuScalarRegister(self, op, "choir_thread_index_in_simdgroup");
        } else if (std.mem.eql(u8, name, GpuDialect.WarpIdOp.operation_name)) {
            try emitGpuScalarRegister(self, op, "choir_simdgroup_index_in_threadgroup");
        } else if (std.mem.eql(u8, name, GpuDialect.BarrierOp.operation_name)) {
            try emitBarrier(self, GpuDialect.BarrierOp{ .op = op });
        } else if (std.mem.eql(u8, name, GpuDialect.WarpReduceOp.operation_name)) {
            try emitWarpReduce(self, GpuDialect.WarpReduceOp{ .op = op });
        } else if (std.mem.eql(u8, name, GpuDialect.WarpScanOp.operation_name)) {
            try emitWarpScan(self, GpuDialect.WarpScanOp{ .op = op });
        } else if (std.mem.eql(u8, name, MemrefDialect.AllocaOp.operation_name)) {
            try emitAlloca(self, MemrefDialect.AllocaOp{ .op = op });
        } else if (std.mem.eql(u8, name, MemrefDialect.AtomicRmwOp.operation_name)) {
            try emitAtomicRmw(self, MemrefDialect.AtomicRmwOp{ .op = op });
        } else if (std.mem.eql(u8, name, MemrefDialect.AtomicCasOp.operation_name)) {
            try emitAtomicCas(self, MemrefDialect.AtomicCasOp{ .op = op });
        } else if (std.mem.eql(u8, name, ArithDialect.RemOp.operation_name)) {
            try emitRemainder(self, op);
        } else if (std.mem.eql(u8, name, ArithDialect.MaxOp.operation_name)) {
            return emitFloatExtreme(self, op, .max);
        } else if (std.mem.eql(u8, name, ArithDialect.MinOp.operation_name)) {
            return emitFloatExtreme(self, op, .min);
        } else {
            return false;
        }
        return true;
    }

    pub fn emitConstant(self: *Emitter, op: ArithDialect.ConstantOp, kind: ScalarKind, out: []const u8) EmitError!void {
        switch (kind) {
            .index => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                if (value < 0) return error.UnsupportedOperation;
                try self.define("int", out, "int({d})", .{value});
            },
            .u8, .u16, .u32 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                if (value < 0) return error.UnsupportedOperation;
                const ty = try mslScalarType(kind);
                try self.define(ty, out, "{s}({d})", .{ ty, value });
            },
            .i8, .i16, .i32 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                const ty = try mslScalarType(kind);
                try self.define(ty, out, "{s}({d})", .{ ty, value });
            },
            .i64 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                if (value == std.math.minInt(i64)) {
                    try self.define("long", out, "long(-9223372036854775807 - 1)", .{});
                } else {
                    try self.define("long", out, "long({d})", .{value});
                }
            },
            .u64 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                try self.define("ulong", out, "ulong({d}ul)", .{@as(u64, @bitCast(value))});
            },
            .f16 => {
                const value = op.getFloatValue() orelse return error.InvalidArtifact;
                try self.define("half", out, "half(as_type<float>(0x{X:0>8}u))", .{floatBits(value)});
            },
            .f32 => {
                const value = op.getFloatValue() orelse return error.InvalidArtifact;
                try self.define("float", out, "as_type<float>(0x{X:0>8}u)", .{floatBits(value)});
            },
            .bool, .bf16, .f64 => return error.UnsupportedOperation,
        }
    }

    pub fn emitUmulhi(self: *Emitter, op: *ir.Operation, kind: ScalarKind, out: []const u8) EmitError!void {
        const signed_type = try mslScalarType(kind);
        const unsigned_type = try mslUnsignedScalarType(kind);
        try self.define(signed_type, out, "as_type<{s}>(mulhi(as_type<{s}>({s}), as_type<{s}>({s})))", .{
            signed_type,
            unsigned_type,
            try self.require(op.operands.items[0].value),
            unsigned_type,
            try self.require(op.operands.items[1].value),
        });
    }

    pub fn emitUnsignedShiftRight(self: *Emitter, kind: ScalarKind, out: []const u8, lhs: []const u8, rhs: []const u8) EmitError!void {
        const signed_type = try mslScalarType(kind);
        const unsigned_type = try mslUnsignedScalarType(kind);
        try self.define(signed_type, out, "as_type<{s}>({s}(as_type<{s}>({s}) >> as_type<{s}>({s})))", .{
            signed_type, unsigned_type, unsigned_type, lhs, unsigned_type, rhs,
        });
    }

    pub fn emitRound(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try scalarKind(result.type);
        const out = try self.freshValueName();
        const absolute = try self.freshValueName();
        const truncated = try self.freshValueName();
        const magnitude = try self.freshValueName();
        const sign = try self.freshValueName();
        const bits = try self.freshValueName();
        const float_type, const bits_type, const sign_mask, const magnitude_mask = switch (kind) {
            .f16 => .{ "half", "ushort", "ushort(0x8000)", "ushort(0x7fff)" },
            .f32 => .{ "float", "uint", "0x80000000u", "0x7fffffffu" },
            else => return error.UnsupportedOperation,
        };
        try self.line("const {s} {s} = abs({s});", .{ float_type, absolute, input });
        try self.line("const {s} {s} = trunc({s});", .{ float_type, truncated, absolute });
        try self.line("const {s} {s} = {s} + ((({s} - {s}) >= {s}(0.5)) ? {s}(1.0) : {s}(0.0));", .{
            float_type, magnitude,  truncated,  absolute, truncated,
            float_type, float_type, float_type,
        });
        try self.line("const {s} {s} = as_type<{s}>({s}) & {s};", .{ bits_type, sign, bits_type, input, sign_mask });
        try self.line("const {s} {s} = (as_type<{s}>({s}) & {s}) | {s};", .{
            bits_type, bits, bits_type, magnitude, magnitude_mask, sign,
        });
        try self.line("const {s} {s} = as_type<{s}>({s});", .{ float_type, out, float_type, bits });
        try self.bind(result, out);
    }
};

fn requireLocal(memref: *const ir.Value) abi.Error!void {
    const info = memrefInfo(memref.type) orelse return error.InvalidArtifact;
    if (info.addr_space != .local) return error.UnsupportedOperation;
}

fn emitFloatExtreme(self: *Emitter, op: *ir.Operation, which: text.Extreme) EmitError!bool {
    const result = op.getResult(0) orelse return error.InvalidArtifact;
    const layout = floatBitsLayout(try scalarKind(result.type)) orelse return false;
    const out = try self.emitExactExtreme(
        layout.encoding,
        which,
        try self.require(op.getOperand(0) orelse return error.InvalidArtifact),
        try self.require(op.getOperand(1) orelse return error.InvalidArtifact),
    );
    try self.bind(result, out);
    return true;
}

pub const max_texture_bindings = abi.metal.max_texture_bindings;
pub const max_uniform_bindings = abi.metal.max_uniform_bindings;
pub const uniform_buffer_base = abi.metal.uniform_buffer_base;
pub const push_buffer = abi.metal.push_buffer;

pub const RenderEntries = struct {
    vertex: []const u8,
    fragment: []const u8,
};

const Direction = enum { input, output };

const Slot = struct {
    kind: ScalarKind,
    width: u32,
};

pub fn emitMslRender(
    result_allocator: Allocator,
    module: *ir.Operation,
    entries: RenderEntries,
    refusal: ?*abi.Refusal,
) RenderError![]u8 {
    return emitMslRenderRecording(result_allocator, module, entries, refusal, null);
}

fn recordMslCause(cause: ?*?choir_pkg.passes.PassCause, op: ?*ir.Operation, err: anyerror, message: []const u8) void {
    const slot = cause orelse return;
    if (slot.* == null) {
        slot.* = choir_pkg.passes.PassCause.of(.{
            .err = err,
            .operation = op,
            .message = message,
        });
    }
}

pub fn emitMslRenderRecording(
    result_allocator: Allocator,
    module: *ir.Operation,
    entries: RenderEntries,
    refusal: ?*abi.Refusal,
    cause: ?*?@import("passes").PassCause,
) RenderError![]u8 {
    if (cause) |slot| slot.* = null;
    var refused_helper: []const u8 = "";
    var plan = calls.Plan.init(result_allocator, module, &refused_helper) catch |err| {
        if (refused_helper.len > 0) {
            var buf: [160]u8 = undefined;
            const msg = std.fmt.bufPrint(&buf, "{s}: helper {s}", .{ @errorName(err), refused_helper }) catch @errorName(err);
            recordMslCause(cause, module, err, msg);
        } else {
            recordMslCause(cause, module, err, @errorName(err));
        }
        return err;
    };
    defer plan.deinit();
    try @import("../root.zig").numerics.requireModule(
        result_allocator,
        .metal,
        module,
        .{},
        refusal,
        &plan,
    );
    try @import("../root.zig").requirements.enterRecording(module, .msl_render, cause);
    var out = std.Io.Writer.Allocating.init(result_allocator);
    errdefer out.deinit();
    const stages = [_]struct { name: []const u8, stage: Stage }{
        .{ .name = entries.vertex, .stage = .vertex },
        .{ .name = entries.fragment, .stage = .fragment },
    };
    writeHeader(&out.writer) catch return error.OutOfMemory;
    writeHelpers(&out.writer, result_allocator, module, &plan) catch |err| switch (err) {
        error.WriteFailed => return error.OutOfMemory,
        else => |other| {
            recordMslCause(cause, module, other, @errorName(other));
            return other;
        },
    };
    for (stages, 0..) |entry, index| {
        if (index > 0) out.writer.writeByte('\n') catch return error.OutOfMemory;
        var emitter = Emitter.init(result_allocator, entry.name, module);
        defer emitter.deinit();
        emitStage(&emitter, &out.writer, entry.stage) catch |err| switch (err) {
            error.WriteFailed => return error.OutOfMemory,
            else => |other| {
                recordMslCause(cause, module, other, @errorName(other));
                return other;
            },
        };
    }
    return out.toOwnedSlice() catch return error.OutOfMemory;
}

fn writeHelpers(writer: *std.Io.Writer, allocator: Allocator, module: *ir.Operation, plan: *const calls.Plan) EmitError!void {
    for (plan.helpers.items) |func| {
        const name = (FuncDialect.FuncOp{ .op = func }).getName() orelse return error.InvalidArtifact;
        var emitter = Emitter.init(allocator, name, module);
        defer emitter.deinit();
        try emitHelperSource(&emitter, writer, FuncDialect.FuncOp{ .op = func });
        try writer.writeByte('\n');
    }
}

const StageInterface = struct {
    inputs: [max_locations]?Slot = @splat(null),
    outputs: [max_locations]?Slot = @splat(null),
    frag_coord: bool = false,
    vertex_id: bool = false,
    instance_id: bool = false,
    front_facing: bool = false,
    textures: std.StaticBitSet(max_texture_bindings) = .empty,
    push: bool = false,
    uniforms: std.StaticBitSet(max_uniform_bindings) = .empty,

    fn record(
        self: *StageInterface,
        direction: Direction,
        location: u32,
        slot: Slot,
    ) abi.Error!void {
        if (location >= max_locations) return error.InvalidArtifact;
        const slots = switch (direction) {
            .input => &self.inputs,
            .output => &self.outputs,
        };
        if (slots[location]) |existing| {
            if (existing.kind != slot.kind) return error.InvalidArtifact;
            if (existing.width != slot.width) return error.InvalidArtifact;
        }
        slots[location] = slot;
    }

    fn count(slots: []const ?Slot) usize {
        var total: usize = 0;
        for (slots) |slot| total += @intFromBool(slot != null);
        return total;
    }

    fn hasInput(self: *const StageInterface) bool {
        return count(&self.inputs) > 0 or self.frag_coord;
    }
};
fn memberPrefix(stage: Stage, direction: Direction) []const u8 {
    return switch (stage) {
        .vertex => if (direction == .input) "a" else "l",
        .fragment => if (direction == .input) "l" else "c",
    };
}

fn widthSuffix(width: u32) []const u8 {
    return switch (width) {
        1 => "",
        2 => "2",
        3 => "3",
        4 => "4",
        else => unreachable,
    };
}

fn interfaceKind(typ: ir.Type) abi.Error!ScalarKind {
    const kind = try scalarKind(typ);
    return switch (kind) {
        .f32, .i32, .u32 => kind,
        else => error.UnsupportedOperation,
    };
}

fn blockReadKind(op: *ir.Operation) abi.Error!ScalarKind {
    const kind = try interfaceKind(op.getResult(0).?.type);
    for (0..op.getNumResults()) |index| {
        if (try interfaceKind(op.getResult(index).?.type) != kind) return error.InvalidArtifact;
    }
    return kind;
}

pub fn emitMsl(
    result_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusal: ?*abi.Refusal,
) abi.Error![]u8 {
    return emitMslRecording(result_allocator, result_allocator, entry_name, module, refusal, null);
}

pub fn emitMslRecording(
    result_allocator: Allocator,
    working_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusal: ?*abi.Refusal,
    cause: ?*?@import("passes").PassCause,
) abi.Error![]u8 {
    if (cause) |slot| slot.* = null;
    var plan = calls.Plan.init(working_allocator, module, null) catch |err| return switch (err) {
        error.UnsupportedStageMemory, error.UnsupportedHelperSignature, error.CallChainTooDeep => error.UnsupportedOperation,
        else => |other| other,
    };
    defer plan.deinit();
    try @import("../root.zig").numerics.requireModule(
        working_allocator,
        .metal,
        module,
        .{},
        refusal,
        &plan,
    );
    try @import("../root.zig").requirements.enterRecording(module, .msl_compute, cause);
    try control.validateTargetModule(working_allocator, module, .{}, refusal);
    var emitter = Emitter.init(working_allocator, entry_name, module);
    defer emitter.deinit();
    return emit(&emitter, &plan, result_allocator) catch |err| switch (err) {
        error.WriteFailed => error.OutOfMemory,
        error.UnsupportedStageMemory, error.UnsupportedHelperSignature, error.CallChainTooDeep => error.UnsupportedOperation,
        else => |other| other,
    };
}

fn writeHeader(writer: *std.Io.Writer) std.Io.Writer.Error!void {
    try writer.writeAll("#include <metal_stdlib>\nusing namespace metal;\n\n");
}

fn writeMember(
    writer: *std.Io.Writer,
    stage: Stage,
    direction: Direction,
    location: usize,
    slot: Slot,
) EmitError!void {
    try writer.print("    {s}{s} {s}{d} ", .{
        try mslScalarType(slot.kind),
        widthSuffix(slot.width),
        memberPrefix(stage, direction),
        location,
    });
    const flat = slot.kind != .f32;
    switch (stage) {
        .vertex => switch (direction) {
            .input => try writer.print("[[attribute({d})]];\n", .{location}),
            .output => try writer.print("[[user(locn{d})]];\n", .{location}),
        },
        .fragment => switch (direction) {
            .input => if (flat)
                try writer.print("[[user(locn{d}), flat]];\n", .{location})
            else
                try writer.print("[[user(locn{d})]];\n", .{location}),
            .output => try writer.print("[[color({d})]];\n", .{location}),
        },
    }
}

const ParameterList = struct {
    writer: *std.Io.Writer,
    total: usize,
    index: usize = 0,

    fn add(self: *ParameterList, comptime fmt: []const u8, args: anytype) std.Io.Writer.Error!void {
        std.debug.assert(self.index < self.total);
        try self.writer.writeAll("    ");
        try self.writer.print(fmt, args);
        try self.writer.writeAll(if (self.index + 1 == self.total) "\n" else ",\n");
        self.index += 1;
    }
};

fn writeBuiltinParameter(
    writer: *std.Io.Writer,
    index: *usize,
    total: usize,
    name: []const u8,
    attribute: []const u8,
) std.Io.Writer.Error!void {
    const suffix = if (index.* + 1 == total) "" else ",";
    try writer.print("    uint3 {s} [[{s}]]{s}\n", .{ name, attribute, suffix });
    index.* += 1;
}

fn writeScalarBuiltinParameter(
    writer: *std.Io.Writer,
    index: *usize,
    total: usize,
    name: []const u8,
    attribute: []const u8,
) std.Io.Writer.Error!void {
    const suffix = if (index.* + 1 == total) "" else ",";
    try writer.print("    uint {s} [[{s}]]{s}\n", .{ name, attribute, suffix });
    index.* += 1;
}

fn memrefElementKind(typ: ir.Type) ?ScalarKind {
    return if (memrefInfo(typ)) |info| info.element else null;
}

fn mslScalarType(kind: ScalarKind) abi.Error![]const u8 {
    return switch (kind) {
        .bool => "bool",
        .index => "int",
        .i8 => "char",
        .i16 => "short",
        .u8 => "uchar",
        .u16 => "ushort",
        .i32 => "int",
        .u32 => "uint",
        .i64 => "long",
        .u64 => "ulong",
        .f16 => "half",
        .f32 => "float",
        .bf16, .f64 => error.UnsupportedOperation,
    };
}

fn mslUnsignedScalarType(kind: ScalarKind) abi.Error![]const u8 {
    return switch (kind) {
        .index => "uint",
        .i8, .u8 => "uchar",
        .i16, .u16 => "ushort",
        .i32 => "uint",
        .u32 => "uint",
        .i64, .u64 => "ulong",
        else => error.UnsupportedOperation,
    };
}

fn mslAtomicScalarType(kind: AtomicRmwKind, scalar: ScalarKind, addr_space: dialects.AddressSpace) abi.Error![]const u8 {
    return switch (scalar) {
        .index, .i32 => "atomic_int",
        .u32 => "atomic_uint",
        .f32 => switch (kind) {
            .add => switch (addr_space) {
                .host, .device, .unified => "atomic_float",
                .shared, .constant, .local => error.UnsupportedOperation,
            },
            .min, .max, .bit_and, .bit_or, .bit_xor, .exchange => error.UnsupportedOperation,
        },
        else => error.UnsupportedOperation,
    };
}

fn mslAtomicCasScalarType(kind: ScalarKind) abi.Error![]const u8 {
    return switch (kind) {
        .index, .i32 => "atomic_int",
        .u32 => "atomic_uint",
        else => error.UnsupportedOperation,
    };
}

fn mslAtomicAddressSpace(addr_space: dialects.AddressSpace) abi.Error![]const u8 {
    return switch (addr_space) {
        .host, .device, .unified => "device",
        .shared => "threadgroup",
        .constant, .local => error.UnsupportedOperation,
    };
}

fn mslAtomicFunction(kind: AtomicRmwKind) abi.Error![]const u8 {
    return switch (kind) {
        .add => "atomic_fetch_add",
        .min => "atomic_fetch_min",
        .max => "atomic_fetch_max",
        .bit_and => "atomic_fetch_and",
        .bit_or => "atomic_fetch_or",
        .bit_xor => "atomic_fetch_xor",
        .exchange => "atomic_exchange",
    };
}

const FloatBitsLayout = struct {
    format: subgroup.FloatFormat,
    encoding: text.FloatEncoding,
};

fn floatBitsLayout(kind: ScalarKind) ?FloatBitsLayout {
    const format: subgroup.FloatFormat, const float: []const u8, const bits: []const u8 = switch (kind) {
        .f16 => .{ .f16, "half", "ushort" },
        .f32 => .{ .f32, "float", "uint" },
        else => return null,
    };
    return .{ .format = format, .encoding = text.floatEncoding(kind, float, bits).? };
}

fn requireFloatWarpOp(op_kind: gpu.WarpOpKind) abi.Error!void {
    switch (op_kind) {
        .add, .min, .max => {},
        .and_, .or_, .xor => return error.UnsupportedOperation,
    }
}

fn mslWarpReduceFunction(kind: gpu.WarpOpKind, scalar: ScalarKind) abi.Error![]const u8 {
    switch (scalar) {
        .index, .i32, .u32, .f32 => {},
        else => return error.UnsupportedOperation,
    }
    return switch (kind) {
        .add => "simd_sum",
        else => error.UnsupportedOperation,
    };
}

fn mslWarpScanFunction(kind: gpu.WarpOpKind, inclusive: bool, scalar: ScalarKind) abi.Error![]const u8 {
    switch (scalar) {
        .index, .i32, .u32, .f32 => {},
        else => return error.UnsupportedOperation,
    }
    switch (kind) {
        .add => {},
        else => return error.UnsupportedOperation,
    }
    return if (inclusive) "simd_prefix_inclusive_sum" else "simd_prefix_exclusive_sum";
}

fn emit(self: *Emitter, plan: *const calls.Plan, result_allocator: Allocator) EmitError![]u8 {
    const func = try self.findKernelFunction();
    try emitParameterBindings(self, func);
    try self.emitBlock(func.getEntryBlock());

    var out = std.Io.Writer.Allocating.init(result_allocator);
    errdefer out.deinit();
    try writeHeader(&out.writer);
    try writeHelpers(&out.writer, self.allocator, self.module, plan);
    try emitFunctionHeader(self, &out.writer, func);
    try out.writer.writeAll(self.body.written());
    try out.writer.writeAll("}\n");
    return out.toOwnedSlice() catch return error.OutOfMemory;
}

fn emitStage(self: *Emitter, writer: *std.Io.Writer, stage: Stage) EmitError!void {
    const func = try findStageFunction(self, stage);
    if (func.getNumArguments() != 0) return error.InvalidArtifact;
    self.state.stage = stage;
    self.state.return_statement = "return choir_out;";
    try self.line("{s}_out choir_out = {{}};", .{self.entry_name});
    try self.emitBlock(func.getEntryBlock());
    if (stage == .fragment and StageInterface.count(&self.state.interface.outputs) == 0) {
        return error.InvalidArtifact;
    }
    try writeStageStructs(self, writer, stage);
    try writeStageSignature(self, writer, stage);
    try writer.writeAll(self.body.written());
    try writer.writeAll("}\n");
}

fn emitHelperSource(self: *Emitter, writer: *std.Io.Writer, func: FuncDialect.FuncOp) EmitError!void {
    const results = func.getResultTypes();
    if (results.len > 1) return error.UnsupportedOperation;
    const return_type = if (results.len == 0) "void" else try mslScalarType(try scalarKind(results[0]));
    try writer.print("{s} {s}(", .{ return_type, self.entry_name });
    for (func.getArguments(), 0..) |arg, index| {
        if (index != 0) try writer.writeAll(", ");
        const name = try self.freshValueName();
        if (memrefInfo(arg.type)) |memref| {
            if (memref.addr_space != .local) return error.UnsupportedOperation;
            try writer.print("thread {s}* {s}", .{ try mslScalarType(memref.element), name });
        } else {
            try writer.print("{s} {s}", .{ try mslScalarType(try scalarKind(arg.type)), name });
        }
        try self.bind(arg, name);
    }
    try writer.writeAll(") {\n");
    try self.emitBlock(func.getEntryBlock());
    try writer.writeAll(self.body.written());
    try writer.writeAll("}\n");
}

fn findStageFunction(self: *Emitter, stage: Stage) abi.Error!FuncDialect.FuncOp {
    if (!std.mem.eql(u8, self.module.name.name, BuiltinDialect.ModuleOp.operation_name)) {
        return error.InvalidArtifact;
    }
    const region = self.module.getRegion(0).?;
    const block = region.getEntryBlock() orelse return error.InvalidArtifact;
    var ops = block.getOperations();
    while (ops.next()) |op| {
        if (!std.mem.eql(u8, op.name.name, FuncDialect.FuncOp.operation_name)) continue;
        const func = FuncDialect.FuncOp{ .op = op };
        const name = func.getName() orelse continue;
        if (!std.mem.eql(u8, name, self.entry_name)) continue;
        if (gpu.stage.stageOf(op) != stage) return error.InvalidArtifact;
        return func;
    }
    return error.InvalidArtifact;
}

fn writeStageStructs(self: *Emitter, writer: *std.Io.Writer, stage: Stage) EmitError!void {
    const interface = &self.state.interface;
    if (interface.hasInput()) {
        try writer.print("struct {s}_in {{\n", .{self.entry_name});
        if (interface.frag_coord) try writer.writeAll("    float4 position [[position]];\n");
        for (interface.inputs, 0..) |maybe_slot, location| {
            const slot = maybe_slot orelse continue;
            try writeMember(writer, stage, .input, location, slot);
        }
        try writer.writeAll("};\n\n");
    }
    try writer.print("struct {s}_out {{\n", .{self.entry_name});
    if (stage == .vertex) try writer.writeAll("    float4 position [[position]];\n");
    for (interface.outputs, 0..) |maybe_slot, location| {
        const slot = maybe_slot orelse continue;
        try writeMember(writer, stage, .output, location, slot);
    }
    try writer.writeAll("};\n\n");
}

fn writeStageSignature(self: *Emitter, writer: *std.Io.Writer, stage: Stage) EmitError!void {
    const interface = &self.state.interface;
    const total = @as(usize, @intFromBool(interface.hasInput())) +
        @intFromBool(interface.vertex_id) +
        @intFromBool(interface.instance_id) +
        @intFromBool(interface.front_facing) +
        2 * interface.textures.count() +
        @intFromBool(interface.push) +
        interface.uniforms.count();
    const name = self.entry_name;
    try writer.print("{s} {s}_out {s}(", .{ @tagName(stage), name, name });
    if (total == 0) return writer.writeAll(") {\n");
    try writer.writeByte('\n');
    var list: ParameterList = .{ .writer = writer, .total = total };
    if (interface.hasInput()) try list.add("{s}_in choir_in [[stage_in]]", .{name});
    if (interface.vertex_id) try list.add("uint choir_vertex_id [[vertex_id]]", .{});
    if (interface.instance_id) try list.add("uint choir_instance_id [[instance_id]]", .{});
    if (interface.front_facing) try list.add("bool choir_front_facing [[front_facing]]", .{});
    var textures = interface.textures.iterator(.{});
    while (textures.next()) |binding| {
        const texture = "texture2d<float> choir_texture{d} [[texture({d})]]";
        try list.add(texture, .{ binding, binding });
        try list.add("sampler choir_sampler{d} [[sampler({d})]]", .{ binding, binding });
    }
    var uniforms = interface.uniforms.iterator(.{});
    while (uniforms.next()) |binding| {
        const uniform = "constant uint4* choir_uniform{d} [[buffer({d})]]";
        try list.add(uniform, .{ binding, uniform_buffer_base + binding });
    }
    if (interface.push) {
        try list.add("constant uint* choir_push [[buffer({d})]]", .{push_buffer});
    }
    std.debug.assert(list.index == total);
    try writer.writeAll(") {\n");
}

fn emitStageOperation(self: *Emitter, op: *ir.Operation) EmitError!bool {
    const name = op.name.name;
    if (std.mem.eql(u8, name, GpuDialect.StageInputOp.operation_name)) {
        try emitStageInput(self, GpuDialect.StageInputOp{ .op = op });
    } else if (std.mem.eql(u8, name, GpuDialect.StageOutputOp.operation_name)) {
        try emitStageOutput(self, GpuDialect.StageOutputOp{ .op = op });
    } else if (std.mem.eql(u8, name, GpuDialect.PositionOp.operation_name)) {
        const value = try composite(self, .f32, op.getOperandValues());
        try self.line("choir_out.position = {s};", .{value});
        try self.line("choir_out.position.y = -choir_out.position.y;", .{});
    } else if (std.mem.eql(u8, name, GpuDialect.FragCoordOp.operation_name)) {
        self.state.interface.frag_coord = true;
        try bindComponents(self, op, "choir_in.position");
    } else if (std.mem.eql(u8, name, GpuDialect.VertexIndexOp.operation_name)) {
        self.state.interface.vertex_id = true;
        try self.bind(op.getResult(0).?, "choir_vertex_id");
    } else if (std.mem.eql(u8, name, GpuDialect.InstanceIndexOp.operation_name)) {
        self.state.interface.instance_id = true;
        try self.bind(op.getResult(0).?, "choir_instance_id");
    } else if (std.mem.eql(u8, name, GpuDialect.FrontFacingOp.operation_name)) {
        self.state.interface.front_facing = true;
        try self.bind(op.getResult(0).?, "choir_front_facing");
    } else if (std.mem.eql(u8, name, GpuDialect.SampledTextureOp.operation_name)) {
        try recordTexture(self, GpuDialect.SampledTextureOp{ .op = op });
    } else if (std.mem.eql(u8, name, GpuDialect.SampleOp.operation_name)) {
        try emitSample(self, op, false);
    } else if (std.mem.eql(u8, name, GpuDialect.SampleLodOp.operation_name)) {
        try emitSample(self, op, true);
    } else if (std.mem.eql(u8, name, GpuDialect.PushConstantOp.operation_name)) {
        try emitPushConstant(self, GpuDialect.PushConstantOp{ .op = op });
    } else if (std.mem.eql(u8, name, GpuDialect.UniformOp.operation_name)) {
        try emitUniform(self, GpuDialect.UniformOp{ .op = op });
    } else if (std.mem.eql(u8, name, GpuDialect.UniformElementOp.operation_name)) {
        try emitUniformElement(self, GpuDialect.UniformElementOp{ .op = op });
    } else if (std.mem.eql(u8, name, GpuDialect.DpdxOp.operation_name)) {
        try self.emitCall1(op, "dfdx");
    } else if (std.mem.eql(u8, name, GpuDialect.DpdyOp.operation_name)) {
        try self.emitCall1(op, "dfdy");
    } else if (std.mem.eql(u8, name, GpuDialect.FwidthOp.operation_name)) {
        try self.emitCall1(op, "fwidth");
    } else {
        return false;
    }
    return true;
}

fn emitStageInput(self: *Emitter, op: GpuDialect.StageInputOp) EmitError!void {
    const location = op.getLocation() orelse return error.InvalidArtifact;
    const width: u32 = @intCast(op.op.getNumResults());
    const kind = try interfaceKind(op.op.getResult(0).?.type);
    for (0..width) |index| {
        const component_kind = try interfaceKind(op.op.getResult(index).?.type);
        if (component_kind != kind) return error.InvalidArtifact;
    }
    try self.state.interface.record(.input, location, .{ .kind = kind, .width = width });
    const member = std.fmt.allocPrint(self.allocator, "choir_in.{s}{d}", .{
        memberPrefix(self.state.stage.?, .input),
        location,
    }) catch return error.OutOfMemory;
    try bindComponents(self, op.op, try self.rememberName(member));
}

fn emitStageOutput(self: *Emitter, op: GpuDialect.StageOutputOp) EmitError!void {
    const location = op.getLocation() orelse return error.InvalidArtifact;
    const values = op.op.getOperandValues();
    const kind = try interfaceKind(values[0].type);
    const slot: Slot = .{ .kind = kind, .width = @intCast(values.len) };
    try self.state.interface.record(.output, location, slot);
    const value = try composite(self, kind, values);
    const member = memberPrefix(self.state.stage.?, .output);
    try self.line("choir_out.{s}{d} = {s};", .{ member, location, value });
}

fn recordTexture(self: *Emitter, op: GpuDialect.SampledTextureOp) EmitError!void {
    const group = op.getGroup() orelse return error.InvalidArtifact;
    const binding = op.getBinding() orelse return error.InvalidArtifact;
    if (group != 0 or binding >= max_texture_bindings) return error.CapabilityMismatch;
    self.state.interface.textures.set(binding);
    const name = std.fmt.allocPrint(self.allocator, "choir_texture{d}", .{binding}) catch
        return error.OutOfMemory;
    try self.rememberAndBind(op.getResult(), name);
}

fn emitPushConstant(self: *Emitter, op: GpuDialect.PushConstantOp) EmitError!void {
    const member = op.member() orelse return error.InvalidArtifact;
    if (!member.placed(gpu.stage.max_push_constant_bytes)) return error.CapabilityMismatch;
    const kind = try blockReadKind(op.op);
    self.state.interface.push = true;
    for (0..member.width) |component| {
        const word = member.offset / 4 + component;
        const name = if (kind == .u32)
            std.fmt.allocPrint(self.allocator, "choir_push[{d}]", .{word})
        else
            std.fmt.allocPrint(self.allocator, "as_type<{s}>(choir_push[{d}])", .{
                try mslScalarType(kind),
                word,
            });
        try self.rememberAndBind(op.op.getResult(component).?, name catch return error.OutOfMemory);
    }
}

fn emitUniform(self: *Emitter, op: GpuDialect.UniformOp) EmitError!void {
    const member = op.member() orelse return error.InvalidArtifact;
    const group = op.getGroup() orelse return error.InvalidArtifact;
    const binding = op.getBinding() orelse return error.InvalidArtifact;
    if (group != 0 or binding >= max_uniform_bindings) return error.CapabilityMismatch;
    if (!member.placed(gpu.stage.max_uniform_bytes)) return error.CapabilityMismatch;
    const kind = try blockReadKind(op.op);
    self.state.interface.uniforms.set(binding);
    const row = member.offset / 16;
    const first = member.offset % 16 / 4;
    std.debug.assert(first + member.width <= 4);
    for (0..member.width) |component| {
        const column = components[first + component];
        const name = if (kind == .u32)
            std.fmt.allocPrint(self.allocator, "choir_uniform{d}[{d}].{c}", .{ binding, row, column })
        else
            std.fmt.allocPrint(self.allocator, "as_type<{s}>(choir_uniform{d}[{d}].{c})", .{
                try mslScalarType(kind),
                binding,
                row,
                column,
            });
        try self.rememberAndBind(op.op.getResult(component).?, name catch return error.OutOfMemory);
    }
}

fn emitUniformElement(self: *Emitter, op: GpuDialect.UniformElementOp) EmitError!void {
    const elements = op.elements() orelse return error.InvalidArtifact;
    const member = elements.member;
    const group = op.getGroup() orelse return error.InvalidArtifact;
    const binding = op.getBinding() orelse return error.InvalidArtifact;
    if (group != 0 or binding >= max_uniform_bindings) return error.CapabilityMismatch;
    if (!elements.placed(gpu.stage.max_uniform_bytes)) return error.CapabilityMismatch;
    if (try scalarKind(op.getIndex().type) != .u32) return error.InvalidArtifact;
    const kind = try blockReadKind(op.op);
    self.state.interface.uniforms.set(binding);
    const row = try self.freshValueName();
    try self.line("const uint {s} = {s} * {d}u + {d}u;", .{
        row,
        try self.require(op.getIndex()),
        elements.stride / 16,
        member.offset / 16,
    });
    const first = member.offset % 16 / 4;
    std.debug.assert(first + member.width <= 4);
    for (0..member.width) |component| {
        const column = components[first + component];
        const name = if (kind == .u32)
            std.fmt.allocPrint(self.allocator, "choir_uniform{d}[{s}].{c}", .{ binding, row, column })
        else
            std.fmt.allocPrint(self.allocator, "as_type<{s}>(choir_uniform{d}[{s}].{c})", .{
                try mslScalarType(kind),
                binding,
                row,
                column,
            });
        try self.rememberAndBind(op.op.getResult(component).?, name catch return error.OutOfMemory);
    }
}

fn emitSample(self: *Emitter, op: *ir.Operation, explicit_lod: bool) EmitError!void {
    const operands = op.getOperandValues();
    const texture_ptr = operands[0].getDefiningOp() orelse return error.InvalidArtifact;
    const texture_op: *ir.Operation = @ptrCast(@alignCast(texture_ptr));
    if (!std.mem.eql(u8, texture_op.name.name, GpuDialect.SampledTextureOp.operation_name)) {
        return error.InvalidArtifact;
    }
    const binding = (GpuDialect.SampledTextureOp{ .op = texture_op }).getBinding() orelse
        return error.InvalidArtifact;
    for (operands[1..]) |coordinate| {
        if (try scalarKind(coordinate.type) != .f32) return error.UnsupportedOperation;
    }
    const out = try self.freshValueName();
    const u = try self.require(operands[1]);
    const v = try self.require(operands[2]);
    const sample = "const float4 {s} = " ++
        "choir_texture{d}.sample(choir_sampler{d}, float2({s}, {s})";
    if (explicit_lod) {
        const lod = try self.require(operands[3]);
        try self.line(sample ++ ", level({s}));", .{ out, binding, binding, u, v, lod });
    } else {
        try self.line(sample ++ ");", .{ out, binding, binding, u, v });
    }
    try bindComponents(self, op, out);
}

fn bindComponents(self: *Emitter, op: *ir.Operation, vector: []const u8) abi.Error!void {
    const count = op.getNumResults();
    if (count == 1) return self.bind(op.getResult(0).?, vector);
    for (0..count) |index| {
        const component = components[index];
        const name = std.fmt.allocPrint(self.allocator, "{s}.{c}", .{ vector, component }) catch
            return error.OutOfMemory;
        try self.rememberAndBind(op.getResult(index).?, name);
    }
}

fn composite(self: *Emitter, kind: ScalarKind, values: []const *ir.Value) EmitError![]const u8 {
    for (values) |value| {
        if (try interfaceKind(value.type) != kind) return error.InvalidArtifact;
    }
    if (values.len == 1) return self.require(values[0]);
    var written = std.Io.Writer.Allocating.init(self.allocator);
    defer written.deinit();
    const width: u32 = @intCast(values.len);
    try written.writer.print("{s}{s}(", .{ try mslScalarType(kind), widthSuffix(width) });
    for (values, 0..) |value, index| {
        if (index > 0) try written.writer.writeAll(", ");
        try written.writer.writeAll(try self.require(value));
    }
    try written.writer.writeByte(')');
    return self.rememberName(written.toOwnedSlice() catch return error.OutOfMemory);
}

fn emitParameterBindings(self: *Emitter, func: FuncDialect.FuncOp) abi.Error!void {
    const args = func.getArguments();
    for (args, 0..) |arg, index| {
        if (memrefElementKind(arg.type) != null) {
            const name = std.fmt.allocPrint(self.allocator, "arg{d}", .{index}) catch return error.OutOfMemory;
            try self.rememberAndBind(arg, name);
            continue;
        }
        _ = try scalarKind(arg.type);
        const expr = std.fmt.allocPrint(self.allocator, "(*arg{d})", .{index}) catch return error.OutOfMemory;
        try self.rememberAndBind(arg, expr);
    }
}

fn emitFunctionHeader(self: *Emitter, writer: *std.Io.Writer, func: FuncDialect.FuncOp) EmitError!void {
    try writer.print("kernel void {s}(\n", .{self.entry_name});
    const args = func.getArguments();
    const total = args.len + 7;
    var index: usize = 0;
    for (args) |arg| {
        const suffix = if (index + 1 == total) "" else ",";
        if (memrefElementKind(arg.type)) |kind| {
            try writer.print("    device {s}* arg{d} [[buffer({d})]]{s}\n", .{ try mslScalarType(kind), index, index, suffix });
        } else {
            try writer.print("    constant {s}* arg{d} [[buffer({d})]]{s}\n", .{ try mslScalarType(try scalarKind(arg.type)), index, index, suffix });
        }
        index += 1;
    }
    try writeBuiltinParameter(writer, &index, total, "choir_thread_position_in_grid", "thread_position_in_grid");
    try writeBuiltinParameter(writer, &index, total, "choir_thread_position_in_threadgroup", "thread_position_in_threadgroup");
    try writeBuiltinParameter(writer, &index, total, "choir_threadgroup_position_in_grid", "threadgroup_position_in_grid");
    try writeBuiltinParameter(writer, &index, total, "choir_threads_per_threadgroup", "threads_per_threadgroup");
    try writeBuiltinParameter(writer, &index, total, "choir_threads_per_grid", "threads_per_grid");
    try writeScalarBuiltinParameter(writer, &index, total, "choir_thread_index_in_simdgroup", "thread_index_in_simdgroup");
    try writeScalarBuiltinParameter(writer, &index, total, "choir_simdgroup_index_in_threadgroup", "simdgroup_index_in_threadgroup");
    try writer.writeAll(") {\n");
}

fn emitGridDimRegister(self: *Emitter, op: *ir.Operation, dim: gpu.Dimension) EmitError!void {
    try @import("../root.zig").requirements.expansion(op, .msl_grid_dim);
    const result = op.getResult(0) orelse return error.InvalidArtifact;
    const out = try self.freshValueName();
    try self.line("const int {s} = int(choir_threads_per_grid.{s} / choir_threads_per_threadgroup.{s});", .{ out, dimName(dim), dimName(dim) });
    try self.bind(result, out);
}

fn emitGpuScalarRegister(self: *Emitter, op: *ir.Operation, builtin_name: []const u8) EmitError!void {
    const result = op.getResult(0) orelse return error.InvalidArtifact;
    const out = try self.freshValueName();
    try self.line("const int {s} = int({s});", .{ out, builtin_name });
    try self.bind(result, out);
}

fn emitBarrier(self: *Emitter, op: GpuDialect.BarrierOp) EmitError!void {
    const scope = op.getScope() orelse return error.InvalidArtifact;
    switch (scope) {
        .block => try self.line("threadgroup_barrier(mem_flags::mem_threadgroup);", .{}),
        else => return error.UnsupportedOperation,
    }
}

fn emitWarpReduce(self: *Emitter, op: GpuDialect.WarpReduceOp) EmitError!void {
    try requireFullWarpMask(self, op.getMask());
    const result = op.getResult();
    const kind = try scalarKind(result.type);
    const op_kind = op.getOpKind() orelse return error.InvalidArtifact;
    if (floatBitsLayout(kind)) |layout| {
        const type_name = try mslScalarType(kind);
        var accumulator = try self.require(op.getValue());
        try requireFloatWarpOp(op_kind);
        for (subgroup.warp_reduce_deltas) |delta| {
            const other = try self.freshValueName();
            try self.line("const {s} {s} = simd_shuffle_xor({s}, {d});", .{ type_name, other, accumulator, delta });
            accumulator = try emitFloatCombine(self, layout, op_kind, accumulator, other);
        }
        try self.bind(result, accumulator);
        return;
    }
    const out = try self.freshValueName();
    try self.line("const {s} {s} = {s}({s});", .{
        try mslScalarType(kind),
        out,
        try mslWarpReduceFunction(op_kind, kind),
        try self.require(op.getValue()),
    });
    try self.bind(result, out);
}

fn emitWarpScan(self: *Emitter, op: GpuDialect.WarpScanOp) EmitError!void {
    try requireFullWarpMask(self, op.getMask());
    const result = op.getResult();
    const kind = try scalarKind(result.type);
    const op_kind = op.getOpKind() orelse return error.InvalidArtifact;
    if (floatBitsLayout(kind)) |layout| {
        const type_name = try mslScalarType(kind);
        var accumulator = try self.require(op.getValue());
        try requireFloatWarpOp(op_kind);
        for (subgroup.warp_scan_offsets) |offset| {
            const other = try self.freshValueName();
            try self.line("const {s} {s} = simd_shuffle_up({s}, {d});", .{ type_name, other, accumulator, offset });
            const combined = try emitFloatCombine(self, layout, op_kind, accumulator, other);
            const kept = try self.freshValueName();
            try self.line("const {s} {s} = choir_thread_index_in_simdgroup >= {d} ? {s} : {s};", .{ type_name, kept, offset, combined, accumulator });
            accumulator = kept;
        }
        if (!op.isInclusive()) {
            const previous = try self.freshValueName();
            try self.line("const {s} {s} = simd_shuffle_up({s}, 1);", .{ type_name, previous, accumulator });
            const out = try self.freshValueName();
            try self.line("const {s} {s} = choir_thread_index_in_simdgroup == 0 ? " ++
                "as_type<{s}>({s}(0x{X}u)) : {s};", .{
                type_name,
                out,
                type_name,
                layout.encoding.bits,
                subgroup.floatIdentityBits(op_kind, layout.format).?,
                previous,
            });
            accumulator = out;
        }
        try self.bind(result, accumulator);
        return;
    }
    const out = try self.freshValueName();
    try self.line("const {s} {s} = {s}({s});", .{
        try mslScalarType(kind),
        out,
        try mslWarpScanFunction(op_kind, op.isInclusive(), kind),
        try self.require(op.getValue()),
    });
    try self.bind(result, out);
}

fn emitFloatCombine(self: *Emitter, layout: FloatBitsLayout, op_kind: gpu.WarpOpKind, lhs: []const u8, rhs: []const u8) EmitError![]const u8 {
    return switch (op_kind) {
        .add => {
            const out = try self.freshValueName();
            try self.line("const {s} {s} = {s} + {s};", .{ layout.encoding.float, out, lhs, rhs });
            return out;
        },
        .min => self.emitExactExtreme(layout.encoding, .min, lhs, rhs),
        .max => self.emitExactExtreme(layout.encoding, .max, lhs, rhs),
        .and_, .or_, .xor => error.UnsupportedOperation,
    };
}

fn requireFullWarpMask(_: *Emitter, mask: *ir.Value) abi.Error!void {
    const defining = mask.getDefiningOp() orelse return error.UnsupportedOperation;
    const op: *ir.Operation = @ptrCast(@alignCast(defining));
    if (!std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) {
        return error.UnsupportedOperation;
    }
    const constant = ArithDialect.ConstantOp{ .op = op };
    const int_value = constant.getIntValue() orelse return error.UnsupportedOperation;
    if (int_value != -1) return error.UnsupportedOperation;
}

fn emitAlloca(self: *Emitter, op: MemrefDialect.AllocaOp) EmitError!void {
    if (op.getDynamicSize() != null) return error.UnsupportedOperation;
    const result = op.getResult();
    const info = memrefInfo(result.type) orelse return error.InvalidArtifact;
    if (info.addr_space != .local) return error.UnsupportedOperation;
    const size = info.size orelse return error.UnsupportedOperation;
    if (size == 0 or size > std.math.maxInt(u32)) return error.UnsupportedOperation;
    const out = try self.freshValueName();
    try self.line("thread {s} {s}[{d}];", .{ try mslScalarType(info.element), out, size });
    try self.bind(result, out);
}

fn emitCall(self: *Emitter, call: FuncDialect.CallOp) EmitError!void {
    const name = call.getCallee() orelse return error.InvalidArtifact;
    if (call.getNumResults() > 1) return error.UnsupportedOperation;
    var arguments = std.Io.Writer.Allocating.init(self.allocator);
    defer arguments.deinit();
    for (call.getOperands(), 0..) |arg, index| {
        if (index != 0) try arguments.writer.writeAll(", ");
        try arguments.writer.writeAll(try self.require(arg));
    }
    if (call.getResult(0)) |result| {
        const out = try self.freshValueName();
        try self.line("const {s} {s} = {s}({s});", .{
            try mslScalarType(try scalarKind(result.type)), out, name, arguments.written(),
        });
        try self.bind(result, out);
    } else {
        try self.line("{s}({s});", .{ name, arguments.written() });
    }
}

fn emitAtomicRmw(self: *Emitter, op: MemrefDialect.AtomicRmwOp) EmitError!void {
    const result = op.getResult();
    const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
    if (try scalarKind(result.type) != info.element) return error.InvalidArtifact;

    const atomic_kind = op.getKind() orelse return error.InvalidArtifact;
    const atomic_function = try mslAtomicFunction(atomic_kind);
    const atomic_type = try mslAtomicScalarType(atomic_kind, info.element, info.addr_space);
    const address_space = try mslAtomicAddressSpace(info.addr_space);
    const value_type = try mslScalarType(info.element);
    const out = try self.freshValueName();
    if (info.element == .index) {
        try self.line("const int {s} = as_type<int>({s}_explicit(({s} atomic_uint*)(&{s}[{s}]), as_type<uint>({s}), memory_order_relaxed));", .{
            out,
            atomic_function,
            address_space,
            try self.require(op.getMemref()),
            try self.require(op.getIndex()),
            try self.require(op.getValue()),
        });
        return self.bind(result, out);
    }
    try self.line("const {s} {s} = {s}_explicit(({s} {s}*)(&{s}[{s}]), {s}, memory_order_relaxed);", .{
        value_type,
        out,
        atomic_function,
        address_space,
        atomic_type,
        try self.require(op.getMemref()),
        try self.require(op.getIndex()),
        try self.require(op.getValue()),
    });
    try self.bind(result, out);
}

fn emitAtomicCas(self: *Emitter, op: MemrefDialect.AtomicCasOp) EmitError!void {
    const result = op.getResult();
    const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
    const kind = try scalarKind(result.type);
    if (kind != info.element) return error.InvalidArtifact;

    const atomic_type = try mslAtomicCasScalarType(info.element);
    const address_space = try mslAtomicAddressSpace(info.addr_space);
    const value_type = try mslScalarType(info.element);
    const old_value = try self.freshValueName();
    const changed = try self.freshValueName();
    try self.line("{s} {s} = {s};", .{
        value_type,
        old_value,
        try self.require(op.getExpected()),
    });
    try self.line("bool {s};", .{changed});
    try self.line("do {{", .{});
    self.indent += 1;
    try self.line("{s} = atomic_compare_exchange_weak_explicit(({s} {s}*)(&{s}[{s}]), &{s}, " ++
        "{s}, memory_order_relaxed, memory_order_relaxed);", .{
        changed,
        address_space,
        atomic_type,
        try self.require(op.getMemref()),
        try self.require(op.getIndex()),
        old_value,
        try self.require(op.getDesired()),
    });
    self.indent -= 1;
    try self.line("}} while (!{s} && {s} == {s});", .{
        changed,
        old_value,
        try self.require(op.getExpected()),
    });
    try self.bind(result, old_value);
}

fn emitRemainder(self: *Emitter, op: *ir.Operation) EmitError!void {
    try @import("../root.zig").requirements.expansion(op, .msl_signed_rem);
    const result = op.getResult(0) orelse return error.InvalidArtifact;
    const kind = try scalarKind(result.type);
    const out = try self.freshValueName();
    const lhs = try self.require(op.operands.items[0].value);
    const rhs = try self.require(op.operands.items[1].value);
    switch (kind) {
        .i8, .i16, .i32, .i64 => try self.line("const {s} {s} = {s} - ({s} / {s}) * {s};", .{
            try mslScalarType(kind), out, lhs, lhs, rhs, rhs,
        }),
        .u8, .u16, .u32, .u64 => try self.line("const {s} {s} = {s} % {s};", .{ try mslScalarType(kind), out, lhs, rhs }),
        .index => try self.line("const int {s} = as_type<int>(as_type<uint>({s}) % as_type<uint>({s}));", .{ out, lhs, rhs }),
        else => return error.UnsupportedOperation,
    }
    try self.bind(result, out);
}
