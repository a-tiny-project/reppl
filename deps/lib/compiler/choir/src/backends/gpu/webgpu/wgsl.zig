const std = @import("std");
const abi = @import("gpu_abi");
const choir_pkg = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
};

const gpu = @import("dialects").gpu;
const control = @import("../control.zig");
const text = @import("../text.zig");

const ir = choir_pkg.ir;
const dialects = choir_pkg.dialects;

const Allocator = std.mem.Allocator;
const ArithDialect = dialects.ArithDialect;
const FuncDialect = dialects.FuncDialect;
const GpuDialect = gpu.GpuDialect;
const MemrefDialect = dialects.MemrefDialect;

const ScalarKind = text.ScalarKind;
const floatBits = text.floatBits;
const memrefInfo = text.memrefInfo;
const scalarKind = text.scalarKind;

const EmitError = abi.Error || std.Io.Writer.Error;

const Emitter = text.Emitter(Target);

const Target = struct {
    pub const Error = abi.Error;
    pub const reinterpret = "bitcast";
    pub const int = "i32";
    pub const uint = "u32";
    pub const define_format = "let {[name]s}: {[ty]s} = ";
    pub const variable_format = "var {[name]s}: {[ty]s}";
    pub const vector_format = "vec{[lanes]d}<{[element]s}>";
    pub const select_format = "select({[no]s}, {[yes]s}, {[condition]s})";
    pub const index_shift_format = "select(0i, bitcast<i32>(bitcast<u32>({[lhs]s}) {[operator]s} bitcast<u32>({[rhs]s})), bitcast<u32>({[rhs]s}) < 32u)";
    pub const for_format = "for (var {[iv]s}: i32 = {[lower]s}; {[iv]s} < {[upper]s}; {[iv]s} = {[iv]s} + {[step]s}) {{";
    pub const index_for_format = "for (var {[iv]s}: i32 = {[lower]s}; bitcast<u32>({[iv]s}) < bitcast<u32>({[upper]s}); {[iv]s} = {[iv]s} + {[step]s}) {{";
    pub const loop_header = "loop";
    pub const saved_prefix = "let ";
    pub const zero_int = "0i";
    pub const popcount = "countOneBits";
    pub const shift_count = "u32({s})";
    pub const signed_wraps = true;
    pub const negates_unsigned = false;
    pub const global_id = "choir_global_id";
    pub const thread_id = "choir_local_id";
    pub const block_id = "choir_workgroup_id";
    pub const scalarType = wgslScalarType;

    pub const State = struct {
        declarations: std.Io.Writer.Allocating,
        uses_umulhi: bool = false,

        pub fn init(allocator: Allocator) State {
            return .{ .declarations = std.Io.Writer.Allocating.init(allocator) };
        }

        pub fn deinit(self: *State) void {
            self.declarations.deinit();
        }
    };

    pub fn boolOperator(operator: []const u8) []const u8 {
        return switch (operator[0]) {
            '&' => "&&",
            '|' => "||",
            '^' => "!=",
            else => operator,
        };
    }

    pub fn orderType(scalar: ScalarKind, unsigned: bool) abi.Error![]const u8 {
        return switch (scalar) {
            .index, .i32, .u32 => if (unsigned) "u32" else "i32",
            else => error.UnsupportedOperation,
        };
    }

    pub fn sharedArray(self: *Emitter, element: ScalarKind, out: []const u8, size: u64) EmitError!void {
        try self.state.declarations.writer.print("var<workgroup> {s}: array<{s}, {d}>;\n", .{
            out,
            try wgslStorageScalarType(element),
            size,
        });
    }

    pub fn operation(self: *Emitter, op: *ir.Operation) EmitError!bool {
        const name = op.name.name;
        if (std.mem.eql(u8, name, GpuDialect.BlockDimOp.operation_name)) {
            const dim = (GpuDialect.BlockDimOp{ .op = op }).getDimension() orelse return error.InvalidArtifact;
            const result = op.getResult(0) orelse return error.InvalidArtifact;
            const out = try self.freshValueName();
            try self.define("i32", out, "i32(choir_workgroup_size_{s})", .{text.dimName(dim)});
            try self.bind(result, out);
        } else if (std.mem.eql(u8, name, GpuDialect.GridDimOp.operation_name)) {
            try self.emitRegister(op, (GpuDialect.GridDimOp{ .op = op }).getDimension(), "choir_num_workgroups");
        } else if (std.mem.eql(u8, name, GpuDialect.BarrierOp.operation_name)) {
            if (self.while_depth != 0) return error.UnsupportedOperation;
            const scope = (GpuDialect.BarrierOp{ .op = op }).getScope() orelse return error.InvalidArtifact;
            if (scope != .block) return error.UnsupportedOperation;
            try self.line("workgroupBarrier();", .{});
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
                try self.define("i32", out, "bitcast<i32>({d}u)", .{@as(u32, @truncate(@as(u64, @intCast(value))))});
            },
            .u32 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                if (value < 0) return error.UnsupportedOperation;
                try self.define("u32", out, "{d}u", .{value});
            },
            .i32 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                try self.define("i32", out, "i32({d})", .{value});
            },
            .f32 => {
                const value = op.getFloatValue() orelse return error.InvalidArtifact;
                try self.define("f32", out, "bitcast<f32>(0x{X:0>8}u)", .{floatBits(value)});
            },
            .bool, .i8, .i16, .i64, .u8, .u16, .u64, .f16, .bf16, .f64 => return error.UnsupportedOperation,
        }
    }

    pub fn emitUmulhi(self: *Emitter, op: *ir.Operation, kind: ScalarKind, out: []const u8) EmitError!void {
        self.state.uses_umulhi = true;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (kind) {
            .u32 => try self.define("u32", out, "choir_umulhi_u32({s}, {s})", .{ lhs, rhs }),
            .i32 => try self.define("i32", out, "bitcast<i32>(choir_umulhi_u32(bitcast<u32>({s}), bitcast<u32>({s})))", .{ lhs, rhs }),
            else => return error.UnsupportedOperation,
        }
    }

    pub fn emitUnsignedShiftRight(self: *Emitter, kind: ScalarKind, out: []const u8, lhs: []const u8, rhs: []const u8) EmitError!void {
        const ty = try wgslScalarType(kind);
        if (kind == .u32) return self.define("u32", out, "{s} >> u32({s})", .{ lhs, rhs });
        if (kind != .i32) return error.UnsupportedOperation;
        try self.define(ty, out, "bitcast<{s}>(bitcast<u32>({s}) >> u32({s}))", .{ ty, lhs, rhs });
    }

    pub fn emitRound(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try scalarKind(result.type)) != .f32) return error.UnsupportedOperation;
        const input = try self.require(op.operands.items[0].value);
        const absolute = try self.freshValueName();
        const truncated = try self.freshValueName();
        const magnitude = try self.freshValueName();
        const out = try self.freshValueName();
        try self.define("f32", absolute, "abs({s})", .{input});
        try self.define("f32", truncated, "trunc({s})", .{absolute});
        try self.define("f32", magnitude, "{s} + select(0.0, 1.0, ({s} - {s}) >= 0.5)", .{ truncated, absolute, truncated });
        try self.define("f32", out, "bitcast<f32>((bitcast<u32>({s}) & 0x7fffffffu) | (bitcast<u32>({s}) & 0x80000000u))", .{ magnitude, input });
        try self.bind(result, out);
    }
};

pub fn emitWgsl(
    result_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusal: ?*abi.Refusal,
) abi.Error![]u8 {
    return emitWgslRecording(result_allocator, result_allocator, entry_name, module, refusal, null);
}

pub fn emitWgslRecording(
    result_allocator: Allocator,
    working_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusal: ?*abi.Refusal,
    cause: ?*?@import("passes").PassCause,
) abi.Error![]u8 {
    if (cause) |slot| slot.* = null;
    try @import("../root.zig").numerics.requireModule(
        working_allocator,
        .wgsl,
        module,
        .{},
        refusal,
        null,
    );
    try @import("../root.zig").requirements.enterRecording(module, .wgsl, cause);
    try control.validateTargetModule(working_allocator, module, .{ .allow_barrier_in_while = false }, refusal);
    var emitter = Emitter.init(working_allocator, entry_name, module);
    defer emitter.deinit();
    return emit(&emitter, result_allocator) catch |err| switch (err) {
        error.WriteFailed => error.OutOfMemory,
        else => |other| other,
    };
}

fn emit(self: *Emitter, result_allocator: Allocator) EmitError![]u8 {
    const func = try self.findKernelFunction();
    try emitParameterBindings(self, func);
    try self.emitBlock(func.getEntryBlock());

    var out = std.Io.Writer.Allocating.init(result_allocator);
    errdefer out.deinit();
    try writeHeader(&out.writer);
    if (self.state.uses_umulhi) try writeUmulhiHelper(&out.writer);
    const declarations = self.state.declarations.written();
    try out.writer.writeAll(declarations);
    if (declarations.len != 0) try out.writer.writeByte('\n');
    try writeFunctionHeader(&out.writer, self.entry_name);
    try out.writer.writeAll(self.body.written());
    try out.writer.writeAll("}\n");
    return out.toOwnedSlice() catch return error.OutOfMemory;
}

fn collectBlockWrites(
    self: *Emitter,
    block: *ir.Block,
    written: *std.AutoHashMapUnmanaged(*const ir.Value, void),
) EmitError!void {
    var ops = block.getOperations();
    while (ops.next()) |op| {
        const name = op.name.name;
        const target: ?*ir.Value = if (std.mem.eql(u8, name, MemrefDialect.StoreOp.operation_name))
            (MemrefDialect.StoreOp{ .op = op }).getMemref()
        else if (std.mem.eql(u8, name, MemrefDialect.AtomicRmwOp.operation_name))
            (MemrefDialect.AtomicRmwOp{ .op = op }).getMemref()
        else if (std.mem.eql(u8, name, MemrefDialect.AtomicCasOp.operation_name))
            (MemrefDialect.AtomicCasOp{ .op = op }).getMemref()
        else
            null;
        if (target) |memref| written.put(self.allocator, memref, {}) catch return error.OutOfMemory;
        for (op.regions.items) |*region| {
            var current = region.blocks.head;
            while (current) |inner| : (current = inner.next) {
                try collectBlockWrites(self, inner, written);
            }
        }
    }
}

fn emitParameterBindings(self: *Emitter, func: FuncDialect.FuncOp) EmitError!void {
    var written: std.AutoHashMapUnmanaged(*const ir.Value, void) = .empty;
    defer written.deinit(self.allocator);
    try collectBlockWrites(self, func.getEntryBlock(), &written);

    const declarations = &self.state.declarations.writer;
    for (func.getArguments(), 0..) |arg, index| {
        if (memrefInfo(arg.type)) |info| {
            if (info.addr_space == .shared) return error.UnsupportedOperation;
            const name = std.fmt.allocPrint(self.allocator, "arg{d}", .{index}) catch return error.OutOfMemory;
            const bound = try self.rememberName(name);
            const access = if (written.contains(arg)) "read_write" else "read";
            try declarations.print("@group(0) @binding({d}) var<storage, {s}> {s}: array<{s}>;\n", .{
                index,
                access,
                bound,
                try wgslStorageScalarType(info.element),
            });
            try self.bind(arg, bound);
            continue;
        }
        const storage_type = try wgslStorageScalarType(try scalarKind(arg.type));
        try declarations.print("@group(0) @binding({d}) var<storage, read> arg{d}_scalar: array<{s}>;\n", .{
            index,
            index,
            storage_type,
        });
        const expr = std.fmt.allocPrint(self.allocator, "arg{d}_scalar[0]", .{index}) catch return error.OutOfMemory;
        try self.rememberAndBind(arg, expr);
    }
}

fn writeFunctionHeader(writer: *std.Io.Writer, entry_name: []const u8) std.Io.Writer.Error!void {
    try writer.print("@compute @workgroup_size(choir_workgroup_size_x, " ++
        "choir_workgroup_size_y, choir_workgroup_size_z)\nfn {s}(\n", .{entry_name});
    try writer.writeAll("    @builtin(global_invocation_id) choir_global_id: vec3<u32>,\n");
    try writer.writeAll("    @builtin(local_invocation_id) choir_local_id: vec3<u32>,\n");
    try writer.writeAll("    @builtin(workgroup_id) choir_workgroup_id: vec3<u32>,\n");
    try writer.writeAll("    @builtin(num_workgroups) choir_num_workgroups: vec3<u32>,\n");
    try writer.writeAll("    @builtin(local_invocation_index) choir_local_index: u32\n");
    try writer.writeAll(") {\n");
}

fn writeHeader(writer: *std.Io.Writer) std.Io.Writer.Error!void {
    try writer.writeAll("override choir_workgroup_size_x: u32 = 1u;\n");
    try writer.writeAll("override choir_workgroup_size_y: u32 = 1u;\n");
    try writer.writeAll("override choir_workgroup_size_z: u32 = 1u;\n\n");
}

fn writeUmulhiHelper(writer: *std.Io.Writer) std.Io.Writer.Error!void {
    try writer.writeAll(
        \\fn choir_umulhi_u32(lhs: u32, rhs: u32) -> u32 {
        \\    let lhs_lo: u32 = lhs & 0xffffu;
        \\    let lhs_hi: u32 = lhs >> 16u;
        \\    let rhs_lo: u32 = rhs & 0xffffu;
        \\    let rhs_hi: u32 = rhs >> 16u;
        \\    let low: u32 = lhs_lo * rhs_lo;
        \\    let mid0: u32 = lhs_lo * rhs_hi;
        \\    let mid1: u32 = lhs_hi * rhs_lo;
        \\    let high: u32 = lhs_hi * rhs_hi;
        \\    let carry: u32 = ((low >> 16u) + (mid0 & 0xffffu) + (mid1 & 0xffffu)) >> 16u;
        \\    return high + (mid0 >> 16u) + (mid1 >> 16u) + carry;
        \\}
        \\
        \\
    );
}

fn emitFloatExtreme(self: *Emitter, op: *ir.Operation, which: text.Extreme) EmitError!bool {
    const result = op.getResult(0) orelse return error.InvalidArtifact;
    if (try scalarKind(result.type) != .f32) return false;
    const out = try self.emitExactExtreme(
        text.floatEncoding(.f32, "f32", "u32").?,
        which,
        try self.require(op.getOperand(0) orelse return error.InvalidArtifact),
        try self.require(op.getOperand(1) orelse return error.InvalidArtifact),
    );
    try self.bind(result, out);
    return true;
}

fn wgslScalarType(kind: ScalarKind) abi.Error![]const u8 {
    return switch (kind) {
        .bool => "bool",
        .index => "i32",
        .i32 => "i32",
        .u32 => "u32",
        .f32 => "f32",
        .i8, .i16, .i64, .u8, .u16, .u64, .f16, .bf16, .f64 => error.UnsupportedOperation,
    };
}

fn wgslStorageScalarType(kind: ScalarKind) abi.Error![]const u8 {
    return switch (kind) {
        .bool => error.UnsupportedOperation,
        else => wgslScalarType(kind),
    };
}
