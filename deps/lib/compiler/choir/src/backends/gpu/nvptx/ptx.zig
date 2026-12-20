const std = @import("std");
const f64_exp = @import("exp.zig");
const f64_log = @import("log.zig");
const control = @import("../control.zig");
const copies = @import("../copies.zig");
const abi = @import("gpu_abi");
const choir_pkg = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
};

const nvptx = @import("root.zig");
const gpu = @import("dialects").gpu;
const subgroup = @import("../subgroup.zig");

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

const EmitError = abi.Error || std.Io.Writer.Error;

const ScalarKind = dialects.arith.ScalarKind;
const gpu_layout = @import("../layout.zig");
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

const LocalReg = struct {
    reg: u32,
    element: ScalarKind,
};

const Value = union(enum) {
    pred: u32,
    u32: u32,
    s32: u32,
    u64: u32,
    f32: u32,
    f32x4: u32,
    f64: u32,
    ptr: u32,
    shared: u32,
    local_reg: LocalReg,
};

const AddressBaseKey = struct {
    space: u32,
    base: usize,
    bytes: u32,
};

const AddressParts = struct {
    reg: u32,
    imm: i64,
};

const max_address_immediate: i64 = 1 << 30;

const PeeledIndex = struct {
    base: ?*ir.Value,
    offset: i64,
};

fn constantIndexValue(value: *ir.Value) ?i64 {
    const def = value.getDefiningOp() orelse return null;
    const op: *ir.Operation = @ptrCast(@alignCast(def));
    if (!std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) return null;
    const constant = ArithDialect.ConstantOp{ .op = op };
    return constant.getIntValue();
}

fn peelIndexOffset(index: *ir.Value) PeeledIndex {
    switch (computeKind(index.type) catch return .{ .base = index, .offset = 0 }) {
        .i64, .u64 => {},
        else => return .{ .base = index, .offset = 0 },
    }
    var current: *ir.Value = index;
    var offset: i64 = 0;
    var depth: u32 = 0;
    while (depth < 16) : (depth += 1) {
        if (constantIndexValue(current)) |value| return .{
            .base = null,
            .offset = std.math.add(i64, offset, value) catch return .{ .base = index, .offset = 0 },
        };
        const def = current.getDefiningOp() orelse break;
        const op: *ir.Operation = @ptrCast(@alignCast(def));
        if (std.mem.eql(u8, op.name.name, ArithDialect.AddOp.operation_name)) {
            const lhs = op.operands.items[0].value;
            const rhs = op.operands.items[1].value;
            if (constantIndexValue(rhs)) |value| {
                offset = std.math.add(i64, offset, value) catch
                    return .{ .base = index, .offset = 0 };
                current = lhs;
                continue;
            }
            if (constantIndexValue(lhs)) |value| {
                offset = std.math.add(i64, offset, value) catch
                    return .{ .base = index, .offset = 0 };
                current = rhs;
                continue;
            }
            break;
        }
        if (std.mem.eql(u8, op.name.name, ArithDialect.SubOp.operation_name)) {
            if (constantIndexValue(op.operands.items[1].value)) |value| {
                offset = std.math.sub(i64, offset, value) catch return .{ .base = index, .offset = 0 };
                current = op.operands.items[0].value;
                continue;
            }
            break;
        }
        break;
    }
    return .{ .base = current, .offset = offset };
}

fn intValueForKind(kind: ScalarKind, reg: u32) Value {
    return switch (kind) {
        .i8, .i16, .i32 => .{ .s32 = reg },
        .index, .u8, .u16, .u32 => .{ .u32 = reg },
        .i64, .u64 => .{ .u64 = reg },
        else => unreachable,
    };
}

const LoopInteger = enum {
    s32,
    s64,

    fn fromType(typ: ir.Type) abi.Error!LoopInteger {
        return switch (try computeKind(typ)) {
            .i32, .u32 => .s32,
            .i64, .u64 => .s64,
            else => error.UnsupportedOperation,
        };
    }

    fn registerFile(self: LoopInteger) []const u8 {
        return switch (self) {
            .s32 => "r",
            .s64 => "rd",
        };
    }

    fn register(self: LoopInteger, emitter: *Emitter, value: Value) abi.Error!u32 {
        return switch (self) {
            .s32 => emitter.asU32(value),
            .s64 => emitter.asU64(value),
        };
    }
};

fn atomicIntegerSuffix(kind: dialects.AtomicRmwKind, element: ScalarKind) abi.Error![]const u8 {
    return switch (kind) {
        .add => "add.u32",
        .min => if (element == .i32) "min.s32" else "min.u32",
        .max => if (element == .i32) "max.s32" else "max.u32",
        .bit_and => "and.b32",
        .bit_or => "or.b32",
        .bit_xor => "xor.b32",
        .exchange => "exch.b32",
    };
}

fn atomicKindSupportsRed(kind: dialects.AtomicRmwKind) bool {
    return switch (kind) {
        .add, .min, .max, .bit_and, .bit_or, .bit_xor => true,
        .exchange => false,
    };
}

pub fn narrowConversionRefusal(source: ScalarKind, result: ScalarKind) ?[]const u8 {
    if ((result == .f16 or result == .bf16) and source == .f64) {
        return "unqualified.f64_narrow_conversion";
    }
    if (result == .bf16 and (source == .i32 or source == .u32 or
        source == .i64 or source == .u64 or source == .index))
    {
        return "unqualified.integer_bfloat_conversion";
    }
    return null;
}

pub fn emitPtx(
    result_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusal: ?*abi.Refusal,
) abi.Error![]u8 {
    return emitPtxRecording(result_allocator, result_allocator, entry_name, module, refusal, null, null);
}

pub fn emitPtxRecording(
    result_allocator: Allocator,
    working_allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    refusal: ?*abi.Refusal,
    cause: ?*?@import("passes").PassCause,
    facts: ?*?abi.body.EmissionResources,
) abi.Error![]u8 {
    if (cause) |slot| slot.* = null;
    if (facts) |slot| slot.* = null;
    try @import("../root.zig").numerics.requireModule(working_allocator, .ptx, module, .{}, refusal, null);
    try @import("../root.zig").requirements.enterRecording(module, .ptx, cause);
    try control.validateTargetModule(working_allocator, module, .{}, refusal);
    var emitter = Emitter.init(working_allocator, entry_name, module);
    defer emitter.deinit();
    const text = emitter.emit(result_allocator) catch |err| return switch (err) {
        error.WriteFailed => error.OutOfMemory,
        else => |other| other,
    };
    if (facts) |slot| slot.* = emitter.statistics();
    return text;
}

const Emitter = struct {
    allocator: Allocator,
    entry_name: []const u8,
    module: *ir.Operation,
    body: std.Io.Writer.Allocating,
    memory_decls: std.Io.Writer.Allocating,
    values: std.AutoHashMapUnmanaged(*const ir.Value, Value) = .{},
    shared_bases: std.AutoHashMapUnmanaged(AddressBaseKey, u32) = .{},
    shared_allocations: std.AutoHashMapUnmanaged(u32, SharedAllocation) = .{},
    pointer_bases: std.AutoHashMapUnmanaged(AddressBaseKey, u32) = .{},
    next_r: u32 = 1,
    next_f: u32 = 1,
    next_fd: u32 = 1,
    next_h: u32 = 1,
    next_rd: u32 = 1,
    next_p: u32 = 1,
    next_shared: u32 = 0,
    next_label: u32 = 0,
    dynamic_shared_alignment: u32 = 0,
    requires_sm80: bool = false,
    requires_sm89_fp8: bool = false,
    uses_f64_exp: bool = false,
    uses_f64_log: bool = false,
    emission_facts: abi.body.EmissionResources = .{ .target = .ptx },

    const OperationHandler = *const fn (*Emitter, *ir.Operation) EmitError!void;
    const SharedAllocation = struct { extent: u32, byte_offset: ?u32 };

    fn init(allocator: Allocator, entry_name: []const u8, module: *ir.Operation) Emitter {
        return .{
            .allocator = allocator,
            .entry_name = entry_name,
            .module = module,
            .body = std.Io.Writer.Allocating.init(allocator),
            .memory_decls = std.Io.Writer.Allocating.init(allocator),
        };
    }

    fn deinit(self: *Emitter) void {
        self.pointer_bases.deinit(self.allocator);
        self.shared_allocations.deinit(self.allocator);
        self.shared_bases.deinit(self.allocator);
        self.values.deinit(self.allocator);
        self.memory_decls.deinit();
        self.body.deinit();
    }

    fn statistics(self: *const Emitter) abi.body.EmissionResources {
        var result = self.emission_facts;
        result.virtual_words = @as(u64, self.next_r) + self.next_f + self.next_h + 2 * @as(u64, self.next_fd) + 2 * @as(u64, self.next_rd);
        result.virtual_predicates = self.next_p;
        return result;
    }

    fn resetAddressBases(self: *Emitter) void {
        self.shared_bases.clearRetainingCapacity();
        self.pointer_bases.clearRetainingCapacity();
    }

    fn emit(self: *Emitter, result_allocator: Allocator) EmitError![]u8 {
        const func = try self.findKernelFunction();
        try self.emitParameterLoads(func);
        try self.emitBlock(func.getEntryBlock());

        var out = std.Io.Writer.Allocating.init(result_allocator);
        errdefer out.deinit();
        try writeHeader(&out.writer, self.requires_sm80, self.requires_sm89_fp8);
        if (self.dynamic_shared_alignment != 0) {
            try out.writer.print("    .extern .shared .align {d} .b8 __choir_dynamic_shared[];\n", .{self.dynamic_shared_alignment});
            try out.writer.writeByte('\n');
        }
        if (self.uses_f64_exp) try f64_exp.writeConstants(&out.writer, self.expSymbol());
        if (self.uses_f64_log) try f64_log.writeConstants(&out.writer, self.logSymbol());
        try self.emitEntryHeader(&out.writer, func);
        try self.emitRegisterDecls(&out.writer);
        try out.writer.writeAll(self.memory_decls.written());
        if (self.memory_decls.written().len != 0) try out.writer.writeByte('\n');
        try out.writer.writeAll(self.body.written());
        try out.writer.writeAll("}\n");
        return out.toOwnedSlice() catch return error.OutOfMemory;
    }

    fn findKernelFunction(self: *Emitter) abi.Error!FuncDialect.FuncOp {
        return control.findKernelFunction(self.module, self.entry_name);
    }

    fn emitParameterLoads(self: *Emitter, func: FuncDialect.FuncOp) EmitError!void {
        const args = func.getArguments();
        for (args, 0..) |arg, index| {
            if (memrefInfo(arg.type)) |memref| {
                if (!isKernelParameterAddressSpace(memref.addr_space)) return error.UnsupportedOperation;
                const raw = self.allocPtr();
                const ptr = self.allocPtr();
                try self.line("    ld.param.u64       %rd{d}, [param{d}];", .{ raw, index });
                try self.line("    cvta.to.global.u64 %rd{d}, %rd{d};", .{ ptr, raw });
                try self.bind(arg, .{ .ptr = ptr });
                continue;
            }
            switch (try scalarKind(arg.type)) {
                .i64, .u64 => {
                    const reg = self.allocU64();
                    try self.line("    ld.param.u64       %rd{d}, [param{d}];", .{ reg, index });
                    try self.bind(arg, .{ .u64 = reg });
                },
                .index, .u8, .u16, .u32 => {
                    const reg = self.allocU32();
                    try self.line("    ld.param.u32       %r{d}, [param{d}];", .{ reg, index });
                    try self.bind(arg, .{ .u32 = reg });
                },
                .i8, .i16, .i32 => {
                    const reg = self.allocU32();
                    try self.line("    ld.param.u32       %r{d}, [param{d}];", .{ reg, index });
                    try self.bind(arg, .{ .s32 = reg });
                },
                .f32 => {
                    const reg = self.allocF32();
                    try self.line("    ld.param.f32       %f{d}, [param{d}];", .{ reg, index });
                    try self.bind(arg, .{ .f32 = reg });
                },
                .f64 => {
                    const reg = self.allocF64();
                    try self.line("    ld.param.f64       %fd{d}, [param{d}];", .{ reg, index });
                    try self.bind(arg, .{ .f64 = reg });
                },
                .bool, .f16, .bf16 => return error.UnsupportedOperation,
            }
        }
        if (args.len != 0) try self.body.writer.writeByte('\n');
    }

    fn parameterByteSize(typ: ir.Type) abi.Error!u32 {
        if (memrefInfo(typ)) |memref| {
            if (!isKernelParameterAddressSpace(memref.addr_space)) return error.UnsupportedOperation;
            return 8;
        }
        return switch (try scalarKind(typ)) {
            .i64, .u64, .f64 => 8,
            .index, .i8, .i16, .i32, .u8, .u16, .u32, .f32 => 4,
            .bool, .f16, .bf16 => error.UnsupportedOperation,
        };
    }

    fn emitEntryHeader(self: *Emitter, writer: *std.Io.Writer, func: FuncDialect.FuncOp) EmitError!void {
        try writer.print(".visible .entry {s}(\n", .{self.entry_name});
        const args = func.getArguments();
        for (args, 0..) |arg, index| {
            const size = try parameterByteSize(arg.type);
            const last = std.math.add(u64, self.emission_facts.parameter_bytes, size - 1) catch return error.InvalidArtifact;
            const at = last & ~(@as(u64, size) - 1);
            self.emission_facts.parameter_bytes = std.math.add(u64, at, size) catch return error.InvalidArtifact;
            self.emission_facts.parameter_alignment = @max(self.emission_facts.parameter_alignment, size);
            const suffix = if (index + 1 == args.len) "" else ",";
            if (memrefInfo(arg.type)) |memref| {
                if (!isKernelParameterAddressSpace(memref.addr_space)) return error.UnsupportedOperation;
                try writer.print("    .param .u64 param{d}{s}\n", .{ index, suffix });
                continue;
            }
            switch (try scalarKind(arg.type)) {
                .i64, .u64 => try writer.print("    .param .u64 param{d}{s}\n", .{ index, suffix }),
                .index, .i8, .i16, .i32, .u8, .u16, .u32 => try writer.print("    .param .u32 param{d}{s}\n", .{ index, suffix }),
                .f32 => try writer.print("    .param .f32 param{d}{s}\n", .{ index, suffix }),
                .f64 => try writer.print("    .param .f64 param{d}{s}\n", .{ index, suffix }),
                .bool, .f16, .bf16 => return error.UnsupportedOperation,
            }
        }
        try writer.writeAll(")\n{\n");
    }

    fn emitRegisterDecls(self: *Emitter, writer: *std.Io.Writer) EmitError!void {
        try writer.print("    .reg .b32   %r<{d}>;\n", .{@max(self.next_r, 1)});
        try writer.print("    .reg .f32   %f<{d}>;\n", .{@max(self.next_f, 1)});
        try writer.print("    .reg .f64   %fd<{d}>;\n", .{@max(self.next_fd, 1)});
        try writer.print("    .reg .b16   %h<{d}>;\n", .{@max(self.next_h, 1)});
        try writer.print("    .reg .b64   %rd<{d}>;\n", .{@max(self.next_rd, 1)});
        try writer.print("    .reg .pred  %p<{d}>;\n\n", .{@max(self.next_p, 1)});
    }

    fn emitBlock(self: *Emitter, block: *ir.Block) EmitError!void {
        self.resetAddressBases();
        var ops = block.getOperations();
        while (ops.next()) |op| {
            try self.emitOperation(op);
        }
        self.resetAddressBases();
    }

    fn emitOperation(self: *Emitter, op: *ir.Operation) EmitError!void {
        const handler = operation_emitters.get(op.name.name) orelse return error.UnsupportedOperation;
        try handler(self, op);
        for (op.results.items) |*result| try self.narrowResult(op, result);
    }

    fn narrowResult(self: *Emitter, op: *ir.Operation, result: *ir.Value) EmitError!void {
        const kind = scalar_kinds.kindFromType(result.type) orelse return;
        if (kind == .f16 or kind == .bf16) {
            inline for (.{
                NvptxDialect.LoadGlobalOp.operation_name,
                NvptxDialect.LoadLocalOp.operation_name,
                NvptxDialect.LoadSharedOp.operation_name,
                ArithDialect.SelectOp.operation_name,
                ArithDialect.NegOp.operation_name,
                ArithDialect.AbsOp.operation_name,
                ScfDialect.IfOp.operation_name,
                ScfDialect.ForOp.operation_name,
                ScfDialect.WhileOp.operation_name,
            }) |name| if (std.mem.eql(u8, op.name.name, name)) return;
            if (std.mem.eql(u8, op.name.name, ArithDialect.CastOp.operation_name) and
                op.operands.items[0].value.type.eql(result.type)) return;
            const input = try self.require(result);
            const rounded = if (kind == .bf16)
                try self.emitBf16BitsToF32(try self.emitF32ToBf16Bits(input))
            else rounded: {
                const half = self.allocB16();
                const out = self.allocF32();
                try self.line("    cvt.rn.f16.f32     %h{d}, %f{d};", .{ half, try self.asF32(input) });
                try self.line("    cvt.f32.f16        %f{d}, %h{d};", .{ out, half });
                break :rounded out;
            };
            try self.bind(result, .{ .f32 = rounded });
            return;
        }
        const bits = gpu_layout.narrowIntegerBits(kind) orelse return;
        const input = try self.asU32(try self.require(result));
        const out = try self.narrowRegister(input, bits, kind == .i8 or kind == .i16);
        try self.bind(result, intValueForKind(kind, out));
    }

    fn narrowRegister(self: *Emitter, input: u32, bits: u5, signed: bool) EmitError!u32 {
        switch (bits) {
            8, 16 => {},
            else => unreachable,
        }
        const out = self.allocU32();
        if (signed) {
            const shift: u6 = 32 - @as(u6, bits);
            try self.line("    shl.b32            %r{d}, %r{d}, {d};", .{ out, input, shift });
            try self.line("    shr.s32            %r{d}, %r{d}, {d};", .{ out, out, shift });
        } else {
            const mask = (@as(u32, 1) << bits) - 1;
            try self.line("    and.b32            %r{d}, %r{d}, {d};", .{ out, input, mask });
        }
        return out;
    }

    const operation_emitters = std.StaticStringMap(OperationHandler).initComptime(.{
        .{ FuncDialect.ReturnOp.operation_name, lineHandler("    ret;") },
        .{ NvptxDialect.ThreadIdxOp.operation_name, dimHandler(NvptxDialect.ThreadIdxOp, "tid") },
        .{ NvptxDialect.BlockIdxOp.operation_name, dimHandler(NvptxDialect.BlockIdxOp, "ctaid") },
        .{ NvptxDialect.BlockDimOp.operation_name, dimHandler(NvptxDialect.BlockDimOp, "ntid") },
        .{ NvptxDialect.GridDimOp.operation_name, dimHandler(NvptxDialect.GridDimOp, "nctaid") },
        .{ NvptxDialect.Barrier0Op.operation_name, lineHandler("    bar.sync           0;") },
        .{ NvptxDialect.WarpBarrierAllOp.operation_name, lineHandler("    bar.warp.sync      0xffffffff;") },
        .{
            NvptxDialect.LoadGlobalOp.operation_name,
            wrappedHandler(NvptxDialect.LoadGlobalOp, emitNvptxGlobalLoad),
        },
        .{
            NvptxDialect.LoadLocalOp.operation_name,
            wrappedHandler(NvptxDialect.LoadLocalOp, emitNvptxLocalLoad),
        },
        .{
            NvptxDialect.LoadSharedOp.operation_name,
            wrappedHandler(NvptxDialect.LoadSharedOp, emitNvptxSharedLoad),
        },
        .{
            NvptxDialect.StoreGlobalOp.operation_name,
            wrappedHandler(NvptxDialect.StoreGlobalOp, emitNvptxGlobalStore),
        },
        .{
            NvptxDialect.StoreLocalOp.operation_name,
            wrappedHandler(NvptxDialect.StoreLocalOp, emitNvptxLocalStore),
        },
        .{
            NvptxDialect.StoreSharedOp.operation_name,
            wrappedHandler(NvptxDialect.StoreSharedOp, emitNvptxSharedStore),
        },
        .{
            NvptxDialect.AtomicGlobalOp.operation_name,
            wrappedHandler(NvptxDialect.AtomicGlobalOp, emitNvptxGlobalAtomic),
        },
        .{
            NvptxDialect.AtomicSharedOp.operation_name,
            wrappedHandler(NvptxDialect.AtomicSharedOp, emitNvptxSharedAtomic),
        },
        .{
            NvptxDialect.AtomicCasGlobalOp.operation_name,
            wrappedHandler(NvptxDialect.AtomicCasGlobalOp, emitNvptxGlobalAtomicCas),
        },
        .{
            NvptxDialect.AtomicCasSharedOp.operation_name,
            wrappedHandler(NvptxDialect.AtomicCasSharedOp, emitNvptxSharedAtomicCas),
        },
        .{ NvptxDialect.LaneIdOp.operation_name, specialHandler("laneid") },
        .{ NvptxDialect.WarpIdOp.operation_name, rawHandler(emitWarpIndex) },
        .{
            NvptxDialect.SyncWarpOp.operation_name,
            wrappedHandler(NvptxDialect.SyncWarpOp, emitSyncWarp),
        },
        .{
            NvptxDialect.ActiveMaskOp.operation_name,
            wrappedHandler(NvptxDialect.ActiveMaskOp, emitActiveMask),
        },
        .{ NvptxDialect.AllSyncOp.operation_name, voteHandler(NvptxDialect.AllSyncOp, "all") },
        .{ NvptxDialect.AnySyncOp.operation_name, voteHandler(NvptxDialect.AnySyncOp, "any") },
        .{
            NvptxDialect.BallotSyncOp.operation_name,
            wrappedHandler(NvptxDialect.BallotSyncOp, emitBallotSync),
        },
        .{
            NvptxDialect.ShflSyncOp.operation_name,
            wrappedHandler(NvptxDialect.ShflSyncOp, emitShflSync),
        },
        .{
            NvptxDialect.WarpReduceOp.operation_name,
            wrappedHandler(NvptxDialect.WarpReduceOp, emitWarpReduce),
        },
        .{
            NvptxDialect.WarpScanOp.operation_name,
            wrappedHandler(NvptxDialect.WarpScanOp, emitWarpScan),
        },
        .{
            NvptxDialect.MmaSyncOp.operation_name,
            wrappedHandler(NvptxDialect.MmaSyncOp, emitMmaSync),
        },
        .{
            NvptxDialect.ClockOp.operation_name,
            rawHandler(emitClock),
        },
        .{
            NvptxDialect.GlobalTimerOp.operation_name,
            rawHandler(emitGlobalTimer),
        },
        .{
            NvptxDialect.FenceDeviceOp.operation_name,
            wrappedHandler(NvptxDialect.FenceDeviceOp, emitFence),
        },
        .{
            NvptxDialect.CpAsyncSharedOp.operation_name,
            wrappedHandler(NvptxDialect.CpAsyncSharedOp, emitCpAsyncShared),
        },
        .{
            NvptxDialect.CpAsyncCommitOp.operation_name,
            wrappedHandler(NvptxDialect.CpAsyncCommitOp, emitCpAsyncCommit),
        },
        .{
            NvptxDialect.CpAsyncWaitOp.operation_name,
            wrappedHandler(NvptxDialect.CpAsyncWaitOp, emitCpAsyncWait),
        },
        .{
            MemrefDialect.AllocOp.operation_name,
            wrappedHandler(MemrefDialect.AllocOp, emitAlloc),
        },
        .{
            MemrefDialect.AllocaOp.operation_name,
            wrappedHandler(MemrefDialect.AllocaOp, emitAlloca),
        },
        .{
            ArithDialect.ConstantOp.operation_name,
            wrappedHandler(ArithDialect.ConstantOp, emitConstant),
        },
        .{ ArithDialect.AddOp.operation_name, binaryHandler("add") },
        .{ ArithDialect.SubOp.operation_name, binaryHandler("sub") },
        .{ ArithDialect.MulOp.operation_name, binaryHandler("mul") },
        .{ ArithDialect.UmulhiOp.operation_name, rawHandler(emitUmulhi) },
        .{ ArithDialect.DivOp.operation_name, rawHandler(emitDiv) },
        .{ ArithDialect.RemOp.operation_name, rawHandler(emitRem) },
        .{ ArithDialect.NegOp.operation_name, rawHandler(emitNeg) },
        .{ ArithDialect.AbsOp.operation_name, rawHandler(emitAbs) },
        .{ ArithDialect.SqrtOp.operation_name, rawHandler(emitSqrt) },
        .{ ArithDialect.MaxOp.operation_name, binaryHandler("max") },
        .{ ArithDialect.MinOp.operation_name, binaryHandler("min") },
        .{ ArithDialect.AndOp.operation_name, bitwiseHandler("and") },
        .{ ArithDialect.OrOp.operation_name, bitwiseHandler("or") },
        .{ ArithDialect.XorOp.operation_name, bitwiseHandler("xor") },
        .{ ArithDialect.NotOp.operation_name, rawHandler(emitNot) },
        .{ ArithDialect.PopCountOp.operation_name, rawHandler(emitPopCount) },
        .{ ArithDialect.ShlOp.operation_name, shiftHandler("shl.b32") },
        .{ ArithDialect.ShrOp.operation_name, shiftHandler("shr.s32") },
        .{ ArithDialect.UshrOp.operation_name, shiftHandler("shr.u32") },
        .{
            ArithDialect.CmpOp.operation_name,
            wrappedHandler(ArithDialect.CmpOp, emitCompare),
        },
        .{ ArithDialect.SelectOp.operation_name, rawHandler(emitSelect) },
        .{
            ArithDialect.CastOp.operation_name,
            wrappedHandler(ArithDialect.CastOp, emitCast),
        },
        .{ ArithDialect.BitcastOp.operation_name, rawHandler(emitBitcast) },
        .{ ArithDialect.ExpOp.operation_name, rawHandler(emitExp) },
        .{ ArithDialect.TanhOp.operation_name, rawHandler(emitTanh) },
        .{ ArithDialect.LogOp.operation_name, rawHandler(emitLog) },
        .{ ArithDialect.Exp2Op.operation_name, floatUnaryHandler("ex2.approx") },
        .{ ArithDialect.Log2Op.operation_name, floatUnaryHandler("lg2.approx") },
        .{ ArithDialect.SinOp.operation_name, floatUnaryHandler("sin.approx") },
        .{ ArithDialect.CosOp.operation_name, floatUnaryHandler("cos.approx") },
        .{ ArithDialect.FloorOp.operation_name, floatIntegralUnaryHandler("cvt.rmi") },
        .{ ArithDialect.RoundOp.operation_name, rawHandler(emitRound) },
        .{ ArithDialect.TruncOp.operation_name, floatIntegralUnaryHandler("cvt.rzi") },
        .{ ArithDialect.Tf32RoundOp.operation_name, rawHandler(emitTf32Round) },
        .{ ArithDialect.FmaOp.operation_name, rawHandler(emitFma) },
        .{ ArithDialect.ExtractOp.operation_name, rawHandler(emitVecExtract) },
        .{ ArithDialect.SplatOp.operation_name, rawHandler(emitVecSplat) },
        .{ ArithDialect.InsertOp.operation_name, rawHandler(emitVecInsert) },
        .{ ScfDialect.IfOp.operation_name, wrappedHandler(ScfDialect.IfOp, emitIf) },
        .{ ScfDialect.ForOp.operation_name, wrappedHandler(ScfDialect.ForOp, emitFor) },
        .{ ScfDialect.WhileOp.operation_name, wrappedHandler(ScfDialect.WhileOp, emitWhile) },
    });

    fn lineHandler(comptime text: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                _ = op;
                try self.line(text, .{});
            }
        }.emit;
    }

    fn dimHandler(comptime OpType: type, comptime register: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                const wrapped_op = OpType{ .op = op };
                try self.emitDimRegister(op, wrapped_op.getDimension() orelse return error.InvalidArtifact, register);
            }
        }.emit;
    }

    fn specialHandler(comptime register: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                try self.emitSpecialRegister(op, register);
            }
        }.emit;
    }

    fn voteHandler(comptime OpType: type, comptime kind: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                const wrapped_op = OpType{ .op = op };
                try self.emitVoteSync(wrapped_op.getResult(), wrapped_op.getMask(), wrapped_op.getPredicate(), kind);
            }
        }.emit;
    }

    fn wrappedHandler(
        comptime OpType: type,
        comptime method: fn (*Emitter, OpType) EmitError!void,
    ) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                try method(self, OpType{ .op = op });
            }
        }.emit;
    }

    fn rawHandler(comptime method: fn (*Emitter, *ir.Operation) EmitError!void) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                try method(self, op);
            }
        }.emit;
    }

    fn binaryHandler(comptime mnemonic: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                try self.emitBinary(op, mnemonic);
            }
        }.emit;
    }

    fn bitwiseHandler(comptime mnemonic: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                try self.emitBitwise(op, mnemonic);
            }
        }.emit;
    }

    fn shiftHandler(comptime mnemonic: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                try self.emitShift(op, mnemonic);
            }
        }.emit;
    }

    fn floatUnaryHandler(comptime mnemonic: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                try self.emitFloatUnary(op, mnemonic);
            }
        }.emit;
    }

    fn floatIntegralUnaryHandler(comptime mnemonic: []const u8) OperationHandler {
        return struct {
            fn emit(self: *Emitter, op: *ir.Operation) EmitError!void {
                try self.emitFloatIntegralUnary(op, mnemonic);
            }
        }.emit;
    }
    fn bindBuiltin(self: *Emitter, result: *ir.Value, reg: u32) EmitError!void {
        if ((try scalarKind(result.type)) == .u64) {
            const wide = self.allocU64();
            try self.line("    cvt.u64.u32 %rd{d}, %r{d};", .{ wide, reg });
            try self.bind(result, .{ .u64 = wide });
        } else try self.bind(result, .{ .u32 = reg });
    }

    fn emitDimRegister(self: *Emitter, op: *ir.Operation, dim: gpu.Dimension, comptime ptx_name: []const u8) EmitError!void {
        const out = self.allocU32();
        try self.line("    mov.u32            %r{d}, %{s}.{s};", .{ out, ptx_name, dimName(dim) });
        try self.bindBuiltin(op.getResult(0) orelse return error.InvalidArtifact, out);
    }

    fn emitSpecialRegister(self: *Emitter, op: *ir.Operation, comptime ptx_name: []const u8) EmitError!void {
        const out = self.allocU32();
        try self.line("    mov.u32            %r{d}, %{s};", .{ out, ptx_name });
        try self.bindBuiltin(op.getResult(0) orelse return error.InvalidArtifact, out);
    }

    fn emitWarpIndex(self: *Emitter, op: *ir.Operation) EmitError!void {
        const tid_z = self.allocU32();
        try self.line("    mov.u32            %r{d}, %tid.z;", .{tid_z});
        const ntid_y = self.allocU32();
        try self.line("    mov.u32            %r{d}, %ntid.y;", .{ntid_y});
        const tid_y = self.allocU32();
        try self.line("    mov.u32            %r{d}, %tid.y;", .{tid_y});
        const ntid_x = self.allocU32();
        try self.line("    mov.u32            %r{d}, %ntid.x;", .{ntid_x});
        const tid_x = self.allocU32();
        try self.line("    mov.u32            %r{d}, %tid.x;", .{tid_x});
        const plane = self.allocU32();
        try self.line("    mul.lo.u32         %r{d}, %r{d}, %r{d};", .{ plane, tid_z, ntid_y });
        const row = self.allocU32();
        try self.line("    add.u32            %r{d}, %r{d}, %r{d};", .{ row, plane, tid_y });
        const scaled = self.allocU32();
        try self.line("    mul.lo.u32         %r{d}, %r{d}, %r{d};", .{ scaled, row, ntid_x });
        const linear = self.allocU32();
        try self.line("    add.u32            %r{d}, %r{d}, %r{d};", .{ linear, scaled, tid_x });
        const out = self.allocU32();
        try self.line("    shr.u32            %r{d}, %r{d}, 5;", .{ out, linear });
        try self.bindBuiltin(op.getResult(0) orelse return error.InvalidArtifact, out);
    }

    fn emitFence(self: *Emitter, op: NvptxDialect.FenceDeviceOp) EmitError!void {
        const ordering = op.getOrdering() orelse {
            try self.line("    membar.gl;", .{});
            return;
        };
        self.requires_sm80 = true;
        const scope_str: []const u8 = if (op.getScope()) |scope| switch (scope) {
            .block => "cta",
            .system => "sys",
            else => "gpu",
        } else "gpu";
        const ord_str: []const u8 = switch (ordering) {
            .seq_cst => "sc",
            else => "acq_rel",
        };
        try self.line("    fence.{s}.{s};", .{ ord_str, scope_str });
    }

    fn emitSyncWarp(self: *Emitter, op: NvptxDialect.SyncWarpOp) EmitError!void {
        const mask = try self.asU32(try self.require(op.getMask()));
        try self.line("    bar.warp.sync      %r{d};", .{mask});
    }

    fn emitActiveMask(self: *Emitter, op: NvptxDialect.ActiveMaskOp) EmitError!void {
        const out = self.allocU32();
        try self.line("    activemask.b32     %r{d};", .{out});
        try self.bind(op.getResult(), .{ .u32 = out });
    }

    fn emitVoteSync(
        self: *Emitter,
        result: *ir.Value,
        mask_value: *ir.Value,
        predicate_value: *ir.Value,
        comptime mode: []const u8,
    ) EmitError!void {
        if ((try scalarKind(result.type)) != .bool) return error.UnsupportedOperation;
        const mask = try self.asU32(try self.require(mask_value));
        const predicate = try self.asPred(try self.require(predicate_value));
        const out = self.allocPred();
        try self.line("    vote.sync.{s}.pred %p{d}, %p{d}, %r{d};", .{ mode, out, predicate, mask });
        try self.bind(result, .{ .pred = out });
    }

    fn emitBallotSync(self: *Emitter, op: NvptxDialect.BallotSyncOp) EmitError!void {
        const mask = try self.asU32(try self.require(op.getMask()));
        const predicate = try self.asPred(try self.require(op.getPredicate()));
        const out = self.allocU32();
        try self.line("    vote.sync.ballot.b32 %r{d}, %p{d}, %r{d};", .{ out, predicate, mask });
        try self.bind(op.getResult(), .{ .u32 = out });
    }

    fn emitShflSync(self: *Emitter, op: NvptxDialect.ShflSyncOp) EmitError!void {
        const result = op.getResult();
        const mask = try self.asU32(try self.require(op.getMask()));
        const lane_or_delta = try self.asU32(try self.require(op.getLaneOrDelta()));
        const shuffle_mode = op.getMode() orelse return error.InvalidArtifact;
        const mode = ptxShuffleMode(shuffle_mode);
        const clamp: u32 = if (shuffle_mode == .up) 0 else 31;
        const src = try self.require(op.getSrc());
        switch (try scalarKind(result.type)) {
            .u64 => {
                const out = try self.wideShuffle(mode, try self.asU64(src), lane_or_delta, mask, clamp, null);
                try self.bind(result, .{ .u64 = out });
            },
            .i64 => return error.UnsupportedOperation,
            .index, .i8, .i16, .i32, .u8, .u16, .u32 => {
                const out = self.allocU32();
                try self.line("    shfl.sync.{s}.b32  %r{d}, %r{d}, %r{d}, {d}, %r{d};", .{ mode, out, try self.asU32(src), lane_or_delta, clamp, mask });
                try self.bind(result, intValueForKind(try scalarKind(result.type), out));
            },
            .f32 => {
                const src_bits = self.allocU32();
                const out_bits = self.allocU32();
                const out = self.allocF32();
                try self.line("    mov.b32            %r{d}, %f{d};", .{ src_bits, try self.asF32(src) });
                try self.line("    shfl.sync.{s}.b32  %r{d}, %r{d}, %r{d}, {d}, %r{d};", .{ mode, out_bits, src_bits, lane_or_delta, clamp, mask });
                try self.line("    mov.b32            %f{d}, %r{d};", .{ out, out_bits });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const src_lo = self.allocU32();
                const src_hi = self.allocU32();
                const out_lo = self.allocU32();
                const out_hi = self.allocU32();
                const out = self.allocF64();
                try self.emitF64Unpack(src_lo, src_hi, try self.asF64(src));
                try self.line("    shfl.sync.{s}.b32  %r{d}, %r{d}, %r{d}, {d}, %r{d};", .{ mode, out_lo, src_lo, lane_or_delta, clamp, mask });
                try self.line("    shfl.sync.{s}.b32  %r{d}, %r{d}, %r{d}, {d}, %r{d};", .{ mode, out_hi, src_hi, lane_or_delta, clamp, mask });
                try self.emitF64Pack(out, out_lo, out_hi);
                try self.bind(result, .{ .f64 = out });
            },
            .f16, .bf16 => return error.UnsupportedOperation,
            .bool => return error.UnsupportedOperation,
        }
    }

    fn emitWarpReduce(self: *Emitter, op: NvptxDialect.WarpReduceOp) EmitError!void {
        const result = op.getResult();
        try self.requireFullWarpMask(op.getMask());
        const mask = try self.asU32(try self.require(op.getMask()));
        const value = try self.require(op.getValue());
        const op_kind = op.getOpKind() orelse return error.InvalidArtifact;
        switch (try scalarKind(result.type)) {
            .u64, .i64 => try self.emitWideWarp(result, mask, value, op_kind, null),
            .index, .i8, .i16, .i32, .u8, .u16, .u32 => {
                const accumulator = self.allocU32();
                try self.emitMove(.{ .u32 = accumulator }, value);
                const unsigned = !dialects.arith.scalarKindIsSignedInteger(try scalarKind(result.type));
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    const other = self.allocU32();
                    try self.line("    shfl.sync.bfly.b32 %r{d}, %r{d}, {d}, 0x1f, %r{d};", .{ other, accumulator, delta, mask });
                    try self.emitWarpIntegerCombine(null, accumulator, other, op_kind, unsigned);
                }
                try self.bind(result, intValueForKind(try scalarKind(result.type), accumulator));
            },
            .f32 => {
                const accumulator = self.allocF32();
                try self.emitMove(.{ .f32 = accumulator }, value);
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    const bits = self.allocU32();
                    const other_bits = self.allocU32();
                    const other = self.allocF32();
                    try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, accumulator });
                    try self.line("    shfl.sync.bfly.b32 %r{d}, %r{d}, {d}, 0x1f, %r{d};", .{ other_bits, bits, delta, mask });
                    try self.line("    mov.b32            %f{d}, %r{d};", .{ other, other_bits });
                    try self.emitWarpFloatCombine(null, accumulator, other, op_kind);
                }
                try self.bind(result, .{ .f32 = accumulator });
            },
            .f64 => {
                const accumulator = self.allocF64();
                try self.emitMove(.{ .f64 = accumulator }, value);
                inline for (subgroup.warp_reduce_deltas) |delta| {
                    const bits_lo = self.allocU32();
                    const bits_hi = self.allocU32();
                    const other_lo = self.allocU32();
                    const other_hi = self.allocU32();
                    const other = self.allocF64();
                    try self.emitF64Unpack(bits_lo, bits_hi, accumulator);
                    try self.line("    shfl.sync.bfly.b32 %r{d}, %r{d}, {d}, 0x1f, %r{d};", .{ other_lo, bits_lo, delta, mask });
                    try self.line("    shfl.sync.bfly.b32 %r{d}, %r{d}, {d}, 0x1f, %r{d};", .{ other_hi, bits_hi, delta, mask });
                    try self.emitF64Pack(other, other_lo, other_hi);
                    try self.emitWarpF64Combine(null, accumulator, other, op_kind);
                }
                if (op_kind == .min or op_kind == .max) try self.emitF64CanonicalNan(accumulator);
                try self.bind(result, .{ .f64 = accumulator });
            },
            .f16, .bf16 => return error.UnsupportedOperation,
            .bool => return error.UnsupportedOperation,
        }
    }

    fn emitWarpScan(self: *Emitter, op: NvptxDialect.WarpScanOp) EmitError!void {
        const result = op.getResult();
        try self.requireFullWarpMask(op.getMask());
        const mask = try self.asU32(try self.require(op.getMask()));
        const value = try self.require(op.getValue());
        const op_kind = op.getOpKind() orelse return error.InvalidArtifact;
        switch (try scalarKind(result.type)) {
            .u64, .i64 => try self.emitWideWarp(result, mask, value, op_kind, op.isInclusive()),
            .index, .i8, .i16, .i32, .u8, .u16, .u32 => try self.emitWarpIntegerScan(result, mask, value, op_kind, op.isInclusive()),
            .f32 => try self.emitWarpFloatScan(result, mask, value, op_kind, op.isInclusive()),
            .f16, .bf16 => return error.UnsupportedOperation,
            .f64 => try self.emitWarpF64Scan(result, mask, value, op_kind, op.isInclusive()),
            .bool => return error.UnsupportedOperation,
        }
    }

    fn wideShuffle(self: *Emitter, mode: []const u8, value: u32, lane: u32, mask: u32, clamp: u32, valid: ?u32) EmitError!u32 {
        const lo = self.allocU32();
        const hi = self.allocU32();
        const out_lo = self.allocU32();
        const out_hi = self.allocU32();
        const out = self.allocU64();
        try self.line("    mov.b64 {{%r{d}, %r{d}}}, %rd{d};", .{ lo, hi, value });
        if (valid) |pred| {
            try self.line("    shfl.sync.{s}.b32 %r{d}|%p{d}, %r{d}, %r{d}, {d}, %r{d};", .{ mode, out_lo, pred, lo, lane, clamp, mask });
        } else try self.line("    shfl.sync.{s}.b32 %r{d}, %r{d}, %r{d}, {d}, %r{d};", .{ mode, out_lo, lo, lane, clamp, mask });
        try self.line("    shfl.sync.{s}.b32 %r{d}, %r{d}, %r{d}, {d}, %r{d};", .{ mode, out_hi, hi, lane, clamp, mask });
        try self.line("    mov.b64 %rd{d}, {{%r{d}, %r{d}}};", .{ out, out_lo, out_hi });
        return out;
    }

    fn emitWideWarp(self: *Emitter, result: *ir.Value, mask: u32, value: Value, kind: gpu.WarpOpKind, scan: ?bool) EmitError!void {
        const accumulator = self.allocU64();
        try self.emitMove(.{ .u64 = accumulator }, value);
        const signed = (try scalarKind(result.type)) == .i64;
        const mnemonic: []const u8 = switch (kind) {
            .add => "add.u64",
            .min => if (signed) "min.s64" else "min.u64",
            .max => if (signed) "max.s64" else "max.u64",
            .and_ => "and.b64",
            .or_ => "or.b64",
            .xor => "xor.b64",
        };
        const offsets = if (scan != null) subgroup.warp_scan_offsets else subgroup.warp_reduce_deltas;
        for (offsets) |offset| {
            const lane = self.allocU32();
            try self.line("    mov.u32 %r{d}, {d};", .{ lane, offset });
            const valid = self.allocPred();
            const other = try self.wideShuffle(if (scan != null) "up" else "bfly", accumulator, lane, mask, if (scan != null) 0 else 31, valid);
            try self.line("    @%p{d} {s} %rd{d}, %rd{d}, %rd{d};", .{ valid, mnemonic, accumulator, accumulator, other });
        }
        if (scan != null and !scan.?) {
            const one = self.allocU32();
            try self.line("    mov.u32 %r{d}, 1;", .{one});
            const valid = self.allocPred();
            const previous = try self.wideShuffle("up", accumulator, one, mask, 0, valid);
            const identity: u64 = switch (kind) {
                .min => if (signed) std.math.maxInt(i64) else std.math.maxInt(u64),
                .max => if (signed) @as(u64, 1) << 63 else 0,
                .and_ => std.math.maxInt(u64),
                .add, .or_, .xor => 0,
            };
            try self.line("    mov.u64 %rd{d}, {d};", .{ accumulator, identity });
            try self.line("    @%p{d} mov.u64 %rd{d}, %rd{d};", .{ valid, accumulator, previous });
        }
        try self.bind(result, .{ .u64 = accumulator });
    }

    fn emitWarpIntegerScan(
        self: *Emitter,
        result: *ir.Value,
        mask: u32,
        value: Value,
        op_kind: gpu.WarpOpKind,
        inclusive: bool,
    ) EmitError!void {
        const accumulator = self.allocU32();
        try self.emitMove(.{ .u32 = accumulator }, value);
        const unsigned = !dialects.arith.scalarKindIsSignedInteger(try scalarKind(result.type));
        inline for (subgroup.warp_scan_offsets) |offset| {
            const other = self.allocU32();
            const valid = self.allocPred();
            try self.line("    shfl.sync.up.b32   %r{d}|%p{d}, %r{d}, {d}, 0x0, %r{d};", .{ other, valid, accumulator, offset, mask });
            try self.emitWarpIntegerCombine(valid, accumulator, other, op_kind, unsigned);
        }
        if (inclusive) {
            try self.bind(result, intValueForKind(try scalarKind(result.type), accumulator));
            return;
        }

        const previous = self.allocU32();
        const previous_valid = self.allocPred();
        const out = self.allocU32();
        try self.line("    shfl.sync.up.b32   %r{d}|%p{d}, %r{d}, 1, 0x0, %r{d};", .{ previous, previous_valid, accumulator, mask });
        try self.emitWarpIntegerIdentity(out, op_kind, unsigned);
        try self.line("    @%p{d} mov.u32     %r{d}, %r{d};", .{ previous_valid, out, previous });
        try self.bind(result, intValueForKind(try scalarKind(result.type), out));
    }

    fn emitWarpFloatScan(
        self: *Emitter,
        result: *ir.Value,
        mask: u32,
        value: Value,
        op_kind: gpu.WarpOpKind,
        inclusive: bool,
    ) EmitError!void {
        const accumulator = self.allocF32();
        try self.emitMove(.{ .f32 = accumulator }, value);
        inline for (subgroup.warp_scan_offsets) |offset| {
            const bits = self.allocU32();
            const other_bits = self.allocU32();
            const other = self.allocF32();
            const valid = self.allocPred();
            try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, accumulator });
            try self.line("    shfl.sync.up.b32   %r{d}|%p{d}, %r{d}, {d}, 0x0, %r{d};", .{ other_bits, valid, bits, offset, mask });
            try self.line("    mov.b32            %f{d}, %r{d};", .{ other, other_bits });
            try self.emitWarpFloatCombine(valid, accumulator, other, op_kind);
        }
        if (inclusive) {
            try self.bind(result, .{ .f32 = accumulator });
            return;
        }

        const bits = self.allocU32();
        const previous_bits = self.allocU32();
        const previous = self.allocF32();
        const previous_valid = self.allocPred();
        const out = self.allocF32();
        try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, accumulator });
        try self.line("    shfl.sync.up.b32   %r{d}|%p{d}, %r{d}, 1, 0x0, %r{d};", .{ previous_bits, previous_valid, bits, mask });
        try self.line("    mov.b32            %f{d}, %r{d};", .{ previous, previous_bits });
        try self.emitWarpFloatIdentity(out, op_kind);
        try self.line("    @%p{d} mov.f32     %f{d}, %f{d};", .{ previous_valid, out, previous });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitWarpF64Scan(
        self: *Emitter,
        result: *ir.Value,
        mask: u32,
        value: Value,
        op_kind: gpu.WarpOpKind,
        inclusive: bool,
    ) EmitError!void {
        const accumulator = self.allocF64();
        try self.emitMove(.{ .f64 = accumulator }, value);
        inline for (subgroup.warp_scan_offsets) |offset| {
            const valid = self.allocPred();
            const other = try self.emitF64WarpUp(accumulator, offset, valid, mask);
            try self.emitWarpF64Combine(valid, accumulator, other, op_kind);
        }
        if (inclusive) {
            try self.bind(result, .{ .f64 = accumulator });
            return;
        }
        const previous_valid = self.allocPred();
        const previous = try self.emitF64WarpUp(accumulator, 1, previous_valid, mask);
        const out = self.allocF64();
        try self.emitWarpF64Identity(out, op_kind);
        try self.line("    @%p{d} mov.f64     %fd{d}, %fd{d};", .{ previous_valid, out, previous });
        try self.bind(result, .{ .f64 = out });
    }

    fn emitF64WarpUp(self: *Emitter, value: u32, offset: u32, valid: u32, mask: u32) EmitError!u32 {
        const bits_lo = self.allocU32();
        const bits_hi = self.allocU32();
        const other_lo = self.allocU32();
        const other_hi = self.allocU32();
        const other = self.allocF64();
        try self.emitF64Unpack(bits_lo, bits_hi, value);
        try self.line("    shfl.sync.up.b32   %r{d}|%p{d}, %r{d}, {d}, 0x0, %r{d};", .{ other_lo, valid, bits_lo, offset, mask });
        try self.line("    shfl.sync.up.b32   %r{d}, %r{d}, {d}, 0x0, %r{d};", .{ other_hi, bits_hi, offset, mask });
        try self.emitF64Pack(other, other_lo, other_hi);
        return other;
    }

    fn emitWarpIntegerCombine(self: *Emitter, predicate: ?u32, accumulator: u32, other: u32, op_kind: gpu.WarpOpKind, unsigned: bool) EmitError!void {
        if (predicate) |pred| {
            switch (op_kind) {
                .add => try self.line("    @%p{d} add.u32     %r{d}, %r{d}, %r{d};", .{ pred, accumulator, accumulator, other }),
                .max => try self.line("    @%p{d} max.{s}32   %r{d}, %r{d}, %r{d};", .{ pred, if (unsigned) "u" else "s", accumulator, accumulator, other }),
                .min => try self.line("    @%p{d} min.{s}32   %r{d}, %r{d}, %r{d};", .{ pred, if (unsigned) "u" else "s", accumulator, accumulator, other }),
                .and_ => try self.line("    @%p{d} and.b32     %r{d}, %r{d}, %r{d};", .{ pred, accumulator, accumulator, other }),
                .or_ => try self.line("    @%p{d} or.b32      %r{d}, %r{d}, %r{d};", .{ pred, accumulator, accumulator, other }),
                .xor => try self.line("    @%p{d} xor.b32     %r{d}, %r{d}, %r{d};", .{ pred, accumulator, accumulator, other }),
            }
            return;
        }
        switch (op_kind) {
            .add => try self.line("    add.u32            %r{d}, %r{d}, %r{d};", .{ accumulator, accumulator, other }),
            .max => try self.line("    max.{s}32          %r{d}, %r{d}, %r{d};", .{ if (unsigned) "u" else "s", accumulator, accumulator, other }),
            .min => try self.line("    min.{s}32          %r{d}, %r{d}, %r{d};", .{ if (unsigned) "u" else "s", accumulator, accumulator, other }),
            .and_ => try self.line("    and.b32            %r{d}, %r{d}, %r{d};", .{ accumulator, accumulator, other }),
            .or_ => try self.line("    or.b32             %r{d}, %r{d}, %r{d};", .{ accumulator, accumulator, other }),
            .xor => try self.line("    xor.b32            %r{d}, %r{d}, %r{d};", .{ accumulator, accumulator, other }),
        }
    }

    fn emitWarpFloatCombine(self: *Emitter, predicate: ?u32, accumulator: u32, other: u32, op_kind: gpu.WarpOpKind) EmitError!void {
        if (predicate) |pred| {
            switch (op_kind) {
                .add => try self.line("    @%p{d} add.rn.f32  %f{d}, %f{d}, %f{d};", .{ pred, accumulator, accumulator, other }),
                .max => try self.line("    @%p{d} max.f32     %f{d}, %f{d}, %f{d};", .{ pred, accumulator, accumulator, other }),
                .min => try self.line("    @%p{d} min.f32     %f{d}, %f{d}, %f{d};", .{ pred, accumulator, accumulator, other }),
                .and_, .or_, .xor => return error.UnsupportedOperation,
            }
            return;
        }
        switch (op_kind) {
            .add => try self.line("    add.rn.f32         %f{d}, %f{d}, %f{d};", .{ accumulator, accumulator, other }),
            .max => try self.line("    max.f32            %f{d}, %f{d}, %f{d};", .{ accumulator, accumulator, other }),
            .min => try self.line("    min.f32            %f{d}, %f{d}, %f{d};", .{ accumulator, accumulator, other }),
            .and_, .or_, .xor => return error.UnsupportedOperation,
        }
    }

    fn emitWarpF64Combine(self: *Emitter, predicate: ?u32, accumulator: u32, other: u32, op_kind: gpu.WarpOpKind) EmitError!void {
        if (predicate) |pred| {
            switch (op_kind) {
                .add => try self.line("    @%p{d} add.rn.f64  %fd{d}, %fd{d}, %fd{d};", .{ pred, accumulator, accumulator, other }),
                .max => try self.line("    @%p{d} max.f64     %fd{d}, %fd{d}, %fd{d};", .{ pred, accumulator, accumulator, other }),
                .min => try self.line("    @%p{d} min.f64     %fd{d}, %fd{d}, %fd{d};", .{ pred, accumulator, accumulator, other }),
                .and_, .or_, .xor => return error.UnsupportedOperation,
            }
            return;
        }
        switch (op_kind) {
            .add => try self.line("    add.rn.f64         %fd{d}, %fd{d}, %fd{d};", .{ accumulator, accumulator, other }),
            .max => try self.line("    max.f64            %fd{d}, %fd{d}, %fd{d};", .{ accumulator, accumulator, other }),
            .min => try self.line("    min.f64            %fd{d}, %fd{d}, %fd{d};", .{ accumulator, accumulator, other }),
            .and_, .or_, .xor => return error.UnsupportedOperation,
        }
    }

    fn emitF64CanonicalNan(self: *Emitter, value: u32) EmitError!void {
        const nan = self.allocPred();
        try self.line("    testp.notanumber.f64 %p{d}, %fd{d};", .{ nan, value });
        try self.line("    @%p{d} mov.f64     %fd{d}, 0d{X:0>16};", .{ nan, value, dialects.arith.canonicalNanBits(.f64) });
    }

    fn emitF64Unpack(self: *Emitter, lo: u32, hi: u32, src: u32) EmitError!void {
        try self.line("    mov.b64            {{%r{d}, %r{d}}}, %fd{d};", .{ lo, hi, src });
    }

    fn emitF64Pack(self: *Emitter, dst: u32, lo: u32, hi: u32) EmitError!void {
        try self.line("    mov.b64            %fd{d}, {{%r{d}, %r{d}}};", .{ dst, lo, hi });
    }

    fn emitWarpIntegerIdentity(self: *Emitter, destination: u32, op_kind: gpu.WarpOpKind, unsigned: bool) EmitError!void {
        switch (op_kind) {
            .add, .or_, .xor => try self.line("    mov.u32            %r{d}, 0;", .{destination}),
            .and_ => try self.line("    mov.u32            %r{d}, 4294967295;", .{destination}),
            .max => try self.line("    mov.u32            %r{d}, {d};", .{ destination, if (unsigned) @as(u32, 0) else @as(u32, 2147483648) }),
            .min => try self.line("    mov.u32            %r{d}, {d};", .{ destination, if (unsigned) @as(u32, 4294967295) else @as(u32, 2147483647) }),
        }
    }

    fn emitWarpFloatIdentity(self: *Emitter, destination: u32, op_kind: gpu.WarpOpKind) EmitError!void {
        const bits = subgroup.floatIdentityBits(op_kind, .f32) orelse return error.UnsupportedOperation;
        try self.line("    mov.f32            %f{d}, 0f{X:0>8};", .{ destination, bits });
    }

    fn emitWarpF64Identity(self: *Emitter, destination: u32, op_kind: gpu.WarpOpKind) EmitError!void {
        const bits = subgroup.floatIdentityBits(op_kind, .f64) orelse return error.UnsupportedOperation;
        try self.line("    mov.f64            %fd{d}, 0d{X:0>16};", .{ destination, bits });
    }

    fn requireFullWarpMask(_: *Emitter, mask: *ir.Value) abi.Error!void {
        const defining = mask.getDefiningOp() orelse return error.UnsupportedOperation;
        const op: *ir.Operation = @ptrCast(@alignCast(defining));
        if (!std.mem.eql(u8, op.name.name, ArithDialect.ConstantOp.operation_name)) return error.UnsupportedOperation;
        const constant = ArithDialect.ConstantOp{ .op = op };
        const int_value = constant.getIntValue() orelse return error.UnsupportedOperation;
        if (int_value != -1) return error.UnsupportedOperation;
    }

    fn emitAlloc(self: *Emitter, op: MemrefDialect.AllocOp) EmitError!void {
        const result = op.getResult();
        const memref = memrefInfo(result.type) orelse return error.InvalidArtifact;
        if (memref.addr_space != .shared) return error.UnsupportedOperation;
        const size = memref.size orelse return error.InvalidArtifact;
        const bytes64 = std.math.mul(u64, size, @as(u64, elementByteSize(memref.element))) catch return error.InvalidArtifact;
        const bytes = std.math.cast(u32, bytes64) orelse return error.InvalidArtifact;
        if (bytes == 0) return error.InvalidArtifact;
        const alignment64 = memref.alignment orelse elementByteSize(memref.element);
        var alignment = std.math.cast(u32, alignment64) orelse return error.InvalidArtifact;
        if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
        if (memref.element == .f32) alignment = @max(alignment, 16);
        const shared = self.allocShared();
        const byte_offset: ?u32 = if (op.getDynamicSize() != null)
            try dynamicSharedByteOffset(op.op)
        else
            null;
        if (byte_offset) |offset| {
            if (offset % alignment != 0) return error.InvalidArtifact;
        }
        try self.shared_allocations.put(self.allocator, shared, .{
            .extent = std.math.cast(u32, size) orelse return error.InvalidArtifact,
            .byte_offset = byte_offset,
        });
        if (byte_offset) |offset| {
            const extent = std.math.add(u64, offset, bytes) catch return error.InvalidArtifact;
            self.emission_facts.dynamic_shared_bytes_minimum = @max(self.emission_facts.dynamic_shared_bytes_minimum, extent);
            self.dynamic_shared_alignment = @max(self.dynamic_shared_alignment, alignment);
            try self.bind(result, .{ .shared = shared });
            return;
        }
        const padded = std.math.add(u64, bytes, alignment - 1) catch return error.InvalidArtifact;
        self.emission_facts.static_shared_bytes_bound = std.math.add(u64, self.emission_facts.static_shared_bytes_bound, padded) catch return error.InvalidArtifact;
        try self.memory_decls.writer.print("    .shared .align {d} .b8 __choir_shared{d}[{d}];\n", .{ alignment, shared, bytes });
        try self.bind(result, .{ .shared = shared });
    }

    fn canPromoteLocalAllocaToReg(result: *ir.Value) bool {
        var uses = result.useIterator();
        while (uses.next()) |use| {
            const owner: *ir.Operation = @ptrCast(@alignCast(use.owner));
            if (std.mem.eql(u8, owner.name.name, NvptxDialect.LoadLocalOp.operation_name)) {
                if (use.operand_number != 0) return false;
            } else if (std.mem.eql(u8, owner.name.name, NvptxDialect.StoreLocalOp.operation_name)) {
                if (use.operand_number != 1) return false;
            } else {
                return false;
            }
        }
        return true;
    }

    fn emitAlloca(self: *Emitter, op: MemrefDialect.AllocaOp) EmitError!void {
        if (op.getDynamicSize() != null) return error.UnsupportedOperation;
        const result = op.getResult();
        const info = memrefInfo(result.type) orelse return error.InvalidArtifact;
        if (info.addr_space != .local) return error.UnsupportedOperation;
        const size = info.size orelse return error.InvalidArtifact;
        const bytes = std.math.mul(u64, size, elementByteSize(info.element)) catch
            return error.InvalidArtifact;
        if (bytes > std.math.maxInt(u32)) return error.UnsupportedOperation;
        const alignment = info.alignment orelse elementByteSize(info.element);
        if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) return error.InvalidArtifact;
        if (size == 1 and canPromoteLocalAllocaToReg(result)) {
            const reg = switch (info.element) {
                .bool, .i8, .u8, .i16, .u16, .i32, .u32, .index, .f16, .bf16 => blk: {
                    const r = self.allocU32();
                    try self.line("    mov.u32            %r{d}, 0;", .{r});
                    break :blk r;
                },
                .i64, .u64 => blk: {
                    const r = self.allocU64();
                    try self.line("    mov.u64            %rd{d}, 0;", .{r});
                    break :blk r;
                },
                .f32 => blk: {
                    const r = self.allocF32();
                    try self.line("    mov.f32            %f{d}, 0f00000000;", .{r});
                    break :blk r;
                },
                .f64 => blk: {
                    const r = self.allocF64();
                    try self.line("    mov.f64            %fd{d}, 0d0000000000000000;", .{r});
                    break :blk r;
                },
            };
            try self.bind(result, .{ .local_reg = .{ .reg = reg, .element = info.element } });
            return;
        }
        const ptr = self.allocPtr();
        try self.memory_decls.writer.print("    .local .align {d} .b8 __choir_local{d}[{d}];\n", .{
            alignment, ptr, @max(bytes, 1),
        });
        try self.line("    mov.u64 %rd{d}, __choir_local{d};", .{ ptr, ptr });
        try self.bind(result, .{ .ptr = ptr });
    }

    fn emitNvptxLocalLoad(self: *Emitter, op: NvptxDialect.LoadLocalOp) EmitError!void {
        const value = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        if (info.addr_space != .local) return error.InvalidArtifact;
        switch (value) {
            .local_reg => |slot| {
                if (slot.element != info.element) return error.InvalidArtifact;
                switch (info.element) {
                    .i8, .u8, .i16, .u16, .i32, .u32, .index => {
                        const out = self.allocU32();
                        try self.line("    mov.u32            %r{d}, %r{d};", .{ out, slot.reg });
                        try self.bind(op.getResult(), intValueForKind(info.element, out));
                    },
                    .i64, .u64 => {
                        const out = self.allocU64();
                        try self.line("    mov.u64            %rd{d}, %rd{d};", .{ out, slot.reg });
                        try self.bind(op.getResult(), .{ .u64 = out });
                    },
                    .f32 => {
                        const out = self.allocF32();
                        try self.line("    mov.f32            %f{d}, %f{d};", .{ out, slot.reg });
                        try self.bind(op.getResult(), .{ .f32 = out });
                    },
                    .f64 => {
                        const out = self.allocF64();
                        try self.line("    mov.f64            %fd{d}, %fd{d};", .{ out, slot.reg });
                        try self.bind(op.getResult(), .{ .f64 = out });
                    },
                    .f16 => {
                        const bits = self.allocU32();
                        try self.line("    mov.u32            %r{d}, %r{d};", .{ bits, slot.reg });
                        try self.bind(op.getResult(), .{ .f32 = try self.emitF16BitsToF32(bits) });
                    },
                    .bf16 => {
                        const bits = self.allocU32();
                        try self.line("    mov.u32            %r{d}, %r{d};", .{ bits, slot.reg });
                        try self.bind(op.getResult(), .{ .f32 = try self.emitBf16BitsToF32(bits) });
                    },
                    .bool => {
                        const out = self.allocPred();
                        try self.line("    setp.ne.u32        %p{d}, %r{d}, 0;", .{ out, slot.reg });
                        try self.bind(op.getResult(), .{ .pred = out });
                    },
                }
            },
            .ptr => |ptr| {
                try self.emitPointerLoad("local", null, op.getResult(), ptr, op.getIndex(), info.element);
            },
            else => return error.InvalidArtifact,
        }
    }

    fn emitNvptxLocalStore(self: *Emitter, op: NvptxDialect.StoreLocalOp) EmitError!void {
        const value = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        if (info.addr_space != .local) return error.InvalidArtifact;
        switch (value) {
            .local_reg => |slot| {
                if (slot.element != info.element) return error.InvalidArtifact;
                const src = op.getValue();
                switch (info.element) {
                    .i8 => {
                        const r = try self.asU32(try self.require(src));
                        try self.line("    cvt.s32.s8         %r{d}, %r{d};", .{ slot.reg, r });
                    },
                    .u8 => {
                        const r = try self.asU32(try self.require(src));
                        try self.line("    and.b32            %r{d}, %r{d}, 255;", .{ slot.reg, r });
                    },
                    .i16 => {
                        const r = try self.asU32(try self.require(src));
                        try self.line("    cvt.s32.s16        %r{d}, %r{d};", .{ slot.reg, r });
                    },
                    .u16 => {
                        const r = try self.asU32(try self.require(src));
                        try self.line("    and.b32            %r{d}, %r{d}, 65535;", .{ slot.reg, r });
                    },
                    .i32, .u32, .index => {
                        const r = try self.asU32(try self.require(src));
                        try self.line("    mov.u32            %r{d}, %r{d};", .{ slot.reg, r });
                    },
                    .i64, .u64 => {
                        const r = try self.asU64(try self.require(src));
                        try self.line("    mov.u64            %rd{d}, %rd{d};", .{ slot.reg, r });
                    },
                    .f32 => {
                        const r = try self.asF32(try self.require(src));
                        try self.line("    mov.f32            %f{d}, %f{d};", .{ slot.reg, r });
                    },
                    .f64 => {
                        const r = try self.asF64(try self.require(src));
                        try self.line("    mov.f64            %fd{d}, %fd{d};", .{ slot.reg, r });
                    },
                    .f16 => {
                        const bits = try self.emitF16StorageBits(src);
                        try self.line("    mov.u32            %r{d}, %r{d};", .{ slot.reg, bits });
                    },
                    .bf16 => {
                        const bits = try self.emitBf16StorageBits(src);
                        try self.line("    mov.u32            %r{d}, %r{d};", .{ slot.reg, bits });
                    },
                    .bool => {
                        const b = try self.emitBoolByte(try self.require(src));
                        try self.line("    mov.u32            %r{d}, %r{d};", .{ slot.reg, b });
                    },
                }
            },
            .ptr => |ptr| {
                try self.emitPointerStore("local", null, op.getValue(), ptr, op.getIndex(), info.element);
            },
            else => return error.InvalidArtifact,
        }
    }

    fn loadCacheQualifier(cache: ?dialects.memref.CacheOperation) abi.Error![]const u8 {
        const c = cache orelse return "";
        return switch (c) {
            .always => ".ca",
            .global => ".cg",
            .streaming => ".cs",
            .last_use => ".lu",
            .volatile_ => ".cv",
            else => error.UnsupportedOperation,
        };
    }

    fn storeCacheQualifier(cache: ?dialects.memref.CacheOperation) abi.Error![]const u8 {
        const c = cache orelse return "";
        return switch (c) {
            .write_back => ".wb",
            .global => ".cg",
            .streaming => ".cs",
            .write_through => ".wt",
            else => error.UnsupportedOperation,
        };
    }

    fn emitPointerLoad(
        self: *Emitter,
        comptime space: []const u8,
        cache: ?dialects.memref.CacheOperation,
        result: *ir.Value,
        ptr_reg: u32,
        index: *ir.Value,
        element: ScalarKind,
    ) EmitError!void {
        const qual = try loadCacheQualifier(cache);
        const addr = try self.emitPointerAddress(ptr_reg, index, element);
        switch (element) {
            .i8, .u8, .i16, .u16, .i32, .u32, .index => {
                const out = self.allocU32();
                const suffix = switch (element) {
                    .i8 => "s8",
                    .i16 => "s16",
                    .i32, .index => "u32",
                    else => @tagName(element),
                };
                try self.line("    ld." ++ space ++ "{s}.{s} %r{d}, [%rd{d}+{d}];", .{
                    qual, suffix, out, addr.reg, addr.imm,
                });
                try self.bind(result, intValueForKind(element, out));
            },
            .i64, .u64 => {
                const out = self.allocU64();
                try self.line("    ld." ++ space ++ "{s}.u64      %rd{d}, [%rd{d}+{d}];", .{ qual, out, addr.reg, addr.imm });
                try self.bind(result, .{ .u64 = out });
            },
            .f32 => {
                const out = self.allocF32();
                try self.line("    ld." ++ space ++ "{s}.f32      %f{d}, [%rd{d}+{d}];", .{ qual, out, addr.reg, addr.imm });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = self.allocF64();
                try self.line("    ld." ++ space ++ "{s}.f64      %fd{d}, [%rd{d}+{d}];", .{ qual, out, addr.reg, addr.imm });
                try self.bind(result, .{ .f64 = out });
            },
            .f16 => {
                const bits = self.allocU32();
                try self.line("    ld." ++ space ++ "{s}.b16      %r{d}, [%rd{d}+{d}];", .{ qual, bits, addr.reg, addr.imm });
                try self.bind(result, .{ .f32 = try self.emitF16BitsToF32(bits) });
            },
            .bf16 => {
                const bits = self.allocU32();
                try self.line("    ld." ++ space ++ "{s}.b16      %r{d}, [%rd{d}+{d}];", .{ qual, bits, addr.reg, addr.imm });
                try self.bind(result, .{ .f32 = try self.emitBf16BitsToF32(bits) });
            },
            .bool => {
                const byte = self.allocU32();
                const out = self.allocPred();
                try self.line("    ld." ++ space ++ "{s}.u8       %r{d}, [%rd{d}+{d}];", .{ qual, byte, addr.reg, addr.imm });
                try self.line("    setp.ne.u32        %p{d}, %r{d}, 0;", .{ out, byte });
                try self.bind(result, .{ .pred = out });
            },
        }
    }

    fn emitSharedLoad(self: *Emitter, result: *ir.Value, shared: u32, index: *ir.Value, element: ScalarKind) EmitError!void {
        const addr = try self.emitSharedAddress(shared, index, element, 1);
        switch (element) {
            .i8 => {
                const out = self.allocU32();
                try self.line("    ld.shared.s8       %r{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .s32 = out });
            },
            .u8 => {
                const out = self.allocU32();
                try self.line("    ld.shared.u8       %r{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .u32 = out });
            },
            .i16 => {
                const out = self.allocU32();
                try self.line("    ld.shared.s16      %r{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .s32 = out });
            },
            .u16 => {
                const out = self.allocU32();
                try self.line("    ld.shared.u16      %r{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .u32 = out });
            },
            .i64, .u64 => {
                const out = self.allocU64();
                try self.line("    ld.shared.u64      %rd{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .u64 = out });
            },
            .index, .u32 => {
                const out = self.allocU32();
                try self.line("    ld.shared.u32      %r{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .u32 = out });
            },
            .i32 => {
                const out = self.allocU32();
                try self.line("    ld.shared.u32      %r{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .s32 = out });
            },
            .f32 => {
                const out = self.allocF32();
                try self.line("    ld.shared.f32      %f{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = self.allocF64();
                try self.line("    ld.shared.f64      %fd{d}, [%r{d}+{d}];", .{ out, addr.reg, addr.imm });
                try self.bind(result, .{ .f64 = out });
            },
            .f16 => {
                const bits = self.allocU32();
                try self.line("    ld.shared.b16      %r{d}, [%r{d}+{d}];", .{ bits, addr.reg, addr.imm });
                try self.bind(result, .{ .f32 = try self.emitF16BitsToF32(bits) });
            },
            .bf16 => {
                const bits = self.allocU32();
                try self.line("    ld.shared.b16      %r{d}, [%r{d}+{d}];", .{ bits, addr.reg, addr.imm });
                try self.bind(result, .{ .f32 = try self.emitBf16BitsToF32(bits) });
            },
            .bool => {
                const byte = self.allocU32();
                const out = self.allocPred();
                try self.line("    ld.shared.u8       %r{d}, [%r{d}+{d}];", .{ byte, addr.reg, addr.imm });
                try self.line("    setp.ne.u32        %p{d}, %r{d}, 0;", .{ out, byte });
                try self.bind(result, .{ .pred = out });
            },
        }
    }

    fn emitNvptxGlobalLoad(self: *Emitter, op: NvptxDialect.LoadGlobalOp) EmitError!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const cache = op.getCache();
        const ordering = op.getOrdering();
        switch (memref) {
            .ptr => |ptr_reg| {
                if (!isKernelParameterAddressSpace(info.addr_space)) return error.InvalidArtifact;
                if (ordering) |ord| {
                    self.requires_sm80 = true;
                    if (ord == .seq_cst) try self.line("    fence.sc.gpu;", .{});
                    const sem: []const u8 = switch (ord) {
                        .relaxed => "relaxed.gpu",
                        .acquire, .seq_cst => "acquire.gpu",
                        else => return error.UnsupportedOperation,
                    };
                    const addr = try self.emitPointerAddress(ptr_reg, op.getIndex(), info.element);
                    switch (info.element) {
                        .i32, .u32, .index => {
                            const out = self.allocU32();
                            try self.line("    ld.{s}.global.u32 %r{d}, [%rd{d}+{d}];", .{ sem, out, addr.reg, addr.imm });
                            try self.bind(op.getResult(), intValueForKind(info.element, out));
                        },
                        .i64, .u64 => {
                            const out = self.allocU64();
                            try self.line("    ld.{s}.global.u64 %rd{d}, [%rd{d}+{d}];", .{ sem, out, addr.reg, addr.imm });
                            try self.bind(op.getResult(), .{ .u64 = out });
                        },
                        else => return error.UnsupportedOperation,
                    }
                    return;
                }
                if (isVec4F32Type(op.getResult().type)) {
                    if (info.element != .f32) return error.UnsupportedOperation;
                    const qual = try loadCacheQualifier(cache);
                    const addr = try self.emitPointerAddress(ptr_reg, op.getIndex(), info.element);
                    const base = self.allocF32x4();
                    try self.line("    ld.global{s}.v4.f32   {{%f{d}, %f{d}, %f{d}, %f{d}}}, [%rd{d}+{d}];", .{ qual, base, base + 1, base + 2, base + 3, addr.reg, addr.imm });
                    try self.bind(op.getResult(), .{ .f32x4 = base });
                    return;
                }
                try self.emitPointerLoad("global", cache, op.getResult(), ptr_reg, op.getIndex(), info.element);
            },
            else => return error.InvalidArtifact,
        }
    }

    fn emitNvptxSharedLoad(self: *Emitter, op: NvptxDialect.LoadSharedOp) EmitError!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        switch (memref) {
            .shared => |shared| {
                if (info.addr_space != .shared) return error.InvalidArtifact;
                if (isVec4F32Type(op.getResult().type)) {
                    if (info.element != .f32) return error.UnsupportedOperation;
                    const addr = try self.emitSharedAddress(shared, op.getIndex(), info.element, 4);
                    const base = self.allocF32x4();
                    try self.line("    ld.shared.v4.f32   {{%f{d}, %f{d}, %f{d}, %f{d}}}, [%r{d}+{d}];", .{ base, base + 1, base + 2, base + 3, addr.reg, addr.imm });
                    try self.bind(op.getResult(), .{ .f32x4 = base });
                    return;
                }
                try self.emitSharedLoad(op.getResult(), shared, op.getIndex(), info.element);
            },
            else => return error.InvalidArtifact,
        }
    }

    fn emitPointerStore(
        self: *Emitter,
        comptime space: []const u8,
        cache: ?dialects.memref.CacheOperation,
        value: *ir.Value,
        ptr_reg: u32,
        index: *ir.Value,
        element: ScalarKind,
    ) EmitError!void {
        const qual = try storeCacheQualifier(cache);
        const addr = try self.emitPointerAddress(ptr_reg, index, element);
        switch (element) {
            .i8, .u8 => try self.line("    st." ++ space ++ "{s}.u8       [%rd{d}+{d}], %r{d};", .{ qual, addr.reg, addr.imm, try self.asU32(try self.require(value)) }),
            .i16, .u16 => try self.line("    st." ++ space ++ "{s}.u16      [%rd{d}+{d}], %r{d};", .{ qual, addr.reg, addr.imm, try self.asU32(try self.require(value)) }),
            .i64, .u64 => try self.line("    st." ++ space ++ "{s}.u64      [%rd{d}+{d}], %rd{d};", .{ qual, addr.reg, addr.imm, try self.asU64(try self.require(value)) }),
            .i32, .u32, .index => try self.line("    st." ++ space ++ "{s}.u32      [%rd{d}+{d}], %r{d};", .{ qual, addr.reg, addr.imm, try self.asU32(try self.require(value)) }),
            .f32 => try self.line("    st." ++ space ++ "{s}.f32      [%rd{d}+{d}], %f{d};", .{ qual, addr.reg, addr.imm, try self.asF32(try self.require(value)) }),
            .f64 => try self.line("    st." ++ space ++ "{s}.f64      [%rd{d}+{d}], %fd{d};", .{ qual, addr.reg, addr.imm, try self.asF64(try self.require(value)) }),
            .f16 => try self.line("    st." ++ space ++ "{s}.b16      [%rd{d}+{d}], %r{d};", .{ qual, addr.reg, addr.imm, try self.emitF16StorageBits(value) }),
            .bf16 => try self.line("    st." ++ space ++ "{s}.b16      [%rd{d}+{d}], %r{d};", .{ qual, addr.reg, addr.imm, try self.emitBf16StorageBits(value) }),
            .bool => try self.line("    st." ++ space ++ "{s}.u8       [%rd{d}+{d}], %r{d};", .{ qual, addr.reg, addr.imm, try self.emitBoolByte(try self.require(value)) }),
        }
    }

    fn emitSharedStore(self: *Emitter, value: *ir.Value, shared: u32, index: *ir.Value, element: ScalarKind) EmitError!void {
        const addr = try self.emitSharedAddress(shared, index, element, 1);
        switch (element) {
            .i8, .u8 => try self.line("    st.shared.u8       [%r{d}+{d}], %r{d};", .{ addr.reg, addr.imm, try self.asU32(try self.require(value)) }),
            .i16, .u16 => try self.line("    st.shared.u16      [%r{d}+{d}], %r{d};", .{ addr.reg, addr.imm, try self.asU32(try self.require(value)) }),
            .i64, .u64 => try self.line("    st.shared.u64      [%r{d}+{d}], %rd{d};", .{ addr.reg, addr.imm, try self.asU64(try self.require(value)) }),
            .i32, .u32, .index => try self.line("    st.shared.u32      [%r{d}+{d}], %r{d};", .{ addr.reg, addr.imm, try self.asU32(try self.require(value)) }),
            .f32 => try self.line("    st.shared.f32      [%r{d}+{d}], %f{d};", .{ addr.reg, addr.imm, try self.asF32(try self.require(value)) }),
            .f64 => try self.line("    st.shared.f64      [%r{d}+{d}], %fd{d};", .{ addr.reg, addr.imm, try self.asF64(try self.require(value)) }),
            .f16 => try self.line("    st.shared.b16      [%r{d}+{d}], %r{d};", .{ addr.reg, addr.imm, try self.emitF16StorageBits(value) }),
            .bf16 => try self.line("    st.shared.b16      [%r{d}+{d}], %r{d};", .{ addr.reg, addr.imm, try self.emitBf16StorageBits(value) }),
            .bool => try self.line("    st.shared.u8       [%r{d}+{d}], %r{d};", .{ addr.reg, addr.imm, try self.emitBoolByte(try self.require(value)) }),
        }
    }

    fn emitNvptxGlobalStore(self: *Emitter, op: NvptxDialect.StoreGlobalOp) EmitError!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const cache = op.getCache();
        const ordering = op.getOrdering();
        switch (memref) {
            .ptr => |ptr_reg| {
                if (!isKernelParameterAddressSpace(info.addr_space)) return error.InvalidArtifact;
                if (ordering) |ord| {
                    self.requires_sm80 = true;
                    if (ord == .seq_cst) try self.line("    fence.sc.gpu;", .{});
                    const sem: []const u8 = switch (ord) {
                        .relaxed => "relaxed.gpu",
                        .release, .seq_cst => "release.gpu",
                        else => return error.UnsupportedOperation,
                    };
                    const addr = try self.emitPointerAddress(ptr_reg, op.getIndex(), info.element);
                    switch (info.element) {
                        .i32, .u32, .index => try self.line("    st.{s}.global.u32 [%rd{d}+{d}], %r{d};", .{ sem, addr.reg, addr.imm, try self.asU32(try self.require(op.getValue())) }),
                        .i64, .u64 => try self.line("    st.{s}.global.u64 [%rd{d}+{d}], %rd{d};", .{ sem, addr.reg, addr.imm, try self.asU64(try self.require(op.getValue())) }),
                        else => return error.UnsupportedOperation,
                    }
                    return;
                }
                const stored = try self.require(op.getValue());
                if (stored == .f32x4) {
                    if (info.element != .f32) return error.UnsupportedOperation;
                    const qual = try storeCacheQualifier(cache);
                    const base = stored.f32x4;
                    const addr = try self.emitPointerAddress(ptr_reg, op.getIndex(), info.element);
                    try self.line("    st.global{s}.v4.f32   [%rd{d}+{d}], {{%f{d}, %f{d}, %f{d}, %f{d}}};", .{ qual, addr.reg, addr.imm, base, base + 1, base + 2, base + 3 });
                    return;
                }
                try self.emitPointerStore("global", cache, op.getValue(), ptr_reg, op.getIndex(), info.element);
            },
            else => return error.InvalidArtifact,
        }
    }

    fn emitNvptxGlobalAtomic(self: *Emitter, op: NvptxDialect.AtomicGlobalOp) EmitError!void {
        const kind = op.getKind() orelse return error.InvalidArtifact;
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const ptr_reg = switch (memref) {
            .ptr => |ptr_reg| ptr_reg,
            else => return error.InvalidArtifact,
        };
        if (!isKernelParameterAddressSpace(info.addr_space)) return error.InvalidArtifact;

        const addr = try self.emitPointerAddress(ptr_reg, op.getIndex(), info.element);

        switch (info.element) {
            .f32 => {
                if (kind != .add) return error.UnsupportedOperation;
                const operand = try self.asF32(try self.require(op.getValue()));
                if (op.getResult().hasNoUses()) {
                    try self.line("    red.global.add.f32  [%rd{d}+{d}], %f{d};", .{ addr.reg, addr.imm, operand });
                    return;
                }
                const out = self.allocF32();
                try self.line("    atom.global.add.f32 %f{d}, [%rd{d}+{d}], %f{d};", .{ out, addr.reg, addr.imm, operand });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .i32, .u32, .index => {
                const suffix = try atomicIntegerSuffix(kind, info.element);
                const operand = try self.asU32(try self.require(op.getValue()));
                if (op.getResult().hasNoUses() and atomicKindSupportsRed(kind)) {
                    try self.line("    red.global.{s}  [%rd{d}+{d}], %r{d};", .{ suffix, addr.reg, addr.imm, operand });
                    return;
                }
                const out = self.allocU32();
                try self.line("    atom.global.{s} %r{d}, [%rd{d}+{d}], %r{d};", .{ suffix, out, addr.reg, addr.imm, operand });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .u64 => {
                const suffix: []const u8 = switch (kind) {
                    .add => "add.u64",
                    .min => "min.u64",
                    .max => "max.u64",
                    .bit_and => "and.b64",
                    .bit_or => "or.b64",
                    .bit_xor => "xor.b64",
                    .exchange => "exch.b64",
                };
                const operand = try self.asU64(try self.require(op.getValue()));
                const out = self.allocU64();
                try self.line("    atom.global.{s} %rd{d}, [%rd{d}+{d}], %rd{d};", .{ suffix, out, addr.reg, addr.imm, operand });
                try self.bind(op.getResult(), .{ .u64 = out });
            },
            .i8, .i16, .u8, .u16, .i64, .f16, .bf16, .f64, .bool => return error.UnsupportedOperation,
        }
    }

    fn emitNvptxSharedAtomic(self: *Emitter, op: NvptxDialect.AtomicSharedOp) EmitError!void {
        const kind = op.getKind() orelse return error.InvalidArtifact;
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const shared = switch (memref) {
            .shared => |shared| shared,
            else => return error.InvalidArtifact,
        };
        if (info.addr_space != .shared) return error.InvalidArtifact;

        const addr = try self.emitSharedAddress(shared, op.getIndex(), info.element, 1);

        switch (info.element) {
            .f32 => {
                if (kind != .add) return error.UnsupportedOperation;
                const operand = try self.asF32(try self.require(op.getValue()));
                if (op.getResult().hasNoUses()) {
                    try self.line("    red.shared.add.f32  [%r{d}+{d}], %f{d};", .{ addr.reg, addr.imm, operand });
                    return;
                }
                const out = self.allocF32();
                try self.line("    atom.shared.add.f32 %f{d}, [%r{d}+{d}], %f{d};", .{ out, addr.reg, addr.imm, operand });
                try self.bind(op.getResult(), .{ .f32 = out });
            },
            .i32, .u32, .index => {
                const suffix = try atomicIntegerSuffix(kind, info.element);
                const operand = try self.asU32(try self.require(op.getValue()));
                if (op.getResult().hasNoUses() and atomicKindSupportsRed(kind)) {
                    try self.line("    red.shared.{s}  [%r{d}+{d}], %r{d};", .{ suffix, addr.reg, addr.imm, operand });
                    return;
                }
                const out = self.allocU32();
                try self.line("    atom.shared.{s} %r{d}, [%r{d}+{d}], %r{d};", .{ suffix, out, addr.reg, addr.imm, operand });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .u64 => {
                const suffix: []const u8 = switch (kind) {
                    .add => "add.u64",
                    .min => "min.u64",
                    .max => "max.u64",
                    .bit_and => "and.b64",
                    .bit_or => "or.b64",
                    .bit_xor => "xor.b64",
                    .exchange => "exch.b64",
                };
                const operand = try self.asU64(try self.require(op.getValue()));
                const out = self.allocU64();
                try self.line("    atom.shared.{s} %rd{d}, [%r{d}+{d}], %rd{d};", .{ suffix, out, addr.reg, addr.imm, operand });
                try self.bind(op.getResult(), .{ .u64 = out });
            },
            .i8, .i16, .u8, .u16, .i64, .f16, .bf16, .f64, .bool => return error.UnsupportedOperation,
        }
    }

    fn emitNvptxGlobalAtomicCas(self: *Emitter, op: NvptxDialect.AtomicCasGlobalOp) EmitError!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const ptr_reg = switch (memref) {
            .ptr => |ptr_reg| ptr_reg,
            else => return error.InvalidArtifact,
        };
        if (!isKernelParameterAddressSpace(info.addr_space)) return error.InvalidArtifact;

        const addr = try self.emitPointerAddress(ptr_reg, op.getIndex(), info.element);
        const ord_prefix: []const u8 = if (op.getOrdering()) |ord| blk: {
            self.requires_sm80 = true;
            if (ord == .seq_cst) try self.line("    fence.sc.gpu;", .{});
            break :blk switch (ord) {
                .relaxed => "relaxed.gpu.",
                .acquire => "acquire.gpu.",
                .release => "release.gpu.",
                .acq_rel, .seq_cst => "acq_rel.gpu.",
            };
        } else "";

        switch (info.element) {
            .i32, .u32, .index => {
                const expected = try self.asU32(try self.require(op.getExpected()));
                const desired = try self.asU32(try self.require(op.getDesired()));
                const out = self.allocU32();
                try self.line("    atom.{s}global.cas.b32 %r{d}, [%rd{d}+{d}], %r{d}, %r{d};", .{ ord_prefix, out, addr.reg, addr.imm, expected, desired });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .i64, .u64 => {
                const expected = try self.asU64(try self.require(op.getExpected()));
                const desired = try self.asU64(try self.require(op.getDesired()));
                const out = self.allocU64();
                try self.line("    atom.{s}global.cas.b64 %rd{d}, [%rd{d}+{d}], %rd{d}, %rd{d};", .{ ord_prefix, out, addr.reg, addr.imm, expected, desired });
                try self.bind(op.getResult(), .{ .u64 = out });
            },
            .i8, .i16, .u8, .u16, .f16, .bf16, .f32, .f64, .bool => return error.UnsupportedOperation,
        }
    }

    fn emitNvptxSharedAtomicCas(self: *Emitter, op: NvptxDialect.AtomicCasSharedOp) EmitError!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        const shared = switch (memref) {
            .shared => |shared| shared,
            else => return error.InvalidArtifact,
        };
        if (info.addr_space != .shared) return error.InvalidArtifact;

        const addr = try self.emitSharedAddress(shared, op.getIndex(), info.element, 1);
        const ord_prefix: []const u8 = if (op.getOrdering()) |ord| blk: {
            self.requires_sm80 = true;
            if (ord == .seq_cst) try self.line("    fence.sc.cta;", .{});
            break :blk switch (ord) {
                .relaxed => "relaxed.cta.",
                .acquire => "acquire.cta.",
                .release => "release.cta.",
                .acq_rel, .seq_cst => "acq_rel.cta.",
            };
        } else "";

        switch (info.element) {
            .i32, .u32, .index => {
                const expected = try self.asU32(try self.require(op.getExpected()));
                const desired = try self.asU32(try self.require(op.getDesired()));
                const out = self.allocU32();
                try self.line("    atom.{s}shared.cas.b32 %r{d}, [%r{d}+{d}], %r{d}, %r{d};", .{ ord_prefix, out, addr.reg, addr.imm, expected, desired });
                try self.bind(op.getResult(), intValueForKind(info.element, out));
            },
            .i64, .u64 => {
                const expected = try self.asU64(try self.require(op.getExpected()));
                const desired = try self.asU64(try self.require(op.getDesired()));
                const out = self.allocU64();
                try self.line("    atom.{s}shared.cas.b64 %rd{d}, [%r{d}+{d}], %rd{d}, %rd{d};", .{ ord_prefix, out, addr.reg, addr.imm, expected, desired });
                try self.bind(op.getResult(), .{ .u64 = out });
            },
            .i8, .i16, .u8, .u16, .f16, .bf16, .f32, .f64, .bool => return error.UnsupportedOperation,
        }
    }

    fn emitNvptxSharedStore(self: *Emitter, op: NvptxDialect.StoreSharedOp) EmitError!void {
        const memref = try self.require(op.getMemref());
        const info = memrefInfo(op.getMemref().type) orelse return error.InvalidArtifact;
        switch (memref) {
            .shared => |shared| {
                if (info.addr_space != .shared) return error.InvalidArtifact;
                const stored = try self.require(op.getValue());
                if (stored == .f32x4) {
                    if (info.element != .f32) return error.UnsupportedOperation;
                    const base = stored.f32x4;
                    const addr = try self.emitSharedAddress(shared, op.getIndex(), info.element, 4);
                    try self.line("    st.shared.v4.f32   [%r{d}+{d}], {{%f{d}, %f{d}, %f{d}, %f{d}}};", .{ addr.reg, addr.imm, base, base + 1, base + 2, base + 3 });
                    return;
                }
                try self.emitSharedStore(op.getValue(), shared, op.getIndex(), info.element);
            },
            else => return error.InvalidArtifact,
        }
    }

    fn emitBoolByte(self: *Emitter, value: Value) EmitError!u32 {
        const pred = try self.asPred(value);
        const one = self.allocU32();
        const zero = self.allocU32();
        const out = self.allocU32();
        try self.line("    mov.u32            %r{d}, 1;", .{one});
        try self.line("    mov.u32            %r{d}, 0;", .{zero});
        try self.line("    selp.u32           %r{d}, %r{d}, %r{d}, %p{d};", .{ out, one, zero, pred });
        return out;
    }

    fn sharedIndex(self: *Emitter, value: Value) EmitError!u32 {
        if (value == .u64) {
            const out = self.allocU32();
            try self.line("    cvt.u32.u64 %r{d}, %rd{d};", .{ out, value.u64 });
            return out;
        }
        return self.asU32(value);
    }

    fn sharedWord64(self: *Emitter, value: Value) EmitError!u32 {
        if (value == .u64) return value.u64;
        const out = self.allocU64();
        try self.line("    cvt.u64.u32 %rd{d}, %r{d};", .{ out, try self.asU32(value) });
        return out;
    }

    fn checkSharedAccess(self: *Emitter, shared: u32, index: *ir.Value, count: u32) EmitError!void {
        std.debug.assert(count > 0);
        const allocation = self.shared_allocations.get(shared) orelse return error.InvalidArtifact;
        if (allocation.extent < count) {
            try self.line("    trap;", .{});
            return;
        }
        const subscript = try self.sharedWord64(try self.require(index));
        const invalid = self.allocPred();
        try self.line("    setp.gt.u64 %p{d}, %rd{d}, {d};", .{ invalid, subscript, allocation.extent - count });
        try self.line("    @%p{d} trap;", .{invalid});
    }

    fn emitSharedAddress(self: *Emitter, shared: u32, index: *ir.Value, element: ScalarKind, count: u32) EmitError!AddressParts {
        try self.checkSharedAccess(shared, index, count);
        const bytes: u32 = elementByteSize(element);
        const allocation = self.shared_allocations.get(shared) orelse return error.InvalidArtifact;
        const shared_byte_offset = allocation.byte_offset orelse 0;
        var peeled = peelIndexOffset(index);
        var imm = std.math.mul(i64, peeled.offset, @as(i64, bytes)) catch overflow: {
            peeled = .{ .base = index, .offset = 0 };
            break :overflow 0;
        };
        imm = std.math.add(i64, imm, @as(i64, shared_byte_offset)) catch overflow: {
            peeled = .{ .base = index, .offset = 0 };
            break :overflow shared_byte_offset;
        };
        if (imm > max_address_immediate or imm < -max_address_immediate) {
            peeled = .{ .base = index, .offset = 0 };
            imm = shared_byte_offset;
        }
        if (imm > max_address_immediate or imm < -max_address_immediate) return error.InvalidArtifact;
        const key = AddressBaseKey{
            .space = shared,
            .base = if (peeled.base) |base| @intFromPtr(base) else 0,
            .bytes = bytes,
        };
        if (self.shared_bases.get(key)) |reg| return .{ .reg = reg, .imm = imm };
        const addr = self.allocU32();
        if (peeled.base) |base_value| {
            const base_reg = try self.sharedIndex(try self.require(base_value));
            const offset_reg = self.allocU32();
            try self.line("    mul.lo.u32         %r{d}, %r{d}, {d};", .{ offset_reg, base_reg, bytes });
            try self.emitSharedBaseMove(addr, shared);
            try self.line("    add.u32            %r{d}, %r{d}, %r{d};", .{ addr, addr, offset_reg });
        } else {
            try self.emitSharedBaseMove(addr, shared);
        }
        self.shared_bases.put(self.allocator, key, addr) catch return error.OutOfMemory;
        return .{ .reg = addr, .imm = imm };
    }

    fn emitSharedBaseMove(self: *Emitter, addr: u32, shared: u32) EmitError!void {
        const allocation = self.shared_allocations.get(shared) orelse return error.InvalidArtifact;
        if (allocation.byte_offset != null) {
            try self.line("    mov.u32            %r{d}, __choir_dynamic_shared;", .{addr});
        } else {
            try self.line("    mov.u32            %r{d}, __choir_shared{d};", .{ addr, shared });
        }
    }

    fn emitPointerAddress(self: *Emitter, ptr_reg: u32, index: *ir.Value, element: ScalarKind) EmitError!AddressParts {
        const bytes: u32 = elementByteSize(element);
        var peeled = peelIndexOffset(index);
        var imm = std.math.mul(i64, peeled.offset, bytes) catch overflow: {
            peeled = .{ .base = index, .offset = 0 };
            break :overflow 0;
        };
        if (imm > max_address_immediate or imm < -max_address_immediate) {
            peeled = .{ .base = index, .offset = 0 };
            imm = 0;
        }
        const base_value = peeled.base orelse return .{ .reg = ptr_reg, .imm = imm };
        const key = AddressBaseKey{
            .space = ptr_reg,
            .base = @intFromPtr(base_value),
            .bytes = bytes,
        };
        if (self.pointer_bases.get(key)) |reg| return .{ .reg = reg, .imm = imm };
        const base = try self.require(base_value);
        const offset_reg = self.allocPtr();
        const addr = self.allocPtr();
        switch (base) {
            .u64 => |reg| try self.line("    mul.lo.u64 %rd{d}, %rd{d}, {d};", .{
                offset_reg, reg, bytes,
            }),
            .s32 => |reg| try self.line("    mul.wide.s32 %rd{d}, %r{d}, {d};", .{
                offset_reg, reg, bytes,
            }),
            .u32 => |reg| try self.line("    mul.wide.u32       %rd{d}, %r{d}, {d};", .{
                offset_reg, reg, bytes,
            }),
            else => return error.UnsupportedOperation,
        }
        try self.line("    add.s64            %rd{d}, %rd{d}, %rd{d};", .{ addr, ptr_reg, offset_reg });
        self.pointer_bases.put(self.allocator, key, addr) catch return error.OutOfMemory;
        return .{ .reg = addr, .imm = imm };
    }

    fn emitConstant(self: *Emitter, op: ArithDialect.ConstantOp) EmitError!void {
        const result = op.getResult();
        switch (try computeKind(result.type)) {
            .index => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                const out = self.allocU32();
                try self.line("    mov.u32            %r{d}, {d};", .{ out, @as(u32, @bitCast(@as(i32, @intCast(value)))) });
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .i16, .i32 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                const out = self.allocU32();
                try self.line("    mov.u32            %r{d}, {d};", .{ out, @as(u32, @bitCast(@as(i32, @intCast(value)))) });
                try self.bind(result, .{ .s32 = out });
            },
            .u8, .u16, .u32 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                const out = self.allocU32();
                const narrowed = std.math.cast(u32, value) orelse return error.InvalidArtifact;
                try self.line("    mov.u32            %r{d}, {d};", .{ out, narrowed });
                try self.bind(result, .{ .u32 = out });
            },
            .i64, .u64 => {
                const value = op.getIntValue() orelse return error.InvalidArtifact;
                const out = self.allocU64();
                try self.line("    mov.u64            %rd{d}, {d};", .{ out, @as(u64, @bitCast(value)) });
                try self.bind(result, .{ .u64 = out });
            },
            .f32 => {
                const value = op.getFloatValue() orelse return error.InvalidArtifact;
                const canonical = switch (try scalarKind(result.type)) {
                    .f16 => @as(f64, @floatCast(@as(f16, @floatCast(value)))),
                    .bf16 => dialects.arith.scalar.roundBfloat(value),
                    else => value,
                };
                const out = self.allocF32();
                try self.line("    mov.f32            %f{d}, 0f{X:0>8};", .{ out, f32Bits(canonical) });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const value = op.getFloatValue() orelse return error.InvalidArtifact;
                const out = self.allocF64();
                try self.line("    mov.f64            %fd{d}, 0d{X:0>16};", .{ out, f64Bits(value) });
                try self.bind(result, .{ .f64 = out });
            },
            .f16, .bf16 => unreachable,
            .bool => {
                const bool_attr = op.op.getAttrAs(ir.Attribute.BoolAttr, "value") orelse return error.InvalidArtifact;
                const out = self.allocPred();
                const source: u32 = if (bool_attr.getValue()) 1 else 0;
                try self.line("    setp.ne.u32        %p{d}, {d}, 0;", .{ out, source });
                try self.bind(result, .{ .pred = out });
            },
        }
    }

    fn emitBinary(self: *Emitter, op: *ir.Operation, comptime instruction: []const u8) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (try computeKind(result.type)) {
            .index, .u8, .u16, .u32 => {
                const out = self.allocU32();
                if (std.mem.eql(u8, instruction, "mul")) {
                    try self.line("    mul.lo.u32         %r{d}, %r{d}, %r{d};", .{ out, try self.asU32(lhs), try self.asU32(rhs) });
                } else if (std.mem.eql(u8, instruction, "max") or std.mem.eql(u8, instruction, "min")) {
                    try self.line("    {s}.u32            %r{d}, %r{d}, %r{d};", .{ instruction, out, try self.asU32(lhs), try self.asU32(rhs) });
                } else {
                    try self.line("    {s}.u32            %r{d}, %r{d}, %r{d};", .{ instruction, out, try self.asU32(lhs), try self.asU32(rhs) });
                }
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .i16, .i32 => {
                const out = self.allocU32();
                if (std.mem.eql(u8, instruction, "mul")) {
                    try self.line("    mul.lo.u32         %r{d}, %r{d}, %r{d};", .{ out, try self.asU32(lhs), try self.asU32(rhs) });
                } else if (std.mem.eql(u8, instruction, "max") or std.mem.eql(u8, instruction, "min")) {
                    try self.line("    {s}.s32            %r{d}, %r{d}, %r{d};", .{ instruction, out, try self.asU32(lhs), try self.asU32(rhs) });
                } else {
                    try self.line("    {s}.u32            %r{d}, %r{d}, %r{d};", .{ instruction, out, try self.asU32(lhs), try self.asU32(rhs) });
                }
                try self.bind(result, .{ .s32 = out });
            },
            .i64 => {
                const out = self.allocU64();
                if (std.mem.eql(u8, instruction, "mul")) {
                    try self.line("    mul.lo.u64         %rd{d}, %rd{d}, %rd{d};", .{ out, try self.asU64(lhs), try self.asU64(rhs) });
                } else if (std.mem.eql(u8, instruction, "max") or std.mem.eql(u8, instruction, "min")) {
                    try self.line("    {s}.s64            %rd{d}, %rd{d}, %rd{d};", .{ instruction, out, try self.asU64(lhs), try self.asU64(rhs) });
                } else {
                    try self.line("    {s}.u64            %rd{d}, %rd{d}, %rd{d};", .{ instruction, out, try self.asU64(lhs), try self.asU64(rhs) });
                }
                try self.bind(result, .{ .u64 = out });
            },
            .u64 => {
                const out = self.allocU64();
                if (std.mem.eql(u8, instruction, "mul")) {
                    try self.line("    mul.lo.u64         %rd{d}, %rd{d}, %rd{d};", .{ out, try self.asU64(lhs), try self.asU64(rhs) });
                } else if (std.mem.eql(u8, instruction, "max") or std.mem.eql(u8, instruction, "min")) {
                    try self.line("    {s}.u64            %rd{d}, %rd{d}, %rd{d};", .{ instruction, out, try self.asU64(lhs), try self.asU64(rhs) });
                } else {
                    try self.line("    {s}.u64            %rd{d}, %rd{d}, %rd{d};", .{ instruction, out, try self.asU64(lhs), try self.asU64(rhs) });
                }
                try self.bind(result, .{ .u64 = out });
            },
            .f32 => {
                const out = self.allocF32();
                try self.line("    " ++ comptime floatBinaryMnemonic(instruction, "f32") ++ "%f{d}, %f{d}, %f{d};", .{ out, try self.asF32(lhs), try self.asF32(rhs) });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = self.allocF64();
                try self.line("    " ++ comptime floatBinaryMnemonic(instruction, "f64") ++ "%fd{d}, %fd{d}, %fd{d};", .{ out, try self.asF64(lhs), try self.asF64(rhs) });
                if (comptime isMinMax(instruction)) try self.emitF64CanonicalNan(out);
                try self.bind(result, .{ .f64 = out });
            },
            .f16, .bf16 => unreachable,
            .bool => return error.UnsupportedOperation,
        }
    }

    fn emitUmulhi(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        const kind = try scalarKind(result.type);
        switch (kind) {
            .i8, .u8, .i16, .u16 => {
                const bits = gpu_layout.narrowIntegerBits(kind).?;
                const a = try self.narrowRegister(try self.asU32(lhs), bits, false);
                const b = try self.narrowRegister(try self.asU32(rhs), bits, false);
                const product = self.allocU32();
                const out = self.allocU32();
                try self.line("    mul.lo.u32         %r{d}, %r{d}, %r{d};", .{ product, a, b });
                try self.line("    shr.u32            %r{d}, %r{d}, {d};", .{ out, product, bits });
                try self.bind(result, intValueForKind(kind, out));
            },
            .index, .i32, .u32 => {
                const out = self.allocU32();
                try self.line("    mul.hi.u32         %r{d}, %r{d}, %r{d};", .{ out, try self.asU32(lhs), try self.asU32(rhs) });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const out = self.allocU64();
                try self.line("    mul.hi.u64         %rd{d}, %rd{d}, %rd{d};", .{ out, try self.asU64(lhs), try self.asU64(rhs) });
                try self.bind(result, .{ .u64 = out });
            },
            .f32, .f16, .bf16, .f64, .bool => return error.UnsupportedOperation,
        }
    }

    fn emitNeg(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        switch (try computeKind(result.type)) {
            .i64, .u64 => {
                const out = self.allocU64();
                try self.line("    neg.s64            %rd{d}, %rd{d};", .{ out, try self.asU64(input) });
                try self.bind(result, .{ .u64 = out });
            },
            .i8, .i16, .i32 => {
                const out = self.allocU32();
                try self.line("    neg.s32            %r{d}, %r{d};", .{ out, try self.asU32(input) });
                try self.bind(result, .{ .s32 = out });
            },
            .u8, .u16, .u32, .index => {
                const out = self.allocU32();
                try self.line("    neg.s32            %r{d}, %r{d};", .{ out, try self.asU32(input) });
                try self.bind(result, .{ .u32 = out });
            },
            .f32 => try self.bind(result, .{ .f32 = try self.emitF32SignBits(.neg, try self.asF32(input)) }),
            .f64 => try self.bind(result, .{ .f64 = try self.emitF64SignBits(.neg, try self.asF64(input)) }),
            .f16, .bf16 => unreachable,
            .bool => return error.UnsupportedOperation,
        }
    }

    fn emitDiv(self: *Emitter, op: *ir.Operation) EmitError!void {
        try self.emitDivision(op, false);
    }

    pub fn emitRem(self: *Emitter, op: *ir.Operation) EmitError!void {
        try self.emitDivision(op, true);
    }

    fn emitDivision(self: *Emitter, op: *ir.Operation, comptime remainder: bool) EmitError!void {
        const instruction = if (remainder) "rem" else "div";
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (try computeKind(result.type)) {
            .i64 => {
                const out = self.allocU64();
                try self.line("    {s}.s64            %rd{d}, %rd{d}, %rd{d};", .{ instruction, out, try self.asU64(lhs), try self.asU64(rhs) });
                try self.bind(result, .{ .u64 = out });
            },
            .u64 => {
                const out = self.allocU64();
                try self.line("    {s}.u64            %rd{d}, %rd{d}, %rd{d};", .{ instruction, out, try self.asU64(lhs), try self.asU64(rhs) });
                try self.bind(result, .{ .u64 = out });
            },
            .index, .u8, .u16, .u32 => {
                const out = self.allocU32();
                try self.line("    {s}.u32            %r{d}, %r{d}, %r{d};", .{ instruction, out, try self.asU32(lhs), try self.asU32(rhs) });
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .i16, .i32 => {
                const out = self.allocU32();
                try self.line("    {s}.s32            %r{d}, %r{d}, %r{d};", .{ instruction, out, try self.asU32(lhs), try self.asU32(rhs) });
                try self.bind(result, .{ .s32 = out });
            },
            .f32 => {
                if (remainder) return error.UnsupportedOperation;
                const out = self.allocF32();
                try self.line("    div.{s}.f32        %f{d}, %f{d}, %f{d};", .{
                    roundingQualifier(op.getContext().arithmetic_policy.division),
                    out,
                    try self.asF32(lhs),
                    try self.asF32(rhs),
                });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                if (remainder) return error.UnsupportedOperation;
                const out = self.allocF64();
                try self.line("    div.rn.f64         %fd{d}, %fd{d}, %fd{d};", .{ out, try self.asF64(lhs), try self.asF64(rhs) });
                try self.bind(result, .{ .f64 = out });
            },
            .f16, .bf16 => unreachable,
            .bool => return error.UnsupportedOperation,
        }
    }

    fn emitAbs(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        switch (try computeKind(result.type)) {
            .i64 => {
                const out = self.allocU64();
                try self.line("    abs.s64            %rd{d}, %rd{d};", .{ out, try self.asU64(input) });
                try self.bind(result, .{ .u64 = out });
            },
            .u64 => {
                const out = self.allocU64();
                try self.line("    mov.u64            %rd{d}, %rd{d};", .{ out, try self.asU64(input) });
                try self.bind(result, .{ .u64 = out });
            },
            .i8, .i16, .i32 => {
                const out = self.allocU32();
                try self.line("    abs.s32            %r{d}, %r{d};", .{ out, try self.asU32(input) });
                try self.bind(result, .{ .s32 = out });
            },
            .u8, .u16, .u32, .index => {
                const out = self.allocU32();
                try self.line("    mov.u32            %r{d}, %r{d};", .{ out, try self.asU32(input) });
                try self.bind(result, .{ .u32 = out });
            },
            .f32 => try self.bind(result, .{ .f32 = try self.emitF32SignBits(.abs, try self.asF32(input)) }),
            .f64 => try self.bind(result, .{ .f64 = try self.emitF64SignBits(.abs, try self.asF64(input)) }),
            .f16, .bf16 => unreachable,
            .bool => return error.UnsupportedOperation,
        }
    }

    const SignOperation = enum { neg, abs };

    fn emitF32SignBits(self: *Emitter, operation: SignOperation, input: u32) EmitError!u32 {
        const bits = self.allocU32();
        const mask = self.allocU32();
        const answer = self.allocU32();
        const out = self.allocF32();
        try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, input });
        switch (operation) {
            .neg => {
                try self.line("    mov.u32            %r{d}, 2147483648;", .{mask});
                try self.line("    xor.b32            %r{d}, %r{d}, %r{d};", .{ answer, bits, mask });
            },
            .abs => {
                try self.line("    mov.u32            %r{d}, 2147483647;", .{mask});
                try self.line("    and.b32            %r{d}, %r{d}, %r{d};", .{ answer, bits, mask });
            },
        }
        try self.line("    mov.b32            %f{d}, %r{d};", .{ out, answer });
        return out;
    }

    fn emitF64SignBits(self: *Emitter, operation: SignOperation, input: u32) EmitError!u32 {
        const bits = self.allocU64();
        const mask = self.allocU64();
        const answer = self.allocU64();
        const out = self.allocF64();
        try self.line("    mov.b64            %rd{d}, %fd{d};", .{ bits, input });
        switch (operation) {
            .neg => {
                try self.line("    mov.u64            %rd{d}, 9223372036854775808;", .{mask});
                try self.line("    xor.b64            %rd{d}, %rd{d}, %rd{d};", .{ answer, bits, mask });
            },
            .abs => {
                try self.line("    mov.u64            %rd{d}, 9223372036854775807;", .{mask});
                try self.line("    and.b64            %rd{d}, %rd{d}, %rd{d};", .{ answer, bits, mask });
            },
        }
        try self.line("    mov.b64            %fd{d}, %rd{d};", .{ out, answer });
        return out;
    }

    fn emitFloatUnary(self: *Emitter, op: *ir.Operation, comptime instruction: []const u8) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try computeKind(result.type)) != .f32) return error.UnsupportedOperation;
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const out = self.allocF32();
        try self.line("    {s}.f32            %f{d}, %f{d};", .{ instruction, out, input });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitPolynomial(self: *Emitter, coefficients: []const f32, at: u32) EmitError!u32 {
        var accumulator = self.allocF32();
        try self.line("    mov.f32            %f{d}, 0f{X:0>8};", .{ accumulator, @as(u32, @bitCast(coefficients[0])) });
        for (coefficients[1..]) |coefficient| {
            const next = self.allocF32();
            try self.line("    fma.rn.f32         %f{d}, %f{d}, %f{d}, 0f{X:0>8};", .{
                next, accumulator, at, @as(u32, @bitCast(coefficient)),
            });
            accumulator = next;
        }
        return accumulator;
    }

    fn emitPowerOfTwo(self: *Emitter, exponent: u32) EmitError!u32 {
        const biased = self.allocU32();
        const shifted = self.allocU32();
        const out = self.allocF32();
        try self.line("    add.s32            %r{d}, %r{d}, 127;", .{ biased, exponent });
        try self.line("    shl.b32            %r{d}, %r{d}, 23;", .{ shifted, biased });
        try self.line("    mov.b32            %f{d}, %r{d};", .{ out, shifted });
        return out;
    }

    fn expSymbol(self: *const Emitter) []const u8 {
        const stem = "__choir_f64_exp_cm_ff2f71f6";
        return if (std.mem.eql(u8, self.entry_name, stem)) stem ++ "_1" else stem;
    }

    fn emitF64Exp(self: *Emitter, result: *ir.Value, operand: *ir.Value) EmitError!void {
        const input = try self.asF64(try self.require(operand));
        try self.bind(result, .{ .f64 = try self.emitF64ExpValue(input) });
    }

    fn emitF64ExpValue(self: *Emitter, input: u32) EmitError!u32 {
        const out = self.allocF64();
        var scratch: f64_exp.Scratch = undefined;
        for (&scratch.fd) |*reg| reg.* = self.allocF64();
        for (&scratch.rd) |*reg| reg.* = self.allocU64();
        for (&scratch.r) |*reg| reg.* = self.allocU32();
        for (&scratch.p) |*reg| reg.* = self.allocPred();
        var labels: f64_exp.Labels = undefined;
        for (&labels) |*label| label.* = self.freshLabel();
        self.uses_f64_exp = true;
        try f64_exp.emitExp(&self.body.writer, self.expSymbol(), input, out, scratch, labels);
        return out;
    }

    fn logSymbol(self: *const Emitter) []const u8 {
        const stem = "__choir_f64_log_cm_ff2f71f6";
        return if (std.mem.eql(u8, self.entry_name, stem)) stem ++ "_1" else stem;
    }

    fn emitF64Log(self: *Emitter, result: *ir.Value, operand: *ir.Value) EmitError!void {
        const input = try self.asF64(try self.require(operand));
        try self.bind(result, .{ .f64 = try self.emitF64LogValue(input) });
    }

    fn emitF64LogValue(self: *Emitter, input: u32) EmitError!u32 {
        const out = self.allocF64();
        var scratch: f64_log.Scratch = undefined;
        for (&scratch.fd) |*reg| reg.* = self.allocF64();
        for (&scratch.rd) |*reg| reg.* = self.allocU64();
        for (&scratch.r) |*reg| reg.* = self.allocU32();
        for (&scratch.p) |*reg| reg.* = self.allocPred();
        var labels: f64_log.Labels = undefined;
        for (&labels) |*label| label.* = self.freshLabel();
        self.uses_f64_log = true;
        try f64_log.emitLog(&self.body.writer, self.logSymbol(), input, out, scratch, labels);
        return out;
    }

    fn emitTanh(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try scalarKind(result.type)) != .f32) return error.UnsupportedOperation;
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const absolute = self.allocF32();
        const out = self.allocF32();
        const bits = self.allocU32();
        const sign = self.allocU32();
        const output_bits = self.allocU32();
        const special = self.allocPred();
        const signed_result = self.freshLabel();
        const done = self.freshLabel();
        try self.line("    abs.f32            %f{d}, %f{d};", .{ absolute, input });
        try self.line("    mov.f32            %f{d}, %f{d};", .{ out, absolute });
        try self.line("    setp.lt.f32        %p{d}, %f{d}, 0f{X:0>8};", .{ special, absolute, f32Bits(0x1p-12) });
        try self.line("    @%p{d} bra         LTANH_SIGN_{d};", .{ special, signed_result });
        try self.line("    mov.f32            %f{d}, 0f3F800000;", .{out});
        try self.line("    setp.ge.f32        %p{d}, %f{d}, 0f{X:0>8};", .{ special, absolute, f32Bits(10.0) });
        try self.line("    @%p{d} bra         LTANH_SIGN_{d};", .{ special, signed_result });
        const wide = self.allocF64();
        const exponent = self.allocF64();
        const numerator = self.allocF64();
        const denominator = self.allocF64();
        const quotient = self.allocF64();
        try self.line("    cvt.f64.f32        %fd{d}, %f{d};", .{ wide, absolute });
        try self.line("    mul.rn.f64         %fd{d}, %fd{d}, 0dC000000000000000;", .{ exponent, wide });
        const exponential = try self.emitF64ExpValue(exponent);
        try self.line("    sub.rn.f64         %fd{d}, 0d3FF0000000000000, %fd{d};", .{ numerator, exponential });
        try self.line("    add.rn.f64         %fd{d}, 0d3FF0000000000000, %fd{d};", .{ denominator, exponential });
        try self.line("    div.rn.f64         %fd{d}, %fd{d}, %fd{d};", .{ quotient, numerator, denominator });
        try self.line("    cvt.rn.f32.f64     %f{d}, %fd{d};", .{ out, quotient });
        try self.line("LTANH_SIGN_{d}:", .{signed_result});
        try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, input });
        try self.line("    and.b32            %r{d}, %r{d}, 0x80000000;", .{ sign, bits });
        try self.line("    mov.b32            %r{d}, %f{d};", .{ output_bits, out });
        try self.line("    or.b32             %r{d}, %r{d}, %r{d};", .{ output_bits, output_bits, sign });
        try self.line("    mov.b32            %f{d}, %r{d};", .{ out, output_bits });
        try self.line("    setp.nan.f32       %p{d}, %f{d}, %f{d};", .{ special, input, input });
        try self.line("    @!%p{d} bra        LTANH_DONE_{d};", .{ special, done });
        try self.line("    mov.f32            %f{d}, 0f{X:0>8};", .{ out, dialects.arith.canonicalNanBits(.f32) });
        try self.line("LTANH_DONE_{d}:", .{done});
        try self.bind(result, .{ .f32 = out });
    }

    fn emitExp(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try scalarKind(result.type)) == .f64) return self.emitF64Exp(result, op.operands.items[0].value);
        if ((try computeKind(result.type)) != .f32) return error.UnsupportedOperation;
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const raised = self.allocF32();
        const clamped = self.allocF32();
        const shifted = self.allocF32();
        const multiple = self.allocF32();
        const coarse = self.allocF32();
        const reduced = self.allocF32();
        const integer = self.allocU32();
        const lower = self.allocU32();
        const upper = self.allocU32();
        try self.line("    max.f32            %f{d}, %f{d}, 0f{X:0>8};", .{ raised, input, f32Bits(-105.0) });
        try self.line("    min.f32            %f{d}, %f{d}, 0f{X:0>8};", .{ clamped, raised, f32Bits(90.0) });
        try self.line("    fma.rn.f32         %f{d}, %f{d}, 0f{X:0>8}, 0f{X:0>8};", .{ shifted, clamped, f32Bits(exp_inverse_ln2), f32Bits(exp_round_shift) });
        try self.line("    sub.rn.f32         %f{d}, %f{d}, 0f{X:0>8};", .{ multiple, shifted, f32Bits(exp_round_shift) });
        try self.line("    fma.rn.f32         %f{d}, %f{d}, 0f{X:0>8}, %f{d};", .{ coarse, multiple, f32Bits(-ln2_high), clamped });
        try self.line("    fma.rn.f32         %f{d}, %f{d}, 0f{X:0>8}, %f{d};", .{ reduced, multiple, f32Bits(-ln2_low), coarse });
        const polynomial = try self.emitPolynomial(&exp_coefficients, reduced);
        try self.line("    cvt.rzi.s32.f32    %r{d}, %f{d};", .{ integer, multiple });
        try self.line("    shr.s32            %r{d}, %r{d}, 1;", .{ lower, integer });
        try self.line("    sub.s32            %r{d}, %r{d}, %r{d};", .{ upper, integer, lower });
        const lower_scale = try self.emitPowerOfTwo(lower);
        const upper_scale = try self.emitPowerOfTwo(upper);
        const exact = self.allocF32();
        const scaled = self.allocF32();
        const unordered = self.allocPred();
        const out = self.allocF32();
        try self.line("    mul.rn.f32         %f{d}, %f{d}, %f{d};", .{ exact, polynomial, lower_scale });
        try self.line("    mul.rn.f32         %f{d}, %f{d}, %f{d};", .{ scaled, exact, upper_scale });
        try self.line("    setp.nan.f32       %p{d}, %f{d}, %f{d};", .{ unordered, input, input });
        try self.line("    selp.f32           %f{d}, %f{d}, %f{d}, %p{d};", .{ out, input, scaled, unordered });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitLog(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try scalarKind(result.type)) == .f64) return self.emitF64Log(result, op.operands.items[0].value);
        if ((try computeKind(result.type)) != .f32) return error.UnsupportedOperation;
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const subnormal = self.allocPred();
        const raised = self.allocF32();
        const normal = self.allocF32();
        const adjustment = self.allocF32();
        const bits = self.allocU32();
        const offset = self.allocU32();
        const exponent_bits = self.allocU32();
        const significand_bits = self.allocU32();
        const exponent = self.allocU32();
        const significand = self.allocF32();
        const widened = self.allocF32();
        const multiple = self.allocF32();
        const fraction = self.allocF32();
        const square = self.allocF32();
        try self.line("    setp.lt.f32        %p{d}, %f{d}, 0f00800000;", .{ subnormal, input });
        try self.line("    mul.rn.f32         %f{d}, %f{d}, 0f{X:0>8};", .{ raised, input, f32Bits(0x1p23) });
        try self.line("    selp.f32           %f{d}, %f{d}, %f{d}, %p{d};", .{ normal, raised, input, subnormal });
        try self.line("    selp.f32           %f{d}, 0f{X:0>8}, 0f00000000, %p{d};", .{ adjustment, f32Bits(-23.0), subnormal });
        try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, normal });
        try self.line("    sub.s32            %r{d}, %r{d}, 1059760811;", .{ offset, bits });
        try self.line("    and.b32            %r{d}, %r{d}, 0xff800000;", .{ exponent_bits, offset });
        try self.line("    sub.s32            %r{d}, %r{d}, %r{d};", .{ significand_bits, bits, exponent_bits });
        try self.line("    shr.s32            %r{d}, %r{d}, 23;", .{ exponent, exponent_bits });
        try self.line("    mov.b32            %f{d}, %r{d};", .{ significand, significand_bits });
        try self.line("    cvt.rn.f32.s32     %f{d}, %r{d};", .{ widened, exponent });
        try self.line("    add.rn.f32         %f{d}, %f{d}, %f{d};", .{ multiple, widened, adjustment });
        try self.line("    sub.rn.f32         %f{d}, %f{d}, 0f3F800000;", .{ fraction, significand });
        try self.line("    mul.rn.f32         %f{d}, %f{d}, %f{d};", .{ square, fraction, fraction });
        const polynomial = try self.emitPolynomial(&log_coefficients, fraction);
        const tail = self.allocF32();
        const finite = self.allocF32();
        const zero = self.allocPred();
        const infinite = self.allocPred();
        const invalid = self.allocPred();
        const zero_case = self.allocF32();
        const infinite_case = self.allocF32();
        const out = self.allocF32();
        try self.line("    fma.rn.f32         %f{d}, %f{d}, %f{d}, %f{d};", .{ tail, polynomial, square, fraction });
        try self.line("    fma.rn.f32         %f{d}, %f{d}, 0f{X:0>8}, %f{d};", .{ finite, multiple, f32Bits(ln2_high), tail });
        try self.line("    setp.eq.f32        %p{d}, %f{d}, 0f00000000;", .{ zero, input });
        try self.line("    setp.eq.f32        %p{d}, %f{d}, 0f7F800000;", .{ infinite, input });
        try self.line("    setp.ltu.f32       %p{d}, %f{d}, 0f00000000;", .{ invalid, input });
        try self.line("    selp.f32           %f{d}, 0fFF800000, %f{d}, %p{d};", .{ zero_case, finite, zero });
        try self.line("    selp.f32           %f{d}, 0f7F800000, %f{d}, %p{d};", .{ infinite_case, zero_case, infinite });
        try self.line("    selp.f32           %f{d}, 0f7FFFFFFF, %f{d}, %p{d};", .{ out, infinite_case, invalid });
        try self.bind(result, .{ .f32 = out });
    }

    fn roundingQualifier(choice: ir.interfaces.effects.ArithmeticPolicy.Rounding) []const u8 {
        return switch (choice) {
            .correctly_rounded => "rn",
            .approximate => "approx",
        };
    }

    pub fn emitSqrt(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        switch (try computeKind(result.type)) {
            .f32 => {
                const out = self.allocF32();
                try self.line("    sqrt.{s}.f32       %f{d}, %f{d};", .{
                    roundingQualifier(op.getContext().arithmetic_policy.square_root),
                    out,
                    try self.asF32(input),
                });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = self.allocF64();
                try self.line("    sqrt.rn.f64        %fd{d}, %fd{d};", .{ out, try self.asF64(input) });
                try self.bind(result, .{ .f64 = out });
            },
            else => return error.UnsupportedOperation,
        }
    }

    fn emitFloatIntegralUnary(self: *Emitter, op: *ir.Operation, comptime instruction: []const u8) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        switch (try computeKind(result.type)) {
            .f32 => {
                const out = self.allocF32();
                try self.line("    {s}.f32.f32        %f{d}, %f{d};", .{ instruction, out, try self.asF32(input) });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = self.allocF64();
                try self.line("    {s}.f64.f64        %fd{d}, %fd{d};", .{ instruction, out, try self.asF64(input) });
                try self.bind(result, .{ .f64 = out });
            },
            else => return error.UnsupportedOperation,
        }
    }

    fn emitRound(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try computeKind(result.type)) != .f32) return error.UnsupportedOperation;
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const abs_value = self.allocF32();
        const truncated = self.allocF32();
        const fraction = self.allocF32();
        const carries = self.allocPred();
        const carry = self.allocF32();
        const rounded_abs = self.allocF32();
        const input_bits = self.allocU32();
        const sign_mask = self.allocU32();
        const sign_bits = self.allocU32();
        const rounded_bits = self.allocU32();
        const magnitude_mask = self.allocU32();
        const magnitude_bits = self.allocU32();
        const result_bits = self.allocU32();
        const out = self.allocF32();
        try self.line("    abs.f32            %f{d}, %f{d};", .{ abs_value, input });
        try self.line("    cvt.rzi.f32.f32    %f{d}, %f{d};", .{ truncated, abs_value });
        try self.line("    sub.rn.f32         %f{d}, %f{d}, %f{d};", .{ fraction, abs_value, truncated });
        try self.line("    setp.ge.f32        %p{d}, %f{d}, 0f3F000000;", .{ carries, fraction });
        try self.line("    selp.f32           %f{d}, 0f3F800000, 0f00000000, %p{d};", .{ carry, carries });
        try self.line("    add.rn.f32         %f{d}, %f{d}, %f{d};", .{ rounded_abs, truncated, carry });
        try self.line("    mov.b32            %r{d}, %f{d};", .{ input_bits, input });
        try self.line("    mov.u32            %r{d}, 2147483648;", .{sign_mask});
        try self.line("    and.b32            %r{d}, %r{d}, %r{d};", .{ sign_bits, input_bits, sign_mask });
        try self.line("    mov.b32            %r{d}, %f{d};", .{ rounded_bits, rounded_abs });
        try self.line("    mov.u32            %r{d}, 2147483647;", .{magnitude_mask});
        try self.line("    and.b32            %r{d}, %r{d}, %r{d};", .{ magnitude_bits, rounded_bits, magnitude_mask });
        try self.line("    or.b32             %r{d}, %r{d}, %r{d};", .{ result_bits, magnitude_bits, sign_bits });
        try self.line("    mov.b32            %f{d}, %r{d};", .{ out, result_bits });
        try self.bind(result, .{ .f32 = out });
    }

    fn emitCompare(self: *Emitter, op: ArithDialect.CmpOp) EmitError!void {
        const result = op.getResult();
        var lhs = try self.require(op.op.operands.items[0].value);
        var rhs = try self.require(op.op.operands.items[1].value);
        const pred = op.getPredicate() orelse return error.InvalidArtifact;
        const out = self.allocPred();
        const operand_kind = try scalarKind(op.op.operands.items[0].value.type);
        if (gpu_layout.narrowIntegerBits(operand_kind)) |width| {
            const unsigned = dialects.arith.predicate.unsignedOrder(pred, operand_kind) orelse
                (operand_kind == .u8 or operand_kind == .u16);
            lhs = .{ .u32 = try self.narrowRegister(try self.asU32(lhs), width, !unsigned) };
            rhs = .{ .u32 = try self.narrowRegister(try self.asU32(rhs), width, !unsigned) };
        }
        var comparison_kind = try computeKind(op.op.operands.items[0].value.type);
        if (dialects.arith.predicate.unsignedOrder(pred, comparison_kind)) |unsigned| {
            comparison_kind = switch (comparison_kind) {
                .index, .i8, .i16, .i32, .u8, .u16, .u32 => if (unsigned) .u32 else .i32,
                .i64, .u64 => if (unsigned) .u64 else .i64,
                else => return error.UnsupportedOperation,
            };
        }
        switch (comparison_kind) {
            .index, .u8, .u16, .u32 => try self.line(
                "    setp.{s}.u32        %p{d}, %r{d}, %r{d};",
                .{ ptxPredicate(pred), out, try self.asU32(lhs), try self.asU32(rhs) },
            ),
            .i8, .i16, .i32 => try self.line(
                "    setp.{s}.s32        %p{d}, %r{d}, %r{d};",
                .{ ptxPredicate(pred), out, try self.asU32(lhs), try self.asU32(rhs) },
            ),
            .i64 => try self.line(
                "    setp.{s}.s64        %p{d}, %rd{d}, %rd{d};",
                .{ ptxPredicate(pred), out, try self.asU64(lhs), try self.asU64(rhs) },
            ),
            .u64 => try self.line(
                "    setp.{s}.u64        %p{d}, %rd{d}, %rd{d};",
                .{ ptxPredicate(pred), out, try self.asU64(lhs), try self.asU64(rhs) },
            ),
            .f32 => try self.line(
                "    setp.{s}.f32        %p{d}, %f{d}, %f{d};",
                .{ ptxFloatPredicate(pred), out, try self.asF32(lhs), try self.asF32(rhs) },
            ),
            .f64 => try self.line(
                "    setp.{s}.f64        %p{d}, %fd{d}, %fd{d};",
                .{ ptxFloatPredicate(pred), out, try self.asF64(lhs), try self.asF64(rhs) },
            ),
            .f16, .bf16 => unreachable,
            .bool => return error.UnsupportedOperation,
        }
        try self.bind(result, .{ .pred = out });
    }

    fn emitSelect(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const cond = try self.asPred(try self.require(op.operands.items[0].value));
        const true_value = try self.require(op.operands.items[1].value);
        const false_value = try self.require(op.operands.items[2].value);
        switch (try computeKind(result.type)) {
            .index, .u8, .u16, .u32 => {
                const out = self.allocU32();
                try self.line("    selp.u32           %r{d}, %r{d}, %r{d}, %p{d};", .{ out, try self.asU32(true_value), try self.asU32(false_value), cond });
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .i16, .i32 => {
                const out = self.allocU32();
                try self.line("    selp.u32           %r{d}, %r{d}, %r{d}, %p{d};", .{ out, try self.asU32(true_value), try self.asU32(false_value), cond });
                try self.bind(result, .{ .s32 = out });
            },
            .i64, .u64 => {
                const out = self.allocU64();
                try self.line("    selp.b64           %rd{d}, %rd{d}, %rd{d}, %p{d};", .{ out, try self.asU64(true_value), try self.asU64(false_value), cond });
                try self.bind(result, .{ .u64 = out });
            },
            .f32 => {
                const out = self.allocF32();
                try self.line("    selp.f32           %f{d}, %f{d}, %f{d}, %p{d};", .{ out, try self.asF32(true_value), try self.asF32(false_value), cond });
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = self.allocF64();
                try self.line("    selp.f64           %fd{d}, %fd{d}, %fd{d}, %p{d};", .{ out, try self.asF64(true_value), try self.asF64(false_value), cond });
                try self.bind(result, .{ .f64 = out });
            },
            .f16, .bf16 => unreachable,
            .bool => {
                const inverted = self.allocPred();
                const true_taken = self.allocPred();
                const false_taken = self.allocPred();
                const out = self.allocPred();
                try self.line("    not.pred           %p{d}, %p{d};", .{ inverted, cond });
                try self.line("    and.pred           %p{d}, %p{d}, %p{d};", .{ true_taken, try self.asPred(true_value), cond });
                try self.line("    and.pred           %p{d}, %p{d}, %p{d};", .{ false_taken, try self.asPred(false_value), inverted });
                try self.line("    or.pred            %p{d}, %p{d}, %p{d};", .{ out, true_taken, false_taken });
                try self.bind(result, .{ .pred = out });
            },
        }
    }

    fn emitCast(self: *Emitter, op: ArithDialect.CastOp) EmitError!void {
        const input = try self.require(op.getInput());
        const source_kind = try scalarKind(op.getInput().type);
        const result = op.getResult();
        if (narrowConversionRefusal(source_kind, try scalarKind(result.type)) != null) {
            return error.UnsupportedOperation;
        }
        switch (try computeKind(result.type)) {
            .index, .u8, .u16, .u32 => {
                const out = self.allocU32();
                switch (input) {
                    .u32, .s32 => try self.line("    mov.u32            %r{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .u64 => try self.line("    cvt.u32.u64        %r{d}, %rd{d};", .{ out, try self.asU64(input) }),
                    .pred => |pred| {
                        const one = self.allocU32();
                        const zero = self.allocU32();
                        try self.line("    mov.u32            %r{d}, 1;", .{one});
                        try self.line("    mov.u32            %r{d}, 0;", .{zero});
                        try self.line("    selp.u32           %r{d}, %r{d}, %r{d}, %p{d};", .{ out, one, zero, pred });
                    },
                    .f32 => try self.line("    cvt.rzi.u32.f32    %r{d}, %f{d};", .{ out, try self.asF32(input) }),
                    .f64 => try self.line("    cvt.rzi.u32.f64    %r{d}, %fd{d};", .{ out, try self.asF64(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .i16, .i32 => {
                const out = self.allocU32();
                switch (input) {
                    .u32, .s32 => try self.line("    mov.u32            %r{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .u64 => try self.line("    cvt.u32.u64        %r{d}, %rd{d};", .{ out, try self.asU64(input) }),
                    .pred => |pred| {
                        const one = self.allocU32();
                        const zero = self.allocU32();
                        try self.line("    mov.u32            %r{d}, 1;", .{one});
                        try self.line("    mov.u32            %r{d}, 0;", .{zero});
                        try self.line("    selp.u32           %r{d}, %r{d}, %r{d}, %p{d};", .{ out, one, zero, pred });
                    },
                    .f32 => try self.line("    cvt.rzi.s32.f32    %r{d}, %f{d};", .{ out, try self.asF32(input) }),
                    .f64 => try self.line("    cvt.rzi.s32.f64    %r{d}, %fd{d};", .{ out, try self.asF64(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .s32 = out });
            },
            .i64 => {
                const out = self.allocU64();
                switch (input) {
                    .s32 => try self.line("    cvt.s64.s32        %rd{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .u32 => try self.line("    cvt.u64.u32        %rd{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .u64 => try self.line("    mov.u64            %rd{d}, %rd{d};", .{ out, try self.asU64(input) }),
                    .f32 => try self.line("    cvt.rzi.s64.f32    %rd{d}, %f{d};", .{ out, try self.asF32(input) }),
                    .f64 => try self.line("    cvt.rzi.s64.f64    %rd{d}, %fd{d};", .{ out, try self.asF64(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .u64 = out });
            },
            .u64 => {
                const out = self.allocU64();
                switch (input) {
                    .s32 => try self.line("    cvt.u64.s32        %rd{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .u32 => try self.line("    cvt.u64.u32        %rd{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .u64 => try self.line("    mov.u64            %rd{d}, %rd{d};", .{ out, try self.asU64(input) }),
                    .pred => |pred| {
                        const one = self.allocU64();
                        const zero = self.allocU64();
                        try self.line("    mov.u64            %rd{d}, 1;", .{one});
                        try self.line("    mov.u64            %rd{d}, 0;", .{zero});
                        try self.line("    selp.b64           %rd{d}, %rd{d}, %rd{d}, %p{d};", .{ out, one, zero, pred });
                    },
                    .f32 => try self.line("    cvt.rzi.u64.f32    %rd{d}, %f{d};", .{ out, try self.asF32(input) }),
                    .f64 => try self.line("    cvt.rzi.u64.f64    %rd{d}, %fd{d};", .{ out, try self.asF64(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .u64 = out });
            },
            .f32 => {
                const out = self.allocF32();
                switch (input) {
                    .u32 => try self.line("    cvt.rn.f32.u32     %f{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .s32 => try self.line("    cvt.rn.f32.s32     %f{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .u64 => try self.line("    cvt.rn.f32.{s}     %f{d}, %rd{d};", .{ if (source_kind == .i64) "s64" else "u64", out, try self.asU64(input) }),
                    .f32 => try self.line("    mov.f32            %f{d}, %f{d};", .{ out, if (source_kind == .f16 or source_kind == .bf16) try self.emitQuietCarrier(try self.asF32(input)) else try self.asF32(input) }),
                    .f64 => try self.line("    cvt.rn.f32.f64     %f{d}, %fd{d};", .{ out, try self.asF64(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = self.allocF64();
                switch (input) {
                    .u32 => try self.line("    cvt.rn.f64.u32     %fd{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .s32 => try self.line("    cvt.rn.f64.s32     %fd{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .u64 => try self.line("    cvt.rn.f64.{s}     %fd{d}, %rd{d};", .{ if (source_kind == .i64) "s64" else "u64", out, try self.asU64(input) }),
                    .f32 => try self.line("    cvt.f64.f32        %fd{d}, %f{d};", .{ out, if (source_kind == .f16 or source_kind == .bf16) try self.emitQuietCarrier(try self.asF32(input)) else try self.asF32(input) }),
                    .f64 => try self.line("    mov.f64            %fd{d}, %fd{d};", .{ out, try self.asF64(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .f64 = out });
            },
            .f16, .bf16 => unreachable,
            .bool => return error.UnsupportedOperation,
        }
    }

    fn emitBitcast(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        switch (try scalarKind(result.type)) {
            .i8, .i16 => {
                const out = self.allocU32();
                switch (input) {
                    .u32, .s32 => try self.line("    mov.b32            %r{d}, %r{d};", .{ out, try self.asU32(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .s32 = out });
            },
            .u8, .u16 => {
                const out = self.allocU32();
                switch (input) {
                    .u32, .s32 => try self.line("    mov.b32            %r{d}, %r{d};", .{ out, try self.asU32(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .u32 = out });
            },
            .i64, .u64 => {
                const out = self.allocU64();
                switch (input) {
                    .u64 => try self.line("    mov.b64            %rd{d}, %rd{d};", .{ out, try self.asU64(input) }),
                    .f64 => try self.line("    mov.b64            %rd{d}, %fd{d};", .{ out, try self.asF64(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .u64 = out });
            },
            .index, .u32 => {
                const out = self.allocU32();
                switch (input) {
                    .u32, .s32 => try self.line("    mov.b32            %r{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .f32 => try self.line("    mov.b32            %r{d}, %f{d};", .{ out, try self.asF32(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .u32 = out });
            },
            .i32 => {
                const out = self.allocU32();
                switch (input) {
                    .u32, .s32 => try self.line("    mov.b32            %r{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .f32 => try self.line("    mov.b32            %r{d}, %f{d};", .{ out, try self.asF32(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .s32 = out });
            },
            .f32 => {
                const out = self.allocF32();
                switch (input) {
                    .u32, .s32 => try self.line("    mov.b32            %f{d}, %r{d};", .{ out, try self.asU32(input) }),
                    .f32 => try self.line("    mov.b32            %f{d}, %f{d};", .{ out, try self.asF32(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .f32 = out });
            },
            .f64 => {
                const out = self.allocF64();
                switch (input) {
                    .u64 => try self.line("    mov.b64            %fd{d}, %rd{d};", .{ out, try self.asU64(input) }),
                    .f64 => try self.line("    mov.b64            %fd{d}, %fd{d};", .{ out, try self.asF64(input) }),
                    else => return error.UnsupportedOperation,
                }
                try self.bind(result, .{ .f64 = out });
            },
            .f16, .bf16 => return error.UnsupportedOperation,
            .bool => return error.UnsupportedOperation,
        }
    }

    fn emitBitwise(self: *Emitter, op: *ir.Operation, comptime instruction: []const u8) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const lhs = try self.require(op.operands.items[0].value);
        const rhs = try self.require(op.operands.items[1].value);
        switch (try scalarKind(result.type)) {
            .index, .u8, .u16, .u32 => {
                const out = self.allocU32();
                try self.line("    {s}.b32            %r{d}, %r{d}, %r{d};", .{ instruction, out, try self.asU32(lhs), try self.asU32(rhs) });
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .i16, .i32 => {
                const out = self.allocU32();
                try self.line("    {s}.b32            %r{d}, %r{d}, %r{d};", .{ instruction, out, try self.asU32(lhs), try self.asU32(rhs) });
                try self.bind(result, .{ .s32 = out });
            },
            .i64, .u64 => {
                const out = self.allocU64();
                try self.line("    {s}.b64            %rd{d}, %rd{d}, %rd{d};", .{ instruction, out, try self.asU64(lhs), try self.asU64(rhs) });
                try self.bind(result, .{ .u64 = out });
            },
            .f16, .bf16 => return error.UnsupportedOperation,
            .bool => {
                const out = self.allocPred();
                try self.line("    {s}.pred           %p{d}, %p{d}, %p{d};", .{ instruction, out, try self.asPred(lhs), try self.asPred(rhs) });
                try self.bind(result, .{ .pred = out });
            },
            .f32, .f64 => return error.UnsupportedOperation,
        }
    }

    fn emitPopCount(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        const kind = try scalarKind(result.type);
        switch (kind) {
            .index, .i8, .u8, .i16, .u16, .i32, .u32 => {
                const raw = try self.asU32(input);
                const value = if (gpu_layout.narrowIntegerBits(kind)) |bits| try self.narrowRegister(raw, bits, false) else raw;
                const out = self.allocU32();
                try self.line("    popc.b32           %r{d}, %r{d};", .{ out, value });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const out = self.allocU32();
                try self.line("    popc.b64           %r{d}, %rd{d};", .{ out, try self.asU64(input) });
                const widened = self.allocU64();
                try self.line("    cvt.u64.u32        %rd{d}, %r{d};", .{ widened, out });
                try self.bind(result, .{ .u64 = widened });
            },
            else => return error.UnsupportedOperation,
        }
    }

    fn emitNot(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const input = try self.require(op.operands.items[0].value);
        switch (try scalarKind(result.type)) {
            .index, .u8, .u16, .u32 => {
                const out = self.allocU32();
                try self.line("    not.b32            %r{d}, %r{d};", .{ out, try self.asU32(input) });
                try self.bind(result, .{ .u32 = out });
            },
            .i8, .i16, .i32 => {
                const out = self.allocU32();
                try self.line("    not.b32            %r{d}, %r{d};", .{ out, try self.asU32(input) });
                try self.bind(result, .{ .s32 = out });
            },
            .i64, .u64 => {
                const out = self.allocU64();
                try self.line("    not.b64            %rd{d}, %rd{d};", .{ out, try self.asU64(input) });
                try self.bind(result, .{ .u64 = out });
            },
            .f16, .bf16 => return error.UnsupportedOperation,
            .bool => {
                const out = self.allocPred();
                try self.line("    not.pred           %p{d}, %p{d};", .{ out, try self.asPred(input) });
                try self.bind(result, .{ .pred = out });
            },
            .f32, .f64 => return error.UnsupportedOperation,
        }
    }

    fn emitShift(self: *Emitter, op: *ir.Operation, comptime instruction: []const u8) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(result.type);
        switch (kind) {
            .u8, .u16, .u32, .i8, .i16, .i32 => {
                const value = try self.shiftOperand(
                    try self.asU32(try self.require(op.operands.items[0].value)),
                    kind,
                    instruction,
                );
                const shift = try self.asU32(try self.require(op.operands.items[1].value));
                const out = self.allocU32();
                try self.line("    {s}            %r{d}, %r{d}, %r{d};", .{ instruction, out, value, shift });
                try self.bind(result, intValueForKind(kind, out));
            },
            .i64, .u64 => {
                const value = try self.asU64(try self.require(op.operands.items[0].value));
                const shift = try self.asU64(try self.require(op.operands.items[1].value));
                const amount = self.allocU32();
                try self.line("    cvt.u32.u64        %r{d}, %rd{d};", .{ amount, shift });
                const mnemonic = comptime wideShiftMnemonic(instruction);
                const out = self.allocU64();
                try self.line("    {s}            %rd{d}, %rd{d}, %r{d};", .{ mnemonic, out, value, amount });
                try self.bind(result, .{ .u64 = out });
            },
            else => return error.UnsupportedOperation,
        }
    }

    fn shiftOperand(self: *Emitter, value: u32, kind: ScalarKind, comptime instruction: []const u8) EmitError!u32 {
        if (comptime std.mem.eql(u8, instruction, "shl.b32")) return value;
        const bits = gpu_layout.narrowIntegerBits(kind) orelse return value;
        return self.narrowRegister(value, bits, comptime std.mem.eql(u8, instruction, "shr.s32"));
    }

    fn wideShiftMnemonic(comptime narrow: []const u8) []const u8 {
        if (std.mem.eql(u8, narrow, "shl.b32")) return "shl.b64";
        if (std.mem.eql(u8, narrow, "shr.s32")) return "shr.s64";
        if (std.mem.eql(u8, narrow, "shr.u32")) return "shr.u64";
        @compileError("unsupported shift mnemonic " ++ narrow);
    }

    fn emitVecExtract(self: *Emitter, op: *ir.Operation) EmitError!void {
        const extract = ArithDialect.ExtractOp{ .op = op };
        const vector = try self.require(extract.getVector());
        if (vector != .f32x4) return error.UnsupportedOperation;
        const lane_index = extract.getIndex() orelse return error.InvalidArtifact;
        if (lane_index < 0 or lane_index > 3) return error.InvalidArtifact;
        const lane: u32 = @intCast(lane_index);
        try self.bind(op.getResult(0) orelse return error.InvalidArtifact, .{ .f32 = vector.f32x4 + lane });
    }

    fn emitVecSplat(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if (!isVec4F32Type(result.type)) return error.UnsupportedOperation;
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const base = self.allocF32x4();
        var lane: u32 = 0;
        while (lane < 4) : (lane += 1) {
            try self.line("    mov.f32            %f{d}, %f{d};", .{ base + lane, input });
        }
        try self.bind(result, .{ .f32x4 = base });
    }

    fn emitVecInsert(self: *Emitter, op: *ir.Operation) EmitError!void {
        const insert = ArithDialect.InsertOp{ .op = op };
        const vector = try self.require(insert.getVector());
        if (vector != .f32x4) return error.UnsupportedOperation;
        const lane_value = try self.asF32(try self.require(insert.getScalar()));
        const lane_index = insert.getIndex() orelse return error.InvalidArtifact;
        if (lane_index < 0 or lane_index > 3) return error.InvalidArtifact;
        const target_lane: u32 = @intCast(lane_index);
        const base = self.allocF32x4();
        var lane: u32 = 0;
        while (lane < 4) : (lane += 1) {
            const source = if (lane == target_lane) lane_value else vector.f32x4 + lane;
            try self.line("    mov.f32            %f{d}, %f{d};", .{ base + lane, source });
        }
        try self.bind(op.getResult(0) orelse return error.InvalidArtifact, .{ .f32x4 = base });
    }

    fn emitTf32Round(self: *Emitter, op: *ir.Operation) EmitError!void {
        const input = try self.asF32(try self.require(op.operands.items[0].value));
        const bits = self.allocU32();
        const out = self.allocF32();
        self.requires_sm80 = true;
        try self.line("    cvt.rna.tf32.f32   %r{d}, %f{d};", .{ bits, input });
        try self.line("    mov.b32            %f{d}, %r{d};", .{ out, bits });
        try self.bind(op.getResult(0) orelse return error.InvalidArtifact, .{ .f32 = out });
    }

    fn emitCpAsyncShared(self: *Emitter, op: NvptxDialect.CpAsyncSharedOp) EmitError!void {
        const bytes = op.getBytes() orelse return error.InvalidArtifact;
        if (bytes != 4 and bytes != 8 and bytes != 16) return error.UnsupportedOperation;
        self.requires_sm80 = true;

        const dst = try self.require(op.getDst());
        const dst_info = memrefInfo(op.getDst().type) orelse return error.InvalidArtifact;
        if (dst_info.addr_space != .shared) return error.InvalidArtifact;
        const shared = switch (dst) {
            .shared => |shared| shared,
            else => return error.InvalidArtifact,
        };
        const elements = std.math.divCeil(
            u32,
            bytes,
            elementByteSize(dst_info.element),
        ) catch return error.InvalidArtifact;
        const dst_addr = try self.emitSharedAddress(shared, op.getDstIndex(), dst_info.element, elements);

        const src = try self.require(op.getSrc());
        const src_info = memrefInfo(op.getSrc().type) orelse return error.InvalidArtifact;
        if (!isKernelParameterAddressSpace(src_info.addr_space)) return error.InvalidArtifact;
        const src_ptr = switch (src) {
            .ptr => |ptr_reg| ptr_reg,
            else => return error.InvalidArtifact,
        };
        const src_addr = try self.emitPointerAddress(src_ptr, op.getSrcIndex(), src_info.element);

        const qualifier: []const u8 = if (bytes == 16) "cg" else "ca";
        try self.line("    cp.async.{s}.shared.global [%r{d}+{d}], [%rd{d}+{d}], {d};", .{ qualifier, dst_addr.reg, dst_addr.imm, src_addr.reg, src_addr.imm, bytes });
    }

    fn emitCpAsyncCommit(self: *Emitter, op: NvptxDialect.CpAsyncCommitOp) EmitError!void {
        _ = op;
        self.requires_sm80 = true;
        try self.line("    cp.async.commit_group ;", .{});
    }

    fn emitCpAsyncWait(self: *Emitter, op: NvptxDialect.CpAsyncWaitOp) EmitError!void {
        const groups = op.getGroups() orelse return error.InvalidArtifact;
        self.requires_sm80 = true;
        try self.line("    cp.async.wait_group {d};", .{groups});
    }

    fn emitClock(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(result.type);
        switch (kind) {
            .u64, .i64 => {
                const out = self.allocU64();
                try self.line("    mov.u64            %rd{d}, %clock64;", .{out});
                try self.bind(result, .{ .u64 = out });
            },
            .u32, .i32 => {
                const out = self.allocU32();
                try self.line("    mov.u32            %r{d}, %clock;", .{out});
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return error.UnsupportedOperation,
        }
    }

    fn emitGlobalTimer(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        const kind = try scalarKind(result.type);
        switch (kind) {
            .u64, .i64 => {
                const out = self.allocU64();
                try self.line("    mov.u64            %rd{d}, %globaltimer;", .{out});
                try self.bind(result, .{ .u64 = out });
            },
            .u32, .i32 => {
                const out = self.allocU32();
                try self.line("    mov.u32            %r{d}, %globaltimer_lo;", .{out});
                try self.bind(result, intValueForKind(kind, out));
            },
            else => return error.UnsupportedOperation,
        }
    }

    fn emitMmaSync(self: *Emitter, op: NvptxDialect.MmaSyncOp) EmitError!void {
        const shape = op.getShape() orelse return error.InvalidArtifact;
        const precision = op.getPrecision() orelse return error.InvalidArtifact;
        const acc = precision.accCount();
        if (op.op.operands.items.len != 6 + acc or op.op.getNumResults() != acc) return error.InvalidArtifact;
        self.requires_sm80 = true;

        var ab_regs: [6]u32 = undefined;
        for (0..ab_regs.len) |index| {
            const value = try self.require(op.getOperandValue(index));
            ab_regs[index] = switch (value) {
                .f32 => |freg| blk: {
                    const bits = self.allocU32();
                    try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, freg });
                    break :blk bits;
                },
                .u32, .s32 => |rreg| rreg,
                else => return error.UnsupportedOperation,
            };
        }

        switch (precision) {
            .tf32_f32 => {
                if (shape.m != 16 or shape.n != 8 or shape.k != 8) return error.UnsupportedOperation;
                var c_regs: [4]u32 = undefined;
                for (0..4) |index| c_regs[index] = try self.asF32(try self.require(op.getOperandValue(6 + index)));
                var d_regs: [4]u32 = undefined;
                for (&d_regs) |*reg| reg.* = self.allocF32();
                try self.line("    mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32 {{%f{d}, %f{d}, %f{d}, %f{d}}}, {{%r{d}, %r{d}, %r{d}, %r{d}}}, {{%r{d}, %r{d}}}, {{%f{d}, %f{d}, %f{d}, %f{d}}};", .{
                    d_regs[0],  d_regs[1],  d_regs[2],  d_regs[3],
                    ab_regs[0], ab_regs[1], ab_regs[2], ab_regs[3],
                    ab_regs[4], ab_regs[5], c_regs[0],  c_regs[1],
                    c_regs[2],  c_regs[3],
                });
                for (0..4) |index| {
                    try self.bind(op.op.getResult(index) orelse return error.InvalidArtifact, .{ .f32 = d_regs[index] });
                }
            },
            .f16_f32, .bf16_f32 => {
                if (shape.m != 16 or shape.n != 8 or shape.k != 16) return error.UnsupportedOperation;
                var c_regs: [4]u32 = undefined;
                for (0..4) |index| c_regs[index] = try self.asF32(try self.require(op.getOperandValue(6 + index)));
                var d_regs: [4]u32 = undefined;
                for (&d_regs) |*reg| reg.* = self.allocF32();
                const dtype: []const u8 = if (precision == .bf16_f32) "bf16" else "f16";
                try self.line("    mma.sync.aligned.m16n8k16.row.col.f32.{s}.{s}.f32 {{%f{d}, %f{d}, %f{d}, %f{d}}}, {{%r{d}, %r{d}, %r{d}, %r{d}}}, {{%r{d}, %r{d}}}, {{%f{d}, %f{d}, %f{d}, %f{d}}};", .{
                    dtype,      dtype,
                    d_regs[0],  d_regs[1],
                    d_regs[2],  d_regs[3],
                    ab_regs[0], ab_regs[1],
                    ab_regs[2], ab_regs[3],
                    ab_regs[4], ab_regs[5],
                    c_regs[0],  c_regs[1],
                    c_regs[2],  c_regs[3],
                });
                for (0..4) |index| {
                    try self.bind(op.op.getResult(index) orelse return error.InvalidArtifact, .{ .f32 = d_regs[index] });
                }
            },
            .f16_f16 => {
                if (shape.m != 16 or shape.n != 8 or shape.k != 16) return error.UnsupportedOperation;
                var c_regs: [2]u32 = undefined;
                for (0..2) |index| c_regs[index] = try self.asU32(try self.require(op.getOperandValue(6 + index)));
                var d_regs: [2]u32 = undefined;
                for (&d_regs) |*reg| reg.* = self.allocU32();
                try self.line("    mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 {{%r{d}, %r{d}}}, {{%r{d}, %r{d}, %r{d}, %r{d}}}, {{%r{d}, %r{d}}}, {{%r{d}, %r{d}}};", .{
                    d_regs[0],  d_regs[1],
                    ab_regs[0], ab_regs[1],
                    ab_regs[2], ab_regs[3],
                    ab_regs[4], ab_regs[5],
                    c_regs[0],  c_regs[1],
                });
                for (0..2) |index| {
                    const res = op.op.getResult(index) orelse return error.InvalidArtifact;
                    const kind = try scalarKind(res.type);
                    try self.bind(res, intValueForKind(kind, d_regs[index]));
                }
            },
            .e4m3_f16, .e5m2_f16, .e4m3_e5m2_f16, .e5m2_e4m3_f16 => {
                if (shape.m != 16 or shape.n != 8 or shape.k != 32) return error.UnsupportedOperation;
                self.requires_sm89_fp8 = true;
                var c_regs: [2]u32 = undefined;
                for (0..2) |index| c_regs[index] = try self.asU32(try self.require(op.getOperandValue(6 + index)));
                var d_regs: [2]u32 = undefined;
                for (&d_regs) |*reg| reg.* = self.allocU32();
                const a_ty: []const u8 = switch (precision) {
                    .e4m3_f16, .e4m3_e5m2_f16 => "e4m3",
                    .e5m2_f16, .e5m2_e4m3_f16 => "e5m2",
                    else => unreachable,
                };
                const b_ty: []const u8 = switch (precision) {
                    .e4m3_f16, .e5m2_e4m3_f16 => "e4m3",
                    .e5m2_f16, .e4m3_e5m2_f16 => "e5m2",
                    else => unreachable,
                };
                try self.line("    mma.sync.aligned.m16n8k32.row.col.f16.{s}.{s}.f16 {{%r{d}, %r{d}}}, {{%r{d}, %r{d}, %r{d}, %r{d}}}, {{%r{d}, %r{d}}}, {{%r{d}, %r{d}}};", .{
                    a_ty,       b_ty,
                    d_regs[0],  d_regs[1],
                    ab_regs[0], ab_regs[1],
                    ab_regs[2], ab_regs[3],
                    ab_regs[4], ab_regs[5],
                    c_regs[0],  c_regs[1],
                });
                for (0..2) |index| {
                    const res = op.op.getResult(index) orelse return error.InvalidArtifact;
                    const kind = try scalarKind(res.type);
                    try self.bind(res, intValueForKind(kind, d_regs[index]));
                }
            },
            .e4m3_f32, .e5m2_f32, .e4m3_e5m2_f32, .e5m2_e4m3_f32 => {
                if (shape.m != 16 or shape.n != 8 or shape.k != 32) return error.UnsupportedOperation;
                self.requires_sm89_fp8 = true;
                var c_regs: [4]u32 = undefined;
                for (0..4) |index| c_regs[index] = try self.asF32(try self.require(op.getOperandValue(6 + index)));
                var d_regs: [4]u32 = undefined;
                for (&d_regs) |*reg| reg.* = self.allocF32();
                const a_ty: []const u8 = switch (precision) {
                    .e4m3_f32, .e4m3_e5m2_f32 => "e4m3",
                    .e5m2_f32, .e5m2_e4m3_f32 => "e5m2",
                    else => unreachable,
                };
                const b_ty: []const u8 = switch (precision) {
                    .e4m3_f32, .e5m2_e4m3_f32 => "e4m3",
                    .e5m2_f32, .e4m3_e5m2_f32 => "e5m2",
                    else => unreachable,
                };
                try self.line("    mma.sync.aligned.m16n8k32.row.col.f32.{s}.{s}.f32 {{%f{d}, %f{d}, %f{d}, %f{d}}}, {{%r{d}, %r{d}, %r{d}, %r{d}}}, {{%r{d}, %r{d}}}, {{%f{d}, %f{d}, %f{d}, %f{d}}};", .{
                    a_ty,       b_ty,
                    d_regs[0],  d_regs[1],
                    d_regs[2],  d_regs[3],
                    ab_regs[0], ab_regs[1],
                    ab_regs[2], ab_regs[3],
                    ab_regs[4], ab_regs[5],
                    c_regs[0],  c_regs[1],
                    c_regs[2],  c_regs[3],
                });
                for (0..4) |index| {
                    try self.bind(op.op.getResult(index) orelse return error.InvalidArtifact, .{ .f32 = d_regs[index] });
                }
            },
        }
    }

    fn emitFma(self: *Emitter, op: *ir.Operation) EmitError!void {
        const result = op.getResult(0) orelse return error.InvalidArtifact;
        if ((try scalarKind(result.type)) == .f64) {
            const a = try self.asF64(try self.require(op.operands.items[0].value));
            const b = try self.asF64(try self.require(op.operands.items[1].value));
            const c = try self.asF64(try self.require(op.operands.items[2].value));
            const out = self.allocF64();
            try self.line("    fma.rn.f64         %fd{d}, %fd{d}, %fd{d}, %fd{d};", .{ out, a, b, c });
            try self.emitF64CanonicalNan(out);
            try self.bind(result, .{ .f64 = out });
            return;
        }
        if ((try scalarKind(result.type)) != .f32) return error.UnsupportedOperation;
        const a = try self.asF32(try self.require(op.operands.items[0].value));
        const b = try self.asF32(try self.require(op.operands.items[1].value));
        const c = try self.asF32(try self.require(op.operands.items[2].value));
        const out = self.allocF32();
        try self.line("    fma.rn.f32         %f{d}, %f{d}, %f{d}, %f{d};", .{ out, a, b, c });
        try self.bind(result, .{ .f32 = out });
    }

    pub fn malformedControl(_: *Emitter) EmitError {
        return error.InvalidArtifact;
    }

    fn emitBody(self: *Emitter, body: *control.Body) EmitError!void {
        while (body.next()) |op| try self.emitOperation(op);
    }

    const IfState = struct {
        id: u32,
        has_results: bool,
        has_else: bool,
        result_registers: std.ArrayListUnmanaged(Value) = .empty,

        pub fn deinit(self: *IfState, allocator: Allocator) void {
            self.result_registers.deinit(allocator);
        }
    };

    pub fn beginIf(self: *Emitter, op: ScfDialect.IfOp, plan: *const control.If) EmitError!IfState {
        const cond = try self.asPred(try self.require(plan.condition));
        const id = self.freshLabel();
        try self.line("    @!%p{d} bra        LIF_ELSE_{d};", .{ cond, id });
        return .{
            .id = id,
            .has_results = op.getNumResults() != 0,
            .has_else = plan.otherwise != null,
        };
    }

    pub fn emitIfArm(self: *Emitter, state: *IfState, branch: control.IfBranch, arm: *control.Arm) EmitError!void {
        if (!state.has_results) {
            self.resetAddressBases();
            try self.emitBody(&arm.body);
            self.resetAddressBases();
        } else {
            try self.emitYieldingArm(arm, &state.result_registers);
        }
        if (branch == .then) {
            try self.line("    bra                LIF_DONE_{d};", .{state.id});
            try self.line("LIF_ELSE_{d}:", .{state.id});
        }
    }

    pub fn beginElse(_: *Emitter, _: *IfState) EmitError!void {}

    pub fn endIf(self: *Emitter, op: ScfDialect.IfOp, _: *const control.If, state: *IfState) EmitError!void {
        try self.line("LIF_DONE_{d}:", .{state.id});
        if (!state.has_results) return;
        self.resetAddressBases();
        for (0..op.getNumResults()) |index| {
            const result = op.op.getResult(index) orelse return error.InvalidArtifact;
            try self.bind(result, state.result_registers.items[index]);
        }
    }

    fn emitIf(self: *Emitter, op: ScfDialect.IfOp) EmitError!void {
        return control.lowerIf(self, op);
    }

    fn emitYieldingArm(
        self: *Emitter,
        arm: *control.Arm,
        result_registers: *std.ArrayListUnmanaged(Value),
    ) EmitError!void {
        self.resetAddressBases();
        try self.emitBody(&arm.body);
        for (arm.yielded, 0..) |yield_value, index| {
            if (result_registers.items.len > index) continue;
            const register = try self.allocLike(try self.require(yield_value));
            result_registers.append(self.allocator, register) catch return error.OutOfMemory;
        }
        return self.emitParallelMoves(result_registers.items, arm.yielded);
    }

    const WhileState = struct {
        id: u32,
        carries: std.ArrayListUnmanaged(Value) = .empty,
        exits: std.ArrayListUnmanaged(Value) = .empty,

        pub fn deinit(self: *WhileState, allocator: Allocator) void {
            self.exits.deinit(allocator);
            self.carries.deinit(allocator);
        }
    };

    pub fn beginWhile(self: *Emitter, _: ScfDialect.WhileOp, plan: *const control.While) EmitError!WhileState {
        var state = WhileState{ .id = self.freshLabel() };
        errdefer state.deinit(self.allocator);
        for (plan.inits, plan.before_arguments) |init_value, before_arg| {
            const initial = try self.require(init_value);
            const carry = try self.allocLike(initial);
            try self.emitMove(carry, initial);
            state.carries.append(self.allocator, carry) catch return error.OutOfMemory;
            try self.bind(before_arg, carry);
        }
        self.resetAddressBases();
        try self.line("LWHILE_HEAD_{d}:", .{state.id});
        return state;
    }

    pub fn emitWhileBefore(self: *Emitter, state: *WhileState, plan: *control.While) EmitError!void {
        try self.emitBody(&plan.before);
        for (plan.exits) |arg| {
            const register = try self.allocLike(try self.require(arg));
            state.exits.append(self.allocator, register) catch return error.OutOfMemory;
        }
        try self.emitParallelMoves(state.exits.items, plan.exits);
        const cond = try self.asPred(try self.require(plan.condition));
        try self.line("    @!%p{d} bra        LWHILE_DONE_{d};", .{ cond, state.id });
    }

    pub fn emitWhileAfter(self: *Emitter, state: *WhileState, plan: *control.While) EmitError!void {
        for (plan.after_arguments, state.exits.items) |after_arg, exit| {
            try self.bind(after_arg, exit);
        }
        try self.emitBody(&plan.after.body);
        try self.emitParallelMoves(state.carries.items, plan.after.yielded);
    }

    pub fn endWhile(self: *Emitter, op: ScfDialect.WhileOp, _: *const control.While, state: *WhileState) EmitError!void {
        try self.line("    bra                LWHILE_HEAD_{d};", .{state.id});
        try self.line("LWHILE_DONE_{d}:", .{state.id});
        self.resetAddressBases();
        for (op.op.results.items, state.exits.items) |*result, exit| {
            try self.bind(result, exit);
        }
    }

    fn emitWhile(self: *Emitter, op: ScfDialect.WhileOp) EmitError!void {
        return control.lowerWhile(self, op);
    }

    const ForState = struct {
        id: u32,
        integer: LoopInteger,
        iv: u32,
        step: u32,
        accumulators: []Value,

        pub fn deinit(self: *ForState, allocator: Allocator) void {
            allocator.free(self.accumulators);
        }
    };

    pub fn beginFor(self: *Emitter, op: ScfDialect.ForOp, plan: *const control.For) EmitError!ForState {
        const integer = try LoopInteger.fromType(op.getLowerBound().type);
        const lower = try self.require(op.getLowerBound());
        const upper = try integer.register(self, try self.require(op.getUpperBound()));
        const step = try integer.register(self, try self.require(op.getStep()));

        const induction = try self.allocLike(lower);
        const iv = try integer.register(self, induction);
        try self.emitMove(induction, lower);
        try self.bind(plan.induction, induction);

        const accumulators = try self.allocator.alloc(Value, plan.inits.len);
        errdefer self.allocator.free(accumulators);
        for (plan.inits, plan.carried, accumulators) |init_arg, block_arg, *acc| {
            const initial = try self.require(init_arg);
            acc.* = try self.allocLike(initial);
            try self.emitMove(acc.*, initial);
            try self.bind(block_arg, acc.*);
        }

        const pred = self.allocPred();
        const id = self.freshLabel();
        const registers = integer.registerFile();
        self.resetAddressBases();
        try self.line("LFOR_HEAD_{d}:", .{id});
        try self.line("    setp.ge.{s}        %p{d}, %{s}{d}, %{s}{d};", .{
            @tagName(integer), pred, registers, iv, registers, upper,
        });
        try self.line("    @%p{d} bra         LFOR_DONE_{d};", .{ pred, id });
        return .{
            .id = id,
            .integer = integer,
            .iv = iv,
            .step = step,
            .accumulators = accumulators,
        };
    }

    pub fn emitForBody(self: *Emitter, state: *ForState, body: *control.Arm) EmitError!void {
        try self.emitBody(&body.body);
        try self.emitParallelMoves(state.accumulators, body.yielded);
    }

    pub fn endFor(self: *Emitter, op: ScfDialect.ForOp, _: *const control.For, state: *ForState) EmitError!void {
        const registers = state.integer.registerFile();
        self.resetAddressBases();
        try self.line("    add.{s}            %{s}{d}, %{s}{d}, %{s}{d};", .{
            @tagName(state.integer), registers, state.iv, registers, state.iv, registers, state.step,
        });
        try self.line("    bra                LFOR_HEAD_{d};", .{state.id});
        try self.line("LFOR_DONE_{d}:", .{state.id});
        for (op.op.results.items, state.accumulators) |*result, acc| {
            try self.bind(result, acc);
        }
    }

    fn emitFor(self: *Emitter, op: ScfDialect.ForOp) EmitError!void {
        return control.lowerFor(self, op);
    }

    const TupleSink = struct {
        emitter: *Emitter,

        pub fn same(_: TupleSink, a: Value, b: Value) bool {
            return switch (a) {
                .pred => |reg| b == .pred and b.pred == reg,
                .u32, .s32 => |reg| (b == .u32 and b.u32 == reg) or (b == .s32 and b.s32 == reg),
                .u64 => |reg| b == .u64 and b.u64 == reg,
                .f32 => |reg| b == .f32 and b.f32 == reg,
                .f32x4 => |reg| b == .f32x4 and b.f32x4 == reg,
                .f64 => |reg| b == .f64 and b.f64 == reg,
                .ptr, .shared, .local_reg => false,
            };
        }

        pub fn saved(self: TupleSink, value: Value) EmitError!Value {
            const temporary = try self.emitter.allocLike(value);
            try self.emitter.emitMove(temporary, value);
            return temporary;
        }

        pub fn copy(self: TupleSink, to: Value, from: Value) EmitError!void {
            try self.emitter.emitMove(to, from);
        }
    };

    fn overlapsWithin(source: Value, destination: Value) bool {
        return switch (destination) {
            .f32x4 => |base| source == .f32 and source.f32 >= base and source.f32 < base + 4,
            else => false,
        };
    }

    fn emitParallelMoves(
        self: *Emitter,
        destinations: []const Value,
        sources: []const *ir.Value,
    ) EmitError!void {
        if (destinations.len != sources.len) return error.InvalidArtifact;
        const sink = TupleSink{ .emitter = self };
        const values = try self.allocator.alloc(Value, sources.len);
        defer self.allocator.free(values);
        for (sources, values) |source, *value| {
            value.* = try self.require(source);
            for (destinations) |destination| {
                if (overlapsWithin(value.*, destination)) {
                    value.* = try sink.saved(value.*);
                    break;
                }
            }
        }
        return copies.assign(Value, self.allocator, sink, destinations, values);
    }

    fn allocLike(self: *Emitter, value: Value) abi.Error!Value {
        return switch (value) {
            .pred => .{ .pred = self.allocPred() },
            .u32 => .{ .u32 = self.allocU32() },
            .s32 => .{ .s32 = self.allocU32() },
            .u64 => .{ .u64 = self.allocU64() },
            .f32 => .{ .f32 = self.allocF32() },
            .f32x4 => .{ .f32x4 = self.allocF32x4() },
            .f64 => .{ .f64 = self.allocF64() },
            .ptr, .shared, .local_reg => error.UnsupportedOperation,
        };
    }

    fn emitMove(self: *Emitter, dst: Value, src: Value) EmitError!void {
        switch (dst) {
            .pred => |reg| try self.line(
                "    mov.pred           %p{d}, %p{d};",
                .{ reg, try self.asPred(src) },
            ),
            .u32, .s32 => |reg| try self.line(
                "    mov.u32            %r{d}, %r{d};",
                .{ reg, try self.asU32(src) },
            ),
            .u64 => |reg| try self.line(
                "    mov.u64            %rd{d}, %rd{d};",
                .{ reg, try self.asU64(src) },
            ),
            .f32 => |reg| try self.line(
                "    mov.f32            %f{d}, %f{d};",
                .{ reg, try self.asF32(src) },
            ),
            .f32x4 => |reg| {
                if (src != .f32x4) return error.UnsupportedOperation;
                var lane: u32 = 0;
                while (lane < 4) : (lane += 1) {
                    try self.line(
                        "    mov.f32            %f{d}, %f{d};",
                        .{ reg + lane, src.f32x4 + lane },
                    );
                }
            },
            .f64 => |reg| try self.line(
                "    mov.f64            %fd{d}, %fd{d};",
                .{ reg, try self.asF64(src) },
            ),
            .ptr, .shared, .local_reg => return error.UnsupportedOperation,
        }
    }

    fn bind(self: *Emitter, value: *ir.Value, ptx_value: Value) abi.Error!void {
        self.values.put(self.allocator, value, ptx_value) catch return error.OutOfMemory;
    }

    fn require(self: *Emitter, value: *ir.Value) abi.Error!Value {
        return self.values.get(value) orelse error.InvalidArtifact;
    }

    fn asU32(_: *Emitter, value: Value) abi.Error!u32 {
        return switch (value) {
            .u32, .s32 => |reg| reg,
            else => error.InvalidArtifact,
        };
    }

    fn asF32(_: *Emitter, value: Value) abi.Error!u32 {
        return switch (value) {
            .f32 => |reg| reg,
            else => error.InvalidArtifact,
        };
    }

    fn asF64(_: *Emitter, value: Value) abi.Error!u32 {
        return switch (value) {
            .f64 => |reg| reg,
            else => error.InvalidArtifact,
        };
    }

    fn asU64(_: *Emitter, value: Value) abi.Error!u32 {
        return switch (value) {
            .u64 => |reg| reg,
            else => error.InvalidArtifact,
        };
    }

    fn asPred(_: *Emitter, value: Value) abi.Error!u32 {
        return switch (value) {
            .pred => |reg| reg,
            else => error.InvalidArtifact,
        };
    }

    fn allocU32(self: *Emitter) u32 {
        const reg = self.next_r;
        self.next_r += 1;
        return reg;
    }

    fn allocB16(self: *Emitter) u32 {
        const reg = self.next_h;
        self.next_h += 1;
        return reg;
    }

    fn allocF32(self: *Emitter) u32 {
        const reg = self.next_f;
        self.next_f += 1;
        return reg;
    }

    fn allocF32x4(self: *Emitter) u32 {
        const reg = self.next_f;
        self.next_f += 4;
        return reg;
    }

    fn allocF64(self: *Emitter) u32 {
        const reg = self.next_fd;
        self.next_fd += 1;
        return reg;
    }

    fn allocPtr(self: *Emitter) u32 {
        const reg = self.next_rd;
        self.next_rd += 1;
        return reg;
    }

    fn allocU64(self: *Emitter) u32 {
        const reg = self.next_rd;
        self.next_rd += 1;
        return reg;
    }

    fn allocPred(self: *Emitter) u32 {
        const reg = self.next_p;
        self.next_p += 1;
        return reg;
    }

    fn allocShared(self: *Emitter) u32 {
        const id = self.next_shared;
        self.next_shared += 1;
        return id;
    }

    fn emitF16BitsToF32(self: *Emitter, bits: u32) EmitError!u32 {
        const half = self.allocB16();
        const numeric = self.allocF32();
        const magnitude = self.allocU32();
        const sign = self.allocU32();
        const carried = self.allocU32();
        const carrier = self.allocF32();
        const out = self.allocF32();
        const nan = self.allocPred();
        try self.line("    cvt.u16.u32        %h{d}, %r{d};", .{ half, bits });
        try self.line("    cvt.f32.f16        %f{d}, %h{d};", .{ numeric, half });
        try self.line("    and.b32            %r{d}, %r{d}, 0x7fff;", .{ magnitude, bits });
        try self.line("    setp.gt.u32        %p{d}, %r{d}, 0x7c00;", .{ nan, magnitude });
        try self.line("    and.b32            %r{d}, %r{d}, 0x8000;", .{ sign, bits });
        try self.line("    shl.b32            %r{d}, %r{d}, 16;", .{ sign, sign });
        try self.line("    shl.b32            %r{d}, %r{d}, 13;", .{ carried, magnitude });
        try self.line("    or.b32             %r{d}, %r{d}, %r{d};", .{ carried, carried, sign });
        try self.line("    or.b32             %r{d}, %r{d}, 0x70000000;", .{ carried, carried });
        try self.line("    mov.b32            %f{d}, %r{d};", .{ carrier, carried });
        try self.line("    selp.f32           %f{d}, %f{d}, %f{d}, %p{d};", .{ out, carrier, numeric, nan });
        return out;
    }

    fn emitF16StorageBits(self: *Emitter, value: *ir.Value) EmitError!u32 {
        const input = try self.asF32(try self.require(value));
        const half = self.allocB16();
        const numeric = self.allocU32();
        const bits = self.allocU32();
        const magnitude = self.allocU32();
        const sign = self.allocU32();
        const payload = self.allocU32();
        const nan_bits = self.allocU32();
        const out = self.allocU32();
        const nan = self.allocPred();
        const empty = self.allocPred();
        try self.line("    cvt.rn.f16.f32     %h{d}, %f{d};", .{ half, input });
        try self.line("    cvt.u32.u16        %r{d}, %h{d};", .{ numeric, half });
        try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, input });
        try self.line("    and.b32            %r{d}, %r{d}, 0x7fffffff;", .{ magnitude, bits });
        try self.line("    setp.gt.u32        %p{d}, %r{d}, 0x7f800000;", .{ nan, magnitude });
        try self.line("    shr.u32            %r{d}, %r{d}, 16;", .{ sign, bits });
        try self.line("    and.b32            %r{d}, %r{d}, 0x8000;", .{ sign, sign });
        try self.line("    shr.u32            %r{d}, %r{d}, 13;", .{ payload, bits });
        try self.line("    and.b32            %r{d}, %r{d}, 0x3ff;", .{ payload, payload });
        try self.line("    setp.eq.u32        %p{d}, %r{d}, 0;", .{ empty, payload });
        try self.line("    selp.u32           %r{d}, 0x200, %r{d}, %p{d};", .{ payload, payload, empty });
        try self.line("    or.b32             %r{d}, %r{d}, %r{d};", .{ nan_bits, sign, payload });
        try self.line("    or.b32             %r{d}, %r{d}, 0x7c00;", .{ nan_bits, nan_bits });
        try self.line("    selp.u32           %r{d}, %r{d}, %r{d}, %p{d};", .{ out, nan_bits, numeric, nan });
        return out;
    }

    fn emitQuietCarrier(self: *Emitter, input: u32) EmitError!u32 {
        const bits = self.allocU32();
        const magnitude = self.allocU32();
        const canonical = self.allocF32();
        const out = self.allocF32();
        const nan = self.allocPred();
        try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, input });
        try self.line("    and.b32            %r{d}, %r{d}, 0x7fffffff;", .{ magnitude, bits });
        try self.line("    setp.gt.u32        %p{d}, %r{d}, 0x7f800000;", .{ nan, magnitude });
        try self.line("    mov.b32            %f{d}, 0x7fffffff;", .{canonical});
        try self.line("    selp.f32           %f{d}, %f{d}, %f{d}, %p{d};", .{ out, canonical, input, nan });
        return out;
    }

    fn emitBf16BitsToF32(self: *Emitter, bits: u32) EmitError!u32 {
        const widened = self.allocU32();
        const out = self.allocF32();
        try self.line("    shl.b32            %r{d}, %r{d}, 16;", .{ widened, bits });
        try self.line("    mov.b32            %f{d}, %r{d};", .{ out, widened });
        return out;
    }

    fn emitBf16StorageBits(self: *Emitter, value: *ir.Value) EmitError!u32 {
        const input = try self.require(value);
        if ((try scalarKind(value.type)) != .bf16) return self.emitF32ToBf16Bits(input);
        const bits = self.allocU32();
        const out = self.allocU32();
        try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, try self.asF32(input) });
        try self.line("    shr.u32            %r{d}, %r{d}, 16;", .{ out, bits });
        return out;
    }

    fn emitF32ToBf16Bits(self: *Emitter, value: Value) EmitError!u32 {
        const bits = self.allocU32();
        const magnitude = self.allocU32();
        const upper = self.allocU32();
        const parity = self.allocU32();
        const rounded = self.allocU32();
        const quiet = self.allocU32();
        const out = self.allocU32();
        const nan = self.allocPred();
        try self.line("    mov.b32            %r{d}, %f{d};", .{ bits, try self.asF32(value) });
        try self.line("    and.b32            %r{d}, %r{d}, 0x7fffffff;", .{ magnitude, bits });
        try self.line("    setp.gt.u32        %p{d}, %r{d}, 0x7f800000;", .{ nan, magnitude });
        try self.line("    shr.u32            %r{d}, %r{d}, 16;", .{ upper, bits });
        try self.line("    and.b32            %r{d}, %r{d}, 1;", .{ parity, upper });
        try self.line("    add.u32            %r{d}, %r{d}, 0x7fff;", .{ rounded, bits });
        try self.line("    add.u32            %r{d}, %r{d}, %r{d};", .{ rounded, rounded, parity });
        try self.line("    shr.u32            %r{d}, %r{d}, 16;", .{ rounded, rounded });
        try self.line("    or.b32             %r{d}, %r{d}, 0x40;", .{ quiet, upper });
        try self.line("    selp.b32           %r{d}, %r{d}, %r{d}, %p{d};", .{ out, quiet, rounded, nan });
        return out;
    }

    fn freshLabel(self: *Emitter) u32 {
        const label = self.next_label;
        self.next_label += 1;
        return label;
    }

    inline fn line(
        self: *Emitter,
        comptime fmt: []const u8,
        args: anytype,
    ) std.Io.Writer.Error!void {
        const names = @typeInfo(@TypeOf(args)).@"struct".field_names;
        const format = comptime LineFormat(names.len).parse(fmt);
        var operands: [names.len]LineOperand = undefined;
        inline for (names, format.specifiers, 0..) |name, specifier, index| {
            comptime checkLineOperand(@TypeOf(@field(args, name)), specifier, fmt);
            operands[index] = .of(@field(args, name));
        }
        return self.writeLine(&format.literals, &format.specifiers, &operands);
    }

    fn writeLine(
        self: *Emitter,
        literals: []const []const u8,
        specifiers: []const LineSpecifier,
        operands: []const LineOperand,
    ) std.Io.Writer.Error!void {
        std.debug.assert(literals.len == operands.len + 1);
        std.debug.assert(specifiers.len == operands.len);
        const writer = &self.body.writer;
        for (literals[0..operands.len], specifiers, operands) |literal, specifier, operand| {
            try writer.writeAll(literal);
            try operand.write(writer, specifier);
        }
        try writer.writeAll(literals[operands.len]);
    }
};

const LineSpecifier = enum {
    d,
    s,
    @"X:0>8",
    @"X:0>16",
};

fn LineFormat(comptime operand_count: usize) type {
    return struct {
        literals: [operand_count + 1][]const u8,
        specifiers: [operand_count]LineSpecifier,

        fn parse(comptime fmt: []const u8) @This() {
            @setEvalBranchQuota(20_000);
            var format: @This() = undefined;
            var literal: []const u8 = "";
            var count: usize = 0;
            var start: usize = 0;
            var index: usize = 0;
            while (index < fmt.len) : (index += 1) {
                if (fmt[index] != '{' and fmt[index] != '}') continue;
                literal = literal ++ fmt[start..index];
                if (index + 1 < fmt.len and fmt[index + 1] == fmt[index]) {
                    literal = literal ++ fmt[index .. index + 1];
                    index += 1;
                    start = index + 1;
                    continue;
                }
                if (fmt[index] == '}') @compileError("unmatched '}' in line format: " ++ fmt);
                const close = std.mem.indexOfScalarPos(u8, fmt, index, '}') orelse
                    @compileError("unclosed '{' in line format: " ++ fmt);
                const text = fmt[index + 1 .. close];
                const specifier = std.meta.stringToEnum(LineSpecifier, text) orelse
                    @compileError("unsupported line specifier in: " ++ fmt);
                if (count == operand_count)
                    @compileError("line format and operands disagree: " ++ fmt);
                format.literals[count] = literal;
                format.specifiers[count] = specifier;
                literal = "";
                count += 1;
                index = close;
                start = close + 1;
            }
            if (count != operand_count) @compileError("line format and operands disagree: " ++ fmt);
            format.literals[count] = literal ++ fmt[start..] ++ "\n";
            return format;
        }
    };
}

fn checkLineOperand(
    comptime T: type,
    comptime specifier: LineSpecifier,
    comptime fmt: []const u8,
) void {
    const fits = switch (@typeInfo(T)) {
        .pointer => specifier == .s,
        .comptime_int => specifier == .d,
        .int => |int| specifier == .d or (specifier != .s and int.signedness == .unsigned),
        else => false,
    };
    if (!fits) @compileError("line operand " ++ @typeName(T) ++ " does not fit {" ++
        @tagName(specifier) ++ "} in: " ++ fmt);
}

const LineOperand = union(enum) {
    unsigned: u64,
    signed: i64,
    text: []const u8,

    inline fn of(value: anytype) LineOperand {
        const T = @TypeOf(value);
        return switch (@typeInfo(T)) {
            .comptime_int => if (value < 0) .{ .signed = value } else .{ .unsigned = value },
            .int => |int| switch (int.signedness) {
                .unsigned => .{ .unsigned = value },
                .signed => .{ .signed = value },
            },
            .pointer => .{ .text = value },
            else => @compileError("unsupported line operand type " ++ @typeName(T)),
        };
    }

    fn write(
        self: LineOperand,
        writer: *std.Io.Writer,
        specifier: LineSpecifier,
    ) std.Io.Writer.Error!void {
        switch (specifier) {
            .s => try writer.writeAll(self.text),
            .d => switch (self) {
                .signed => |value| try writer.print("{d}", .{value}),
                .unsigned => |value| try writer.print("{d}", .{value}),
                .text => unreachable,
            },
            .@"X:0>8" => try writer.print("{X:0>8}", .{self.unsigned}),
            .@"X:0>16" => try writer.print("{X:0>16}", .{self.unsigned}),
        }
    }
};

const MemrefInfo = struct {
    size: ?u64,
    element: ScalarKind,
    addr_space: dialects.AddressSpace,
    alignment: ?u64,
};

fn writeHeader(writer: *std.Io.Writer, requires_sm80: bool, requires_sm89_fp8: bool) std.Io.Writer.Error!void {
    try writer.writeAll("// choir.index=u64; carrier_revision=1\n");
    if (requires_sm89_fp8) {
        try writer.writeAll(".version 8.7\n.target sm_89\n.address_size 64\n\n");
        return;
    }
    if (requires_sm80) {
        try writer.writeAll(".version 7.0\n.target sm_80\n.address_size 64\n\n");
        return;
    }
    try writer.writeAll(".version 6.2\n.target sm_52\n.address_size 64\n\n");
}

fn physicalKind(kind: ScalarKind) ScalarKind {
    return if (kind == .index) gpu_layout.indexKind(.ptx) else kind;
}

fn scalarKind(typ: ir.Type) abi.Error!ScalarKind {
    return physicalKind(scalar_kinds.kindFromType(typ) orelse return error.UnsupportedOperation);
}

fn isVec4F32Type(typ: ir.Type) bool {
    const name = typ.getDialectTypeName() orelse return false;
    return std.mem.eql(u8, name, arith_names.vec4xf32);
}

fn computeKind(typ: ir.Type) abi.Error!ScalarKind {
    const kind = try scalarKind(typ);
    return switch (kind) {
        .i8, .i16 => .i32,
        .u8, .u16 => .u32,
        .f16, .bf16 => .f32,
        else => kind,
    };
}

fn memrefInfo(typ: ir.Type) ?MemrefInfo {
    const name = typ.getDialectTypeName() orelse return null;
    if (!std.mem.eql(u8, name, MemrefDialect.name)) return null;
    const params = MemrefDialect.parseMemrefParams(typ.getDialectParamKey() orelse return null) orelse return null;
    const element = scalar_kinds.kindFromTypeName(
        params.element_type_name,
    ) orelse return null;
    return .{
        .size = params.size,
        .element = physicalKind(element),
        .addr_space = params.addr_space,
        .alignment = params.alignment,
    };
}

fn dynamicSharedByteOffset(op: *ir.Operation) abi.Error!u32 {
    const attr = op.getAttrAs(
        ir.Attribute.IntegerAttr,
        gpu.attr_names.dynamic_shared_byte_offset,
    ) orelse return 0;
    const value = attr.getValue();
    if (value < 0) return error.InvalidArtifact;
    return std.math.cast(u32, value) orelse return error.InvalidArtifact;
}

fn isKernelParameterAddressSpace(addr_space: dialects.AddressSpace) bool {
    return switch (addr_space) {
        .host, .device, .constant, .unified => true,
        .shared, .local => false,
    };
}

fn elementByteSize(kind: ScalarKind) u32 {
    return gpu_layout.scalarByteSize(.ptx, kind);
}

fn dimName(dim: gpu.Dimension) []const u8 {
    return switch (dim) {
        .x => "x",
        .y => "y",
        .z => "z",
    };
}

fn ptxPredicate(pred: CmpPredicate) []const u8 {
    return switch (pred) {
        .eq => "eq",
        .ne => "ne",
        .lt, .slt, .ult => "lt",
        .le, .sle, .ule => "le",
        .gt, .sgt, .ugt => "gt",
        .ge, .sge, .uge => "ge",
    };
}

fn ptxFloatPredicate(pred: CmpPredicate) []const u8 {
    return switch (pred) {
        .ne => "neu",
        else => ptxPredicate(pred),
    };
}

fn ptxShuffleMode(mode: gpu.ShuffleMode) []const u8 {
    return switch (mode) {
        .sync => "idx",
        .down => "down",
        .up => "up",
        .xor => "bfly",
    };
}

fn floatBinaryMnemonic(comptime instruction: []const u8, comptime kind: []const u8) []const u8 {
    const rounding = if (isMinMax(instruction)) "" else ".rn";
    const mnemonic = instruction ++ rounding ++ "." ++ kind;
    const column = "                   ";
    return mnemonic ++ column[mnemonic.len..];
}

fn isMinMax(comptime instruction: []const u8) bool {
    return std.mem.eql(u8, instruction, "min") or std.mem.eql(u8, instruction, "max");
}

const exp_inverse_ln2: f64 = 0x1.715476p0;
const exp_round_shift: f64 = 0x1.8p23;
const ln2_high: f64 = 0x1.62e430p-1;
const ln2_low: f64 = -0x1.05c610p-29;
const exp_coefficients = [_]f32{ 0x1.6ad158p-10, 0x1.123f30p-7, 0x1.55584ep-5, 0x1.55548ap-3, 0x1.fffffcp-2, 1.0, 1.0 };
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

const f32Bits = dialects.arith.scalar.float32Bits;

fn f64Bits(value: f64) u64 {
    return @bitCast(value);
}
