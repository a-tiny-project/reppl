const std = @import("std");
const choir = @import("choir");
const dialect = @import("dialect.zig");
const semantics = @import("semantics.zig");
const ir = choir.ir;
const host = ir.interfaces.host;

pub const Policy = enum { source, prepared };
pub const Refusal = struct { reason: anyerror };

pub const Exhaustion = struct { limit: usize, used: usize, request: usize };
pub const Scratch = struct { bytes: []u8, exhaustion: ?Exhaustion = null };
pub const base_workspace_bytes: usize = 256;
pub const host_byte_workspace_multiplier: usize = 512;

pub fn scratchDemand(op: *ir.Operation) !usize {
    var bytes: usize = base_workspace_bytes;
    for (op.getResultTypes()) |typ| try typeDemand(&bytes, typ);
    for (op.getOperandValues()) |operand| try typeDemand(&bytes, operand.type);
    if (op.getAttrAs(ir.Attribute.TypeListAttr, "input_types")) |inputs| {
        for (inputs.getValues()) |typ| try typeDemand(&bytes, typ);
    }
    for (op.regions.items) |*region| {
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            for (block.arguments.items) |argument| try typeDemand(&bytes, argument.type);
        }
    }
    try hostDemand(&bytes, op);
    if (op.interface(ir.interfaces.CallOpInterface)) |call| {
        if (call.call(.getCalleeSymbol, .{})) |name| {
            if (ir.SymbolTable.lookupNearestSymbolFrom(op, name)) |callee| {
                try hostDemand(&bytes, callee);
            }
        }
    }
    return bytes;
}

fn typeDemand(bytes: *usize, typ: ir.Type) !void {
    const key = typ.getDialectParamKey() orelse return;
    try addDemand(bytes, key.len, @sizeOf(i64) + @sizeOf(usize));
}

fn hostDemand(bytes: *usize, op: *ir.Operation) !void {
    if (op.getAttrAs(ir.Attribute.StringAttr, host.attribute_name)) |attribute| {
        try addDemand(bytes, @min(attribute.getValue().len, host.Limits.standard.bytes), host_byte_workspace_multiplier);
    }
}

fn addDemand(bytes: *usize, count: usize, width: usize) !void {
    const amount = std.math.mul(usize, count, width) catch return error.AdmissionScratchOverflow;
    bytes.* = std.math.add(usize, bytes.*, amount) catch return error.AdmissionScratchOverflow;
}

pub fn admitOp(
    scratch: *Scratch,
    root: *ir.Operation,
    op: *ir.Operation,
    policy: Policy,
) !?Refusal {
    const demand = try scratchDemand(op);
    scratch.exhaustion = null;
    if (demand > scratch.bytes.len) {
        scratch.exhaustion = .{ .limit = scratch.bytes.len, .used = 0, .request = demand };
        return error.AdmissionScratchExhausted;
    }
    var memory = std.heap.FixedBufferAllocator.init(scratch.bytes);
    checkOp(memory.allocator(), root, op, policy, false) catch |err| {
        if (err == error.OutOfMemory) {
            scratch.exhaustion = .{ .limit = scratch.bytes.len, .used = memory.end_index, .request = demand };
            return error.AdmissionScratchExhausted;
        }
        return .{ .reason = err };
    };
    return null;
}

pub fn verify(allocator: std.mem.Allocator, root: *ir.Operation, policy: Policy) !void {
    try checkTree(allocator, root, policy, false);
}

pub fn verifyTypes(allocator: std.mem.Allocator, root: *ir.Operation) !void {
    try checkTree(allocator, root, .prepared, true);
}

fn checkTree(allocator: std.mem.Allocator, root: *ir.Operation, policy: Policy, types_only: bool) !void {
    var checker = Checker{
        .allocator = allocator,
        .root = root,
        .policy = policy,
        .types_only = types_only,
    };
    var cursor: ?*ir.Operation = root;
    while (cursor) |op| : (cursor = try nextOperation(root, op)) {
        _ = try checker.measure(op);
    }
    const bytes = try allocator.alloc(u8, checker.demand);
    defer allocator.free(bytes);
    checker.scratch = .{ .bytes = bytes };
    cursor = root;
    while (cursor) |op| : (cursor = try nextOperation(root, op)) {
        _ = try checker.visit(op);
    }
}

const Checker = struct {
    root: *ir.Operation,
    allocator: std.mem.Allocator,
    policy: Policy,
    types_only: bool,
    demand: usize = 0,
    scratch: Scratch = .{ .bytes = &.{} },

    fn measure(self: *Checker, op: *ir.Operation) !ir.WalkResult {
        self.demand = @max(self.demand, try scratchDemand(op));
        return .advance;
    }

    fn visit(self: *Checker, op: *ir.Operation) !ir.WalkResult {
        if (self.types_only) {
            var memory = std.heap.FixedBufferAllocator.init(self.scratch.bytes);
            try checkOp(memory.allocator(), self.root, op, self.policy, true);
        } else if (try admitOp(&self.scratch, self.root, op, self.policy)) |refusal| {
            if (refusal.reason == error.MultipleFunctionBlocks) {
                const function = choir.dialects.FuncDialect.FuncOp{ .op = op };
                const message = try std.fmt.allocPrint(
                    self.allocator,
                    "Accy requires one block in function @{s}, found {d}",
                    .{ function.getName() orelse "<unknown>", function.getBody().blocks.size },
                );
                defer self.allocator.free(message);
                var diagnostic = op.emitError(message);
                defer diagnostic.deinit();
                _ = try diagnostic.emit();
            }
            return refusal.reason;
        }
        return .advance;
    }
};

fn nextOperation(root: *ir.Operation, current: *ir.Operation) !?*ir.Operation {
    if (firstInRegions(current, 0)) |child| return child;
    var op = current;
    while (op != root) {
        if (op.next_op) |next| return next;
        const block = op.getBlock() orelse return error.InvalidRegionParent;
        var next_block = block.next;
        while (next_block) |candidate| : (next_block = candidate.next) {
            var operations = candidate.getOperations();
            if (operations.next()) |next| return next;
        }
        const region = block.getParentRegion() orelse return error.InvalidRegionParent;
        const parent = region.getParentOperation() orelse return error.InvalidRegionParent;
        const begin = @intFromPtr(parent.regions.items.ptr);
        const address = @intFromPtr(region);
        if (address < begin) return error.InvalidRegionParent;
        const offset = address - begin;
        if (offset % @sizeOf(ir.Region) != 0) return error.InvalidRegionParent;
        const index = offset / @sizeOf(ir.Region);
        if (index >= parent.regions.items.len) return error.InvalidRegionParent;
        if (firstInRegions(parent, index + 1)) |next| return next;
        op = parent;
    }
    return null;
}

fn firstInRegions(op: *ir.Operation, start: usize) ?*ir.Operation {
    for (op.regions.items[start..]) |*region| {
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            var operations = block.getOperations();
            if (operations.next()) |first| return first;
        }
    }
    return null;
}

fn tensor(allocator: std.mem.Allocator, typ: ir.Type) !usize {
    const decoded = try dialect.decodeTensorType(allocator, typ);
    defer allocator.free(decoded.dims);
    _ = try semantics.storageBytes(decoded);
    return decoded.dims.len;
}

fn checkType(allocator: std.mem.Allocator, typ: ir.Type, types_only: bool) !void {
    if (types_only and !std.mem.eql(u8, typ.getDialectTypeName() orelse return, dialect.tensor_type_name)) return;
    _ = try tensor(allocator, typ);
}

fn checkOp(
    allocator: std.mem.Allocator,
    root: *ir.Operation,
    op: *ir.Operation,
    policy: Policy,
    types_only: bool,
) !void {
    if (!types_only) {
        _ = op.name.resolveRegisteredInfo(op.context) orelse return error.UnregisteredOperation;
        const namespace = op.name.getDialectNamespace();
        if (policy == .source and !std.mem.eql(u8, namespace, "builtin") and
            !std.mem.eql(u8, namespace, "func") and !std.mem.eql(u8, namespace, "accy"))
            return error.UnsupportedDialect;
    }
    for (op.getResultTypes()) |typ| try checkType(allocator, typ, types_only or policy == .prepared);
    for (op.getOperandValues()) |operand| try checkType(allocator, operand.type, types_only or policy == .prepared);
    if (std.mem.eql(u8, op.name.name, choir.dialects.FuncDialect.FuncOp.operation_name)) {
        const function = choir.dialects.FuncDialect.FuncOp{ .op = op };
        const parameters = function.getInputTypes() orelse return error.InvalidFunctionSignature;
        const count = op.getAttrAs(ir.Attribute.IntegerAttr, "input_count") orelse return error.InvalidFunctionSignature;
        if (count.getValue() < 0 or @as(u64, @intCast(count.getValue())) != parameters.len) return error.InvalidFunctionSignature;
        if (function.hasBody()) {
            const region = op.getRegion(0) orelse return error.InvalidFunctionSignature;
            const entry = region.getEntryBlock() orelse return error.InvalidFunctionSignature;
            if (policy == .source and !region.hasOneBlock()) return error.MultipleFunctionBlocks;
            if (entry.arguments.items.len != parameters.len) return error.InvalidFunctionSignature;
            for (entry.arguments.items, parameters) |argument, expected| {
                if (!argument.type.eql(expected)) return error.InvalidFunctionSignature;
            }
        }
        for (parameters) |typ| try checkType(allocator, typ, types_only or policy == .prepared);
        if (try host.decode(allocator, op, .standard)) |value| {
            var decoded = value;
            defer decoded.deinit();
            if (function.hasBody()) return error.HostContractOnDefinedFunction;
            if (decoded.value.arguments.len != parameters.len or decoded.value.results.len != op.getNumResults()) {
                return error.HostContractArityMismatch;
            }
            const ranks = try allocator.alloc(usize, parameters.len);
            defer allocator.free(ranks);
            for (parameters, ranks) |typ, *rank| rank.* = try tensor(allocator, typ);
            try decoded.value.validate(ranks, .standard);
        }
    }
    for (op.regions.items) |*region| {
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            for (block.arguments.items) |argument| try checkType(allocator, argument.type, types_only or policy == .prepared);
        }
    }
    if (types_only or policy == .prepared) return;
    try checkSource(allocator, root, op);
}

fn checkSource(allocator: std.mem.Allocator, root: *ir.Operation, op: *ir.Operation) !void {
    if (std.mem.eql(u8, op.name.name, dialect.AccyDialect.ScratchOp.operation_name)) return error.ScratchAtIngress;
    if (std.mem.eql(u8, op.name.name, dialect.AccyDialect.KernelCallOp.operation_name)) {
        const effect = op.getAttrAs(ir.Attribute.BoolAttr, "has_side_effects") orelse return error.InvalidKernelCallContract;
        if (effect.getValue()) return error.KernelCallMutationAtIngress;
        const access = op.getAttrAs(ir.Attribute.DialectAttr, "operand_effects") orelse return error.InvalidKernelCallContract;
        if (access.payload.len != op.getNumOperands()) return error.InvalidKernelCallContract;
        for (access.payload) |byte| {
            const mode = semantics.KernelOperandEffect.fromByte(byte) orelse return error.InvalidKernelCallContract;
            if (mode != .none and mode != .read) return error.KernelCallMutationAtIngress;
        }
        const aliases = op.getAttrAs(ir.Attribute.DialectAttr, "result_aliases") orelse return error.InvalidKernelCallContract;
        if (aliases.payload.len / 8 != op.getNumResults() or aliases.payload.len % 8 != 0) return error.InvalidKernelCallContract;
        var index: usize = 0;
        while (index < aliases.payload.len) : (index += 8) {
            if (std.mem.readInt(i64, aliases.payload[index..][0..8], @import("builtin").target.cpu.arch.endian()) != -1) {
                return error.KernelCallMutationAtIngress;
            }
        }
    }
    if (op.interface(ir.interfaces.CallOpInterface)) |call| {
        const name = call.call(.getCalleeSymbol, .{}) orelse return error.HostCallSummaryMissing;
        const callee = ir.SymbolTable.lookupNearestSymbolFrom(op, name) orelse return error.HostCallSummaryMissing;
        const function = callee.getInterface(ir.interfaces.FunctionOpInterface) orelse return error.HostCallSummaryMissing;
        if (!function.hasBody(callee)) {
            var declaration = try host.callDeclaration(allocator, op, callee, .standard) orelse return error.HostCallSummaryMissing;
            defer declaration.deinit(allocator);
            var ancestor: ?*ir.Operation = op;
            var inactive = false;
            while (ancestor) |parent| : (ancestor = parent.getParentOp()) {
                if (std.mem.eql(u8, parent.name.name, dialect.AccyDialect.IterateOp.operation_name)) {
                    if (parent.getAttrAs(ir.Attribute.IntegerAttr, "max_iters")) |bound| {
                        inactive = inactive or bound.getValue() == 0;
                    }
                }
                if (parent == root) {
                    if (inactive) return;
                    return error.HostCallNotSchedulable;
                }
            }
            return error.InvalidAdmissionRoot;
        }
    }
}

fn admitError(allocator: std.mem.Allocator, op: *ir.Operation) !void {
    const bytes = try allocator.alloc(u8, try scratchDemand(op));
    defer allocator.free(bytes);
    var scratch = Scratch{ .bytes = bytes };
    if (try admitOp(&scratch, op, op, .source)) |refusal| return refusal.reason;
}
