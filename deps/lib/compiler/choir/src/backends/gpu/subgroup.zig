const std = @import("std");
const abi = @import("gpu_abi");
const choir = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
};
const gpu = @import("dialects").gpu;

const ir = choir.ir;
const WarpOpKind = gpu.WarpOpKind;

pub const warp_width: u32 = 32;

pub const warp_reduce_deltas = [_]u32{ 16, 8, 4, 2, 1 };

pub const warp_scan_offsets = [_]u32{ 1, 2, 4, 8, 16 };

pub const FloatFormat = enum { f16, bf16, f32, f64 };

pub fn floatIdentityBits(op: WarpOpKind, format: FloatFormat) ?u64 {
    const sign: u64, const inf: u64 = switch (format) {
        .f16 => .{ 0x8000, 0x7C00 },
        .bf16 => .{ 0x8000, 0x7F80 },
        .f32 => .{ 0x8000_0000, 0x7F80_0000 },
        .f64 => .{ 0x8000_0000_0000_0000, 0x7FF0_0000_0000_0000 },
    };
    return switch (op) {
        .add => sign,
        .min => inf,
        .max => sign | inf,
        .and_, .or_, .xor => null,
    };
}

pub fn magnitudeBits(format: FloatFormat) u64 {
    return floatIdentityBits(.add, format).? - 1;
}

pub fn requirementsForModule(module: *ir.Operation) abi.SubgroupRequirements {
    var requirements: abi.SubgroupRequirements = .{};
    appendRequirements(&requirements, module);
    return requirements;
}

pub fn requirementsForOperation(op: *ir.Operation) abi.SubgroupRequirements {
    const GpuDialect = gpu.GpuDialect;
    if (isName(op.name.name, GpuDialect.LaneIdOp.operation_name)) return .{ .supported = true };
    if (isName(op.name.name, GpuDialect.WarpIdOp.operation_name)) return .{ .supported = true };
    if (isName(op.name.name, GpuDialect.ActiveMaskOp.operation_name)) return .{ .supported = true, .ballot = true };
    if (isName(op.name.name, GpuDialect.SyncWarpOp.operation_name)) return .{ .supported = true };
    if (isName(op.name.name, GpuDialect.ShflSyncOp.operation_name)) return .{ .supported = true, .shuffle = true };
    if (isName(op.name.name, GpuDialect.AllSyncOp.operation_name)) return .{ .supported = true, .vote = true };
    if (isName(op.name.name, GpuDialect.AnySyncOp.operation_name)) return .{ .supported = true, .vote = true };
    if (isName(op.name.name, GpuDialect.BallotSyncOp.operation_name)) return .{ .supported = true, .ballot = true };
    if (isName(op.name.name, GpuDialect.MatchAnyOp.operation_name)) return .{ .supported = true, .ballot = true, .vote = true };
    if (isName(op.name.name, GpuDialect.MatchAllOp.operation_name)) return .{ .supported = true, .ballot = true, .vote = true };
    if (isName(op.name.name, GpuDialect.WarpReduceOp.operation_name)) {
        return warpRequirements((GpuDialect.WarpReduceOp{ .op = op }).getValue().type, false);
    }
    if (isName(op.name.name, GpuDialect.WarpScanOp.operation_name)) {
        return warpRequirements((GpuDialect.WarpScanOp{ .op = op }).getValue().type, true);
    }
    if (isName(op.name.name, GpuDialect.BarrierOp.operation_name)) {
        return requirementsForScope((GpuDialect.BarrierOp{ .op = op }).getScope());
    }
    if (isName(op.name.name, GpuDialect.FenceOp.operation_name)) {
        return requirementsForScope((GpuDialect.FenceOp{ .op = op }).getScope());
    }
    return .{};
}

fn warpRequirements(operand: ir.Type, scan: bool) abi.SubgroupRequirements {
    const width: abi.SubgroupRequirements = .{
        .supported = true,
        .size_min = warp_width,
        .size_max = warp_width,
    };
    if (isFloatType(operand)) return width.merge(.{ .shuffle = true });
    return width.merge(.{ .arithmetic = true, .scan = scan });
}

fn isFloatType(ty: ir.Type) bool {
    const name = ty.getDialectTypeName() orelse return false;
    const kind = choir.dialects.arith.scalarKindFromTypeName(name) orelse return false;
    return switch (kind) {
        .f16, .bf16, .f32, .f64 => true,
        else => false,
    };
}

fn appendRequirements(requirements: *abi.SubgroupRequirements, op: *ir.Operation) void {
    mergeRequirement(requirements, requirementsForOperation(op));
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |current_op| {
                appendRequirements(requirements, current_op);
                current = current_op.next_op;
            }
        }
    }
}

fn requirementsForScope(scope: ?gpu.Scope) abi.SubgroupRequirements {
    if (scope) |value| {
        if (value == .warp) return .{ .supported = true };
    }
    return .{};
}

fn mergeRequirement(requirements: *abi.SubgroupRequirements, required: abi.SubgroupRequirements) void {
    requirements.* = requirements.*.merge(required);
}

fn isName(actual: []const u8, expected: []const u8) bool {
    return std.mem.eql(u8, actual, expected);
}

fn warpRequirementsFor(comptime source: []const u8) !abi.SubgroupRequirements {
    const fixture = @import("fixture/root.zig");
    const registration = @import("registration.zig");
    var ctx = try ir.Context.init(std.testing.allocator, ir.Context.Limits.testing);
    defer ctx.deinit(std.testing.allocator);
    try registration.prepareCompilationDialects(&ctx);
    const module = try fixture.parse(&ctx, source);
    defer module.erase();
    return requirementsForModule(module);
}
