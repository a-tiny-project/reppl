const std = @import("std");
const common = @import("common.zig");
const generated = @import("builder.zig");
const schedule = @import("schedule.zig");
const control = @import("../../root.zig").control;
const product = @import("../model/root.zig");
const kernel = common.kernel_root;
const Copy = @import("accy_choir").record.dispatch.Copy;

pub fn storageBound(limits: common.ir.Context.Limits) !u64 {
    const work = @import("choir").passes.pass.work;
    const parameters = kernel.Builder.Limits.borrowed_standard.parameters;
    var bytes = try generated.storageBound(limits);
    bytes = try work.add(bytes, @import("name.zig").maximum_storage_bytes);
    bytes = try work.add(bytes, try work.multiply(parameters, @sizeOf(kernel.Param) +
        @sizeOf(control.Argument) + @sizeOf(control.BufferOffset) +
        @sizeOf(control.Store) + @sizeOf(control.Input)));
    return work.add(bytes, 5 * @alignOf(kernel.Param));
}

pub fn lower(
    allocator: std.mem.Allocator,
    context: *common.ir.Context,
    work: common.schedule_planning.ScheduleWorkItem,
    start: usize,
    count: usize,
) !product.BuildingKernel {
    if (count == 0) return error.InvalidControlStore;
    const copies = work.copies[start..][0..count];
    const arguments = try std.math.mul(usize, count, 4);
    if (arguments > kernel.Builder.Limits.borrowed_standard.parameters) {
        return error.ParameterCapacityExceeded;
    }
    const params = try allocator.alloc(kernel.Param, arguments);
    defer allocator.free(params);
    for (copies, 0..) |copy, index| {
        if (copy.elements > std.math.maxInt(i32)) return error.UnsupportedOperation;
        params[index] = kernel.dynamicBuffer(copy.dtype);
        params[count + index] = kernel.dynamicBuffer(copy.dtype);
    }
    @memset(params[2 * count ..], kernel.scalar(.u32));
    const name = try std.fmt.allocPrint(
        allocator,
        "accy_control_store_{d}_{d}",
        .{ work.id, start },
    );
    var name_owned = true;
    errdefer if (name_owned) allocator.free(name);
    var result = try generated.withLaunch(
        allocator,
        context,
        work.id,
        name,
        params,
        schedule.flat(),
        .{ .copies = copies, .elements = work.element_count },
        emit,
    );
    name_owned = false;
    errdefer result.deinit(allocator);
    try installBindings(allocator, &result, params, copies);
    return result;
}

fn installBindings(
    allocator: std.mem.Allocator,
    result: *product.BuildingKernel,
    params: []const kernel.Param,
    copies: []const Copy,
) !void {
    const count = copies.len;
    const arguments = params.len;
    result.control_arguments = try allocator.alloc(control.Argument, arguments);
    result.control_offsets = try allocator.alloc(control.BufferOffset, 2 * count);
    for (params, 0..) |param, index| {
        const bank = if (index < 2 * count) index else index - 2 * count;
        result.control_arguments[index] = .{
            .argument_index = @intCast(index),
            .bank = if (index < 2 * count)
                .{ .buffer = @intCast(bank) }
            else
                .{ .scalar = @intCast(bank) },
            .dtype = switch (param) {
                .buffer => |buffer| buffer.dtype,
                .scalar => |dtype| dtype,
            },
        };
    }
    for (result.control_offsets, 0..) |*offset, index| offset.* = .{
        .buffer_bank = @intCast(index),
        .scalar_bank = @intCast(index),
        .element_bytes = @intCast(copies[index % count].dtype.sizeOf()),
    };
    result.control_stores = try allocator.alloc(control.Store, count);
    for (result.control_stores, copies, 0..) |*store, copy, index| store.* = .{
        .source_store = copy.store,
        .buffer_bank = @intCast(index),
        .final_scalar_banks = &.{},
        .mode = .materialized,
    };
    result.control_inputs = try allocator.alloc(control.Input, count);
    for (result.control_inputs, copies, 0..) |*input, copy, index| input.* = .{
        .bank = @intCast(count + index),
        .value = std.math.cast(u32, copy.input_slot) orelse return error.ControlIdOverflow,
    };
}

fn emit(logical: anytype, payload: anytype) !void {
    const domain = try logical.index1D("copy", payload.elements);
    const builder: *kernel.Builder = @ptrCast(@alignCast(logical.token));
    const count = payload.copies.len;
    for (payload.copies, 0..) |copy, index| {
        const bound = try builder.constantIndex(@intCast(copy.elements));
        const active = try builder.compare(.lt, domain.index, bound);
        const branch = try builder.if_(active, &.{});
        var scope = try builder.enterBlock(branch.thenBlock());
        defer scope.leave();
        const size = try builder.constantInt(.u32, @intCast(copy.dtype.sizeOf()));
        const out_offset = try builder.castIndex(
            try builder.div(builder.argument(2 * count + index), size),
        );
        const in_offset = try builder.castIndex(
            try builder.div(builder.argument(3 * count + index), size),
        );
        const value = try builder.load(
            builder.argument(count + index),
            try builder.add(domain.index, in_offset),
        );
        try builder.store(
            value,
            builder.argument(index),
            try builder.add(domain.index, out_offset),
        );
        try builder.yield_(&.{});
        scope.leave();
        if (branch.elseBlock()) |block| {
            var empty = try builder.enterBlock(block);
            defer empty.leave();
            try builder.yield_(&.{});
        }
    }
}
