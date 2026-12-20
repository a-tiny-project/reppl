const std = @import("std");
const choir = @import("choir");
const control = @import("../../root.zig").control;
const product = @import("../model/root.zig");
const core = @import("accy_kernel_model").core;
const ir = choir.ir;

pub fn storageBound(limits: ir.Context.Limits, kernel_count: u64) !u64 {
    if (kernel_count == 0) return 0;
    const work = choir.passes.pass.work;
    const capacity = ir.Context.Capacity.derive(limits) catch return error.WorkOverflow;
    const smallest = @min(@sizeOf(ir.Value), @sizeOf(ir.Block), @sizeOf(ir.Operation));
    const records = capacity.storage_bytes / smallest;
    const parameters = core.RawBuilder.Limits.borrowed_standard.parameters;
    var bytes = try @import("builder.zig").storageBound(limits);
    bytes = try work.add(bytes, try work.hashMapGrowth(*ir.Value, core.Value, parameters));
    bytes = try work.add(bytes, try work.multiply(parameters, 2 * @sizeOf(core.Param) +
        2 * @sizeOf(control.Argument) + @sizeOf(control.BufferOffset) +
        @sizeOf(control.Store) + @sizeOf(Destination) + @sizeOf(u32) + @alignOf(u32)));
    const alignment = @alignOf(core.Param) + @alignOf(control.Argument) +
        @alignOf(control.BufferOffset) + @alignOf(control.Store) + @alignOf(Destination);
    bytes = try work.multiply(kernel_count, try work.add(bytes, alignment));
    bytes = try work.add(bytes, try mappingStorage(*ir.Value, records, kernel_count));
    bytes = try work.add(bytes, try mappingStorage(*ir.Block, records, kernel_count));
    return work.add(bytes, try mappingStorage(*ir.Operation, records, kernel_count));
}

fn mappingStorage(comptime Pointer: type, records: u64, partitions: u64) !u64 {
    const work = choir.passes.pass.work;
    if (partitions == 0) return 0;
    const entries = try work.add(records, try work.multiply(4, partitions));
    return work.multiply(2, try work.hashMapGrowth(Pointer, Pointer, entries));
}

const Layout = struct {
    original_count: usize,
    original_buffers: usize,
    scalar_count: usize,
    store_count: usize,
    buffer_count: usize,
    offset_count: usize,
    base_count: usize,
    count: usize,
    argument_count: u32,

    fn init(
        original: []const core.Param,
        output_slot: usize,
        row_stores: []const control.source.RowStore,
        moving: ?[]const bool,
    ) !Layout {
        var buffer_count: usize = 0;
        var offset_count: usize = 0;
        var scalar_count: usize = 0;
        for (original) |param| switch (param) {
            .buffer => |buffer| {
                if (buffer.size != null) return error.StaticControlBuffer;
                offset_count += @intFromBool(bankMoves(moving, buffer_count));
                buffer_count += 1;
            },
            .scalar => scalar_count += 1,
        };
        var store_count: usize = 0;
        var guard_count: usize = 0;
        for (row_stores) |store| {
            if (!store.fusesWith(output_slot)) continue;
            store_count = try std.math.add(usize, store_count, 1);
            guard_count = try std.math.add(usize, guard_count, store.final_frames.len);
        }
        const original_buffers = buffer_count;
        buffer_count = try std.math.add(usize, buffer_count, store_count);
        offset_count = try std.math.add(usize, offset_count, store_count);
        const base_count = try std.math.add(usize, original.len, store_count);
        const count = try std.math.add(
            usize,
            base_count,
            try std.math.add(usize, offset_count, guard_count),
        );
        if (count > core.RawBuilder.Limits.borrowed_standard.parameters) {
            return error.ParameterCapacityExceeded;
        }
        return .{
            .original_count = original.len,
            .original_buffers = original_buffers,
            .scalar_count = scalar_count,
            .store_count = store_count,
            .buffer_count = buffer_count,
            .offset_count = offset_count,
            .base_count = base_count,
            .count = count,
            .argument_count = try narrow(count),
        };
    }
};

fn bankMoves(moving: ?[]const bool, bank: usize) bool {
    const banks = moving orelse return true;
    return bank >= banks.len or banks[bank];
}

const Build = struct {
    allocator: std.mem.Allocator,
    moving: ?[]const bool,
    old: *core.Kernel,
    builder: *core.RawBuilder,
    mapping: *ir.Mapping,
    byte_offsets: *std.AutoHashMap(*ir.Value, core.Value),
    layout: Layout,
    arguments: []control.Argument,
    offsets: []control.BufferOffset,
    stores: []control.Store,
    destinations: []Destination,
    initialized_stores: *usize,

    fn installArguments(self: *Build, params: []const core.Param) !void {
        var buffer_bank: u32 = 0;
        var scalar_bank: u32 = 0;
        var offset_index: usize = 0;
        for (params[0..self.layout.base_count], 0..) |param, index| {
            const argument = self.builder.argument(index);
            if (index < self.layout.original_count) {
                try self.mapping.mapValue(self.old.func().getArgument(index), argument.ptr);
            }
            self.arguments[index] = .{
                .argument_index = try narrow(index),
                .bank = switch (param) {
                    .buffer => .{ .buffer = buffer_bank },
                    .scalar => .{ .scalar = scalar_bank },
                },
                .dtype = switch (param) {
                    .buffer => |buffer| buffer.dtype,
                    .scalar => |dtype| dtype,
                },
            };
            switch (param) {
                .scalar => scalar_bank += 1,
                .buffer => |buffer| {
                    defer buffer_bank += 1;
                    if (!bankMoves(self.moving, buffer_bank)) continue;
                    const position = self.layout.base_count + offset_index;
                    const bank = try narrow(self.layout.scalar_count + offset_index);
                    offset_index += 1;
                    self.offsets[bank - self.layout.scalar_count] = .{
                        .buffer_bank = buffer_bank,
                        .scalar_bank = bank,
                        .element_bytes = @intCast(buffer.dtype.sizeOf()),
                    };
                    self.arguments[position] = .{
                        .argument_index = try narrow(position),
                        .bank = .{ .scalar = bank },
                        .dtype = .u32,
                    };
                    const size = try self.builder.constantInt(
                        .u32,
                        @intCast(buffer.dtype.sizeOf()),
                    );
                    const elements = try self.builder.div(self.builder.argument(position), size);
                    try self.byte_offsets.put(argument.ptr, try self.builder.castIndex(elements));
                },
            }
        }
        std.debug.assert(buffer_bank == self.layout.buffer_count);
        std.debug.assert(offset_index == self.layout.offset_count);
        std.debug.assert(scalar_bank == self.layout.scalar_count);
    }

    fn installStores(
        self: *Build,
        row_stores: []const control.source.RowStore,
        output_slot: usize,
    ) !void {
        var guard_position = self.layout.base_count + self.layout.offset_count;
        for (row_stores, 0..) |store, source_index| {
            if (!store.fusesWith(output_slot)) continue;
            const store_index = self.initialized_stores.*;
            const banks = try self.allocator.alloc(u32, store.final_frames.len);
            self.stores[store_index] = .{
                .source_store = try narrow(source_index),
                .buffer_bank = try narrow(self.layout.original_buffers + store_index),
                .final_scalar_banks = banks,
            };
            self.initialized_stores.* += 1;
            var predicate: ?core.Value = null;
            for (banks) |*bank| {
                const guard_bank = guard_position - self.layout.base_count;
                const scalar_bank = self.layout.scalar_count + guard_bank;
                bank.* = try narrow(scalar_bank);
                self.arguments[guard_position] = .{
                    .argument_index = try narrow(guard_position),
                    .bank = .{ .scalar = bank.* },
                    .dtype = .u32,
                };
                const zero = try self.builder.constantInt(.u32, 0);
                const active = try self.builder.compare(
                    .ne,
                    self.builder.argument(guard_position),
                    zero,
                );
                predicate = if (predicate) |previous|
                    try self.builder.and_(previous, active)
                else
                    active;
                guard_position += 1;
            }
            const buffer = self.builder.argument(self.layout.original_count + store_index);
            self.destinations[store_index] = .{
                .buffer = buffer,
                .offset = self.byte_offsets.get(buffer.ptr).?,
                .predicate = predicate,
            };
        }
        std.debug.assert(self.initialized_stores.* == self.stores.len);
        std.debug.assert(guard_position == self.arguments.len);
    }

    fn finish(self: *Build) !core.Kernel {
        const entry = self.old.func().getEntryBlock();
        var current: ?*ir.Operation = @ptrCast(@alignCast(entry.operations.head));
        while (current) |op| : (current = op.next_op) {
            if (std.mem.eql(u8, op.name.name, "func.return")) continue;
            const clone = try op.cloneWithoutRegionsMapped(self.mapping, .{});
            errdefer if (clone.getBlock() == null) clone.erase();
            for (op.regions.items, 0..) |*region, index| {
                try region.cloneInto(&clone.regions.items[index], self.mapping);
            }
            try self.builder.entryBlock().ptr.addOperation(clone);
        }
        var rewrite = Rewrite{
            .builder = self.builder,
            .offsets = self.byte_offsets,
            .destinations = self.destinations,
            .output = if (self.layout.original_count > 0 and self.old.params()[0] == .buffer)
                self.builder.argument(0).ptr
            else
                null,
        };
        _ = try self.builder.entryBlock().ptr.getParentOperation().?.walk(
            .{ .order = .pre_order },
            &rewrite,
            Rewrite.visit,
        );
        self.builder.insertion_block = self.builder.entryBlock().ptr;
        try self.builder.return_();
        return self.builder.finish();
    }
};

pub fn lower(
    allocator: std.mem.Allocator,
    kernel: *product.BuildingKernel,
    output_slot: usize,
    row_stores: []const control.source.RowStore,
    moving: ?[]const bool,
) !void {
    if (kernel.control_arguments.len != 0) return error.ControlABIAlreadyLowered;
    const original = kernel.program.params();
    const layout = try Layout.init(original, output_slot, row_stores, moving);
    const params = try allocator.alloc(core.Param, layout.count);
    defer allocator.free(params);
    @memcpy(params[0..original.len], original);
    if (layout.store_count > 0) {
        if (original.len == 0 or original[0] != .buffer) return error.UnsupportedControlOutput;
        if (kernel.output_fill_pattern != null) return error.UnsupportedControlStoreAtomic;
        @memset(params[original.len..layout.base_count], original[0]);
    }
    @memset(params[layout.base_count..], .{ .scalar = .u32 });
    const arguments = try allocator.alloc(control.Argument, layout.count);
    errdefer allocator.free(arguments);
    const offsets = try allocator.alloc(control.BufferOffset, layout.offset_count);
    errdefer allocator.free(offsets);
    const stores = try allocator.alloc(control.Store, layout.store_count);
    var initialized_stores: usize = 0;
    errdefer {
        for (stores[0..initialized_stores]) |store| allocator.free(store.final_scalar_banks);
        allocator.free(stores);
    }
    const destinations = try allocator.alloc(Destination, layout.store_count);
    defer allocator.free(destinations);
    const old = &kernel.program.storage.kernel;
    var builder = try core.RawBuilder.initBorrowing(
        allocator,
        core.RawBuilder.Limits.borrowed_standard,
        old.module().context,
        kernel.entry_name,
        params,
    );
    defer builder.deinit();
    var mapping = ir.Mapping.init(allocator);
    defer mapping.deinit();
    var byte_offsets = std.AutoHashMap(*ir.Value, core.Value).init(allocator);
    defer byte_offsets.deinit();
    var build = Build{
        .allocator = allocator,
        .moving = moving,
        .old = old,
        .builder = &builder,
        .mapping = &mapping,
        .byte_offsets = &byte_offsets,
        .layout = layout,
        .arguments = arguments,
        .offsets = offsets,
        .stores = stores,
        .destinations = destinations,
        .initialized_stores = &initialized_stores,
    };
    try build.installArguments(params);
    try build.installStores(row_stores, output_slot);
    var replacement = try build.finish();
    errdefer replacement.deinit();
    const fingerprint = try replacement.fingerprint(allocator);
    kernel.program.storage.kernel.deinit();
    kernel.program.storage.kernel = replacement;
    kernel.argument_count = layout.argument_count;
    kernel.body_fingerprint = fingerprint;
    kernel.control_arguments = arguments;
    kernel.control_offsets = offsets;
    kernel.control_stores = stores;
}

fn narrow(value: usize) !u32 {
    return std.math.cast(u32, value) orelse error.ControlArgumentOverflow;
}

const Destination = struct { buffer: core.Value, offset: core.Value, predicate: ?core.Value };

const Rewrite = struct {
    builder: *core.RawBuilder,
    offsets: *const std.AutoHashMap(*ir.Value, core.Value),
    output: ?*ir.Value,
    destinations: []const Destination,

    fn visit(self: *Rewrite, op: *ir.Operation) !ir.WalkResult {
        const name = op.name.name;
        const buffer_index: usize, const index_index: usize = if (is(name, "memref.load") or
            is(name, "memref.masked_load") or is(name, "memref.atomic_load"))
            .{ 0, 1 }
        else if (is(name, "memref.store") or is(name, "memref.masked_store") or
            is(name, "memref.atomic_rmw") or is(name, "memref.atomic_store"))
            .{ 1, 2 }
        else if (is(name, "memref.atomic_cas"))
            .{ 2, 3 }
        else {
            for (op.getOperandValues()) |operand| {
                if (self.offsets.contains(operand)) return error.UnsupportedControlAccess;
            }
            return .advance;
        };
        const buffer = op.getOperand(buffer_index) orelse return error.InvalidControlAccess;
        const index = op.getOperand(index_index) orelse return error.InvalidControlAccess;
        if (buffer == self.output and self.destinations.len != 0) {
            if (is(name, "memref.store") or is(name, "memref.masked_store")) {
                for (self.destinations) |destination| try self.store(op, index, destination);
            } else if (!is(name, "memref.load") and !is(name, "memref.masked_load")) {
                return error.UnsupportedControlStoreAtomic;
            }
        }
        const offset = self.offsets.get(buffer) orelse return .advance;
        self.builder.insertion_block = op.getBlock() orelse return error.InvalidControlAccess;
        const adjusted = try self.builder.add(.{ .ptr = index }, offset);
        const addition: *ir.Operation = @ptrCast(@alignCast(adjusted.ptr.getDefiningOp().?));
        try addition.moveBefore(op);
        op.setOperandValue(index_index, adjusted.ptr);
        return .advance;
    }

    fn store(
        self: *Rewrite,
        original: *ir.Operation,
        index: *ir.Value,
        destination: Destination,
    ) !void {
        self.builder.insertion_block = original.getBlock().?;
        const adjusted = try self.builder.add(.{ .ptr = index }, destination.offset);
        const addition: *ir.Operation = @ptrCast(@alignCast(adjusted.ptr.getDefiningOp().?));
        try addition.moveBefore(original);
        const clone = try original.cloneWithoutRegions();
        errdefer if (clone.getBlock() == null) clone.erase();
        clone.setOperandValue(1, destination.buffer.ptr);
        clone.setOperandValue(2, adjusted.ptr);
        if (destination.predicate) |predicate| {
            const branch = try self.builder.if_(predicate, &.{});
            try branch.op.op.moveBefore(original);
            var scope = try self.builder.enterBlock(branch.thenBlock());
            defer scope.leave();
            try branch.thenBlock().ptr.addOperation(clone);
            try self.builder.yield_(&.{});
            scope.leave();
            if (branch.elseBlock()) |block| {
                var empty = try self.builder.enterBlock(block);
                defer empty.leave();
                try self.builder.yield_(&.{});
            }
        } else {
            try original.getBlock().?.insertBefore(clone, original);
        }
    }
};

fn is(actual: []const u8, expected: []const u8) bool {
    return std.mem.eql(u8, actual, expected);
}

fn emitCopy(logical: anytype, _: void) !void {
    const program = @import("common.zig").kernel_root;
    const builder: *program.Builder = @ptrCast(@alignCast(logical.token));
    const index = try builder.constantIndex(0);
    const value = try builder.load(builder.argument(2), index);
    try builder.store(value, builder.argument(0), index);
}

fn countAddressedAccesses(count: *usize, op: *ir.Operation) !ir.WalkResult {
    const position: usize = if (is(op.name.name, "memref.load"))
        1
    else if (is(op.name.name, "memref.store"))
        2
    else
        return .advance;
    const index = op.getOperand(position).?;
    const addition: *ir.Operation = @ptrCast(@alignCast(index.getDefiningOp().?));
    try std.testing.expectEqualStrings("arith.add", addition.name.name);
    count.* += 1;
    return .advance;
}

fn countAdjustedAccesses(count: *usize, op: *ir.Operation) !ir.WalkResult {
    const position: usize = if (is(op.name.name, "memref.load"))
        1
    else if (is(op.name.name, "memref.store"))
        2
    else
        return .advance;
    const index = op.getOperand(position).?;
    const definer: *ir.Operation = @ptrCast(@alignCast(index.getDefiningOp().?));
    if (is(definer.name.name, "arith.add")) count.* += 1;
    return .advance;
}

fn countGuardedStores(count: *usize, op: *ir.Operation) !ir.WalkResult {
    if (!is(op.name.name, "memref.store")) return .advance;
    if (op.getParentOp()) |parent| {
        if (is(parent.name.name, "scf.if")) count.* += 1;
    }
    return .advance;
}
