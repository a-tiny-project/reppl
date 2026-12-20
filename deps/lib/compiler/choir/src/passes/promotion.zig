const std = @import("std");
const ir = @import("core");
const dialects = @import("dialects");
const arith_types = dialects.arith.types;
const pass_mod = @import("pass/root.zig");
const registry_mod = @import("pipeline.zig");
const effects = @import("effects.zig");

const arith = dialects.arith.ArithDialect;
const memref = dialects.memref.MemrefDialect;
const scf = dialects.scf.ScfDialect;
const func_dialect = dialects.func.FuncDialect;

const Pass = pass_mod.Pass;
const PassContext = pass_mod.PassContext;
const PassResult = pass_mod.PassResult;

pub const memory_promotion_pass_name = "choir-mem2reg";
pub const memory_promotion_pass_description =
    "Promote single-cell allocas to SSA values and scf iter args";

const PromotionError = error{
    OutOfMemory,
    InvalidPromotion,
};

pub const operations_created_per_operation: usize = 3;

pub fn operationsCreated(operations: usize) usize {
    return operations_created_per_operation * operations;
}

pub const Created = struct {
    operations: usize = 0,
    regions_rebuilt: usize = 0,
};

pub fn createMemoryPromotionPass() Pass {
    return .{
        .name = .of(memory_promotion_pass_name),
        .description = memory_promotion_pass_description,
        .run_fn = runMemoryPromotion,
        .mutation_scope = .whole_module,
    };
}

pub const memory_promotion_pass_registration = registry_mod.PassRegistration{
    .name = memory_promotion_pass_name,
    .description = memory_promotion_pass_description,
    .pass = createMemoryPromotionPass(),
};

pub fn promote(op: *ir.Operation, allocator: std.mem.Allocator) PromotionError!bool {
    var created = Created{};
    return promoteCounting(op, allocator, &created);
}

pub fn promoteCounting(
    op: *ir.Operation,
    allocator: std.mem.Allocator,
    created: *Created,
) PromotionError!bool {
    var modified = false;
    try promoteInOp(op, allocator, &modified, created);
    return modified;
}

fn runMemoryPromotion(ctx: *PassContext) PassResult {
    var modified = false;
    var created = Created{};
    promoteInOp(ctx.op, ctx.allocator, &modified, &created) catch |err|
        return ctx.fail(err, null, "promoting memory cells to values");
    if (modified) {
        ctx.markModified();
    } else {
        ctx.preserveAllAnalyses();
    }
    return .success;
}

fn promoteInOp(
    op: *ir.Operation,
    allocator: std.mem.Allocator,
    modified: *bool,
    created: *Created,
) !void {
    if (op.isOp(func_dialect.FuncOp)) {
        if (op.getRegion(0)) |region| {
            if (region.getEntryBlock()) |entry| {
                try promoteFunction(entry, allocator, modified, created);
            }
        }
        return;
    }
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |current_op| {
                const next = current_op.next_op;
                try promoteInOp(current_op, allocator, modified, created);
                current = next;
            }
        }
    }
}

fn promoteFunction(
    entry: *ir.Block,
    allocator: std.mem.Allocator,
    modified: *bool,
    created: *Created,
) !void {
    var allocas = std.ArrayListUnmanaged(*ir.Operation).empty;
    defer allocas.deinit(allocator);
    try collectAllocas(entry, allocator, &allocas);

    var cells = std.ArrayListUnmanaged(Cell).empty;
    defer cells.deinit(allocator);
    for (allocas.items) |alloca| {
        switch (effects.permitsDiscardingLocalAccesses(alloca)) {
            .yes => {},
            .no => continue,
            .unaffordable => return error.OutOfMemory,
        }
        if (!allUsesArePromotable(alloca)) continue;
        const element = elementType(alloca) orelse continue;
        const cell = alloca.getResult(0) orelse continue;
        try cells.append(allocator, .{ .alloca = alloca, .value = cell, .element_type = element });
    }
    if (cells.items.len == 0) return;

    const grouped = try allocator.alloc(bool, cells.items.len);
    defer allocator.free(grouped);
    @memset(grouped, false);

    var group = std.ArrayListUnmanaged(Cell).empty;
    defer group.deinit(allocator);

    var beneath = Beneath{};
    defer beneath.deinit(allocator);

    for (cells.items, 0..) |first, index| {
        if (grouped[index]) continue;
        const block = first.alloca.getBlock() orelse {
            grouped[index] = true;
            continue;
        };

        group.clearRetainingCapacity();
        var start: ?*ir.Operation = null;
        for (cells.items[index..], index..) |candidate, at| {
            if (grouped[at]) continue;
            if (candidate.alloca.getBlock() != block) continue;
            grouped[at] = true;
            if (!analyzeFrom(candidate.alloca, block, false).ok) continue;
            if (start == null) start = candidate.alloca.next_op;
            try group.append(allocator, candidate);
        }
        if (group.items.len == 0) continue;

        const values = try allocator.alloc(?*ir.Value, group.items.len);
        defer allocator.free(values);
        @memset(values, null);

        try beneath.gather(allocator, group.items);
        var promotion = Promotion{
            .allocator = allocator,
            .ctx = first.alloca.context,
            .cells = group.items,
            .beneath = &beneath,
            .created = created,
        };
        try promotion.rewriteBlock(block, start, values);
        if (promotion.changed) modified.* = true;
    }
}

fn collectAllocas(block: *ir.Block, allocator: std.mem.Allocator, out: *std.ArrayListUnmanaged(*ir.Operation)) !void {
    var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
    while (current) |op| {
        const next = op.next_op;
        if (op.isOp(memref.AllocaOp)) {
            try out.append(allocator, op);
        }
        for (op.regions.items) |*region| {
            var block_iter = region.getBlocks();
            while (block_iter.next()) |nested| {
                try collectAllocas(nested, allocator, out);
            }
        }
        current = next;
    }
}

fn elementType(alloca: *ir.Operation) ?ir.Type {
    const result = alloca.getResult(0) orelse return null;
    const name = result.type.getDialectTypeName() orelse return null;
    const params = result.type.getDialectParamKey() orelse return null;
    _ = name;
    const parsed = memref.parseMemrefParams(params) orelse return null;
    if (parsed.size) |size| {
        if (size != 1) return null;
    } else {
        return null;
    }
    const ctx = alloca.context;
    return ctx.getDialectTypeFromName(parsed.element_type_name) catch null;
}

fn allUsesArePromotable(alloca: *ir.Operation) bool {
    const cell = alloca.getResult(0) orelse return false;
    if (elementType(alloca) == null) return false;
    var use = cell.first_use;
    while (use) |operand| {
        const owner: *ir.Operation = @ptrCast(@alignCast(operand.owner));
        if (owner.isOp(memref.LoadOp)) {
            if (operand.operand_number != 0) return false;
            if (!indexIsZero(owner, 1)) return false;
        } else if (owner.isOp(memref.StoreOp)) {
            if (operand.operand_number != 1) return false;
            if (!indexIsZero(owner, 2)) return false;
        } else {
            return false;
        }
        use = operand.next_use;
    }
    return true;
}

fn indexIsZero(op: *ir.Operation, operand_index: usize) bool {
    const index_value = op.getOperand(operand_index) orelse return false;
    const defining = index_value.getDefiningOp() orelse return false;
    const defining_op: *ir.Operation = @ptrCast(@alignCast(defining));
    if (!defining_op.isOp(arith.ConstantOp)) return false;
    const value = (arith.ConstantOp{ .op = defining_op }).getIntValue() orelse return false;
    return value == 0;
}

const Analysis = struct {
    ok: bool,
    defined: bool,
    stores: bool,
    valued: bool = false,
};

fn analyzeFrom(alloca: *ir.Operation, block: *ir.Block, defined_at_entry: bool) Analysis {
    return analyzeOps(alloca, if (block == alloca.getBlock()) alloca.next_op else firstOp(block), defined_at_entry);
}

fn firstOp(block: *ir.Block) ?*ir.Operation {
    return @ptrCast(@alignCast(block.operations.head));
}

fn analyzeOps(alloca: *ir.Operation, start: ?*ir.Operation, defined_at_entry: bool) Analysis {
    return analyzeHeld(alloca, start, defined_at_entry, defined_at_entry);
}

fn analyzeHeld(
    alloca: *ir.Operation,
    start: ?*ir.Operation,
    defined_at_entry: bool,
    valued_at_entry: bool,
) Analysis {
    const cell = alloca.getResult(0) orelse return .{ .ok = false, .defined = false, .stores = false };
    var defined = defined_at_entry;
    var valued = valued_at_entry;
    var stores = false;
    var current = start;
    while (current) |op| {
        const next = op.next_op;
        if (op.getOperand(0) == cell and op.isOp(memref.LoadOp)) {
            if (!defined) return .{ .ok = false, .defined = defined, .stores = stores };
        } else if (op.getOperand(1) == cell and op.isOp(memref.StoreOp)) {
            defined = true;
            stores = true;
            valued = true;
        } else if (op.regions.items.len != 0) {
            if (op.isOp(scf.ForOp)) {
                const body = (scf.ForOp{ .op = op }).getBodyBlock();
                const body_result = analyzeHeld(alloca, firstOp(body), defined, true);
                if (!body_result.ok) return .{ .ok = false, .defined = defined, .stores = stores };
                stores = stores or body_result.stores;
                valued = valued or body_result.stores;
            } else if (op.isOp(scf.WhileOp)) {
                const loop = analyzeWhile(alloca, op, defined);
                if (!loop.ok) return .{ .ok = false, .defined = defined, .stores = stores };
                defined = loop.defined;
                stores = stores or loop.stores;
                valued = valued or loop.stores;
            } else if (op.isOp(scf.IfOp)) {
                const if_op = scf.IfOp{ .op = op };
                const then_result = analyzeHeld(alloca, firstOp(if_op.getThenBlock()), defined, valued);
                if (!then_result.ok) return .{ .ok = false, .defined = defined, .stores = stores };
                var else_defined = defined;
                var else_stores = false;
                var else_valued = valued;
                if (if_op.getElseBlock()) |else_block| {
                    const else_result = analyzeHeld(alloca, firstOp(else_block), defined, valued);
                    if (!else_result.ok) return .{ .ok = false, .defined = defined, .stores = stores };
                    else_defined = else_result.defined;
                    else_stores = else_result.stores;
                    else_valued = else_result.valued;
                }
                const branch_stores = then_result.stores or else_stores;
                if (branch_stores and !(then_result.valued and else_valued)) {
                    return .{ .ok = false, .defined = defined, .stores = stores };
                }
                defined = then_result.defined and else_defined;
                stores = stores or branch_stores;
                valued = valued or branch_stores;
            } else if (subtreeUsesCell(op, cell)) {
                return .{ .ok = false, .defined = defined, .stores = stores };
            }
        }
        current = next;
    }
    return .{ .ok = true, .defined = defined, .stores = stores, .valued = valued };
}

fn analyzeWhile(alloca: *ir.Operation, op: *ir.Operation, defined: bool) Analysis {
    const loop = scf.WhileOp{ .op = op };
    const before = analyzeHeld(alloca, firstOp(loop.getBeforeBlock()), defined, true);
    if (!before.ok) return .{ .ok = false, .defined = defined, .stores = false };
    const after = analyzeHeld(alloca, firstOp(loop.getAfterBlock()), before.defined, true);
    if (!after.ok) return .{ .ok = false, .defined = defined, .stores = false };
    return .{ .ok = true, .defined = before.defined, .stores = before.stores or after.stores };
}

fn subtreeUsesCell(op: *ir.Operation, cell: *ir.Value) bool {
    for (op.operands.items) |operand| {
        if (operand.value == cell) return true;
    }
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |nested| {
                if (subtreeUsesCell(nested, cell)) return true;
                current = nested.next_op;
            }
        }
    }
    return false;
}

const Cell = struct {
    alloca: *ir.Operation,
    value: *ir.Value,
    element_type: ir.Type,
};

pub const BeneathCapacity = struct {
    row_count: usize,
    cell_count: usize,
    word_count: usize,
    stored_bytes: usize,

    pub const Error = error{CapacityOverflow};

    pub fn derive(row_count: usize, cell_count: usize) Error!BeneathCapacity {
        const word_count = std.math.divCeil(usize, cell_count, 64) catch unreachable;
        const words = std.math.mul(usize, row_count, word_count) catch return error.CapacityOverflow;
        return .{
            .row_count = row_count,
            .cell_count = cell_count,
            .word_count = word_count,
            .stored_bytes = std.math.mul(usize, words, @sizeOf(u64)) catch
                return error.CapacityOverflow,
        };
    }
};

const Beneath = struct {
    rows: std.AutoHashMapUnmanaged(*ir.Operation, usize) = .empty,
    stored: std.ArrayListUnmanaged(u64) = .empty,
    words: usize = 0,

    fn deinit(self: *Beneath, allocator: std.mem.Allocator) void {
        self.rows.deinit(allocator);
        self.stored.deinit(allocator);
    }

    fn gather(self: *Beneath, allocator: std.mem.Allocator, cells: []const Cell) PromotionError!void {
        self.rows.clearRetainingCapacity();
        self.stored.clearRetainingCapacity();
        const capacity = BeneathCapacity.derive(rowBound(cells), cells.len) catch
            return error.OutOfMemory;
        self.words = capacity.word_count;
        try self.rows.ensureTotalCapacity(allocator, std.math.cast(u32, capacity.row_count) orelse
            return error.OutOfMemory);
        try self.stored.ensureTotalCapacity(allocator, capacity.row_count * capacity.word_count);
        for (cells, 0..) |cell, index| {
            const word = index / 64;
            const bit = @as(u64, 1) << @intCast(index % 64);
            var use = cell.value.first_use;
            while (use) |operand| : (use = operand.next_use) {
                const access: *ir.Operation = @ptrCast(@alignCast(operand.owner));
                const stored = operand.operand_number == 1 and
                    access.isOp(memref.StoreOp);
                var above = access.getParentOp();
                while (above) |op| : (above = op.getParentOp()) {
                    const at = self.rowFor(op);
                    if (stored) self.stored.items[at + word] |= bit;
                }
            }
        }
    }

    fn rowBound(cells: []const Cell) usize {
        var bound: usize = 0;
        for (cells) |cell| {
            var use = cell.value.first_use;
            while (use) |operand| : (use = operand.next_use) {
                const access: *ir.Operation = @ptrCast(@alignCast(operand.owner));
                var above = access.getParentOp();
                while (above) |op| : (above = op.getParentOp()) bound += 1;
            }
        }
        return bound;
    }

    fn rowFor(self: *Beneath, op: *ir.Operation) usize {
        const entry = self.rows.getOrPutAssumeCapacity(op);
        if (!entry.found_existing) {
            entry.value_ptr.* = self.stored.items.len;
            self.stored.appendNTimesAssumeCapacity(0, self.words);
        }
        return entry.value_ptr.*;
    }

    fn accessesAny(self: *const Beneath, op: *ir.Operation) bool {
        return self.rows.contains(op);
    }

    fn stores(self: *const Beneath, op: *ir.Operation, index: usize) bool {
        const at = self.rows.get(op) orelse return false;
        const bit = @as(u64, 1) << @intCast(index % 64);
        return self.stored.items[at + index / 64] & bit != 0;
    }
};

pub const rewrite_bytes_base: usize = 1024;

pub const rewrite_bytes_per_cell: usize = 512;

pub fn rewriteBytes(cells: usize) usize {
    return rewrite_bytes_base + rewrite_bytes_per_cell * cells;
}

const Promotion = struct {
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    cells: []const Cell,
    beneath: *const Beneath,
    created: *Created,
    changed: bool = false,

    fn reserveRewrite(self: *Promotion) PromotionError!void {
        const allocator = ir.context.operationAllocator(self.ctx);
        const held = allocator.alloc(u8, rewriteBytes(self.cells.len)) catch
            return error.OutOfMemory;
        allocator.free(held);
    }

    fn refuseOutgrownRewrite(self: *Promotion) PromotionError!void {
        if (self.ctx.exhaustion() != null) return error.OutOfMemory;
    }

    fn rewriteBlock(
        self: *Promotion,
        block: *ir.Block,
        start: ?*ir.Operation,
        values: []?*ir.Value,
    ) PromotionError!void {
        std.debug.assert(values.len == self.cells.len);
        var current = start;
        while (current) |op| {
            const next = op.next_op;
            if (self.loadedCell(op)) |index| {
                const loaded = op.getResult(0) orelse return error.InvalidPromotion;
                const replacement = values[index] orelse return error.InvalidPromotion;
                loaded.replaceAllUsesWith(replacement);
                op.erase();
                self.changed = true;
            } else if (self.storedCell(op)) |index| {
                values[index] = op.getOperand(0) orelse return error.InvalidPromotion;
                op.erase();
                self.changed = true;
            } else if (op.regions.items.len != 0 and self.beneath.accessesAny(op)) {
                if (op.isOp(scf.ForOp)) {
                    try self.rewriteFor(block, op, values);
                } else if (op.isOp(scf.WhileOp)) {
                    try self.rewriteWhile(block, op, values);
                } else if (op.isOp(scf.IfOp)) {
                    try self.rewriteIf(block, op, values);
                } else {
                    return error.InvalidPromotion;
                }
            }
            current = next;
        }
    }

    fn loadedCell(self: *Promotion, op: *ir.Operation) ?usize {
        if (!op.isOp(memref.LoadOp)) return null;
        return self.cellIndex(op.getOperand(0) orelse return null);
    }

    fn storedCell(self: *Promotion, op: *ir.Operation) ?usize {
        if (!op.isOp(memref.StoreOp)) return null;
        return self.cellIndex(op.getOperand(1) orelse return null);
    }

    fn cellIndex(self: *Promotion, value: *ir.Value) ?usize {
        for (self.cells, 0..) |cell, index| {
            if (cell.value == value) return index;
        }
        return null;
    }

    const Carried = struct {
        flags: []bool,
        count: usize,
    };

    fn carriedBuffer(self: *Promotion) PromotionError![]bool {
        const flags = self.allocator.alloc(bool, self.cells.len) catch return error.OutOfMemory;
        @memset(flags, false);
        return flags;
    }

    fn valuesBuffer(self: *Promotion, from: []?*ir.Value) PromotionError![]?*ir.Value {
        const copied = self.allocator.alloc(?*ir.Value, self.cells.len) catch return error.OutOfMemory;
        @memcpy(copied, from);
        return copied;
    }

    fn collectCarried(
        self: *Promotion,
        carried: Carried,
        values: []?*ir.Value,
        parent: *ir.Block,
        before: *ir.Operation,
        loc: ir.Location,
        inits: *std.ArrayListUnmanaged(*ir.Value),
        result_types: *std.ArrayListUnmanaged(ir.Type),
    ) PromotionError!void {
        for (self.cells, 0..) |cell, index| {
            if (!carried.flags[index]) continue;
            const init_value = values[index] orelse try self.zeroValue(cell, parent, before, loc);
            try inits.append(self.allocator, init_value);
            try result_types.append(self.allocator, cell.element_type);
        }
    }

    fn bindCarried(
        self: *Promotion,
        carried: Carried,
        block: *ir.Block,
        values: []?*ir.Value,
    ) void {
        const base = block.arguments.items.len - carried.count;
        var rank: usize = 0;
        for (self.cells, 0..) |_, index| {
            if (!carried.flags[index]) continue;
            values[index] = block.arguments.items[base + rank];
            rank += 1;
        }
    }

    fn rewriteFor(
        self: *Promotion,
        parent: *ir.Block,
        old_op: *ir.Operation,
        values: []?*ir.Value,
    ) PromotionError!void {
        try self.reserveRewrite();
        const old_for = scf.ForOp{ .op = old_op };
        const old_body = old_for.getBodyBlock();

        const flags = try self.carriedBuffer();
        defer self.allocator.free(flags);
        var count: usize = 0;
        for (self.cells, 0..) |cell, index| {
            flags[index] = self.beneath.stores(old_op, index);
            if (std.debug.runtime_safety) {
                const body = analyzeHeld(cell.alloca, firstOp(old_body), values[index] != null, true);
                std.debug.assert(body.ok and body.stores == flags[index]);
            }
            if (flags[index]) count += 1;
        }
        const carried = Carried{ .flags = flags, .count = count };

        if (count == 0) {
            try self.rewriteBlock(old_body, firstOp(old_body), values);
            return;
        }

        const loc = old_op.getLoc();

        var inits = std.ArrayListUnmanaged(*ir.Value).empty;
        defer inits.deinit(self.allocator);
        for (old_op.operands.items[3..]) |operand| {
            try inits.append(self.allocator, operand.value);
        }

        var result_types = std.ArrayListUnmanaged(ir.Type).empty;
        defer result_types.deinit(self.allocator);
        for (old_op.results.items) |result| {
            try result_types.append(self.allocator, result.type);
        }

        try self.collectCarried(carried, values, parent, old_op, loc, &inits, &result_types);

        const new_for = scf.ForOp.create(
            self.ctx,
            loc,
            old_for.getLowerBound(),
            old_for.getUpperBound(),
            old_for.getStep(),
            inits.items,
            result_types.items,
        ) catch return error.OutOfMemory;
        parent.addOperation(new_for.op) catch return error.OutOfMemory;
        new_for.op.moveBefore(old_op) catch return error.OutOfMemory;

        const new_body = new_for.getBodyBlock();
        try self.moveBlockBody(old_body, new_body);
        for (old_op.results.items, 0..) |*old_result, index| {
            old_result.replaceAllUsesWith(new_for.op.getResult(index) orelse return error.InvalidPromotion);
        }
        old_op.erase();

        const body_values = try self.valuesBuffer(values);
        defer self.allocator.free(body_values);
        self.bindCarried(carried, new_body, body_values);

        const entering = try self.valuesBuffer(body_values);
        defer self.allocator.free(entering);

        try self.rewriteBlock(new_body, firstOp(new_body), body_values);
        try self.extendYield(new_body, loc, carried, body_values, entering);
        try self.takeResults(carried, new_for.op, values);
        self.created.operations += 1;
        self.created.regions_rebuilt += 1;
        self.changed = true;
        try self.refuseOutgrownRewrite();
    }

    fn rewriteWhile(
        self: *Promotion,
        parent: *ir.Block,
        old_op: *ir.Operation,
        values: []?*ir.Value,
    ) PromotionError!void {
        try self.reserveRewrite();
        const old_while = scf.WhileOp{ .op = old_op };
        const old_before = old_while.getBeforeBlock();
        const old_after = old_while.getAfterBlock();

        const flags = try self.carriedBuffer();
        defer self.allocator.free(flags);
        var count: usize = 0;
        for (self.cells, 0..) |cell, index| {
            flags[index] = self.beneath.stores(old_op, index);
            if (std.debug.runtime_safety) {
                const loop = analyzeWhile(cell.alloca, old_op, values[index] != null);
                std.debug.assert(loop.ok and loop.stores == flags[index]);
            }
            if (flags[index]) count += 1;
        }
        const carried = Carried{ .flags = flags, .count = count };

        if (count == 0) {
            const before_values = try self.valuesBuffer(values);
            defer self.allocator.free(before_values);
            try self.rewriteBlock(old_before, firstOp(old_before), before_values);
            const after_values = try self.valuesBuffer(values);
            defer self.allocator.free(after_values);
            try self.rewriteBlock(old_after, firstOp(old_after), after_values);
            return;
        }

        const loc = old_op.getLoc();

        var inits = std.ArrayListUnmanaged(*ir.Value).empty;
        defer inits.deinit(self.allocator);
        for (old_op.operands.items) |operand| {
            try inits.append(self.allocator, operand.value);
        }

        var result_types = std.ArrayListUnmanaged(ir.Type).empty;
        defer result_types.deinit(self.allocator);
        for (old_op.results.items) |result| {
            try result_types.append(self.allocator, result.type);
        }

        try self.collectCarried(carried, values, parent, old_op, loc, &inits, &result_types);

        const new_while = scf.WhileOp.create(self.ctx, loc, inits.items, result_types.items) catch
            return error.OutOfMemory;
        parent.addOperation(new_while.op) catch return error.OutOfMemory;
        new_while.op.moveBefore(old_op) catch return error.OutOfMemory;

        const new_before = new_while.getBeforeBlock();
        const new_after = new_while.getAfterBlock();
        try self.moveBlockBody(old_before, new_before);
        try self.moveBlockBody(old_after, new_after);
        for (old_op.results.items, 0..) |*old_result, index| {
            old_result.replaceAllUsesWith(
                new_while.op.getResult(index) orelse return error.InvalidPromotion,
            );
        }
        old_op.erase();

        const before_values = try self.valuesBuffer(values);
        defer self.allocator.free(before_values);
        self.bindCarried(carried, new_before, before_values);
        const before_entering = try self.valuesBuffer(before_values);
        defer self.allocator.free(before_entering);

        try self.rewriteBlock(new_before, firstOp(new_before), before_values);
        try self.extendCondition(new_before, loc, carried, before_values, before_entering);

        const after_values = try self.valuesBuffer(values);
        defer self.allocator.free(after_values);
        self.bindCarried(carried, new_after, after_values);
        const after_entering = try self.valuesBuffer(after_values);
        defer self.allocator.free(after_entering);

        try self.rewriteBlock(new_after, firstOp(new_after), after_values);
        try self.extendYield(new_after, loc, carried, after_values, after_entering);

        try self.takeResults(carried, new_while.op, values);
        self.created.operations += 1;
        self.created.regions_rebuilt += 1;
        self.changed = true;
        try self.refuseOutgrownRewrite();
    }

    fn rewriteIf(
        self: *Promotion,
        parent: *ir.Block,
        old_op: *ir.Operation,
        values: []?*ir.Value,
    ) PromotionError!void {
        try self.reserveRewrite();
        const old_if = scf.IfOp{ .op = old_op };
        const old_then = old_if.getThenBlock();
        const old_else = old_if.getElseBlock();

        const flags = try self.carriedBuffer();
        defer self.allocator.free(flags);
        var count: usize = 0;
        for (self.cells, 0..) |cell, index| {
            flags[index] = self.beneath.stores(old_op, index);
            if (std.debug.runtime_safety) {
                const defined = values[index] != null;
                const then_branch = analyzeOps(cell.alloca, firstOp(old_then), defined);
                std.debug.assert(then_branch.ok);
                const else_stores = if (old_else) |block| else_stores: {
                    const else_branch = analyzeOps(cell.alloca, firstOp(block), defined);
                    std.debug.assert(else_branch.ok);
                    break :else_stores else_branch.stores;
                } else false;
                std.debug.assert((then_branch.stores or else_stores) == flags[index]);
            }
            if (flags[index]) count += 1;
        }
        const carried = Carried{ .flags = flags, .count = count };

        if (count == 0) {
            const then_values = try self.valuesBuffer(values);
            defer self.allocator.free(then_values);
            try self.rewriteBlock(old_then, firstOp(old_then), then_values);
            if (old_else) |block| {
                const else_values = try self.valuesBuffer(values);
                defer self.allocator.free(else_values);
                try self.rewriteBlock(block, firstOp(block), else_values);
            }
            return;
        }

        const loc = old_op.getLoc();

        var result_types = std.ArrayListUnmanaged(ir.Type).empty;
        defer result_types.deinit(self.allocator);
        for (old_op.results.items) |result| {
            try result_types.append(self.allocator, result.type);
        }
        for (self.cells, 0..) |cell, index| {
            if (!carried.flags[index]) continue;
            try result_types.append(self.allocator, cell.element_type);
        }

        const new_if = scf.IfOp.create(
            self.ctx,
            loc,
            old_if.getCondition(),
            result_types.items,
        ) catch return error.OutOfMemory;
        parent.addOperation(new_if.op) catch return error.OutOfMemory;
        new_if.op.moveBefore(old_op) catch return error.OutOfMemory;

        const new_then = new_if.getThenBlock();
        const new_else = new_if.getElseBlock() orelse return error.InvalidPromotion;
        try self.moveBranch(old_then, new_then);
        if (old_else) |block| {
            try self.moveBranch(block, new_else);
        }

        for (old_op.results.items, 0..) |*old_result, index| {
            old_result.replaceAllUsesWith(new_if.op.getResult(index) orelse return error.InvalidPromotion);
        }
        old_op.erase();

        const then_values = try self.valuesBuffer(values);
        defer self.allocator.free(then_values);
        try self.rewriteBlock(new_then, firstOp(new_then), then_values);
        try self.extendBranchYield(new_then, loc, carried, then_values, values);

        const else_values = try self.valuesBuffer(values);
        defer self.allocator.free(else_values);
        try self.rewriteBlock(new_else, firstOp(new_else), else_values);
        try self.extendBranchYield(new_else, loc, carried, else_values, values);

        try self.takeResults(carried, new_if.op, values);
        self.created.operations += 1;
        self.created.regions_rebuilt += 1;
        self.changed = true;
        try self.refuseOutgrownRewrite();
    }

    fn takeResults(
        self: *Promotion,
        carried: Carried,
        op: *ir.Operation,
        values: []?*ir.Value,
    ) PromotionError!void {
        const base = op.results.items.len - carried.count;
        var rank: usize = 0;
        for (self.cells, 0..) |_, index| {
            if (!carried.flags[index]) continue;
            values[index] = op.getResult(base + rank) orelse return error.InvalidPromotion;
            rank += 1;
        }
    }

    fn moveBlockBody(self: *Promotion, from: *ir.Block, to: *ir.Block) PromotionError!void {
        std.debug.assert(from.arguments.items.len <= to.arguments.items.len);
        try self.moveBranch(from, to);
        for (from.arguments.items, 0..) |old_arg, index| {
            old_arg.replaceAllUsesWith(to.arguments.items[index]);
        }
    }

    fn moveBranch(self: *Promotion, from: *ir.Block, to: *ir.Block) PromotionError!void {
        _ = self;
        var op_iter: ?*ir.Operation = @ptrCast(@alignCast(from.operations.head));
        while (op_iter) |moved| {
            const next = moved.next_op;
            moved.moveToEnd(to) catch return error.OutOfMemory;
            op_iter = next;
        }
    }

    fn finalValues(
        self: *Promotion,
        carried: Carried,
        values: []?*ir.Value,
        entering: []const ?*ir.Value,
        out: *std.ArrayListUnmanaged(*ir.Value),
    ) PromotionError!void {
        for (self.cells, 0..) |_, index| {
            if (!carried.flags[index]) continue;
            const final = values[index] orelse entering[index] orelse return error.InvalidPromotion;
            try out.append(self.allocator, final);
        }
    }

    fn extendYield(
        self: *Promotion,
        block: *ir.Block,
        loc: ir.Location,
        carried: Carried,
        values: []?*ir.Value,
        entering: []const ?*ir.Value,
    ) PromotionError!void {
        const yield_op = lastOp(block) orelse return error.InvalidPromotion;
        if (!yield_op.isOp(scf.YieldOp)) return error.InvalidPromotion;
        var yields = std.ArrayListUnmanaged(*ir.Value).empty;
        defer yields.deinit(self.allocator);
        for (yield_op.operands.items) |operand| {
            try yields.append(self.allocator, operand.value);
        }
        try self.finalValues(carried, values, entering, &yields);
        const new_yield = scf.YieldOp.create(self.ctx, loc, yields.items) catch return error.OutOfMemory;
        block.addOperation(new_yield.op) catch return error.OutOfMemory;
        new_yield.op.moveBefore(yield_op) catch return error.OutOfMemory;
        yield_op.erase();
        self.created.operations += 1;
    }

    fn extendBranchYield(
        self: *Promotion,
        block: *ir.Block,
        loc: ir.Location,
        carried: Carried,
        values: []?*ir.Value,
        entering: []const ?*ir.Value,
    ) PromotionError!void {
        var yields = std.ArrayListUnmanaged(*ir.Value).empty;
        defer yields.deinit(self.allocator);
        const existing = lastOp(block);
        const extends = existing != null and
            existing.?.isOp(scf.YieldOp);
        if (extends) {
            for (existing.?.operands.items) |operand| {
                try yields.append(self.allocator, operand.value);
            }
        }
        try self.finalValues(carried, values, entering, &yields);
        const new_yield = scf.YieldOp.create(self.ctx, loc, yields.items) catch return error.OutOfMemory;
        block.addOperation(new_yield.op) catch return error.OutOfMemory;
        if (extends) {
            new_yield.op.moveBefore(existing.?) catch return error.OutOfMemory;
            existing.?.erase();
        }
        self.created.operations += 1;
    }

    fn extendCondition(
        self: *Promotion,
        block: *ir.Block,
        loc: ir.Location,
        carried: Carried,
        values: []?*ir.Value,
        entering: []const ?*ir.Value,
    ) PromotionError!void {
        const condition_op = lastOp(block) orelse return error.InvalidPromotion;
        if (!condition_op.isOp(scf.ConditionOp)) {
            return error.InvalidPromotion;
        }
        const old_condition = scf.ConditionOp{ .op = condition_op };
        var forwarded = std.ArrayListUnmanaged(*ir.Value).empty;
        defer forwarded.deinit(self.allocator);
        for (condition_op.operands.items[1..]) |operand| {
            try forwarded.append(self.allocator, operand.value);
        }
        try self.finalValues(carried, values, entering, &forwarded);
        const new_condition = scf.ConditionOp.create(
            self.ctx,
            loc,
            old_condition.getCondition(),
            forwarded.items,
        ) catch return error.OutOfMemory;
        block.addOperation(new_condition.op) catch return error.OutOfMemory;
        new_condition.op.moveBefore(condition_op) catch return error.OutOfMemory;
        condition_op.erase();
        self.created.operations += 1;
    }

    fn zeroValue(
        self: *Promotion,
        cell: Cell,
        parent: *ir.Block,
        before: *ir.Operation,
        loc: ir.Location,
    ) PromotionError!*ir.Value {
        const name = cell.element_type.getDialectTypeName() orelse return error.InvalidPromotion;
        const kind = arith_types.scalarKindFromTypeName(name) orelse return error.InvalidPromotion;
        const constant = if (arith_types.scalarDescriptor(kind).class == .float)
            arith.ConstantOp.createFloat(self.ctx, loc, cell.element_type, 0.0) catch return error.OutOfMemory
        else if (kind == .bool)
            arith.ConstantOp.createBool(self.ctx, loc, false) catch return error.OutOfMemory
        else
            arith.ConstantOp.createInt(self.ctx, loc, cell.element_type, 0) catch return error.OutOfMemory;
        parent.addOperation(constant.op) catch return error.OutOfMemory;
        constant.op.moveBefore(before) catch return error.OutOfMemory;
        self.created.operations += 1;
        var mutable = constant;
        return mutable.getResult();
    }
};

fn lastOp(block: *ir.Block) ?*ir.Operation {
    return @ptrCast(@alignCast(block.operations.tail));
}

const testing = std.testing;

fn runPromotion(allocator: std.mem.Allocator, module: *ir.Operation) !bool {
    var manager = pass_mod.PassManager.init(allocator);
    defer manager.deinit();
    try manager.addPass(createMemoryPromotionPass());
    try testing.expect(manager.run(module, module.context) == .success);
    return manager.stats.passes_modified > 0;
}

fn countOps(op: *ir.Operation, name: []const u8) usize {
    var count: usize = 0;
    if (std.mem.eql(u8, op.name.name, name)) count += 1;
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |nested| {
                count += countOps(nested, name);
                current = nested.next_op;
            }
        }
    }
    return count;
}

const TestFunction = struct {
    ctx: ir.Context,
    module: dialects.builtin.BuiltinDialect.ModuleOp,
    func: func_dialect.FuncOp,
    alloca: memref.AllocaOp,
    zero: *ir.Value,

    fn init(allocator: std.mem.Allocator) !*TestFunction {
        const self = try allocator.create(TestFunction);
        self.ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
        errdefer self.ctx.deinit(allocator);
        try dialects.registerAllDialects(&self.ctx);
        const loc = ir.Location.getUnknown();
        self.module = try dialects.builtin.BuiltinDialect.ModuleOp.create(&self.ctx, loc);
        const i64_type = try arith.getScalarType(&self.ctx, .i64);
        self.func = try func_dialect.FuncOp.create(&self.ctx, loc, "f", &.{i64_type}, &.{i64_type});
        try self.module.getBodyBlock().addOperation(self.func.op);
        const entry = self.func.getEntryBlock();

        const index_type = try arith.getIndexType(&self.ctx);
        var zero = try arith.ConstantOp.createInt(&self.ctx, loc, index_type, 0);
        try entry.addOperation(zero.op);
        self.zero = zero.getResult();

        const cell_type = try memref.getMemrefType1D(&self.ctx, 1, i64_type, .host);
        self.alloca = try memref.AllocaOp.createStatic(&self.ctx, loc, cell_type);
        try entry.addOperation(self.alloca.op);
        return self;
    }

    fn deinit(self: *TestFunction, allocator: std.mem.Allocator) void {
        self.ctx.deinit(allocator);
        allocator.destroy(self);
    }
};

fn countAllOps(op: *ir.Operation) usize {
    var count: usize = 1;
    for (op.regions.items) |*region| {
        var block_iter = region.getBlocks();
        while (block_iter.next()) |block| {
            var current: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
            while (current) |nested| {
                count += countAllOps(nested);
                current = nested.next_op;
            }
        }
    }
    return count;
}

const CellLoop = struct {
    ctx: ir.Context,
    module: dialects.builtin.BuiltinDialect.ModuleOp,

    fn init(allocator: std.mem.Allocator, cells: usize, depth: usize, seeded: bool) !*CellLoop {
        return initUnder(allocator, cells, depth, seeded, ir.Context.Limits.testing);
    }

    fn initUnder(
        allocator: std.mem.Allocator,
        cells: usize,
        depth: usize,
        seeded: bool,
        limits: ir.Context.Limits,
    ) !*CellLoop {
        std.debug.assert(cells >= 1);
        std.debug.assert(depth >= 1);
        const self = try allocator.create(CellLoop);
        self.ctx = try ir.Context.init(allocator, limits);
        errdefer self.ctx.deinit(allocator);
        try dialects.registerAllDialects(&self.ctx);

        const loc = ir.Location.getUnknown();
        self.module = try dialects.builtin.BuiltinDialect.ModuleOp.create(&self.ctx, loc);
        const i64_type = try arith.getScalarType(&self.ctx, .i64);
        const index_type = try arith.getIndexType(&self.ctx);
        var func = try func_dialect.FuncOp.create(&self.ctx, loc, "f", &.{i64_type}, &.{i64_type});
        try self.module.getBodyBlock().addOperation(func.op);
        const entry = func.getEntryBlock();

        var zero = try arith.ConstantOp.createInt(&self.ctx, loc, index_type, 0);
        try entry.addOperation(zero.op);
        const index_zero = zero.getResult();

        const cell_type = try memref.getMemrefType1D(&self.ctx, 1, i64_type, .host);
        const holders = try allocator.alloc(*ir.Value, cells);
        defer allocator.free(holders);
        for (holders) |*holder| {
            var alloca = try memref.AllocaOp.createStatic(&self.ctx, loc, cell_type);
            try entry.addOperation(alloca.op);
            holder.* = alloca.getResult();
            if (!seeded) continue;
            var seed = try arith.ConstantOp.createInt(&self.ctx, loc, i64_type, 0);
            try entry.addOperation(seed.op);
            const store = try memref.StoreOp.create(&self.ctx, loc, seed.getResult(), holder.*, index_zero);
            try entry.addOperation(store.op);
        }

        var bound = try arith.ConstantOp.createInt(&self.ctx, loc, index_type, 8);
        try entry.addOperation(bound.op);
        var step = try arith.ConstantOp.createInt(&self.ctx, loc, index_type, 1);
        try entry.addOperation(step.op);

        var outer = entry;
        var level: usize = 0;
        while (level < depth) : (level += 1) {
            var loop = try scf.ForOp.create(&self.ctx, loc, index_zero, bound.getResult(), step.getResult(), &.{}, &.{});
            try outer.addOperation(loop.op);
            outer = loop.getBodyBlock();
        }

        var body_zero = try arith.ConstantOp.createInt(&self.ctx, loc, index_type, 0);
        try outer.addOperation(body_zero.op);
        for (holders) |holder| {
            var one = try arith.ConstantOp.createInt(&self.ctx, loc, i64_type, 1);
            try outer.addOperation(one.op);
            if (seeded) {
                var current = try memref.LoadOp.create(&self.ctx, loc, holder, body_zero.getResult(), i64_type);
                try outer.addOperation(current.op);
                var next = try arith.AddOp.create(&self.ctx, loc, current.getResult(), one.getResult());
                try outer.addOperation(next.op);
                const store = try memref.StoreOp.create(&self.ctx, loc, next.getResult(), holder, body_zero.getResult());
                try outer.addOperation(store.op);
                continue;
            }
            const store = try memref.StoreOp.create(&self.ctx, loc, one.getResult(), holder, body_zero.getResult());
            try outer.addOperation(store.op);
        }

        var closing = outer;
        var closed: usize = 0;
        while (closed < depth) : (closed += 1) {
            const yield = try scf.YieldOp.create(&self.ctx, loc, &.{});
            try closing.addOperation(yield.op);
            const holder_op = closing.getParentOperation() orelse break;
            closing = holder_op.getBlock() orelse break;
        }

        var final = try memref.LoadOp.create(&self.ctx, loc, holders[0], index_zero, i64_type);
        try entry.addOperation(final.op);
        const ret = try func_dialect.ReturnOp.create(&self.ctx, loc, &.{final.getResult()});
        try entry.addOperation(ret.op);
        return self;
    }

    fn deinit(self: *CellLoop, allocator: std.mem.Allocator) void {
        self.ctx.deinit(allocator);
        allocator.destroy(self);
    }
};

const BranchStore = struct {
    ctx: ir.Context,
    module: dialects.builtin.BuiltinDialect.ModuleOp,

    const After = enum { overwritten, unused };

    fn init(allocator: std.mem.Allocator, after: After) !*BranchStore {
        const self = try allocator.create(BranchStore);
        errdefer allocator.destroy(self);
        self.ctx = try ir.Context.init(allocator, ir.Context.Limits.testing);
        errdefer self.ctx.deinit(allocator);
        try dialects.registerAllDialects(&self.ctx);
        const loc = ir.Location.getUnknown();
        self.module = try dialects.builtin.BuiltinDialect.ModuleOp.create(&self.ctx, loc);
        const bool_type = try arith.getScalarType(&self.ctx, .bool);
        const i32_type = try arith.getScalarType(&self.ctx, .i32);
        const function = try func_dialect.FuncOp.create(&self.ctx, loc, "f", &.{bool_type}, &.{i32_type});
        try self.module.getBodyBlock().addOperation(function.op);
        const entry = function.getEntryBlock();

        const zero = try arith.ConstantOp.createInt(&self.ctx, loc, try arith.getIndexType(&self.ctx), 0);
        try entry.addOperation(zero.op);
        const cell_type = try memref.getMemrefType1D(&self.ctx, 1, i32_type, .host);
        const cell = try memref.AllocaOp.createStatic(&self.ctx, loc, cell_type);
        try entry.addOperation(cell.op);

        const if_op = try scf.IfOp.create(&self.ctx, loc, function.getArgument(0), &.{});
        try entry.addOperation(if_op.op);
        const then_block = if_op.getThenBlock();
        const seven = try arith.ConstantOp.createInt(&self.ctx, loc, i32_type, 7);
        try then_block.addOperation(seven.op);
        const branch_store = try memref.StoreOp.create(&self.ctx, loc, seven.getResult(), cell.getResult(), zero.getResult());
        try then_block.addOperation(branch_store.op);
        const then_yield = try scf.YieldOp.create(&self.ctx, loc, &.{});
        try then_block.addOperation(then_yield.op);
        const else_yield = try scf.YieldOp.create(&self.ctx, loc, &.{});
        try if_op.getElseBlock().?.addOperation(else_yield.op);

        const nine = try arith.ConstantOp.createInt(&self.ctx, loc, i32_type, 9);
        try entry.addOperation(nine.op);
        var returned = nine.getResult();
        if (after == .overwritten) {
            const store = try memref.StoreOp.create(&self.ctx, loc, nine.getResult(), cell.getResult(), zero.getResult());
            try entry.addOperation(store.op);
            var load = try memref.LoadOp.create(&self.ctx, loc, cell.getResult(), zero.getResult(), i32_type);
            try entry.addOperation(load.op);
            returned = load.getResult();
        }
        const ret = try func_dialect.ReturnOp.create(&self.ctx, loc, &.{returned});
        try entry.addOperation(ret.op);
        return self;
    }

    fn deinit(self: *BranchStore, allocator: std.mem.Allocator) void {
        self.ctx.deinit(allocator);
        allocator.destroy(self);
    }
};

fn expectBranchStoreDeclined(after: BranchStore.After) !void {
    const allocator = testing.allocator;
    var fixture = try BranchStore.init(allocator, after);
    defer fixture.deinit(allocator);
    try ir.verifyOperation(fixture.module.op, ir.verify.default_options);
    const before = try ir.dump.operationAlloc(allocator, fixture.module.op);
    defer allocator.free(before);

    var created = Created{};
    try testing.expect(!try promoteCounting(fixture.module.op, allocator, &created));

    const afterwards = try ir.dump.operationAlloc(allocator, fixture.module.op);
    defer allocator.free(afterwards);
    try testing.expectEqualStrings(before, afterwards);
    try testing.expectEqual(@as(usize, 0), created.operations);
    try testing.expectEqual(@as(usize, 0), created.regions_rebuilt);
    try ir.verifyOperation(fixture.module.op, ir.verify.default_options);
}
