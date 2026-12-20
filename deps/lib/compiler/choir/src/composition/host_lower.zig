const std = @import("std");
const ir = @import("core");
const bytecode = @import("bytecode");
const dialects = @import("dialects");
const composition = @import("root.zig");
const partitioner = composition.partitioner;

const Allocator = std.mem.Allocator;
const BuiltinDialect = dialects.BuiltinDialect;
const FuncDialect = dialects.FuncDialect;
const ArithDialect = dialects.ArithDialect;
const MemrefDialect = dialects.MemrefDialect;
const ScfDialect = dialects.ScfDialect;
const abi = composition.abi;

pub const LowerOptions = struct {
    staging_is_copied: bool = false,
    max_stack_temp_bytes: u64 = 65536,
};

pub const LowerError = error{
    OutOfMemory,
    InvalidHostProduct,
    MissingTensorBacking,
    UnsupportedMemrefElement,
    StackTempExceeded,
    UnloweredOpaqueValue,
};

const Backing = struct {
    memref: *ir.Value,
    byte_offset: *ir.Value,
    byte_size: u64,
};

pub const LoweredHost = struct {
    allocator: Allocator,
    module: *ir.Operation,
    decoded: []bytecode.DecodedModule,

    pub fn deinit(self: *LoweredHost) void {
        self.module.erase();
        for (self.decoded) |*item| item.deinit();
        self.allocator.free(self.decoded);
    }
};

pub fn lowerHostModule(
    allocator: Allocator,
    ctx: *ir.Context,
    checked: *const partitioner.CheckedProducts,
    options: LowerOptions,
) anyerror!LoweredHost {
    const linkage = checked.linkageData().data;
    const source_mod = checked.sourceModule();
    const rows = checked.productRows();
    const host_count = linkage.functions.len;
    if (rows.len < host_count) return LowerError.InvalidHostProduct;

    var takes_frame = std.StringHashMap(bool).init(allocator);
    defer takes_frame.deinit();
    for (linkage.functions) |fn_info| {
        try takes_frame.put(fn_info.symbol, fn_info.takes_frame);
    }

    var call_sites = std.StringHashMap(*const composition.SemanticCallSite).init(allocator);
    defer call_sites.deinit();
    for (source_mod.call_sites.items) |*site| {
        try call_sites.put(site.name, site);
    }

    const out_module = try BuiltinDialect.ModuleOp.create(ctx, .unknown);
    const out_body = out_module.getBodyBlock();

    var external_decls = std.StringHashMap(void).init(allocator);
    defer external_decls.deinit();
    var host_funcs: std.ArrayList(*ir.Operation) = .empty;
    defer host_funcs.deinit(allocator);

    const decoded_list = try allocator.alloc(bytecode.DecodedModule, host_count);
    var decoded_count: usize = 0;
    errdefer {
        out_module.op.erase();
        for (decoded_list[0..decoded_count]) |*item| item.deinit();
        allocator.free(decoded_list);
    }

    for (rows[0..host_count], 0..) |row, host_idx| {
        decoded_list[host_idx] = try bytecode.decodeModule(allocator, ctx, row.key.record.view().image);
        decoded_count += 1;
        const decoded = &decoded_list[host_idx];
        const mod_body = (BuiltinDialect.ModuleOp{ .op = decoded.module }).getBodyBlock();
        var next = mod_body.operations.head;
        while (next) |raw| {
            const op: *ir.Operation = @ptrCast(@alignCast(raw));
            next = op.next_op;
            const func_iface = op.interface(ir.interfaces.FunctionOpInterface) orelse {
                try op.moveToEnd(out_body);
                continue;
            };
            const name = ir.SymbolTable.getSymbolName(op) orelse return LowerError.InvalidHostProduct;
            if (func_iface.call(.hasBody, .{})) {
                try op.moveToEnd(out_body);
                try host_funcs.append(allocator, op);
            } else {
                if (takes_frame.contains(name) or call_sites.contains(name)) {
                    op.erase();
                } else if (!external_decls.contains(name)) {
                    try external_decls.put(name, {});
                    try op.moveToEnd(out_body);
                } else {
                    op.erase();
                }
            }
        }
        decoded.module.erase();
    }

    const u64_type = try ArithDialect.getScalarType(ctx, .u64);
    const i64_type = try ArithDialect.getScalarType(ctx, .i64);
    const i8_type = try ArithDialect.getScalarType(ctx, .i8);
    const index_type = try ArithDialect.getIndexType(ctx);
    const bytes_memref = try MemrefDialect.getMemrefTypeDynamic(ctx, i8_type, .host);

    var ctx_params = std.AutoHashMap(*ir.Operation, *ir.Value).init(allocator);
    defer ctx_params.deinit();

    for (host_funcs.items) |*fn_slot| {
        const old_op = fn_slot.*;
        const name = ir.SymbolTable.getSymbolName(old_op) orelse return LowerError.InvalidHostProduct;
        if (!(takes_frame.get(name) orelse false)) continue;
        const old_fn = FuncDialect.FuncOp{ .op = old_op };
        const old_args = old_fn.getArguments();
        const new_inputs = try allocator.alloc(ir.Type, old_args.len + 1);
        defer allocator.free(new_inputs);
        for (old_args, 0..) |arg, idx| new_inputs[idx] = arg.type;
        new_inputs[old_args.len] = u64_type;
        const visibility = ir.SymbolTable.getSymbolVisibility(old_op);
        const new_fn = try FuncDialect.FuncOp.create(ctx, old_op.location, name, new_inputs, old_fn.getResultTypes());
        try ir.SymbolTable.setSymbolVisibility(new_fn.op, visibility);
        try out_body.insertBefore(new_fn.op, old_op);
        const new_entry = new_fn.getEntryBlock();
        for (old_args, 0..) |arg, idx| {
            arg.replaceAllUsesWith(new_entry.arguments.items[idx]);
        }
        const old_entry = old_fn.getEntryBlock();
        var cur = old_entry.operations.head;
        while (cur) |raw| {
            const inner: *ir.Operation = @ptrCast(@alignCast(raw));
            cur = inner.next_op;
            try inner.moveToEnd(new_entry);
        }
        old_op.erase();
        fn_slot.* = new_fn.op;
        try ctx_params.put(new_fn.op, new_entry.arguments.items[old_args.len]);
    }

    var state = LowerState{
        .allocator = allocator,
        .ctx = ctx,
        .checked = checked,
        .source_mod = source_mod,
        .options = options,
        .takes_frame = &takes_frame,
        .call_sites = &call_sites,
        .u64_type = u64_type,
        .i64_type = i64_type,
        .i8_type = i8_type,
        .index_type = index_type,
        .bytes_memref = bytes_memref,
    };
    defer state.deinit();

    for (host_funcs.items) |fn_op| {
        try state.lowerFunction(fn_op, ctx_params.get(fn_op));
    }

    if (state.used_runtime_helpers) {
        if (ir.SymbolTable.lookupSymbolIn(out_module.op, abi.bind_slot_symbol) == null) {
            const decl = try FuncDialect.FuncOp.createDeclaration(
                ctx,
                .unknown,
                abi.bind_slot_symbol,
                &.{ bytes_memref, u64_type, bytes_memref, u64_type },
                &.{},
            );
            try out_body.addOperation(decl.op);
        }
        if (ir.SymbolTable.lookupSymbolIn(out_module.op, abi.invoke_slots_symbol) == null) {
            const decl = try FuncDialect.FuncOp.createDeclaration(
                ctx,
                .unknown,
                abi.invoke_slots_symbol,
                &.{ u64_type, u64_type, bytes_memref, u64_type },
                &.{i64_type},
            );
            try out_body.addOperation(decl.op);
        }
    }

    try ir.verifyOperation(out_module.op, ir.verify.default_options);
    return .{
        .allocator = allocator,
        .module = out_module.op,
        .decoded = decoded_list,
    };
}

const LowerState = struct {
    allocator: Allocator,
    ctx: *ir.Context,
    checked: *const partitioner.CheckedProducts,
    source_mod: *const composition.PartitionedModule,
    options: LowerOptions,
    takes_frame: *const std.StringHashMap(bool),
    call_sites: *const std.StringHashMap(*const composition.SemanticCallSite),
    u64_type: ir.Type,
    i64_type: ir.Type,
    i8_type: ir.Type,
    index_type: ir.Type,
    bytes_memref: ir.Type,
    used_runtime_helpers: bool = false,
    backings: std.AutoHashMapUnmanaged(*ir.Value, Backing) = .empty,
    fused_stores: std.AutoHashMapUnmanaged(*ir.Operation, void) = .empty,
    dead_ops: std.ArrayList(*ir.Operation) = .empty,
    fn_op: *ir.Operation = undefined,
    fn_entry: *ir.Block = undefined,
    ctx_arg: ?*ir.Value = null,

    fn deinit(self: *LowerState) void {
        self.backings.deinit(self.allocator);
        self.fused_stores.deinit(self.allocator);
        self.dead_ops.deinit(self.allocator);
    }

    fn lowerFunction(self: *LowerState, fn_op: *ir.Operation, ctx_arg: ?*ir.Value) anyerror!void {
        self.backings.clearRetainingCapacity();
        self.fused_stores.clearRetainingCapacity();
        self.dead_ops.clearRetainingCapacity();
        self.fn_op = fn_op;
        self.fn_entry = (FuncDialect.FuncOp{ .op = fn_op }).getEntryBlock();
        self.ctx_arg = ctx_arg;

        try self.lowerBlock(self.fn_entry);

        var idx = self.dead_ops.items.len;
        while (idx > 0) {
            idx -= 1;
            self.dead_ops.items[idx].erase();
        }
    }

    fn lowerBlock(self: *LowerState, block: *ir.Block) anyerror!void {
        var cur = block.operations.head;
        while (cur) |raw| {
            const op: *ir.Operation = @ptrCast(@alignCast(raw));
            if (std.mem.eql(u8, op.name.name, MemrefDialect.LoadTensorOp.operation_name)) {
                cur = op.next_op;
                try self.lowerLoadTensor(block, op);
            } else if (std.mem.eql(u8, op.name.name, FuncDialect.CallOp.operation_name)) {
                const outcome = try self.lowerCall(block, op);
                cur = outcome.next;
                if (outcome.handled) continue;
            } else if (std.mem.eql(u8, op.name.name, MemrefDialect.StoreTensorOp.operation_name)) {
                cur = op.next_op;
                try self.lowerStoreTensor(block, op);
                continue;
            } else {
                cur = op.next_op;
            }
            for (op.regions.items) |*region| {
                var blocks = region.getBlocks();
                while (blocks.next()) |nested| {
                    try self.lowerBlock(nested);
                }
            }
        }
    }

    fn lowerLoadTensor(self: *LowerState, block: *ir.Block, op: *ir.Operation) anyerror!void {
        const load = MemrefDialect.LoadTensorOp{ .op = op };
        const result = load.getResult();
        const byte_size = try self.typeByteSize(result.type);
        const elem_bytes = memrefElementBytes(load.getMemref().type) orelse return LowerError.UnsupportedMemrefElement;
        const byte_offset = try self.emitByteOffsetBefore(block, op, load.getIndex(), elem_bytes);

        if (self.loadNeedsSnapshot(block, op, load.getMemref(), result)) {
            const tmp = try self.allocEntryTempBytes(byte_size);
            const src_bytes = try self.emitAsBytesBefore(block, op, load.getMemref());
            const dst_bytes = try self.emitAsBytesBefore(block, op, tmp);
            const zero_u64 = try self.emitU64ConstBefore(block, op, 0);
            try self.emitCopyBytesBefore(block, op, src_bytes, byte_offset, dst_bytes, zero_u64, byte_size);
            try self.backings.put(self.allocator, result, .{
                .memref = tmp,
                .byte_offset = zero_u64,
                .byte_size = byte_size,
            });
        } else {
            try self.backings.put(self.allocator, result, .{
                .memref = load.getMemref(),
                .byte_offset = byte_offset,
                .byte_size = byte_size,
            });
        }
        try self.dead_ops.append(self.allocator, op);
    }

    fn loadNeedsSnapshot(self: *LowerState, block: *ir.Block, load_op: *ir.Operation, base_memref: *ir.Value, loaded_val: *ir.Value) bool {
        var last_same_block_use: ?*ir.Operation = null;
        var has_cross_block_use = false;
        var uses = loaded_val.useIterator();
        while (uses.next()) |use| {
            const user: *ir.Operation = @ptrCast(@alignCast(use.owner));
            if (user.getBlock() != block) {
                has_cross_block_use = true;
            } else {
                if (last_same_block_use) |prev| {
                    if (prev.isBeforeInBlock(user)) last_same_block_use = user;
                } else {
                    last_same_block_use = user;
                }
            }
        }
        if (has_cross_block_use) {
            return memrefMayBeWrittenInOp(self.fn_op, base_memref);
        }
        const limit = last_same_block_use orelse return false;
        var scan = load_op.next_op;
        while (scan) |raw| {
            const mid: *ir.Operation = @ptrCast(@alignCast(raw));
            if (mid == limit) break;
            if (opMayWriteMemref(mid, base_memref)) return true;
            scan = mid.next_op;
        }
        return false;
    }

    const CallOutcome = struct {
        handled: bool,
        next: ?*anyopaque,
    };

    fn lowerCall(self: *LowerState, block: *ir.Block, op: *ir.Operation) anyerror!CallOutcome {
        const call = FuncDialect.CallOp{ .op = op };
        const callee = call.getCallee() orelse return .{ .handled = false, .next = op.next_op };
        if (self.call_sites.get(callee)) |site| {
            try self.lowerGeneratedArrayCall(block, op, site);
            return .{ .handled = true, .next = op.next_op };
        }
        if (self.takes_frame.get(callee) orelse false) {
            const next_op = op.next_op;
            const ctx_val = self.ctx_arg orelse return LowerError.InvalidHostProduct;
            const old_operands = call.getOperands();
            const new_operands = try self.allocator.alloc(*ir.Value, old_operands.len + 1);
            defer self.allocator.free(new_operands);
            @memcpy(new_operands[0..old_operands.len], old_operands);
            new_operands[old_operands.len] = ctx_val;
            const replacement = try FuncDialect.CallOp.create(self.ctx, op.location, callee, new_operands, op.getResultTypes());
            try block.insertBefore(replacement.op, op);
            for (0..op.getNumResults()) |idx| {
                op.getResult(idx).?.replaceAllUsesWith(replacement.op.getResult(idx).?);
            }
            op.erase();
            return .{ .handled = true, .next = next_op };
        }
        return .{ .handled = false, .next = op.next_op };
    }

    fn lowerGeneratedArrayCall(
        self: *LowerState,
        block: *ir.Block,
        call_op: *ir.Operation,
        site: *const composition.SemanticCallSite,
    ) anyerror!void {
        const ctx_val = self.ctx_arg orelse return LowerError.InvalidHostProduct;
        const call = FuncDialect.CallOp{ .op = call_op };
        const operands = call.getOperands();
        if (operands.len != site.inputs.len or call_op.getNumResults() != site.outputs.len) {
            return LowerError.InvalidHostProduct;
        }
        self.used_runtime_helpers = true;
        const total_slots = site.inputs.len + site.outputs.len;

        const slots_type = try MemrefDialect.getMemrefType1D(self.ctx, @max(total_slots, 1), self.u64_type, .host);
        const slots_alloca = try MemrefDialect.AllocaOp.createStatic(self.ctx, .unknown, slots_type);
        try self.insertAtEntryStart(slots_alloca.op);
        const slots_bytes_op = try MemrefDialect.AsBytesOp.create(self.ctx, .unknown, slots_alloca.getResult(), self.bytes_memref);
        try self.insertAfterInEntry(slots_bytes_op.op, slots_alloca.op);
        const slots_bytes = slots_bytes_op.getResult();

        var input_memrefs: std.ArrayList(*ir.Value) = .empty;
        defer input_memrefs.deinit(self.allocator);
        for (operands, 0..) |operand_val, idx| {
            const backing = self.backings.get(operand_val) orelse return LowerError.MissingTensorBacking;
            try input_memrefs.append(self.allocator, backing.memref);
            const buf_bytes = try self.emitAsBytesBefore(block, call_op, backing.memref);
            const slot_idx = try self.emitU64ConstBefore(block, call_op, idx);
            const bind = try FuncDialect.CallOp.create(
                self.ctx,
                .unknown,
                abi.bind_slot_symbol,
                &.{ slots_bytes, slot_idx, buf_bytes, backing.byte_offset },
                &.{},
            );
            try block.insertBefore(bind.op, call_op);
        }

        var fused_output_memrefs: std.ArrayList(*ir.Value) = .empty;
        defer fused_output_memrefs.deinit(self.allocator);
        for (site.outputs, 0..) |port, out_idx| {
            const result_val = call_op.getResult(out_idx).?;
            const boundary = self.source_mod.boundary(port.boundary) orelse return LowerError.InvalidHostProduct;
            const view = boundary.tensor() orelse return LowerError.InvalidHostProduct;
            const slot_idx = try self.emitU64ConstBefore(block, call_op, site.inputs.len + out_idx);

            if (try self.tryFuseOutputStore(block, call_op, result_val, input_memrefs.items, fused_output_memrefs.items)) |store_op| {
                const store = MemrefDialect.StoreTensorOp{ .op = store_op };
                const elem_bytes = memrefElementBytes(store.getMemref().type) orelse return LowerError.UnsupportedMemrefElement;
                const dst_offset = try self.emitByteOffsetBefore(block, call_op, store.getIndex(), elem_bytes);
                const dst_bytes = try self.emitAsBytesBefore(block, call_op, store.getMemref());
                const bind = try FuncDialect.CallOp.create(
                    self.ctx,
                    .unknown,
                    abi.bind_slot_symbol,
                    &.{ slots_bytes, slot_idx, dst_bytes, dst_offset },
                    &.{},
                );
                try block.insertBefore(bind.op, call_op);
                try self.fused_stores.put(self.allocator, store_op, {});
                try fused_output_memrefs.append(self.allocator, store.getMemref());
            } else {
                const tmp = try self.allocEntryTempBytes(view.byte_size);
                const tmp_bytes = try self.emitAsBytesBefore(block, call_op, tmp);
                const zero_u64 = try self.emitU64ConstBefore(block, call_op, 0);
                const bind = try FuncDialect.CallOp.create(
                    self.ctx,
                    .unknown,
                    abi.bind_slot_symbol,
                    &.{ slots_bytes, slot_idx, tmp_bytes, zero_u64 },
                    &.{},
                );
                try block.insertBefore(bind.op, call_op);
                try self.backings.put(self.allocator, result_val, .{
                    .memref = tmp,
                    .byte_offset = zero_u64,
                    .byte_size = view.byte_size,
                });
            }
        }

        const site_id_val = try self.emitU64ConstBefore(block, call_op, site.id.value);
        const count_val = try self.emitU64ConstBefore(block, call_op, total_slots);
        const invoke = try FuncDialect.CallOp.create(
            self.ctx,
            .unknown,
            abi.invoke_slots_symbol,
            &.{ ctx_val, site_id_val, slots_bytes, count_val },
            &.{self.i64_type},
        );
        try block.insertBefore(invoke.op, call_op);
        try self.dead_ops.append(self.allocator, call_op);
    }

    fn tryFuseOutputStore(
        self: *LowerState,
        block: *ir.Block,
        call_op: *ir.Operation,
        result_val: *ir.Value,
        input_memrefs: []const *ir.Value,
        other_output_memrefs: []const *ir.Value,
    ) anyerror!?*ir.Operation {
        var uses = result_val.useIterator();
        const first_use = uses.next() orelse return null;
        if (uses.next() != null) return null;
        const user: *ir.Operation = @ptrCast(@alignCast(first_use.owner));
        if (user.getBlock() != block) return null;
        if (!std.mem.eql(u8, user.name.name, MemrefDialect.StoreTensorOp.operation_name)) return null;
        const store = MemrefDialect.StoreTensorOp{ .op = user };
        if (store.getValue() != result_val) return null;

        if (!self.options.staging_is_copied) {
            for (input_memrefs) |in_m| {
                if (in_m == store.getMemref()) return null;
            }
            for (other_output_memrefs) |out_m| {
                if (out_m == store.getMemref()) return null;
            }
        }

        var gap_pure: std.ArrayList(*ir.Operation) = .empty;
        defer gap_pure.deinit(self.allocator);
        var scan = call_op.next_op;
        while (scan) |raw| {
            const mid: *ir.Operation = @ptrCast(@alignCast(raw));
            if (mid == user) break;
            if (std.mem.eql(u8, mid.name.name, MemrefDialect.StoreTensorOp.operation_name)) {
                const other_store = MemrefDialect.StoreTensorOp{ .op = mid };
                if (other_store.getValue().getDefiningOp() != @as(?*anyopaque, call_op)) return null;
            } else if (isPureOp(mid) and !opDependsOnOp(mid, call_op)) {
                try gap_pure.append(self.allocator, mid);
            } else {
                return null;
            }
            scan = mid.next_op;
        }
        if (scan == null) return null;

        for (gap_pure.items) |pure_op| {
            var operands_ready = true;
            for (pure_op.operands.items) |operand| {
                if (operand.value.getDefiningOp()) |def_raw| {
                    const def_op: *ir.Operation = @ptrCast(@alignCast(def_raw));
                    if (def_op.getBlock() == block and !def_op.isBeforeInBlock(call_op)) {
                        operands_ready = false;
                        break;
                    }
                }
            }
            if (operands_ready) try pure_op.moveBefore(call_op);
        }

        for ([_]*ir.Value{ store.getMemref(), store.getIndex() }) |val| {
            if (val.getDefiningOp()) |def_raw| {
                const def_op: *ir.Operation = @ptrCast(@alignCast(def_raw));
                if (def_op.getBlock() == block and !def_op.isBeforeInBlock(call_op)) {
                    return null;
                }
            }
        }
        return user;
    }

    fn lowerStoreTensor(self: *LowerState, block: *ir.Block, op: *ir.Operation) anyerror!void {
        if (self.fused_stores.contains(op)) {
            op.erase();
            return;
        }
        const store = MemrefDialect.StoreTensorOp{ .op = op };
        const backing = self.backings.get(store.getValue()) orelse return LowerError.MissingTensorBacking;
        const elem_bytes = memrefElementBytes(store.getMemref().type) orelse return LowerError.UnsupportedMemrefElement;
        const dst_offset = try self.emitByteOffsetBefore(block, op, store.getIndex(), elem_bytes);
        const src_bytes = try self.emitAsBytesBefore(block, op, backing.memref);
        const dst_bytes = try self.emitAsBytesBefore(block, op, store.getMemref());
        try self.emitCopyBytesBefore(block, op, src_bytes, backing.byte_offset, dst_bytes, dst_offset, backing.byte_size);
        op.erase();
    }

    fn allocEntryTempBytes(self: *LowerState, byte_size: u64) anyerror!*ir.Value {
        if (byte_size > self.options.max_stack_temp_bytes) return LowerError.StackTempExceeded;
        const words = (byte_size + 7) / 8;
        const tmp_type = try MemrefDialect.getMemrefType1D(self.ctx, @max(words, 1), self.u64_type, .host);
        const alloca = try MemrefDialect.AllocaOp.createStatic(self.ctx, .unknown, tmp_type);
        try self.insertAtEntryStart(alloca.op);
        return alloca.getResult();
    }

    fn insertAtEntryStart(self: *LowerState, op: *ir.Operation) anyerror!void {
        if (self.fn_entry.operations.head) |head| {
            const first: *ir.Operation = @ptrCast(@alignCast(head));
            try self.fn_entry.insertBefore(op, first);
        } else {
            try self.fn_entry.addOperation(op);
        }
    }

    fn insertAfterInEntry(self: *LowerState, op: *ir.Operation, anchor: *ir.Operation) anyerror!void {
        if (anchor.next_op) |next_raw| {
            const next_op: *ir.Operation = @ptrCast(@alignCast(next_raw));
            try self.fn_entry.insertBefore(op, next_op);
        } else {
            try self.fn_entry.addOperation(op);
        }
    }

    fn emitU64ConstBefore(self: *LowerState, block: *ir.Block, anchor: *ir.Operation, value: u64) anyerror!*ir.Value {
        const c = try ArithDialect.ConstantOp.createInt(self.ctx, .unknown, self.u64_type, @bitCast(value));
        try block.insertBefore(c.op, anchor);
        return c.getResult();
    }

    fn emitIndexConstBefore(self: *LowerState, block: *ir.Block, anchor: *ir.Operation, value: u64) anyerror!*ir.Value {
        const c = try ArithDialect.ConstantOp.createInt(self.ctx, .unknown, self.index_type, @bitCast(value));
        try block.insertBefore(c.op, anchor);
        return c.getResult();
    }

    fn emitAsBytesBefore(self: *LowerState, block: *ir.Block, anchor: *ir.Operation, mem: *ir.Value) anyerror!*ir.Value {
        if (mem.type.eql(self.bytes_memref)) return mem;
        const cast = try MemrefDialect.AsBytesOp.create(self.ctx, .unknown, mem, self.bytes_memref);
        try block.insertBefore(cast.op, anchor);
        return cast.getResult();
    }

    fn emitByteOffsetBefore(
        self: *LowerState,
        block: *ir.Block,
        anchor: *ir.Operation,
        index_val: *ir.Value,
        elem_bytes: u64,
    ) anyerror!*ir.Value {
        var as_u64 = index_val;
        if (!index_val.type.eql(self.u64_type)) {
            const cast = try ArithDialect.CastOp.create(self.ctx, .unknown, index_val, self.u64_type);
            try block.insertBefore(cast.op, anchor);
            as_u64 = cast.getResult();
        }
        if (elem_bytes == 1) return as_u64;
        const scale = try self.emitU64ConstBefore(block, anchor, elem_bytes);
        const mul = try ArithDialect.MulOp.create(self.ctx, .unknown, as_u64, scale);
        try block.insertBefore(mul.op, anchor);
        return mul.getResult();
    }

    fn emitCopyBytesBefore(
        self: *LowerState,
        block: *ir.Block,
        anchor: *ir.Operation,
        src_bytes: *ir.Value,
        src_byte_offset: *ir.Value,
        dst_bytes: *ir.Value,
        dst_byte_offset: *ir.Value,
        byte_size: u64,
    ) anyerror!void {
        if (byte_size == 0) return;
        const src_idx = try ArithDialect.CastOp.create(self.ctx, .unknown, src_byte_offset, self.index_type);
        try block.insertBefore(src_idx.op, anchor);
        const dst_idx = try ArithDialect.CastOp.create(self.ctx, .unknown, dst_byte_offset, self.index_type);
        try block.insertBefore(dst_idx.op, anchor);
        const zero = try self.emitIndexConstBefore(block, anchor, 0);
        const upper = try self.emitIndexConstBefore(block, anchor, byte_size);
        const one = try self.emitIndexConstBefore(block, anchor, 1);
        const loop = try ScfDialect.ForOp.create(self.ctx, .unknown, zero, upper, one, &.{}, &.{});
        try block.insertBefore(loop.op, anchor);
        const body = loop.getBodyBlock();
        const iv = loop.getInductionVar();
        const r_at = try ArithDialect.AddOp.create(self.ctx, .unknown, src_idx.getResult(), iv);
        try body.addOperation(r_at.op);
        const w_at = try ArithDialect.AddOp.create(self.ctx, .unknown, dst_idx.getResult(), iv);
        try body.addOperation(w_at.op);
        const loaded = try MemrefDialect.LoadOp.create(self.ctx, .unknown, src_bytes, r_at.getResult(), self.i8_type);
        try body.addOperation(loaded.op);
        const stored = try MemrefDialect.StoreOp.create(self.ctx, .unknown, loaded.getResult(), dst_bytes, w_at.getResult());
        try body.addOperation(stored.op);
        const yield = try ScfDialect.YieldOp.create(self.ctx, .unknown, &.{});
        try body.addOperation(yield.op);
    }

    fn typeByteSize(self: *LowerState, ty: ir.Type) anyerror!u64 {
        var dimensions: partitioner.Dimensions = undefined;
        for (self.checked.request().routes) |route| {
            if (route.kind != .array) continue;
            switch (route.crossing(ty, &dimensions)) {
                .value => |view| return view.byte_size,
                else => {},
            }
        }
        return LowerError.UnloweredOpaqueValue;
    }
};

fn memrefElementBytes(ty: ir.Type) ?u64 {
    const name = ty.getDialectTypeName() orelse return null;
    if (!std.mem.eql(u8, name, MemrefDialect.name)) return null;
    const key = ty.getDialectParamKey() orelse return null;
    const params = MemrefDialect.parseMemrefParams(key) orelse return null;
    const elem = if (std.mem.startsWith(u8, params.element_type_name, "arith."))
        params.element_type_name["arith.".len..]
    else
        params.element_type_name;
    if (std.mem.eql(u8, elem, "bool") or std.mem.eql(u8, elem, "i8") or std.mem.eql(u8, elem, "u8")) return 1;
    if (std.mem.eql(u8, elem, "i16") or std.mem.eql(u8, elem, "u16") or std.mem.eql(u8, elem, "f16") or std.mem.eql(u8, elem, "bf16")) return 2;
    if (std.mem.eql(u8, elem, "i32") or std.mem.eql(u8, elem, "u32") or std.mem.eql(u8, elem, "f32")) return 4;
    if (std.mem.eql(u8, elem, "i64") or std.mem.eql(u8, elem, "u64") or std.mem.eql(u8, elem, "f64") or std.mem.eql(u8, elem, "index")) return 8;
    return null;
}

fn isPureOp(op: *ir.Operation) bool {
    if (op.getNumRegions() != 0) return false;
    if (op.hasTrait("is_terminator")) return false;
    if (op.hasInterface(ir.interfaces.CallOpInterface)) return false;
    return std.mem.eql(u8, op.name.getDialectNamespace(), "arith");
}

fn opDependsOnOp(op: *const ir.Operation, producer: *const ir.Operation) bool {
    for (op.operands.items) |operand| {
        if (operand.value.getDefiningOp() == @as(?*const anyopaque, producer)) return true;
    }
    return false;
}

fn opMayWriteMemref(op: *ir.Operation, target: *ir.Value) bool {
    if (std.mem.eql(u8, op.name.name, MemrefDialect.StoreOp.operation_name)) {
        const s = MemrefDialect.StoreOp{ .op = op };
        return s.getMemref() == target or s.getMemref().getDefiningOp() != null;
    }
    if (std.mem.eql(u8, op.name.name, MemrefDialect.StoreTensorOp.operation_name)) {
        const s = MemrefDialect.StoreTensorOp{ .op = op };
        return s.getMemref() == target or s.getMemref().getDefiningOp() != null;
    }
    if (op.hasInterface(ir.interfaces.CallOpInterface)) return true;
    if (op.getNumRegions() != 0) return memrefMayBeWrittenInOp(op, target);
    return false;
}

fn memrefMayBeWrittenInOp(root: *ir.Operation, target: *ir.Value) bool {
    for (root.regions.items) |*region| {
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            var ops = block.getOperations();
            while (ops.next()) |op| {
                if (opMayWriteMemref(op, target)) return true;
            }
        }
    }
    return false;
}

const TestFixture = struct {
    const tensor_type_name = "fixture.tensor";

    fn selects(op: *const ir.Operation) bool {
        return std.mem.startsWith(u8, op.name.name, "fixture.");
    }

    fn contains(_: *const ir.Operation) ?[]const u8 {
        return null;
    }

    fn crossing(ty: ir.Type, dims: *partitioner.Dimensions) partitioner.Crossing {
        const name = ty.getDialectTypeName() orelse return .none;
        if (!std.mem.eql(u8, name, tensor_type_name)) return partitioner.host.crossing(ty, dims);
        dims[0] = 4;
        return .{ .value = .{ .dtype = .f64, .dimensions = dims[0..1], .byte_size = 32 } };
    }

    const array_route = partitioner.Route{
        .pipeline = .{ .name = "fixture.host_lower", .version = 1 },
        .product_stage = "fixture.array",
        .kind = .array,
        .selects = selects,
        .contains = contains,
        .crossing = crossing,
        .value_law = true,
    };

    const routes = [_]partitioner.Route{ partitioner.host.route, array_route };

    fn register(ctx: *ir.Context) anyerror!void {
        try ir.dialects.loadDialectSpec(ctx, BuiltinDialect.spec);
        try ir.dialects.loadDialectSpec(ctx, FuncDialect.spec);
        try ir.dialects.loadDialectSpec(ctx, dialects.arith.spec);
        try ir.dialects.loadDialectSpec(ctx, MemrefDialect.spec);
        try ir.dialects.loadDialectSpec(ctx, ScfDialect.spec);
        try ir.dialects.loadDialectSpec(ctx, .{ .name = "fixture", .types = &.{ir.dialects.typeName(tensor_type_name)} });
        _ = try ctx.registerOperation("fixture.scale", .{});
        try ctx.registerOperationInterface("fixture.scale", ir.interfaces.effects.EffectOpInterface.entryFor(.{
            .complete = true,
            .facts = &.{.{ .result = .{ .index = 0, .ownership = .none } }},
        }));
    }
};
