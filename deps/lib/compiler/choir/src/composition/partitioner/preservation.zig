const std = @import("std");
const ir = @import("core");
const bytecode = @import("bytecode");
const dialects = @import("dialects");
const composition = @import("../root.zig");
const api = @import("root.zig");
const construct = @import("construct.zig");
const effects = ir.interfaces.effects;
const func = dialects.FuncDialect;
const builtin_dialect = dialects.BuiltinDialect;
const Allocator = std.mem.Allocator;
const State = construct.State;

const Tree = struct {
    operations: std.ArrayList(*ir.Operation) = .empty,
    blocks: std.ArrayList(*ir.Block) = .empty,
    a: Allocator,
    work: *ir.revision.Work,

    fn visit(self: *Tree, op: *ir.Operation) !ir.WalkResult {
        try self.work.charge(1);
        try self.operations.append(self.a, op);
        for (op.regions.items) |*region| {
            var blocks = region.getBlocks();
            while (blocks.next()) |block| try self.blocks.append(self.a, block);
        }
        return .advance;
    }
};

fn collect(a: Allocator, root: *ir.Operation, work: *ir.revision.Work) !Tree {
    var tree = Tree{ .a = a, .work = work };
    _ = try root.walk(.{ .order = .pre_order }, &tree, Tree.visit);
    return tree;
}

const Generated = struct {
    call: *ir.Operation,
    function: *ir.Operation,
    terminator: *ir.Operation,
    entry: *ir.Block,
};

const Witness = struct {
    s: *const State,
    a: Allocator,
    work: *ir.revision.Work,
    diagnostic: *?api.Refusal,
    modules: []*ir.Operation,
    source: Tree,
    source_ordinals: std.AutoHashMapUnmanaged(*const ir.Operation, u32) = .empty,
    translated: std.AutoHashMapUnmanaged(*const ir.Operation, *ir.Operation) = .empty,
    images: []*ir.Operation,
    ordinals: std.AutoHashMapUnmanaged(*const ir.Operation, u32) = .empty,
    block_ordinals: std.AutoHashMapUnmanaged(*const ir.Block, u32) = .empty,
    block_images: []?*ir.Block,
    generated: []Generated,
    calls: std.AutoHashMapUnmanaged(*const ir.Operation, u32) = .empty,
    entries: std.AutoHashMapUnmanaged(*const ir.Block, u32) = .empty,
    folded: []?effects.Facts,

    fn violated(self: *Witness, reason: []const u8, ordinal: ?u32) error{PartitionRefused} {
        self.diagnostic.* = .{ .code = .PreservationViolated, .reason = reason, .operation = ordinal };
        return error.PartitionRefused;
    }
    fn hostCount(self: *const Witness) usize {
        return self.s.linkage.?.data.functions.len;
    }
    fn arrayCount(self: *const Witness) usize {
        return self.s.certificate.generated_calls.len;
    }

    fn bindImages(self: *Witness) !void {
        try self.translate();
        const rows = self.s.certificate.operations;
        if (rows.len != self.source.operations.items.len) return self.violated("certificate operation count", null);
        try self.ordinals.ensureTotalCapacity(self.a, @intCast(rows.len));
        try self.source_ordinals.ensureTotalCapacity(self.a, @intCast(rows.len));
        for (rows, self.source.operations.items, 0..) |row, original, i| {
            try self.work.charge(1 + original.name.name.len);
            if (row.source != i) return self.violated("certificate source ordinal", @intCast(i));
            self.source_ordinals.putAssumeCapacity(original, @intCast(i));
            const image = self.translated.get(row.operation) orelse return self.violated("certificate names no product operation", @intCast(i));
            const slot = self.ordinals.getOrPutAssumeCapacity(image);
            if (slot.found_existing) return self.violated("certificate maps two operations together", @intCast(i));
            slot.value_ptr.* = @intCast(i);
            if (!std.mem.eql(u8, image.name.name, original.name.name)) return self.violated("certificate operation name", @intCast(i));
            self.images[i] = image;
        }
        if (self.images[0] != self.modules[0]) return self.violated("first host product is not the source module", 0);
        try self.block_ordinals.ensureTotalCapacity(self.a, @intCast(self.source.blocks.items.len));
        var next: u32 = 0;
        for (self.source.operations.items, self.images, 0..) |original, image, i| {
            if (original.regions.items.len != image.regions.items.len) return self.violated("region count", @intCast(i));
            for (original.regions.items, image.regions.items) |*left, *right| {
                if (left.blocks.size != right.blocks.size) return self.violated("block count", @intCast(i));
                var blocks = right.getBlocks();
                while (blocks.next()) |block| : (next += 1) {
                    try self.work.charge(1);
                    self.block_ordinals.putAssumeCapacity(block, next);
                    self.block_images[next] = block;
                }
            }
        }
    }

    fn translate(self: *Witness) !void {
        for (self.s.products, self.modules, 0..) |row, module, i| {
            const left = try collect(self.a, @constCast(row.module), self.work);
            const right = try collect(self.a, module, self.work);
            if (left.operations.items.len != right.operations.items.len) return self.violated("decoded product shape", @intCast(i));
            try self.translated.ensureUnusedCapacity(self.a, @intCast(left.operations.items.len));
            for (left.operations.items, right.operations.items) |first, second| {
                try self.work.charge(first.name.name.len + 1);
                if (!std.mem.eql(u8, first.name.name, second.name.name)) return self.violated("decoded product operation", @intCast(i));
                self.translated.putAssumeCapacity(first, second);
            }
        }
    }

    fn bindGenerated(self: *Witness) !void {
        const F = self.hostCount();
        const P = self.arrayCount();
        if (self.s.products.len != F + P) return self.violated("product count", null);
        if (self.s.module.call_sites.items.len != P) return self.violated("call-site count", null);
        for (self.s.certificate.generated_calls, 0..) |row, p| {
            try self.work.charge(1);
            const call = self.translated.get(row.operation) orelse return self.violated("generated call is not in a product", null);
            if (self.ordinals.contains(call)) return self.violated("generated call is a source operation", null);
            if (!std.mem.eql(u8, call.name.name, func.CallOp.operation_name)) return self.violated("generated call is not a call", null);
            const array = self.s.products[F + p];
            const callee = call.interface(ir.interfaces.CallOpInterface).?.call(.getCalleeSymbol, .{}) orelse
                return self.violated("generated call has no callee", null);
            if (!std.mem.eql(u8, callee, array.plan.export_symbol)) return self.violated("generated call targets another product", null);
            if (row.function >= F) return self.violated("generated call owner", null);
            if (self.productRoot(call) != self.modules[row.function]) return self.violated("generated call is outside its host product", null);
            const site = self.s.module.call_sites.items[p];
            if (site.caller.value != self.s.products[row.function].partition.value or site.callee.value != array.partition.value) {
                return self.violated("call-site owner", null);
            }
            const module = self.modules[F + p];
            const function = self.arrayFunction(module, array.plan.export_symbol) orelse return self.violated("array product has no unique definition", null);
            const interface = function.interface(ir.interfaces.FunctionOpInterface).?;
            const region = function.getRegion(0) orelse return self.violated("array function has no body", null);
            if (region.blocks.size != 1) return self.violated("array function has several blocks", null);
            const entry = interface.call(.getEntryBlock, .{}).?;
            const terminator: *ir.Operation = @ptrCast(@alignCast(entry.getTerminator() orelse return self.violated("array function has no terminator", null)));
            if (!std.mem.eql(u8, terminator.name.name, func.ReturnOp.operation_name) or self.ordinals.contains(terminator)) {
                return self.violated("array function terminator", null);
            }
            const partition = self.s.module.partition(array.partition) orelse return self.violated("array partition", null);
            if (entry.arguments.items.len != partition.inputs.len or call.getNumOperands() != partition.inputs.len or
                terminator.getNumOperands() != partition.outputs.len or call.getNumResults() != partition.outputs.len)
            {
                return self.violated("array signature differs from its ports", null);
            }
            for (0..partition.inputs.len) |i| {
                if (!entry.getArgument(i).?.type.eql(call.getOperand(@intCast(i)).?.type)) return self.violated("array input type", null);
            }
            for (0..partition.outputs.len) |i| {
                if (!terminator.getOperand(@intCast(i)).?.type.eql(call.getResult(@intCast(i)).?.type)) return self.violated("array output type", null);
            }
            var body = entry.getOperations();
            while (body.next()) |op| {
                if (op == terminator) continue;
                if (!self.ordinals.contains(op)) return self.violated("array function holds an unmapped operation", null);
                try self.admitted(op, partition.pipeline);
            }
            self.generated[p] = .{ .call = call, .function = function, .terminator = terminator, .entry = entry };
            try self.calls.put(self.a, call, @intCast(p));
            try self.entries.put(self.a, entry, @intCast(p));
        }
    }

    fn admitted(self: *Witness, root: *ir.Operation, pipeline: anytype) !void {
        for (self.s.analysis.configuration().routes) |route| {
            if (route.kind != .array or !route.pipeline.eql(pipeline)) continue;
            if (!try route.matches(root, self.work)) return self.violated("array operation is outside its route", self.ordinals.get(root));
            const Admit = struct {
                witness: *Witness,
                route: api.Route,
                fn visit(context: *@This(), op: *ir.Operation) !ir.WalkResult {
                    if (try context.route.admit(op, context.witness.work) != null) {
                        return context.witness.violated("array route refuses this operation", context.witness.ordinals.get(op));
                    }
                    return .advance;
                }
            };
            var admit = Admit{ .witness = self, .route = route };
            _ = try root.walk(.{ .order = .pre_order }, &admit, Admit.visit);
            return;
        }
        return self.violated("array product names no array route", self.ordinals.get(root));
    }

    fn productRoot(self: *Witness, op: *ir.Operation) ?*ir.Operation {
        var current = op;
        for (0..self.s.analysis.capacity().max_depth + 2) |_| {
            current = current.getParentOp() orelse return current;
        }
        return null;
    }

    fn arrayFunction(self: *Witness, module: *ir.Operation, symbol: []const u8) ?*ir.Operation {
        var found: ?*ir.Operation = null;
        var ops = (builtin_dialect.ModuleOp{ .op = module }).getBodyBlock().getOperations();
        while (ops.next()) |op| {
            const function = op.interface(ir.interfaces.FunctionOpInterface) orelse return null;
            if (!function.call(.hasBody, .{})) continue;
            const name = ir.SymbolTable.getSymbolName(op) orelse return null;
            if (found != null or !std.mem.eql(u8, name, symbol) or self.ordinals.contains(op)) return null;
            found = op;
        }
        return found;
    }

    fn keyOf(self: *Witness, value: *ir.Value) !api.ValueKey {
        var current = value;
        for (0..2 * self.arrayCount() + 2) |_| {
            try self.work.charge(1);
            switch (current.kind) {
                .op_result => |result| {
                    const op: *const ir.Operation = @ptrCast(@alignCast(result.owner));
                    if (self.ordinals.get(op)) |ordinal| return .{ .owner = ordinal, .index = result.result_number, .kind = .result };
                    const p = self.calls.get(op) orelse return self.violated("value has no source definition", null);
                    current = self.generated[p].terminator.getOperand(result.result_number).?;
                },
                .block_argument => |argument| {
                    const block: *const ir.Block = @ptrCast(@alignCast(argument.owner));
                    if (self.block_ordinals.get(block)) |ordinal| return .{ .owner = ordinal, .index = argument.arg_number, .kind = .argument };
                    const p = self.entries.get(block) orelse return self.violated("argument has no source block", null);
                    current = self.generated[p].call.getOperand(argument.arg_number).?;
                },
            }
        }
        return self.violated("product values form a cycle", null);
    }

    fn sourceValue(self: *Witness, key: api.ValueKey) !*ir.Value {
        return switch (key.kind) {
            .result => blk: {
                if (key.owner >= self.source.operations.items.len) return self.violated("boundary owner", null);
                break :blk self.source.operations.items[key.owner].getResult(key.index) orelse
                    return self.violated("boundary result", key.owner);
            },
            .argument => blk: {
                if (key.owner >= self.source.blocks.items.len) return self.violated("boundary block", null);
                break :blk self.source.blocks.items[key.owner].getArgument(key.index) orelse
                    return self.violated("boundary argument", null);
            },
        };
    }

    fn boundaryKey(self: *Witness, id: composition.BoundaryId) !api.ValueKey {
        const keys = self.s.certificate.boundaries;
        if (id.value == 0 or id.value > keys.len) return self.violated("boundary identity", null);
        return keys[id.value - 1];
    }

    fn portIs(self: *Witness, port: composition.Port, value: *ir.Value) !void {
        const key = try self.keyOf(value);
        if (!std.meta.eql(key, try self.boundaryKey(port.boundary))) return self.violated("port names another value", null);
    }

    fn checkBoundaries(self: *Witness) !void {
        const keys = self.s.certificate.boundaries;
        if (keys.len != self.s.module.boundaries.items.len) return self.violated("boundary count", null);
        for (self.s.module.boundaries.items, keys) |boundary, key| {
            try self.work.charge(1);
            const value = try self.sourceValue(key);
            var dimensions: api.Dimensions = undefined;
            const crossing = try construct.crossingPort(self.s.analysis, value.type, self.work, self.diagnostic, &dimensions);
            if (boundary.value != .tensor or !boundary.value.tensor.eql(crossing.view)) return self.violated("boundary view differs from its source type", null);
        }
    }

    fn checkPublished(self: *Witness) !void {
        const items = self.s.module.partitions.items;
        const F = self.hostCount();
        const effect = try self.a.alloc(composition.source.partition.Effect, items.len);
        @memset(effect, .none);
        for (self.s.certificate.operations) |row| {
            try self.work.charge(1);
            const op = self.source.operations.items[row.source];
            if (row.partition.value == 0 or !api.declarations.publishesEffect(op)) continue;
            const slot = &effect[row.partition.value - 1];
            slot.* = api.declarations.joinEffect(slot.*, api.declarations.effectOf(try self.factsOf(row.source)));
        }
        for (self.s.certificate.generated_calls) |call| {
            const slot = &effect[call.function];
            slot.* = api.declarations.joinEffect(slot.*, effect[F + call.partition]);
        }
        for (items, effect, 0..) |partition, expected, index| {
            try self.work.charge(1);
            if (partition.effect != expected) return self.violated("partition effect", null);
            const operation = if (index < F)
                self.s.certificate.functions[index].operation
            else
                self.s.analysis.partitions()[index - F].first;
            const position = construct.provenance(self.s.analysis.sourceOperation(operation).location, partition.provenance.symbol);
            if (!std.mem.eql(u8, position.path, partition.provenance.path) or
                position.line != partition.provenance.line or
                position.column != partition.provenance.column)
                return self.violated("partition provenance", null);
        }
    }

    fn checkPorts(self: *Witness) !void {
        const F = self.hostCount();
        const items = self.s.module.partitions.items;
        if (items.len != F + self.arrayCount()) return self.violated("partition count", null);
        for (self.generated, self.s.module.call_sites.items, 0..) |row, site, p| {
            const partition = items[F + p];
            if (site.inputs.len != partition.inputs.len or site.outputs.len != partition.outputs.len) return self.violated("call-site ports", null);
            for (partition.inputs, site.inputs, 0..) |port, other, i| {
                try self.work.charge(1);
                if (port.boundary.value != other.boundary.value) return self.violated("call-site input", null);
                try self.portIs(port, row.call.getOperand(@intCast(i)).?);
            }
            for (partition.outputs, site.outputs, 0..) |port, other, i| {
                try self.work.charge(1);
                if (port.boundary.value != other.boundary.value) return self.violated("call-site output", null);
                try self.portIs(port, row.terminator.getOperand(@intCast(i)).?);
            }
        }
        for (items[0..F], 0..) |partition, f| {
            const definition = try self.hostDefinition(f);
            const entry = definition.interface(ir.interfaces.FunctionOpInterface).?.call(.getEntryBlock, .{}).?;
            if (partition.inputs.len != entry.arguments.items.len) return self.violated("host inputs differ from its signature", self.ordinals.get(definition));
            for (partition.inputs, entry.arguments.items) |port, argument| try self.portIs(port, argument);
            for (partition.outputs) |port| {
                try self.work.charge(1);
                const key = try self.boundaryKey(port.boundary);
                if (key.kind != .result or key.owner >= self.images.len) return self.violated("host output is not a host result", null);
                const owner = self.images[key.owner];
                if (self.productRoot(owner) != self.modules[f]) return self.violated("host output is defined elsewhere", key.owner);
                if (self.enclosingFunction(owner) != definition) return self.violated("host output is defined elsewhere", key.owner);
            }
        }
    }

    fn enclosingFunction(self: *Witness, op: *ir.Operation) ?*ir.Operation {
        var current = op;
        for (0..self.s.analysis.capacity().max_depth + 2) |_| {
            if (current.hasInterface(ir.interfaces.FunctionOpInterface)) return current;
            current = current.getParentOp() orelse return null;
        }
        return null;
    }

    fn hostDefinition(self: *Witness, f: usize) !*ir.Operation {
        const row = self.s.linkage.?.data.functions[f];
        const op = ir.SymbolTable.lookupSymbolIn(self.modules[f], row.symbol) orelse return self.violated("host product has no definition", null);
        const interface = op.interface(ir.interfaces.FunctionOpInterface) orelse return self.violated("host symbol is not a function", null);
        if (!interface.call(.hasBody, .{}) or !self.ordinals.contains(op)) return self.violated("host product has no source definition", null);
        return op;
    }

    fn checkForwards(self: *Witness) !void {
        const data = self.s.linkage.?.data;
        const seen = try self.a.alloc(bool, data.forwards.len);
        @memset(seen, false);
        for (data.functions, 0..) |row, f| {
            if (!row.entry) continue;
            const partition = self.s.module.partition(row.partition) orelse return self.violated("entry partition", null);
            const definition = try self.hostDefinition(f);
            const count = definition.interface(ir.interfaces.FunctionOpInterface).?.call(.getResultCount, .{});
            for (0..count) |result| {
                var forward: ?usize = null;
                for (data.forwards, 0..) |candidate, i| {
                    try self.work.charge(1);
                    if (candidate.entry != f or candidate.result != result) continue;
                    if (forward != null) return self.violated("duplicate forward", self.ordinals.get(definition));
                    forward = i;
                }
                const index = forward orelse return self.violated("entry result has no forward", self.ordinals.get(definition));
                seen[index] = true;
                const port = try self.forwardPort(partition, data.forwards[index]);
                const key = try self.boundaryKey(port.boundary);
                var returned: usize = 0;
                const Returns = struct {
                    witness: *Witness,
                    definition: *ir.Operation,
                    result: usize,
                    key: api.ValueKey,
                    returned: *usize,
                    fn visit(context: *@This(), op: *ir.Operation) !ir.WalkResult {
                        try context.witness.work.charge(1);
                        if (op.getParentOp() != context.definition) return .advance;
                        const yield = op.interface(ir.interfaces.YieldOpInterface) orelse return .advance;
                        const value = yield.call(.getYieldOperand, .{context.result}) orelse return context.witness.violated("return arity", context.witness.ordinals.get(op));
                        if (!std.meta.eql(try context.witness.keyOf(value), context.key)) {
                            return context.witness.violated("forward names another returned value", context.witness.ordinals.get(op));
                        }
                        context.returned.* += 1;
                        return .advance;
                    }
                };
                var returns = Returns{ .witness = self, .definition = definition, .result = result, .key = key, .returned = &returned };
                _ = try definition.walk(.{ .order = .pre_order }, &returns, Returns.visit);
                if (returned == 0) return self.violated("entry has no return", self.ordinals.get(definition));
            }
        }
        for (seen) |used| if (!used) return self.violated("forward names no entry result", null);
    }

    fn forwardPort(self: *Witness, partition: *const composition.Partition, forward: composition.module.linkage.Forward) !composition.Port {
        switch (forward.source) {
            .entry_input => |position| {
                if (position >= partition.inputs.len) return self.violated("forward entry input", null);
                return partition.inputs[position];
            },
            .host_defined => |position| {
                if (position >= partition.outputs.len) return self.violated("forward host output", null);
                return partition.outputs[position];
            },
            .call_output => |origin| {
                for (self.s.module.call_sites.items) |site| {
                    try self.work.charge(1);
                    if (site.id.value != origin.call.value) continue;
                    if (site.caller.value != partition.id.value or origin.output >= site.outputs.len) break;
                    return site.outputs[origin.output];
                }
                return self.violated("forward call output", null);
            },
        }
    }

    fn eraseDeclarations(self: *Witness) !void {
        const F = self.hostCount();
        for (self.modules, 0..) |module, i| {
            const body = (builtin_dialect.ModuleOp{ .op = module }).getBodyBlock();
            var next = body.operations.head;
            while (next) |raw| {
                const op: *ir.Operation = @ptrCast(@alignCast(raw));
                next = op.next_op;
                try self.work.charge(1);
                if (self.ordinals.contains(op)) continue;
                if (i >= F and op == self.generated[i - F].function) continue;
                const function = op.interface(ir.interfaces.FunctionOpInterface) orelse return self.violated("product holds an unmapped top-level operation", null);
                if (function.call(.hasBody, .{})) return self.violated("product holds an unmapped definition", null);
                const name = ir.SymbolTable.getSymbolName(op) orelse return self.violated("declaration has no symbol", null);
                try self.checkDeclaration(i, op, name);
                op.erase();
            }
        }
    }

    fn checkDeclaration(self: *Witness, product_index: usize, declaration: *ir.Operation, name: []const u8) !void {
        const F = self.hostCount();
        const data = self.s.linkage.?.data;
        const partition = self.s.products[product_index].partition;
        var definition: ?*ir.Operation = null;
        for (self.generated, 0..) |row, p| {
            try self.work.charge(1);
            if (!std.mem.eql(u8, self.s.products[F + p].plan.export_symbol, name)) continue;
            if (self.s.module.call_sites.items[p].caller.value != partition.value) return self.violated("generated declaration has another caller", null);
            definition = row.function;
        }
        if (definition == null) for (data.functions, 0..) |row, f| {
            try self.work.charge(1 + row.symbol.len);
            if (!std.mem.eql(u8, row.symbol, name)) continue;
            for (data.symbols) |symbol| {
                try self.work.charge(1 + symbol.symbol.len);
                if (symbol.direction == .import and symbol.partition.value == partition.value and std.mem.eql(u8, symbol.symbol, name)) {
                    definition = try self.hostDefinition(f);
                }
            }
        };
        if (definition == null and self.s.analysis.configuration().allow_external_host_calls and product_index < F) {
            if (ir.SymbolTable.lookupSymbolIn(self.modules[0], name)) |ext| {
                if (self.ordinals.contains(ext)) {
                    if (ext.interface(ir.interfaces.FunctionOpInterface)) |iface| {
                        if (!iface.call(.hasBody, .{})) definition = ext;
                    }
                }
            }
        }
        const target = (definition orelse return self.violated("declaration links to no definition", null)).interface(ir.interfaces.FunctionOpInterface).?;
        const declared = declaration.interface(ir.interfaces.FunctionOpInterface).?;
        if (target.call(.getArgumentCount, .{}) != declared.call(.getArgumentCount, .{}) or
            target.call(.getResultCount, .{}) != declared.call(.getResultCount, .{})) return self.violated("declaration signature", null);
        for (0..declared.call(.getArgumentCount, .{})) |i| {
            if (!declared.call(.getArgumentType, .{i}).?.eql(target.call(.getArgumentType, .{i}).?)) return self.violated("declaration signature", null);
        }
        for (0..declared.call(.getResultCount, .{})) |i| {
            if (!declared.call(.getResultType, .{i}).?.eql(target.call(.getResultType, .{i}).?)) return self.violated("declaration signature", null);
        }
    }

    fn relink(self: *Witness) !void {
        for (self.generated) |row| {
            try self.work.charge(1 + row.entry.arguments.items.len + row.terminator.getNumOperands());
            for (row.entry.arguments.items, 0..) |argument, i| {
                argument.replaceAllUsesWith(row.call.getOperand(@intCast(i)).?);
            }
            for (0..row.terminator.getNumOperands()) |i| {
                row.call.getResult(@intCast(i)).?.replaceAllUsesWith(row.terminator.getOperand(@intCast(i)).?);
            }
            var next = row.entry.operations.head;
            while (next) |raw| {
                const op: *ir.Operation = @ptrCast(@alignCast(raw));
                next = op.next_op;
                try self.work.charge(1);
                if (op == row.terminator) continue;
                try op.moveBefore(row.call);
            }
            row.terminator.erase();
            row.call.erase();
        }
        const root = (builtin_dialect.ModuleOp{ .op = self.modules[0] }).getBodyBlock();
        for (1..self.hostCount()) |f| {
            try (try self.hostDefinition(f)).moveToEnd(root);
        }
    }

    fn checkClosed(self: *Witness) !void {
        ir.verifyOperation(self.modules[0], ir.verify.default_options) catch |err| {
            if (err == error.OutOfMemory) return err;
            return self.violated("reconstruction does not verify", null);
        };
        const tree = try collect(self.a, self.modules[0], self.work);
        if (tree.operations.items.len != self.images.len) return self.violated("reconstruction operation count", null);
        for (tree.operations.items) |op| {
            if (!self.ordinals.contains(op)) return self.violated("reconstruction holds administrative code", null);
        }
    }

    fn foldInto(self: *Witness, op: *ir.Operation, records: *std.ArrayList(effects.Fact)) !bool {
        try self.work.charge(1);
        const capacity = if (op.getInterface(effects.EffectOpInterface)) |vtable|
            vtable.capacity.count(op.getNumOperands(), op.getNumResults(), op.getNumRegions()) orelse
                return self.violated("declaration capacity", self.ordinals.get(op))
        else
            0;
        const storage = try self.a.alloc(effects.Fact, capacity);
        const local = try api.declarations.collectBounded(op, storage, self.work);
        var complete = local.complete;
        for (local.records) |fact| {
            if (fact != .region and fact != .binding) try records.append(self.a, fact);
        }
        for (op.regions.items, 0..) |*region, index| {
            var mode: effects.Execution = .unknown;
            var diverges = true;
            for (local.records) |fact| if (fact == .region and fact.region.index == index) {
                mode = fact.region.execution;
                diverges = fact.region.may_diverge;
            };
            if (mode == .latent) continue;
            if (mode == .unknown) complete = false;
            if (mode == .repeated or diverges) try records.append(self.a, .{ .event = .{ .kind = .diverge } });
            var blocks = region.getBlocks();
            while (blocks.next()) |block| {
                var ops = block.getOperations();
                while (ops.next()) |nested| {
                    complete = (try self.foldInto(nested, records)) and complete;
                }
            }
        }
        return complete;
    }

    fn factsOf(self: *Witness, ordinal: u32) !effects.Facts {
        if (self.folded[ordinal]) |known| return known;
        var records: std.ArrayList(effects.Fact) = .empty;
        const complete = try self.foldInto(self.source.operations.items[ordinal], &records);
        const result = effects.Facts{ .records = records.items, .complete = complete };
        self.folded[ordinal] = result;
        return result;
    }

    fn depends(self: *Witness, later: u32, earlier: u32) !bool {
        const Uses = struct {
            witness: *Witness,
            target: *ir.Operation,
            found: bool = false,
            fn visit(context: *@This(), op: *ir.Operation) !ir.WalkResult {
                try context.witness.work.charge(1 + op.getNumOperands());
                for (op.operands.items) |operand| {
                    const raw = operand.value.getDefiningOp() orelse continue;
                    const producer: *ir.Operation = @ptrCast(@alignCast(raw));
                    if (producer == context.target) context.found = true;
                }
                return .advance;
            }
        };
        var uses = Uses{ .witness = self, .target = self.source.operations.items[earlier] };
        _ = try self.source.operations.items[later].walk(.{ .order = .pre_order }, &uses, Uses.visit);
        return uses.found;
    }

    fn checkOrder(self: *Witness) !void {
        const positions = try self.a.alloc(u32, self.images.len);
        const exclusive = self.s.analysis.configuration().concurrency_exclusive;
        for (self.source.blocks.items, self.block_images) |original, maybe_image| {
            const image = maybe_image orelse return self.violated("source block has no image", null);
            const unordered = original == self.source.blocks.items[0];
            var used: u32 = 0;
            var ops = image.getOperations();
            while (ops.next()) |op| : (used += 1) {
                try self.work.charge(1);
                const ordinal = self.ordinals.get(op) orelse return self.violated("block holds administrative code", null);
                positions[ordinal] = used;
            }
            var members: std.ArrayList(u32) = .empty;
            var source_ops = original.getOperations();
            while (source_ops.next()) |op| {
                const ordinal = try self.ordinalOf(op);
                if (self.images[ordinal].getBlock() != image) return self.violated("operation left its source block", ordinal);
                try members.append(self.a, ordinal);
            }
            if (members.items.len != used) return self.violated("block operation count", null);
            if (unordered) continue;
            for (members.items, 0..) |earlier, i| {
                for (members.items[i + 1 ..]) |later| {
                    try self.work.charge(1);
                    if (positions[earlier] < positions[later]) continue;
                    const left = try self.factsOf(earlier);
                    const right = try self.factsOf(later);
                    try self.work.charge(try std.math.mul(usize, left.records.len + 1, right.records.len + 1));
                    if (!effects.reorder(left, right, .{
                        .no_dependencies = !try self.depends(later, earlier),
                        .concurrency_exclusive = exclusive,
                    })) return self.violated("product order inverts a dependent pair", later);
                }
            }
        }
    }

    fn ordinalOf(self: *Witness, op: *ir.Operation) !u32 {
        try self.work.charge(1);
        return self.source_ordinals.get(op) orelse self.violated("source walk lost an operation", null);
    }

    fn restoreOrder(self: *Witness) !void {
        for (self.source.blocks.items, self.block_images) |original, image| {
            var ops = original.getOperations();
            while (ops.next()) |op| {
                const ordinal = try self.ordinalOf(op);
                try self.images[ordinal].moveToEnd(image.?);
            }
        }
    }

    fn compare(self: *Witness) !void {
        const n = self.source.operations.items.len;
        const capacity = self.s.analysis.capacity();
        bytecode.qualification.compareBounded(self.a, self.s.source, self.modules[0], &.{}, &.{}, .{
            .operations = @intCast(n),
            .entities = @intCast(capacity.results + capacity.arguments + n),
            .fields = @intCast(@min(self.work.limit, std.math.maxInt(u32))),
            .depth = @intCast(self.s.analysis.configuration().limits.depth),
        }, self.work) catch |err| switch (err) {
            error.OutOfMemory, error.PartitionWorkExhausted => return err,
            else => return self.violated("reconstruction differs from the source", null),
        };
    }
};

pub fn witness(s: *const State, a: Allocator, work: *ir.revision.Work, diagnostic: *?api.Refusal) !void {
    var context = try ir.Context.init(a, s.options.context);
    defer context.deinit(a);
    try s.options.register(&context);
    try ir.dialects.loadDialectSpec(&context, builtin_dialect.spec);
    try ir.dialects.loadDialectSpec(&context, func.spec);
    const decoded = try a.alloc(bytecode.DecodedModule, s.products.len);
    const modules = try a.alloc(*ir.Operation, s.products.len);
    var initialized: usize = 0;
    defer for (decoded[0..initialized]) |*row| row.deinit();
    for (s.products, decoded, modules) |row, *slot, *module| {
        const image = row.key.record.view().image;
        try work.charge(image.len);
        slot.* = try bytecode.decodeModule(a, &context, image);
        initialized += 1;
        module.* = slot.module;
    }
    context.seal();
    const source = try collect(a, s.source, work);
    const n = source.operations.items.len;
    var check = Witness{
        .s = s,
        .a = a,
        .work = work,
        .diagnostic = diagnostic,
        .modules = modules,
        .source = source,
        .images = try a.alloc(*ir.Operation, n),
        .block_images = try a.alloc(?*ir.Block, source.blocks.items.len),
        .generated = try a.alloc(Generated, s.certificate.generated_calls.len),
        .folded = try a.alloc(?effects.Facts, n),
    };
    @memset(check.block_images, null);
    @memset(check.folded, null);
    try check.bindImages();
    try check.bindGenerated();
    try check.checkBoundaries();
    try check.checkPublished();
    try check.checkPorts();
    try check.checkForwards();
    try check.eraseDeclarations();
    try check.relink();
    try check.checkClosed();
    try check.checkOrder();
    try check.restoreOrder();
    try check.compare();
}
