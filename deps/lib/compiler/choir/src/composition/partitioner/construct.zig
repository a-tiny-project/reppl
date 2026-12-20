const std = @import("std");
const builtin = @import("builtin");
const fixed = @import("alloc_fixed");
const ir = @import("core");
const bytecode = @import("bytecode");
const product = @import("product");
const composition = @import("../root.zig");
const api = @import("root.zig");
const draft = api.draft;
const linkage = composition.module.linkage;
const func = @import("dialects").FuncDialect;
const arith = @import("dialects").arith;
const builtin_dialect = @import("dialects").BuiltinDialect;
const Allocator = std.mem.Allocator;

pub const Memory = struct {
    tracked: fixed.Tracked,
    limit: usize,
    rejected: usize = 0,

    pub fn init(bytes: []u8) Memory {
        return .{ .tracked = fixed.Tracked.init(bytes), .limit = bytes.len };
    }
    pub fn allocator(self: *Memory) std.mem.Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }
    fn owner(pointer: *anyopaque) *Memory {
        return @ptrCast(@alignCast(pointer));
    }
    fn allocate(pointer: *anyopaque, len: usize, alignment: std.mem.Alignment, ret: usize) ?[*]u8 {
        const self = owner(pointer);
        return self.tracked.allocator().rawAlloc(len, alignment, ret) orelse {
            self.rejected = len;
            return null;
        };
    }
    fn resize(pointer: *anyopaque, bytes: []u8, alignment: std.mem.Alignment, len: usize, ret: usize) bool {
        return owner(pointer).tracked.allocator().rawResize(bytes, alignment, len, ret);
    }
    fn remap(pointer: *anyopaque, bytes: []u8, alignment: std.mem.Alignment, len: usize, ret: usize) ?[*]u8 {
        return owner(pointer).tracked.allocator().rawRemap(bytes, alignment, len, ret);
    }
    fn free(pointer: *anyopaque, bytes: []u8, alignment: std.mem.Alignment, ret: usize) void {
        owner(pointer).tracked.allocator().rawFree(bytes, alignment, ret);
    }
    const vtable = std.mem.Allocator.VTable{ .alloc = allocate, .resize = resize, .remap = remap, .free = free };
};

pub const State = struct {
    allocator: std.mem.Allocator,
    buffer: []u8,
    storage: Memory,
    options: draft.Options,
    capacity: draft.Capacity,
    analysis: *api.Analysis,
    source: *ir.Operation,
    context: ir.Context,
    host: *ir.Operation = undefined,
    decoded: ?bytecode.DecodedModule = null,
    source_image: []const u8 = &.{},
    descriptor_snapshot: []const u8 = &.{},
    source_record: ?*const product.revision.Record = null,
    module: composition.PartitionedModule,
    products: []draft.Product = &.{},
    initialized_products: usize = 0,
    linkage: ?linkage.Linkage = null,
    certificate: draft.Certificate = undefined,
    work: ir.revision.Work,
    checked: bool = false,

    pub fn a(self: *State) std.mem.Allocator {
        return self.storage.allocator();
    }
    pub fn deinit(self: *State) void {
        if (self.linkage) |*data| data.deinit();
        for (self.products[0..self.initialized_products]) |*row| {
            row.plan.deinit();
            product.deinitProductKey(self.a(), row.key);
        }
        if (self.source_record) |record| record.release();
        self.module.deinit();
        self.context.deinit(self.a());
        if (self.decoded) |*decoded| decoded.deinit();
        self.analysis.deinit();
        const allocator = self.allocator;
        allocator.free(self.buffer);
        allocator.destroy(self);
    }
};

const Builder = struct {
    s: *State,
    diagnostic: *?api.Refusal,
    graph: api.calls.Graph,
    operations: []*ir.Operation,
    blocks: []*ir.Block,
    boundary_keys: std.ArrayList(api.ValueKey) = .empty,
    correspondences: []draft.Correspondence,
    generated: []draft.GeneratedCall,
    arrays: []*ir.Operation,
    hosts: []*ir.Operation,
    names: [][]const u8,
    returns: [][]api.ValueKey,
    symbols: std.ArrayList(linkage.Symbol) = .empty,
    functions: []linkage.Function,
    forwards: std.ArrayList(linkage.Forward) = .empty,

    fn a(self: *Builder) Allocator {
        return self.s.a();
    }
    fn charge(self: *Builder, n: usize) !void {
        try self.s.work.charge(n);
    }
    fn fail(self: *Builder, code: api.Refusal.Code, ordinal: ?u32) error{PartitionRefused} {
        return api.calls.fail(self.diagnostic, code, ordinal);
    }
    fn id(self: *Builder, p: usize) composition.PartitionId {
        return .{ .value = self.graph.functions.len + p + 1 };
    }
    fn decodedValue(self: *Builder, key: api.ValueKey) *ir.Value {
        return if (key.kind == .result) self.operations[key.owner].getResult(key.index).? else self.blocks[key.owner].getArgument(key.index).?;
    }
    fn boundary(self: *Builder, key: api.ValueKey) !composition.BoundaryId {
        try self.charge(self.boundary_keys.items.len + 1);
        for (self.boundary_keys.items, 0..) |previous, i| {
            if (std.meta.eql(key, previous)) return .{ .value = i + 1 };
        }
        var dimensions: api.Dimensions = undefined;
        const crossing = try self.signaturePort(self.s.analysis.sourceValue(key).type, &dimensions);
        if (crossing.kind == .value and key.kind == .argument) {
            var premise = false;
            for (self.s.analysis.configuration().entry_values) |entry| {
                try self.charge(1);
                if (std.meta.eql(entry, key)) premise = true;
            }
            if (!premise) return self.fail(.ValueEvidenceMissing, null);
        }
        const name = try std.fmt.allocPrint(self.a(), "value_{s}_{d}_{d}", .{
            @tagName(key.kind), key.owner, key.index,
        });
        const id_value = composition.BoundaryId{ .value = self.boundary_keys.items.len + 1 };
        try self.s.module.addBoundary(.{
            .id = id_value,
            .name = name,
            .value = .{ .tensor = crossing.view },
            .alias = .disjoint,
            .provenance = provenance(self.s.analysis.sourceOwner(key).location, name),
        });
        try self.boundary_keys.append(self.a(), key);
        return id_value;
    }
    fn signaturePort(self: *Builder, ty: ir.Type, dimensions: *api.Dimensions) !linkage.signature.Port {
        return crossingPort(self.s.analysis, ty, &self.s.work, self.diagnostic, dimensions);
    }
    fn valueKey(self: *Builder, value: *const ir.Value) !api.ValueKey {
        try self.charge(self.s.analysis.capacity().operations + self.s.analysis.capacity().blocks);
        switch (value.kind) {
            .op_result => |result| {
                const op: *const ir.Operation = @ptrCast(@alignCast(result.owner));
                return .{ .owner = self.s.analysis.operationKey(op) orelse
                    return self.fail(.InvalidDraft, null), .index = result.result_number, .kind = .result };
            },
            .block_argument => |argument| {
                const block: *const ir.Block = @ptrCast(@alignCast(argument.owner));
                for (0..self.s.analysis.capacity().blocks) |i| {
                    if (self.s.analysis.sourceBlock(@intCast(i)) == block) return .{
                        .owner = @intCast(i),
                        .index = argument.arg_number,
                        .kind = .argument,
                    };
                }
                return self.fail(.InvalidDraft, null);
            },
        }
    }
    fn cuts(self: *Builder, p: u32, direction: api.Direction) ![]api.ValueKey {
        var list: std.ArrayList(api.ValueKey) = .empty;
        for (self.s.analysis.cuts()) |cut| {
            try self.charge(1);
            if (cut.partition == p and cut.direction == direction) {
                try list.append(self.a(), cut.value);
            }
        }
        return list.items;
    }
    fn makePorts(self: *Builder, keys: []const api.ValueKey, output: bool) ![]composition.Port {
        const result = try self.a().alloc(composition.Port, keys.len);
        for (keys, result) |value, *port| port.* = .{
            .boundary = try self.boundary(value),
            .access = if (output) .write else .read,
            .ownership = if (output) .produced else .borrowed,
        };
        return result;
    }
    fn signature(self: *Builder, function: *ir.Operation) ![]const u8 {
        return functionSignature(self.a(), self.s.analysis, function, &self.s.work, self.diagnostic);
    }
    fn addSymbol(self: *Builder, partition: composition.PartitionId, target: u32, direction: @FieldType(linkage.Symbol, "direction")) !void {
        const function = self.graph.functions[target];
        try self.charge(self.symbols.items.len + function.symbol.len);
        for (self.symbols.items) |symbol| {
            if (symbol.partition.value == partition.value and symbol.direction == direction and
                std.mem.eql(u8, symbol.symbol, function.symbol)) return;
        }
        try self.symbols.append(self.a(), .{
            .partition = partition,
            .symbol = function.symbol,
            .direction = direction,
            .signature = try self.signature(self.s.analysis.sourceOperation(function.operation)),
        });
    }
    fn cloneMapped(_: *Builder, source: *ir.Operation, mapping: *ir.Mapping) !*ir.Operation {
        const op = try source.cloneWithoutRegionsMapped(mapping, .{});
        for (source.regions.items, 0..) |*region, i| try region.cloneInto(&op.regions.items[i], mapping);
        return op;
    }
    fn outline(self: *Builder, p: u32) !void {
        const partition = self.s.analysis.partitions()[p];
        const inputs = try self.cuts(p, .input);
        const outputs = try self.cuts(p, .output);
        const input_types = try self.a().alloc(ir.Type, inputs.len);
        const output_types = try self.a().alloc(ir.Type, outputs.len);
        for (inputs, input_types) |key_value, *ty| ty.* = self.decodedValue(key_value).type;
        for (outputs, output_types) |key_value, *ty| ty.* = self.decodedValue(key_value).type;
        const module = try builtin_dialect.ModuleOp.create(&self.s.context, .unknown);
        self.arrays[p] = module.op;
        const function = try func.FuncOp.create(&self.s.context, .unknown, self.names[p], input_types, output_types);
        try module.getBodyBlock().addOperation(function.op);
        var mapping = ir.Mapping.init(self.a());
        defer mapping.deinit();
        try mapping.values.ensureTotalCapacity(self.a(), @intCast(self.s.analysis.capacity().results + self.s.analysis.capacity().arguments));
        try mapping.operations.ensureTotalCapacity(self.a(), @intCast(self.operations.len));
        try mapping.blocks.ensureTotalCapacity(self.a(), @intCast(self.blocks.len));
        for (inputs, 0..) |key_value, i| try mapping.mapValue(self.decodedValue(key_value), function.getArgument(i));
        const block = self.s.analysis.sourceBlock(partition.block);
        for (self.operations, 0..) |op, i| {
            try self.charge(1);
            if (self.s.analysis.partitionOf(@intCast(i)) != p or
                self.s.analysis.sourceOperation(@intCast(i)).getBlock() != block) continue;
            const cloned = try self.cloneMapped(op, &mapping);
            try function.getEntryBlock().addOperation(cloned);
        }
        const result_values = try self.a().alloc(*ir.Value, outputs.len);
        for (outputs, result_values) |key_value, *value| {
            value.* = mapping.lookupValue(self.decodedValue(key_value)) orelse
                return self.fail(.InvalidDraft, partition.first);
        }
        const ret = try func.ReturnOp.create(&self.s.context, .unknown, result_values);
        try function.getEntryBlock().addOperation(ret.op);
        for (self.operations, 0..) |op, i| {
            try self.charge(1);
            if (self.s.analysis.partitionOf(@intCast(i)) != p) continue;
            self.correspondences[i].partition = self.id(p);
            self.correspondences[i].operation = mapping.lookupOperation(op) orelse
                return self.fail(.InvalidDraft, @intCast(i));
        }
        const owner = self.graph.functionOf(self.s.analysis, self.s.analysis.sourceOperation(partition.first)).?;
        self.generated[p] = .{ .partition = p, .function = owner, .operation = undefined };
        try self.imports(p, module.op);
        const declaration = try func.FuncOp.createDeclaration(&self.s.context, .unknown, self.names[p], input_types, output_types);
        try (builtin_dialect.ModuleOp{ .op = self.s.host }).getBodyBlock().addOperation(declaration.op);
    }
    fn imports(self: *Builder, p: u32, module: *ir.Operation) !void {
        try self.charge(self.s.analysis.capacity().revision_words + self.operations.len);
        var uses = try ir.SymbolTable.collectSymbolUsesAcrossTables(self.a(), module);
        defer uses.deinit(self.a());
        for (uses.items()) |use| {
            const name = use.symbol_ref.getLeafReference();
            try self.charge(self.graph.functions.len + name.len);
            var target: ?u32 = null;
            for (self.graph.functions, 0..) |function, i| {
                if (std.mem.eql(u8, function.symbol, name)) {
                    if (target != null) return self.fail(.SymbolCaptureUnsupported, function.operation);
                    target = @intCast(i);
                }
            }
            const index = target orelse return self.fail(.SymbolCaptureUnsupported, null);
            const original = self.s.analysis.sourceOperation(self.graph.functions[index].operation);
            if (use.symbol_ref.getNestedReferences().len != 0) return self.fail(.SymbolCaptureUnsupported, null);
            if (self.graph.functions[index].reaches_generated_call) return self.fail(.CallbackReenters, null);
            try self.addSymbol(self.id(p), index, .import);
            if (ir.SymbolTable.lookupSymbolIn(module, name) != null) continue;
            const interface = original.interface(ir.interfaces.FunctionOpInterface).?;
            const inputs = try self.a().alloc(ir.Type, interface.call(.getArgumentCount, .{}));
            const outputs = try self.a().alloc(ir.Type, interface.call(.getResultCount, .{}));
            const decoded = self.operations[self.graph.functions[index].operation].interface(ir.interfaces.FunctionOpInterface).?;
            for (inputs, 0..) |*ty, i| ty.* = decoded.call(.getArgumentType, .{i}).?;
            for (outputs, 0..) |*ty, i| ty.* = decoded.call(.getResultType, .{i}).?;
            const declaration = try func.FuncOp.createDeclaration(&self.s.context, .unknown, name, inputs, outputs);
            try (builtin_dialect.ModuleOp{ .op = module }).getBodyBlock().addOperation(declaration.op);
        }
    }
    fn replace(self: *Builder) !void {
        const partitions = self.s.analysis.partitions();
        const partition_outputs = try self.a().alloc([]const api.ValueKey, partitions.len);
        for (partitions, 0..) |partition, p| {
            const inputs = try self.cuts(@intCast(p), .input);
            const outputs = try self.cuts(@intCast(p), .output);
            partition_outputs[p] = outputs;
            const arguments = try self.a().alloc(*ir.Value, inputs.len);
            const types = try self.a().alloc(ir.Type, outputs.len);
            for (inputs, arguments) |key_value, *value| value.* = self.decodedValue(key_value);
            for (outputs, types) |key_value, *ty| ty.* = self.decodedValue(key_value).type;
            const call = try func.CallOp.create(&self.s.context, .unknown, self.names[p], arguments, types);
            try self.blocks[partition.block].insertBefore(call.op, self.operations[partition.first]);
            self.generated[p].operation = call.op;
        }
        for (partition_outputs, 0..) |outputs, p| {
            const call_op = @constCast(self.generated[p].operation);
            for (outputs, 0..) |key_value, i| self.decodedValue(key_value).replaceAllUsesWith(call_op.getResult(i).?);
        }
        var i = self.operations.len;
        while (i > 0) {
            i -= 1;
            const p = self.s.analysis.partitionOf(@intCast(i)) orelse continue;
            const block = self.s.analysis.sourceBlock(self.s.analysis.partitions()[p].block);
            if (self.s.analysis.sourceOperation(@intCast(i)).getBlock() == block) self.operations[i].erase();
        }
        for (self.s.analysis.order()) |row| {
            try self.charge(1);
            const op = if (row.partition) |p| @constCast(self.generated[p].operation) else self.operations[row.operation];
            try op.moveToEnd(self.blocks[row.block]);
        }
    }
    fn splitHosts(self: *Builder) !void {
        for (self.graph.functions, 0..) |function, f| {
            if (f == 0) {
                self.hosts[f] = self.s.host;
                try self.operations[function.operation].moveToEnd((builtin_dialect.ModuleOp{ .op = self.s.host }).getBodyBlock());
                continue;
            }
            const module = try builtin_dialect.ModuleOp.create(&self.s.context, .unknown);
            self.hosts[f] = module.op;
            try self.operations[function.operation].moveToEnd(module.getBodyBlock());
        }
        for (self.hosts, 0..) |module, f| {
            const body = (builtin_dialect.ModuleOp{ .op = module }).getBodyBlock();
            for (self.graph.references) |reference| {
                try self.charge(1);
                if (self.s.analysis.partitionOf(reference.operation) != null) continue;
                const owner = self.graph.functionOf(self.s.analysis, self.s.analysis.sourceOperation(reference.operation)) orelse continue;
                if (owner != f or reference.function == f) continue;
                const target = self.graph.functions[reference.function];
                if (ir.SymbolTable.lookupSymbolIn(module, target.symbol) != null) continue;
                const definition = self.operations[target.operation];
                const interface = definition.interface(ir.interfaces.FunctionOpInterface).?;
                const inputs = try self.a().alloc(ir.Type, interface.call(.getArgumentCount, .{}));
                const outputs = try self.a().alloc(ir.Type, interface.call(.getResultCount, .{}));
                for (inputs, 0..) |*ty, i| ty.* = interface.call(.getArgumentType, .{i}).?;
                for (outputs, 0..) |*ty, i| ty.* = interface.call(.getResultType, .{i}).?;
                const declaration = try func.FuncOp.createDeclaration(&self.s.context, .unknown, target.symbol, inputs, outputs);
                try body.addOperation(declaration.op);
            }
            for (self.graph.external_references) |reference| {
                try self.charge(1);
                if (self.s.analysis.partitionOf(reference.operation) != null) continue;
                const owner = self.graph.functionOf(self.s.analysis, self.s.analysis.sourceOperation(reference.operation)) orelse continue;
                if (owner != f or f == 0) continue;
                const target = self.graph.externals[reference.external];
                if (ir.SymbolTable.lookupSymbolIn(module, target.symbol) != null) continue;
                const declared = self.operations[target.operation];
                const interface = declared.interface(ir.interfaces.FunctionOpInterface).?;
                const inputs = try self.a().alloc(ir.Type, interface.call(.getArgumentCount, .{}));
                const outputs = try self.a().alloc(ir.Type, interface.call(.getResultCount, .{}));
                for (inputs, 0..) |*ty, i| ty.* = interface.call(.getArgumentType, .{i}).?;
                for (outputs, 0..) |*ty, i| ty.* = interface.call(.getResultType, .{i}).?;
                const declaration = try func.FuncOp.createDeclaration(&self.s.context, .unknown, target.symbol, inputs, outputs);
                try body.addOperation(declaration.op);
            }
            for (self.generated, 0..) |call, p| {
                try self.charge(1);
                if (call.function != f or module == self.s.host) continue;
                const declaration = ir.SymbolTable.lookupSymbolIn(self.s.host, self.names[p]).?;
                try declaration.moveToEnd(body);
            }
        }
    }
    fn returnKeys(self: *Builder, f: usize) ![]api.ValueKey {
        const function = self.graph.functions[f];
        const source = self.s.analysis.sourceOperation(function.operation);
        const interface = source.interface(ir.interfaces.FunctionOpInterface).?;
        const keys = try self.a().alloc(api.ValueKey, interface.call(.getResultCount, .{}));
        const set = try self.a().alloc(bool, keys.len);
        @memset(set, false);
        for (0..self.operations.len) |i| {
            try self.charge(1);
            const op = self.s.analysis.sourceOperation(@intCast(i));
            if (op.getParentOp() != source) continue;
            const yield = op.interface(ir.interfaces.YieldOpInterface) orelse continue;
            if (yield.call(.getYieldOperandCount, .{}) != keys.len) return self.fail(.InvalidDraft, @intCast(i));
            for (keys, 0..) |*key_value, result| {
                const value = yield.call(.getYieldOperand, .{result}).?;
                const current = try self.valueKey(value);
                if (set[result] and !std.meta.eql(key_value.*, current)) {
                    var dimensions: api.Dimensions = undefined;
                    const crossing = try self.signaturePort(value.type, &dimensions);
                    if (crossing.kind != .scalar) return self.fail(.OpaqueValueInControl, @intCast(i));
                    key_value.* = .{ .owner = function.operation, .index = @intCast(result), .kind = .result };
                } else if (!set[result]) key_value.* = current;
                set[result] = true;
            }
        }
        for (set) |found| if (!found) return self.fail(.InvalidDraft, function.operation);
        return keys;
    }
    fn hostPorts(self: *Builder, f: usize, outputs: bool) ![]composition.Port {
        const function = self.graph.functions[f];
        const source = self.s.analysis.sourceOperation(function.operation);
        const entry = source.interface(ir.interfaces.FunctionOpInterface).?.call(.getEntryBlock, .{}).?;
        var keys: std.ArrayList(api.ValueKey) = .empty;
        if (!outputs) {
            for (entry.arguments.items) |argument| try keys.append(self.a(), try self.valueKey(argument));
        } else {
            for (self.s.analysis.cuts()) |cut| {
                try self.charge(1);
                if (cut.direction != .input or cut.value.kind != .result or
                    self.s.analysis.partitionOf(cut.value.owner) != null) continue;
                const owner = self.graph.functionOf(self.s.analysis, self.s.analysis.sourceOperation(cut.value.owner)) orelse continue;
                if (owner == f) try self.uniqueKey(&keys, cut.value);
            }
            for (self.returns[f]) |key_value| {
                if (key_value.kind == .argument or self.s.analysis.partitionOf(key_value.owner) != null) continue;
                try self.uniqueKey(&keys, key_value);
            }
        }
        return self.makePorts(keys.items, outputs);
    }
    fn uniqueKey(self: *Builder, list: *std.ArrayList(api.ValueKey), key_value: api.ValueKey) !void {
        try self.charge(list.items.len + 1);
        for (list.items) |previous| if (std.meta.eql(key_value, previous)) return;
        try list.append(self.a(), key_value);
    }
    fn record(self: *Builder, ref: product.ProductRef, image: []const u8, dependency: ?*const product.revision.Record, route: ?api.Route) !*const product.revision.Record {
        try self.charge(image.len + self.s.options.compilation_inputs.len);
        const address = try product.revision.record.encodeAddress(self.a(), ref);
        const inputs = try product.revision.record.encodeInputs(self.a(), .{
            .compiler_manifest = self.s.options.compiler_manifest,
            .versions = &.{.{ .name = "choir-partitioner-draft", .version = 1 }},
            .pipeline = if (route) |r| &.{.{ .name = r.pipeline.name, .version = r.pipeline.version }} else &.{},
            .options = self.s.options.compilation_inputs,
            .policy = "draft-only",
        }, if (dependency) |record_value| &.{.{ .role = "source", .exact = record_value.bytes() }} else &.{}, "");
        const bytes = try product.revision.record.encodeExact(self.a(), .{
            .address = address,
            .inputs = inputs,
            .image = image,
        });
        return self.s.options.store.importRecord(bytes, self.s.options.compiler_manifest, self.s.options.record_bounds);
    }
    fn addProduct(self: *Builder, index: usize, route: api.Route, symbol: []const u8, module: *ir.Operation, inputs: []const composition.Port, outputs: []const composition.Port, effect: composition.source.partition.Effect, location: ir.Location) !void {
        const name = try std.fmt.allocPrint(self.a(), "partition_{d}", .{index + 1});
        const ref = product.productRef("choir-partitioner", name, route.product_stage, "draft");
        const bytes = try bytecode.encodeModule(self.a(), module);
        const record_value = try self.record(ref, bytes, self.s.source_record, route);
        errdefer record_value.release();
        const key_value = product.productKey(record_value);
        const partition = composition.PartitionId{ .value = index + 1 };
        try self.s.module.addPartition(.{
            .id = partition,
            .name = name,
            .pipeline = route.pipeline,
            .inputs = inputs,
            .outputs = outputs,
            .product = ref,
            .effect = effect,
            .provenance = provenance(location, symbol),
        });
        var plan = try composition.FragmentPlan.init(self.a(), .{ .value = index + 1 }, try composition.PipelineInput.init(&self.s.module, partition, route.pipeline, key_value), symbol, 1);
        errdefer plan.deinit();
        self.s.products[index] = .{ .partition = partition, .module = module, .key = key_value, .plan = plan };
        self.s.initialized_products += 1;
    }
    fn descriptors(self: *Builder) !void {
        self.s.products = try self.a().alloc(draft.Product, self.s.capacity.partitions);
        var host: api.Route = undefined;
        for (self.s.analysis.configuration().routes) |route| if (route.kind == .host) {
            host = route;
        };
        for (self.graph.functions, 0..) |function, f| {
            const id_value = composition.PartitionId{ .value = f + 1 };
            try self.charge(self.s.analysis.capacity().operations);
            try self.addProduct(f, host, function.symbol, self.hosts[f], try self.hostPorts(f, false), try self.hostPorts(f, true), self.s.analysis.functionEffect(function.operation), self.s.analysis.sourceOperation(function.operation).location);
            self.functions[f] = .{
                .partition = id_value,
                .symbol = function.symbol,
                .entry = function.entry,
                .takes_frame = function.takes_frame,
                .reaches_generated_call = function.reaches_generated_call,
            };
            try self.addSymbol(id_value, @intCast(f), .export_);
        }
        for (self.s.analysis.partitions(), 0..) |partition, p| {
            const route = self.s.analysis.selectedRoute(partition.route);
            try self.charge(self.s.analysis.capacity().operations);
            try self.addProduct(self.graph.functions.len + p, route, self.names[p], self.arrays[p], try self.makePorts(try self.cuts(@intCast(p), .input), false), try self.makePorts(try self.cuts(@intCast(p), .output), true), self.s.analysis.partitionEffect(@intCast(p)), self.s.analysis.sourceOperation(partition.first).location);
            const callee = self.s.module.partition(self.id(p)).?;
            try self.s.module.addCallSite(.{
                .id = .{ .value = p + 1 },
                .name = self.names[p],
                .caller = self.functions[self.generated[p].function].partition,
                .callee = callee.id,
                .inputs = callee.inputs,
                .outputs = callee.outputs,
                .provenance = provenance(self.s.analysis.sourceOperation(partition.first).location, self.names[p]),
            });
        }
        for (self.graph.references) |reference| {
            if (self.s.analysis.partitionOf(reference.operation) != null) continue;
            const owner = self.graph.functionOf(self.s.analysis, self.s.analysis.sourceOperation(reference.operation)) orelse
                return self.fail(.SymbolCaptureUnsupported, reference.operation);
            if (owner != reference.function) try self.addSymbol(self.functions[owner].partition, reference.function, .import);
        }
        for (self.graph.functions, 0..) |function, f| {
            if (!function.entry) continue;
            const partition = self.s.module.partition(self.functions[f].partition).?;
            for (self.returns[f], 0..) |key_value, result| {
                const boundary_value = try self.boundary(key_value);
                var origin: ?@FieldType(linkage.Forward, "source") = null;
                for (partition.inputs, 0..) |port, position| {
                    if (port.boundary.value == boundary_value.value) origin = .{ .entry_input = @intCast(position) };
                }
                if (origin == null) for (self.s.module.call_sites.items) |call| {
                    if (call.caller.value != partition.id.value) continue;
                    for (call.outputs, 0..) |port, position| {
                        if (port.boundary.value == boundary_value.value) origin = .{
                            .call_output = .{ .call = call.id, .output = @intCast(position) },
                        };
                    }
                };
                if (origin == null) for (partition.outputs, 0..) |port, position| {
                    if (port.boundary.value == boundary_value.value) origin = .{ .host_defined = @intCast(position) };
                };
                try self.forwards.append(self.a(), .{
                    .entry = @intCast(f),
                    .result = @intCast(result),
                    .source = origin orelse return self.fail(.InvalidDraft, function.operation),
                });
            }
        }
        const slots = try self.a().alloc(linkage.Slot, self.boundary_keys.items.len);
        for (slots, 0..) |*slot, i| {
            const boundary_value = composition.BoundaryId{ .value = i + 1 };
            var input = false;
            var output = false;
            for (self.functions) |function| if (function.entry) {
                for (self.s.module.partition(function.partition).?.inputs) |port| {
                    if (port.boundary.value == boundary_value.value) input = true;
                }
            };
            for (self.graph.functions, 0..) |function, f| {
                if (!function.entry) continue;
                for (self.returns[f]) |key_value| if (std.meta.eql(key_value, self.boundary_keys.items[i])) {
                    output = true;
                };
            }
            slot.* = .{ .boundary = boundary_value, .kind = if (input) .entry_input else if (output) .entry_output else .internal };
        }
        const ports = try self.a().alloc(linkage.Ports, self.s.module.partitions.items.len + self.s.module.call_sites.items.len);
        for (self.s.module.partitions.items, 0..) |partition, i| ports[i] = .{
            .owner = .{ .partition = partition.id },
            .inputs = try self.slotRefs(partition.inputs),
            .outputs = try self.slotRefs(partition.outputs),
        };
        for (self.s.module.call_sites.items, self.s.module.partitions.items.len..) |call, i| ports[i] = .{
            .owner = .{ .call = call.id },
            .inputs = try self.slotRefs(call.inputs),
            .outputs = try self.slotRefs(call.outputs),
        };
        const products = try self.a().alloc(linkage.Product, self.s.products.len);
        for (self.s.products, products) |row, *out| out.* = .{ .partition = row.partition, .key = row.key };
        self.s.linkage = try linkage.Linkage.init(self.a(), .{
            .slots = slots,
            .ports = ports,
            .functions = self.functions,
            .symbols = self.symbols.items,
            .products = products,
            .forwards = self.forwards.items,
        });
        try self.s.linkage.?.verify(&self.s.module);
    }
    fn slotRefs(self: *Builder, ports: []const composition.Port) ![]u32 {
        const result = try self.a().alloc(u32, ports.len);
        for (ports, result) |port, *slot| slot.* = @intCast(port.boundary.value - 1);
        return result;
    }
};

pub fn build(s: *State, diagnostic: *?api.Refusal) !void {
    const a = s.a();
    const n = s.analysis.capacity().operations;
    try s.work.charge(s.analysis.capacity().revision_words + s.analysis.capacity().operands + n);
    const codec_limits = bytecode.qualification.Limits{
        .operations = @intCast(n),
        .entities = @intCast(s.analysis.capacity().results + s.analysis.capacity().arguments + n),
        .fields = @intCast(@min(s.options.work, std.math.maxInt(u32))),
        .depth = @intCast(s.analysis.configuration().limits.depth),
    };
    const admission_start = s.work.used;
    try bytecode.qualification.compareBounded(a, s.source, s.source, &.{}, &.{}, codec_limits, &s.work);
    const payload_work = s.work.used - admission_start;
    try s.work.charge(try std.math.mul(usize, payload_work, try std.math.mul(usize, s.capacity.partitions + 8, 8)));
    const graph = try api.calls.derive(a, s.analysis, &s.work, diagnostic);
    s.capacity.symbols = graph.references.len;
    try ir.verifyOperation(s.source, ir.verify.default_options);
    s.source_image = try bytecode.encodeModule(a, s.source);
    s.decoded = try bytecode.decodeModule(a, &s.context, s.source_image);
    const decoded = &s.decoded.?;
    s.host = decoded.module;
    try bytecode.qualification.compare(a, s.source, s.host, &.{}, decoded.resources, .{
        .operations = @intCast(n),
        .entities = @intCast(s.analysis.capacity().results + s.analysis.capacity().arguments + n),
        .fields = @intCast(@min(s.options.work, std.math.maxInt(u32))),
        .depth = @intCast(s.analysis.configuration().limits.depth),
    });
    const operations = try a.alloc(*ir.Operation, n);
    const blocks = try a.alloc(*ir.Block, s.analysis.capacity().blocks);
    const Collect = struct {
        operations: []*ir.Operation,
        blocks: []*ir.Block,
        op: usize = 0,
        block: usize = 0,
        fn visit(self: *@This(), operation: *ir.Operation) !ir.WalkResult {
            self.operations[self.op] = operation;
            self.op += 1;
            for (operation.regions.items) |*region| {
                var iterator = region.getBlocks();
                while (iterator.next()) |block| {
                    self.blocks[self.block] = block;
                    self.block += 1;
                }
            }
            return .advance;
        }
    };
    var collect = Collect{ .operations = operations, .blocks = blocks };
    _ = try s.host.walk(.{ .order = .pre_order }, &collect, Collect.visit);
    if (collect.op != n or collect.block != blocks.len) return api.calls.fail(diagnostic, .InvalidDraft, null);
    var builder = Builder{
        .s = s,
        .diagnostic = diagnostic,
        .graph = graph,
        .operations = operations,
        .blocks = blocks,
        .correspondences = try a.alloc(draft.Correspondence, n),
        .generated = try a.alloc(draft.GeneratedCall, s.analysis.partitions().len),
        .arrays = try a.alloc(*ir.Operation, s.analysis.partitions().len),
        .hosts = try a.alloc(*ir.Operation, graph.functions.len),
        .names = try a.alloc([]const u8, s.analysis.partitions().len),
        .returns = try a.alloc([]api.ValueKey, graph.functions.len),
        .functions = try a.alloc(linkage.Function, graph.functions.len),
    };
    for (operations, 0..) |op, i| builder.correspondences[i] = .{
        .source = @intCast(i),
        .operation = op,
        .partition = .{ .value = if (graph.functionOf(s.analysis, s.analysis.sourceOperation(@intCast(i)))) |f| f + 1 else 0 },
    };
    for (builder.names, 0..) |*name, p| {
        for (0..n + 1) |salt| {
            const candidate = try std.fmt.allocPrint(a, "__choir_array_{d}_{d}", .{ p, salt });
            var collision = false;
            for (0..n) |i| {
                const op = s.analysis.sourceOperation(@intCast(i));
                if (ir.SymbolTable.getSymbolName(op)) |symbol| {
                    try builder.charge(symbol.len + candidate.len + 1);
                    if (std.mem.eql(u8, symbol, candidate)) collision = true;
                }
            }
            if (!collision) {
                name.* = candidate;
                break;
            }
        } else unreachable;
    }
    for (builder.returns, 0..) |*keys, f| keys.* = try builder.returnKeys(f);
    for (0..builder.arrays.len) |p| try builder.outline(@intCast(p));
    try builder.replace();
    try builder.splitHosts();
    s.context.seal();
    try mutate(s, &builder, .products);
    for (graph.edges) |edge| {
        const op = @constCast(builder.correspondences[edge.operation].operation);
        const name = op.interface(ir.interfaces.CallOpInterface).?.call(.getCalleeSymbol, .{}).?;
        if (try ir.SymbolTable.lookupNearestSymbolFromBounded(op, name, &s.work) == null) {
            diagnostic.* = .{ .code = .UnresolvedCallTarget, .operation = edge.operation, .operation_name = s.analysis.sourceOperation(edge.operation).interface(ir.interfaces.CallOpInterface).?.call(.getCalleeSymbol, .{}), .reason = "emitted call has no declaration", .used = edge.caller, .requested = edge.callee };
            return error.PartitionRefused;
        }
    }
    for (builder.hosts) |module| try ir.verifyOperation(module, ir.verify.default_options);
    for (builder.arrays) |module| try ir.verifyOperation(module, ir.verify.default_options);
    const source_ref = product.productRef("choir-partitioner", "source", "source", "draft");
    s.source_record = try builder.record(source_ref, s.source_image, null, null);
    try builder.descriptors();
    try mutate(s, &builder, .descriptors);
    s.certificate = .{
        .operations = builder.correspondences,
        .generated_calls = builder.generated,
        .boundaries = builder.boundary_keys.items,
        .functions = graph.functions,
        .edges = graph.edges,
    };
    s.descriptor_snapshot = try snapshot(s, a);
}

fn mutate(s: *State, builder: *Builder, phase: @FieldType(draft.Mutation, "phase")) !void {
    if (!builtin.is_test) return;
    const seam = s.options.mutation orelse return;
    try seam(.{
        .phase = phase,
        .hosts = builder.hosts,
        .arrays = builder.arrays,
        .operations = builder.correspondences,
        .module = &s.module,
        .linkage = if (s.linkage) |*data| data else null,
    });
}

pub fn recheck(s: *const State, a: Allocator, work: *ir.revision.Work, diagnostic: *?api.Refusal) !void {
    const current = try snapshot(s, a);
    try work.charge(current.len);
    if (!std.mem.eql(u8, current, s.descriptor_snapshot)) return api.calls.fail(diagnostic, .InvalidDraft, null);
    const graph = try api.calls.derive(a, s.analysis, work, diagnostic);
    if (graph.functions.len != s.certificate.functions.len or graph.edges.len != s.certificate.edges.len) {
        return api.calls.fail(diagnostic, .InvalidDraft, null);
    }
    for (graph.functions, s.certificate.functions) |left, right| {
        if (left.operation != right.operation or left.entry != right.entry or
            left.generated != right.generated or left.generated_reachable != right.generated_reachable or left.takes_frame != right.takes_frame or
            left.reaches_generated_call != right.reaches_generated_call or
            left.component != right.component or !std.mem.eql(u8, left.symbol, right.symbol))
            return api.calls.fail(diagnostic, .InvalidDraft, left.operation);
    }
    for (graph.edges, s.certificate.edges) |left, right| if (!std.meta.eql(left, right)) {
        return api.calls.fail(diagnostic, .InvalidDraft, left.operation);
    };
    if (s.linkage.?.data.functions.len != graph.functions.len) return api.calls.fail(diagnostic, .InvalidDraft, null);
    for (s.linkage.?.data.functions, graph.functions, 0..) |bound, expected, i| {
        if (bound.partition.value != i + 1 or bound.entry != expected.entry or
            bound.takes_frame != expected.takes_frame or bound.reaches_generated_call != expected.reaches_generated_call or
            !std.mem.eql(u8, bound.symbol, expected.symbol)) return api.calls.fail(diagnostic, .InvalidDraft, expected.operation);
    }
    for (s.linkage.?.data.symbols) |symbol| {
        var found = false;
        for (graph.functions) |function| {
            try work.charge(function.symbol.len + symbol.symbol.len);
            if (!std.mem.eql(u8, symbol.symbol, function.symbol)) continue;
            const expected = try functionSignature(a, s.analysis, s.analysis.sourceOperation(function.operation), work, diagnostic);
            if (!std.mem.eql(u8, expected, symbol.signature)) return api.calls.fail(diagnostic, .InvalidDraft, function.operation);
            found = true;
        }
        if (!found) return api.calls.fail(diagnostic, .InvalidDraft, null);
    }
    for (graph.edges) |edge| {
        const bound = s.certificate.operations[edge.operation].operation;
        const call = @constCast(bound).interface(ir.interfaces.CallOpInterface) orelse return api.calls.fail(diagnostic, .InvalidDraft, edge.operation);
        const target_name = call.call(.getCalleeSymbol, .{}) orelse return api.calls.fail(diagnostic, .InvalidDraft, edge.operation);
        const target = try ir.SymbolTable.lookupNearestSymbolFromBounded(@constCast(bound), target_name, work) orelse return api.calls.fail(diagnostic, .InvalidDraft, edge.operation);
        const signature = target.interface(ir.interfaces.FunctionOpInterface) orelse return api.calls.fail(diagnostic, .InvalidDraft, edge.operation);
        const original = s.analysis.sourceOperation(graph.functions[edge.callee].operation).interface(ir.interfaces.FunctionOpInterface).?;
        if (signature.call(.getArgumentCount, .{}) != original.call(.getArgumentCount, .{}) or
            signature.call(.getResultCount, .{}) != original.call(.getResultCount, .{})) return api.calls.fail(diagnostic, .InvalidDraft, edge.operation);
        inline for (.{ true, false }) |argument| {
            const count = if (argument) original.call(.getArgumentCount, .{}) else original.call(.getResultCount, .{});
            for (0..count) |position| {
                const left = (if (argument) original.call(.getArgumentType, .{position}) else original.call(.getResultType, .{position})).?;
                const right = (if (argument) signature.call(.getArgumentType, .{position}) else signature.call(.getResultType, .{position})).?;
                const left_type = left.getDialectStorage() orelse return api.calls.fail(diagnostic, .InvalidDraft, edge.operation);
                const right_type = right.getDialectStorage() orelse return api.calls.fail(diagnostic, .InvalidDraft, edge.operation);
                try work.charge(left_type.name.len + left_type.param_key.len + right_type.name.len + right_type.param_key.len);
                if (!std.mem.eql(u8, left_type.name, right_type.name) or !std.mem.eql(u8, left_type.param_key, right_type.param_key)) return api.calls.fail(diagnostic, .InvalidDraft, edge.operation);
            }
        }
    }
    for (s.products) |row| {
        try work.charge(s.analysis.capacity().revision_words + s.analysis.capacity().operations);
        const bytes = try bytecode.encodeModule(a, @constCast(row.module));
        try work.charge(bytes.len);
        if (!std.mem.eql(u8, bytes, row.key.record.view().image)) return api.calls.fail(diagnostic, .InvalidDraft, null);
        if (!row.key.eql(row.plan.input.product)) return api.calls.fail(diagnostic, .InvalidDraft, null);
        if (row.partition.value != row.plan.input.partition.value) return api.calls.fail(diagnostic, .InvalidDraft, null);
        if (!row.plan.input.pipeline.eql(s.module.partition(row.partition).?.pipeline)) return api.calls.fail(diagnostic, .InvalidDraft, null);
        const inputs = row.key.record.inputs();
        if (!std.mem.eql(u8, inputs.options, s.options.compilation_inputs) or
            !std.mem.eql(u8, row.key.record.compilerManifest(), s.options.compiler_manifest))
            return api.calls.fail(diagnostic, .InvalidDraft, null);
        var dependencies = inputs.dependencies.iterator();
        const dependency = try dependencies.next() orelse return api.calls.fail(diagnostic, .InvalidDraft, null);
        if (!std.mem.eql(u8, dependency.role, "source") or
            !std.mem.eql(u8, dependency.exact, s.source_record.?.bytes()) or
            try dependencies.next() != null) return api.calls.fail(diagnostic, .InvalidDraft, null);
    }
    if (s.certificate.operations.len != s.analysis.capacity().operations) return api.calls.fail(diagnostic, .InvalidDraft, null);
    for (s.certificate.operations, 0..) |row, i| {
        try work.charge(s.certificate.operations.len);
        if (row.source != i or !s.context.containsOperation(row.operation)) return api.calls.fail(diagnostic, .InvalidDraft, @intCast(i));
        for (s.certificate.operations[0..i]) |previous| if (row.operation == previous.operation) {
            return api.calls.fail(diagnostic, .InvalidDraft, @intCast(i));
        };
        if (!std.mem.eql(u8, row.operation.name.name, s.analysis.sourceOperation(@intCast(i)).name.name)) {
            return api.calls.fail(diagnostic, .InvalidDraft, @intCast(i));
        }
        const expected: u64 = if (s.analysis.partitionOf(@intCast(i))) |p|
            graph.functions.len + p + 1
        else if (graph.functionOf(s.analysis, s.analysis.sourceOperation(@intCast(i)))) |f| f + 1 else 0;
        if (row.partition.value != expected) return api.calls.fail(diagnostic, .InvalidDraft, @intCast(i));
    }
}

fn snapshot(s: *const State, a: Allocator) ![]const u8 {
    const serialization = composition.module.serialization;
    var pipelines = serialization.pipeline.Pipelines{};
    for (s.module.partitions.items) |partition| _ = try pipelines.intern(partition.pipeline);
    var manifests = serialization.reference.Manifests{};
    for (s.products) |row| _ = try manifests.intern(row.key.record.compilerManifest());
    var writer = serialization.format.Writer.init(a);
    defer writer.deinit();
    try serialization.source.write(&writer, &s.module, &pipelines);
    try serialization.reference.writeManifests(&writer, &manifests);
    try serialization.linkage.write(&writer, s.linkage, &manifests);
    for (s.products) |row| {
        try writer.writeInt(u64, row.partition.value);
        try writer.writeString(row.plan.export_symbol);
        try writer.writeInt(u32, row.plan.abi_version);
        try writer.writeInt(u64, row.plan.id.value);
    }
    for (s.certificate.operations) |row| {
        try writer.writeInt(u32, row.source);
        try writer.writeInt(u64, row.partition.value);
        try writer.writeInt(u64, @intFromPtr(row.operation));
    }
    for (s.certificate.generated_calls) |row| {
        try writer.writeInt(u32, row.partition);
        try writer.writeInt(u32, row.function);
        try writer.writeInt(u64, @intFromPtr(row.operation));
    }
    for (s.certificate.boundaries) |key| {
        try writer.writeInt(u32, key.owner);
        try writer.writeInt(u32, key.index);
        try writer.writeTag(key.kind);
    }
    return try writer.finish();
}

pub fn provenance(location: ir.Location, symbol: []const u8) composition.source.ProvenanceSpec {
    return switch (location) {
        .file => |file| .{ .path = file.filename, .symbol = symbol, .line = file.line, .column = file.column },
        .file_range => |range| .{ .path = range.filename, .symbol = symbol, .line = range.start.line, .column = range.start.column },
        else => .{ .path = "choir.partition", .symbol = symbol },
    };
}

pub fn crossingPort(analysis: *const api.Analysis, ty: ir.Type, work: *ir.revision.Work, diagnostic: *?api.Refusal, dimensions: *api.Dimensions) !linkage.signature.Port {
    const request = analysis.configuration();
    for (request.routes) |route| {
        if (route.kind != .host) continue;
        const crossing = try route.view(ty, work, dimensions);
        if (crossing == .value) {
            return .{ .kind = .scalar, .view = crossing.value };
        }
        if (crossing == .reference) return .{ .kind = .reference, .view = linkage.signature.reference_view };
        if (arith.types.scalarKindFromType(ty) == .index) {
            return .{ .kind = .scalar, .view = .{ .dtype = .u64, .dimensions = &.{}, .byte_size = 8 } };
        }
    }
    var selected: ?composition.View = null;
    var candidate: api.Dimensions = undefined;
    for (request.routes) |route| {
        const crossing = try route.view(ty, work, if (selected == null) dimensions else &candidate);
        switch (crossing) {
            .value => |view| {
                if (selected) |old| if (!old.eql(view)) return api.calls.fail(diagnostic, .BoundaryViewMismatch, null);
                selected = view;
            },
            .reference => return api.calls.fail(diagnostic, .ReferenceCrossesPartition, null),
            .handle => return api.calls.fail(diagnostic, .HandleCrossesPartition, null),
            .none => {},
        }
    }
    return .{ .kind = .value, .view = selected orelse return api.calls.fail(diagnostic, .BoundaryTypeNotViewed, null) };
}

fn functionSignature(a: Allocator, analysis: *const api.Analysis, function: *ir.Operation, work: *ir.revision.Work, diagnostic: *?api.Refusal) ![]const u8 {
    const interface = function.interface(ir.interfaces.FunctionOpInterface).?;
    const inputs = try a.alloc(linkage.signature.Port, interface.call(.getArgumentCount, .{}));
    const outputs = try a.alloc(linkage.signature.Port, interface.call(.getResultCount, .{}));
    const dimensions = try a.alloc(api.Dimensions, inputs.len + outputs.len);
    for (inputs, 0..) |*port, i| port.* = try crossingPort(analysis, interface.call(.getArgumentType, .{i}).?, work, diagnostic, &dimensions[i]);
    for (outputs, 0..) |*port, i| port.* = try crossingPort(analysis, interface.call(.getResultType, .{i}).?, work, diagnostic, &dimensions[inputs.len + i]);
    return linkage.signature.encode(a, inputs, outputs);
}
