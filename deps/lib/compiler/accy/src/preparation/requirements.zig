const std = @import("std");
const choir = @import("choir");
const dialect = @import("accy_choir").dialect;
const ir = choir.ir;
const arith = choir.dialects.arith;
const facts = ir.interfaces.effects;
const proof = choir.backends.gpu.requirements.numeric_proof;
pub const coordinate_mapping = @import("requirements_mapping.zig");
pub const contextual = @import("requirements_context.zig").Adapter(Language);

pub const analysis_name = "accy-numeric-proof-recipes";
const passes = choir.passes;
const work = passes.pass.work;

pub const analysis_descriptor: passes.AnalysisDescriptor = .{
    .id = passes.analysisId(analysis_name),
    .name = analysis_name,
    .work_contract = .{ .identity = .{ .name = analysis_name, .version = 10 }, .estimate = workBounds },
};

pub fn getAnalysis(context: *passes.PassContext, root: *ir.Operation) !*Analysis {
    return @ptrCast(@alignCast(try context.getAnalysis(root, &analysis_descriptor, compute, cleanup)));
}

pub fn getIfRequired(context: *passes.PassContext, root: *ir.Operation) !?*const Analysis {
    if (try numericRoots(root) == 0) return null;
    return try getAnalysis(context, root);
}

fn compute(context: *passes.PassContext, root: *ir.Operation) !*anyopaque {
    const result = try context.allocator.create(Analysis);
    errdefer context.allocator.destroy(result);
    result.* = try Analysis.init(context.allocator, root);
    return @ptrCast(result);
}

fn cleanup(pointer: *anyopaque, allocator: std.mem.Allocator) void {
    const analysis: *Analysis = @ptrCast(@alignCast(pointer));
    analysis.deinit();
    allocator.destroy(analysis);
}

fn storageBound(counts: work.Census, roots: u64) !u64 {
    const values = 2 * proof.max_recipe_nodes;
    const frontier = 3 * values;
    const temporary = try work.add(try work.arrayListGrowth(*ir.Value, values), try work.arrayListGrowth(*ir.Value, frontier));
    const owned = try work.multiply(values + frontier, @sizeOf(*ir.Value));
    const tables = try work.add(try work.hashMapGrowth(*ir.Operation, usize, counts.operations), try work.hashMapGrowth(*ir.Value, void, counts.values));
    const recipes = try work.arrayListGrowth(Recipe, roots);
    return work.add(@sizeOf(Analysis), try work.add(tables, try work.add(recipes, try work.multiply(roots, try work.add(temporary, owned)))));
}

pub fn workspaceBound(root: *ir.Operation) !u64 {
    return storageBound(try work.Census.inspect(root), try numericRoots(root));
}

fn numericRoots(root: *ir.Operation) !u64 {
    const Counter = struct {
        roots: u64 = 0,
        fn visit(self: *@This(), op: *ir.Operation) !ir.WalkResult {
            if (!std.mem.eql(u8, op.name.getDialectNamespace(), "accy")) return .advance;
            var storage: [16]facts.Fact = undefined;
            const declared = try facts.collectInto(op, &storage);
            if (!declared.complete) return .advance;
            for (declared.records) |fact| {
                if (fact == .requirement and domainFor(op, fact.requirement.kind) != null) {
                    self.roots = try work.add(self.roots, 1);
                    break;
                }
            }
            return .advance;
        }
    };
    var count: Counter = .{};
    _ = try root.walk(.{ .order = .pre_order }, &count, Counter.visit);
    return count.roots;
}

pub fn workBounds(input: work.Input) !work.Bounds {
    const counts = try work.Census.inspect(input.operation);
    const roots = try numericRoots(input.operation);
    const bytes = try storageBound(counts, roots);
    const visits = try work.multiply(4 * proof.max_recipe_nodes * proof.max_recipe_nodes, try work.multiply(try work.add(roots, 1), try work.add(try work.add(counts.input_bytes, counts.atoms), 1)));
    return .{ .work = .{ .input_bytes = counts.input_bytes, .output_bytes = bytes, .structural_visits = visits, .analysis_computations = 1, .allocation_capacity = bytes }, .workspace = bytes, .retained_storage = bytes };
}

pub const Recipe = struct {
    root: *ir.Operation,
    requirements: std.EnumSet(facts.RequirementKind),
    interior: []const *ir.Value,
    frontier: []const *ir.Value,

    pub fn containsInterior(self: Recipe, value: *ir.Value) bool {
        for (self.interior) |member| if (member == value) return true;
        return false;
    }

    pub fn holds(self: Recipe, op: *ir.Operation) bool {
        if (op == self.root) return true;
        for (op.results.items) |*result| if (self.containsInterior(result)) return true;
        return false;
    }

    pub fn crossesInterior(self: Recipe, producer: *ir.Value, consumer: *ir.Operation) bool {
        if (!self.containsInterior(producer)) return false;
        if (consumer == self.root) return true;
        for (consumer.results.items) |*result| if (self.containsInterior(result)) return true;
        return false;
    }
};

pub const Analysis = struct {
    allocator: std.mem.Allocator,
    recipes: std.ArrayListUnmanaged(Recipe) = .empty,
    roots: std.AutoHashMapUnmanaged(*ir.Operation, usize) = .empty,
    interiors: std.AutoHashMapUnmanaged(*ir.Value, void) = .empty,

    pub fn init(allocator: std.mem.Allocator, root: *ir.Operation) !Analysis {
        var result = Analysis{ .allocator = allocator };
        errdefer result.deinit();
        _ = try root.walk(.{ .order = .pre_order }, &result, visit);
        return result;
    }

    pub fn deinit(self: *Analysis) void {
        for (self.recipes.items) |recipe| {
            self.allocator.free(recipe.interior);
            self.allocator.free(recipe.frontier);
        }
        self.recipes.deinit(self.allocator);
        self.roots.deinit(self.allocator);
        self.interiors.deinit(self.allocator);
    }

    pub fn proofFor(self: *const Analysis, root: *ir.Operation) ?Recipe {
        return self.recipes.items[self.roots.get(root) orelse return null];
    }

    pub fn isInterior(self: *const Analysis, value: *ir.Value) bool {
        return self.interiors.contains(value);
    }

    fn visit(self: *Analysis, op: *ir.Operation) !ir.WalkResult {
        if (!std.mem.eql(u8, op.name.getDialectNamespace(), "accy")) return .advance;
        var storage: [16]facts.Fact = undefined;
        const declared = try facts.collectInto(op, &storage);
        if (!declared.complete) return .advance;
        var interior: std.ArrayListUnmanaged(*ir.Value) = .empty;
        defer interior.deinit(self.allocator);
        var checked = std.EnumSet(facts.RequirementKind).empty;
        for (declared.records) |fact| {
            if (fact != .requirement) continue;
            const requirement = fact.requirement.kind;
            const domain = domainFor(op, requirement) orelse continue;
            const operand = op.getOperand(if (requirement == .conversion_representable) 0 else 1) orelse continue;
            var witness: proof.Recipe = .{};
            const accepted = proof.Solver(Language).prove(operand, domain, &witness) catch |err| switch (err) {
                error.RecipeBudgetExceeded => false,
            };
            if (!accepted) return .advance;
            checked.insert(requirement);
            for (witness.interior()) |value| {
                if (contains(interior.items, value)) continue;
                try interior.append(self.allocator, value);
            }
        }
        if (interior.items.len == 0) return .advance;
        var frontier: std.ArrayListUnmanaged(*ir.Value) = .empty;
        defer frontier.deinit(self.allocator);
        for (interior.items) |value| {
            const def = defining(value) orelse return .advance;
            if (def.getBlock() != op.getBlock()) return .advance;
            if (def.regions.items.len != 0) return .advance;
            for (def.getOperandValues()) |operand| {
                if (contains(interior.items, operand) or contains(frontier.items, operand)) continue;
                try frontier.append(self.allocator, operand);
            }
        }
        try self.recipes.ensureUnusedCapacity(self.allocator, 1);
        try self.roots.ensureUnusedCapacity(self.allocator, 1);
        var additional: u32 = 0;
        for (interior.items) |value| if (!self.interiors.contains(value)) {
            additional += 1;
        };
        try self.interiors.ensureUnusedCapacity(self.allocator, additional);
        const owned_interior = try self.allocator.dupe(*ir.Value, interior.items);
        errdefer self.allocator.free(owned_interior);
        const owned_frontier = try self.allocator.dupe(*ir.Value, frontier.items);
        errdefer self.allocator.free(owned_frontier);
        self.recipes.appendAssumeCapacity(.{ .root = op, .requirements = checked, .interior = owned_interior, .frontier = owned_frontier });
        self.roots.putAssumeCapacity(op, self.recipes.items.len - 1);
        for (interior.items) |value| self.interiors.putAssumeCapacity(value, {});
        return .advance;
    }
};

pub fn proveContextual(query: proof.Query, recipe: *proof.Recipe) proof.Error!bool {
    return proof.Solver(Language).proveQuery(query, recipe);
}

fn contains(values: []const *ir.Value, value: *ir.Value) bool {
    for (values) |known| if (known == value) return true;
    return false;
}

fn defining(value: *ir.Value) ?*ir.Operation {
    return if (value.getDefiningOp()) |op| @ptrCast(@alignCast(op)) else null;
}

fn domainFor(op: *ir.Operation, requirement: facts.RequirementKind) ?proof.Domain {
    switch (requirement) {
        .nonzero, .quotient_representable => if (!Language.is(op.name.name, "arith", &.{ "div", "rem" })) return null,
        .in_bounds => if (!Language.is(op.name.name, "arith", &.{ "shl", "shr", "ushr" })) return null,
        .conversion_representable => if (!Language.is(op.name.name, "arith", &.{"cast"})) return null,
        else => return null,
    }
    const result = op.getResult(0) orelse return null;
    const dtype = dialect.tensorDType(result.type) catch return null;
    if (!dtype.isSignedInt() and !dtype.isUnsignedInt()) return null;
    return .{
        .requirement = requirement,
        .bits = @intCast(dtype.sizeOf() * 8),
        .signed = dtype.isSignedInt(),
        .dividend = if (requirement == .quotient_representable) op.getOperand(0) else null,
        .source = if (requirement == .conversion_representable) Language.kind((op.getOperand(0) orelse return null).type) else null,
    };
}

fn declaredContextualQueries(op: *ir.Operation, index_bits: u7, generation: u64, buffer: *[4]proof.Query) ![]const proof.Query {
    if (!std.mem.eql(u8, op.name.getDialectNamespace(), "accy")) return buffer[0..0];
    const control = op.getBlock() orelse return buffer[0..0];
    var storage: [16]facts.Fact = undefined;
    const declared = try facts.collectInto(op, &storage);
    if (!declared.complete) return buffer[0..0];
    var count: usize = 0;
    for (declared.records) |fact| {
        if (fact != .requirement) continue;
        const requirement = fact.requirement.kind;
        const domain = domainFor(op, requirement) orelse continue;
        const value = op.getOperand(if (requirement == .conversion_representable) 0 else 1) orelse continue;
        const source = Language.kind(value.type) orelse continue;
        const destination = if (requirement == .conversion_representable) Language.kind((op.getResult(0) orelse continue).type) else null;
        const goal: proof.Goal = switch (requirement) {
            .nonzero => .nonzero,
            .quotient_representable => .{ .quotient_representable = .{ .dividend = domain.dividend.?, .signed = domain.signed } },
            .in_bounds => .{ .shift_count = .{ .width = domain.bits } },
            .conversion_representable => .{ .conversion_representable = .{ .destination = destination.? } },
            else => continue,
        };
        const query = proof.Query{ .goal = goal, .value = value, .source = source, .destination = destination, .profile = op.context.arithmetic_policy.canonicalBytes(), .target_index_bits = index_bits, .root = op, .index_context = .whole_tensor, .control = control, .generation = generation };
        var duplicate = false;
        for (buffer[0..count]) |prior| if (proof.Query.eql(prior, query)) {
            duplicate = true;
            break;
        };
        if (duplicate) continue;
        if (count == buffer.len) return error.InvalidArtifact;
        buffer[count] = query;
        count += 1;
    }
    if (std.mem.eql(u8, op.name.name, dialect.AccyDialect.GatherOp.operation_name)) {
        if (op.getNumOperands() != 2) return buffer[0..count];
        const input = dialect.tensorTypeView(op.getOperand(0).?.type) catch return buffer[0..count];
        const axis = (op.getAttrAs(ir.Attribute.IntegerAttr, "axis") orelse return buffer[0..count]).getValue();
        if (axis < 0) return buffer[0..count];
        const extent = Language.dimension(input, @intCast(axis)) orelse return buffer[0..count];
        if (extent <= 0) return buffer[0..count];
        const value = op.getOperand(1).?;
        const source = Language.kind(value.type) orelse return buffer[0..count];
        if (count == buffer.len) return error.InvalidArtifact;
        buffer[count] = .{ .goal = .{ .index_within_extent = .{ .extent = @intCast(extent) } }, .value = value, .source = source, .destination = null, .profile = op.context.arithmetic_policy.canonicalBytes(), .target_index_bits = index_bits, .root = op, .index_context = .whole_tensor, .control = control, .generation = generation };
        count += 1;
    }
    return buffer[0..count];
}

const Language = struct {
    pub const query_capacity = 4;
    pub const declaredQueries = declaredContextualQueries;
    pub fn kind(typ: ir.Type) ?arith.ScalarKind {
        return switch (dialect.tensorDType(typ) catch return null) {
            .i1 => .bool,
            inline else => |dtype| @field(arith.ScalarKind, @tagName(dtype)),
        };
    }

    pub fn is(name: []const u8, comptime namespace: []const u8, comptime names: []const []const u8) bool {
        if (!std.mem.eql(u8, namespace, "arith")) return false;
        inline for (names) |suffix| {
            const translated = if (comptime std.mem.eql(u8, suffix, "cmp")) "compare" else if (comptime std.mem.eql(u8, suffix, "cast")) "convert" else suffix;
            if (std.mem.eql(u8, name, "accy." ++ translated)) return true;
        }
        return false;
    }

    pub fn predicate(op: *ir.Operation) ?arith.CmpPredicate {
        const attr = op.getAttrAs(ir.Attribute.DialectAttr, "compare_direction") orelse return null;
        inline for (std.meta.tags(arith.CmpPredicate)) |tag| {
            if (std.mem.eql(u8, attr.payload, @tagName(tag))) {
                const operand = op.getOperand(0) orelse return null;
                const dtype = dialect.tensorDType(operand.type) catch return null;
                if (dtype.isUnsignedInt()) return switch (tag) {
                    .lt => .ult,
                    .le => .ule,
                    .gt => .ugt,
                    .ge => .uge,
                    else => tag,
                };
                return tag;
            }
        }
        return null;
    }

    pub fn transparent(value: *ir.Value) ?*ir.Value {
        const op = defining(value) orelse return null;
        if (!is(op.name.name, "arith", &.{ "broadcast", "broadcast_in_dim", "reshape" })) return null;
        if (op.getNumOperands() != 1) return null;
        return op.getOperand(0);
    }

    pub fn validMapping(value: *ir.Value, index_bits: u7) bool {
        const view = dialect.tensorTypeView(value.type) catch return false;
        const elements = view.elementCount() catch return false;
        if (index_bits == 32 and elements > std.math.maxInt(u32)) return false;
        const op = defining(value) orelse return true;
        if (is(op.name.name, "arith", &.{"constant"})) {
            const bytes = (dialect.AccyDialect.ConstantOp{ .op = op }).getPayload() orelse return false;
            const expected = std.math.mul(u64, elements, view.dtype.sizeOf()) catch return false;
            return bytes.len == expected;
        }
        if (is(op.name.name, "arith", &.{"iota"})) {
            const axis = (op.getAttrAs(ir.Attribute.IntegerAttr, "iota_dimension") orelse return false).getValue();
            if (axis < 0 or axis >= view.rank()) return false;
            var dimensions = std.mem.splitScalar(u8, view.dimensions, 'x');
            while (dimensions.next()) |word| {
                if ((std.fmt.parseInt(i64, word, 10) catch return false) <= 0) return false;
            }
            return true;
        }
        if (is(op.name.name, "arith", &.{ "cast", "bitcast" })) {
            if (op.getNumOperands() != 1) return false;
            const input = dialect.tensorTypeView(op.getOperand(0).?.type) catch return false;
            if (!std.mem.eql(u8, input.dimensions, view.dimensions)) return false;
            const bitcast = is(op.name.name, "arith", &.{"bitcast"});
            if (bitcast and input.dtype.sizeOf() != view.dtype.sizeOf()) return false;
            const attr_name = if (bitcast) "bitcast_to" else "convert_to";
            const expected = if (bitcast) dialect.AccyDialect.BitcastOp.dialectAttrName("bitcast_to") else dialect.AccyDialect.ConvertOp.dialectAttrName("convert_to");
            const attr = op.getAttr(attr_name) orelse return false;
            if (!std.mem.eql(u8, attr.abstract.name, expected)) return false;
            const payload = (attr.cast(ir.Attribute.DialectAttr) orelse return false).payload;
            return std.mem.eql(u8, payload, @tagName(view.dtype));
        }
        if (is(op.name.name, "arith", &.{ "add", "sub", "mul", "min", "max", "div", "rem", "abs", "floor", "trunc" })) {
            for (op.getOperandValues()) |operand| if (!operand.type.eql(value.type)) return false;
        }
        const input = transparent(value) orelse return true;
        const source = dialect.tensorTypeView(input.type) catch return false;
        if (source.dtype != view.dtype) return false;
        const input_elements = source.elementCount() catch return false;
        if (index_bits == 32 and input_elements > std.math.maxInt(u32)) return false;
        if (is(op.name.name, "arith", &.{"broadcast"})) {
            const sizes = listPayload(op, "sizes", dialect.AccyDialect.BroadcastOp.dialectAttrName("sizes")) orelse return false;
            const count = sizes.len / @sizeOf(i64);
            if (view.rank() != count + source.rank()) return false;
            for (0..count) |index| if (listValue(sizes, index) != dimension(view, index)) return false;
            for (0..source.rank()) |index| if (dimension(source, index) != dimension(view, count + index)) return false;
            return true;
        }
        if (is(op.name.name, "arith", &.{"reshape"})) {
            const shape = listPayload(op, "new_shape", dialect.AccyDialect.ReshapeOp.dialectAttrName("new_shape")) orelse return false;
            return input_elements == elements and shapeMatches(shape, view);
        }
        const shape = listPayload(op, "result_shape", dialect.AccyDialect.BroadcastInDimOp.dialectAttrName("result_shape")) orelse return false;
        const mapping = listPayload(op, "broadcast_dims", dialect.AccyDialect.BroadcastInDimOp.dialectAttrName("broadcast_dims")) orelse return false;
        if (!shapeMatches(shape, view) or mapping.len / @sizeOf(i64) != source.rank()) return false;
        for (0..source.rank()) |index| {
            const axis = listValue(mapping, index);
            if (axis < 0 or axis >= view.rank()) return false;
            for (0..index) |previous| if (listValue(mapping, previous) == axis) return false;
            const size = dimension(source, index) orelse return false;
            if (size != 1 and size != dimension(view, @intCast(axis))) return false;
        }
        return true;
    }

    pub fn numericalZero(original: *ir.Value) proof.Error!?proof.Recipe {
        const source = try literalSource(original);
        const op = defining(source.value) orelse return null;
        if (!is(op.name.name, "arith", &.{"constant"})) return null;
        const payload = (dialect.AccyDialect.ConstantOp{ .op = op }).getPayload() orelse return null;
        const dtype = dialect.tensorDType(source.value.type) catch return null;
        if (payload.len == 0 or payload.len % dtype.sizeOf() != 0) return null;
        var offset: usize = 0;
        while (offset < payload.len) : (offset += dtype.sizeOf()) {
            const zero = switch (dtype) {
                .f16, .bf16 => std.mem.bytesToValue(u16, payload[offset..][0..2]) & 0x7fff == 0,
                .f32 => std.mem.bytesToValue(u32, payload[offset..][0..4]) & 0x7fffffff == 0,
                .f64 => std.mem.bytesToValue(u64, payload[offset..][0..8]) & 0x7fffffffffffffff == 0,
                else => return null,
            };
            if (!zero) return null;
        }
        return source.dependencies;
    }

    pub fn iota(value: *ir.Value, _: u7) proof.Error!?proof.ranges.Integer {
        const op = defining(value) orelse return null;
        if (!is(op.name.name, "arith", &.{"iota"})) return null;
        const view = dialect.tensorTypeView(value.type) catch return null;
        const axis = (op.getAttrAs(ir.Attribute.IntegerAttr, "iota_dimension") orelse return null).getValue();
        if (axis < 0) return null;
        const extent = dimension(view, @intCast(axis)) orelse return null;
        if (extent <= 0) return null;
        return .{ .lower = 0, .upper = extent - 1 };
    }

    fn dimension(view: dialect.TensorTypeView, index: usize) ?i64 {
        if (view.dimensions.len == 0) return null;
        var dimensions = std.mem.splitScalar(u8, view.dimensions, 'x');
        var axis: usize = 0;
        while (dimensions.next()) |word| : (axis += 1) {
            if (axis == index) return std.fmt.parseInt(i64, word, 10) catch null;
        }
        return null;
    }

    fn listPayload(op: *ir.Operation, name: []const u8, expected: []const u8) ?[]const u8 {
        const attr = op.getAttr(name) orelse return null;
        if (!std.mem.eql(u8, attr.abstract.name, expected)) return null;
        const payload = (attr.cast(ir.Attribute.DialectAttr) orelse return null).payload;
        if (payload.len % @sizeOf(i64) != 0) return null;
        return payload;
    }

    fn listValue(payload: []const u8, index: usize) i64 {
        return std.mem.bytesToValue(i64, payload[index * @sizeOf(i64) ..][0..@sizeOf(i64)]);
    }

    fn shapeMatches(payload: []const u8, view: dialect.TensorTypeView) bool {
        if (payload.len / @sizeOf(i64) != view.rank()) return false;
        for (0..view.rank()) |index| if (listValue(payload, index) != dimension(view, index)) return false;
        return true;
    }

    pub fn int(original: *ir.Value) proof.Error!?proof.Evidence(i64) {
        const source = try literalSource(original);
        const value = source.value;
        const bytes = constant(value) orelse return null;
        const number: i64 = switch (dialect.tensorDType(value.type) catch return null) {
            .i1 => @intFromBool(bytes[0] != 0),
            inline .i8, .i16, .i32, .i64 => |dtype| std.mem.bytesToValue(dtype.ZigType(), bytes),
            inline .u8, .u16, .u32, .u64 => |dtype| @bitCast(@as(u64, std.mem.bytesToValue(dtype.ZigType(), bytes))),
            else => return null,
        };
        return .{ .value = number, .dependencies = source.dependencies };
    }

    pub fn float(original: *ir.Value) proof.Error!?proof.Evidence(f64) {
        var source = try literalSource(original);
        const value = source.value;
        if (constant(value)) |bytes| {
            const number: f64 = switch (dialect.tensorDType(value.type) catch return null) {
                .f16 => std.mem.bytesToValue(f16, bytes),
                .bf16 => @as(f32, @bitCast(@as(u32, std.mem.bytesToValue(u16, bytes)) << 16)),
                .f32 => std.mem.bytesToValue(f32, bytes),
                .f64 => std.mem.bytesToValue(f64, bytes),
                else => return null,
            };
            return .{ .value = number, .dependencies = source.dependencies };
        }
        const op = defining(value) orelse return null;
        if (!is(op.name.name, "arith", &.{"bitcast"}) or op.getNumOperands() != 1) return null;
        const input = op.getOperand(0).?;
        const input_dtype = dialect.tensorDType(input.type) catch return null;
        const target = dialect.tensorDType(value.type) catch return null;
        if ((!input_dtype.isSignedInt() and !input_dtype.isUnsignedInt()) or input_dtype.sizeOf() != target.sizeOf()) return null;
        const integer = (try int(input)) orelse return null;
        try source.dependencies.merge(integer.dependencies);
        const bits: u64 = @bitCast(integer.value);
        const number: f64 = switch (target) {
            .f16 => @as(f16, @bitCast(@as(u16, @truncate(bits)))),
            .bf16 => @as(f32, @bitCast(@as(u32, @as(u16, @truncate(bits))) << 16)),
            .f32 => @as(f32, @bitCast(@as(u32, @truncate(bits)))),
            .f64 => @bitCast(bits),
            else => return null,
        };
        return .{ .value = number, .dependencies = source.dependencies };
    }

    fn literalSource(value: *ir.Value) proof.Error!proof.Evidence(*ir.Value) {
        var result = proof.Evidence(*ir.Value){ .value = value };
        for (0..proof.max_recipe_nodes) |_| {
            try result.dependencies.add(result.value);
            result.value = transparent(result.value) orelse return result;
        }
        return error.RecipeBudgetExceeded;
    }

    fn constant(value: *ir.Value) ?[]const u8 {
        const op = defining(value) orelse return null;
        if (!is(op.name.name, "arith", &.{"constant"})) return null;
        const payload = (dialect.AccyDialect.ConstantOp{ .op = op }).getPayload() orelse return null;
        const width = (dialect.tensorDType(value.type) catch return null).sizeOf();
        if (payload.len == 0 or payload.len % width != 0) return null;
        const first = payload[0..width];
        var offset: usize = width;
        while (offset < payload.len) : (offset += width) {
            if (!std.mem.eql(u8, first, payload[offset..][0..width])) return null;
        }
        return first;
    }
};

fn checkRecipeAllocation(allocator: std.mem.Allocator, root: *ir.Operation) !void {
    var analysis = try Analysis.init(allocator, root);
    defer analysis.deinit();
}

fn contextualQuery(value: *ir.Value, root: *ir.Operation, goal: proof.Goal, index_bits: u7) proof.Query {
    return .{
        .goal = goal,
        .value = value,
        .source = Language.kind(value.type).?,
        .destination = switch (goal) {
            .conversion_representable => |item| item.destination,
            .exact_integer_to_float => |item| item.destination,
            else => null,
        },
        .profile = root.context.arithmetic_policy.canonicalBytes(),
        .target_index_bits = index_bits,
        .root = root,
        .index_context = .whole_tensor,
        .control = root.getBlock().?,
        .generation = 1,
    };
}

fn replayContextualAfterMaterialization(original: proof.Query, recipe: proof.Recipe) !void {
    const allocator = std.testing.allocator;
    var materialized: std.AutoHashMapUnmanaged(*ir.Value, *ir.Value) = .empty;
    defer materialized.deinit(allocator);
    const nodes = try allocator.alloc(*ir.Operation, recipe.len + 1);
    defer allocator.free(nodes);
    nodes[0] = original.root;
    for (recipe.interior(), nodes[1..]) |value, *node| node.* = defining(value).?;
    for (nodes) |op| {
        for (0..op.getNumOperands()) |index| {
            const operand = op.getOperand(index).?;
            if (recipe.contains(operand)) continue;
            const entry = try materialized.getOrPut(allocator, operand);
            if (!entry.found_existing) entry.value_ptr.* = try original.control.addArgument(operand.type, .unknown);
            op.setOperandValue(@intCast(index), entry.value_ptr.*);
        }
    }
    var query = original;
    query.generation += 1;
    if (materialized.get(query.value)) |value| query.value = value;
    var replay: proof.Recipe = .{};
    try std.testing.expect(try proveContextual(query, &replay));
}
