const std = @import("std");
const choir = @import("choir");
const ir = choir.ir;
const dialect = @import("accy_choir").dialect;
const source_snapshot = @import("source_snapshot.zig");
const target = @import("target.zig");
pub const mapping = choir.backends.gpu.requirements.numeric_proof.mapping;
pub const identity = choir.work.Version{ .name = "accy-numeric-coordinate-program", .version = mapping.contract_version };
pub const Error = mapping.Error || source_snapshot.Error || error{OutOfMemory};

pub const Capture = struct {
    allocator: std.mem.Allocator,
    owner: *const source_snapshot.Identity,
    root: *ir.Operation,
    source_generation: u64,
    index_bits: u7,
    control: *ir.Block,
    producer: *ir.Operation,
    source: *ir.Value,
    result: *ir.Value,
    source_type: ir.Type,
    result_type: ir.Type,
    shape_attribute: ir.Attribute,
    mapping_attribute: ?ir.Attribute,
    target_profile: ?target.BackendTargetProfile,
    program: mapping.Program,
    metadata_visits: u64,
    storage: struct { source: []i64, result: []i64, associations: []i64, terms: []mapping.Term },

    pub fn init(allocator: std.mem.Allocator, owner: *const source_snapshot.Identity, result: *ir.Value, index_bits: u7, budget: *mapping.Budget) Error!Capture {
        const root = owner.root();
        const generation = owner.generation();
        try owner.require(root, generation);
        const producer: *ir.Operation = @ptrCast(@alignCast(result.getDefiningOp() orelse return error.InvalidCoordinateMap));
        if (!try within(root, producer, budget)) return error.InvalidCoordinateMap;
        if (producer.getNumOperands() != 1 or producer.getNumResults() != 1) return error.InvalidCoordinateMap;
        const kind = operationKind(producer) orelse return error.InvalidCoordinateMap;
        const source = producer.getOperand(0).?;
        const from = dialect.tensorTypeView(source.type) catch return error.InvalidCoordinateMap;
        const to = dialect.tensorTypeView(result.type) catch return error.InvalidCoordinateMap;
        if (from.dtype != to.dtype) return error.InvalidCoordinateMap;
        const profile = target.readBackendTargetProfile(root);
        if (profile) |declared| if (target.indexBits(declared.artifact_format) != index_bits) return error.InvalidCoordinateMap;
        const shape_name = shapeName(producer);
        const shape = try list(producer, shape_name.name, shape_name.dialect_name);
        const axes = if (is(producer, "accy.broadcast_in_dim")) try list(producer, "broadcast_dims", dialect.AccyDialect.BroadcastInDimOp.dialectAttrName("broadcast_dims")) else null;
        const words = std.math.add(u64, std.math.add(u64, from.dimensions.len, to.dimensions.len) catch return error.WorkOverflow, std.math.add(u64, shape.payload.len, if (axes) |value| value.payload.len else 0) catch return error.WorkOverflow) catch return error.WorkOverflow;
        const metadata_visits = std.math.add(u64, words, 32) catch return error.WorkOverflow;
        try budget.charge(.{ .structural_visits = metadata_visits, .storage_bytes = try storageBound(from.rank(), to.rank(), kind) });
        var construction = try budget.reserve(try mapping.Program.constructionCost(from.rank(), to.rank()));
        const source_dimensions = try allocator.alloc(i64, from.rank());
        errdefer allocator.free(source_dimensions);
        const result_dimensions = try allocator.alloc(i64, to.rank());
        errdefer allocator.free(result_dimensions);
        const associations = try allocator.alloc(i64, if (kind == .broadcast) from.rank() else 0);
        errdefer allocator.free(associations);
        const terms = try allocator.alloc(mapping.Term, if (kind == .broadcast) from.rank() else 0);
        errdefer allocator.free(terms);
        try dimensions(from, source_dimensions);
        try dimensions(to, result_dimensions);
        if (is(producer, "accy.broadcast")) {
            const prefix = shape.payload.len / @sizeOf(i64);
            if (to.rank() != (std.math.add(usize, prefix, from.rank()) catch return error.WorkOverflow)) return error.InvalidCoordinateMap;
            for (0..prefix) |axis| if (word(shape.payload, axis) != result_dimensions[axis]) return error.InvalidCoordinateMap;
            for (source_dimensions, associations, 0..) |extent, *axis, position| {
                if (extent != result_dimensions[prefix + position]) return error.InvalidCoordinateMap;
                axis.* = @intCast(prefix + position);
            }
        } else {
            if (shape.payload.len / @sizeOf(i64) != result_dimensions.len) return error.InvalidCoordinateMap;
            for (result_dimensions, 0..) |extent, axis| if (word(shape.payload, axis) != extent) return error.InvalidCoordinateMap;
            if (axes) |declared| {
                if (declared.payload.len / @sizeOf(i64) != associations.len) return error.InvalidCoordinateMap;
                for (associations, 0..) |*axis, position| axis.* = word(declared.payload, position);
            }
        }
        const program = try mapping.Program.init(kind, source_dimensions, result_dimensions, associations, index_bits, terms, &construction);
        return .{ .allocator = allocator, .owner = owner, .root = root, .source_generation = generation, .index_bits = index_bits, .control = producer.getBlock() orelse return error.InvalidCoordinateMap, .producer = producer, .source = source, .result = result, .source_type = source.type, .result_type = result.type, .shape_attribute = shape.attribute, .mapping_attribute = if (axes) |declared| declared.attribute else null, .target_profile = profile, .program = program, .metadata_visits = metadata_visits, .storage = .{ .source = source_dimensions, .result = result_dimensions, .associations = associations, .terms = terms } };
    }

    pub fn require(self: *const Capture, budget: *mapping.Budget) Error!void {
        var cost = try mapping.Program.constructionCost(self.storage.source.len, self.storage.result.len);
        cost.structural_visits = std.math.add(u64, cost.structural_visits, self.metadata_visits) catch return error.WorkOverflow;
        try budget.charge(cost);
        try self.owner.require(self.root, self.source_generation);
        if (!try within(self.root, self.producer, budget)) return error.InvalidCoordinateMap;
        if (self.program.source_dimensions.ptr != self.storage.source.ptr or self.program.source_dimensions.len != self.storage.source.len or self.program.result_dimensions.ptr != self.storage.result.ptr or self.program.result_dimensions.len != self.storage.result.len or self.program.associations.ptr != self.storage.associations.ptr or self.program.associations.len != self.storage.associations.len or self.program.terms.ptr != self.storage.terms.ptr or self.program.terms.len > self.storage.terms.len) return error.InvalidCoordinateMap;
        if (self.producer.getBlock() != self.control or self.program.index_bits != self.index_bits) return error.InvalidCoordinateMap;
        try self.program.validate();
        const from = dialect.tensorTypeView(self.source.type) catch return error.InvalidCoordinateMap;
        const to = dialect.tensorTypeView(self.result.type) catch return error.InvalidCoordinateMap;
        if (!matchesDimensions(from, self.program.source_dimensions) or !matchesDimensions(to, self.program.result_dimensions)) return error.InvalidCoordinateMap;
        if (self.producer.getOperand(0) != self.source or self.producer.getResult(0) != self.result or !self.source.type.eql(self.source_type) or !self.result.type.eql(self.result_type)) return error.InvalidCoordinateMap;
        if (operationKind(self.producer) != self.program.kind) return error.InvalidCoordinateMap;
        const name = shapeName(self.producer);
        const shape = self.producer.getAttr(name.name) orelse return error.InvalidCoordinateMap;
        if (!shape.eql(self.shape_attribute)) return error.InvalidCoordinateMap;
        if (self.mapping_attribute) |expected| {
            const current = self.producer.getAttr("broadcast_dims") orelse return error.InvalidCoordinateMap;
            if (!current.eql(expected)) return error.InvalidCoordinateMap;
            const payload = current.cast(ir.Attribute.DialectAttr).?.payload;
            if (payload.len / @sizeOf(i64) != self.program.associations.len) return error.InvalidCoordinateMap;
            for (self.program.associations, 0..) |axis, position| if (axis != word(payload, position)) return error.InvalidCoordinateMap;
        }
        if (is(self.producer, "accy.broadcast")) {
            const payload = shape.cast(ir.Attribute.DialectAttr).?.payload;
            const prefix = payload.len / @sizeOf(i64);
            for (self.program.associations, 0..) |axis, position| if (axis != std.math.add(usize, prefix, position) catch return error.WorkOverflow) return error.InvalidCoordinateMap;
        }
        const current = target.readBackendTargetProfile(self.root);
        if (self.target_profile) |expected| {
            if (!expected.eql(current orelse return error.StaleSourceSnapshot)) return error.StaleSourceSnapshot;
        } else if (current != null) return error.StaleSourceSnapshot;
    }

    pub fn deinit(self: *Capture) void {
        self.allocator.free(self.storage.source);
        self.allocator.free(self.storage.result);
        self.allocator.free(self.storage.associations);
        self.allocator.free(self.storage.terms);
        self.* = undefined;
    }
};

pub fn storageBound(source_rank: usize, result_rank: usize, kind: mapping.Kind) Error!u64 {
    const dimensions_count = std.math.add(u64, source_rank, result_rank) catch return error.WorkOverflow;
    const dimensions_bytes = std.math.mul(u64, dimensions_count, @sizeOf(i64)) catch return error.WorkOverflow;
    const mapping_bytes = if (kind == .broadcast) std.math.mul(u64, source_rank, @sizeOf(i64) + @sizeOf(mapping.Term)) catch return error.WorkOverflow else 0;
    return std.math.add(u64, std.math.add(u64, dimensions_bytes, mapping_bytes) catch return error.WorkOverflow, @sizeOf(Capture) + 4 * @alignOf(mapping.Term)) catch return error.WorkOverflow;
}

fn is(op: *ir.Operation, name: []const u8) bool {
    return std.mem.eql(u8, op.name.name, name);
}
fn operationKind(op: *ir.Operation) ?mapping.Kind {
    if (is(op, "accy.reshape")) return .reshape;
    if (is(op, "accy.broadcast") or is(op, "accy.broadcast_in_dim")) return .broadcast;
    return null;
}
fn shapeName(op: *ir.Operation) struct { name: []const u8, dialect_name: []const u8 } {
    if (is(op, "accy.reshape")) return .{ .name = "new_shape", .dialect_name = dialect.AccyDialect.ReshapeOp.dialectAttrName("new_shape") };
    if (is(op, "accy.broadcast")) return .{ .name = "sizes", .dialect_name = dialect.AccyDialect.BroadcastOp.dialectAttrName("sizes") };
    return .{ .name = "result_shape", .dialect_name = dialect.AccyDialect.BroadcastInDimOp.dialectAttrName("result_shape") };
}
const List = struct { attribute: ir.Attribute, payload: []const u8 };
fn list(op: *ir.Operation, name: []const u8, expected: []const u8) Error!List {
    const attribute = op.getAttr(name) orelse return error.InvalidCoordinateMap;
    if (!std.mem.eql(u8, attribute.abstract.name, expected)) return error.InvalidCoordinateMap;
    const value = attribute.cast(ir.Attribute.DialectAttr) orelse return error.InvalidCoordinateMap;
    if (value.payload.len % @sizeOf(i64) != 0) return error.InvalidCoordinateMap;
    return .{ .attribute = attribute, .payload = value.payload };
}
fn word(payload: []const u8, index: usize) i64 {
    return std.mem.bytesToValue(i64, payload[index * @sizeOf(i64) ..][0..@sizeOf(i64)]);
}
fn dimensions(view: dialect.TensorTypeView, output: []i64) Error!void {
    if (output.len == 0) return;
    var words = std.mem.splitScalar(u8, view.dimensions, 'x');
    for (output) |*value| value.* = std.fmt.parseInt(i64, words.next() orelse return error.InvalidCoordinateMap, 10) catch return error.InvalidCoordinateMap;
    if (words.next() != null) return error.InvalidCoordinateMap;
}

fn checkCaptureAllocation(allocator: std.mem.Allocator, owner: *const source_snapshot.Identity, result: *ir.Value) !void {
    var budget = mapping.Budget{ .limit = .{ .structural_visits = 100000, .storage_bytes = 100000 } };
    var captured = try Capture.init(allocator, owner, result, 64, &budget);
    defer captured.deinit();
    try captured.require(&budget);
}

fn matchesDimensions(view: dialect.TensorTypeView, values: []const i64) bool {
    if (view.rank() != values.len) return false;
    if (values.len == 0) return true;
    var words = std.mem.splitScalar(u8, view.dimensions, 'x');
    for (values) |value| if (value != (std.fmt.parseInt(i64, words.next() orelse return false, 10) catch return false)) return false;
    return words.next() == null;
}

fn within(root: *ir.Operation, operation: *ir.Operation, budget: *mapping.Budget) Error!bool {
    var ancestor: ?*ir.Operation = operation;
    while (ancestor) |current| {
        try budget.charge(.{ .structural_visits = 1 });
        if (current == root) return true;
        ancestor = current.getParentOp();
    }
    return false;
}
