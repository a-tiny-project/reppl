const std = @import("std");
const ir = @import("core");
const arith = @import("dialects").arith;

pub const contract_version: u32 = 1;
pub const Error = error{ InvalidCoordinateMap, WorkOverflow, WorkExhausted };
pub const Cost = struct {
    structural_visits: u64 = 0,
    storage_bytes: u64 = 0,
    emitted_operations: u64 = 0,
};
pub const Refusal = struct { resource: std.meta.FieldEnum(Cost), limit: u64, requested: u64 };
pub const Budget = struct {
    limit: Cost,
    used: Cost = .{},
    refusal: ?Refusal = null,

    pub fn reserve(self: *Budget, cost: Cost) Error!Budget {
        try self.charge(cost);
        return .{ .limit = cost };
    }

    pub fn charge(self: *Budget, cost: Cost) Error!void {
        var next: Cost = .{};
        inline for (@typeInfo(Cost).@"struct".field_names) |field_name| {
            const requested = std.math.add(u64, @field(self.used, field_name), @field(cost, field_name)) catch return error.WorkOverflow;
            if (requested > @field(self.limit, field_name)) {
                self.refusal = .{ .resource = @field(std.meta.FieldEnum(Cost), field_name), .limit = @field(self.limit, field_name), .requested = requested };
                return error.WorkExhausted;
            }
            @field(next, field_name) = requested;
        }
        self.used = next;
    }
};

pub const Kind = enum { identity, reshape, broadcast };
pub const Term = struct { result_stride: u64, extent: u64, source_stride: u64 };
pub const Program = struct {
    kind: Kind,
    source_dimensions: []const i64,
    result_dimensions: []const i64,
    associations: []const i64,
    source_elements: u64,
    result_elements: u64,
    index_bits: u7,
    terms: []const Term,

    pub fn constructionCost(source_rank: usize, result_rank: usize) Error!Cost {
        const ranks = std.math.add(u64, source_rank, result_rank) catch return error.WorkOverflow;
        const squared = std.math.mul(u64, ranks, ranks) catch return error.WorkOverflow;
        const visits = std.math.add(u64, squared, std.math.mul(u64, std.math.add(u64, ranks, 1) catch return error.WorkOverflow, 8) catch return error.WorkOverflow) catch return error.WorkOverflow;
        return .{ .structural_visits = visits };
    }

    pub fn init(kind: Kind, source: []const i64, result: []const i64, associations: []const i64, index_bits: u7, workspace: []Term, budget: *Budget) Error!Program {
        try budget.charge(try constructionCost(source.len, result.len));
        const source_elements = try elements(source, index_bits);
        const result_elements = try elements(result, index_bits);
        if (kind == .identity and !std.mem.eql(i64, source, result)) return error.InvalidCoordinateMap;
        if (kind != .broadcast and (associations.len != 0 or source_elements != result_elements)) return error.InvalidCoordinateMap;
        var count: usize = 0;
        if (kind == .broadcast) {
            if (associations.len != source.len) return error.InvalidCoordinateMap;
            for (source, associations, 0..) |extent, axis, position| {
                if (axis < 0 or axis >= result.len) return error.InvalidCoordinateMap;
                for (associations[0..position]) |previous| if (previous == axis) return error.InvalidCoordinateMap;
                if (extent != 1 and extent != result[@intCast(axis)]) return error.InvalidCoordinateMap;
                count += @intFromBool(extent != 1);
            }
            if (workspace.len < count) return error.InvalidCoordinateMap;
            var offset: usize = 0;
            for (source, associations, 0..) |extent, axis, position| {
                if (extent == 1) continue;
                workspace[offset] = .{ .result_stride = try elements(result[@as(usize, @intCast(axis)) + 1 ..], index_bits), .extent = @intCast(extent), .source_stride = try elements(source[position + 1 ..], index_bits) };
                offset += 1;
            }
        }
        return .{ .kind = kind, .source_dimensions = source, .result_dimensions = result, .associations = associations, .source_elements = source_elements, .result_elements = result_elements, .index_bits = index_bits, .terms = workspace[0..count] };
    }

    pub fn validate(self: Program) Error!void {
        if (self.source_elements != try elements(self.source_dimensions, self.index_bits) or self.result_elements != try elements(self.result_dimensions, self.index_bits)) return error.InvalidCoordinateMap;
        if (self.kind != .broadcast) {
            if (self.terms.len != 0 or self.associations.len != 0 or self.source_elements != self.result_elements) return error.InvalidCoordinateMap;
            if (self.kind == .identity and !std.mem.eql(i64, self.source_dimensions, self.result_dimensions)) return error.InvalidCoordinateMap;
            return;
        }
        if (self.associations.len != self.source_dimensions.len) return error.InvalidCoordinateMap;
        var offset: usize = 0;
        for (self.source_dimensions, self.associations, 0..) |extent, axis, position| {
            if (axis < 0 or axis >= self.result_dimensions.len) return error.InvalidCoordinateMap;
            for (self.associations[0..position]) |previous| if (axis == previous) return error.InvalidCoordinateMap;
            if (extent != 1 and extent != self.result_dimensions[@intCast(axis)]) return error.InvalidCoordinateMap;
            if (extent == 1) continue;
            if (offset == self.terms.len) return error.InvalidCoordinateMap;
            const term = self.terms[offset];
            if (term.extent != extent or term.result_stride != try elements(self.result_dimensions[@as(usize, @intCast(axis)) + 1 ..], self.index_bits) or term.source_stride != try elements(self.source_dimensions[position + 1 ..], self.index_bits)) return error.InvalidCoordinateMap;
            offset += 1;
        }
        if (offset != self.terms.len) return error.InvalidCoordinateMap;
    }

    pub fn eql(self: Program, other: Program) bool {
        if (self.terms.len != other.terms.len) return false;
        for (self.terms, other.terms) |a, b| if (a.result_stride != b.result_stride or a.extent != b.extent or a.source_stride != b.source_stride) return false;
        return self.kind == other.kind and self.index_bits == other.index_bits and self.source_elements == other.source_elements and self.result_elements == other.result_elements and std.mem.eql(i64, self.source_dimensions, other.source_dimensions) and std.mem.eql(i64, self.result_dimensions, other.result_dimensions) and std.mem.eql(i64, self.associations, other.associations);
    }

    pub fn emissionCost(self: Program) Error!Cost {
        try self.validate();
        var operations: u64 = 0;
        if (self.kind == .broadcast) {
            operations = 1;
            for (self.terms) |term| {
                operations = std.math.add(u64, operations, 3 + @as(u64, if (term.result_stride == 1) 0 else 2) + @as(u64, if (term.source_stride == 1) 0 else 2)) catch return error.WorkOverflow;
            }
        }
        return .{ .structural_visits = std.math.add(u64, (try constructionCost(self.source_dimensions.len, self.result_dimensions.len)).structural_visits, std.math.add(u64, operations, 1) catch return error.WorkOverflow) catch return error.WorkOverflow, .emitted_operations = operations };
    }

    pub fn evaluate(self: Program, index: u64) Error!u64 {
        try self.validate();
        if (index >= self.result_elements) return error.InvalidCoordinateMap;
        if (self.kind != .broadcast) return index;
        var sum: u64 = 0;
        for (self.terms) |term| {
            const coordinate = (index / term.result_stride) % term.extent;
            const product = std.math.mul(u64, coordinate, term.source_stride) catch return error.WorkOverflow;
            sum = std.math.add(u64, sum, product) catch return error.WorkOverflow;
        }
        if (sum >= self.source_elements) return error.InvalidCoordinateMap;
        return sum;
    }

    pub fn emit(self: Program, emitter: anytype, index: anytype, budget: *Budget) !@TypeOf(index) {
        try budget.charge(try self.emissionCost());
        if (self.kind != .broadcast) return index;
        var sum = try emitter.constant(0);
        for (self.terms) |term| {
            const quotient = if (term.result_stride == 1) index else try emitter.div(index, try emitter.constant(term.result_stride));
            const coordinate = try emitter.rem(quotient, try emitter.constant(term.extent));
            const product = if (term.source_stride == 1) coordinate else try emitter.mul(coordinate, try emitter.constant(term.source_stride));
            sum = try emitter.add(sum, product);
        }
        return sum;
    }

    pub fn matches(self: Program, root: *ir.Operation, index: *ir.Value, result: *ir.Value, budget: *Budget) Error!bool {
        const cost = try self.emissionCost();
        try budget.charge(.{ .structural_visits = std.math.mul(u64, cost.structural_visits, 4) catch return error.WorkOverflow });
        const block = root.getBlock() orelse return false;
        if (!try visible(index, root, budget) or !try visible(result, root, budget) or !indexKind(index, self.index_bits) or !result.type.eql(index.type)) return false;
        if (self.kind != .broadcast) return result == index;
        var current = result;
        var position = self.terms.len;
        while (position != 0) {
            position -= 1;
            const term = self.terms[position];
            const add = (try binary(current, "arith.add", block, budget)) orelse return false;
            var product = add.getOperand(1) orelse return false;
            current = add.getOperand(0) orelse return false;
            if (term.source_stride != 1) product = (try immediate(product, "arith.mul", term.source_stride, block, budget)) orelse return false;
            var quotient = (try immediate(product, "arith.rem", term.extent, block, budget)) orelse return false;
            if (term.result_stride != 1) quotient = (try immediate(quotient, "arith.div", term.result_stride, block, budget)) orelse return false;
            if (quotient != index) return false;
        }
        return constant(current, 0, block, budget);
    }
};

fn elements(dimensions: []const i64, bits: u7) Error!u64 {
    if (bits != 32 and bits != 64) return error.InvalidCoordinateMap;
    if (dimensions.len == 0) return 1;
    const coordinate = @import("numeric_range.zig").Coordinate.init(dimensions, 0, bits) orelse return error.InvalidCoordinateMap;
    return @intCast(coordinate.elements);
}

fn indexKind(value: *ir.Value, bits: u7) bool {
    const kind = arith.scalarKindFromType(value.type) orelse return false;
    return kind == .index or (arith.scalarKindIsUnsignedInteger(kind) and arith.scalarBitWidth(kind) == bits);
}

fn defining(value: *ir.Value) ?*ir.Operation {
    return if (value.getDefiningOp()) |op| @ptrCast(@alignCast(op)) else null;
}

fn binary(value: *ir.Value, name: []const u8, block: *ir.Block, budget: *Budget) Error!?*ir.Operation {
    try budget.charge(.{ .structural_visits = 1 });
    const op = defining(value) orelse return null;
    if (op.getBlock() != block or !std.mem.eql(u8, op.name.name, name) or op.getNumOperands() != 2) return null;
    for (op.getOperandValues()) |operand| if (!operand.type.eql(value.type) or !try visible(operand, op, budget)) return null;
    return op;
}

fn constant(value: *ir.Value, expected: u64, block: *ir.Block, budget: *Budget) Error!bool {
    try budget.charge(.{ .structural_visits = 1 });
    const op = defining(value) orelse return false;
    if (op.getBlock() != block or !std.mem.eql(u8, op.name.name, "arith.constant")) return false;
    const attr = op.getAttrAs(ir.Attribute.IntegerAttr, "value") orelse return false;
    return attr.getValue() >= 0 and @as(u64, @intCast(attr.getValue())) == expected;
}

fn immediate(value: *ir.Value, name: []const u8, expected: u64, block: *ir.Block, budget: *Budget) Error!?*ir.Value {
    const op = (try binary(value, name, block, budget)) orelse return null;
    if (!try constant(op.getOperand(1).?, expected, block, budget)) return null;
    return op.getOperand(0);
}

fn visible(value: *ir.Value, root: *ir.Operation, budget: *Budget) Error!bool {
    try budget.charge(.{ .structural_visits = 1 });
    const definition = defining(value);
    const owner: *ir.Block = if (definition) |op| op.getBlock() orelse return false else @ptrCast(@alignCast(value.getOwnerBlock() orelse return false));
    var block = root.getBlock() orelse return false;
    var use = root;
    while (block != owner) {
        try budget.charge(.{ .structural_visits = 1 });
        use = block.getParentOperation() orelse return false;
        block = use.getBlock() orelse return false;
    }
    if (definition == null) return true;
    if (definition.? == use) return false;
    var operations = block.getOperations();
    while (operations.next()) |op| {
        try budget.charge(.{ .structural_visits = 1 });
        if (op == definition.?) return true;
        if (op == use) return false;
    }
    return false;
}

const CountingEmitter = struct {
    operations: u64 = 0,
    pub fn constant(self: *CountingEmitter, value: u64) !u64 {
        self.operations += 1;
        return value;
    }
    pub fn div(self: *CountingEmitter, a: u64, b: u64) !u64 {
        self.operations += 1;
        return a / b;
    }
    pub fn rem(self: *CountingEmitter, a: u64, b: u64) !u64 {
        self.operations += 1;
        return a % b;
    }
    pub fn mul(self: *CountingEmitter, a: u64, b: u64) !u64 {
        self.operations += 1;
        return try std.math.mul(u64, a, b);
    }
    pub fn add(self: *CountingEmitter, a: u64, b: u64) !u64 {
        self.operations += 1;
        return try std.math.add(u64, a, b);
    }
};
