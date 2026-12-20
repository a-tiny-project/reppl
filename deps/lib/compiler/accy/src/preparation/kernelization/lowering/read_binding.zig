const std = @import("std");
const choir = @import("choir");
const records = @import("accy_choir").record;
const dialect = @import("accy_choir").dialect;
const witness = @import("../../fusion/root.zig").witness;
const source_lifetime = @import("../../source_snapshot.zig");
const target_policy = @import("../../target.zig");
const ir = choir.ir;
const Policy = ir.interfaces.effects.ArithmeticPolicy;
const NumericBudget = choir.backends.gpu.requirements.numeric_proof.mapping.Budget;

pub const Error = error{ OutOfMemory, WorkOverflow, WorkExhausted, InvalidMaterializationCertificate, StaleSourceBinding, UnsupportedCoordinateMap };

pub const freshGeneration = source_lifetime.freshGeneration;

pub const SourceSnapshot = struct {
    transaction_generation: u64,
    source_generation: u64,
    owner: *const source_lifetime.Identity,
    root: *ir.Operation,
    identity: choir.product.revision.record.Exact,
    compiler_manifest: []const u8,
    profile: [Policy.canonical_len]u8,
    index_bits: u16,
    target_profile: target_policy.BackendTargetProfile,
    references: records.reference.Index,

    pub fn init(allocator: std.mem.Allocator, transaction_generation: u64, owner: *const source_lifetime.Identity, identity: choir.product.revision.record.Exact, compiler_manifest: []const u8, index_bits: u16) !SourceSnapshot {
        if (transaction_generation == 0 or (index_bits != 32 and index_bits != 64)) return error.StaleSourceBinding;
        const root = owner.root();
        const generation = owner.generation();
        const profile = target_policy.readBackendTargetProfile(root) orelse return error.UnsupportedCoordinateMap;
        if (target_policy.indexBits(profile.artifact_format) != index_bits) return error.StaleSourceBinding;
        owner.require(root, generation) catch return error.StaleSourceBinding;
        return .{
            .transaction_generation = transaction_generation,
            .source_generation = generation,
            .owner = owner,
            .root = root,
            .identity = identity,
            .compiler_manifest = compiler_manifest,
            .profile = owner.profile(),
            .index_bits = index_bits,
            .target_profile = profile,
            .references = try records.reference.Index.init(allocator, root, std.math.maxInt(u32)),
        };
    }

    pub fn require(self: *const SourceSnapshot) Error!void {
        self.owner.require(self.root, self.source_generation) catch return error.StaleSourceBinding;
        const profile = target_policy.readBackendTargetProfile(self.root) orelse return error.StaleSourceBinding;
        if (!profile.eql(self.target_profile) or target_policy.indexBits(profile.artifact_format) != self.index_bits) return error.StaleSourceBinding;
    }

    pub fn deinit(self: *SourceSnapshot) void {
        self.references.deinit();
        self.source_generation = 0;
    }
};

pub const BodyIdentity = struct {
    transaction_generation: u64,
    source_generation: u64,
    body_generation: u64,
    output: records.reference.Value,
    control: records.reference.Operation,

    pub fn init(source: *const SourceSnapshot, output: *ir.Value) Error!BodyIdentity {
        try source.require();
        return .{
            .transaction_generation = source.transaction_generation,
            .source_generation = source.source_generation,
            .body_generation = try freshGeneration(),
            .output = source.references.value(output) catch return error.StaleSourceBinding,
            .control = source.references.operation((defining(output) orelse return error.UnsupportedCoordinateMap).getParentOp() orelse return error.UnsupportedCoordinateMap) catch return error.StaleSourceBinding,
        };
    }
};

pub const CoordinateMap = struct {
    dimensions: []const u8,
    elements: u64,

    pub fn flatIdentity(source: *ir.Value, consumer: *ir.Operation, output: *ir.Value) Error!CoordinateMap {
        const producer = defining(source) orelse return error.UnsupportedCoordinateMap;
        const result = defining(output) orelse return error.UnsupportedCoordinateMap;
        if (producer.parent_block == null or producer.parent_block != consumer.parent_block or result.parent_block != consumer.parent_block) return error.UnsupportedCoordinateMap;
        const from = dialect.tensorTypeView(source.type) catch return error.UnsupportedCoordinateMap;
        const through = dialect.tensorTypeView((consumer.getResult(0) orelse return error.UnsupportedCoordinateMap).type) catch return error.UnsupportedCoordinateMap;
        const domain = dialect.tensorTypeView(output.type) catch return error.UnsupportedCoordinateMap;
        if (!std.mem.eql(u8, from.dimensions, through.dimensions) or !std.mem.eql(u8, from.dimensions, domain.dimensions)) return error.UnsupportedCoordinateMap;
        return .{ .dimensions = from.dimensions, .elements = from.elementCount() catch return error.UnsupportedCoordinateMap };
    }

    pub fn eql(self: CoordinateMap, other: CoordinateMap) bool {
        return self.elements == other.elements and std.mem.eql(u8, self.dimensions, other.dimensions);
    }
};

pub const Occurrence = struct {
    consumer: records.reference.Operation,
    operand: u32,
    value: records.reference.Value,
};

pub const Certificate = struct {
    occurrence: Occurrence,
    slot: usize,
    abi_position: u32,
    map: CoordinateMap,
};

pub const EmittedDomain = struct {
    body: BodyIdentity,
    index: *ir.Value,
    block: *ir.Block,
    guard: *ir.Operation,
    elements: u64,

    pub fn requireModel(self: EmittedDomain, index_bits: u16) Error!void {
        try requirePhysicalModel(self.elements, index_bits);
    }

    pub fn flatGuard(body: BodyIdentity, output: *ir.Value, insertion: *ir.Block) Error!EmittedDomain {
        const checked = try checkedFlatGuard(output, insertion, null);
        return .{ .body = body, .index = checked.index, .block = checked.block, .guard = checked.guard, .elements = checked.elements };
    }
};

const CheckedFlat = struct {
    index: *ir.Value,
    block: *ir.Block,
    guard: *ir.Operation,
    condition: *ir.Operation,
    bound: *ir.Value,
    elements: u64,
};

fn requirePhysicalModel(elements: u64, index_bits: u16) Error!void {
    const limit: u64 = switch (index_bits) {
        32 => std.math.maxInt(u32),
        64 => std.math.maxInt(i64),
        else => return error.UnsupportedCoordinateMap,
    };
    if (elements > limit) return error.UnsupportedCoordinateMap;
}

fn physicalTarget(root: *ir.Operation) Error!?target_policy.BackendTargetProfile {
    if (target_policy.readBackendTargetProfile(root)) |profile| return profile;
    for ([_][]const u8{ target_policy.backend_kind_attr_name, target_policy.artifact_format_attr_name, target_policy.math_tier_attr_name, target_policy.dtype_bits_attr_name, target_policy.feature_bits_attr_name }) |name| {
        if (root.getAttr(name) != null) return error.StaleSourceBinding;
    }
    return null;
}

fn takePhysical(budget: ?*NumericBudget, cost: choir.backends.gpu.requirements.numeric_proof.mapping.Cost) Error!void {
    if (budget) |owner| owner.charge(cost) catch |err| return switch (err) {
        error.WorkOverflow => error.WorkOverflow,
        error.WorkExhausted => error.WorkExhausted,
        error.InvalidCoordinateMap => error.UnsupportedCoordinateMap,
    };
}

fn checkedFlatGuard(output: *ir.Value, insertion: *ir.Block, budget: ?*NumericBudget) Error!CheckedFlat {
    const typ = dialect.tensorTypeView(output.type) catch return error.UnsupportedCoordinateMap;
    try takePhysical(budget, .{ .structural_visits = std.math.add(u64, typ.dimensions.len, 8) catch return error.WorkOverflow });
    const elements = typ.elementCount() catch return error.UnsupportedCoordinateMap;
    if (elements == 0) return error.UnsupportedCoordinateMap;
    var block: ?*ir.Block = insertion;
    while (block) |current| {
        try takePhysical(budget, .{ .structural_visits = 16 });
        const parent = current.getParentOperation() orelse break;
        defer block = parent.parent_block;
        if (!std.mem.eql(u8, parent.name.name, choir.dialects.ScfDialect.IfOp.operation_name)) continue;
        if ((parent.getRegion(0) orelse continue).getEntryBlock() != current) continue;
        const condition = defining(parent.getOperand(0) orelse continue) orelse continue;
        if (!std.mem.eql(u8, condition.name.name, choir.dialects.arith.ArithDialect.CmpOp.operation_name)) continue;
        if ((choir.dialects.arith.ArithDialect.CmpOp{ .op = condition }).getPredicate() != .ult) continue;
        const index = condition.getOperand(0) orelse continue;
        const global = defining(index) orelse continue;
        if (!std.mem.eql(u8, global.name.name, choir.dialects.gpu.GpuDialect.GlobalIdxOp.operation_name)) continue;
        if ((choir.dialects.gpu.GpuDialect.GlobalIdxOp{ .op = global }).getDimension() != .x) continue;
        const bound_value = condition.getOperand(1) orelse continue;
        const bound = defining(bound_value) orelse continue;
        if (!std.mem.eql(u8, bound.name.name, choir.dialects.arith.ArithDialect.ConstantOp.operation_name)) continue;
        const value = (bound.getAttr("value") orelse continue).cast(ir.Attribute.IntegerAttr) orelse continue;
        if (value.getValue() < 0 or @as(u64, @intCast(value.getValue())) != elements) continue;
        return .{ .index = index, .block = insertion, .guard = parent, .condition = condition, .bound = bound_value, .elements = elements };
    }
    return error.UnsupportedCoordinateMap;
}

const PhysicalSource = struct {
    owner: *const source_lifetime.Identity,
    root: *ir.Operation,
    generation: u64,
    output: *ir.Value,
    output_type: ir.Type,
    producer: *ir.Operation,
    control: *ir.Block,
    profile: [Policy.canonical_len]u8,
    target_profile: target_policy.BackendTargetProfile,
    index_bits: u16,
    emitted_body: *ir.Operation,
    emitted_context: *ir.Context,
    emitted_target: ?target_policy.BackendTargetProfile,

    fn capture(owner: *const source_lifetime.Identity, root: *ir.Operation, generation: u64, output: *ir.Value, emitted_body: *ir.Operation, index_bits: u16, budget: *NumericBudget) Error!PhysicalSource {
        try takePhysical(budget, .{ .structural_visits = 2 * Policy.canonical_len + 64, .storage_bytes = @sizeOf(PhysicalBody) });
        owner.require(root, generation) catch return error.StaleSourceBinding;
        const producer = defining(output) orelse return error.UnsupportedCoordinateMap;
        const control = producer.getBlock() orelse return error.UnsupportedCoordinateMap;
        if (!try physicalWithin(root, producer, budget)) return error.StaleSourceBinding;
        _ = dialect.tensorTypeView(output.type) catch return error.UnsupportedCoordinateMap;
        const target_profile = target_policy.readBackendTargetProfile(root) orelse return error.UnsupportedCoordinateMap;
        if (target_policy.indexBits(target_profile.artifact_format) != index_bits) return error.StaleSourceBinding;
        const profile = owner.profile();
        if (!std.mem.eql(u8, &profile, &emitted_body.context.arithmetic_policy.canonicalBytes())) return error.StaleSourceBinding;
        const emitted_target = try physicalTarget(emitted_body);
        if (emitted_target) |declared| if (!target_profile.eql(declared)) return error.StaleSourceBinding;
        return .{ .owner = owner, .root = root, .generation = generation, .output = output, .output_type = output.type, .producer = producer, .control = control, .profile = profile, .target_profile = target_profile, .index_bits = index_bits, .emitted_body = emitted_body, .emitted_context = emitted_body.context, .emitted_target = emitted_target };
    }

    fn require(self: PhysicalSource, budget: *NumericBudget) Error!void {
        try takePhysical(budget, .{ .structural_visits = 2 * Policy.canonical_len + 64 });
        self.owner.require(self.root, self.generation) catch return error.StaleSourceBinding;
        if (defining(self.output) != self.producer or self.producer.getBlock() != self.control or !self.output.type.eql(self.output_type) or !try physicalWithin(self.root, self.producer, budget)) return error.StaleSourceBinding;
        const current = target_policy.readBackendTargetProfile(self.root) orelse return error.StaleSourceBinding;
        if (!current.eql(self.target_profile) or target_policy.indexBits(current.artifact_format) != self.index_bits) return error.StaleSourceBinding;
        if (self.emitted_body.context != self.emitted_context or !std.mem.eql(u8, &self.profile, &self.emitted_context.arithmetic_policy.canonicalBytes())) return error.StaleSourceBinding;
        const emitted = try physicalTarget(self.emitted_body);
        if (self.emitted_target) |expected| {
            if (!expected.eql(emitted orelse return error.StaleSourceBinding)) return error.StaleSourceBinding;
        } else if (emitted != null) return error.StaleSourceBinding;
    }
};

pub const PhysicalBody = struct {
    source: PhysicalSource,
    body_generation: u64,
    anchor: ?struct { snapshot: *const SourceSnapshot, body: BodyIdentity } = null,

    pub fn numerical(source: *const source_lifetime.Identity, output: *ir.Value, emitted_body: *ir.Operation, index_bits: u16, budget: *NumericBudget) Error!PhysicalBody {
        const state = try PhysicalSource.capture(source, source.root(), source.generation(), output, emitted_body, index_bits, budget);
        return .{ .source = state, .body_generation = try freshGeneration() };
    }

    pub fn ordinary(source: *const SourceSnapshot, body: BodyIdentity, output: *ir.Value, emitted_body: *ir.Operation, budget: *NumericBudget) Error!PhysicalBody {
        try requireOrdinary(source, body, output, budget);
        const state = try PhysicalSource.capture(source.owner, source.root, source.source_generation, output, emitted_body, source.index_bits, budget);
        return .{ .source = state, .body_generation = body.body_generation, .anchor = .{ .snapshot = source, .body = body } };
    }

    pub fn require(self: *const PhysicalBody, budget: *NumericBudget) Error!void {
        try self.source.require(budget);
        if (self.body_generation == 0) return error.StaleSourceBinding;
        if (self.anchor) |anchor| {
            try requireOrdinary(anchor.snapshot, anchor.body, self.source.output, budget);
            if (anchor.snapshot.owner != self.source.owner or anchor.snapshot.root != self.source.root or anchor.snapshot.source_generation != self.source.generation or anchor.snapshot.index_bits != self.source.index_bits or anchor.body.body_generation != self.body_generation) return error.StaleSourceBinding;
        }
    }
};

fn requireOrdinary(snapshot: *const SourceSnapshot, body: BodyIdentity, output: *ir.Value, budget: *NumericBudget) Error!void {
    try takePhysical(budget, .{ .structural_visits = 2 * Policy.canonical_len + 32 });
    try snapshot.require();
    if (!std.mem.eql(u8, &snapshot.profile, &snapshot.owner.profile())) return error.StaleSourceBinding;
    if (body.body_generation == 0 or body.transaction_generation != snapshot.transaction_generation or body.source_generation != snapshot.source_generation) return error.StaleSourceBinding;
    const expected_output = snapshot.references.value(output) catch return error.StaleSourceBinding;
    const producer = defining(output) orelse return error.UnsupportedCoordinateMap;
    const expected_control = snapshot.references.operation(producer.getParentOp() orelse return error.UnsupportedCoordinateMap) catch return error.StaleSourceBinding;
    if (!std.meta.eql(body.output, expected_output) or !std.meta.eql(body.control, expected_control)) return error.StaleSourceBinding;
}

pub const PhysicalDomain = struct {
    body: *const PhysicalBody,
    source_generation: u64,
    body_generation: u64,
    emitted_body: *ir.Operation,
    index: *ir.Value,
    block: *ir.Block,
    guard: *ir.Operation,
    condition: *ir.Operation,
    bound: *ir.Value,
    elements: u64,

    pub fn flat(body: *const PhysicalBody, insertion: *ir.Block, budget: *NumericBudget) Error!PhysicalDomain {
        try takePhysical(budget, .{ .storage_bytes = @sizeOf(PhysicalDomain) });
        const checked = try inspectPhysical(body, insertion, budget);
        return .{ .body = body, .source_generation = body.source.generation, .body_generation = body.body_generation, .emitted_body = body.source.emitted_body, .index = checked.index, .block = checked.block, .guard = checked.guard, .condition = checked.condition, .bound = checked.bound, .elements = checked.elements };
    }

    pub fn ordinary(body: *const PhysicalBody, domain: EmittedDomain, budget: *NumericBudget) Error!PhysicalDomain {
        const anchor = body.anchor orelse return error.StaleSourceBinding;
        if (!std.meta.eql(domain.body, anchor.body)) return error.StaleSourceBinding;
        const result = try flat(body, domain.block, budget);
        if (domain.index != result.index or domain.guard != result.guard or domain.elements != result.elements) return error.UnsupportedCoordinateMap;
        return result;
    }

    pub fn require(self: *const PhysicalDomain, budget: *NumericBudget) Error!void {
        if (self.source_generation != self.body.source.generation or self.body_generation != self.body.body_generation or self.emitted_body != self.body.source.emitted_body) return error.StaleSourceBinding;
        const checked = try inspectPhysical(self.body, self.block, budget);
        if (self.index != checked.index or self.guard != checked.guard or self.condition != checked.condition or self.bound != checked.bound or self.elements != checked.elements) return error.UnsupportedCoordinateMap;
    }
};

fn inspectPhysical(body: *const PhysicalBody, insertion: *ir.Block, budget: *NumericBudget) Error!CheckedFlat {
    try takePhysical(budget, .{ .structural_visits = 32 });
    try body.require(budget);
    const checked = try checkedFlatGuard(body.source.output, insertion, budget);
    try requirePhysicalModel(checked.elements, body.source.index_bits);
    if (!try physicalWithin(body.source.emitted_body, checked.guard, budget)) return error.UnsupportedCoordinateMap;
    const parent = insertion.getParentOperation() orelse return error.UnsupportedCoordinateMap;
    if (!try physicalWithin(body.source.emitted_body, parent, budget)) return error.UnsupportedCoordinateMap;
    const kind = choir.dialects.arith.scalarKindFromType(checked.index.type) orelse return error.UnsupportedCoordinateMap;
    if (kind != .index and (!choir.dialects.arith.scalarKindIsUnsignedInteger(kind) or choir.dialects.arith.scalarBitWidth(kind) != body.source.index_bits)) return error.UnsupportedCoordinateMap;
    const condition_result = checked.condition.getResult(0) orelse return error.UnsupportedCoordinateMap;
    const global = defining(checked.index) orelse return error.UnsupportedCoordinateMap;
    const bound = defining(checked.bound) orelse return error.UnsupportedCoordinateMap;
    if (global.getNumOperands() != 0 or global.getNumResults() != 1 or global.getResult(0) != checked.index or bound.getNumOperands() != 0 or bound.getNumResults() != 1 or bound.getResult(0) != checked.bound) return error.UnsupportedCoordinateMap;
    if (!checked.bound.type.eql(checked.index.type) or checked.condition.getNumOperands() != 2 or checked.condition.getNumResults() != 1 or checked.guard.getOperand(0) != condition_result or choir.dialects.arith.scalarKindFromType(condition_result.type) != .bool) return error.UnsupportedCoordinateMap;
    if (!try physicalVisible(checked.index, checked.condition, body.source.emitted_body, budget) or !try physicalVisible(checked.bound, checked.condition, body.source.emitted_body, budget) or !try physicalVisible(checked.guard.getOperand(0).?, checked.guard, body.source.emitted_body, budget)) return error.UnsupportedCoordinateMap;
    return checked;
}

fn physicalWithin(root: *ir.Operation, operation: *ir.Operation, budget: *NumericBudget) Error!bool {
    var current: ?*ir.Operation = operation;
    while (current) |candidate| : (current = candidate.getParentOp()) {
        try takePhysical(budget, .{ .structural_visits = 1 });
        if (candidate == root) return true;
    }
    return false;
}

fn physicalVisible(value: *ir.Value, root: *ir.Operation, body: *ir.Operation, budget: *NumericBudget) Error!bool {
    const definition = defining(value) orelse return false;
    if (!try physicalWithin(body, definition, budget)) return false;
    const owner = definition.getBlock() orelse return false;
    var block = root.getBlock() orelse return false;
    var use = root;
    while (block != owner) {
        try takePhysical(budget, .{ .structural_visits = 1 });
        use = block.getParentOperation() orelse return false;
        block = use.getBlock() orelse return false;
    }
    if (definition == use) return false;
    var operations = block.getOperations();
    while (operations.next()) |operation| {
        try takePhysical(budget, .{ .structural_visits = 1 });
        if (operation == definition) return true;
        if (operation == use) return false;
    }
    return false;
}

pub const InputBinding = struct {
    source: *ir.Value,
    outline: *const @import("../model/root.zig").KernelOutline,
    buffers: *const @import("../../bufferization/root.zig").BufferPlanAnalysis,
    slot: usize,
    abi_position: u32,
    parameter: *ir.Value,

    pub const Plan = struct { slot: usize, abi_position: u32, dtype: @import("gpu_abi").DType, elements: u64 };

    pub fn plan(source: *ir.Value, outline: *const @import("../model/root.zig").KernelOutline, buffers: *const @import("../../bufferization/root.zig").BufferPlanAnalysis) Error!Plan {
        const slot = buffers.getSlot(source) orelse return error.InvalidMaterializationCertificate;
        if (slot.value != source or slot.producer != defining(source)) return error.InvalidMaterializationCertificate;
        const typ = dialect.tensorTypeView(source.type) catch return error.UnsupportedCoordinateMap;
        const elements = typ.elementCount() catch return error.UnsupportedCoordinateMap;
        if (slot.dtype != typ.dtype or slot.element_count != elements or slot.byte_size != (std.math.mul(u64, elements, typ.dtype.sizeOf()) catch return error.UnsupportedCoordinateMap)) return error.UnsupportedCoordinateMap;
        const strides = slot.row_major_strides orelse return error.UnsupportedCoordinateMap;
        if (slot.dims.len != strides.len or slot.dims.len != typ.rank()) return error.UnsupportedCoordinateMap;
        if (slot.dims.len != 0) {
            var dimensions = std.mem.splitScalar(u8, typ.dimensions, 'x');
            for (slot.dims) |dimension| {
                if (dimension != (std.fmt.parseInt(i64, dimensions.next().?, 10) catch return error.UnsupportedCoordinateMap)) return error.UnsupportedCoordinateMap;
            }
        }
        var stride: u64 = 1;
        var dim_index = slot.dims.len;
        while (dim_index != 0) {
            dim_index -= 1;
            if (slot.dims[dim_index] < 0 or strides[dim_index] != stride) return error.UnsupportedCoordinateMap;
            stride = std.math.mul(u64, stride, @intCast(slot.dims[dim_index])) catch return error.UnsupportedCoordinateMap;
        }
        var position: ?u32 = null;
        for (outline.input_slot_ids, 0..) |slot_id, index| if (slot_id == slot.id) {
            if (position != null) return error.InvalidMaterializationCertificate;
            position = std.math.cast(u32, index + 1) orelse return error.WorkOverflow;
        };
        const abi_position = position orelse return error.InvalidMaterializationCertificate;
        if (stride != elements) return error.UnsupportedCoordinateMap;
        return .{ .slot = slot.id, .abi_position = abi_position, .dtype = typ.dtype, .elements = elements };
    }

    pub fn capture(source: *ir.Value, outline: *const @import("../model/root.zig").KernelOutline, buffers: *const @import("../../bufferization/root.zig").BufferPlanAnalysis, parameter: *ir.Value, domain: EmittedDomain) Error!InputBinding {
        const planned = try plan(source, outline, buffers);
        const abi_position = planned.abi_position;
        if (parameter.kind != .block_argument or parameter.kind.block_argument.arg_number != abi_position) return error.InvalidMaterializationCertificate;
        const owner: *ir.Block = @ptrCast(@alignCast(parameter.kind.block_argument.owner));
        var current: ?*ir.Block = domain.block;
        while (current) |block| {
            if (block == owner) break;
            current = (block.getParentOperation() orelse return error.InvalidMaterializationCertificate).parent_block;
        }
        if (current == null) return error.InvalidMaterializationCertificate;
        if (!std.mem.eql(u8, parameter.type.getDialectTypeName() orelse return error.InvalidMaterializationCertificate, choir.dialects.MemrefDialect.name)) return error.InvalidMaterializationCertificate;
        const params = choir.dialects.MemrefDialect.parseMemrefParams(parameter.type.getDialectParamKey() orelse return error.InvalidMaterializationCertificate) orelse return error.InvalidMaterializationCertificate;
        const tag = @tagName(planned.dtype);
        if (!std.mem.startsWith(u8, params.element_type_name, "arith.") or !std.mem.eql(u8, params.element_type_name[6..], tag) or (params.size != null and params.size.? != planned.elements)) return error.InvalidMaterializationCertificate;
        return .{ .source = source, .outline = outline, .buffers = buffers, .slot = planned.slot, .abi_position = abi_position, .parameter = parameter };
    }
};

pub const ReadBinding = struct {
    body: BodyIdentity,
    source: *ir.Value,
    source_consumer: *ir.Operation,
    source_output: *ir.Value,
    occurrence: Occurrence,
    map: CoordinateMap,
    domain: EmittedDomain,
    index: *ir.Value,
    block: *ir.Block,
    profile: [Policy.canonical_len]u8,
    index_bits: u16,
    slot: usize,
    abi_position: u32,
    parameter: *ir.Value,
    input: InputBinding,

    pub fn init(snapshot: *const SourceSnapshot, body: BodyIdentity, source: *ir.Value, consumer: *ir.Operation, operand: u32, output: *ir.Value, index: *ir.Value, domain: EmittedDomain, input: InputBinding) Error!ReadBinding {
        try snapshot.require();
        try domain.requireModel(snapshot.index_bits);
        if (snapshot.source_generation == 0 or body.source_generation != snapshot.source_generation or body.transaction_generation != snapshot.transaction_generation or body.body_generation == 0) return error.StaleSourceBinding;
        const checked = try EmittedDomain.flatGuard(body, output, domain.block);
        if (!std.meta.eql(checked, domain) or !std.meta.eql(body, domain.body) or consumer.getOperand(operand) != source or index != domain.index) return error.UnsupportedCoordinateMap;
        const block = domain.block;
        const parent = block.getParentOperation() orelse return error.InvalidMaterializationCertificate;
        if (!std.mem.eql(u8, &snapshot.profile, &parent.context.arithmetic_policy.canonicalBytes())) return error.StaleSourceBinding;
        const checked_input = try InputBinding.capture(source, input.outline, input.buffers, input.parameter, domain);
        if (!std.meta.eql(input, checked_input) or input.outline.root.getResult(0) != output) return error.InvalidMaterializationCertificate;
        const reference = snapshot.references.value(source) catch return error.StaleSourceBinding;
        const output_reference = snapshot.references.value(output) catch return error.StaleSourceBinding;
        if (!std.meta.eql(output_reference, body.output)) return error.StaleSourceBinding;
        return .{
            .body = body,
            .source = source,
            .source_consumer = consumer,
            .source_output = output,
            .occurrence = .{ .consumer = snapshot.references.operation(consumer) catch return error.StaleSourceBinding, .operand = operand, .value = reference },
            .map = try CoordinateMap.flatIdentity(source, consumer, output),
            .domain = domain,
            .index = index,
            .block = block,
            .profile = snapshot.profile,
            .index_bits = snapshot.index_bits,
            .slot = input.slot,
            .abi_position = input.abi_position,
            .parameter = input.parameter,
            .input = input,
        };
    }

    pub fn sameLoad(self: ReadBinding, other: ReadBinding) bool {
        return std.meta.eql(self.body, other.body) and std.meta.eql(self.domain, other.domain) and self.source == other.source and
            std.meta.eql(self.occurrence.value, other.occurrence.value) and self.map.eql(other.map) and
            self.index == other.index and self.block == other.block and std.mem.eql(u8, &self.profile, &other.profile) and
            self.index_bits == other.index_bits and self.slot == other.slot and self.abi_position == other.abi_position and self.parameter == other.parameter;
    }
};

pub const LoadOrigin = struct {
    body_generation: u64,
    observation: usize,
};

const Load = struct { binding: ReadBinding, value: *ir.Value };
const Use = struct { origin: LoadOrigin, binding: ReadBinding, consumer: *ir.Operation, operand: u32, input: *ir.Value };

pub const Limits = struct {
    loads: u64,
    uses: u64,
    structural_visits: u64,

    pub fn storageBound(self: Limits) error{WorkOverflow}!u64 {
        const work = choir.passes.pass.work;
        const observations = try work.add(try work.arrayListGrowth(Load, self.loads), try work.arrayListGrowth(Use, self.uses));
        const values = try work.add(try work.arrayListGrowth(*ir.Value, self.structural_visits), try work.hashMapGrowth(*ir.Value, void, self.structural_visits));
        const operations = try work.add(try work.arrayListGrowth(*ir.Operation, self.structural_visits), try work.hashMapGrowth(*ir.Operation, void, self.structural_visits));
        return work.add(@sizeOf(EmissionScope), try work.add(observations, try work.add(values, operations)));
    }
};

pub const Refusal = struct {
    resource: std.meta.FieldEnum(Limits),
    limit: u64,
    in_use: u64,
    request: u64,
};

pub const EmissionScope = struct {
    allocator: std.mem.Allocator,
    snapshot: *const SourceSnapshot,
    body: BodyIdentity,
    required: ?*const witness.Values,
    certificates: []const Certificate,
    limits: Limits,
    used: Limits = .{ .loads = 0, .uses = 0, .structural_visits = 0 },
    refusal: ?Refusal = null,
    loads: std.ArrayListUnmanaged(Load) = .empty,
    uses: std.ArrayListUnmanaged(Use) = .empty,

    pub fn init(allocator: std.mem.Allocator, snapshot: *const SourceSnapshot, body: BodyIdentity, required: ?*const witness.Values, certificates: []const Certificate, limits: Limits) Error!EmissionScope {
        try snapshot.require();
        if (try limits.storageBound() > std.math.maxInt(usize)) return error.WorkOverflow;
        if (snapshot.source_generation == 0 or snapshot.source_generation != body.source_generation or snapshot.transaction_generation != body.transaction_generation or body.body_generation == 0) return error.StaleSourceBinding;
        return .{ .allocator = allocator, .snapshot = snapshot, .body = body, .required = required, .certificates = certificates, .limits = limits };
    }

    pub fn deinit(self: *EmissionScope) void {
        self.loads.deinit(self.allocator);
        self.uses.deinit(self.allocator);
        self.* = undefined;
    }

    fn take(self: *EmissionScope, comptime resource: std.meta.FieldEnum(Limits), request: u64) Error!void {
        const name = @tagName(resource);
        const in_use = @field(self.used, name);
        const limit = @field(self.limits, name);
        const total = std.math.add(u64, in_use, request) catch return error.WorkOverflow;
        if (total > limit) {
            self.refusal = .{ .resource = resource, .limit = limit, .in_use = in_use, .request = request };
            return error.WorkExhausted;
        }
        @field(self.used, name) = total;
    }

    fn requireBinding(self: *const EmissionScope, binding: ReadBinding) Error!void {
        try self.snapshot.require();
        try binding.domain.requireModel(self.snapshot.index_bits);
        if (self.snapshot.source_generation == 0 or !std.meta.eql(self.body, binding.body) or self.snapshot.source_generation != binding.body.source_generation) return error.StaleSourceBinding;
        if (self.required) |required| if (required.contains(binding.source)) return error.InvalidMaterializationCertificate;
        if (binding.source_consumer.getOperand(binding.occurrence.operand) != binding.source) return error.InvalidMaterializationCertificate;
        const checked_input = try InputBinding.capture(binding.source, binding.input.outline, binding.input.buffers, binding.parameter, binding.domain);
        if (!std.meta.eql(binding.input, checked_input) or binding.slot != checked_input.slot or binding.abi_position != checked_input.abi_position) return error.InvalidMaterializationCertificate;
        const checked_domain = try EmittedDomain.flatGuard(self.body, binding.source_output, binding.block);
        if (!std.meta.eql(checked_domain, binding.domain) or binding.index != checked_domain.index) return error.InvalidMaterializationCertificate;
        const output_reference = self.snapshot.references.value(binding.source_output) catch return error.StaleSourceBinding;
        if (!std.meta.eql(output_reference, self.body.output) or !(try CoordinateMap.flatIdentity(binding.source, binding.source_consumer, binding.source_output)).eql(binding.map)) return error.InvalidMaterializationCertificate;
        const reference = self.snapshot.references.value(binding.source) catch return error.StaleSourceBinding;
        const consumer = self.snapshot.references.operation(binding.source_consumer) catch return error.StaleSourceBinding;
        if (!std.meta.eql(reference, binding.occurrence.value) or !std.meta.eql(consumer, binding.occurrence.consumer) or binding.index_bits != self.snapshot.index_bits or !std.mem.eql(u8, &binding.profile, &self.snapshot.profile)) return error.StaleSourceBinding;
    }

    fn requireLoad(self: *const EmissionScope, binding: ReadBinding, emitted: *ir.Value) Error!void {
        try self.requireBinding(binding);
        const operation: *ir.Operation = @ptrCast(@alignCast(emitted.getDefiningOp() orelse return error.InvalidMaterializationCertificate));
        if (!std.mem.eql(u8, operation.name.name, choir.dialects.MemrefDialect.LoadOp.operation_name) or operation.getResult(0) != emitted or operation.getOperand(0) != binding.parameter or operation.getOperand(1) != binding.index or operation.parent_block != binding.block) return error.InvalidMaterializationCertificate;
        const params = choir.dialects.MemrefDialect.parseMemrefParams(binding.parameter.type.getDialectParamKey() orelse return error.InvalidMaterializationCertificate) orelse return error.InvalidMaterializationCertificate;
        if (!std.mem.eql(u8, emitted.type.getDialectTypeName() orelse return error.InvalidMaterializationCertificate, params.element_type_name)) return error.UnsupportedCoordinateMap;
    }

    pub fn requiresOccurrence(self: *EmissionScope, consumer: *ir.Operation, operand: u32, value: *ir.Value) Error!bool {
        try self.snapshot.require();
        const occurrence = Occurrence{
            .consumer = self.snapshot.references.operation(consumer) catch return error.StaleSourceBinding,
            .operand = operand,
            .value = self.snapshot.references.value(value) catch return error.StaleSourceBinding,
        };
        for (self.certificates) |certificate| {
            try self.take(.structural_visits, 1);
            if (std.meta.eql(certificate.occurrence, occurrence)) return true;
        }
        return false;
    }

    pub fn recordLoad(self: *EmissionScope, binding: ReadBinding, emitted: *ir.Value) Error!LoadOrigin {
        try self.take(.structural_visits, 1);
        try self.take(.loads, 1);
        try self.requireLoad(binding, emitted);
        const origin = LoadOrigin{ .body_generation = self.body.body_generation, .observation = self.loads.items.len };
        try self.loads.append(self.allocator, .{ .binding = binding, .value = emitted });
        return origin;
    }

    pub fn recordUse(self: *EmissionScope, binding: ReadBinding, origin: LoadOrigin, consumer: *ir.Operation, operand: u32, input: *ir.Value) Error!void {
        try self.take(.structural_visits, 1);
        try self.take(.uses, 1);
        try self.requireBinding(binding);
        if (origin.body_generation != self.body.body_generation or origin.observation >= self.loads.items.len) return error.StaleSourceBinding;
        if (!self.loads.items[origin.observation].binding.sameLoad(binding) or consumer.getOperand(operand) != input or consumer.parent_block != binding.block) return error.InvalidMaterializationCertificate;
        try self.uses.append(self.allocator, .{ .origin = origin, .binding = binding, .consumer = consumer, .operand = operand, .input = input });
    }

    pub fn finish(self: *EmissionScope, module: *ir.Operation, output_parameter: *ir.Value) Error!void {
        try self.snapshot.require();
        if (output_parameter.kind != .block_argument or output_parameter.kind.block_argument.arg_number != 0) return error.InvalidMaterializationCertificate;
        const output_owner = output_parameter.kind.block_argument.owner;
        if (self.snapshot.source_generation == 0 or self.snapshot.source_generation != self.body.source_generation) return error.StaleSourceBinding;
        for (self.certificates) |certificate| {
            try self.take(.structural_visits, 1);
            var found = false;
            for (self.uses.items) |use| {
                try self.take(.structural_visits, 1);
                if (!std.meta.eql(certificate.occurrence, use.binding.occurrence) or certificate.slot != use.binding.slot or certificate.abi_position != use.binding.abi_position or !certificate.map.eql(use.binding.map)) continue;
                try self.requireBinding(use.binding);
                if (use.binding.parameter.kind != .block_argument or use.binding.parameter.kind.block_argument.owner != output_owner) return error.InvalidMaterializationCertificate;
                if (use.origin.body_generation != self.body.body_generation or use.origin.observation >= self.loads.items.len) return error.StaleSourceBinding;
                const load = self.loads.items[use.origin.observation];
                try self.requireLoad(use.binding, load.value);
                if (!within(module, use.consumer) or use.consumer.getOperand(use.operand) != use.input or !within(module, defining(load.value) orelse return error.InvalidMaterializationCertificate)) return error.InvalidMaterializationCertificate;
                if (try self.reaches(use.input, load.value) and try self.live(use.consumer, module, output_parameter)) {
                    found = true;
                    break;
                }
            }
            if (!found) return error.InvalidMaterializationCertificate;
        }
    }

    fn reaches(self: *EmissionScope, from: *ir.Value, target: *ir.Value) Error!bool {
        var pending: std.ArrayListUnmanaged(*ir.Value) = .empty;
        defer pending.deinit(self.allocator);
        var seen = std.AutoHashMap(*ir.Value, void).init(self.allocator);
        defer seen.deinit();
        try pending.append(self.allocator, from);
        while (pending.pop()) |value| {
            try self.take(.structural_visits, 1);
            if (value == target) return true;
            const entry = try seen.getOrPut(value);
            if (entry.found_existing) continue;
            const operation = defining(value) orelse continue;
            for (operation.getOperandValues()) |operand| {
                try self.take(.structural_visits, 1);
                try pending.append(self.allocator, operand);
            }
        }
        return false;
    }

    fn live(self: *EmissionScope, consumer: *ir.Operation, module: *ir.Operation, output: *ir.Value) Error!bool {
        var pending: std.ArrayListUnmanaged(*ir.Operation) = .empty;
        defer pending.deinit(self.allocator);
        var seen = std.AutoHashMap(*ir.Operation, void).init(self.allocator);
        defer seen.deinit();
        try pending.append(self.allocator, consumer);
        while (pending.pop()) |operation| {
            try self.take(.structural_visits, 1);
            if (!within(module, operation)) continue;
            const entry = try seen.getOrPut(operation);
            if (entry.found_existing) continue;
            if (std.mem.eql(u8, operation.name.name, choir.dialects.MemrefDialect.StoreOp.operation_name) and operation.getOperand(1) == output) return true;
            for (operation.results.items) |*result| {
                var uses = result.useIterator();
                while (uses.next()) |use| {
                    try self.take(.structural_visits, 1);
                    const owner: *ir.Operation = @ptrCast(@alignCast(use.owner));
                    if (owner.getOperand(use.operand_number) != result) return error.InvalidMaterializationCertificate;
                    try pending.append(self.allocator, owner);
                }
            }
        }
        return false;
    }
};

fn defining(value: *ir.Value) ?*ir.Operation {
    return @ptrCast(@alignCast(value.getDefiningOp() orelse return null));
}

fn within(root: *ir.Operation, operation: *ir.Operation) bool {
    var current: ?*ir.Operation = operation;
    while (current) |candidate| : (current = candidate.getParentOp()) if (candidate == root) return true;
    return false;
}

const Check = enum { live, coexisting, dead, alias, changed_use, required, stale_source, stale_body, wrong_constant, wrong_projected, wrong_abi, wide32, wide64, changed_profile, changed_target, vector_origin, loads_exhausted, uses_exhausted, visits_exhausted, wrong_output };

fn checkEmission(allocator: std.mem.Allocator, observer_allocator: std.mem.Allocator, mode: Check) !void {
    const semantic = @import("accy_choir").semantic;
    const kernel = @import("../../../kernel/root.zig");
    var source_builder = try semantic.Builder.init(allocator, .testing);
    defer source_builder.deinit();
    const elements: u64 = if (mode == .wide32 or mode == .wide64) @as(u64, std.math.maxInt(u32)) + 1 else 4;
    const typ = try source_builder.tensor(.f32, &.{@intCast(elements)});
    var function = try source_builder.beginFunction("source_frontier", &.{typ}, &.{ typ, typ });
    const producer = try function.neg(function.parameter(0));
    const output = try function.add(producer, function.parameter(0));
    const source_consumer = defining(output).?;
    try function.return_(&.{ output, producer });
    try function.finish();
    const source = try source_builder.finish();
    defer source.deinit();
    try target_policy.setBackendTargetProfile(source.context(), source.choir_module, .{ .backend_kind = if (mode == .wide32) .vulkan else .cuda, .artifact_format = if (mode == .wide32) .vulkan_spirv else .cuda_ptx });
    const image = try choir.bytecode.encodeModule(allocator, source.choir_module);
    defer allocator.free(image);
    var cache = choir.passes.AnalysisCache.init(allocator, null);
    defer cache.deinit();
    var context = choir.passes.PassContext.init(source.choir_module, source.context(), allocator, &cache);
    defer context.deinit();
    const owner = try source_lifetime.getAnalysis(&context, source.choir_module);
    var snapshot = try SourceSnapshot.init(allocator, try freshGeneration(), owner, .{ .address = "unit", .inputs = "unit", .image = image }, "unit", if (mode == .wide32) 32 else 64);
    defer snapshot.deinit();
    const body = try BodyIdentity.init(&snapshot, output);
    const buffers = try @import("../../bufferization/root.zig").getBufferPlanAnalysis(&context, source.choir_module);
    const outlines = try @import("../../outlining/root.zig").getKernelOutlinePlanAnalysis(&context, source.choir_module);
    const outline = for (outlines.kernels.items) |*item| {
        if (item.root == source_consumer) break item;
    } else return error.TestUnexpectedResult;
    const slot = buffers.getSlot(producer) orelse return error.TestUnexpectedResult;
    const input_position = for (outline.input_slot_ids, 0..) |slot_id, index_position| {
        if (slot_id == slot.id) break index_position + 1;
    } else return error.TestUnexpectedResult;

    var builder = try kernel.Builder.init(allocator, .testing, "emitted_frontier", &.{ kernel.buffer(.f32, elements), kernel.buffer(.f32, elements), kernel.buffer(.f32, elements) });
    var builder_owned = true;
    defer if (builder_owned) builder.deinit();
    const coordinate = try builder.index1D("i", elements, 4);
    var guard = try builder.guardIndex(coordinate);
    defer guard.abort();
    const index = coordinate.index;
    const domain = try EmittedDomain.flatGuard(body, output, builder.insertionBlock().ptr);
    const parameter = builder.argument(input_position);
    const other_parameter = builder.argument(3 - input_position);
    const input_binding = try InputBinding.capture(producer, outline, buffers, parameter.ptr, domain);
    if (mode == .wrong_abi) {
        try std.testing.expectError(error.InvalidMaterializationCertificate, InputBinding.capture(producer, outline, buffers, other_parameter.ptr, domain));
        return;
    }
    if (mode == .wrong_constant or mode == .wrong_projected) {
        const zero = try builder.constantIndex(0);
        const wrong = if (mode == .wrong_constant) zero else try builder.add(index, zero);
        try std.testing.expectError(error.UnsupportedCoordinateMap, ReadBinding.init(&snapshot, body, producer, source_consumer, 0, output, wrong.ptr, domain, input_binding));
        return;
    }
    if (mode == .wide32) {
        try std.testing.expectError(error.UnsupportedCoordinateMap, ReadBinding.init(&snapshot, body, producer, source_consumer, 0, output, index.ptr, domain, input_binding));
        return;
    }
    var binding = try ReadBinding.init(&snapshot, body, producer, source_consumer, 0, output, index.ptr, domain, input_binding);
    const certificate = Certificate{ .occurrence = binding.occurrence, .slot = binding.slot, .abi_position = binding.abi_position, .map = binding.map };
    var required = witness.Values.init(allocator);
    defer required.deinit();
    if (mode == .required) try required.put(producer, {});
    var scope_limits = Limits{ .loads = 64, .uses = 64, .structural_visits = 8192 };
    if (mode == .loads_exhausted) scope_limits.loads = 0;
    if (mode == .uses_exhausted) scope_limits.uses = 0;
    if (mode == .visits_exhausted) scope_limits.structural_visits = 0;
    _ = try scope_limits.storageBound();
    var scope = try EmissionScope.init(observer_allocator, &snapshot, body, &required, &.{certificate}, scope_limits);
    var scope_owned = true;
    defer if (scope_owned) scope.deinit();
    const load = if (mode == .vector_origin) try builder.loadVectorIndex(parameter, index, 2) else try builder.loadIndex(if (mode == .alias) other_parameter else parameter, index);
    if (mode == .vector_origin) {
        try std.testing.expectError(error.UnsupportedCoordinateMap, scope.recordLoad(binding, load.ptr));
        return;
    }
    if (mode == .stale_source) binding.body.source_generation += 1;
    if (mode == .changed_profile) source.context().arithmetic_policy.division = .approximate;
    if (mode == .changed_target) try target_policy.setBackendTargetProfile(source.context(), source.choir_module, .{ .backend_kind = .vulkan, .artifact_format = .vulkan_spirv });
    if (mode == .stale_body) binding.body.body_generation += 1;
    if (mode == .alias or mode == .required) {
        try std.testing.expectError(error.InvalidMaterializationCertificate, scope.recordLoad(binding, load.ptr));
        return;
    }
    if (mode == .stale_source or mode == .stale_body or mode == .changed_profile or mode == .changed_target) {
        try std.testing.expectError(error.StaleSourceBinding, scope.recordLoad(binding, load.ptr));
        return;
    }
    if (mode == .loads_exhausted or mode == .visits_exhausted) {
        try std.testing.expectError(error.WorkExhausted, scope.recordLoad(binding, load.ptr));
        try std.testing.expectEqual(@as(u64, 0), scope.refusal.?.limit);
        try std.testing.expectEqual(@as(u64, 1), scope.refusal.?.request);
        return;
    }
    const origin = try scope.recordLoad(binding, load.ptr);
    const input = if (mode == .coexisting) try builder.loadIndex(other_parameter, index) else load;
    const constant = try builder.constantFloat(.f32, 1);
    const sum = try builder.add(input, constant);
    const consumer = defining(sum.ptr).?;
    if (mode == .uses_exhausted) {
        try std.testing.expectError(error.WorkExhausted, scope.recordUse(binding, origin, consumer, 0, input.ptr));
        try std.testing.expectEqual(Refusal{ .resource = .uses, .limit = 0, .in_use = 0, .request = 1 }, scope.refusal.?);
        return;
    }
    try scope.recordUse(binding, origin, consumer, 0, input.ptr);
    if (mode == .changed_use) consumer.setOperandValue(0, constant.ptr);
    try builder.storeIndex(if (mode == .dead) constant else sum, builder.argument(0), index);
    const output_parameter = if (mode == .wrong_output) builder.argument(1) else builder.argument(0);
    try guard.leave();
    try builder.return_();
    var program = try builder.finish();
    builder_owned = false;
    defer {
        scope.deinit();
        scope_owned = false;
        program.deinit();
    }
    if (mode == .live or mode == .wide64) {
        try scope.finish(program.kernelModule(), output_parameter.ptr);
    } else {
        try std.testing.expectError(error.InvalidMaterializationCertificate, scope.finish(program.kernelModule(), output_parameter.ptr));
    }
}

fn checkObserverFailure(allocator: std.mem.Allocator) !void {
    try checkEmission(std.testing.allocator, allocator, .live);
}

const PhysicalCheck = enum { live, ordinary, wrong_transaction, wrong_source_token, wrong_output, wrong_body_token, wrong_anchor_profile, wrong_body, wrong_block, wrong_index, wrong_projected, changed_guard, constant_guard, foreign_index, sibling_scope, changed_source_profile, changed_emitted_profile, changed_emitted_target, changed_target, stale_body, stale_source, model32, maximum32, wide32, wide64, budget };

fn checkPhysical(mode: PhysicalCheck) !void {
    const allocator = std.testing.allocator;
    const semantic = @import("accy_choir").semantic;
    const kernel = @import("../../../kernel/root.zig");
    var source_builder = try semantic.Builder.init(allocator, .testing);
    defer source_builder.deinit();
    const elements: u64 = if (mode == .maximum32) std.math.maxInt(u32) else if (mode == .wide32 or mode == .wide64) @as(u64, std.math.maxInt(u32)) + 1 else 4;
    const typ = try source_builder.tensor(.f32, &.{@intCast(elements)});
    var function = try source_builder.beginFunction("physical_source", &.{typ}, &.{ typ, typ });
    const first = try function.neg(function.parameter(0));
    const output = try function.abs(first);
    try function.return_(&.{ output, first });
    try function.finish();
    const source = try source_builder.finish();
    defer source.deinit();
    const bits: u16 = if (mode == .wide32 or mode == .model32 or mode == .maximum32) 32 else 64;
    try target_policy.setBackendTargetProfile(source.context(), source.choir_module, .{ .backend_kind = if (bits == 32) .vulkan else .cuda, .artifact_format = if (bits == 32) .vulkan_spirv else .cuda_ptx });
    var cache = choir.passes.AnalysisCache.init(allocator, null);
    defer cache.deinit();
    var context = choir.passes.PassContext.init(source.choir_module, source.context(), allocator, &cache);
    defer context.deinit();
    const owner = try source_lifetime.getAnalysis(&context, source.choir_module);
    var builder = try kernel.Builder.init(allocator, .testing, "physical_emitted", &.{ kernel.buffer(.f32, elements), kernel.buffer(.f32, elements) });
    var builder_owned = true;
    defer if (builder_owned) builder.deinit();
    const coordinate = try builder.index1D("i", elements, 4);
    var guard = try builder.guardIndex(coordinate);
    defer guard.abort();
    const block = builder.insertionBlock().ptr;
    const zero = try builder.constantIndex(0);
    const projected = try builder.add(coordinate.index, zero);
    const input = try builder.loadIndex(builder.argument(1), coordinate.index);
    const result = try builder.abs(try builder.neg(input));
    try builder.storeIndex(result, builder.argument(0), coordinate.index);
    try guard.leave();
    var sibling: ?*ir.Block = null;
    if (mode == .sibling_scope) {
        var next_guard = try builder.guardIndex(coordinate);
        defer next_guard.abort();
        sibling = builder.insertionBlock().ptr;
        try next_guard.leave();
    }
    try builder.return_();
    var program = try builder.finish();
    builder_owned = false;
    defer program.deinit();
    var budget = NumericBudget{ .limit = .{ .structural_visits = 100000, .storage_bytes = 100000 } };
    var physical = try PhysicalBody.numerical(owner, output, program.kernelModule(), bits, &budget);
    try physical.require(&budget);
    try std.testing.expect(physical.anchor == null);
    try std.testing.expectError(error.StaleSourceBinding, PhysicalBody.numerical(owner, output, program.kernelModule(), if (bits == 32) 64 else 32, &budget));
    if (mode == .wide32) {
        try std.testing.expectError(error.UnsupportedCoordinateMap, PhysicalDomain.flat(&physical, block, &budget));
        return;
    }
    var domain = try PhysicalDomain.flat(&physical, block, &budget);
    try domain.require(&budget);
    try std.testing.expect(domain.index == coordinate.index.ptr);
    try std.testing.expect(domain.emitted_body == program.kernelModule());
    if (mode == .ordinary or mode == .wrong_transaction or mode == .wrong_source_token or mode == .wrong_output or mode == .wrong_body_token or mode == .wrong_anchor_profile) {
        const image = try choir.bytecode.encodeModule(allocator, source.choir_module);
        defer allocator.free(image);
        var snapshot = try SourceSnapshot.init(allocator, try freshGeneration(), owner, .{ .address = "physical", .inputs = "physical", .image = image }, "physical", bits);
        defer snapshot.deinit();
        if (mode == .wrong_anchor_profile) snapshot.profile[0] ^= 1;
        var body = try BodyIdentity.init(&snapshot, output);
        if (mode == .wrong_transaction) body.transaction_generation += 1;
        if (mode == .wrong_source_token) body.source_generation += 1;
        if (mode == .wrong_body_token) body.body_generation = 0;
        if (mode != .ordinary) {
            try std.testing.expectError(error.StaleSourceBinding, PhysicalBody.ordinary(&snapshot, body, if (mode == .wrong_output) first else output, program.kernelModule(), &budget));
            return;
        }
        var shared = try PhysicalBody.ordinary(&snapshot, body, output, program.kernelModule(), &budget);
        try std.testing.expectEqual(body.body_generation, shared.body_generation);
        try std.testing.expectEqual(snapshot.source_generation, shared.source.generation);
        const ordinary = try EmittedDomain.flatGuard(body, output, block);
        var shared_domain = try PhysicalDomain.ordinary(&shared, ordinary, &budget);
        try shared_domain.require(&budget);
        try std.testing.expect(shared_domain.index == ordinary.index and shared_domain.block == ordinary.block and shared_domain.guard == ordinary.guard);
        var wrong = ordinary;
        wrong.body.body_generation += 1;
        try std.testing.expectError(error.StaleSourceBinding, PhysicalDomain.ordinary(&shared, wrong, &budget));
        wrong = ordinary;
        wrong.index = zero.ptr;
        try std.testing.expectError(error.UnsupportedCoordinateMap, PhysicalDomain.ordinary(&shared, wrong, &budget));
        return;
    }
    switch (mode) {
        .wrong_body => {
            const unrelated = try choir.dialects.builtin.BuiltinDialect.ModuleOp.create(program.kernelModule().context, .unknown);
            defer unrelated.op.erase();
            var other = try PhysicalBody.numerical(owner, output, unrelated.op, bits, &budget);
            try std.testing.expectError(error.UnsupportedCoordinateMap, PhysicalDomain.flat(&other, block, &budget));
        },
        .wrong_block => {
            domain.block = program.kernelModule().getRegion(0).?.getEntryBlock().?;
            try std.testing.expectError(error.UnsupportedCoordinateMap, domain.require(&budget));
        },
        .wrong_index, .wrong_projected => {
            domain.index = if (mode == .wrong_index) zero.ptr else projected.ptr;
            try std.testing.expectError(error.UnsupportedCoordinateMap, domain.require(&budget));
        },
        .changed_guard, .constant_guard => {
            domain.condition.setOperandValue(0, if (mode == .constant_guard) zero.ptr else projected.ptr);
            defer domain.condition.setOperandValue(0, coordinate.index.ptr);
            try std.testing.expectError(error.UnsupportedCoordinateMap, PhysicalDomain.flat(&physical, block, &budget));
            try std.testing.expectError(error.UnsupportedCoordinateMap, domain.require(&budget));
        },
        .foreign_index => {
            const foreign = try choir.dialects.builtin.BuiltinDialect.ModuleOp.create(program.kernelModule().context, .unknown);
            defer foreign.op.erase();
            const global = try choir.dialects.gpu.GpuDialect.GlobalIdxOp.create(program.kernelModule().context, .unknown, .x);
            try foreign.op.getRegion(0).?.getEntryBlock().?.addOperation(global.op);
            domain.condition.setOperandValue(0, global.getResult());
            defer domain.condition.setOperandValue(0, coordinate.index.ptr);
            try std.testing.expectError(error.UnsupportedCoordinateMap, PhysicalDomain.flat(&physical, block, &budget));
        },
        .sibling_scope => {
            const next = try PhysicalDomain.flat(&physical, sibling.?, &budget);
            try std.testing.expect(next.guard != domain.guard and next.block != domain.block);
            try std.testing.expect(next.index == domain.index);
            domain.block = next.block;
            try std.testing.expectError(error.UnsupportedCoordinateMap, domain.require(&budget));
        },
        .changed_source_profile => {
            source.context().arithmetic_policy.division = .approximate;
            try std.testing.expectError(error.StaleSourceBinding, domain.require(&budget));
        },
        .changed_emitted_profile => {
            program.kernelModule().context.arithmetic_policy.subnormals = .flush_permitted;
            try std.testing.expectError(error.StaleSourceBinding, domain.require(&budget));
        },
        .changed_emitted_target => {
            try program.kernelModule().setAttr(target_policy.artifact_format_attr_name, try program.kernelModule().context.getStringAttr("cuda_ptx"));
            try std.testing.expectError(error.StaleSourceBinding, domain.require(&budget));
        },
        .changed_target => {
            try target_policy.setBackendTargetProfile(source.context(), source.choir_module, .{ .backend_kind = .vulkan, .artifact_format = .vulkan_spirv });
            try std.testing.expectError(error.StaleSourceBinding, domain.require(&budget));
        },
        .stale_body => {
            physical = try PhysicalBody.numerical(owner, output, program.kernelModule(), bits, &budget);
            try std.testing.expectError(error.StaleSourceBinding, domain.require(&budget));
        },
        .stale_source => {
            var preserved = choir.passes.pass.PreservedAnalyses.init(allocator);
            defer preserved.deinit();
            cache.invalidate(&preserved);
            physical.source.owner = try source_lifetime.getAnalysis(&context, source.choir_module);
            try std.testing.expectError(error.StaleSourceBinding, domain.require(&budget));
        },
        .budget => {
            var measured = NumericBudget{ .limit = .{ .structural_visits = 100000, .storage_bytes = 100000 } };
            _ = try PhysicalBody.numerical(owner, output, program.kernelModule(), bits, &measured);
            var exact = NumericBudget{ .limit = measured.used };
            _ = try PhysicalBody.numerical(owner, output, program.kernelModule(), bits, &exact);
            inline for (.{ "structural_visits", "storage_bytes" }) |resource| {
                var short = NumericBudget{ .limit = measured.used };
                @field(short.limit, resource) -= 1;
                try std.testing.expectError(error.WorkExhausted, PhysicalBody.numerical(owner, output, program.kernelModule(), bits, &short));
                try std.testing.expectEqual(@field(std.meta.FieldEnum(@TypeOf(short.limit)), resource), short.refusal.?.resource);
            }
            measured = .{ .limit = .{ .structural_visits = 100000, .storage_bytes = 100000 } };
            _ = try PhysicalDomain.flat(&physical, block, &measured);
            exact = .{ .limit = measured.used };
            _ = try PhysicalDomain.flat(&physical, block, &exact);
            inline for (.{ "structural_visits", "storage_bytes" }) |resource| {
                var short = NumericBudget{ .limit = measured.used };
                @field(short.limit, resource) -= 1;
                try std.testing.expectError(error.WorkExhausted, PhysicalDomain.flat(&physical, block, &short));
            }
        },
        .live, .model32, .maximum32, .wide64 => {},
        else => unreachable,
    }
}
