const std = @import("std");
const ir = @import("../root.zig");
const interfaces = @import("root.zig");

pub const ArithmeticPolicy = struct {
    exceptions_masked: bool = true,
    default_rounding: bool = true,
    environment_observable: bool = false,
    subnormals: Subnormals = .preserve,
    division: Rounding = .correctly_rounded,
    square_root: Rounding = .correctly_rounded,
    f32_basic: Basic = .strict,
    f32_transcendental: Transcendental = .hardware,
    shader: Shader = .strict,
    library: Library = .hardware,

    pub const Library = enum(u8) { hardware = 0, correctly_rounded = 1 };

    pub const Shader = enum(u8) { strict = 0, target_native_stage = 1 };

    pub const Basic = enum(u8) { strict = 0, target_native = 1 };

    pub const Transcendental = enum(u8) { hardware = 0, faithful = 1 };

    pub const Subnormals = enum(u8) { preserve = 0, flush_permitted = 1 };

    pub const Rounding = enum(u8) { correctly_rounded = 0, approximate = 1 };

    pub const layout: u8 = 4;
    pub const law_version: u8 = 1;
    pub const canonical_len = 2 + @typeInfo(ArithmeticPolicy).@"struct".field_names.len;

    pub fn permitsFloatingValues(self: ArithmeticPolicy) bool {
        return self.exceptions_masked and self.default_rounding and !self.environment_observable;
    }

    pub fn canonicalBytes(self: ArithmeticPolicy) [canonical_len]u8 {
        var bytes: [canonical_len]u8 = undefined;
        bytes[0] = layout;
        bytes[1] = law_version;
        const info = @typeInfo(ArithmeticPolicy).@"struct";
        inline for (info.field_names, info.field_types, 2..) |name, Field, index| {
            const value = @field(self, name);
            bytes[index] = switch (@typeInfo(Field)) {
                .bool => @intFromBool(value),
                .@"enum" => @backingInt(value),
                else => comptime unreachable,
            };
        }
        return bytes;
    }

    pub fn fromCanonicalBytes(
        bytes: *const [canonical_len]u8,
    ) error{InvalidArithmeticPolicy}!ArithmeticPolicy {
        if (bytes[0] != layout) return error.InvalidArithmeticPolicy;
        if (bytes[1] != law_version) return error.InvalidArithmeticPolicy;
        var policy: ArithmeticPolicy = undefined;
        const info = @typeInfo(ArithmeticPolicy).@"struct";
        inline for (info.field_names, info.field_types, 2..) |name, Field, index| {
            @field(policy, name) = switch (@typeInfo(Field)) {
                .bool => switch (bytes[index]) {
                    0 => false,
                    1 => true,
                    else => return error.InvalidArithmeticPolicy,
                },
                .@"enum" => std.enums.fromInt(Field, bytes[index]) orelse
                    return error.InvalidArithmeticPolicy,
                else => comptime unreachable,
            };
        }
        return policy;
    }

    comptime {
        for (@typeInfo(ArithmeticPolicy).@"struct".field_types) |Field| switch (@typeInfo(Field)) {
            .bool => {},
            .@"enum" => |info| {
                if (info.tag_type != u8 or info.mode != .exhaustive) {
                    @compileError("an arithmetic choice is an exhaustive enum(u8)");
                }
            },
            else => @compileError("an arithmetic choice is a bool or an enum(u8)"),
        };
    }
};

pub const ContextPremise = enum { floating_environment };

pub const Subject = union(enum) {
    operation,
    operand: usize,
    result: usize,
    global: []const u8,
    region: usize,
};

pub const Footprint = struct {
    offset: u64,
    length: u64,
};

pub const Scope = union(enum) {
    unknown,
    operation,
    region: usize,
    named: []const u8,
};

pub const Resource = struct {
    subject: Subject = .operation,
    address_space: ?u32 = null,
    bytes: ?Footprint = null,
    alias_scope: Scope = .unknown,
    lifetime: Scope = .unknown,
    allocator_domain: ?[]const u8 = null,
    ordering_scope: Scope = .unknown,
    state_key: ?[]const u8 = null,
};

pub const EventKind = enum {
    read,
    write,
    failure,
    trap,
    diverge,
    allocate,
    free,
    retain,
    release,
    borrow,
    move,
    foreign,
    io,
    state_observe,
    state_update,
    state_draw,
    state_memo,
    launch,
    synchronize,
};

pub const Event = struct {
    kind: EventKind,
    resource: Resource = .{},
    ordered: bool = false,
    failure_name: ?[]const u8 = null,
};

pub const RequirementKind = enum {
    nonzero,
    quotient_representable,
    in_bounds,
    live,
    terminates,
    execution_context,
    conversion_representable,
    callee_contract,
};

pub const Requirement = struct {
    kind: RequirementKind,
    subject: Subject,
    related: ?Subject = null,
};

pub const Ownership = enum { none, owned, borrowed, transferred, unknown };

pub const ResultFact = struct {
    index: usize,
    fresh_identity: bool = false,
    alias: ?Subject = null,
    ownership: Ownership = .unknown,
    lifetime: Scope = .unknown,
};

pub const Execution = enum { immediate, conditional, repeated, latent, unknown };

pub const RegionFact = struct {
    index: usize,
    execution: Execution = .unknown,
    may_diverge: bool = true,
    captures: bool = true,
};

pub const Binding = struct {
    region: usize,
    argument: usize,
    source: Subject,
};

pub const Fact = union(enum) {
    event: Event,
    requirement: Requirement,
    result: ResultFact,
    region: RegionFact,
    binding: Binding,
    premise: ContextPremise,
};

pub const Facts = struct {
    records: []const Fact = &.{},
    complete: bool = false,
};

pub const Capacity = struct {
    entries: usize = 0,
    per_operand: usize = 0,
    per_result: usize = 0,
    per_region: usize = 0,

    pub fn count(self: Capacity, operands: usize, results: usize, regions: usize) ?usize {
        var record_count = self.entries;
        const counts = [_]usize{ operands, results, regions };
        const rates = [_]usize{ self.per_operand, self.per_result, self.per_region };
        for (counts, rates) |n, rate| {
            const increment = std.math.mul(usize, n, rate) catch return null;
            record_count = std.math.add(usize, record_count, increment) catch return null;
        }
        return record_count;
    }
};

pub const Collector = struct {
    storage: []Fact,
    used: usize = 0,
    complete: bool = false,
    exhausted: bool = false,
    observer: ?Observer = null,
    work: ?*ir.revision.Work = null,
    work_exhausted: bool = false,

    pub fn charge(self: *Collector, units: usize) bool {
        if (self.work_exhausted) return false;
        if (self.work) |work| work.charge(units) catch {
            self.work_exhausted = true;
            return false;
        };
        return true;
    }

    const Observer = struct {
        context: *anyopaque,
        limit: usize,
        visit: *const fn (*anyopaque, Fact) void,
    };

    pub fn append(self: *Collector, fact: Fact) void {
        if (self.work_exhausted) return;
        if (self.observer) |observer| {
            if (self.used == observer.limit) {
                self.exhausted = true;
                return;
            }
            observer.visit(observer.context, fact);
            self.used += 1;
            return;
        }
        std.debug.assert(self.used <= self.storage.len);
        if (self.used == self.storage.len) {
            self.exhausted = true;
            return;
        }
        self.storage[self.used] = fact;
        self.used += 1;
        std.debug.assert(self.used <= self.storage.len);
    }

    pub fn view(self: *const Collector) Facts {
        if (self.observer != null) return .{};
        return .{
            .records = self.storage[0..self.used],
            .complete = self.complete and !self.exhausted and !self.work_exhausted,
        };
    }

    pub fn valueResults(self: *Collector, subject: EffectSubject) void {
        for (0..subject.resultCount()) |index| {
            self.append(.{ .result = .{ .index = index, .ownership = .none } });
        }
    }
};

pub const LiteralSource = struct {
    operation: []const u8,
    attribute: []const u8,
    payload_kind: ?[]const u8 = null,
};

pub fn literalAttribute(
    op: *const ir.Operation,
    index: usize,
    source: LiteralSource,
    work: ?*ir.revision.Work,
) !?ir.Attribute {
    if (work) |budget| try budget.charge(1);
    if (index >= op.operands.items.len) return null;
    const raw = op.operands.items[index].value.getDefiningOp() orelse return null;
    const definition: *const ir.Operation = @ptrCast(@alignCast(raw));
    if (work) |budget| {
        try budget.charge(source.operation.len + definition.name.name.len + 1);
        var attrs = definition.getAttrs();
        while (attrs.next()) |attr| try budget.charge(attr.name.len + source.attribute.len + 1);
    }
    if (!std.mem.eql(u8, definition.name.name, source.operation)) return null;
    return definition.getAttr(source.attribute);
}

pub const EffectSubject = struct {
    handle: *const Handle,
    literal: ?LiteralSource,
    collector: *Collector,

    const Handle = opaque {};

    fn of(op: *const ir.Operation, literal: ?LiteralSource, collector: *Collector) EffectSubject {
        return .{ .handle = @ptrCast(op), .literal = literal, .collector = collector };
    }

    fn operation(self: EffectSubject) *const ir.Operation {
        return @ptrCast(@alignCast(self.handle));
    }

    pub fn name(self: EffectSubject) []const u8 {
        return self.operation().name.name;
    }

    pub fn attr(self: EffectSubject, attribute: []const u8) ?ir.Attribute {
        return self.operation().getAttr(attribute);
    }

    pub fn attrAs(self: EffectSubject, comptime T: type, attribute: []const u8) ?*const T {
        return self.operation().getAttrAs(T, attribute);
    }

    pub fn operandCount(self: EffectSubject) usize {
        return self.operation().getNumOperands();
    }

    pub fn resultCount(self: EffectSubject) usize {
        return self.operation().getNumResults();
    }

    pub fn regionCount(self: EffectSubject) usize {
        return self.operation().getNumRegions();
    }

    pub fn operandType(self: EffectSubject, index: usize) ir.Type {
        return self.operation().operands.items[index].value.type;
    }

    pub fn resultType(self: EffectSubject, index: usize) ir.Type {
        return self.operation().results.items[index].type;
    }

    pub fn arithmeticPolicy(self: EffectSubject) ArithmeticPolicy {
        return self.operation().getContext().arithmetic_policy;
    }

    pub fn operandLiteralInt(self: EffectSubject, index: usize) ?i64 {
        const attribute = self.literalOf(index) orelse return null;
        if (!self.collector.charge(@sizeOf(i64))) return null;
        return (attribute.cast(ir.Attribute.IntegerAttr) orelse return null).getValue();
    }

    pub fn operandLiteralFloat(self: EffectSubject, index: usize) ?f64 {
        const attribute = self.literalOf(index) orelse return null;
        if (!self.collector.charge(@sizeOf(f64))) return null;
        return (attribute.cast(ir.Attribute.FloatAttr) orelse return null).getValue();
    }

    pub fn operandLiteralBytes(self: EffectSubject, index: usize) ?[]const u8 {
        const source = self.literal orelse return null;
        const kind = source.payload_kind orelse return null;
        const attribute = self.literalOf(index) orelse return null;
        if (!std.mem.eql(u8, attribute.abstract.name, kind)) return null;
        const payload = (attribute.cast(ir.Attribute.DialectAttr) orelse return null).payload;
        if (!self.collector.charge(payload.len)) return null;
        return payload;
    }

    fn literalOf(self: EffectSubject, index: usize) ?ir.Attribute {
        if (self.collector.work_exhausted) return null;
        return literalAttribute(self.operation(), index, self.literal orelse return null, self.collector.work) catch {
            self.collector.work_exhausted = true;
            return null;
        };
    }
};

pub const Spec = struct {
    callee_only_incomplete: bool = false,
    facts: []const Fact = &.{},
    complete: bool = false,
    capacity: Capacity = .{},
    literal: ?LiteralSource = null,
    enumerate: ?*const fn (EffectSubject, *Collector) void = null,
    callback_work: Capacity = .{ .entries = 64, .per_operand = 64, .per_result = 64, .per_region = 64 },
};

pub const EffectOpInterface = struct {
    pub const interface_name = "ir.interface.effects";
    pub const id = interfaces.interfaceId(interface_name);

    pub const VTable = struct {
        capacity: Capacity,
        callee_only_incomplete: bool = false,
        facts: []const Fact = &.{},
        complete: bool = false,
        literal: ?LiteralSource = null,
        enumerate: ?*const fn (EffectSubject, *Collector) void = null,
        callback_work: Capacity = .{ .entries = 64, .per_operand = 64, .per_result = 64, .per_region = 64 },

        pub fn collect(self: *const VTable, op: *const ir.Operation, collector: *Collector) void {
            collector.complete = self.complete;
            for (self.facts) |fact| collector.append(fact);
            const enumerate = self.enumerate orelse return;
            const cost = self.callback_work.count(op.getNumOperands(), op.getNumResults(), op.getNumRegions()) orelse {
                collector.work_exhausted = true;
                if (collector.work) |work| work.rejected = std.math.maxInt(usize);
                return;
            };
            if (!collector.charge(cost)) return;
            enumerate(EffectSubject.of(op, self.literal, collector), collector);
        }
    };

    pub fn entry(vtable: *const VTable) interfaces.InterfaceEntry {
        return .{ .id = id, .vtable = vtable };
    }

    pub fn entryFor(comptime spec: Spec) interfaces.InterfaceEntry {
        const Implementation = struct {
            const vtable = VTable{
                .capacity = .{
                    .entries = spec.facts.len + spec.capacity.entries,
                    .per_operand = spec.capacity.per_operand,
                    .per_result = spec.capacity.per_result,
                    .per_region = spec.capacity.per_region,
                },
                .callee_only_incomplete = spec.callee_only_incomplete,
                .facts = spec.facts,
                .complete = spec.complete,
                .literal = spec.literal,
                .enumerate = spec.enumerate,
                .callback_work = spec.callback_work,
            };
        };
        return entry(&Implementation.vtable);
    }
};

pub const Declaration = struct {
    callee_only_incomplete: bool = false,
    storage: []Fact = &.{},
    facts: Facts = .{},
    exhausted: bool = false,

    pub fn deinit(self: *Declaration, allocator: std.mem.Allocator) void {
        allocator.free(self.storage);
        self.* = .{};
    }
};

pub fn inspect(allocator: std.mem.Allocator, op: *ir.Operation) !Declaration {
    const vtable = op.getInterface(EffectOpInterface) orelse return .{};
    const count = vtable.capacity.count(
        op.getNumOperands(),
        op.getNumResults(),
        op.getNumRegions(),
    ) orelse return .{ .exhausted = true };
    const storage = try allocator.alloc(Fact, count);
    errdefer allocator.free(storage);
    var collector = Collector{ .storage = storage };
    vtable.collect(op, &collector);
    try validate(op, collector.view());
    return .{
        .storage = storage,
        .facts = collector.view(),
        .exhausted = collector.exhausted,
        .callee_only_incomplete = vtable.callee_only_incomplete and vtable.enumerate == null,
    };
}

pub fn composeCallee(allocator: std.mem.Allocator, local: Declaration, callee: Declaration) !Declaration {
    const count = std.math.add(usize, local.facts.records.len, callee.facts.records.len) catch
        return error.OutOfMemory;
    const storage = try allocator.alloc(Fact, count);
    var used: usize = 0;
    var complete = (local.facts.complete or local.callee_only_incomplete) and
        !local.exhausted and callee.facts.complete and !callee.exhausted;
    for (local.facts.records) |fact| {
        if (fact == .requirement and fact.requirement.kind == .callee_contract and
            fact.requirement.subject == .operation and fact.requirement.related == null) continue;
        storage[used] = fact;
        used += 1;
    }
    for (callee.facts.records) |fact| {
        var overlaps_result = false;
        if (fact == .result) for (storage[0..used]) |prior| {
            if (prior != .result or prior.result.index != fact.result.index) continue;
            if (!std.meta.eql(prior, fact)) complete = false;
            overlaps_result = true;
        };
        if (overlaps_result) continue;
        storage[used] = fact;
        used += 1;
    }
    return .{ .storage = storage, .facts = .{ .records = storage[0..used], .complete = complete } };
}

pub fn collectInto(op: *ir.Operation, storage: []Fact) !Facts {
    const vtable = op.getInterface(EffectOpInterface) orelse return .{};
    var collector = Collector{ .storage = storage };
    vtable.collect(op, &collector);
    try validate(op, collector.view());
    return collector.view();
}

pub const ShapeError = error{
    InvalidEffectPremise,
    InvalidEffectSubject,
    InvalidEffectFootprint,
    InvalidEffectScope,
    InvalidEffectResult,
    InvalidEffectRegion,
    InvalidEffectBinding,
    DuplicateEffectResult,
    DuplicateEffectRegion,
    DuplicateEffectBinding,
    MissingEffectResult,
    MissingEffectRegion,
    ContradictoryEffectResult,
};

fn validateSubject(op: *const ir.Operation, subject: Subject) ShapeError!void {
    const valid = switch (subject) {
        .operation => true,
        .operand => |index| index < op.getNumOperands(),
        .result => |index| index < op.getNumResults(),
        .global => |name| name.len > 0,
        .region => |index| index < op.getNumRegions(),
    };
    if (!valid) return error.InvalidEffectSubject;
}

fn validateScope(op: *const ir.Operation, scope: Scope) ShapeError!void {
    switch (scope) {
        .unknown, .operation => {},
        .region => |index| if (index >= op.getNumRegions()) return error.InvalidEffectScope,
        .named => |name| if (name.len == 0) return error.InvalidEffectScope,
    }
}

fn validateResource(op: *const ir.Operation, resource: Resource) ShapeError!void {
    try validateSubject(op, resource.subject);
    try validateScope(op, resource.alias_scope);
    try validateScope(op, resource.lifetime);
    try validateScope(op, resource.ordering_scope);
    if (resource.bytes) |bytes| {
        _ = std.math.add(u64, bytes.offset, bytes.length) catch return error.InvalidEffectFootprint;
    }
    if (resource.allocator_domain) |name| {
        if (name.len == 0) return error.InvalidEffectScope;
    }
    if (resource.state_key) |name| {
        if (name.len == 0) return error.InvalidEffectScope;
    }
}

fn validateResult(op: *const ir.Operation, fact: ResultFact) ShapeError!void {
    if (fact.index >= op.getNumResults()) return error.InvalidEffectResult;
    try validateScope(op, fact.lifetime);
    if (fact.alias) |alias| {
        try validateSubject(op, alias);
        if (fact.fresh_identity) return error.ContradictoryEffectResult;
        switch (alias) {
            .result => |index| if (index == fact.index) return error.ContradictoryEffectResult,
            .operand, .global => {},
            .operation, .region => return error.ContradictoryEffectResult,
        }
    }
    if (fact.fresh_identity and fact.ownership == .borrowed) {
        return error.ContradictoryEffectResult;
    }
}

fn validateFact(op: *const ir.Operation, fact: Fact) ShapeError!void {
    switch (fact) {
        .premise => switch (fact.premise) {
            .floating_environment => {
                if (!op.getContext().arithmetic_policy.permitsFloatingValues()) {
                    return error.InvalidEffectPremise;
                }
            },
        },
        .event => |event| try validateResource(op, event.resource),
        .requirement => |requirement| {
            try validateSubject(op, requirement.subject);
            if (requirement.related) |related| try validateSubject(op, related);
        },
        .result => |result| try validateResult(op, result),
        .region => |region| {
            if (region.index >= op.getNumRegions()) return error.InvalidEffectRegion;
        },
        .binding => |binding| {
            if (binding.region >= op.getNumRegions()) return error.InvalidEffectBinding;
            const region = &op.regions.items[binding.region];
            const block = region.blocks.head orelse return error.InvalidEffectBinding;
            if (binding.argument >= block.arguments.items.len) return error.InvalidEffectBinding;
            try validateSubject(op, binding.source);
        },
    }
}

pub fn validate(op: *const ir.Operation, facts: Facts) ShapeError!void {
    for (facts.records, 0..) |fact, index| {
        try validateFact(op, fact);
        for (facts.records[0..index]) |prior| {
            try validatePair(fact, prior);
        }
    }
    if (!facts.complete) return;
    for (0..op.getNumResults()) |index| {
        if (!hasResult(facts, index)) return error.MissingEffectResult;
    }
    for (0..op.getNumRegions()) |index| {
        if (!hasRegion(facts, index)) return error.MissingEffectRegion;
    }
}

fn hasResult(facts: Facts, index: usize) bool {
    for (facts.records) |fact| {
        if (fact == .result and fact.result.index == index) return true;
    }
    return false;
}

fn hasRegion(facts: Facts, index: usize) bool {
    for (facts.records) |fact| {
        if (fact == .region and fact.region.index == index) return true;
    }
    return false;
}

fn validatePair(fact: Fact, prior: Fact) ShapeError!void {
    if (fact == .result and prior == .result and fact.result.index == prior.result.index) {
        return error.DuplicateEffectResult;
    }
    if (fact == .binding and prior == .binding and fact.binding.region == prior.binding.region and
        fact.binding.argument == prior.binding.argument) return error.DuplicateEffectBinding;
    if (fact == .region and prior == .region and fact.region.index == prior.region.index) {
        return error.DuplicateEffectRegion;
    }
}

const Verification = struct {
    op: *ir.Operation,
    vtable: *const EffectOpInterface.VTable,
    limit: usize,
    seen: usize = 0,
    results: usize = 0,
    regions: usize = 0,
    failure: ?ShapeError = null,

    fn visit(raw: *anyopaque, fact: Fact) void {
        const self: *Verification = @ptrCast(@alignCast(raw));
        if (self.failure != null) return;
        self.check(fact) catch |err| {
            self.failure = err;
        };
    }

    fn check(self: *Verification, fact: Fact) ShapeError!void {
        try validateFact(self.op, fact);
        var prior = PriorFacts{ .fact = fact };
        var collector = Collector{
            .storage = &.{},
            .observer = .{ .context = &prior, .limit = self.seen, .visit = PriorFacts.visit },
        };
        self.vtable.collect(self.op, &collector);
        if (prior.failure) |err| return err;
        if (fact == .result) self.results += 1;
        if (fact == .region) self.regions += 1;
        self.seen += 1;
        std.debug.assert(self.seen <= self.limit);
    }
};

const PriorFacts = struct {
    fact: Fact,
    failure: ?ShapeError = null,

    fn visit(raw: *anyopaque, prior: Fact) void {
        const self: *PriorFacts = @ptrCast(@alignCast(raw));
        validatePair(self.fact, prior) catch |err| {
            self.failure = err;
        };
    }
};

const held_facts = 16;

pub fn verify(op: *ir.Operation) ShapeError!void {
    const vtable = op.getInterface(EffectOpInterface) orelse return;
    const limit = vtable.capacity.count(
        op.getNumOperands(),
        op.getNumResults(),
        op.getNumRegions(),
    ) orelse return;
    if (limit <= held_facts) {
        var storage: [held_facts]Fact = undefined;
        var collector = Collector{ .storage = storage[0..limit] };
        vtable.collect(op, &collector);
        return validate(op, collector.view());
    }
    var verification = Verification{ .op = op, .vtable = vtable, .limit = limit };
    var collector = Collector{
        .storage = &.{},
        .observer = .{ .context = &verification, .limit = limit, .visit = Verification.visit },
    };
    vtable.collect(op, &collector);
    if (verification.failure) |err| return err;
    if (!collector.complete or collector.exhausted) return;
    if (verification.results != op.getNumResults()) return error.MissingEffectResult;
    if (verification.regions != op.getNumRegions()) return error.MissingEffectRegion;
}

pub const Question = enum { discard, repeatable, keeps_memory };

pub fn answers(op: *ir.Operation, comptime question: Question) bool {
    const vtable = op.getInterface(EffectOpInterface) orelse return false;
    const limit = vtable.capacity.count(
        op.getNumOperands(),
        op.getNumResults(),
        op.getNumRegions(),
    ) orelse return false;
    const Judgment = Judge(question);
    var judgment = Judgment{};
    if (limit <= held_facts) {
        var storage: [held_facts]Fact = undefined;
        var held = Collector{ .storage = storage[0..limit] };
        vtable.collect(op, &held);
        const facts = held.view();
        validate(op, facts) catch return false;
        for (facts.records) |fact| Judgment.visit(&judgment, fact);
        return facts.complete and judgment.holds;
    }
    verify(op) catch return false;
    var collector = Collector{
        .storage = &.{},
        .observer = .{ .context = &judgment, .limit = limit, .visit = Judgment.visit },
    };
    vtable.collect(op, &collector);
    return collector.complete and !collector.exhausted and judgment.holds;
}

fn Judge(comptime question: Question) type {
    return struct {
        holds: bool = true,

        fn visit(raw: *anyopaque, fact: Fact) void {
            const self: *@This() = @ptrCast(@alignCast(raw));
            const records = [_]Fact{fact};
            const one = Facts{ .records = &records, .complete = true };
            const holds = switch (question) {
                .discard => discard(one),
                .repeatable => repeatableExpression(one),
                .keeps_memory => keepsMemory(one),
            };
            self.holds = self.holds and holds;
        }
    };
}

pub fn total(facts: Facts) bool {
    if (!facts.complete) return false;
    for (facts.records) |fact| switch (fact) {
        .event => |event| {
            if (event.ordered) return false;
            if (event.kind != .read and event.kind != .write) return false;
        },
        .requirement => return false,
        .result => |result| {
            if (result.fresh_identity or result.ownership != .none) return false;
        },
        .region => |region| {
            if (region.execution != .latent) return false;
        },
        .binding, .premise => {},
    };
    return true;
}

pub fn readOnly(facts: Facts) bool {
    if (!facts.complete) return false;
    for (facts.records) |fact| switch (fact) {
        .event => |event| if (event.kind != .read or event.ordered) return false,
        else => {},
    };
    return true;
}

pub fn memoryFree(facts: Facts) bool {
    if (!facts.complete) return false;
    for (facts.records) |fact| {
        if (fact == .event) return false;
    }
    return true;
}

pub const Stability = struct {
    read_values: bool = false,
    execution_context: bool = false,
};

pub fn stable(facts: Facts, proof: Stability) bool {
    if (!total(facts)) return false;
    return memoryFree(facts) or (proof.read_values and proof.execution_context);
}

pub fn discard(facts: Facts) bool {
    return total(facts) and readOnly(facts);
}

pub fn keepsMemory(facts: Facts) bool {
    if (!facts.complete) return false;
    for (facts.records) |fact| switch (fact) {
        .event => |event| switch (event.kind) {
            .read => if (event.ordered) return false,
            .failure, .trap, .diverge, .allocate => {},
            else => return false,
        },
        else => {},
    };
    return true;
}

pub fn duplicate(facts: Facts, proof: Stability) bool {
    return discard(facts) and stable(facts, proof);
}

pub fn speculate(facts_at_destination: Facts, operands_available: bool) bool {
    return operands_available and discard(facts_at_destination);
}

pub fn repeatableExpression(facts: Facts) bool {
    return discard(facts) and memoryFree(facts);
}

pub const Crossing = struct {
    no_dependencies: bool = false,
    concurrency_exclusive: bool = false,
};

pub fn accessConflict(a: Event, b: Event, proven_disjoint: bool) bool {
    if (a.ordered or b.ordered) return true;
    const a_access = a.kind == .read or a.kind == .write;
    const b_access = b.kind == .read or b.kind == .write;
    if (!a_access or !b_access) return true;
    if (a.kind == .read and b.kind == .read) return false;
    return !proven_disjoint;
}

pub fn reorder(a: Facts, b: Facts, crossing: Crossing) bool {
    if (!crossing.no_dependencies or !total(a) or !total(b)) return false;
    if ((!memoryFree(a) or !memoryFree(b)) and !crossing.concurrency_exclusive) return false;
    for (a.records) |left| {
        if (left != .event) continue;
        for (b.records) |right| {
            if (right != .event) continue;
            if (accessConflict(left.event, right.event, false)) return false;
        }
    }
    return true;
}

fn expectNoPermissions(facts: Facts) !void {
    try std.testing.expect(!discard(facts));
    try std.testing.expect(!duplicate(facts, .{ .read_values = true, .execution_context = true }));
    try std.testing.expect(!speculate(facts, true));
    try std.testing.expect(!repeatableExpression(facts));
    try std.testing.expect(!reorder(facts, .{ .complete = true }, .{
        .no_dependencies = true,
        .concurrency_exclusive = true,
    }));
}

fn testEnumerateValues(subject: EffectSubject, collector: *Collector) void {
    collector.valueResults(subject);
    collector.complete = subject.attr("incomplete") == null;
}

fn testResultOperation(ctx: *ir.Context) !*ir.Operation {
    try ctx.allowUnregistered();
    _ = try ctx.registerOperation("effect_result", .{});
    _ = try ctx.registerType("effect_value");
    const typ = try ctx.getDialectTypeFromName("effect_value");
    var state = ir.Operation.State.init("effect_result", .unknown);
    state.addTypes(&.{typ});
    state.addRegion();
    return ctx.createOperation(state);
}

fn testVerifyWithoutScratch(ctx: *ir.Context) !void {
    try ctx.allowUnregistered();
    _ = try ctx.registerOperation("effects.no_scratch", .{});
    try ctx.registerOperationInterface("effects.no_scratch", EffectOpInterface.entryFor(.{
        .complete = true,
        .facts = &.{.{ .event = .{ .kind = .write } }},
    }));
    const op = try ctx.createOperation(ir.Operation.State.init("effects.no_scratch", .unknown));
    const original = op.allocator;
    defer op.allocator = original;
    var failing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .fail_index = 0 });
    op.allocator = failing.allocator();
    try verify(op);
    try std.testing.expectEqual(@as(usize, 0), failing.allocations);
}

fn reaches(comptime T: type, comptime Target: type) bool {
    if (T == Target) return true;
    return switch (@typeInfo(T)) {
        .optional => |optional| reaches(optional.child, Target),
        .pointer => |pointer| reaches(pointer.child, Target),
        .array => |array| reaches(array.child, Target),
        else => false,
    };
}
