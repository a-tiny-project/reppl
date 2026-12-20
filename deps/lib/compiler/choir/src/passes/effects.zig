const std = @import("std");
const alloc_arena = @import("alloc_arena");
const ir = @import("core");

const facts = ir.interfaces.effects;

const Dependency = struct {
    op: *ir.Operation,
    revision: []usize,
    declaration: facts.Declaration,
    executes: bool,
    instantiate_body: bool,
    host_contract: bool = false,
    local_declaration: ?facts.Declaration = null,
};

pub const EffectSummary = struct {
    allocator: std.mem.Allocator,
    storage: alloc_arena.Arena,
    context: *ir.Context,
    creation_boundary: u31,
    release_epoch: u64,
    nodes: []Dependency,
    used: usize = 0,
    complete: bool = true,
    revised: bool = true,

    const Question = enum { discard, repeatable, read_only };

    pub fn init(allocator: std.mem.Allocator, op: *ir.Operation) !EffectSummary {
        return build(allocator, op, true);
    }

    pub fn initUnrevised(allocator: std.mem.Allocator, op: *ir.Operation) !EffectSummary {
        return build(allocator, op, false);
    }

    fn build(allocator: std.mem.Allocator, op: *ir.Operation, revised: bool) !EffectSummary {
        var storage = alloc_arena.Arena.init(allocator);
        errdefer storage.deinit();
        const scratch = storage.allocator();
        var self = EffectSummary{
            .allocator = scratch,
            .storage = undefined,
            .context = op.getContext(),
            .creation_boundary = op.getContext().operationCreationBoundary(),
            .release_epoch = op.getContext().operationReleaseEpoch(),
            .nodes = try scratch.alloc(Dependency, 1),
            .revised = revised,
        };
        {
            var visited: std.AutoHashMapUnmanaged(*ir.Operation, void) = .empty;
            defer visited.deinit(scratch);
            try self.append(op, true, false, &visited);
            var index: usize = 0;
            while (self.complete and index < self.used) : (index += 1) {
                try self.expand(index, &visited);
            }
        }
        std.debug.assert(self.used <= self.nodes.len);
        self.allocator = allocator;
        self.storage = storage;
        return self;
    }

    pub fn deinit(self: *EffectSummary) void {
        self.storage.deinit();
        self.* = undefined;
    }

    fn append(
        self: *EffectSummary,
        op: *ir.Operation,
        executes: bool,
        body: bool,
        visited: *std.AutoHashMapUnmanaged(*ir.Operation, void),
    ) !void {
        if (!self.complete) return;
        if (op.tracking_prev == null) {
            self.complete = false;
            return;
        }
        if (op.getContext() != self.context) {
            self.complete = false;
            return;
        }
        if (self.used != 0) {
            if (visited.count() == 0) try visited.put(self.allocator, self.nodes[0].op, {});
            const entry = try visited.getOrPut(self.allocator, op);
            if (entry.found_existing) {
                self.complete = false;
                return;
            }
        }
        if (self.used == self.nodes.len) {
            self.nodes = try self.allocator.realloc(self.nodes, self.nodes.len * 2);
        }
        const callee = resolveCallee(op);
        const host_declaration = if (callee) |target|
            try ir.interfaces.host.callDeclaration(self.allocator, op, target, .standard)
        else
            null;
        const local = try facts.inspect(self.allocator, op);
        var declaration = if (host_declaration) |host|
            try facts.composeCallee(self.allocator, local, host)
        else
            local;
        errdefer declaration.deinit(self.allocator);
        const revision: []usize = if (self.revised) try ir.revision.record(self.allocator, op, .{}) else &.{};
        self.nodes[self.used] = .{
            .op = op,
            .revision = revision,
            .declaration = declaration,
            .executes = executes,
            .instantiate_body = body,
            .host_contract = host_declaration != null,
            .local_declaration = if (host_declaration != null) local else null,
        };
        self.used += 1;
        if (host_declaration != null) try self.append(callee.?, false, false, visited);
        if (executes and !declaration.facts.complete) self.complete = false;
    }

    fn expand(
        self: *EffectSummary,
        index: usize,
        visited: *std.AutoHashMapUnmanaged(*ir.Operation, void),
    ) !void {
        const node = self.nodes[index];
        for (node.op.regions.items, 0..) |*region, region_index| {
            const mode = regionExecution(node.declaration.facts, region_index);
            if (node.executes and mode == .unknown) self.complete = false;
            if (!self.complete) return;
            const executes = node.executes and (mode != .latent or node.instantiate_body);
            var blocks = region.getBlocks();
            while (blocks.next()) |block| {
                var operations = block.getOperations();
                while (operations.next()) |child| {
                    try self.append(child, executes, false, visited);
                    if (!self.complete) return;
                }
            }
        }
        if (!node.host_contract and node.op.hasInterface(ir.interfaces.CallOpInterface)) {
            if (resolveCallee(node.op)) |callee| {
                try self.append(callee, node.executes, true, visited);
            } else if (node.executes) self.complete = false;
        }
    }

    pub fn isCurrent(self: *const EffectSummary) bool {
        std.debug.assert(self.revised);
        if (self.used != 0 and self.context.operationReleaseEpoch() != self.release_epoch) {
            if (!self.context.listsOperation(self.nodes[0].op)) return false;
        }
        for (self.nodes[0..self.used]) |node| {
            if (!self.context.containsOperation(node.op)) return false;
            if (!node.op.createdBefore(self.creation_boundary)) return false;
            if (!ir.revision.matches(node.op, node.revision, .{})) return false;
        }
        for (self.nodes[0..self.used]) |node| {
            if (!declarationHolds(node)) return false;
        }
        return true;
    }

    pub fn discard(self: *const EffectSummary) bool {
        return self.all(.discard);
    }

    pub fn repeatableExpression(self: *const EffectSummary) bool {
        return self.all(.repeatable);
    }

    pub fn duplicate(self: *const EffectSummary, stability: facts.Stability) bool {
        if (!self.discard()) return false;
        for (self.nodes[0..self.used]) |node| {
            if (node.executes and !facts.duplicate(node.declaration.facts, stability)) return false;
        }
        return true;
    }

    pub fn speculate(self: *const EffectSummary, operands_available: bool) bool {
        if (!self.discard()) return false;
        for (self.nodes[0..self.used]) |node| {
            if (node.executes and !facts.speculate(node.declaration.facts, operands_available)) {
                return false;
            }
        }
        return true;
    }

    pub fn reorder(self: *const EffectSummary, other: *const EffectSummary) bool {
        if (!self.complete or !other.complete) return false;
        if (!self.answersCurrent() or !other.answersCurrent()) return false;
        for (self.nodes[0..self.used]) |left| {
            if (!left.executes) continue;
            for (other.nodes[0..other.used]) |right| {
                if (!right.executes) continue;
                if (dependsOn(left.op, right.op) or dependsOn(right.op, left.op)) return false;
                if (!facts.reorder(left.declaration.facts, right.declaration.facts, .{
                    .no_dependencies = true,
                })) return false;
            }
        }
        return true;
    }

    pub fn blocksEveryCrossing(self: *const EffectSummary) bool {
        if (!self.complete or !self.answersCurrent()) return true;
        for (self.nodes[0..self.used]) |node| {
            if (!node.executes) continue;
            if (!facts.total(node.declaration.facts)) return true;
            if (!facts.memoryFree(node.declaration.facts)) return true;
        }
        return false;
    }

    pub fn invalidatesStores(self: *const EffectSummary) bool {
        return !self.all(.read_only);
    }

    pub fn observesStores(self: *const EffectSummary) bool {
        return !self.repeatableExpression();
    }

    fn all(self: *const EffectSummary, comptime action: Question) bool {
        if (!self.complete or !self.answersCurrent()) return false;
        return self.holds(action);
    }

    fn answersCurrent(self: *const EffectSummary) bool {
        return !self.revised or self.isCurrent();
    }

    fn holds(self: *const EffectSummary, comptime action: Question) bool {
        std.debug.assert(self.complete);
        for (self.nodes[0..self.used]) |node| {
            if (!node.executes) continue;
            const allowed = switch (action) {
                .discard, .read_only => facts.discard(node.declaration.facts),
                .repeatable => facts.repeatableExpression(node.declaration.facts),
            };
            if (!allowed) return false;
        }
        return true;
    }
};

fn regionExecution(declaration: facts.Facts, index: usize) facts.Execution {
    for (declaration.records) |record| switch (record) {
        .region => |region| if (region.index == index) return region.execution,
        else => {},
    };
    return .unknown;
}

fn declarationHolds(node: Dependency) bool {
    const op = node.op;
    if (node.host_contract) {
        const call = op.interface(ir.interfaces.CallOpInterface) orelse return false;
        const arguments = call.call(.getArgumentValues, .{});
        if (call.call(.getArgumentKeywords, .{}).len != 0 or arguments.len != op.getNumOperands()) return false;
        for (arguments, op.getOperandValues()) |actual, operand| if (actual != operand) return false;
    }
    const vtable = op.getInterface(facts.EffectOpInterface) orelse return true;
    const limit = vtable.capacity.count(
        op.getNumOperands(),
        op.getNumResults(),
        op.getNumRegions(),
    ) orelse return true;
    const Replay = struct {
        recorded: []const facts.Fact,
        seen: usize = 0,
        same: bool = true,

        fn visit(raw: *anyopaque, fact: facts.Fact) void {
            const replay: *@This() = @ptrCast(@alignCast(raw));
            if (!replay.same) return;
            if (replay.seen == replay.recorded.len or
                !std.meta.eql(replay.recorded[replay.seen], fact))
            {
                replay.same = false;
                return;
            }
            replay.seen += 1;
        }
    };
    const recorded = node.local_declaration orelse node.declaration;
    var replay = Replay{ .recorded = recorded.facts.records };
    var collector = facts.Collector{
        .storage = &.{},
        .observer = .{ .context = &replay, .limit = limit, .visit = Replay.visit },
    };
    vtable.collect(op, &collector);
    return recorded.callee_only_incomplete == (vtable.callee_only_incomplete and vtable.enumerate == null) and
        replay.same and replay.seen == recorded.facts.records.len and
        collector.exhausted == recorded.exhausted and
        (collector.complete and !collector.exhausted) == recorded.facts.complete;
}

fn resolveCallee(op: *ir.Operation) ?*ir.Operation {
    const call = op.interface(ir.interfaces.CallOpInterface) orelse return null;
    const name = call.call(.getCalleeSymbol, .{}) orelse return null;
    return ir.SymbolTable.lookupNearestSymbolFrom(op, name);
}

fn dependsOn(user: *ir.Operation, definition: *ir.Operation) bool {
    if (user == definition) return true;
    if (user.isAncestor(definition) or definition.isAncestor(user)) return true;
    for (user.operands.items) |operand| {
        if (operand.value.getDefiningOp() == @as(*anyopaque, @ptrCast(definition))) return true;
    }
    return false;
}

pub const Permission = enum {
    yes,
    no,
    unaffordable,
};

pub fn isLeaf(op: *ir.Operation) bool {
    return op.getNumRegions() == 0 and !op.hasInterface(ir.interfaces.CallOpInterface);
}

pub fn permitsDiscard(op: *ir.Operation) bool {
    return discardPermission(op) == .yes;
}

pub fn discardPermission(op: *ir.Operation) Permission {
    if (!op.hasInterface(facts.EffectOpInterface)) return .no;
    if (isLeaf(op)) return if (facts.answers(op, .discard)) .yes else .no;
    return answerOnce(op, .discard);
}

pub fn leafPermitsDiscard(op: *ir.Operation) bool {
    std.debug.assert(isLeaf(op));
    return op.hasInterface(facts.EffectOpInterface) and facts.answers(op, .discard);
}

pub fn leafKeepsMemory(op: *ir.Operation) bool {
    std.debug.assert(isLeaf(op));
    return op.hasInterface(facts.EffectOpInterface) and facts.answers(op, .keeps_memory);
}

fn answerOnce(op: *ir.Operation, comptime action: EffectSummary.Question) Permission {
    var summary = EffectSummary.initUnrevised(op.allocator, op) catch |err| switch (err) {
        error.OutOfMemory => return .unaffordable,
        else => return .no,
    };
    defer summary.deinit();
    return if (summary.complete and summary.holds(action)) .yes else .no;
}

pub fn permitsDiscardingLocalAccesses(op: *ir.Operation) Permission {
    if (!op.hasInterface(facts.EffectOpInterface)) return .no;
    var declaration = facts.inspect(op.allocator, op) catch |err| switch (err) {
        error.OutOfMemory => return .unaffordable,
        else => return .no,
    };
    defer declaration.deinit(op.allocator);
    if (!declaration.facts.complete) return .no;

    const cell = op.getResult(0) orelse return .no;
    var allocates = false;
    for (declaration.facts.records) |record| switch (record) {
        .event => |event| switch (event.kind) {
            .allocate => {
                if (!subjectIsResult(event.resource.subject, 0)) return .no;
                allocates = true;
            },
            .failure => {},
            else => return .no,
        },
        .result => |result| {
            if (result.index != 0) continue;
            if (!result.fresh_identity) return .no;
            if (result.alias != null) return .no;
        },
        .requirement => return .no,
        .region, .binding, .premise => {},
    };
    if (!allocates) return .no;

    var use = cell.first_use;
    while (use) |operand| : (use = operand.next_use) {
        const owner: *ir.Operation = @ptrCast(@alignCast(operand.owner));
        switch (accessesOnly(owner, operand.operand_number)) {
            .yes => {},
            .no => return .no,
            .unaffordable => return .unaffordable,
        }
    }
    return .yes;
}

fn accessesOnly(op: *ir.Operation, index: usize) Permission {
    if (!op.hasInterface(facts.EffectOpInterface)) return .no;
    var declaration = facts.inspect(op.allocator, op) catch |err| switch (err) {
        error.OutOfMemory => return .unaffordable,
        else => return .no,
    };
    defer declaration.deinit(op.allocator);
    if (!declaration.facts.complete) return .no;

    var accesses = false;
    for (declaration.facts.records) |record| switch (record) {
        .event => |event| {
            if (!subjectIsOperand(event.resource.subject, index)) continue;
            if (event.ordered) return .no;
            if (event.kind != .read and event.kind != .write) return .no;
            accesses = true;
        },
        .requirement => |requirement| {
            const names = subjectIsOperand(requirement.subject, index) or
                (requirement.related != null and
                    subjectIsOperand(requirement.related.?, index));
            if (!names) continue;
            if (requirement.kind != .live) return .no;
        },
        .result => |result| {
            const alias = result.alias orelse continue;
            if (subjectIsOperand(alias, index)) return .no;
        },
        .region, .binding, .premise => {},
    };
    return if (accesses) .yes else .no;
}

fn subjectIsOperand(subject: facts.Subject, index: usize) bool {
    return subject == .operand and subject.operand == index;
}

fn subjectIsResult(subject: facts.Subject, index: usize) bool {
    return subject == .result and subject.result == index;
}

pub fn permitsRepeatableExpression(op: *ir.Operation) bool {
    return repeatableExpressionPermission(op) == .yes;
}

pub fn repeatableExpressionPermission(op: *ir.Operation) Permission {
    if (!op.hasInterface(facts.EffectOpInterface)) return .no;
    if (isLeaf(op)) return if (facts.answers(op, .repeatable)) .yes else .no;
    return answerOnce(op, .repeatable);
}

pub fn leafPermitsRepeatableExpression(op: *ir.Operation) bool {
    std.debug.assert(isLeaf(op));
    return op.hasInterface(facts.EffectOpInterface) and facts.answers(op, .repeatable);
}

const pass = @import("pass/root.zig");
const CachedSummary = pass.Analysis(
    EffectSummary,
    "choir.effects",
    &.{},
    computeSummary,
    destroySummary,
    null,
);

pub fn analysis(ctx: *pass.PassContext, op: *ir.Operation) !*EffectSummary {
    const cached = try CachedSummary.get(ctx, op);
    if (!cached.isCurrent()) {
        try ctx.refreshAnalysis(op, &CachedSummary.descriptor, refreshSummary);
    }
    return cached;
}

fn refreshSummary(ctx: *pass.PassContext, op: *ir.Operation, value: *anyopaque) !void {
    const cached: *EffectSummary = @ptrCast(@alignCast(value));
    const replacement = try EffectSummary.init(ctx.allocator, op);
    cached.deinit();
    cached.* = replacement;
}

fn computeSummary(ctx: *pass.PassContext, op: *ir.Operation) !*EffectSummary {
    const result = try ctx.allocator.create(EffectSummary);
    errdefer ctx.allocator.destroy(result);
    result.* = try EffectSummary.init(ctx.allocator, op);
    return result;
}

fn destroySummary(summary: *EffectSummary, allocator: std.mem.Allocator) void {
    summary.deinit();
    allocator.destroy(summary);
}

fn checkSummaryAllocationFailure(allocator: std.mem.Allocator, op: *ir.Operation) !void {
    var summary = try EffectSummary.init(allocator, op);
    defer summary.deinit();
}

fn maybeCompleteEffects(subject: facts.EffectSubject, collector: *facts.Collector) void {
    collector.complete = subject.attr("incomplete") == null;
}

var forbidden_watched: ?*ir.Operation = null;

fn childCompletesEffects(_: facts.EffectSubject, collector: *facts.Collector) void {
    const child = forbidden_watched orelse return;
    collector.complete = child.getAttr("incomplete") == null;
}

fn appendsOneRead(_: facts.EffectSubject, collector: *facts.Collector) void {
    collector.append(.{ .event = .{ .kind = .read } });
}

const nested_latent = facts.Fact{ .region = .{
    .index = 0,
    .execution = .latent,
    .may_diverge = false,
    .captures = false,
} };

fn readsBelowEffects(_: facts.EffectSubject, collector: *facts.Collector) void {
    collector.complete = true;
    const runs = if (forbidden_watched) |found| found.getAttr("run") != null else false;
    collector.append(.{ .region = .{
        .index = 0,
        .execution = if (runs) .immediate else .latent,
        .may_diverge = false,
        .captures = false,
    } });
}

fn regionOp(ctx: *ir.Context, name: []const u8) !*ir.Operation {
    var state = ir.Operation.State.init(name, .unknown);
    state.addRegion();
    const op = try ctx.createOperation(state);
    _ = try op.regions.items[0].addBlock();
    return op;
}

fn nest(parent: *ir.Operation, child: *ir.Operation) !void {
    try parent.regions.items[0].blocks.front().?.addOperation(child);
}

const missing_call_vtable = callVTable("missing");
const callee_call_vtable = callVTable("callee");

fn callVTable(comptime symbol: []const u8) ir.interfaces.CallOpInterface.VTable {
    return .{
        .getCalleeSymbol = struct {
            fn callee(_: *const anyopaque) ?[]const u8 {
                return symbol;
            }
        }.callee,
        .getCalleeValue = struct {
            fn value(_: *const anyopaque) ?*ir.Value {
                return null;
            }
        }.value,
        .getArgumentValues = struct {
            fn values(_: *const anyopaque) []const *ir.Value {
                return &.{};
            }
        }.values,
        .getArgumentKeywords = struct {
            fn keywords(_: *const anyopaque) []const []const u8 {
                return &.{};
            }
        }.keywords,
    };
}

fn writesUnlessPureEffects(subject: facts.EffectSubject, collector: *facts.Collector) void {
    collector.complete = true;
    collector.append(nested_latent);
    if (subject.attr("pure") == null) {
        collector.append(.{ .event = .{
            .kind = .write,
            .resource = .{ .subject = .{ .global = "log" } },
        } });
    }
}

fn unmarksWatchedEffects(_: facts.EffectSubject, collector: *facts.Collector) void {
    collector.complete = true;
    const watched = forbidden_watched orelse return;
    _ = watched.removeAttr("pure");
}

const MarkerInterface = struct {
    pub const id = ir.interfaces.interfaceId("test.effects.marker");
    pub const VTable = struct {};
    const vtable = VTable{};
};

fn markedPolicyFailsEffects(subject: facts.EffectSubject, collector: *facts.Collector) void {
    collector.complete = true;
    const policy = subject.attr("policy") orelse return;
    if (policy.getInterface(MarkerInterface) != null) {
        collector.append(.{ .event = .{ .kind = .failure } });
    }
}

fn revisionChanged(op: *ir.Operation, before: *[]usize) !bool {
    const after = try ir.revision.record(std.testing.allocator, op, .{});
    const earlier = before.*;
    defer std.testing.allocator.free(earlier);
    before.* = after;
    return !std.mem.eql(usize, earlier, after);
}

fn declaresFailure(op: *ir.Operation, name: []const u8) !bool {
    var declaration = try facts.inspect(std.testing.allocator, op);
    defer declaration.deinit(std.testing.allocator);
    for (declaration.facts.records) |fact| switch (fact) {
        .event => |event| if (event.failure_name) |declared| {
            if (std.mem.eql(u8, declared, name)) return true;
        },
        else => {},
    };
    return false;
}

fn nonzeroBytesEffects(subject: facts.EffectSubject, collector: *facts.Collector) void {
    collector.complete = true;
    const bytes = subject.operandLiteralBytes(0) orelse &[_]u8{0};
    if (bytes.len == 0 or bytes[0] == 0) collector.append(.{ .event = .{ .kind = .failure } });
}

var forbidden_scratch: [1]u8 = undefined;

fn scratchLabelEffects(subject: facts.EffectSubject, collector: *facts.Collector) void {
    collector.complete = true;
    forbidden_scratch[0] = if (subject.attr("second") == null) 'a' else 'b';
    collector.append(.{ .event = .{
        .kind = .write,
        .resource = .{ .subject = .{ .global = &forbidden_scratch } },
    } });
}

var host_local_write = false;
fn hostLocalEffects(_: facts.EffectSubject, collector: *facts.Collector) void {
    if (host_local_write) collector.append(.{ .event = .{
        .kind = .write,
        .resource = .{ .subject = .{ .global = "call_state" } },
    } });
}

var host_argument_order: [2]*ir.Value = undefined;
const reordered_host_call = reorderedHostCall();
fn reorderedHostCall() ir.interfaces.CallOpInterface.VTable {
    var table = callee_call_vtable;
    table.getArgumentValues = struct {
        fn arguments(_: *const anyopaque) []const *ir.Value {
            return &host_argument_order;
        }
    }.arguments;
    return table;
}
