const std = @import("std");
const choir = @import("choir");
const data = @import("data/root.zig");
const dialect = @import("dialect.zig");
const signature = @import("signature.zig");
const conversion = @import("conversion.zig");
const engine = @import("engine.zig");
const runtime = @import("runtime.zig");
const execution_identity = @import("execution_identity.zig");

pub const Stage = enum { context, decode, signature, boundary, convert, cleanup, codegen, layout };

pub const Refusal = struct {
    stage: Stage,
    err: anyerror,
    operation: ?choir.passes.CauseName = null,
    workspace: ?conversion.Workspace.Refusal = null,
};

pub const Field = struct { path: []const u32, name: []const u8 };

pub const Fields = struct {
    result: []const u8,
    entries: []const Field,

    fn deinit(self: Fields, allocator: std.mem.Allocator) void {
        allocator.free(self.result);
        for (self.entries) |field| {
            allocator.free(field.path);
            allocator.free(field.name);
        }
        allocator.free(self.entries);
    }
};

pub const Layout = struct {
    abi: u32 = 1,
    entry: []const u8 = conversion.entry_symbol,
    argument: []const u8,
    answer: []const u8,
    argument_words: u64,
    answer_words: u64,
    exhaustion: bool = false,
    workspace_bytes: u64,
    status_word: ?usize,
    data_words: ?u64 = null,
    data_input_words: ?u64 = null,
    data_arena_word: ?u64 = null,
    data_input_word: ?u64 = null,
    atoms: []const []const u8,
    fields: ?Fields = null,
    execution: execution_identity.Observation,
    module_sha256: execution_identity.Digest,

    pub fn deinit(self: Layout, allocator: std.mem.Allocator) void {
        allocator.free(self.argument);
        allocator.free(self.answer);
        for (self.atoms) |name| allocator.free(name);
        allocator.free(self.atoms);
        if (self.fields) |fields| fields.deinit(allocator);
    }
};

pub const default_workspace_budget: usize = 16 * 1024 * 1024;
pub const max_workspace_budget: usize = std.math.maxInt(u32);

pub fn emit(allocator: std.mem.Allocator, bytes: []const u8, writer: *std.Io.Writer) !Layout {
    return emitWithBudget(allocator, bytes, default_workspace_budget, writer);
}

pub fn emitWithBudget(allocator: std.mem.Allocator, bytes: []const u8, budget: usize, writer: *std.Io.Writer) !Layout {
    var refusal: ?Refusal = null;
    return emitReportingWithBudget(allocator, bytes, budget, writer, &refusal);
}

pub fn emitReporting(allocator: std.mem.Allocator, bytes: []const u8, writer: *std.Io.Writer, refusal: *?Refusal) !Layout {
    return emitReportingWithBudget(allocator, bytes, default_workspace_budget, writer, refusal);
}

pub fn emitReportingWithBudget(allocator: std.mem.Allocator, bytes: []const u8, budget: usize, writer: *std.Io.Writer, refusal: *?Refusal) !Layout {
    refusal.* = null;
    var report: Refusal = .{ .stage = .context, .err = error.Unexpected };
    return emitInto(allocator, bytes, budget, writer, &report) catch |err| {
        report.err = err;
        refusal.* = report;
        return err;
    };
}

fn emitInto(allocator: std.mem.Allocator, bytes: []const u8, budget: usize, writer: *std.Io.Writer, report: *Refusal) !Layout {
    var workspace = conversion.Workspace{ .budget = @min(budget, max_workspace_budget) };
    var context = try choir.ir.Context.initPooled(allocator, runtime.context_schemas, runtime.context_pool_bytes);
    defer context.deinit(allocator);
    context.arithmetic_policy.library = .correctly_rounded;
    try choir.dialects.registerAllDialects(&context);
    try choir.ir.dialects.loadDialectSpec(&context, dialect.ChurchDialect.spec);
    report.stage = .decode;
    var decoded = try choir.bytecode.decodeModule(allocator, &context, bytes);
    defer decoded.deinit();
    report.stage = .signature;
    const shape = try signature.of(allocator, decoded.module);
    defer shape.deinit(allocator);
    report.stage = .boundary;
    if (shape.value.holdsData()) return error.DataValuesUnsupported;
    report.stage = .convert;
    const options: conversion.Options = .{ .compact_arena = true };
    const core = conversion.convertWith(&context, decoded.module, &workspace, options) catch |err| {
        report.workspace = workspace.refused;
        return err;
    };
    defer core.erase();
    report.stage = .cleanup;
    try engine.clean(allocator, core);
    report.stage = .codegen;
    var backend = try choir.backends.wasm.Backend.init(allocator, &context);
    defer backend.deinit();
    backend.importMath();
    var encoded = std.Io.Writer.Allocating.init(allocator);
    defer encoded.deinit();
    backend.emit(core, .{ .entry = conversion.entry_symbol }, &encoded.writer) catch |err| {
        report.operation = if (backend.refused) |op| .of(op.name.name) else null;
        return err;
    };
    writer.writeAll(encoded.written()) catch return error.CodeGenFailed;
    var module_sha256: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(encoded.written(), &module_sha256, .{});
    var source_sha256: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &source_sha256, .{});
    report.stage = .layout;
    const argument = try allocator.dupe(u8, shape.argument_key);
    errdefer allocator.free(argument);
    const names = shape.atoms.slice();
    const atoms = try allocator.alloc([]const u8, names.len);
    var copied: usize = 0;
    errdefer {
        for (atoms[0..copied]) |name| allocator.free(name);
        allocator.free(atoms);
    }
    for (names, atoms) |name, *copy| {
        copy.* = try allocator.dupe(u8, name);
        copied += 1;
    }
    const answer = if (shape.looped)
        try signature.spell(allocator, .sum, &.{ @tagName(signature.KeyLeaf.unit), shape.value_key })
    else
        try allocator.dupe(u8, shape.value_key);
    errdefer allocator.free(answer);
    const fields = try fieldsOf(allocator, try signature.programOf(decoded.module), shape.value_key);
    return .{
        .argument = argument,
        .answer = answer,
        .argument_words = shape.arguments.lanes,
        .answer_words = shape.answer_lanes,
        .exhaustion = shape.looped,
        .workspace_bytes = workspace.need,
        .status_word = workspace.status,
        .data_words = if (workspace.data_arena) |place| place.lanes - 1 else null,
        .data_input_words = if (workspace.data_arena) |place| place.input_words else null,
        .data_arena_word = if (workspace.data_arena) |place| place.word else null,
        .data_input_word = if (workspace.data_input) |index| @as(u64, index) else null,
        .atoms = atoms,
        .fields = fields,
        .execution = .{
            .route = .scalar,
            .backend = "webassembly",
            .architecture = "wasm32",
            .draw_protocol = .source_reached_xoshiro,
            .source_sha256 = execution_identity.Digest.of(source_sha256),
            .scalar = execution_identity.Scalar.capture(options, context.arithmetic_policy),
        },
        .module_sha256 = execution_identity.Digest.of(module_sha256),
    };
}

pub const PlacedData = struct {
    arguments: []u64,
    nodes: []u64,
    top: u64,

    pub fn deinit(self: PlacedData, allocator: std.mem.Allocator) void {
        allocator.free(self.arguments);
        allocator.free(self.nodes);
    }
};

pub fn placeDataInput(
    allocator: std.mem.Allocator,
    argument_key: []const u8,
    arena_words: u64,
    input_words: ?u64,
    arguments: []const u64,
    segment: []const u64,
) !PlacedData {
    const mode = (conversion.Options{ .compact_arena = true }).weights;
    var table: data.closure.Closure = .{};
    const table_bytes = try data.closure.workspaceBytes(argument_key);
    const table_mem = try allocator.alloc(u64, table_bytes / @sizeOf(u64));
    defer allocator.free(table_mem);
    try table.init(argument_key, mode, false, std.mem.sliceAsBytes(table_mem));
    if (!table.outer.layout.admits(arguments)) return error.ArgumentTypeMismatch;
    if (segment.len == 0) return error.DataImageMalformed;
    const used = segment[0];
    if (used != segment.len - 1) return error.DataImageMalformed;
    if (input_words) |bound| if (used > bound) return error.DataInputBoundExceeded;
    const scratch_words = try data.ingress.Scratch.words(segment.len, arguments.len);
    const scratch_mem = try allocator.alloc(u64, @intCast(scratch_words));
    defer allocator.free(scratch_mem);
    const ingress = data.ingress.Scratch.placeIn(scratch_mem, segment.len, arguments.len);
    const room = @min(arena_words, used *| 2);
    const region = try allocator.alloc(u64, @intCast(room + 1));
    defer allocator.free(region);
    const top = try data.ingress.place(&table, arguments, segment, input_words, region, ingress.marks);
    const rebased = try allocator.dupe(u64, arguments);
    errdefer allocator.free(rebased);
    data.ingress.rebase(&table, rebased, ingress.marks.held_at);
    const nodes = try allocator.dupe(u64, region[1..][0..@intCast(top)]);
    return .{ .arguments = rebased, .nodes = nodes, .top = top };
}

fn fieldsOf(allocator: std.mem.Allocator, program: *choir.ir.Operation, result: []const u8) !?Fields {
    const attribute = program.getAttr("result_fields") orelse return null;
    const array = attribute.cast(choir.ir.Attribute.ArrayAttr) orelse return error.MalformedResultFields;
    const entries = try allocator.alloc(Field, array.values.len);
    var copied: usize = 0;
    errdefer {
        for (entries[0..copied]) |field| {
            allocator.free(field.path);
            allocator.free(field.name);
        }
        allocator.free(entries);
    }
    for (array.values, entries) |item, *entry| {
        const pair = item.cast(choir.ir.Attribute.ArrayAttr) orelse return error.MalformedResultFields;
        if (pair.values.len != 2) return error.MalformedResultFields;
        const path = pair.values[0].cast(choir.ir.Attribute.ArrayAttr) orelse return error.MalformedResultFields;
        const name = pair.values[1].cast(choir.ir.Attribute.StringAttr) orelse return error.MalformedResultFields;
        if (name.getValue().len == 0 or name.getValue().len > 256) return error.MalformedResultFields;
        const steps = try allocator.alloc(u32, path.values.len);
        errdefer allocator.free(steps);
        for (path.values, steps) |part, *step| {
            const integer = part.cast(choir.ir.Attribute.IntegerAttr) orelse return error.MalformedResultFields;
            if (integer.getValue() < 0 or integer.getValue() > 1) return error.MalformedResultFields;
            step.* = @intCast(integer.getValue());
        }
        entry.* = .{ .path = steps, .name = try allocator.dupe(u8, name.getValue()) };
        copied += 1;
    }
    return .{ .result = try allocator.dupe(u8, result), .entries = entries };
}

const counted = "data(0,sorts(sort(ctor(unit,children()),ctor(nat,children(0)))))";
const counted_layer = "sum(unit,product(nat," ++ counted ++ "))";

const Empty = struct {
    pub fn fill(_: Empty, w: @import("fixtures.zig").Writer, _: ?*choir.ir.Value) !*choir.ir.Value {
        return w.natural(0);
    }
};

const Counted = struct {
    pub fn fill(_: Counted, w: @import("fixtures.zig").Writer, pair: ?*choir.ir.Value) !*choir.ir.Value {
        const c = dialect.ChurchDialect;
        const rest = try w.leaf(c.SecondOp, &.{pair.?}, "nat");
        return w.leaf(c.NatAddOp, &.{ rest, try w.natural(1) }, "nat");
    }
};

const CountLayer = struct {
    pub fn fill(_: CountLayer, w: @import("fixtures.zig").Writer, layer: ?*choir.ir.Value) !*choir.ir.Value {
        const sides = [_]?[]const u8{ "unit", "product(nat,nat)" };
        return w.nested(dialect.ChurchDialect.ValueCaseOp, &.{layer.?}, "nat", &sides, .{ Empty{}, Counted{} });
    }
};

const CountFold = struct {
    data_answer: bool,

    pub fn fill(self: CountFold, w: @import("fixtures.zig").Writer, _: ?*choir.ir.Value) !*choir.ir.Value {
        const c = dialect.ChurchDialect;
        const unit = try w.leaf(c.UnitOp, &.{}, "unit");
        var values = try w.leaf(c.DataRollOp, &.{try w.leaf(c.InlOp, &.{unit}, counted_layer)}, counted);
        for (0..3) |_| {
            const pair = try w.leaf(c.PairOp, &.{ try w.natural(0), values }, "product(nat," ++ counted ++ ")");
            values = try w.leaf(c.DataRollOp, &.{try w.leaf(c.InrOp, &.{pair}, counted_layer)}, counted);
        }
        if (self.data_answer) return values;
        const sides = [_]?[]const u8{"sum(unit,product(nat,nat))"};
        const algebra = try w.nested(c.LamOp, &.{}, "arrow(sum(unit,product(nat,nat)),nat)", &sides, .{CountLayer{}});
        return w.leaf(c.DataFoldOp, &.{ algebra, values }, "nat");
    }
};

fn emitFold(data_answer: bool) !Layout {
    var refusal: ?Refusal = null;
    return emitFoldReporting(data_answer, 16, &refusal);
}

fn emitFoldReporting(data_answer: bool, policy: ?i64, refusal: *?Refusal) !Layout {
    const allocator = std.testing.allocator;
    var context = try choir.ir.Context.init(allocator, choir.ir.Context.Limits.testing);
    defer context.deinit(allocator);
    try choir.dialects.registerAllDialects(&context);
    try dialect.register(&context);
    const answer = if (data_answer) counted else "nat";
    const module = try @import("fixtures.zig").buildProgram(&context, "unit", answer, CountFold{ .data_answer = data_answer });
    defer module.erase();
    const program = try signature.programOf(module);
    if (policy) |words| try program.setAttr("data_arena_words", try context.getI64Attr(words));
    const bytes = try choir.bytecode.encodeModule(allocator, module);
    defer allocator.free(bytes);
    var encoded = std.Io.Writer.Allocating.init(allocator);
    defer encoded.deinit();
    return emitReporting(allocator, bytes, &encoded.writer, refusal);
}

fn emitLoopReporting(policy: ?i64, refusal: *?Refusal) !Layout {
    const allocator = std.testing.allocator;
    var context = try choir.ir.Context.init(allocator, choir.ir.Context.Limits.testing);
    defer context.deinit(allocator);
    try choir.dialects.registerAllDialects(&context);
    try dialect.register(&context);
    const module = try @import("fixtures.zig").buildProgram(&context, "unit", "nat", CountLoop{});
    defer module.erase();
    const program = try signature.programOf(module);
    if (policy) |words| try program.setAttr("data_arena_words", try context.getI64Attr(words));
    const bytes = try choir.bytecode.encodeModule(allocator, module);
    defer allocator.free(bytes);
    var encoded = std.Io.Writer.Allocating.init(allocator);
    defer encoded.deinit();
    return emitReporting(allocator, bytes, &encoded.writer, refusal);
}

const CountLoopStep = struct {
    pub fn fill(_: CountLoopStep, w: @import("fixtures.zig").Writer, list: ?*choir.ir.Value) !*choir.ir.Value {
        const c = dialect.ChurchDialect;
        const next_pair = try w.leaf(c.PairOp, &.{ try w.natural(0), list.? }, "product(nat," ++ counted ++ ")");
        const grown = try w.leaf(c.DataRollOp, &.{try w.leaf(c.InrOp, &.{next_pair}, counted_layer)}, counted);
        const outcome = try w.leaf(c.InlOp, &.{grown}, "sum(" ++ counted ++ ",nat)");
        return w.leaf(c.RetOp, &.{outcome}, "sum(" ++ counted ++ ",nat)");
    }
};

const CountLoop = struct {
    pub fn fill(_: CountLoop, w: @import("fixtures.zig").Writer, _: ?*choir.ir.Value) !*choir.ir.Value {
        const c = dialect.ChurchDialect;
        const unit = try w.leaf(c.UnitOp, &.{}, "unit");
        const initial = try w.leaf(c.DataRollOp, &.{try w.leaf(c.InlOp, &.{unit}, counted_layer)}, counted);
        const states = [_]?[]const u8{counted};
        const loop = try w.nestedOperation(c.StateLoopOp, &.{initial}, "nat", &states, .{CountLoopStep{}});
        try c.StateLoopOp.leaf.setI64Attr(loop, "bound", 4);
        return loop.op.getResult(0).?;
    }
};

const InputFold = struct {
    pub fn fill(_: InputFold, w: @import("fixtures.zig").Writer, list: ?*choir.ir.Value) !*choir.ir.Value {
        const c = dialect.ChurchDialect;
        const sides = [_]?[]const u8{"sum(unit,product(nat,nat))"};
        const algebra = try w.nested(c.LamOp, &.{}, "arrow(sum(unit,product(nat,nat)),nat)", &sides, .{CountLayer{}});
        return w.leaf(c.DataFoldOp, &.{ algebra, list.? }, "nat");
    }
};
