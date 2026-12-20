const std = @import("std");
const builtin = @import("builtin");
const ir = @import("core");
const product = @import("product");
const dialects = @import("dialects");
const composition = @import("../root.zig");
const api = @import("root.zig");
const linkage = composition.module.linkage;
const construct = @import("construct.zig");
const preservation = @import("preservation.zig");

pub const Options = struct {
    bytes: usize = 64 << 20,
    work: usize = 1 << 30,
    context: ir.Context.Limits = ir.Context.Limits.testing,
    register: *const fn (*ir.Context) anyerror!void,
    store: *product.revision.Store,
    compiler_manifest: []const u8,
    compilation_inputs: []const u8,
    record_bounds: product.revision.record.ClosureBounds = .{
        .bytes = 64 << 20,
        .records = 65536,
        .depth = 8,
    },
    witness_bytes: usize = 64 << 20,
    witness_work: usize = 1 << 30,
    mutation: if (builtin.is_test) ?*const fn (Mutation) anyerror!void else void = if (builtin.is_test) null else {},
};
pub const Mutation = struct {
    phase: enum { products, descriptors },
    hosts: []const *ir.Operation,
    arrays: []const *ir.Operation,
    operations: []Correspondence,
    module: *composition.PartitionedModule,
    linkage: ?*linkage.Linkage,
};
pub const Correspondence = struct {
    source: u32,
    partition: composition.PartitionId,
    operation: *const ir.Operation,
};
pub const GeneratedCall = struct {
    partition: u32,
    function: u32,
    operation: *const ir.Operation,
};
pub const Certificate = struct {
    operations: []const Correspondence,
    generated_calls: []const GeneratedCall,
    boundaries: []const api.ValueKey,
    functions: []const api.calls.Function,
    edges: []const api.calls.Edge,
};
pub const Product = struct {
    partition: composition.PartitionId,
    module: *const ir.Operation,
    key: product.ProductKey,
    plan: composition.FragmentPlan,
};

pub const Capacity = struct {
    functions: usize,
    partitions: usize,
    cuts: usize,
    values: usize,
    returns: usize,
    symbols: usize,
    descriptor_bytes: usize,
    context_bytes: usize,
    reserved_bytes: usize,
    census_work: usize,

    pub fn derive(analysis: *const api.Analysis, options: Options) !Capacity {
        const source = analysis.capacity();
        var functions: usize = 0;
        var externals: usize = 0;
        var returns: usize = 0;
        var symbols: usize = 0;
        var symbol_bytes: usize = 0;
        var census_work = ir.revision.Work{ .limit = options.work };
        for (0..source.operations) |i| {
            const op = analysis.sourceOperation(@intCast(i));
            if (op.interface(ir.interfaces.FunctionOpInterface)) |function| {
                if (function.call(.hasBody, .{})) {
                    functions += 1;
                } else {
                    externals += 1;
                }
            }
            if (op.interface(ir.interfaces.YieldOpInterface)) |yield| {
                returns = try std.math.add(usize, returns, yield.call(.getYieldOperandCount, .{}));
            }
            var attributes = op.getAttrs();
            while (attributes.next()) |attribute| {
                const found = try countSymbols(attribute.value, &census_work);
                symbols = try std.math.add(usize, symbols, found.count);
                symbol_bytes = try std.math.add(usize, symbol_bytes, found.bytes);
            }
        }
        const partitions = try std.math.add(usize, functions, analysis.partitions().len);
        const values = try std.math.add(usize, source.results, source.arguments);
        var bytes: usize = @sizeOf(State);
        try addBytes(&bytes, Product, partitions);
        try addBytes(&bytes, Correspondence, source.operations);
        try addBytes(&bytes, GeneratedCall, analysis.partitions().len);
        try addBytes(&bytes, api.ValueKey, values);
        try addBytes(&bytes, api.calls.Function, functions);
        try addBytes(&bytes, api.calls.External, externals);
        try addBytes(&bytes, api.calls.Edge, source.operations);
        try addBytes(&bytes, linkage.Function, functions);
        try addBytes(&bytes, api.calls.Reference, symbols);
        try addBytes(&bytes, api.calls.ExternalReference, symbols);
        try addBytes(&bytes, linkage.Symbol, symbols + functions);
        try addBytes(&bytes, u8, symbol_bytes);
        try addBytes(&bytes, linkage.Forward, returns);
        try addBytes(&bytes, linkage.Slot, values);
        try addBytes(&bytes, linkage.Ports, partitions + analysis.partitions().len);
        try addBytes(&bytes, composition.Port, source.operands + source.results + source.arguments + returns);
        try addBytes(&bytes, u32, source.operands + source.results + source.arguments + returns);
        return .{
            .functions = functions,
            .partitions = partitions,
            .cuts = analysis.cuts().len,
            .values = values,
            .returns = returns,
            .symbols = symbols,
            .descriptor_bytes = bytes,
            .context_bytes = (try ir.Context.Capacity.derive(options.context)).storage_bytes,
            .reserved_bytes = try std.math.add(usize, options.bytes, @sizeOf(State)),
            .census_work = census_work.used,
        };
    }
};
pub const symbol_depth: usize = 128;
fn countSymbols(first: ir.Attribute, work: *ir.revision.Work) !struct { count: usize, bytes: usize } {
    const Frame = struct { values: []const ir.Attribute, next: usize };
    var stack: [symbol_depth]Frame = undefined;
    var depth: usize = 0;
    var current = first;
    var count: usize = 0;
    var bytes: usize = 0;
    while (true) {
        try work.charge(1);
        if (current.cast(ir.Attribute.SymbolRefAttr)) |reference| {
            count = try std.math.add(usize, count, 1);
            bytes = try std.math.add(usize, bytes, reference.getRootReference().len);
            for (reference.getNestedReferences()) |name| {
                try work.charge(1);
                bytes = try std.math.add(usize, bytes, name.len);
            }
        } else if (current.cast(ir.Attribute.ArrayAttr)) |array| {
            if (array.values.len > 0) {
                if (depth == stack.len) return error.SymbolDepthLimit;
                stack[depth] = .{ .values = array.values, .next = 1 };
                depth += 1;
                current = array.values[0];
                continue;
            }
        }
        while (depth > 0 and stack[depth - 1].next == stack[depth - 1].values.len) depth -= 1;
        if (depth == 0) break;
        const frame = &stack[depth - 1];
        current = frame.values[frame.next];
        frame.next += 1;
    }
    return .{ .count = count, .bytes = bytes };
}

fn addBytes(bytes: *usize, comptime T: type, count: usize) !void {
    bytes.* = try std.math.add(usize, bytes.*, @alignOf(T) - 1);
    bytes.* = try std.math.add(usize, bytes.*, try std.math.mul(usize, @sizeOf(T), count));
}

const State = construct.State;
const Memory = construct.Memory;

pub const Draft = opaque {
    fn state(self: *const Draft) *State {
        return @ptrCast(@alignCast(@constCast(self)));
    }
    pub fn deinit(self: *Draft) void {
        std.debug.assert(!self.state().checked);
        self.state().deinit();
    }
    pub fn sourceModule(self: *const Draft) *const composition.PartitionedModule {
        return &self.state().module;
    }
    pub fn linkageData(self: *const Draft) *const linkage.Linkage {
        return &self.state().linkage.?;
    }
    pub fn productRows(self: *const Draft) []const Product {
        return self.state().products;
    }
    pub fn certificate(self: *const Draft) *const Certificate {
        return &self.state().certificate;
    }
    pub fn capacity(self: *const Draft) Capacity {
        return self.state().capacity;
    }
    pub fn workUsed(self: *const Draft) usize {
        return self.state().work.used;
    }
    pub fn recheck(self: *const Draft, diagnostic: *?api.Refusal) !void {
        const s = self.state();
        diagnostic.* = null;
        try s.analysis.validate(s.source, s.analysis.configuration(), diagnostic);
        var work = ir.revision.Work{ .limit = s.options.work };
        try s.linkage.?.verify(&s.module);
        const bytes = s.allocator.alloc(u8, s.options.bytes) catch return error.OutOfMemory;
        defer s.allocator.free(bytes);
        var scratch = Memory.init(bytes);
        construct.recheck(s, scratch.allocator(), &work, diagnostic) catch |err| {
            return refusal(err, diagnostic, work, scratch);
        };
    }
};

pub const CheckedProducts = opaque {
    fn state(self: *const CheckedProducts) *State {
        return @ptrCast(@alignCast(@constCast(self)));
    }
    pub fn deinit(self: *CheckedProducts) void {
        const s = self.state();
        s.checked = false;
        s.deinit();
    }
    pub fn sourceModule(self: *const CheckedProducts) *const composition.PartitionedModule {
        return &self.state().module;
    }
    pub fn linkageData(self: *const CheckedProducts) *const linkage.Linkage {
        return &self.state().linkage.?;
    }
    pub fn productRows(self: *const CheckedProducts) []const Product {
        return self.state().products;
    }
    pub fn sourceRecord(self: *const CheckedProducts) *const product.revision.Record {
        return self.state().source_record.?;
    }
    pub fn request(self: *const CheckedProducts) api.Request {
        return self.state().analysis.configuration();
    }
    pub fn revalidate(self: *const CheckedProducts, diagnostic: *?api.Refusal) !void {
        const draft: *const Draft = @ptrCast(self);
        return draft.recheck(diagnostic);
    }
};

pub fn check(draft: *Draft, diagnostic: *?api.Refusal) !*CheckedProducts {
    const s = draft.state();
    std.debug.assert(!s.checked);
    try draft.recheck(diagnostic);
    const bytes = try s.allocator.alloc(u8, s.options.witness_bytes);
    defer s.allocator.free(bytes);
    var scratch = Memory.init(bytes);
    var work = ir.revision.Work{ .limit = s.options.witness_work };
    preservation.witness(s, scratch.allocator(), &work, diagnostic) catch |err| {
        if (err == error.PartitionWorkExhausted) {
            diagnostic.* = .{ .code = .PartitionWorkExhausted, .limit = work.limit, .used = work.used, .requested = work.rejected };
            return error.PartitionRefused;
        }
        if (err == error.OutOfMemory and scratch.tracked.exhausted) {
            const status = scratch.tracked.status();
            diagnostic.* = .{ .code = .WitnessLimit, .limit = scratch.limit, .used = status.used_bytes, .requested = scratch.rejected };
            return error.PartitionRefused;
        }
        return err;
    };
    s.checked = true;
    return @ptrCast(s);
}

fn refusal(err: anyerror, diagnostic: *?api.Refusal, work: ir.revision.Work, storage: Memory) anyerror {
    if (err == error.PartitionWorkExhausted) {
        diagnostic.* = .{ .code = .PartitionWorkExhausted, .limit = work.limit, .used = work.used, .requested = work.rejected };
        return error.PartitionRefused;
    }
    if (err == error.OutOfMemory and storage.tracked.exhausted) {
        const status = storage.tracked.status();
        diagnostic.* = .{ .code = .ProductLimit, .limit = storage.limit, .used = status.used_bytes, .requested = storage.rejected };
        return error.PartitionRefused;
    }
    return err;
}

pub fn products(
    allocator: std.mem.Allocator,
    analysis: *api.Analysis,
    source: *ir.Operation,
    request: api.Request,
    options: Options,
    diagnostic: *?api.Refusal,
) !*Draft {
    diagnostic.* = null;
    try analysis.validate(source, request, diagnostic);
    const capacity = Capacity.derive(analysis, options) catch |err| {
        if (err == error.PartitionWorkExhausted) {
            diagnostic.* = .{ .code = .PartitionWorkExhausted, .limit = options.work, .used = options.work, .requested = 1 };
            return error.PartitionRefused;
        }
        if (err == error.SymbolDepthLimit) {
            diagnostic.* = .{ .code = .SymbolLimit, .reason = "attribute nesting", .limit = symbol_depth, .used = symbol_depth, .requested = 1 };
            return error.PartitionRefused;
        }
        return err;
    };
    const required = try std.math.add(usize, capacity.descriptor_bytes, capacity.context_bytes);
    if (required > options.bytes) {
        diagnostic.* = .{ .code = .ProductLimit, .limit = options.bytes, .requested = required };
        return error.PartitionRefused;
    }
    const s = try allocator.create(State);
    errdefer allocator.destroy(s);
    const buffer = try allocator.alloc(u8, options.bytes);
    errdefer allocator.free(buffer);
    s.* = .{
        .allocator = allocator,
        .buffer = buffer,
        .storage = Memory.init(buffer),
        .options = options,
        .capacity = capacity,
        .analysis = analysis,
        .source = source,
        .context = undefined,
        .module = undefined,
        .work = .{ .limit = options.work, .used = capacity.census_work },
    };
    s.options.compiler_manifest = s.a().dupe(u8, options.compiler_manifest) catch |err| return refusal(err, diagnostic, s.work, s.storage);
    s.options.compilation_inputs = s.a().dupe(u8, options.compilation_inputs) catch |err| return refusal(err, diagnostic, s.work, s.storage);
    s.context = ir.Context.init(s.a(), options.context) catch |err| return refusal(err, diagnostic, s.work, s.storage);
    errdefer {
        s.context.deinit(s.a());
        if (s.decoded) |*decoded| decoded.deinit();
    }
    try options.register(&s.context);
    try ir.dialects.loadDialectSpec(&s.context, dialects.BuiltinDialect.spec);
    try ir.dialects.loadDialectSpec(&s.context, dialects.FuncDialect.spec);
    s.module = try composition.PartitionedModule.init(s.a(), "partitioned");
    errdefer s.module.deinit();
    errdefer if (s.linkage) |*data| data.deinit();
    errdefer {
        for (s.products[0..s.initialized_products]) |*row| {
            row.plan.deinit();
            product.deinitProductKey(s.a(), row.key);
        }
        if (s.source_record) |record| record.release();
    }
    construct.build(s, diagnostic) catch |err| {
        if (err == error.OutOfMemory) if (s.context.exhaustion()) |failure| {
            const usage = s.context.capacityUsage().get(failure.segment);
            diagnostic.* = .{ .code = .ProductLimit, .reason = @tagName(failure.segment), .limit = usage.reserved_bytes, .used = usage.frontier_bytes, .requested = failure.requested_bytes };
            return error.PartitionRefused;
        };
        return refusal(err, diagnostic, s.work, s.storage);
    };
    _ = try analysis.retain();
    return @ptrCast(s);
}
