const std = @import("std");
const alloc_arena = @import("alloc_arena");
const pluck = @import("../root.zig");
const Allocator = std.mem.Allocator;

const pexpr = pluck.pexpr;
const PExpr = pexpr.PExpr;
const context_owner = @import("context.zig");
const ToplevelContext = context_owner.ToplevelContext;
const top_types = @import("types.zig");
const ToplevelError = top_types.ToplevelError;
const result_owner = @import("result.zig");
const QueryResult = result_owner.QueryResult;
const source_owner = @import("source.zig");

pub const PreparedQuery = struct {
    allocator: Allocator,
    arena: *alloc_arena.Arena,
    expr: *PExpr,

    pub fn deinit(self: *PreparedQuery) void {
        self.arena.deinit();
        self.allocator.destroy(self.arena);
    }
};

pub fn prepareQuery(self: *ToplevelContext, allocator: Allocator, source: []const u8) ToplevelError!PreparedQuery {
    self.last_error_span = null;
    const arena = allocator.create(alloc_arena.Arena) catch return ToplevelError.OutOfMemory;
    arena.* = alloc_arena.Arena.init(allocator);
    errdefer {
        arena.deinit();
        allocator.destroy(arena);
    }

    const expr = pexpr.parseExpr(arena.allocator(), source, &self.types, &self.definitions) catch |err| {
        self.last_error_span = source_owner.spanFromOffsets(source, 0, source.len);
        return switch (err) {
            error.OutOfMemory => ToplevelError.OutOfMemory,
            else => ToplevelError.ParseError,
        };
    };
    return .{
        .allocator = allocator,
        .arena = arena,
        .expr = expr,
    };
}

pub fn runPreparedQuery(self: *ToplevelContext, prepared: *const PreparedQuery) ToplevelError!QueryResult {
    return self.runQueryExpr(prepared.expr);
}
