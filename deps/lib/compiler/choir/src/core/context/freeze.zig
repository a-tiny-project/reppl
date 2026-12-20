const std = @import("std");

pub const Policy = struct {
    frozen: bool,

    pub fn init() Policy {
        return .{ .frozen = false };
    }

    pub fn freeze(self: *Policy) void {
        self.frozen = true;
    }

    pub fn isFrozen(self: *const Policy) bool {
        return self.frozen;
    }
};

pub fn requireMutable(ctx: anytype) @TypeOf(ctx.*).Error!void {
    if (ctx.freeze_policy.isFrozen()) return error.ContextFrozen;
    try requireSingleThreadedMutation(ctx);
}

pub fn requireSingleThreadedMutation(ctx: anytype) @TypeOf(ctx.*).Error!void {
    if (ctx.isMultithreadedExecution()) return error.ContextMutationDuringMultithreadedExecution;
}

pub fn seal(ctx: anytype) void {
    if (isSealed(ctx) and ctx.resource_schemas.isSealed()) return;
    std.debug.assert(!ctx.isMultithreadedExecution());
    std.debug.assert(ctx.dialect_load_transactions.items.len == 0);
    ctx.resource_schemas.seal();
    if (isSealed(ctx)) return;
    const sealed = ctx.dialect_registry.operation_registry.seal();
    var dialects = ctx.dialect_registry.loaded.valueIterator();
    while (dialects.next()) |dialect| {
        for (dialect.*.operation_names, dialect.*.operation_kinds) |name, *kind| {
            kind.* = sealed.resolve(name).id;
            std.debug.assert(kind.* != .invalid);
        }
    }
}

pub fn isSealed(ctx: anytype) bool {
    return ctx.dialect_registry.operation_registry.isSealed();
}

pub fn freeze(ctx: anytype) void {
    if (ctx.freeze_policy.isFrozen()) return;
    std.debug.assert(!ctx.isMultithreadedExecution());
    std.debug.assert(ctx.dialect_load_transactions.items.len == 0);
    seal(ctx);
    ctx.freeze_policy.freeze();
    std.debug.assert(isSealed(ctx));
}

pub fn isFrozen(ctx: anytype) bool {
    return ctx.freeze_policy.isFrozen();
}

const FakeRegistry = struct {
    operation_registry: @import("../interfaces/root.zig").OperationRegistry,
    loaded: std.StringHashMap(*@import("../dialects/root.zig").Dialect),
};

const ResourceSchemas = @import("schema").ResourceSchemas;

const FakeContext = struct {
    resource_schemas: ResourceSchemas,
    freeze_policy: Policy = Policy.init(),
    multithreaded: bool = false,
    dialect_load_transactions: struct { items: []const u8 } = .{ .items = &.{} },
    dialect_registry: FakeRegistry,

    pub const Error = error{
        ContextFrozen,
        ContextMutationDuringMultithreadedExecution,
    };

    fn init(multithreaded: bool) !FakeContext {
        const resource_schemas = try ResourceSchemas.init(std.testing.allocator, .{ .entries = 0, .name_bytes = 0 });
        errdefer resource_schemas.deinit(std.testing.allocator);
        return .{
            .resource_schemas = resource_schemas,
            .multithreaded = multithreaded,
            .dialect_registry = .{
                .operation_registry = try @import("../interfaces/root.zig").OperationRegistry.init(
                    std.testing.allocator,
                ),
                .loaded = std.StringHashMap(*@import("../dialects/root.zig").Dialect).init(
                    std.testing.allocator,
                ),
            },
        };
    }

    fn deinit(self: *FakeContext) void {
        self.resource_schemas.deinit(std.testing.allocator);
        self.dialect_registry.loaded.deinit();
        self.dialect_registry.operation_registry.deinit();
    }

    fn isMultithreadedExecution(self: *const @This()) bool {
        return self.multithreaded;
    }
};
