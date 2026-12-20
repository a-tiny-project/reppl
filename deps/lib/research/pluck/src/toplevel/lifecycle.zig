const std = @import("std");
const alloc_arena = @import("alloc_arena");
const pluck = @import("../root.zig");
const log = pluck.logger;
const Allocator = std.mem.Allocator;

const pexpr = pluck.pexpr;
const Definitions = pexpr.Definitions;
const TypeRegistry = pexpr.TypeRegistry;

const lpsmc_module = pluck.lpsmc;

const bdd = pluck.bdd;
const Manager = bdd.Manager;

const context_owner = @import("context.zig");
const ToplevelContext = context_owner.ToplevelContext;
const top_types = @import("types.zig");
const ToplevelError = top_types.ToplevelError;
const config_owner = @import("config.zig");
const ToplevelConfig = config_owner.ToplevelConfig;
const ToplevelConfigPatch = config_owner.ToplevelConfigPatch;
const ConfigError = config_owner.ConfigError;
const shared_owner = @import("shared.zig");
const source_owner = @import("source.zig");

const stdlib_source = @embedFile("../stdlib.pluck");

pub fn init(allocator: Allocator) !ToplevelContext {
    const arena_ptr = try allocator.create(alloc_arena.Arena);
    errdefer allocator.destroy(arena_ptr);
    arena_ptr.* = alloc_arena.Arena.init(allocator);
    errdefer arena_ptr.deinit();

    const query_arena_ptr = try allocator.create(alloc_arena.Arena);
    errdefer allocator.destroy(query_arena_ptr);
    query_arena_ptr.* = alloc_arena.Arena.init(allocator);
    errdefer query_arena_ptr.deinit();

    const arena_alloc = arena_ptr.allocator();

    const types = try TypeRegistry.initWithDefaults(arena_alloc);

    const definitions = Definitions.init(arena_alloc);

    const manager = try allocator.create(Manager);
    errdefer allocator.destroy(manager);
    manager.* = try Manager.init(arena_alloc);
    errdefer manager.deinit();

    var self = ToplevelContext{
        .allocator = allocator,
        .owns_shared = true,
        .owns_arena = true,
        .arena = arena_ptr,
        .query_arena = query_arena_ptr,
        .types = types,
        .definitions = definitions,
        .manager = manager,
        .config = .{},
    };

    try loadStdlib(&self);

    return self;
}

pub fn initWorker(self: *const ToplevelContext, allocator: Allocator) !ToplevelContext {
    const arena_ptr = try allocator.create(alloc_arena.Arena);
    errdefer allocator.destroy(arena_ptr);
    arena_ptr.* = alloc_arena.Arena.init(allocator);
    errdefer arena_ptr.deinit();

    const query_arena_ptr = try allocator.create(alloc_arena.Arena);
    errdefer allocator.destroy(query_arena_ptr);
    query_arena_ptr.* = alloc_arena.Arena.init(allocator);
    errdefer query_arena_ptr.deinit();

    const manager = try allocator.create(Manager);
    errdefer allocator.destroy(manager);
    manager.* = try Manager.init(arena_ptr.allocator());
    errdefer manager.deinit();

    const arena_alloc = arena_ptr.allocator();

    var cloned_defs = try shared_owner.cloneDefinitionsShallow(arena_alloc, &self.definitions);
    errdefer cloned_defs.defs.deinit();

    var cloned_types = try shared_owner.cloneTypesShallow(arena_alloc, &self.types);
    errdefer {
        cloned_types.type_of_constructor.deinit();
        cloned_types.constructors_of_type.deinit();
        cloned_types.args_of_constructor.deinit();
    }

    var worker = self.*;
    worker.allocator = allocator;
    worker.owns_shared = false;
    worker.owns_arena = true;
    worker.arena = arena_ptr;
    worker.query_arena = query_arena_ptr;
    worker.manager = manager;
    worker.definitions = cloned_defs;
    worker.types = cloned_types;
    worker.incremental_lpsmc = null;
    worker.last_query_constructor_typo = null;
    worker.current_source = null;
    worker.loading_stdlib = false;
    return worker;
}

pub fn loadStdlib(self: *ToplevelContext) error{ OutOfMemory, StdlibLoadFailed }!void {
    self.loading_stdlib = true;
    defer self.loading_stdlib = false;

    source_owner.processSourceSexprNoWriter(self, stdlib_source) catch |err| {
        if (@import("builtin").mode == .debug) {
            log.err("stdlib load failed: {}", .{err});
        }
        return switch (err) {
            ToplevelError.OutOfMemory => error.OutOfMemory,
            else => error.StdlibLoadFailed,
        };
    };
}

pub fn deinit(self: *ToplevelContext) void {
    if (!self.owns_shared) {
        self.definitions.defs.deinit();
        self.types.type_of_constructor.deinit();
        self.types.constructors_of_type.deinit();
        self.types.args_of_constructor.deinit();
    }

    if (self.incremental_lpsmc) |lpsmc| {
        lpsmc_module.deinit(lpsmc);
        self.allocator.destroy(lpsmc);
    }

    self.manager.deinit();
    self.allocator.destroy(self.manager);
    if (self.owns_arena) {
        self.arena.deinit();
        self.allocator.destroy(self.arena);
    }
    self.query_arena.deinit();
    self.allocator.destroy(self.query_arena);
}

pub fn setConfig(self: *ToplevelContext, config: ToplevelConfig) void {
    self.config = config;
}

pub fn patchConfig(self: *ToplevelContext, patch: ToplevelConfigPatch) ConfigError!void {
    try config_owner.applyPatch(&self.config, patch);
}

const query_context = pluck.query_context;
pub const SharedContext = query_context.SharedContext;
pub const QueryContext = query_context.QueryContext;
pub const RunContext = query_context.RunContext;
pub const QueryConfig = query_context.QueryConfig;
pub const SessionConfig = query_context.SessionConfig;

pub fn asSharedContext(self: *const ToplevelContext) SharedContext {
    return SharedContext{
        .allocator = self.allocator,
        .arena = self.arena,
        .types = &self.types,
        .definitions = &self.definitions,
        .config = SessionConfig{
            .max_depth = self.config.max_depth,
            .ite_limit = self.config.ite_limit,
            .time_limit = self.config.time_limit,
            .sample_after_max_depth = self.config.sample_after_max_depth,
            .use_strict_order = self.config.use_strict_order,
            .use_reverse_order = self.config.use_reverse_order,
            .definition_order_mode = self.config.definition_order_mode,
            .parallel_wmc = self.config.parallel_wmc,
            .verbose = self.config.verbose,
            .rng_seed = self.config.rng_seed,
            .lpsmc_rng_seed = self.config.lpsmc_rng_seed,
        },
    };
}

pub fn createQueryContext(self: *const ToplevelContext, query_config: QueryConfig) !QueryContext {
    return try query_context.initQueryContext(asSharedContext(self), query_config);
}

pub fn reset(self: *ToplevelContext) error{ OutOfMemory, StdlibLoadFailed, MacroAlreadyExists }!void {
    if (self.incremental_lpsmc) |lpsmc| {
        lpsmc_module.clearCaches(lpsmc);
    }

    _ = self.arena.reset(.retain_capacity);
    const alloc = self.arena.allocator();

    self.types = try TypeRegistry.initWithDefaults(alloc);
    self.definitions = Definitions.init(alloc);

    self.manager.* = try Manager.init(alloc);

    self.current_source = null;
    self.last_query_constructor_typo = null;

    try loadStdlib(self);
}

pub fn resetManagerForQuery(self: *ToplevelContext) !void {
    const manager_alloc = self.manager.allocator;
    self.manager.deinit();
    self.manager.* = try Manager.init(manager_alloc);
}
