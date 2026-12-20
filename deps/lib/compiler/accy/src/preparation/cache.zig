const std = @import("std");
const choir = @import("choir");
const semantic = @import("accy_choir").semantic;
const publication = @import("publication.zig");
const product = @import("product.zig");
const incremental = choir.product.incremental;
const Prepared = product.BackendPreparedModule;

pub const BackendPreparationCacheUpdate = struct {
    prepared: *Prepared,
    reused: bool,
    request_changed: bool,
    refresh: incremental.ProductRefreshReport,

    pub fn deinit(self: *BackendPreparationCacheUpdate, allocator: std.mem.Allocator) void {
        self.prepared.deinit();
        self.refresh.deinit(allocator);
        self.* = undefined;
    }
};

pub const BackendPreparationCache = struct {
    allocator: std.mem.Allocator,
    graph: incremental.ProductGraph = .{},
    prepared: ?*Prepared = null,
    source: ?*publication.SemanticSource = null,

    pub fn init(allocator: std.mem.Allocator) BackendPreparationCache {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *BackendPreparationCache) void {
        if (self.prepared) |prepared| prepared.deinit();
        if (self.source) |source| source.deinit();
        self.graph.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn fork(self: *const BackendPreparationCache) !BackendPreparationCache {
        var result = BackendPreparationCache.init(self.allocator);
        errdefer result.deinit();
        if (self.prepared) |prepared| result.prepared = try prepared.retain(self.allocator);
        if (self.source) |source| result.source = try source.retain(self.allocator);
        result.graph = try incremental.ProductGraph.initFromGraphs(
            self.allocator,
            &.{self.graph},
            &.{},
        );
        return result;
    }

    pub fn currentPrepared(self: *const BackendPreparationCache) ?*const Prepared {
        return self.prepared;
    }

    pub fn refreshFromSemanticModule(
        self: *BackendPreparationCache,
        module: *semantic.SemanticModule,
        request: publication.PreparationRequest,
        report: *publication.PreparationReport,
        comptime configuration: choir.product.operation.Configuration,
    ) !BackendPreparationCacheUpdate {
        defer module.deinit();
        var current = request;
        current.candidate = self.prepared;
        const prepared = try publication.prepare(
            self.allocator,
            .{ .draft = module },
            current,
            report,
            configuration,
        );
        errdefer prepared.deinit();
        return self.replace(prepared, report);
    }

    pub fn refreshFromSemanticRevision(
        self: *BackendPreparationCache,
        semantic_revision: *const choir.product.revision.Revision,
        request: publication.PreparationRequest,
        report: *publication.PreparationReport,
        comptime configuration: choir.product.operation.Configuration,
    ) !BackendPreparationCacheUpdate {
        const source = self.source orelse return error.MissingPreparedProduct;
        if (!source.record().eql(semantic_revision)) return error.SemanticModuleRequired;
        var current = request;
        current.candidate = self.prepared;
        const prepared = try publication.prepare(
            self.allocator,
            .{ .retained = source },
            current,
            report,
            configuration,
        );
        errdefer prepared.deinit();
        return self.replace(prepared, report);
    }

    fn replace(
        self: *BackendPreparationCache,
        prepared: *Prepared,
        report: *const publication.PreparationReport,
    ) !BackendPreparationCacheUpdate {
        std.debug.assert(report.completed == 7);
        std.debug.assert(report.failure == null);
        std.debug.assert(report.source != null);
        var graph = try prepared.productGraph(self.allocator);
        errdefer graph.deinit(self.allocator);
        var live: [7]incremental.ProductRef = undefined;
        var count: usize = 0;
        for (report.stages[0..report.completed]) |*stage| {
            if (stage.* != .cold) continue;
            live[count] = stage.record().address();
            count += 1;
        }
        var refresh = try graph.collectRefreshReportWithMaterialization(
            self.allocator,
            self.graph,
            live[0..count],
            .live,
        );
        errdefer refresh.deinit(self.allocator);
        const retained = try prepared.retain(self.allocator);
        errdefer retained.deinit();
        const source = try report.source.?.retain(self.allocator);
        const changed = if (self.prepared) |previous|
            !previous.stage(.target).eql(prepared.stage(.target))
        else
            true;
        if (self.prepared) |previous| previous.deinit();
        if (self.source) |previous| previous.deinit();
        self.graph.deinit(self.allocator);
        self.prepared = prepared;
        self.source = source;
        self.graph = graph;
        var reused = true;
        for (report.stages[1..report.completed]) |stage| {
            if (stage == .cold) reused = false;
        }
        return .{
            .prepared = retained,
            .reused = reused,
            .request_changed = changed,
            .refresh = refresh,
        };
    }
};
