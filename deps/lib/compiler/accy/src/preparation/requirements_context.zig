const std = @import("std");
const choir = @import("choir");
const ir = choir.ir;
const passes = choir.passes;
const work = passes.pass.work;
const proof = choir.backends.gpu.requirements.numeric_proof;
const snapshot = @import("source_snapshot.zig");

const QueryContext = struct {
    pub fn hash(_: QueryContext, query: proof.Query) u64 {
        return query.hash();
    }
    pub fn eql(_: QueryContext, a: proof.Query, b: proof.Query) bool {
        return proof.Query.eql(a, b);
    }
};

const QueryRecipe = struct {
    query: proof.Query,
    interior: []const *ir.Value = &.{},
    frontier: []const *ir.Value = &.{},

    pub fn containsInterior(self: QueryRecipe, value: *ir.Value) bool {
        return contains(self.interior, value);
    }

    pub fn crossesInterior(self: QueryRecipe, producer: *ir.Value, consumer: *ir.Operation) bool {
        if (!self.containsInterior(producer)) return false;
        if (consumer == self.query.root) return true;
        for (consumer.results.items) |*result| if (self.containsInterior(result)) return true;
        return false;
    }

    pub fn typeOnly(self: QueryRecipe) bool {
        return self.interior.len == 0;
    }
};

fn contains(values: []const *ir.Value, value: *ir.Value) bool {
    for (values) |known| if (known == value) return true;
    return false;
}

const Outcome = enum { proved, unproved, recipe_budget };
const Entry = struct { recipe: QueryRecipe, outcome: Outcome };
const Index = std.HashMapUnmanaged(proof.Query, usize, QueryContext, std.hash_map.default_max_load_percentage);

pub fn Adapter(comptime Language: type) type {
    return struct {
        pub const query_capacity = Language.query_capacity;
        pub const Recipe = QueryRecipe;

        pub const Analysis = struct {
            allocator: std.mem.Allocator,
            root: *ir.Operation,
            generation: u64,
            profile: [ir.interfaces.effects.ArithmeticPolicy.canonical_len]u8,
            index_bits: u7,
            entries: std.ArrayListUnmanaged(Entry) = .empty,
            indices: Index = .{},

            fn init(allocator: std.mem.Allocator, identity: *const snapshot.Identity, index_bits: u7) !Analysis {
                try identity.require(identity.root(), identity.generation());
                var self = Analysis{ .allocator = allocator, .root = identity.root(), .generation = identity.generation(), .profile = identity.profile(), .index_bits = index_bits };
                errdefer self.deinit();
                _ = try self.root.walk(.{ .order = .pre_order }, &self, visit);
                return self;
            }

            fn deinit(self: *Analysis) void {
                for (self.entries.items) |entry| {
                    self.allocator.free(entry.recipe.interior);
                    self.allocator.free(entry.recipe.frontier);
                }
                self.entries.deinit(self.allocator);
                self.indices.deinit(self.allocator);
                self.* = undefined;
            }

            fn requireIdentity(self: *const Analysis, identity: *const snapshot.Identity) !void {
                try identity.require(self.root, self.generation);
                if (!std.mem.eql(u8, &self.profile, &identity.profile())) return error.StaleSourceSnapshot;
            }

            fn visit(self: *Analysis, op: *ir.Operation) !ir.WalkResult {
                var storage: [query_capacity]proof.Query = undefined;
                for (try Language.declaredQueries(op, self.index_bits, self.generation, &storage)) |query| try self.insert(query);
                return .advance;
            }

            fn insert(self: *Analysis, query: proof.Query) !void {
                var witness: proof.Recipe = .{};
                var outcome: Outcome = .unproved;
                const accepted = proof.Solver(Language).proveQuery(query, &witness) catch |err| switch (err) {
                    error.RecipeBudgetExceeded => exhausted: {
                        outcome = .recipe_budget;
                        break :exhausted false;
                    },
                };
                if (accepted) outcome = .proved;
                if (!accepted) witness.len = 0;
                var frontier: std.ArrayListUnmanaged(*ir.Value) = .empty;
                defer frontier.deinit(self.allocator);
                for (witness.interior()) |value| {
                    const producer: *ir.Operation = @ptrCast(@alignCast(value.getDefiningOp() orelse return error.InvalidArtifact));
                    for (producer.getOperandValues()) |operand| {
                        if (witness.contains(operand) or contains(frontier.items, operand)) continue;
                        if (frontier.items.len == 3 * proof.max_recipe_nodes) return error.RecipeBudgetExceeded;
                        try frontier.append(self.allocator, operand);
                    }
                }
                try self.indices.ensureUnusedCapacity(self.allocator, 1);
                try self.entries.ensureUnusedCapacity(self.allocator, 1);
                const interior = try self.allocator.dupe(*ir.Value, witness.interior());
                errdefer self.allocator.free(interior);
                const owned_frontier = try self.allocator.dupe(*ir.Value, frontier.items);
                errdefer self.allocator.free(owned_frontier);
                self.indices.putAssumeCapacityNoClobber(query, self.entries.items.len);
                self.entries.appendAssumeCapacity(.{ .recipe = .{ .query = query, .interior = interior, .frontier = owned_frontier }, .outcome = outcome });
            }
        };

        pub const View = struct {
            analysis: *const Analysis,
            identity: *const snapshot.Identity,

            pub fn queriesFor(self: View, op: *ir.Operation, buffer: *[query_capacity]proof.Query) ![]const proof.Query {
                try self.analysis.requireIdentity(self.identity);
                return Language.declaredQueries(op, self.analysis.index_bits, self.analysis.generation, buffer);
            }

            pub fn forRoot(self: View, op: *ir.Operation, queries: *[query_capacity]proof.Query, recipes: *[query_capacity]*const Recipe) !?[]const *const Recipe {
                const declared = try self.queriesFor(op, queries);
                if (declared.len == 0) return null;
                var successful: [query_capacity]*const Recipe = undefined;
                for (declared, successful[0..declared.len]) |query, *recipe| recipe.* = (try self.lookup(query)) orelse return null;
                @memcpy(recipes[0..declared.len], successful[0..declared.len]);
                return recipes[0..declared.len];
            }

            pub fn lookup(self: View, query: proof.Query) !?*const Recipe {
                try self.analysis.requireIdentity(self.identity);
                if (query.generation != self.analysis.generation) return error.StaleSourceSnapshot;
                var storage: [query_capacity]proof.Query = undefined;
                const declared = try self.queriesFor(query.root, &storage);
                var current = false;
                for (declared) |candidate| if (proof.Query.eql(candidate, query)) {
                    current = true;
                    break;
                };
                if (!current) return null;
                const index = self.analysis.indices.get(query) orelse return null;
                const entry = &self.analysis.entries.items[index];
                return switch (entry.outcome) {
                    .proved => &entry.recipe,
                    .unproved => null,
                    .recipe_budget => error.RecipeBudgetExceeded,
                };
            }
        };

        const descriptor32 = descriptor(32);
        const descriptor64 = descriptor(64);

        fn descriptor(comptime bits: u7) passes.AnalysisDescriptor {
            const name = if (bits == 32) "accy-contextual-numeric-proof32" else "accy-contextual-numeric-proof64";
            return .{ .id = passes.analysisId(name), .name = name, .work_contract = .{ .identity = .{ .name = name, .version = 2 }, .estimate = if (bits == 32) bounds32 else bounds64 } };
        }

        pub fn getAnalysis(context: *passes.PassContext, root: *ir.Operation, index_bits: u7) !View {
            const selected = switch (index_bits) {
                32 => &descriptor32,
                64 => &descriptor64,
                else => return error.InvalidIndexModel,
            };
            const identity = try snapshot.getAnalysis(context, root);
            const analysis: *const Analysis = @ptrCast(@alignCast(try context.getAnalysis(root, selected, if (index_bits == 32) compute32 else compute64, cleanup)));
            try analysis.requireIdentity(identity);
            return .{ .analysis = analysis, .identity = identity };
        }

        pub fn getIfRequired(context: *passes.PassContext, root: *ir.Operation, index_bits: u7) !?View {
            if (index_bits != 32 and index_bits != 64) return error.InvalidIndexModel;
            if (try queryCount(root, index_bits) == 0) return null;
            return try getAnalysis(context, root, index_bits);
        }

        fn compute32(context: *passes.PassContext, root: *ir.Operation) !*anyopaque {
            return compute(context, root, 32);
        }

        fn compute64(context: *passes.PassContext, root: *ir.Operation) !*anyopaque {
            return compute(context, root, 64);
        }

        fn compute(context: *passes.PassContext, root: *ir.Operation, index_bits: u7) !*anyopaque {
            const identity = try snapshot.getAnalysis(context, root);
            const result = try context.allocator.create(Analysis);
            errdefer context.allocator.destroy(result);
            result.* = try Analysis.init(context.allocator, identity, index_bits);
            return @ptrCast(result);
        }

        fn cleanup(pointer: *anyopaque, allocator: std.mem.Allocator) void {
            const analysis: *Analysis = @ptrCast(@alignCast(pointer));
            analysis.deinit();
            allocator.destroy(analysis);
        }

        fn queryCount(root: *ir.Operation, index_bits: u7) !u64 {
            const Counter = struct {
                count: u64 = 0,
                bits: u7,

                fn visit(self: *@This(), op: *ir.Operation) !ir.WalkResult {
                    var storage: [query_capacity]proof.Query = undefined;
                    self.count = try work.add(self.count, (try Language.declaredQueries(op, self.bits, 1, &storage)).len);
                    return .advance;
                }
            };
            var counter = Counter{ .bits = index_bits };
            _ = try root.walk(.{ .order = .pre_order }, &counter, Counter.visit);
            return counter.count;
        }

        pub fn workspaceBound(root: *ir.Operation, index_bits: u7) !u64 {
            if (index_bits != 32 and index_bits != 64) return error.InvalidIndexModel;
            return (try bounds(.{ .operation = root }, index_bits)).workspace;
        }

        fn bounds32(input: work.Input) !work.Bounds {
            return bounds(input, 32);
        }

        fn bounds64(input: work.Input) !work.Bounds {
            return bounds(input, 64);
        }

        fn bounds(input: work.Input, index_bits: u7) !work.Bounds {
            const counts = try work.Census.inspect(input.operation);
            const roots = try queryCount(input.operation, index_bits);
            const entries = try work.arrayListGrowth(Entry, roots);
            const index = try work.hashMapGrowth(proof.Query, usize, roots);
            const owned = try work.multiply(roots, 4 * proof.max_recipe_nodes * @sizeOf(*ir.Value));
            const retained = try work.add(@sizeOf(Analysis) + @alignOf(Analysis), try work.add(entries, try work.add(index, owned)));
            const temporary = if (roots == 0) 0 else try work.add(try work.arrayListGrowth(*ir.Value, 3 * proof.max_recipe_nodes), proof.queryWorkspaceBound());
            const bytes = try work.add(retained, temporary);
            const units = try work.add(try work.add(counts.input_bytes, counts.atoms), 1);
            const nodes = @min(proof.max_recipe_nodes, try work.add(try work.add(counts.values, counts.operations), 1));
            const visits = if (roots == 0) try work.multiply(2, units) else try work.multiply(4 * proof.max_recipe_nodes * proof.max_recipe_nodes, try work.multiply(try work.add(nodes, 1), try work.multiply(try work.add(roots, 1), units)));
            return .{ .work = .{ .input_bytes = counts.input_bytes, .output_bytes = retained, .structural_visits = visits, .analysis_computations = 1, .allocation_capacity = bytes }, .workspace = bytes, .retained_storage = retained };
        }
    };
}
