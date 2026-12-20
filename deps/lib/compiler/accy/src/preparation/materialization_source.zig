const std = @import("std");
const choir = @import("choir");
const fixed = @import("alloc_fixed");
const preparation = @import("root.zig");
const records = @import("accy_choir").record;
const publication = @import("accy_choir").publication;
const binding = @import("kernelization/lowering/read_binding.zig");
const work = choir.passes.pass.work;
const revision = choir.product.revision;
const operation = choir.product.operation;
const ir = choir.ir;

pub const SourceSnapshot = binding.SourceSnapshot;

pub const Refusal = struct {
    resource: enum { working_storage, structural_visits },
    limit: u64,
    in_use: u64,
    request: ?u64,
};

pub const Limits = struct {
    working: []u8,
    structural_visits: usize,
    refusal: ?*?Refusal = null,
};

pub const TensorAnchor = opaque {
    const Data = struct {
        allocator: std.mem.Allocator,
        semantic: *preparation.publication.SemanticSource,
        tensor: *const revision.Revision,
        profile: preparation.BackendTargetProfile,
        transaction_generation: u64,
    };

    fn data(self: *const TensorAnchor) *const Data {
        return @ptrCast(@alignCast(self));
    }

    pub fn create(allocator: std.mem.Allocator, ledger: *choir.work.AccountingV1, prepared: *const @import("product.zig").BackendPreparedModule, semantic_source: *const preparation.publication.SemanticSource, profile: preparation.BackendTargetProfile) !*TensorAnchor {
        const tensor_revision = prepared.stage(.tensor);
        const manifest = try choir.product.compiler.manifest();
        const identity_bytes = try work.add(manifest.len, try work.add(try identityBytes(semantic_source.record()), try identityBytes(prepared.stage(.semantic))));
        const retained_bytes = try work.add(@sizeOf(Data) + @alignOf(Data), try semantic_source.retentionBound());
        const token = try ledger.begin(.input, .{
            .identity = .{ .name = "accy-materialization-anchor", .version = 1 },
            .work = .{ .input_bytes = try work.add(retained_bytes, identity_bytes), .output_bytes = retained_bytes, .structural_visits = try work.add(retained_bytes, identity_bytes), .allocation_capacity = retained_bytes },
            .workspace = retained_bytes,
            .retained_storage = retained_bytes,
        });
        errdefer ledger.finish(token, .rejected, .{}) catch {};
        if (!semantic_source.record().eql(prepared.stage(.semantic))) return error.SemanticRevisionMismatch;
        if (!std.mem.eql(u8, semantic_source.record().view().compiler_manifest, manifest) or !std.mem.eql(u8, tensor_revision.view().compiler_manifest, manifest)) return error.CompilerManifestMismatch;
        try tensor_revision.requireGates(&.{ operation.schema_identity, publication.Stage.tensor.schema() });
        const generation = try preparation.source_snapshot.freshGeneration();
        const source = try semantic_source.retain(allocator);
        errdefer source.deinit();
        const retained = try tensor_revision.retain();
        errdefer retained.release();
        const owned = try allocator.create(Data);
        errdefer allocator.destroy(owned);
        owned.* = .{ .allocator = allocator, .semantic = source, .tensor = retained, .profile = profile, .transaction_generation = generation };
        try ledger.finish(token, .success, .{});
        return @ptrCast(owned);
    }

    pub fn deinit(self: *TensorAnchor) void {
        const owned = @constCast(self.data());
        owned.semantic.deinit();
        owned.tensor.release();
        owned.allocator.destroy(owned);
    }

    pub fn semantic(self: *const TensorAnchor) *const preparation.publication.SemanticSource {
        return self.data().semantic;
    }

    pub fn tensor(self: *const TensorAnchor) *const revision.Revision {
        return self.data().tensor;
    }

    pub fn requireTensor(self: *const TensorAnchor, actual: *const revision.Revision) error{TensorRevisionMismatch}!void {
        if (!self.tensor().eql(actual)) return error.TensorRevisionMismatch;
    }

    pub fn checkTensor(self: *const TensorAnchor, ledger: *choir.work.AccountingV1, actual: *const revision.Revision) !void {
        const bytes = try work.add(try identityBytes(self.tensor()), try identityBytes(actual));
        const token = try ledger.begin(.input, .{
            .identity = .{ .name = "accy-materialization-tensor-check", .version = 1 },
            .work = .{ .input_bytes = bytes, .structural_visits = bytes },
            .workspace = 0,
        });
        errdefer ledger.finish(token, .rejected, .{}) catch {};
        try self.requireTensor(actual);
        try ledger.finish(token, .success, .{});
    }

    pub fn bind(
        self: *const TensorAnchor,
        result_allocator: std.mem.Allocator,
        ledger: *choir.work.AccountingV1,
        context: *choir.passes.PassContext,
        job: *operation.Job,
        actual_tensor: *const revision.Revision,
        actual_dispatch: *const revision.Revision,
        actual_memory: *const revision.Revision,
        limits: Limits,
        comptime configuration: operation.Configuration,
    ) !binding.SourceSnapshot {
        if (limits.refusal) |output| output.* = null;
        const root = job.root(0) orelse return error.InvalidStageRoots;
        if (job.root(1) != null or root != context.op or job.context() != context.ir_ctx) return error.StaleSourceBinding;
        const counts = try work.Census.inspect(root);
        const identities = try work.add(try identityBytes(actual_dispatch), try work.add(try work.add(try identityBytes(self.tensor()), try identityBytes(actual_tensor)), try work.add(try identityBytes(actual_memory), try identityBytes(job.parent()))));
        const indices = try work.add(try work.hashMapGrowth(*ir.Operation, records.reference.Operation, counts.operations), try work.hashMapGrowth(*ir.Value, records.reference.Value, counts.values));
        const retained = try work.add(@sizeOf(binding.SourceSnapshot), indices);
        const bytes = try work.add(retained, limits.working.len);
        const token = try ledger.begin(.analysis, .{
            .identity = .{ .name = "accy-materialization-source-binding", .version = 1 },
            .work = .{
                .input_bytes = try work.add(identities, counts.input_bytes),
                .output_bytes = retained,
                .structural_visits = try work.add(identities, try work.add(limits.structural_visits, try work.multiply(try work.add(counts.operations, counts.operands), try work.add(counts.values, 1)))),
                .analysis_computations = 1,
                .allocation_capacity = bytes,
            },
            .workspace = bytes,
            .retained_storage = retained,
        });
        var failure_outcome: choir.work.Outcome = .rejected;
        errdefer ledger.finish(token, failure_outcome, .{}) catch {};
        try self.requireTensor(actual_tensor);
        if (!job.parent().eql(actual_memory) or !std.mem.eql(u8, actual_memory.address().stage, publication.Stage.memory.name())) return error.SourceRevisionMismatch;
        try actual_memory.requireGates(&.{ operation.schema_identity, publication.Stage.memory.schema() });
        if (!std.mem.eql(u8, actual_dispatch.address().stage, publication.Stage.dispatch.name())) return error.SourceRevisionMismatch;
        try actual_dispatch.requireGates(&.{ operation.schema_identity, publication.Stage.dispatch.schema() });
        actual_memory.requireDependency("source", actual_dispatch) catch return error.SourceRevisionMismatch;
        actual_dispatch.requireDependency("source", actual_tensor) catch return error.SourceRevisionMismatch;
        if (!std.mem.eql(u8, actual_memory.view().compiler_manifest, self.tensor().view().compiler_manifest) or !std.mem.eql(u8, actual_dispatch.view().compiler_manifest, self.tensor().view().compiler_manifest)) return error.SourceRevisionMismatch;
        var storage = fixed.Tracked.init(limits.working);
        const allocator = storage.allocator();
        var comparison = ir.revision.Work{ .limit = limits.structural_visits };
        verify(self, allocator, root, job.resources(0).?, &comparison, configuration) catch |err| {
            if (err == error.PartitionWorkExhausted) {
                failure_outcome = .exhausted;
                if (limits.refusal) |output| output.* = .{ .resource = .structural_visits, .limit = comparison.limit, .in_use = comparison.used, .request = comparison.rejected };
                return error.WorkExhausted;
            }
            if (storage.exhausted) {
                failure_outcome = .exhausted;
                if (limits.refusal) |output| output.* = .{ .resource = .working_storage, .limit = limits.working.len, .in_use = storage.status().high_water_bytes, .request = null };
                return error.WorkExhausted;
            }
            return err;
        };
        const identity = try preparation.source_snapshot.getAnalysis(context, root);
        var snapshot = try binding.SourceSnapshot.init(result_allocator, self.data().transaction_generation, identity, self.tensor().view().exact, self.tensor().view().compiler_manifest, preparation.target.indexBits(self.data().profile.artifact_format));
        errdefer snapshot.deinit();
        try ledger.finish(token, .success, .{});
        return snapshot;
    }
};

fn verify(anchor: *const TensorAnchor, allocator: std.mem.Allocator, root: *ir.Operation, resources: []const choir.bytecode.Resource, budget: *ir.revision.Work, comptime configuration: operation.Configuration) !void {
    const actual_profile = preparation.readBackendTargetProfile(root) orelse return error.StaleSourceBinding;
    if (!actual_profile.eql(anchor.data().profile)) return error.StaleSourceBinding;
    const policy = try choir.product.recipe.decode(anchor.tensor().inputs().policy);
    try policy.requireContext(root.context);
    const product = operation.Product{ .revision = anchor.tensor() };
    const image = try product.open(allocator, configuration.image);
    defer image.destroy();
    if (image.root(1) != null) return error.InvalidStageRoots;
    const source = image.root(0) orelse return error.InvalidStageRoots;
    var context = try ir.Context.init(allocator, configuration.context);
    defer context.deinit(allocator);
    try configuration.register(&context);
    context.arithmetic_policy = policy.arithmetic;
    var decoded = try choir.bytecode.decodeModule(allocator, &context, source.bytes);
    defer decoded.deinit();
    const projected = try root.clone();
    defer projected.erase();
    stripAdministration(projected);
    stripAdministration(decoded.module);
    choir.bytecode.qualification.compareBounded(allocator, decoded.module, projected, decoded.resources, resources, configuration.codec, budget) catch |err| return switch (err) {
        error.UnencodableProduct => error.SourceNamespaceMismatch,
        else => err,
    };
}

fn stripAdministration(root: *ir.Operation) void {
    inline for (.{ preparation.target.backend_kind_attr_name, preparation.target.artifact_format_attr_name, preparation.target.math_tier_attr_name, preparation.target.numerical_profile_attr_name, preparation.target.partition_fingerprint_attr_name, preparation.target.dtype_bits_attr_name, preparation.target.feature_bits_attr_name, preparation.target.generated_scan_schedule_attr_name, preparation.target.generated_row_pipeline_schedule_attr_name, preparation.materialization.attribute_name, preparation.control.source.placement_attribute_name }) |name| _ = root.removeAttr(name);
}

fn identityBytes(value: *const revision.Revision) !u64 {
    const view = value.view();
    return work.add(view.compiler_manifest.len, try work.add(view.exact.address.len, try work.add(view.exact.inputs.len, view.exact.image.len)));
}
