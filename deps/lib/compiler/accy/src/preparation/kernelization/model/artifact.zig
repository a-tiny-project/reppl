const std = @import("std");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");
const model = @import("accy_kernel_model");
const records = @import("accy_choir").record;
const schedule = model.core.schedule;
const entity_limit: u32 = @intCast((@import("budget.zig").Limits{}).bytes);

fn register(context: *choir.ir.Context) !void {
    try choir.dialects.registerChoirDialect(context);
    try choir.backends.gpu.registerTargetDialects(context);
}

pub const configuration: choir.product.operation.Configuration = .{
    .context = choir.ir.Context.Limits.standard,
    .register = register,
    .registration = .{ .name = "accy-generated-kernel", .version = 1 },
    .codec = .{ .operations = entity_limit, .entities = entity_limit, .fields = records.codec.limits.total_entries, .depth = choir.ir.hashing.maximum_operation_depth },
    .image = .{ .bytes = records.codec.limits.serialized_bytes, .entities = entity_limit, .depth = choir.ir.hashing.maximum_operation_depth },
    .roots = 1,
    .gate_scratch = 0,
    .verify = choir.ir.verify.default_options,
};

pub const Artifact = struct {
    captured: records.program.Captured,
    features: gpu_abi.Features,
    subgroup: gpu_abi.SubgroupRequirements,
    body_fingerprint: u64,
    program_fingerprint: u64,
    memory: @import("budget.zig").Measurement = .{},

    pub fn capture(allocator: std.mem.Allocator, source: *const model.Program) !Artifact {
        return captureReporting(allocator, source, null);
    }

    pub fn captureReporting(allocator: std.mem.Allocator, source: *const model.Program, refusal: ?*?records.program.CaptureRefusal) !Artifact {
        const body = try source.bodyFingerprint(allocator);
        const fingerprint_value = try source.fingerprint(allocator);
        const module = source.kernelModule();
        return .{
            .captured = try records.program.captureGrowingReporting(allocator, source, configuration, refusal),
            .features = choir.backends.gpu.featureRequirementsForModule(module),
            .subgroup = choir.backends.gpu.subgroupRequirementsForModule(module),
            .body_fingerprint = body,
            .program_fingerprint = fingerprint_value,
        };
    }

    pub fn clone(allocator: std.mem.Allocator, value: records.program.Record, entry_name: []const u8, features: gpu_abi.Features, subgroup: gpu_abi.SubgroupRequirements, comptime config: choir.product.operation.Configuration) !Artifact {
        var restored = try records.program.restoreGrowing(allocator, value, entry_name, config);
        defer restored.deinit();
        const result = try capture(allocator, &restored);
        if (!std.meta.eql(result.features, features) or !std.meta.eql(result.subgroup, subgroup)) {
            var invalid = result;
            invalid.deinit();
            return error.InvalidStageRecord;
        }
        return result;
    }

    pub fn deinit(self: *Artifact) void {
        self.captured.deinit();
        self.* = undefined;
    }

    pub fn record(self: *const Artifact) records.program.Record {
        return self.captured.record;
    }

    pub fn params(self: *const Artifact) []const model.Param {
        return self.record().params;
    }

    pub fn launch(self: *const Artifact) !schedule.Launch {
        return self.record().launch;
    }

    pub fn bodyFingerprint(self: *const Artifact, _: std.mem.Allocator) !u64 {
        return self.body_fingerprint;
    }

    pub fn fingerprint(self: *const Artifact, _: std.mem.Allocator) !u64 {
        return self.program_fingerprint;
    }

    pub fn restore(self: *const Artifact, allocator: std.mem.Allocator, entry_name: []const u8) !model.Program {
        return records.program.restoreGrowing(allocator, self.record(), entry_name, configuration);
    }

    pub fn scheduleSnapshot(self: *const Artifact, allocator: std.mem.Allocator) !schedule.Snapshot {
        var replayed = try schedule.Schedule.init(allocator, self.record().schedule.replay_limits);
        defer replayed.deinit(allocator);
        try replayed.replay(self.record().schedule);
        return schedule.createSnapshot(allocator, try replayed.snapshotLimits(), &replayed);
    }
};
