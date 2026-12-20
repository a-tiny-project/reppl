const std = @import("std");
const choir = @import("choir");
const semantic = @import("semantic.zig");

const ir = choir.ir;

pub const product_name = "accy.contract";

pub const ContractModule = @import("root.zig").publication.Module(.contract);

pub const ContractJob = struct {
    allocator: std.mem.Allocator,
    semantic_module: *semantic.SemanticModule,
    choir_module: *ir.Operation,
    observed_fingerprint: u64,

    pub fn init(
        allocator: std.mem.Allocator,
        semantic_module: *semantic.SemanticModule,
    ) !*ContractJob {
        const module = try allocator.create(ContractJob);
        errdefer allocator.destroy(module);
        module.* = .{
            .allocator = allocator,
            .semantic_module = semantic_module,
            .choir_module = semantic_module.choir_module,
            .observed_fingerprint = 0,
        };
        try module.verify();
        module.observed_fingerprint = try choir.operationFingerprint(
            allocator,
            module.choir_module,
        );
        return module;
    }

    pub fn context(self: *ContractJob) *ir.Context {
        return self.semantic_module.context();
    }

    pub fn deinit(self: *ContractJob) void {
        self.semantic_module.deinit();
        const allocator = self.allocator;
        allocator.destroy(self);
    }

    pub fn verify(self: *ContractJob) !void {
        try @import("admission.zig").verify(self.allocator, self.choir_module, .source);
        try self.semantic_module.verify();
    }

    pub fn fingerprint(self: *const ContractJob) u64 {
        return self.observed_fingerprint;
    }
};

fn bodyBlock(module: *ir.Operation) *ir.Block {
    return module.getRegion(0).?.getEntryBlock().?;
}
