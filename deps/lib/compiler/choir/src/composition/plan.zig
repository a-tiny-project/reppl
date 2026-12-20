const std = @import("std");
const choir = struct {
    pub const product = @import("product");
};
const source = @import("source/root.zig");

const Allocator = std.mem.Allocator;
const product = choir.product;

pub const FragmentPlan = struct {
    allocator: Allocator,
    id: source.FragmentId,
    input: source.PipelineInput,
    export_symbol: []const u8,
    abi_version: u32,

    pub fn init(
        allocator: Allocator,
        id: source.FragmentId,
        input: source.PipelineInput,
        export_symbol: []const u8,
        abi_version: u32,
    ) product.ProductMetadataError!FragmentPlan {
        const pipeline = try allocator.dupe(u8, input.pipeline.name);
        errdefer allocator.free(pipeline);
        const input_product = try product.cloneProductKey(allocator, input.product);
        errdefer product.deinitProductKey(allocator, input_product);
        return .{
            .allocator = allocator,
            .id = id,
            .input = .{
                .partition = input.partition,
                .pipeline = .{ .name = pipeline, .version = input.pipeline.version },
                .product = input_product,
            },
            .export_symbol = try allocator.dupe(u8, export_symbol),
            .abi_version = abi_version,
        };
    }

    pub fn deinit(self: *FragmentPlan) void {
        self.allocator.free(self.export_symbol);
        product.deinitProductKey(self.allocator, self.input.product);
        self.allocator.free(self.input.pipeline.name);
        self.* = undefined;
    }
};
