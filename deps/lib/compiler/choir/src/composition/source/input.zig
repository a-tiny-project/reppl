const choir = struct {
    pub const product = @import("product");
};
const source = @import("root.zig");

const product = choir.product;

pub const PipelineInput = struct {
    partition: source.PartitionId,
    pipeline: source.pipeline.Identity,
    product: product.ProductKey,

    pub fn init(
        source_module: *const source.PartitionedModule,
        partition: source.PartitionId,
        pipeline: source.pipeline.Identity,
        product_key: product.ProductKey,
    ) source.VerificationError!PipelineInput {
        product_key.validate() catch return error.ProductIdentityMismatch;
        const partition_value = source_module.partition(partition) orelse return error.MissingPartition;
        if (!partition_value.pipeline.eql(pipeline)) return error.PipelineMismatch;
        if (!partition_value.product.eql(product_key.ref)) return error.ProductIdentityMismatch;
        return .{
            .partition = partition,
            .pipeline = pipeline,
            .product = product_key,
        };
    }
};
