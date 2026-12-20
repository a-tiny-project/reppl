const ir = @import("core");
const subject = @import("root.zig");

const Pass = subject.Pass;
const PassContext = subject.PassContext;
const PassMutationScope = subject.PassMutationScope;
const PassResult = subject.PassResult;

pub fn OperationPass(
    comptime OpType: type,
    comptime run_on_op: fn (*OpType, *PassContext) PassResult,
) type {
    return struct {
        base: Pass,

        const Self = @This();

        pub fn init(
            comptime name: []const u8,
            description: []const u8,
        ) Self {
            return initWithMutationScope(name, description, .whole_module);
        }

        pub fn initWithMutationScope(
            comptime name: []const u8,
            description: []const u8,
            mutation_scope: PassMutationScope,
        ) Self {
            return .{
                .base = .{
                    .name = .of(name),
                    .description = description,
                    .run_fn = &runImpl,
                    .mutation_scope = mutation_scope,
                },
            };
        }

        fn runImpl(ctx: *PassContext) PassResult {
            return walkAndApply(ctx.op, ctx);
        }

        fn walkAndApply(op: *ir.Operation, ctx: *PassContext) PassResult {
            if (op.isOp(OpType)) {
                var typed_op = OpType{ .op = op };
                const result = run_on_op(&typed_op, ctx);
                if (result == .failure) return result;
            }

            for (op.regions.items) |*region| {
                var block_iter = region.getBlocks();
                while (block_iter.next()) |block| {
                    var current_op: ?*ir.Operation = @ptrCast(@alignCast(block.operations.head));
                    while (current_op) |nested_op| {
                        const result = walkAndApply(nested_op, ctx);
                        if (result == .failure) return result;
                        current_op = nested_op.next_op;
                    }
                }
            }

            return .success;
        }
    };
}
