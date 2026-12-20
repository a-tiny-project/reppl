const choir = @import("choir");
const lowering = @import("root.zig");
const model = @import("../model/root.zig");
const work = choir.passes.pass.work;
const ir = choir.ir;

pub fn analysis(input: work.Input) !work.Bounds {
    if (input.options.max_threads != 1 or input.options.worker_allocator != null) {
        return error.MissingWorkContract;
    }
    const source = try work.Census.inspect(input.operation);
    var generation = source;
    generation.values = try work.add(source.values, source.operands);
    const limits = model.Budget.Limits{};
    const capacity = try model.Budget.Capacity.derive(limits);
    const attempts = @max(
        2,
        lowering.row_pipeline.max_schedule_candidates + 2,
        lowering.scan_lowering.max_schedule_candidates + 2,
    );
    const storage = try model.KernelizationAnalysis.baseStorageBound(limits, 0);
    const visits = try traversal(generation, capacity.bytes, attempts);
    return .{
        .work = .{
            .input_bytes = source.input_bytes,
            .output_bytes = capacity.bytes,
            .structural_visits = visits,
            .analysis_computations = 1,
            .allocation_capacity = storage,
        },
        .workspace = storage,
        .retained_storage = storage,
    };
}

pub fn pass(_: work.Input) !work.Bounds {
    return .{ .work = .{ .structural_visits = 1 } };
}

fn traversal(source: work.Census, bytes: usize, attempts: u64) !u64 {
    const source_units = try work.add(try work.add(source.atoms, source.input_bytes), 1);
    const generated_bytes = bytes;
    const generated_values = generated_bytes / @sizeOf(ir.Value);
    const generated_ops = bytes / @sizeOf(ir.Operation);
    const records = try work.add(try work.add(generated_values, generated_ops), 1);
    const source_walks = try work.multiply(source_units, try work.add(source.operations, 1));
    const lookups = try work.add(try work.hashMapCapacity(source.values), source_units);
    const generated_walks = try work.multiply(records, try work.add(lookups, 256));
    const total = try work.add(source_walks, generated_walks);
    return work.multiply(128, try work.multiply(
        try work.multiply(try work.add(source.operations, 1), attempts),
        total,
    ));
}
