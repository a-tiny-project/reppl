const catalog = @import("../../root.zig");
const library = @import("../../../root.zig");

const common = @import("../root.zig");
const shapes = @import("../shape/root.zig");

const entry = library.entry;
const MatrixVectorProductSchedule = catalog.MatrixVectorProductSchedule;
const MatrixVectorProductShape = shapes.MatrixVectorProductShape;
const specializationThreadgroup1DMatches = common.specializationThreadgroup1DMatches;

pub fn matrixVectorProductScheduleMatches(
    specialization: entry.Specialization,
    schedule: ?MatrixVectorProductSchedule,
) bool {
    const requested = schedule orelse return true;
    return switch (requested) {
        .thread_blocks => |threads| specializationThreadgroup1DMatches(specialization, threads),
    };
}

pub fn matrixVectorProductSpecializationMatches(
    specialization: entry.Specialization,
    shape: MatrixVectorProductShape,
) bool {
    if (specialization.outputs.len != 1) return false;
    if (specialization.reductions.len != 1) return false;
    return specialization.inputHasExtents(0, &.{ shape.m, shape.k }) and
        specialization.inputHasExtents(1, &.{shape.k}) and
        specialization.outputHasExtents(0, &.{shape.m}) and
        specialization.reductionMatches(0, .{
            .name = "dot",
            .operator = .dot_product,
            .extents = &.{shape.k},
        });
}
