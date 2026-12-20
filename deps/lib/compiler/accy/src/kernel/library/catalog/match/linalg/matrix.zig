const catalog = @import("../../root.zig");
const library = @import("../../../root.zig");

const common = @import("../root.zig");
const shapes = @import("../shape/root.zig");

const entry = library.entry;
const MatrixProductSchedule = catalog.MatrixProductSchedule;
const MatrixProductShape = shapes.MatrixProductShape;
const specializationThreadgroup2DMatches = common.specializationThreadgroup2DMatches;

pub fn matrixProductScheduleMatches(
    specialization: entry.Specialization,
    schedule: ?MatrixProductSchedule,
) bool {
    const requested = schedule orelse return true;
    return switch (requested) {
        .thread_blocks => |threads| specializationThreadgroup2DMatches(specialization, threads),
    };
}

pub fn matrixProductSpecializationMatches(
    specialization: entry.Specialization,
    shape: MatrixProductShape,
) bool {
    if (specialization.outputs.len != 1) return false;
    if (specialization.reductions.len != 1) return false;
    return specialization.inputHasExtents(0, &.{ shape.m, shape.k }) and
        specialization.inputHasExtents(1, &.{ shape.k, shape.n }) and
        specialization.outputHasExtents(0, &.{ shape.m, shape.n }) and
        specialization.reductionMatches(0, .{
            .name = "dot",
            .operator = .dot_product,
            .extents = &.{shape.k},
        });
}
