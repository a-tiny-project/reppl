const matrix = @import("matrix.zig");
const vector = @import("vector.zig");

pub const matrixProductScheduleMatches = matrix.matrixProductScheduleMatches;
pub const matrixVectorProductScheduleMatches = vector.matrixVectorProductScheduleMatches;
pub const matrixProductSpecializationMatches = matrix.matrixProductSpecializationMatches;
pub const matrixVectorProductSpecializationMatches =
    vector.matrixVectorProductSpecializationMatches;
