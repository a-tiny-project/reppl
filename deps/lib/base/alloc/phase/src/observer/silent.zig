pub const recording = false;

pub fn declaration(
    comptime claim: anytype,
    comptime init: anytype,
    comptime default_limits: anytype,
    comptime seal: anytype,
    comptime seal_premise: anytype,
    comptime teardown: anytype,
    comptime teardown_premise: anytype,
) void {
    _ = claim;
    _ = init;
    _ = default_limits;
    _ = seal;
    _ = seal_premise;
    _ = teardown;
    _ = teardown_premise;
}

pub fn witness(comptime annotation: anytype) void {
    _ = annotation;
}
