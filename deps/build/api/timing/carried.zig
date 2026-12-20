const std = @import("std");

pub const Variable = struct {
    name: []const u8,
    values: []const []const u8,
};

pub const tree = "TINY_TIMING_RUNNER_TREE";

pub const cpu_pin = "TINY_GOVERNOR_CPU_PIN";

pub const declared = [_]Variable{
    .{ .name = tree, .values = &.{ "disk", "memory" } },
    .{ .name = cpu_pin, .values = &.{"1"} },
};

pub const count_max: usize = declared.len;
pub const name_bytes_max: usize = 64;
pub const value_bytes_max: usize = 64;

comptime {
    for (declared, 0..) |variable, index| {
        std.debug.assert(variable.name.len <= name_bytes_max);
        for (variable.values) |value| std.debug.assert(value.len <= value_bytes_max);
        for (declared[0..index]) |earlier| {
            std.debug.assert(!std.mem.eql(u8, earlier.name, variable.name));
        }
    }
}

pub const Assignment = struct {
    name: []const u8,
    value: []const u8,
};

pub const Error = error{
    VariableMalformed,
    VariableUndeclared,
    VariableValueUndeclared,
    VariableRepeated,
    VariableCountExceeded,
};

pub fn parse(text: []const u8) Error!Assignment {
    const split = std.mem.indexOfScalar(u8, text, '=') orelse return error.VariableMalformed;
    if (split == 0) return error.VariableMalformed;
    const assignment = Assignment{ .name = text[0..split], .value = text[split + 1 ..] };
    try check(assignment);
    return assignment;
}

pub fn check(assignment: Assignment) Error!void {
    const variable = find(assignment.name) orelse return error.VariableUndeclared;
    for (variable.values) |value| {
        if (std.mem.eql(u8, value, assignment.value)) return;
    }
    return error.VariableValueUndeclared;
}

pub fn checkAll(assignments: []const Assignment) Error!void {
    if (assignments.len > count_max) return error.VariableCountExceeded;
    for (assignments, 0..) |assignment, index| {
        try check(assignment);
        for (assignments[0..index]) |earlier| {
            if (std.mem.eql(u8, earlier.name, assignment.name)) return error.VariableRepeated;
        }
    }
}

pub fn find(name: []const u8) ?Variable {
    for (declared) |variable| {
        if (std.mem.eql(u8, variable.name, name)) return variable;
    }
    return null;
}
