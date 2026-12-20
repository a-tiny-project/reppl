pub const ValueRef = union(enum) {
    operand: u32,
    result: u32,
    intermediate: u32,
};

pub const StageBinding = struct {
    buffers: []const ValueRef,
    element_count: u64,
    output_access: @import("gpu").BufferAccess = .read_write,
};
