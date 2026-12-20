const std = @import("std");
const gpu = @import("root.zig");
const capacity = gpu.contract.max_launch_arguments;

pub const PhysicalArgument = struct {
    argument_index: u32,
    bank: union(enum) { buffer: u32, scalar: u32 },
};

pub const Layout = struct {
    buffers: [capacity]usize = undefined,
    scalars: [capacity]usize = undefined,
    is_default: bool = true,

    pub fn init(
        buffer_count: usize,
        scalar_count: usize,
        order: ?[]const PhysicalArgument,
    ) gpu.BackendError!Layout {
        if (buffer_count > capacity or scalar_count > capacity) return error.LaunchArgumentMismatch;
        const count = buffer_count + scalar_count;
        if (count > capacity) return error.LaunchArgumentMismatch;
        var result = Layout{};
        if (order) |entries| {
            if (entries.len != count) return error.LaunchArgumentMismatch;
            var physical: u32 = 0;
            var buffers: u32 = 0;
            var scalars: u32 = 0;
            for (entries) |entry| {
                if (entry.argument_index >= count) return error.LaunchArgumentMismatch;
                if (!claim(&physical, entry.argument_index)) return error.LaunchArgumentMismatch;
                switch (entry.bank) {
                    .buffer => |index| {
                        if (index >= buffer_count or !claim(&buffers, index)) return error.LaunchArgumentMismatch;
                        result.buffers[index] = entry.argument_index;
                        result.is_default = result.is_default and entry.argument_index == index;
                    },
                    .scalar => |index| {
                        if (index >= scalar_count or !claim(&scalars, index)) return error.LaunchArgumentMismatch;
                        result.scalars[index] = entry.argument_index;
                        result.is_default = result.is_default and entry.argument_index == buffer_count + index;
                    },
                }
            }
        } else {
            for (0..buffer_count) |index| result.buffers[index] = index;
            for (0..scalar_count) |index| result.scalars[index] = buffer_count + index;
        }
        return result;
    }
};

fn claim(occupied: *u32, index: u32) bool {
    comptime std.debug.assert(capacity <= @bitSizeOf(u32));
    std.debug.assert(index < capacity);
    const bit = @as(u32, 1) << @as(u5, @intCast(index));
    if (occupied.* & bit != 0) return false;
    occupied.* |= bit;
    return true;
}
