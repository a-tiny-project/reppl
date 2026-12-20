const runtime = @import("runtime.zig");
const refusal = @import("refusal_data.zig");

pub const Record = @import("operation_abi.zig").InvocationRecord;

pub fn excessOf(value: ?runtime.CallExcess) @import("operation_abi.zig").Excess {
    const excess = value orelse return .{};
    return .{
        .present = 1,
        .bound = refusal.nameFromSlice(switch (excess.bound) {
            .closure_heap => "closure heap bytes",
            .closure_frames => "closure frame bytes",
            .data_workspace => "data workspace bytes",
        }),
        .limit = excess.limit,
        .in_use = excess.in_use,
        .request = excess.request,
    };
}

pub fn of(value: runtime.CallRecord) Record {
    var result: Record = .{ .handle = value.handle, .accy = refusal.of(value.accy) };
    result.excess = excessOf(value.excess);
    if (value.observation) |observed| {
        result.observation_present = 1;
        result.completed = @intFromBool(observed.completed);
        result.status = observed.status;
        result.lane_exhaustion = observed.lane_exhaustion;
        result.accepted_launches = observed.launches.accepted;
        result.nonempty_grid_launches = observed.launches.nonempty_grid;
        result.launch_count_saturated = @intFromBool(observed.launches.saturated);
    }
    if (value.draw) |draw| {
        result.draw_present = 1;
        result.profile = switch (draw.profile) {
            .source_reached_xoshiro => 0,
            .philox_model_key_v1 => 1,
            .accy_zero_v1 => 2,
        };
        result.draw_input = draw.input;
        result.cursor_before = draw.before;
        result.cursor_after = draw.after;
    }
    return result;
}
