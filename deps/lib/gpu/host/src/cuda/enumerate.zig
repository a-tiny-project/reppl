const builtin = @import("builtin");
const gpu_abi = @import("gpu_abi");
const gpu_core = @import("gpu_core");

const broker_mod = @import("../broker/root.zig");
const common = @import("common.zig");
const direct_mode = @import("direct.zig");
const driver_mode = @import("driver.zig");

pub fn enumerateDevicesWithMode(
    requested_mode: common.BackendMode,
    allow_broker: bool,
    out: []gpu_abi.DeviceDescriptor,
) gpu_core.enumerate.DeviceEnumeration {
    const mode = common.resolvedEnumerationMode(requested_mode) orelse return .{};
    return switch (mode) {
        .direct => direct_mode.enumerateDirectDevices(out),
        .driver => driver_mode.enumerateDriverDevices(out),
        .broker => if (allow_broker and comptime builtin.os.tag == .linux)
            broker_mod.enumerateDevicesFiltered(.{ .cuda = true, .vulkan = false }, out)
        else
            .{},
        .auto => blk: {
            const direct_res = direct_mode.enumerateDirectDevices(out);
            if (direct_res.total != 0) break :blk direct_res;
            if (comptime builtin.link_libc) {
                break :blk driver_mode.enumerateDriverDevices(out);
            }
            if (allow_broker and comptime builtin.os.tag == .linux) {
                break :blk broker_mod.enumerateDevicesFiltered(.{ .cuda = true, .vulkan = false }, out);
            }
            break :blk .{};
        },
    };
}

pub fn enumerateDevices(out: []gpu_abi.DeviceDescriptor) gpu_core.enumerate.DeviceEnumeration {
    return enumerateDevicesWithMode(.auto, true, out);
}
