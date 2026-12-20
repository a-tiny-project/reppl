const std = @import("std");
const builtin = @import("builtin");
const time = @import("time.zig");

var fallback_seed: u64 = 0x9e3779b97f4a7c15;

fn splitmix64(x: u64) u64 {
    var z = x +% 0x9e3779b97f4a7c15;
    z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
    return z ^ (z >> 31);
}

pub fn systemSeed() u64 {
    fallback_seed +%= 0x9e3779b97f4a7c15;
    if (comptime builtin.os.tag == .freestanding) return splitmix64(fallback_seed);
    const millis = time.milliTimestamp();
    const fallback_time: u64 = if (millis > 0) @intCast(millis) else 0;
    var os_seed: u64 = 0;
    std.Options.debug_io.random(std.mem.asBytes(&os_seed));
    return splitmix64(os_seed ^ fallback_seed ^ fallback_time);
}
