const std = @import("std");

pub const CallstackKey = struct {
    callstack: []const i32,
    prob: f64,
};

pub const CallstackHashContext = struct {
    pub fn hash(_: @This(), key: CallstackKey) u64 {
        var h = std.hash.Wyhash.init(0);
        h.update(std.mem.sliceAsBytes(key.callstack));
        h.update(std.mem.asBytes(&key.prob));
        return h.final();
    }

    pub fn eql(_: @This(), a: CallstackKey, b: CallstackKey) bool {
        if (a.prob != b.prob) return false;
        return std.mem.eql(i32, a.callstack, b.callstack);
    }
};

pub fn compareCallstacks(a: []const i32, b: []const i32) std.math.Order {
    const min_len = @min(a.len, b.len);
    for (0..min_len) |i| {
        if (a[i] < b[i]) return .lt;
        if (a[i] > b[i]) return .gt;
    }
    if (a.len < b.len) return .lt;
    if (a.len > b.len) return .gt;
    return .eq;
}
