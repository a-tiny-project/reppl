const std = @import("std");

pub const Version = struct {
    name: []const u8,
    version: u32,

    pub fn eql(self: Version, other: Version) bool {
        return self.version == other.version and std.mem.eql(u8, self.name, other.name);
    }
};
