const std = @import("std");

pub const max_name_bytes: usize = 128;

pub const ValidationError = error{MalformedIdentity};

pub const Identity = struct {
    name: []const u8,
    version: u32,

    pub fn eql(self: Identity, other: Identity) bool {
        return self.version == other.version and std.mem.eql(u8, self.name, other.name);
    }

    pub fn owner(self: Identity) []const u8 {
        const end = std.mem.indexOfScalar(u8, self.name, '.') orelse self.name.len;
        return self.name[0..end];
    }
};

pub fn validate(identity: Identity) ValidationError!void {
    if (identity.version == 0) return error.MalformedIdentity;
    const name = identity.name;
    if (name.len == 0 or name.len > max_name_bytes) return error.MalformedIdentity;
    var segments: usize = 1;
    var segment_bytes: usize = 0;
    for (name) |byte| switch (byte) {
        'a'...'z', '0'...'9', '_' => segment_bytes += 1,
        '.' => {
            if (segment_bytes == 0) return error.MalformedIdentity;
            segments += 1;
            segment_bytes = 0;
        },
        else => return error.MalformedIdentity,
    };
    if (segment_bytes == 0 or segments < 2) return error.MalformedIdentity;
    std.debug.assert(segments <= name.len / 2 + 1);
}

pub fn hash(identity: Identity) u64 {
    return std.hash.Wyhash.hash(identity.version, identity.name);
}
