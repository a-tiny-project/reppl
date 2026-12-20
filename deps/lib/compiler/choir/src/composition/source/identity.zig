pub const PartitionId = struct {
    value: u64,
};

pub const BoundaryId = struct {
    value: u64,
};

pub const FragmentId = struct {
    value: u64,
};

pub const CallSiteId = struct {
    value: u64,
};

pub const Access = enum(u32) {
    read = 1,
    write = 2,
    read_write = 3,
};

pub const Ownership = enum(u32) {
    borrowed = 1,
    produced = 4,
};

pub const Port = struct {
    boundary: BoundaryId,
    access: Access,
    ownership: Ownership,

    pub fn eql(self: Port, other: Port) bool {
        return self.boundary.value == other.boundary.value and
            self.access == other.access and self.ownership == other.ownership;
    }
};

pub fn portsEqual(left: []const Port, right: []const Port) bool {
    if (left.len != right.len) return false;
    for (left, right) |a, b| if (!a.eql(b)) return false;
    return true;
}
