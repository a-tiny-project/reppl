pub const Producer = struct {
    read_fault_is_undefined: bool = false,
    write_fault_is_undefined: bool = false,

    pub fn faultBits(self: Producer) u8 {
        return @as(u8, @intFromBool(self.read_fault_is_undefined)) |
            (@as(u8, @intFromBool(self.write_fault_is_undefined)) << 1);
    }
};
