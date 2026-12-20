pub const Condition = enum(u4) {
    eq = 0b0000,
    ne = 0b0001,
    cs = 0b0010,
    cc = 0b0011,
    mi = 0b0100,
    pl = 0b0101,
    vs = 0b0110,
    vc = 0b0111,
    hi = 0b1000,
    ls = 0b1001,
    ge = 0b1010,
    lt = 0b1011,
    gt = 0b1100,
    le = 0b1101,
    al = 0b1110,
    nv = 0b1111,

    pub const hs = Condition.cs;
    pub const lo = Condition.cc;

    pub fn invert(self: Condition) Condition {
        return @fromBackingInt(@intCast(@backingInt(self) ^ 1));
    }
};
