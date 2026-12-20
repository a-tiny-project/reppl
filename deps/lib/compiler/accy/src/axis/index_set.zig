const std = @import("std");

pub const IndexSet = struct {
    words: [4]u64 = .{ 0, 0, 0, 0 },

    pub fn insert(self: *IndexSet, index: u8) bool {
        const word = &self.words[wordIndex(index)];
        const mask = bitMask(index);
        const before = word.*;
        word.* |= mask;
        return (before & mask) == 0;
    }

    pub fn add(self: *IndexSet, index: u8) void {
        _ = self.insert(index);
    }

    pub fn contains(self: IndexSet, index: u8) bool {
        return (self.words[wordIndex(index)] & bitMask(index)) != 0;
    }

    pub fn unioned(self: IndexSet, other: IndexSet) IndexSet {
        return .{ .words = .{
            self.words[0] | other.words[0],
            self.words[1] | other.words[1],
            self.words[2] | other.words[2],
            self.words[3] | other.words[3],
        } };
    }

    pub fn intersected(self: IndexSet, other: IndexSet) IndexSet {
        return .{ .words = .{
            self.words[0] & other.words[0],
            self.words[1] & other.words[1],
            self.words[2] & other.words[2],
            self.words[3] & other.words[3],
        } };
    }

    pub fn without(self: IndexSet, other: IndexSet) IndexSet {
        return .{ .words = .{
            self.words[0] & ~other.words[0],
            self.words[1] & ~other.words[1],
            self.words[2] & ~other.words[2],
            self.words[3] & ~other.words[3],
        } };
    }

    pub fn eql(self: IndexSet, other: IndexSet) bool {
        return std.mem.eql(u64, &self.words, &other.words);
    }

    pub fn isEmpty(self: IndexSet) bool {
        return self.words[0] == 0 and self.words[1] == 0 and
            self.words[2] == 0 and self.words[3] == 0;
    }

    pub fn count(self: IndexSet) u32 {
        return @popCount(self.words[0]) +
            @popCount(self.words[1]) + @popCount(self.words[2]) + @popCount(self.words[3]);
    }

    fn wordIndex(index: u8) usize {
        return @intCast(index >> 6);
    }

    fn bitMask(index: u8) u64 {
        const shift: u6 = @intCast(index & 63);
        return @as(u64, 1) << shift;
    }
};
