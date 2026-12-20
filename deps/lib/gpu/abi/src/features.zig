const std = @import("std");

pub const Features = struct {
    atomic_i32: bool = false,
    atomic_u32: bool = false,
    atomic_index: bool = false,
    atomic_f32_add_device: bool = false,
    atomic_f32_add_shared: bool = false,
    unsupported_atomic: bool = false,
    async_copy: bool = false,
    tensor_cores: bool = false,
    cooperative_matrix: bool = false,
    dynamic_shared_memory: bool = false,
    indirect_launch: bool = false,
    atomic_u64: bool = false,

    const flag_names = @typeInfo(Features).@"struct".field_names;
    pub const flag_count = flag_names.len;

    comptime {
        std.debug.assert(flag_count <= @bitSizeOf(u16));
    }

    pub fn toBits(self: Features) u16 {
        var bits: u16 = 0;
        inline for (flag_names, 0..) |name, bit| {
            if (@field(self, name)) bits |= @as(u16, 1) << bit;
        }
        return bits;
    }

    pub fn fromBits(bits: u16) Features {
        var features = Features{};
        inline for (flag_names, 0..) |name, bit| {
            @field(features, name) = bits & (@as(u16, 1) << bit) != 0;
        }
        return features;
    }

    pub fn merge(self: Features, other: Features) Features {
        return fromBits(self.toBits() | other.toBits());
    }

    pub fn containsAll(self: Features, required: Features) bool {
        if (required.unsupported_atomic) return false;
        return required.toBits() & ~self.toBits() == 0;
    }
};

pub const SubgroupRequirements = struct {
    supported: bool = false,
    size_min: u32 = 0,
    size_max: u32 = 0,
    shuffle: bool = false,
    ballot: bool = false,
    vote: bool = false,
    arithmetic: bool = false,
    scan: bool = false,

    pub fn merge(self: SubgroupRequirements, other: SubgroupRequirements) SubgroupRequirements {
        return .{
            .supported = self.supported or other.supported,
            .size_min = @max(self.size_min, other.size_min),
            .size_max = if (self.size_max == 0)
                other.size_max
            else if (other.size_max == 0)
                self.size_max
            else
                @min(self.size_max, other.size_max),
            .shuffle = self.shuffle or other.shuffle,
            .ballot = self.ballot or other.ballot,
            .vote = self.vote or other.vote,
            .arithmetic = self.arithmetic or other.arithmetic,
            .scan = self.scan or other.scan,
        };
    }
};

pub const SubgroupFacts = struct {
    supported: bool = false,
    size_min: u32 = 0,
    size_max: u32 = 0,
    shuffle: bool = false,
    ballot: bool = false,
    vote: bool = false,
    arithmetic: bool = false,
    scan: bool = false,

    pub fn satisfies(self: SubgroupFacts, required: SubgroupRequirements) bool {
        if (required.supported and !self.supported) return false;
        if (required.size_min != 0) {
            if (!self.supported or self.size_max < required.size_min) return false;
        }
        if (required.size_max != 0) {
            if (!self.supported or self.size_min > required.size_max) return false;
        }
        if (required.shuffle and (!self.supported or !self.shuffle)) return false;
        if (required.ballot and (!self.supported or !self.ballot)) return false;
        if (required.vote and (!self.supported or !self.vote)) return false;
        if (required.arithmetic and (!self.supported or !self.arithmetic)) return false;
        if (required.scan and (!self.supported or !self.scan)) return false;
        return true;
    }
};
