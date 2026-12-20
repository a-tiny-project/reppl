const Features = @import("features.zig").Features;
const SubgroupRequirements = @import("features.zig").SubgroupRequirements;
const PushConstants = @import("push.zig").PushConstants;

pub const Interface = struct {
    features: Features = .{},
    subgroup: SubgroupRequirements = .{},
    push_constants: PushConstants = .{},
};
