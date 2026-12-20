const entry = @import("../root.zig").entry;
const Recipe = @import("recipe.zig").Recipe;

pub const Descriptor = struct {
    name: []const u8,
    metadata: entry.Metadata,
};

pub const OwnedDescriptor = struct {
    descriptor: Descriptor,
    specialization: ?entry.OwnedSpecialization = null,
    recipe: ?Recipe = null,

    pub fn deinit(self: *OwnedDescriptor) void {
        if (self.specialization) |*specialization| specialization.deinit();
        self.* = undefined;
    }
};
