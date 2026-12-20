const std = @import("std");
const image = @import("tldr_image");

pub const Owned = struct {
    description: image.Description,
    sections: []image.Section,
    symbols: []image.Symbol,
    imports: []image.Import,
    relocations: []image.Relocation,
    storage: []u8 = &.{},

    pub fn deinit(self: *Owned, allocator: std.mem.Allocator) void {
        allocator.free(self.storage);
        allocator.free(self.sections);
        allocator.free(self.symbols);
        allocator.free(self.imports);
        allocator.free(self.relocations);
        self.* = undefined;
    }
};
