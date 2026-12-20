const tldr_image = @import("tldr_image");

const standard_image: tldr_image.Limits = .{
    .images = 64,
    .mapped_bytes = 16 * 1024 * 1024,
    .external_symbols = 42,
    .external_name_bytes = 1024,
    .sections = 16,
    .imports = 32,
    .relocations = 512,
};

pub const Limits = struct {
    image: tldr_image.Limits = standard_image,
    relocations: enum { bounded, program } = .bounded,

    pub const standard: Limits = .{};

    pub const testing: Limits = .{
        .image = blk: {
            var image = standard_image;
            image.external_symbols = 40;
            break :blk image;
        },
    };
};
