const std = @import("std");

pub const default_image_sections: u32 = 513;
pub const compile_rss: u64 = 16 << 30;

pub fn nativeTarget(
    b: *std.Build,
    product: std.Build.ResolvedTarget,
) std.Build.ResolvedTarget {
    if (product.result.cpu.arch == .x86_64 and
        product.query.cpu_model == .determined_by_arch_os and
        !std.Target.x86.featureSetHas(product.result.cpu.features, .fma))
    {
        var query = product.query;
        query.cpu_model = .{ .explicit = &std.Target.x86.cpu.x86_64_v3 };
        return b.resolveTargetQuery(query);
    }
    return product;
}

pub fn imageSections(b: *std.Build) u32 {
    return b.option(u32, "image-sections", "Maximum code and data sections per native Church image") orelse default_image_sections;
}

pub fn capacity(b: *std.Build) *std.Build.Module {
    const options = b.addOptions();
    options.addOption(u32, "image_sections", imageSections(b));
    return options.createModule();
}

pub fn monteCarlo(b: *std.Build) *std.Build.Module {
    const monte_carlo_enabled = b.option(
        bool,
        "monte-carlo",
        "Run the Monte Carlo tests: frequency checks and long bit-identity loops",
    ) orelse false;
    const options = b.addOptions();
    options.addOption(bool, "enabled", monte_carlo_enabled);
    return options.createModule();
}
