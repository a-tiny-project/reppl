const std = @import("std");

const library = @import("../../root.zig");
const model = @import("model.zig");
const shape = @import("shape.zig");

const entry = library.entry;
const Histogram = model.Histogram;

pub fn histogramFamilySpecialization(
    backing_allocator: std.mem.Allocator,
    instance: Histogram,
) !entry.OwnedSpecialization {
    var owned = entry.OwnedSpecialization.init(backing_allocator);
    errdefer owned.deinit();
    const lifetime_allocator = owned.allocator();

    const inputs = try lifetime_allocator.alloc(entry.Shape, 1);
    inputs[0] = try entry.runtimeShape1D(lifetime_allocator, instance.element_axis, instance.count);

    const outputs = try lifetime_allocator.alloc(entry.Shape, 1);
    outputs[0] = try entry.runtimeShape1D(lifetime_allocator, instance.bin_axis, instance.bins);

    const static_parameters = try lifetime_allocator.alloc(entry.StaticParameter, 1);
    static_parameters[0] = try entry.runtimeStaticParameter(
        lifetime_allocator,
        model.histogram_binning_policy_parameter,
        model.histogramBinningPolicyCode(instance.binning),
    );

    owned.value = .{
        .dtype = instance.dtype,
        .operation = .{ .indexing = .histogram },
        .inputs = inputs,
        .outputs = outputs,
        .static_parameters = static_parameters,
        .schedule = try entry.runtimeThreadBlocks1D(
            lifetime_allocator,
            instance.element_axis,
            instance.count,
            instance.threads,
        ),
        .structure = @tagName(instance.variant),
    };
    owned.value.launch = owned.value.schedule.?.launch();
    var family = try shape.histogramShapeFamily(backing_allocator, instance);
    errdefer family.deinit();
    try owned.takeShapeFamily(&family);
    return owned;
}
