const gpu_abi = @import("gpu_abi");
const random = @import("../root.zig");
const types = @import("types.zig");

const base = random.base;

const std = base.std;
const artifact_product = base.artifact_product;
const shape = base.shape;
const entry = base.entry;
const runtimeExtentArgument = base.runtimeExtentArgument;
const randomRuntimeExtentBounds = base.randomRuntimeExtentBounds;
const randomShapeFamily = base.randomShapeFamily;

const Threefry = types.Threefry;

pub fn threefryRuntimeArguments(instance: Threefry) ![3]gpu_abi.ScalarArgument {
    return .{
        .{ .i32 = @intCast(try runtimeExtentArgument(instance.count)) },
        .{ .i32 = @bitCast(instance.seedLo()) },
        .{ .i32 = @bitCast(instance.seedHi()) },
    };
}

pub fn threefryShapeProfileDimensions(
    instance: Threefry,
) [1]artifact_product.KernelCallShapeProfileDimension {
    return .{
        .{
            .name = instance.count_axis,
            .runtime_scalar_argument_index = 0,
            .bounds = randomRuntimeExtentBounds(),
        },
    };
}

pub fn threefryFamilyFingerprint(backing_allocator: std.mem.Allocator, instance: Threefry) !u64 {
    var family = try threefryShapeFamily(backing_allocator, instance);
    defer family.deinit();
    return shape.fingerprint(family);
}

pub fn threefryShapeFamily(backing_allocator: std.mem.Allocator, instance: Threefry) !shape.Family {
    return randomShapeFamily(backing_allocator, "threefry", instance.count_axis);
}

pub fn threefryFamilySpecialization(
    backing_allocator: std.mem.Allocator,
    instance: Threefry,
) !entry.OwnedSpecialization {
    var owned = entry.OwnedSpecialization.init(backing_allocator);
    errdefer owned.deinit();
    const lifetime_allocator = owned.allocator();

    const outputs = try lifetime_allocator.alloc(entry.Shape, 1);
    outputs[0] = try entry.runtimeShape1D(lifetime_allocator, instance.count_axis, instance.count);

    owned.value = .{
        .dtype = instance.dtype,
        .operation = .{ .random = .{ .threefry = instance.rounds } },
        .inputs = &.{},
        .outputs = outputs,
        .schedule = try entry.runtimeThreadBlocks1D(
            lifetime_allocator,
            "e",
            instance.generators(),
            instance.threads,
        ),
    };
    owned.value.launch = owned.value.schedule.?.launch();
    var family = try threefryShapeFamily(backing_allocator, instance);
    errdefer family.deinit();
    try owned.takeShapeFamily(&family);
    return owned;
}
