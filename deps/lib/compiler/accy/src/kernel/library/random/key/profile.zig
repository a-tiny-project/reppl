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

const PhiloxKeyCounterUniform = types.PhiloxKeyCounterUniform;

pub fn philoxKeyCounterUniformRuntimeArguments(
    instance: PhiloxKeyCounterUniform,
) ![1]gpu_abi.ScalarArgument {
    return .{.{ .i32 = @intCast(try runtimeExtentArgument(instance.count)) }};
}

pub fn philoxKeyCounterUniformShapeProfileDimensions(
    instance: PhiloxKeyCounterUniform,
) [1]artifact_product.KernelCallShapeProfileDimension {
    return .{.{
        .name = instance.count_axis,
        .runtime_scalar_argument_index = 0,
        .bounds = randomRuntimeExtentBounds(),
    }};
}

pub fn philoxKeyCounterUniformFamilyFingerprint(
    backing_allocator: std.mem.Allocator,
    instance: PhiloxKeyCounterUniform,
) !u64 {
    var family = try philoxKeyCounterUniformShapeFamily(backing_allocator, instance);
    defer family.deinit();
    return shape.fingerprint(family);
}

pub fn philoxKeyCounterUniformShapeFamily(
    backing_allocator: std.mem.Allocator,
    instance: PhiloxKeyCounterUniform,
) !shape.Family {
    return randomShapeFamily(backing_allocator, "philox_key_counter_uniform", instance.count_axis);
}

pub fn philoxKeyCounterUniformFamilySpecialization(
    backing_allocator: std.mem.Allocator,
    instance: PhiloxKeyCounterUniform,
) !entry.OwnedSpecialization {
    var owned = entry.OwnedSpecialization.init(backing_allocator);
    errdefer owned.deinit();
    const lifetime_allocator = owned.allocator();

    const inputs = try lifetime_allocator.alloc(entry.Shape, 3);
    inputs[0] = entry.runtimeShapeScalar();
    inputs[1] = entry.runtimeShapeScalar();
    inputs[2] = entry.runtimeShapeScalar();
    const outputs = try lifetime_allocator.alloc(entry.Shape, 1);
    outputs[0] = try entry.runtimeShape1D(lifetime_allocator, instance.count_axis, instance.count);

    owned.value = .{
        .dtype = instance.dtype,
        .operation = .{ .random = .{ .philox_key_counter_uniform = instance.rounds } },
        .inputs = inputs,
        .outputs = outputs,
        .schedule = try entry.runtimeThreadBlocks1D(
            lifetime_allocator,
            "e",
            instance.generators(),
            instance.threads,
        ),
    };
    owned.value.launch = owned.value.schedule.?.launch();
    var family = try philoxKeyCounterUniformShapeFamily(backing_allocator, instance);
    errdefer family.deinit();
    try owned.takeShapeFamily(&family);
    return owned;
}
