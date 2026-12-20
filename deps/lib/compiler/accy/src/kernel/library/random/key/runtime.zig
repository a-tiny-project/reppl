const random = @import("../root.zig");
const types = @import("types.zig");

const base = random.base;
const block = random.block;

const std = base.std;
const DType = base.DType;
const kernel = base.kernel;
const PhiloxKeyCounterUniform = types.PhiloxKeyCounterUniform;
const philoxWords = block.philoxWords;
const outputWord = block.outputWord;
const storeGuarded = block.storeGuarded;

fn philoxKeyCounterUniformBody(
    k: anytype,
    comptime dtype: DType,
    spec: PhiloxKeyCounterUniform,
    args: anytype,
) !void {
    const element = try k.globalId(.x);
    const count = try k.castIndex(args.param(.count).raw());
    const seed_lo = try args.param(.seed_lo).load(k, try k.constantIndex(0));
    const seed_hi = try args.param(.seed_hi).load(k, try k.constantIndex(0));
    const counter_value = try args.param(.counter).load(k, try k.constantIndex(0));
    const words = try philoxWords(
        k,
        spec.rounds,
        try k.cast(element, .i32),
        counter_value.raw(),
        seed_lo.raw(),
        seed_hi.raw(),
    );
    const out = try outputWord(k, dtype, words[0]);
    try storeGuarded(k, args, out, element, count);
}

fn philoxKeyCounterUniformSchedule(
    instance: PhiloxKeyCounterUniform,
) kernel.logical.schedule.ThreadBlocks {
    return kernel.logical.schedule.threadBlocks(.{ .x = instance.threads });
}

fn philox_key_counter_uniform_runtime_family_body_f32(
    k: anytype,
    spec: PhiloxKeyCounterUniform,
    args: anytype,
) !void {
    try philoxKeyCounterUniformBody(k, .f32, spec, args);
}

fn philox_key_counter_uniform_runtime_family_body_i32(
    k: anytype,
    spec: PhiloxKeyCounterUniform,
    args: anytype,
) !void {
    try philoxKeyCounterUniformBody(k, .i32, spec, args);
}

fn philoxKeyCounterUniformRuntimeFamily(comptime dtype: DType) type {
    return kernel.logical.Family(.{
        .name = std.fmt.comptimePrint(
            "accy_kernel_random_philox_key_counter_uniform_runtime_{s}",
            .{dtype.name()},
        ),
        .parameters = .{
            .dst = kernel.dynamicBuffer(dtype),
            .seed_lo = kernel.dynamicBuffer(.i32),
            .seed_hi = kernel.dynamicBuffer(.i32),
            .counter = kernel.dynamicBuffer(.i32),
            .count = kernel.scalar(.i32),
        },
        .Instance = PhiloxKeyCounterUniform,
        .schedule = philoxKeyCounterUniformSchedule,
        .body = switch (dtype) {
            .f32 => philox_key_counter_uniform_runtime_family_body_f32,
            .i32 => philox_key_counter_uniform_runtime_family_body_i32,
            else => @compileError("Philox key counter runtime supports dtype .f32 or .i32"),
        },
    });
}

pub const PhiloxKeyCounterUniformRuntimeFamilyF32 = philoxKeyCounterUniformRuntimeFamily(.f32);
pub const PhiloxKeyCounterUniformRuntimeFamilyI32 = philoxKeyCounterUniformRuntimeFamily(.i32);
