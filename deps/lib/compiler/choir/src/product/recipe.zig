const std = @import("std");
const ir = @import("core");
const revision = @import("root.zig").revision;

pub const version: u32 = 2;
pub const ArithmeticPolicy = ir.interfaces.effects.ArithmeticPolicy;

pub const Recipe = struct {
    arithmetic: ArithmeticPolicy,
    policy: []const u8,

    pub fn requireContext(self: Recipe, context: *const ir.Context) !void {
        if (!std.meta.eql(self.arithmetic, context.arithmetic_policy)) {
            return error.UnrecordedArithmeticPolicy;
        }
    }

    pub fn restore(self: Recipe, context: *ir.Context) void {
        context.arithmetic_policy = self.arithmetic;
    }
};

pub fn encode(allocator: std.mem.Allocator, recipe: Recipe) ![]u8 {
    comptime classify();
    var writer = revision.record.Writer.init(allocator);
    defer writer.deinit();
    try writer.writeInt(u32, version);
    try writer.writeRaw(&recipe.arithmetic.canonicalBytes());
    try writer.writeBlob(recipe.policy);
    return writer.finish();
}

pub fn decode(bytes: []const u8) !Recipe {
    comptime classify();
    var reader = try revision.record.Reader.init(bytes);
    if (try reader.readInt(u32) != version) return error.UnknownRecipeSchema;
    const arithmetic = try ArithmeticPolicy.fromCanonicalBytes(
        (try reader.readRaw(ArithmeticPolicy.canonical_len))[0..ArithmeticPolicy.canonical_len],
    );
    const policy = try reader.readBlob();
    if (!reader.atEnd()) return error.InvalidRecipe;
    return .{ .arithmetic = arithmetic, .policy = policy };
}

fn classify() void {
    revision.record.requireFields(Recipe, &.{ "arithmetic", "policy" });
    revision.record.requireFields(ArithmeticPolicy, &.{
        "exceptions_masked", "default_rounding",   "environment_observable",
        "subnormals",        "division",           "square_root",
        "f32_basic",         "f32_transcendental", "shader",
        "library",
    });
}

fn singleChanges() [single_change_count]ArithmeticPolicy {
    var changes: [single_change_count]ArithmeticPolicy = undefined;
    var count: usize = 0;
    const info = @typeInfo(ArithmeticPolicy).@"struct";
    inline for (info.field_names, info.field_types) |name, Field| {
        const default = @field(ArithmeticPolicy{}, name);
        switch (@typeInfo(Field)) {
            .bool => {
                changes[count] = .{};
                @field(changes[count], name) = !default;
                count += 1;
            },
            .@"enum" => inline for (comptime std.enums.values(Field)) |tag| {
                if (tag != default) {
                    changes[count] = .{};
                    @field(changes[count], name) = tag;
                    count += 1;
                }
            },
            else => comptime unreachable,
        }
    }
    std.debug.assert(count == single_change_count);
    return changes;
}

const single_change_count = blk: {
    var count: usize = 0;
    for (@typeInfo(ArithmeticPolicy).@"struct".field_types) |Field| switch (@typeInfo(Field)) {
        .bool => count += 1,
        .@"enum" => count += std.enums.values(Field).len - 1,
        else => unreachable,
    };
    break :blk count;
};
