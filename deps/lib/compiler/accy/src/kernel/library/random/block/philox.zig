const random = @import("../root.zig");
const philox = @import("philox");

const kernel = random.base.kernel;
const wordConstant = random.block.wordConstant;

pub const philox_lanes: u64 = philox.lanes;
pub const philox_default_rounds: u32 = 10;
pub const philox_max_rounds: u32 = 16;

comptime {
    if (philox_max_rounds != philox.max_rounds)
        @compileError("Accy's Philox profiles must fit the shared round bound");
}

pub fn philoxBlock(rounds: u32, counter: [4]u32, key: [2]u32) [4]u32 {
    return philox.scalar(rounds, counter, key);
}

pub fn philoxWords(
    k: anytype,
    rounds: u32,
    counter: kernel.Value,
    counter_fold: kernel.Value,
    seed_lo: kernel.Value,
    seed_hi: kernel.Value,
) ![philox_lanes]kernel.Value {
    const zero = try k.constantInt(.i32, 0);
    return philox.block(kernel.Value, Operations(@TypeOf(k)){ .builder = k }, rounds, .{
        counter, counter_fold, zero, zero,
    }, .{ seed_lo, seed_hi });
}

fn Operations(comptime Builder: type) type {
    return struct {
        builder: Builder,

        pub fn constant(self: @This(), value: u32) !kernel.Value {
            return wordConstant(self.builder, value);
        }

        pub fn add(self: @This(), lhs: kernel.Value, rhs: kernel.Value) !kernel.Value {
            return self.builder.add(lhs, rhs);
        }

        pub fn xor(self: @This(), lhs: kernel.Value, rhs: kernel.Value) !kernel.Value {
            return self.builder.xor(lhs, rhs);
        }

        pub fn product(self: @This(), lhs: kernel.Value, rhs: kernel.Value) ![2]kernel.Value {
            const high = try self.builder.umulhi(lhs, rhs);
            const low = try self.builder.mul(lhs, rhs);
            return .{ high, low };
        }
    };
}
