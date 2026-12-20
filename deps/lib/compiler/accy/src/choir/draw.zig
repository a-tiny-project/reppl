const std = @import("std");
const gpu_abi = @import("gpu_abi");
const philox = @import("philox");
const ir = @import("choir").ir;
const semantic = @import("semantic.zig");

const address = philox.address;
const Value = *ir.Value;

pub const Coordinates = address.Coordinates(Value);

pub const Draws = struct {
    builder: *semantic.Builder,
    function: *semantic.FunctionBuilder,
    dims: []const i64,

    fn splat(self: Draws, dtype: gpu_abi.DType, bytes: []const u8) !Value {
        const held = try self.function.constant(try self.builder.tensor(dtype, &.{}), bytes);
        if (self.dims.len == 0) return held;
        return self.function.broadcast(held, try self.builder.tensor(dtype, self.dims), self.dims);
    }

    pub fn constant(self: Draws, value: u32) !Value {
        return self.splat(.u32, &@as([4]u8, @bitCast(value)));
    }

    pub fn add(self: Draws, lhs: Value, rhs: Value) !Value {
        return self.function.add(lhs, rhs);
    }

    pub fn xor(self: Draws, lhs: Value, rhs: Value) !Value {
        return self.function.xor(lhs, rhs);
    }

    pub fn bitOr(self: Draws, lhs: Value, rhs: Value) !Value {
        return self.function.or_(lhs, rhs);
    }

    pub fn shiftLeft(self: Draws, value: Value, amount: u32) !Value {
        return self.function.shl(value, try self.constant(amount));
    }

    pub fn shiftRight(self: Draws, value: Value, amount: u32) !Value {
        return self.function.ushr(value, try self.constant(amount));
    }

    pub fn product(self: Draws, lhs: Value, rhs: Value) ![2]Value {
        const high = try self.function.umulhi(lhs, rhs);
        const low = try self.function.mul(lhs, rhs);
        return .{ high, low };
    }

    pub fn words(
        self: Draws,
        layout: *const address.Layout,
        key: [2]Value,
        coordinates: Coordinates,
    ) ![philox.lanes]Value {
        return address.words(Value, self, layout, key, coordinates);
    }

    pub fn word64(self: Draws, low: Value, high: Value) !Value {
        const wide_type = try self.builder.tensor(.u64, self.dims);
        const low_wide = try self.function.convert(low, wide_type, .u64);
        const high_wide = try self.function.convert(high, wide_type, .u64);
        const shift_high = try self.splat(.u64, &@as([8]u8, @bitCast(@as(u64, 32))));
        return self.function.or_(try self.function.shl(high_wide, shift_high), low_wide);
    }

    pub fn uniform53(self: Draws, low: Value, high: Value) !Value {
        const real_type = try self.builder.tensor(.f64, self.dims);
        const shift_grid = try self.splat(.u64, &@as([8]u8, @bitCast(@as(u64, 11))));
        const grid = try self.function.ushr(try self.word64(low, high), shift_grid);
        const real = try self.function.convert(grid, real_type, .f64);
        const scale = try self.splat(.f64, &@as([8]u8, @bitCast(@as(f64, 0x1p-53))));
        return self.function.mul(real, scale);
    }

    pub fn uniform24(self: Draws, low: Value, high: Value) !Value {
        const real_type = try self.builder.tensor(.f32, self.dims);
        const shift_grid = try self.splat(.u64, &@as([8]u8, @bitCast(@as(u64, 40))));
        const grid = try self.function.ushr(try self.word64(low, high), shift_grid);
        const real = try self.function.convert(grid, real_type, .f32);
        const scale = try self.splat(.f32, &@as([4]u8, @bitCast(@as(f32, 0x1p-24))));
        return self.function.mul(real, scale);
    }

    pub fn gaussianF32(self: Draws, drawn: [philox.lanes]Value) ![2]Value {
        const sample1_raw = try self.uniform24(drawn[0], drawn[1]);
        const sample2 = try self.uniform24(drawn[2], drawn[3]);
        const half_step = try self.splat(.f32, &@as([4]u8, @bitCast(@as(f32, 0x1p-25))));
        const sample1 = try self.function.add(sample1_raw, half_step);
        const neg_two = try self.splat(.f32, &@as([4]u8, @bitCast(@as(f32, -2.0))));
        const radius = try self.function.sqrt(try self.function.mul(neg_two, try self.function.log(sample1)));
        const two_pi = try self.splat(.f32, &@as([4]u8, @bitCast(@as(f32, 2.0 * std.math.pi))));
        const theta = try self.function.mul(two_pi, sample2);
        return .{
            try self.function.mul(radius, try self.function.cos(theta)),
            try self.function.mul(radius, try self.function.sin(theta)),
        };
    }
};
