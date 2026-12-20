const std = @import("std");
const choir = @import("choir");
const philox = @import("philox");

const ir = choir.ir;
const ArithDialect = choir.dialects.ArithDialect;
const address = philox.address;
const Value = *ir.Value;
const Error = error{ OutOfMemory, MalformedModule };

pub const Coordinates = address.Coordinates(Value);

pub const Words = struct {
    ctx: *ir.Context,
    block: *ir.Block,
    natural: ir.Type,
    real: ir.Type,
    emission: ?*@import("emission.zig").Emission = null,

    fn put(self: Words, made: anytype) Error!Value {
        const op = (made catch return Error.OutOfMemory).op;
        if (self.emission) |emission| return emission.place(self.block, op);
        errdefer op.erase();
        self.block.addOperation(op) catch return Error.OutOfMemory;
        return op.getResult(0) orelse Error.MalformedModule;
    }

    fn wide(self: Words, value: u64) Error!Value {
        return self.put(ArithDialect.ConstantOp.createInt(
            self.ctx,
            ir.Location.getUnknown(),
            self.natural,
            @bitCast(value),
        ));
    }

    fn low(self: Words, value: Value) Error!Value {
        return self.put(ArithDialect.AndOp.create(
            self.ctx,
            ir.Location.getUnknown(),
            value,
            try self.wide(std.math.maxInt(u32)),
        ));
    }

    pub fn constant(self: Words, value: u32) Error!Value {
        return self.wide(value);
    }

    pub fn add(self: Words, lhs: Value, rhs: Value) Error!Value {
        const loc = ir.Location.getUnknown();
        return self.low(try self.put(ArithDialect.AddOp.create(self.ctx, loc, lhs, rhs)));
    }

    pub fn xor(self: Words, lhs: Value, rhs: Value) Error!Value {
        const loc = ir.Location.getUnknown();
        return self.put(ArithDialect.XorOp.create(self.ctx, loc, lhs, rhs));
    }

    pub fn bitOr(self: Words, lhs: Value, rhs: Value) Error!Value {
        const loc = ir.Location.getUnknown();
        return self.put(ArithDialect.OrOp.create(self.ctx, loc, lhs, rhs));
    }

    pub fn shiftLeft(self: Words, value: Value, amount: u32) Error!Value {
        const loc = ir.Location.getUnknown();
        const by = try self.wide(amount);
        return self.low(try self.put(ArithDialect.ShlOp.create(self.ctx, loc, value, by)));
    }

    pub fn shiftRight(self: Words, value: Value, amount: u32) Error!Value {
        const loc = ir.Location.getUnknown();
        const by = try self.wide(amount);
        return self.put(ArithDialect.UshrOp.create(self.ctx, loc, value, by));
    }

    pub fn product(self: Words, lhs: Value, rhs: Value) Error![2]Value {
        const loc = ir.Location.getUnknown();
        const whole = try self.put(ArithDialect.MulOp.create(self.ctx, loc, lhs, rhs));
        const high = try self.shiftRight(whole, 32);
        return .{ high, try self.low(whole) };
    }

    pub fn words(
        self: Words,
        layout: *const address.Layout,
        key: [2]Value,
        coordinates: Coordinates,
    ) Error![philox.lanes]Value {
        return address.words(Value, self, layout, key, coordinates) catch |err| switch (err) {
            error.OutOfMemory => Error.OutOfMemory,
            else => Error.MalformedModule,
        };
    }

    pub fn uniform53(self: Words, lowWord: Value, highWord: Value) Error!Value {
        const loc = ir.Location.getUnknown();
        const by = try self.wide(32);
        const top = try self.put(ArithDialect.ShlOp.create(self.ctx, loc, highWord, by));
        const joined = try self.bitOr(top, lowWord);
        const is_f32 = self.real.eql(ArithDialect.getScalarType(self.ctx, .f32) catch return Error.OutOfMemory);
        const grid = try self.shiftRight(joined, if (is_f32) 40 else 11);
        const real = if (is_f32) blk: {
            const u32_ty = ArithDialect.getScalarType(self.ctx, .u32) catch return Error.OutOfMemory;
            const grid32 = try self.put(ArithDialect.CastOp.create(self.ctx, loc, grid, u32_ty));
            break :blk try self.put(ArithDialect.CastOp.create(self.ctx, loc, grid32, self.real));
        } else try self.put(ArithDialect.CastOp.create(self.ctx, loc, grid, self.real));
        const scale = try self.put(ArithDialect.ConstantOp.createFloat(
            self.ctx,
            loc,
            self.real,
            if (is_f32) 0x1p-24 else 0x1p-53,
        ));
        return self.put(ArithDialect.MulOp.create(self.ctx, loc, real, scale));
    }
};
