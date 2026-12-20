const Value = @import("accy_kernel_model").Value;
const DType = @import("gpu_abi").DType;

pub fn nonzeroIndex(builder: anytype, value: Value) !Value {
    if (value.literalInt()) |literal| return if (literal != 0) value else builder.constantIndex(1);
    const zero = try builder.constantIndex(0);
    const one = try builder.constantIndex(1);
    return builder.select(try builder.compare(.ne, value, zero), value, one);
}

pub fn quotientIndex(builder: anytype, value: Value, divisor: Value) !Value {
    if (isLiteral(divisor, 1)) return value;
    return builder.div(value, try nonzeroIndex(builder, divisor));
}

pub fn remainderIndex(builder: anytype, value: Value, quotient: Value, divisor: Value) !Value {
    if (isLiteral(divisor, 1)) return builder.constantIndex(0);
    return builder.sub(value, try productIndex(builder, quotient, divisor));
}

pub fn productIndex(builder: anytype, value: Value, factor: Value) !Value {
    if (isLiteral(factor, 1)) return value;
    if (isLiteral(value, 1)) return factor;
    return builder.mul(value, factor);
}

pub fn sumIndex(builder: anytype, value: Value, addend: Value) !Value {
    if (isLiteral(addend, 0)) return value;
    if (isLiteral(value, 0)) return addend;
    return builder.add(value, addend);
}

fn isLiteral(value: Value, expected: i64) bool {
    const literal = value.literalInt() orelse return false;
    return literal == expected;
}

pub fn shift32(builder: anytype, value: Value) !Value {
    const zero = try builder.constantInt(.i32, 0);
    const width = try builder.constantInt(.i32, 32);
    return builder.select(try builder.compare(.ult, value, width), value, zero);
}

pub fn integer32(builder: anytype, value: Value, comptime dtype: DType) !Value {
    const signed = dtype == .i32;
    if (!signed and dtype != .u32) @compileError("integer32 requires i32 or u32");
    const zero = try builder.constantFloat(.f32, 0);
    const lo = try builder.constantFloat(.f32, if (signed) -2147483648 else 0);
    const hi = try builder.constantFloat(.f32, if (signed) 2147483648 else 4294967296);
    const valid = try builder.and_(
        try builder.compare(.ge, value, lo),
        try builder.compare(.lt, value, hi),
    );
    return builder.select(valid, value, zero);
}
