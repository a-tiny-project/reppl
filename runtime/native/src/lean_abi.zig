const std = @import("std");
const builtin = @import("builtin");

pub const word: usize = @sizeOf(usize);

comptime {
    if (@sizeOf(usize) != 8 or builtin.cpu.arch.endian() != .little) {
        @compileError("Lean 4.35.0 object layout requires 64-bit little-endian targets");
    }
}

pub const tag_array: u8 = 246;
pub const tag_scalar_array: u8 = 248;
pub const tag_string: u8 = 249;
pub const tag_external: u8 = 254;

pub const needs_tag: u8 = 0;
pub const needs_objects: u8 = 2;
pub const needs_scalar_bytes: usize = 16;
pub const needs_answer_lanes: usize = @as(usize, needs_objects) * word + 0;
pub const needs_workspace_bytes: usize = @as(usize, needs_objects) * word + 8;
pub const needs_data_words: usize = 0;
pub const needs_data_input_words: usize = 1;

pub const Header = extern struct {
    rc: i32 align(word),
    cs_sz: u16,
    other: u8,
    tag: u8,
};

pub const Value = enum(usize) {
    _,

    pub fn box(scalar: usize) Value {
        return @fromBackingInt((scalar << 1) | 1);
    }

    pub fn unbox(value: Value) usize {
        return @backingInt(value) >> 1;
    }

    pub fn isScalar(value: Value) bool {
        return (@backingInt(value) & 1) == 1;
    }

    pub fn fromHeader(header_ptr: *const Header) Value {
        return @fromBackingInt(@intFromPtr(header_ptr));
    }

    pub fn header(value: Value) *Header {
        return @ptrFromInt(@backingInt(value));
    }

    pub fn isExclusive(value: Value) bool {
        return !value.isScalar() and value.header().rc == 1;
    }
};

pub const Ctor = extern struct {
    header: Header,
};

pub const Array = extern struct {
    header: Header,
    size: usize,
    capacity: usize,
};

pub const ScalarArray = extern struct {
    header: Header,
    size: usize,
    capacity: usize,
};

pub const String = extern struct {
    header: Header,
    size: usize,
    capacity: usize,
    length: usize,
};

pub const External = extern struct {
    header: Header,
    class: *const Class,
    data: ?*anyopaque,

    pub const Class = extern struct {
        finalize: ?*const fn (?*anyopaque) callconv(.c) void,
        foreach: ?*const fn (?*anyopaque, Value) callconv(.c) void,
    };
};

extern fn lean_alloc_small_object_core(size: c_uint) callconv(.c) *Header;
extern fn lean_alloc_object(size: usize) callconv(.c) *Header;
extern fn lean_dec_ref_cold(header: *Header) callconv(.c) void;
extern fn lean_copy_sarray_nonlinear(value: Value, capacity: usize) callconv(.c) Value;
extern fn lean_register_external_class(
    finalize: ?*const fn (?*anyopaque) callconv(.c) void,
    foreach: ?*const fn (?*anyopaque, Value) callconv(.c) void,
) callconv(.c) *const External.Class;
extern fn lean_mk_string(bytes: [*:0]const u8) callconv(.c) Value;
extern fn lean_mk_string_from_bytes(bytes: [*]const u8, len: usize) callconv(.c) Value;
extern fn lean_mk_io_error_other_error(errnum: u32, details: Value) callconv(.c) Value;

pub fn registerExternalClass(
    finalize: ?*const fn (?*anyopaque) callconv(.c) void,
    foreach: ?*const fn (?*anyopaque, Value) callconv(.c) void,
) *const External.Class {
    return lean_register_external_class(finalize, foreach);
}

pub fn allocCtor(tag: u8, num_objs: u8, scalar_sz: usize) Value {
    const raw_sz = @sizeOf(Ctor) + @as(usize, num_objs) * word + scalar_sz;
    const aligned_sz = std.mem.alignForward(usize, raw_sz, word);
    const h = lean_alloc_small_object_core(@intCast(aligned_sz));
    if (aligned_sz > raw_sz) {
        const words: [*]usize = @ptrCast(@alignCast(h));
        words[(aligned_sz / word) - 1] = 0;
    }
    h.rc = 1;
    h.other = num_objs;
    h.tag = tag;
    return Value.fromHeader(h);
}

pub fn ctorSet(ctor: Value, index: usize, value: Value) void {
    const fields: [*]Value = @ptrCast(@alignCast(@as([*]Header, @ptrCast(ctor.header())) + 1));
    fields[index] = value;
}

pub fn ctorSetU64(ctor: Value, offset: usize, value: u64) void {
    const base: [*]u8 = @ptrCast(@as([*]Header, @ptrCast(ctor.header())) + 1);
    std.mem.writeInt(u64, base[offset..][0..8], value, .little);
}

pub fn boxU32(value: u32) Value {
    return Value.box(value);
}

pub fn boxU64(value: u64) Value {
    const boxed = allocCtor(0, 0, @sizeOf(u64));
    ctorSetU64(boxed, 0, value);
    return boxed;
}

pub fn allocArray(size: usize, capacity: usize) Value {
    const h = lean_alloc_object(@sizeOf(Array) + capacity * word);
    h.rc = 1;
    h.other = 0;
    h.tag = tag_array;
    const array: *Array = @ptrCast(@alignCast(h));
    array.size = size;
    array.capacity = capacity;
    return Value.fromHeader(h);
}

pub fn arrayValues(array: Value) []const Value {
    const data: *const Array = @ptrCast(@alignCast(array.header()));
    const items: [*]const Value = @ptrCast(@alignCast(@as([*]const Array, @ptrCast(data)) + 1));
    return items[0..data.size];
}

pub fn arraySetCore(array: Value, index: usize, value: Value) void {
    const items: [*]Value = @ptrCast(@alignCast(@as([*]Array, @ptrCast(@alignCast(array.header()))) + 1));
    items[index] = value;
}

pub fn allocScalarArray(elem_size: u8, size: usize, capacity: usize) Value {
    const h = lean_alloc_object(@sizeOf(ScalarArray) + @as(usize, elem_size) * capacity);
    h.rc = 1;
    h.other = elem_size;
    h.tag = tag_scalar_array;
    const array: *ScalarArray = @ptrCast(@alignCast(h));
    array.size = size;
    array.capacity = capacity;
    return Value.fromHeader(h);
}

pub fn sarrayData(array: Value) [*]align(word) u8 {
    const ptr: [*]align(word) ScalarArray = @ptrCast(@alignCast(array.header()));
    return @ptrCast(ptr + 1);
}

pub fn sarraySize(array: Value) usize {
    const ptr: *const ScalarArray = @ptrCast(@alignCast(array.header()));
    return ptr.size;
}

pub fn sarrayCapacity(array: Value) usize {
    const ptr: *const ScalarArray = @ptrCast(@alignCast(array.header()));
    return ptr.capacity;
}

pub fn sarraySetSize(array: Value, size: usize) void {
    const ptr: *ScalarArray = @ptrCast(@alignCast(array.header()));
    ptr.size = size;
}

pub fn sarrayBytes(array: Value) []u8 {
    return sarrayData(array)[0..sarraySize(array)];
}

pub fn sarrayWordsConst(array: Value) [*]const u64 {
    return @ptrCast(sarrayData(array));
}

pub fn sarrayWordsMut(array: Value) [*]u64 {
    return @ptrCast(sarrayData(array));
}

pub fn sarrayEnsureExclusive(array: Value) Value {
    if (array.isExclusive()) return array;
    return lean_copy_sarray_nonlinear(array, sarrayCapacity(array));
}

pub fn stringBytes(value: Value) []const u8 {
    const ptr: *const String = @ptrCast(@alignCast(value.header()));
    const base: [*]const u8 = @ptrCast(ptr);
    return base[@sizeOf(String)..][0 .. ptr.size - 1];
}

pub fn allocExternal(class: *const External.Class, data: ?*anyopaque) Value {
    const h = lean_alloc_small_object_core(@sizeOf(External));
    h.rc = 1;
    h.other = 0;
    h.tag = tag_external;
    const ext: *External = @ptrCast(@alignCast(h));
    ext.class = class;
    ext.data = data;
    return Value.fromHeader(h);
}

pub fn externalData(value: Value) ?*anyopaque {
    const ext: *const External = @ptrCast(@alignCast(value.header()));
    return ext.data;
}

pub fn decRef(value: Value) void {
    if (value.isScalar()) return;
    const h = value.header();
    if (h.rc > 1) {
        h.rc -= 1;
    } else if (h.rc != 0) {
        lean_dec_ref_cold(h);
    }
}

pub fn mkStringZ(text: [*:0]const u8) Value {
    return lean_mk_string(text);
}

pub fn mkString(bytes: []const u8) Value {
    return lean_mk_string_from_bytes(bytes.ptr, bytes.len);
}

pub fn mkPair(first: Value, second: Value) Value {
    const pair = allocCtor(0, 2, 0);
    ctorSet(pair, 0, first);
    ctorSet(pair, 1, second);
    return pair;
}

pub fn mkOptionNone() Value {
    return Value.box(0);
}

pub fn mkOptionSome(value: Value) Value {
    const some = allocCtor(1, 1, 0);
    ctorSet(some, 0, value);
    return some;
}

pub fn ioResultOk(value: Value) Value {
    const ok = allocCtor(0, 1, 0);
    ctorSet(ok, 0, value);
    return ok;
}

pub fn ioResultError(err: Value) Value {
    const fail = allocCtor(1, 1, 0);
    ctorSet(fail, 0, err);
    return fail;
}

pub fn otherError(code: u32, message: []const u8) Value {
    return lean_mk_io_error_other_error(code, mkString(message));
}

pub fn ioOtherError(code: u32, message: []const u8) Value {
    return ioResultError(otherError(code, message));
}
