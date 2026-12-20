const std = @import("std");

pub const Object = *opaque {};

extern fn xpc_dictionary_create(keys: ?[*]const [*:0]const u8, values: ?[*]const Object, count: usize) ?Object;
extern fn xpc_dictionary_set_uint64(dictionary: Object, key: [*:0]const u8, value: u64) void;
extern fn xpc_dictionary_set_bool(dictionary: Object, key: [*:0]const u8, value: bool) void;
extern fn xpc_dictionary_set_string(dictionary: Object, key: [*:0]const u8, value: [*:0]const u8) void;
extern fn xpc_dictionary_set_uuid(dictionary: Object, key: [*:0]const u8, value: *const [16]u8) void;
extern fn xpc_dictionary_get_uint64(dictionary: Object, key: [*:0]const u8) u64;
extern fn xpc_dictionary_get_string(dictionary: Object, key: [*:0]const u8) ?[*:0]const u8;
extern fn xpc_dictionary_get_uuid(dictionary: Object, key: [*:0]const u8) ?*const [16]u8;
extern fn xpc_release(object: Object) void;

pub fn dictionary() ?Object {
    return xpc_dictionary_create(null, null, 0);
}

pub fn release(object: Object) void {
    xpc_release(object);
}

pub fn setUnsigned(object: Object, key: [*:0]const u8, value: u64) void {
    xpc_dictionary_set_uint64(object, key, value);
}

pub fn setBool(object: Object, key: [*:0]const u8, value: bool) void {
    xpc_dictionary_set_bool(object, key, value);
}

pub fn setString(object: Object, key: [*:0]const u8, value: [*:0]const u8) void {
    xpc_dictionary_set_string(object, key, value);
}

pub fn setUuid(object: Object, key: [*:0]const u8, value: *const [16]u8) void {
    xpc_dictionary_set_uuid(object, key, value);
}

pub fn unsigned(object: Object, key: [*:0]const u8) u64 {
    return xpc_dictionary_get_uint64(object, key);
}

pub fn string(object: Object, key: [*:0]const u8) ?[:0]const u8 {
    return std.mem.span(xpc_dictionary_get_string(object, key) orelse return null);
}

pub fn uuid(object: Object, key: [*:0]const u8) ?[16]u8 {
    return (xpc_dictionary_get_uuid(object, key) orelse return null).*;
}
