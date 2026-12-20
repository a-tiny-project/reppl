const std = @import("std");
const builtin = @import("builtin");

pub const Class = *opaque {};
pub const Ivar = *opaque {};
pub const Protocol = *opaque {};
pub const SEL = *opaque {};
pub const Id = *anyopaque;
pub const BOOL = boolType(builtin.cpu.arch);

pub const nil: ?Id = null;

extern fn objc_getClass(name: [*:0]const u8) ?Class;
extern fn objc_allocateClassPair(
    superclass: Class,
    name: [*:0]const u8,
    extra_bytes: usize,
) ?Class;
extern fn objc_registerClassPair(class_value: Class) void;
extern fn objc_disposeClassPair(class_value: Class) void;
extern fn class_addIvar(
    class_value: Class,
    name: [*:0]const u8,
    size: usize,
    alignment: u8,
    types: ?[*:0]const u8,
) BOOL;
extern fn objc_getProtocol(name: [*:0]const u8) ?Protocol;
extern fn class_addProtocol(class_value: Class, protocol: Protocol) BOOL;
extern fn class_addMethod(
    class_value: Class,
    operation: SEL,
    implementation: *const anyopaque,
    types: [*:0]const u8,
) BOOL;
extern fn object_setInstanceVariable(
    object: Id,
    name: [*:0]const u8,
    value: ?*anyopaque,
) ?Ivar;
extern fn object_getInstanceVariable(
    object: Id,
    name: [*:0]const u8,
    value: *?*anyopaque,
) ?Ivar;
extern fn sel_registerName(name: [*:0]const u8) SEL;
extern fn objc_msgSend() void;
extern fn objc_msgSend_stret() void;
extern fn objc_autoreleasePoolPush() *anyopaque;
extern fn objc_autoreleasePoolPop(context: *anyopaque) void;

pub const AutoreleasePool = struct {
    context: *anyopaque,

    pub fn init() AutoreleasePool {
        return .{ .context = objc_autoreleasePoolPush() };
    }

    pub fn deinit(self: *AutoreleasePool) void {
        objc_autoreleasePoolPop(self.context);
        self.* = undefined;
    }
};

pub fn lookupClass(name: [*:0]const u8) ?Class {
    return objc_getClass(name);
}

pub fn class(name: [*:0]const u8) ?Id {
    return @ptrCast(lookupClass(name) orelse return null);
}

pub fn allocateClassPair(superclass: Class, name: [*:0]const u8) ?Class {
    return objc_allocateClassPair(superclass, name, 0);
}

pub fn registerClassPair(class_value: Class) void {
    objc_registerClassPair(class_value);
}

pub fn disposeClassPair(class_value: Class) void {
    objc_disposeClassPair(class_value);
}

pub fn addPointerIvar(class_value: Class, name: [*:0]const u8) bool {
    const pointer_alignment: u8 = @intCast(@ctz(@as(usize, @alignOf(*anyopaque))));
    return isTrue(class_addIvar(
        class_value,
        name,
        @sizeOf(*anyopaque),
        pointer_alignment,
        "^v",
    ));
}

pub fn addMethod(
    class_value: Class,
    operation: SEL,
    implementation: *const anyopaque,
    types: [*:0]const u8,
) bool {
    return isTrue(class_addMethod(class_value, operation, implementation, types));
}

pub fn addProtocol(class_value: Class, name: [*:0]const u8) bool {
    const protocol = objc_getProtocol(name) orelse return false;
    return isTrue(class_addProtocol(class_value, protocol));
}

pub fn setInstancePointer(
    object: Id,
    name: [*:0]const u8,
    value: ?*anyopaque,
) bool {
    return object_setInstanceVariable(object, name, value) != null;
}

pub fn instancePointer(object: Id, name: [*:0]const u8) ?*anyopaque {
    var value: ?*anyopaque = null;
    _ = object_getInstanceVariable(object, name, &value) orelse return null;
    return value;
}

pub fn selector(name: [*:0]const u8) SEL {
    return sel_registerName(name);
}

pub fn boolean(value: bool) BOOL {
    return booleanFor(builtin.cpu.arch, value);
}

pub fn isTrue(value: BOOL) bool {
    return isTrueFor(builtin.cpu.arch, value);
}

pub fn retain(target: anytype) @TypeOf(target) {
    const retained = send(Id, @ptrCast(target), selector("retain"), .{});
    return @ptrCast(retained);
}

pub fn release(target: anytype) void {
    send(void, @ptrCast(target), selector("release"), .{});
}

pub fn respondsTo(target: Id, operation: SEL) bool {
    return isTrue(send(BOOL, target, selector("respondsToSelector:"), .{operation}));
}

pub fn send(comptime Return: type, target: Id, operation: SEL, arguments: anytype) Return {
    return dispatch(Return, entryForReturn(Return, builtin.cpu.arch), target, operation, arguments);
}

const Entry = enum {
    message,
    structure,
};

fn dispatch(
    comptime Return: type,
    comptime entry_kind: Entry,
    target: Id,
    operation: SEL,
    arguments: anytype,
) Return {
    const entry = if (comptime entry_kind == .structure)
        &objc_msgSend_stret
    else
        &objc_msgSend;
    const implementation: *const message(Return, @TypeOf(arguments)) = @ptrCast(entry);
    return @call(.auto, implementation, .{ target, operation } ++ arguments);
}

fn boolType(comptime arch: std.Target.Cpu.Arch) type {
    return switch (arch) {
        .aarch64 => bool,
        else => i8,
    };
}

fn booleanFor(comptime arch: std.Target.Cpu.Arch, value: bool) boolType(arch) {
    return switch (arch) {
        .aarch64 => value,
        else => @intFromBool(value),
    };
}

fn isTrueFor(comptime arch: std.Target.Cpu.Arch, value: boolType(arch)) bool {
    return switch (arch) {
        .aarch64 => value,
        else => value != 0,
    };
}

fn entryForReturn(comptime Return: type, comptime arch: std.Target.Cpu.Arch) Entry {
    return switch (@typeInfo(Return)) {
        .@"struct" => if (comptime supportedAggregateReturn(Return))
            if (arch == .x86_64 and @sizeOf(Return) > 16) .structure else .message
        else
            @compileError("Objective-C aggregate returns support only non-empty extern structures of 64-bit fields"),
        else => .message,
    };
}

fn supportedAggregateReturn(comptime Aggregate: type) bool {
    const aggregate = switch (@typeInfo(Aggregate)) {
        .@"struct" => |info| info,
        else => return false,
    };
    if (aggregate.layout != .@"extern" or aggregate.field_types.len == 0) return false;
    inline for (aggregate.field_types) |field_type| {
        switch (@typeInfo(field_type)) {
            .float => if (field_type != f64) return false,
            .int => |int| if (int.bits != 64) return false,
            .@"struct" => if (!supportedAggregateReturn(field_type)) return false,
            else => return false,
        }
    }
    return true;
}

const max_message_arguments = 12;

fn message(comptime Return: type, comptime Arguments: type) type {
    const argument_types = @typeInfo(Arguments).@"struct".field_types;
    if (argument_types.len > max_message_arguments) {
        @compileError("Objective-C messages support at most twelve explicit arguments");
    }
    var parameter_types: [argument_types.len + 2]type = undefined;
    parameter_types[0] = Id;
    parameter_types[1] = SEL;
    for (argument_types, parameter_types[2..]) |argument_type, *parameter_type| {
        parameter_type.* = argument_type;
    }
    return @Fn(&parameter_types, &@splat(.{}), Return, .{ .@"callconv" = .c });
}

const ObjectiveCPointFixture = extern struct {
    x: f64,
    y: f64,
};

const ObjectiveCRectFixture = extern struct {
    origin: ObjectiveCPointFixture,
    size: ObjectiveCPointFixture,
};

const ObjectiveCIntegerPairFixture = extern struct {
    x: u64,
    y: u64,
};

const ObjectiveCIntegerTripleFixture = extern struct {
    x: u64,
    y: i64,
    z: u64,
};

const ObjectiveCNarrowPairFixture = extern struct {
    x: u32,
    y: u32,
};

const ObjectiveCNativePointFixture = struct {
    x: f64,
    y: f64,
};
