const builtin = @import("builtin");

pub const supported = builtin.os.tag.isDarwin();

pub const Descriptor = extern struct {
    reserved: c_ulong = 0,
    size: c_ulong,
};

extern var _NSConcreteStackBlock: [32]?*anyopaque;

pub fn Literal(comptime Invoke: type) type {
    return extern struct {
        isa: ?*const anyopaque,
        flags: c_int = 0,
        reserved: c_int = 0,
        invoke: Invoke,
        descriptor: *const Descriptor,
        context: ?*anyopaque,

        const Self = @This();
        const descriptor_value: Descriptor = .{ .size = @sizeOf(Self) };

        pub fn init(invoke: Invoke, context: ?*anyopaque) Self {
            return .{
                .isa = if (comptime supported) @ptrCast(&_NSConcreteStackBlock) else null,
                .invoke = invoke,
                .descriptor = &descriptor_value,
                .context = context,
            };
        }

        pub fn contextOf(block: *const anyopaque) ?*anyopaque {
            const self: *const Self = @ptrCast(@alignCast(block));
            return self.context;
        }
    };
}

const Probe = Literal(*const fn (*const anyopaque) callconv(.c) void);
