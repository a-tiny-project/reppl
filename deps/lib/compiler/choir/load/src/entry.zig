const std = @import("std");

pub const Observer = struct {
    on_call: ?*const fn () void = null,
    on_pointer: ?*const fn () void = null,
};

pub const Scope = struct {
    previous: ?*const Observer,

    pub fn deinit(self: Scope) void {
        current.store(self.previous, .release);
    }
};

var current: std.atomic.Value(?*const Observer) = .init(null);

pub fn pushObserver(observer: *const Observer) Scope {
    return .{ .previous = current.swap(observer, .acq_rel) };
}

pub inline fn calling() void {
    if (current.load(.acquire)) |observer| {
        if (observer.on_call) |hook| hook();
    }
}

pub inline fn lending() void {
    if (current.load(.acquire)) |observer| {
        if (observer.on_pointer) |hook| hook();
    }
}
