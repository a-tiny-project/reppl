pub const CGFloat = f64;
pub const ColorSpace = *opaque {};
pub const Event = *opaque {};
pub const EventFlags = u64;
pub const EventType = u32;
pub const MouseButton = u32;
pub const DisplayId = u32;
pub const Point = extern struct {
    x: CGFloat,
    y: CGFloat,
};
pub const Size = extern struct {
    width: CGFloat,
    height: CGFloat,
};

pub const event_left_mouse_down: EventType = 1;
pub const event_left_mouse_up: EventType = 2;
pub const event_right_mouse_down: EventType = 3;
pub const event_right_mouse_up: EventType = 4;
pub const event_other_mouse_down: EventType = 25;
pub const event_other_mouse_up: EventType = 26;
pub const event_other_mouse_dragged: EventType = 27;
const keyboard_event_autorepeat: u32 = 8;

extern fn CFRelease(value: *const anyopaque) void;
extern fn CGColorSpaceCreateWithName(name: *const anyopaque) ?ColorSpace;
extern const kCGColorSpaceSRGB: *const anyopaque;
extern fn CFEqual(left: *const anyopaque, right: *const anyopaque) bool;
extern fn CGColorSpaceRelease(space: ColorSpace) void;
extern fn CGEventCreateKeyboardEvent(
    source: ?*const anyopaque,
    virtual_key: u16,
    key_down: bool,
) ?Event;
extern fn CGEventCreateMouseEvent(
    source: ?*const anyopaque,
    mouse_type: EventType,
    mouse_cursor_position: Point,
    mouse_button: MouseButton,
) ?Event;
extern fn CGEventSetFlags(event: ?Event, flags: EventFlags) void;
extern fn CGDisplayScreenSize(display: DisplayId) Size;
extern fn CGEventSetIntegerValueField(event: ?Event, field: u32, value: i64) void;

pub fn createSrgbColorSpace() ?ColorSpace {
    return CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
}

pub fn sameColorSpace(left: ColorSpace, right: ColorSpace) bool {
    return CFEqual(left, right);
}

pub fn releaseColorSpace(space: ColorSpace) void {
    CGColorSpaceRelease(space);
}

pub fn createKeyboardEvent(virtual_key: u16, key_down: bool) ?Event {
    return CGEventCreateKeyboardEvent(null, virtual_key, key_down);
}

pub fn createMouseEvent(
    event_type: EventType,
    position: Point,
    button: MouseButton,
) ?Event {
    return CGEventCreateMouseEvent(null, event_type, position, button);
}

pub fn setKeyboardEventFlags(event: Event, flags: EventFlags) void {
    CGEventSetFlags(event, flags);
}

pub fn setKeyboardEventRepeated(event: Event, repeated: bool) void {
    CGEventSetIntegerValueField(event, keyboard_event_autorepeat, @intFromBool(repeated));
}

pub fn releaseEvent(event: Event) void {
    CFRelease(event);
}

pub fn displayScreenSize(display: DisplayId) Size {
    return CGDisplayScreenSize(display);
}
