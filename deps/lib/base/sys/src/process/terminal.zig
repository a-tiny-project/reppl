const std = @import("std");
const builtin = @import("builtin");

const capabilities = @import("../rt/capabilities.zig");
const env = @import("env.zig");
const fd = @import("../fs/fd.zig");
const ioccom = @import("../rt/ioccom.zig");
const posix = std.posix;

const get_window_size: u32 = if (builtin.os.tag.isDarwin())
    ioccom.read('t', 104, @sizeOf(posix.winsize))
else
    ioccom.code(posix.T.IOCGWINSZ);

const set_window_size: u32 = if (builtin.os.tag.isDarwin())
    ioccom.write('t', 103, @sizeOf(posix.winsize))
else
    ioccom.code(posix.T.IOCSWINSZ);

comptime {
    if (builtin.os.tag.isDarwin()) {
        std.debug.assert(get_window_size == ioccom.code(posix.T.IOCGWINSZ));
    }
}

pub const required_capabilities = capabilities.host(&.{ .descriptors, .environment, .terminal });

pub const Size = struct {
    rows: u16,
    cols: u16,
    x_pixel: u16,
    y_pixel: u16,
};

pub const Attributes = posix.termios;
pub const AttributeAction = posix.TCSA;
pub const AttributeQueryError = posix.TermiosGetError || error{UnsupportedPlatform};
pub const AttributeApplyError = posix.TermiosSetError || error{UnsupportedPlatform};
pub const SizeError = error{ UnsupportedPlatform, QueryFailed, ApplyFailed };

pub fn querySize(file: std.Io.File) ?Size {
    return queryDescriptorSize(file.handle);
}

pub fn isTty(file: std.Io.File) bool {
    if (file.isTty(std.Options.debug_io) catch false) return true;
    return isDescriptorTty(file.handle);
}

pub fn isDescriptorTty(descriptor: fd.Descriptor) bool {
    if (comptime !supportsPosixTerminalIo()) return false;
    _ = getAttributes(descriptor) catch return false;
    return true;
}

pub fn queryDescriptorSize(descriptor: fd.Descriptor) ?Size {
    if (!supportsPosixTerminalIo()) return null;

    var winsize: posix.winsize = .{
        .row = 0,
        .col = 0,
        .xpixel = 0,
        .ypixel = 0,
    };
    if (ioccom.ioctl(descriptor, get_window_size, @intFromPtr(&winsize)) != .SUCCESS) return null;

    return .{
        .rows = winsize.row,
        .cols = winsize.col,
        .x_pixel = winsize.xpixel,
        .y_pixel = winsize.ypixel,
    };
}

pub fn setDescriptorSize(descriptor: fd.Descriptor, size: Size) SizeError!void {
    if (!supportsPosixTerminalIo()) return error.UnsupportedPlatform;
    var winsize = posix.winsize{
        .row = size.rows,
        .col = size.cols,
        .xpixel = size.x_pixel,
        .ypixel = size.y_pixel,
    };
    if (ioccom.ioctl(descriptor, set_window_size, @intFromPtr(&winsize)) != .SUCCESS) return error.ApplyFailed;
}

pub fn getAttributes(descriptor: fd.Descriptor) AttributeQueryError!Attributes {
    if (!supportsPosixTerminalIo()) return error.UnsupportedPlatform;
    if (comptime builtin.os.tag == .linux) {
        var attributes: Attributes = undefined;
        try getAttributesLinuxInto(descriptor, &attributes);
        return attributes;
    }
    return posix.tcgetattr(descriptor);
}

pub fn setAttributes(
    descriptor: fd.Descriptor,
    action: AttributeAction,
    attributes: Attributes,
) AttributeApplyError!void {
    if (!supportsPosixTerminalIo()) return error.UnsupportedPlatform;
    if (comptime builtin.os.tag == .linux) {
        return setAttributesLinux(descriptor, action, attributes);
    }
    return posix.tcsetattr(descriptor, action, attributes);
}

fn getAttributesLinuxInto(descriptor: fd.Descriptor, attributes: *Attributes) AttributeQueryError!void {
    attributes.* = std.mem.zeroes(Attributes);
    while (true) {
        switch (ioccom.ioctl(
            descriptor,
            ioccom.code(std.os.linux.T.CGETS),
            @intFromPtr(attributes),
        )) {
            .SUCCESS => return,
            .INTR => continue,
            .NOTTY => return error.NotATerminal,
            else => |err| return posix.unexpectedErrno(err),
        }
    }
}

fn setAttributesLinux(
    descriptor: fd.Descriptor,
    action: AttributeAction,
    attributes: Attributes,
) AttributeApplyError!void {
    const request: u32 = switch (action) {
        .NOW => ioccom.code(std.os.linux.T.CSETS),
        .DRAIN => ioccom.code(std.os.linux.T.CSETSW),
        .FLUSH => ioccom.code(std.os.linux.T.CSETSF),
        _ => return error.Unexpected,
    };
    while (true) {
        switch (ioccom.ioctl(descriptor, request, @intFromPtr(&attributes))) {
            .SUCCESS => return,
            .INTR => continue,
            .NOTTY => return error.NotATerminal,
            .IO => return error.ProcessOrphaned,
            else => |err| return posix.unexpectedErrno(err),
        }
    }
}

pub fn setReadTiming(
    attributes: *Attributes,
    minimum_bytes: u8,
    timeout_deciseconds: u8,
) void {
    attributes.cc[@backingInt(posix.V.MIN)] = minimum_bytes;
    attributes.cc[@backingInt(posix.V.TIME)] = timeout_deciseconds;
}

pub fn readMinimumBytes(attributes: Attributes) u8 {
    const index = @backingInt(posix.V.MIN);
    std.debug.assert(index < attributes.cc.len);
    return attributes.cc[index];
}

pub const KeyboardInterruptError = error{
    UnsupportedPlatform,
    QueryFailed,
    ApplyFailed,
};

pub fn enableKeyboardInterrupt(descriptor: fd.Descriptor) KeyboardInterruptError!void {
    if (!supportsPosixTerminalIo()) return error.UnsupportedPlatform;

    var raw = getAttributes(descriptor) catch return error.QueryFailed;
    raw.lflag.ISIG = true;
    setAttributes(descriptor, .FLUSH, raw) catch return error.ApplyFailed;
}

pub fn columnsFromEnvironment() ?usize {
    if (!supportsPosixTerminalEnvironment()) return null;
    const text = env.getConstant("COLUMNS") orelse return null;
    return std.fmt.parseInt(usize, text, 10) catch null;
}

pub fn capabilityEnvironmentValue(comptime key: []const u8) ?[]const u8 {
    if (!supportsPosixTerminalEnvironment()) return null;
    return env.getConstant(key);
}

fn supportsPosixTerminalIo() bool {
    return switch (builtin.os.tag) {
        .windows, .wasi => false,
        else => true,
    };
}

fn supportsPosixTerminalEnvironment() bool {
    return switch (builtin.os.tag) {
        .windows, .wasi => false,
        else => true,
    };
}
