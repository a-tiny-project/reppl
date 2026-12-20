const std = @import("std");
const capabilities = @import("../rt/capabilities.zig");

pub const required_capabilities = capabilities.noLibc(&.{.standard_streams});

pub const File = std.Io.File;

pub const Stream = struct {
    file: File,

    pub fn writer(stream: Stream, io: std.Io, buffer: []u8) File.Writer {
        return .initStreaming(stream.file, io, buffer);
    }

    pub fn reader(stream: Stream, io: std.Io, buffer: []u8) File.Reader {
        return .initStreaming(stream.file, io, buffer);
    }
};

pub fn debugIo() std.Io {
    return std.Options.debug_io;
}

pub fn stdin() Stream {
    return .{ .file = .stdin() };
}

pub fn stdout() Stream {
    return .{ .file = .stdout() };
}

pub fn stderr() Stream {
    return .{ .file = .stderr() };
}
