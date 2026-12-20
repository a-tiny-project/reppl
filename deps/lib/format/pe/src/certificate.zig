const std = @import("std");
const image_module = @import("image.zig");
const model = @import("model.zig");
const raw = @import("raw.zig");

const Certificate = model.Certificate;
const Error = model.Error;
const Image = image_module.Image;

const entry_header_bytes: usize = 8;
const entry_alignment: usize = 8;

pub const Certificates = struct {
    bytes: []const u8,
    position: usize = 0,

    pub fn next(self: *Certificates) Error!?Certificate {
        if (self.position >= self.bytes.len) return null;
        const rest = self.bytes[self.position..];
        if (rest.len < entry_header_bytes) return error.BadCertificate;
        const length = raw.read32(rest, 0);
        if (length < entry_header_bytes or length > rest.len) return error.BadCertificate;
        self.position += std.mem.alignForward(usize, length, entry_alignment);
        return .{
            .revision = raw.read16(rest, 4),
            .kind = @fromBackingInt(raw.read16(rest, 6)),
            .bytes = rest[entry_header_bytes..length],
        };
    }
};

pub fn certificates(image: *const Image) Error!Certificates {
    const directory = image.directory(.certificates);
    if (directory.size == 0) return .{ .bytes = &.{} };
    if (!raw.within(image.bytes, directory.address, directory.size)) return error.BadDirectory;
    return .{ .bytes = image.bytes[directory.address..][0..directory.size] };
}
