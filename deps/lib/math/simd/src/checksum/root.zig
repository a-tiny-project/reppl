pub const crc = @import("crc.zig");
pub const adler = @import("adler.zig");

pub const Crc32 = crc.Crc32;
pub const Adler32 = adler.Adler32;
pub const sumBig32 = @import("word.zig").sumBig32;
