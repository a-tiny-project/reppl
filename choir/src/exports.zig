//! The symbols `ffi/church.c` links against.
//!
//! Keeping them in one comptime block means the ABI surface can be read in a
//! single place and compared with the shim's declarations, and it is what
//! makes the archive carry them: a `pub fn` in a file reached only as a
//! namespace is analyzed lazily, so nothing would be emitted without this.

const entry = @import("entry.zig");

comptime {
    @export(&entry.capacity, .{ .name = "reppl_church_capacity" });
    @export(&entry.roundTripBytes, .{ .name = "reppl_church_round_trip_bytes" });
    @export(&entry.compile, .{ .name = "reppl_church_compile" });
    @export(&entry.call, .{ .name = "reppl_church_call" });
    @export(&entry.needs, .{ .name = "reppl_church_needs" });
    @export(&entry.release, .{ .name = "reppl_church_release" });
    @export(&entry.reseed, .{ .name = "reppl_church_reseed" });
    @export(&entry.check, .{ .name = "reppl_church_check" });
}
