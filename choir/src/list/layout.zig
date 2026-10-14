//! One length word followed by capacity many fixed-width element records.
//! Products concatenate their existing element lanes. The caller supplies the
//! element width after rejecting nested lists, functions and thunks.
//!
//! This owner allocates no memory. Its checked byte count is the capacity claim
//! a caller must admit before reserving a record. Active copies pay for the
//! length and active elements, rather than clearing the inactive capacity.

const std = @import("std");
const signature = @import("../root.zig").signature;

pub const Layout = struct {
    capacity: u64,
    element_lanes: u64,
    lanes: u64,
    bytes: u64,

    pub const Error = signature.Error || error{InvalidLength};

    /// Derive all reserved counts with checked u64 arithmetic, at admission.
    /// A zero-width element (unit) still needs a length word.
    pub fn derive(capacity: u64, element_lanes: u64) signature.Error!Layout {
        const lanes = try signature.total(1, try signature.product(capacity, element_lanes));
        const bytes = try signature.bytesOf(lanes);
        std.debug.assert(lanes >= 1);
        std.debug.assert(bytes >= @sizeOf(u64));
        return .{
            .capacity = capacity,
            .element_lanes = element_lanes,
            .lanes = lanes,
            .bytes = bytes,
        };
    }

    /// The live extent to copy, including the length. A raw argument's length
    /// must be checked before its value is used to form a source slice.
    pub fn activeBytes(self: Layout, length: u64) Error!u64 {
        if (length > self.capacity) return error.InvalidLength;
        const lanes = try signature.total(1, try signature.product(length, self.element_lanes));
        const bytes = try signature.bytesOf(lanes);
        std.debug.assert(lanes <= self.lanes);
        std.debug.assert(bytes <= self.bytes);
        return bytes;
    }
};
