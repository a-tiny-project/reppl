//! Physical storage derived from an admitted capacity and actual type keys.
//! No serialized lane/byte count is accepted, and this owner allocates nothing.
//! The caller must admit the derived bytes before reserving any list record.

const std = @import("std");
const signature = @import("../signature.zig");
const Layout = @import("layout.zig").Layout;

/// Native addressing casts word offsets to i64; admission keeps that limit.
pub const max_capacity: u64 = std.math.maxInt(i64);
const PolicyError = error{
    ListCapacityLimitExceeded,
    ListInputBoundExceeded,
    ListElementNotCarried,
    ListPolicyMissing,
    ListPolicyMalformed,
};
pub const Error = signature.Error || PolicyError;

pub const Policy = struct {
    capacity: u64,
    input_bound: ?u64,

    /// Only signed raw declarations are read. Widths and growth come from IR.
    pub fn parse(program: *@import("choir").ir.Operation) Error!Policy {
        const capacity = (try declaration(program, "list_capacity")) orelse
            return error.ListPolicyMissing;
        return admit(capacity, try declaration(program, "list_input_bound"));
    }

    fn declaration(program: *@import("choir").ir.Operation, name: []const u8) Error!?u64 {
        if (program.getAttr(name) == null) return null;
        const attribute = program.getAttrAs(@import("choir").ir.Attribute.IntegerAttr, name) orelse
            return error.ListPolicyMalformed;
        const value = attribute.getValue();
        if (value < 0) return error.ListPolicyMalformed;
        return @intCast(value);
    }

    pub fn admit(capacity: u64, input_bound: ?u64) Error!Policy {
        if (capacity > max_capacity) {
            return signature.refuse(
                error.ListCapacityLimitExceeded,
                max_capacity,
                capacity - max_capacity,
            );
        }
        if (input_bound) |bound| {
            if (bound > capacity) {
                return signature.refuse(error.ListInputBoundExceeded, capacity, bound - capacity);
            }
        }
        std.debug.assert(capacity <= max_capacity);
        return .{ .capacity = capacity, .input_bound = input_bound };
    }

    /// Elements use existing scalar/product/sum/tensor lanes. Lists, arrows
    /// and thunks inside an element have no carried layout and are refused.
    pub fn record(self: Policy, element: []const u8) Error!Layout {
        std.debug.assert(self.capacity <= max_capacity);
        const carried = signature.layoutOf(element) catch |err| switch (err) {
            error.ResultTypeNotCarried, error.ListPolicyMissing => return error.ListElementNotCarried,
            else => return err,
        };
        return Layout.derive(self.capacity, carried.lanes);
    }

    /// Aggregate records concatenate in the existing wire order. A bounded
    /// type-node walk limits recursion/work independently of tensor extent.
    pub fn lanes(self: Policy, key: []const u8) Error!u64 {
        return (try signature.layoutWith(key, self.capacity)).lanes;
    }
};

pub fn elementOf(key: []const u8) signature.Error!?[]const u8 {
    if (key.len > signature.max_type_bytes) return error.TypeKeyTooLong;
    const prefix = "list(";
    if (!std.mem.startsWith(u8, key, prefix)) return null;
    if (key.len <= prefix.len + 1 or !std.mem.endsWith(u8, key, ")")) return error.MalformedModule;
    return key[prefix.len .. key.len - 1];
}
