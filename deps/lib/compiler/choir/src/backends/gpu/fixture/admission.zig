const std = @import("std");
pub fn unavailable(err: anyerror, refusal: @import("gpu_abi").Refusal) anyerror {
    if (err == error.CapabilityMismatch and refusal.subject == .name) {
        inline for (.{ "unqualified.same_sign_flush", "unqualified.shader_operation" }) |name| {
            if (std.mem.eql(u8, refusal.subject.name.slice(), name)) return error.SkipZigTest;
        }
    }
    return err;
}

pub fn expectAvailableError(expected: anyerror, actual: anytype) !void {
    if (actual) |_| {} else |err| if (err == error.SkipZigTest) return err;
    try std.testing.expectError(expected, actual);
}
