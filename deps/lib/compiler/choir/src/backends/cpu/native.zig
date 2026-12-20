const builtin = @import("builtin");
const tldr_image = @import("tldr_image");

pub const Executable = struct {
    mapping: tldr_image.host.ExecutableMapping,

    pub fn reserve(bytes: usize) !Executable {
        const policy: tldr_image.host.ExecutablePolicy = if (builtin.os.tag == .linux) .linux else .macos_non_hardened;
        return .{ .mapping = try tldr_image.host.ExecutableMapping.init(.{ .code_bytes = @max(bytes, 4), .data_bytes = 0 }, policy) };
    }

    pub fn load(self: *Executable, code: []const u8) !void {
        try self.mapping.publish(&.{.{ .offset = 0, .bytes = code }}, &.{});
    }

    pub fn init(code: []const u8) !Executable {
        var exe = try reserve(code.len);
        errdefer exe.deinit();
        try exe.load(code);
        return exe;
    }

    pub fn deinit(self: *Executable) void {
        self.mapping.deinit();
    }

    pub fn address(self: *const Executable) usize {
        return self.mapping.callableAddress() catch unreachable;
    }

    pub fn as(self: *const Executable, comptime T: type) T {
        return @ptrFromInt(self.address());
    }

    pub fn at(self: *const Executable, comptime T: type, offset: usize) T {
        return @ptrFromInt(self.address() + offset);
    }
};
