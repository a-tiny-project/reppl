const std = @import("std");

pub const Bound = enum {
    parameters,

    pub fn counts(self: Bound) []const u8 {
        return switch (self) {
            .parameters => "parameters one function takes",
        };
    }
};

pub const Bounds = struct {
    parameters: ?u64,

    comptime {
        const fields = @typeInfo(Bounds).@"struct".field_names;
        const tags = @typeInfo(Bound).@"enum".field_names;
        if (fields.len != tags.len) @compileError("Bounds holds a field per Bound and no more");
        for (tags, fields) |tag, field| {
            if (!std.mem.eql(u8, tag, field))
                @compileError("Bounds." ++ field ++ " is not Bound." ++ tag);
        }
    }

    pub const none: Bounds = .{
        .parameters = 0,
    };

    pub fn limit(self: Bounds, bound: Bound) ?u64 {
        return switch (bound) {
            inline else => |tag| @field(self, @tagName(tag)),
        };
    }
};
