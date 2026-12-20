const std = @import("std");
const schema = @import("root.zig");

pub const ValidateError = error{MalformedResource};
pub const Validate = *const fn ([]const u8) ValidateError!void;
pub const Print = *const fn ([]const u8, *std.Io.Writer) std.Io.Writer.Error!void;

pub const Hooks = struct {
    validate: Validate,
    print: Print,
};

pub const Schema = struct {
    identity: schema.Identity,
    validate: Validate,
    print: Print,
};

pub const Schemas = schema.Table(Hooks, schema.hash);

pub const limits = schema.Limits{ .entries = 64, .name_bytes = 4096 };
