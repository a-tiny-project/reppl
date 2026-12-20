const schema = @import("schema");

pub const Identity = schema.Identity;

pub const host = Identity{ .name = "choir.host", .version = 1 };

pub const Pipelines = schema.Table(void, schema.hash);

pub const limits = schema.Limits{ .entries = 16, .name_bytes = 1024 };
