const capabilities = @import("../rt/capabilities.zig");

pub const required_capabilities = capabilities.host(&.{.platform_frameworks});

pub const block = @import("block.zig");
pub const coregraphics = @import("coregraphics.zig");
pub const cocoa = @import("cocoa.zig");
pub const dispatch = @import("dispatch.zig");
pub const foundation = @import("foundation.zig");
pub const gamecontroller = @import("gamecontroller.zig");
pub const hypervisor = @import("hypervisor.zig");
pub const iosurface = @import("iosurface.zig");
pub const metal = @import("metal.zig");
pub const objc = @import("objc.zig");
pub const vmnet = @import("vmnet.zig");
pub const xpc = @import("xpc.zig");
