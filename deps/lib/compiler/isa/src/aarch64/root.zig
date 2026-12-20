const condition = @import("condition.zig");
const register = @import("register.zig");

pub const spec = @import("spec/root.zig");

pub const Condition = condition.Condition;
pub const Encoded = register.Encoded;
pub const FPR = register.FPR;
pub const FPType = register.FPType;
pub const GPR = register.GPR;
pub const GPRSize = register.GPRSize;
