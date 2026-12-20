pub const lowering = @import("lowering.zig");
pub const stage = @import("stage.zig");
pub const object = @import("object.zig");

pub const LowerOptions = lowering.LowerOptions;
pub const Vectorization = lowering.Vectorization;
pub const ScalarReason = lowering.ScalarReason;
pub const lowerKernelToHostLoop = lowering.lowerKernelToHostLoop;
pub const lowerStagesToHost = stage.lowerStagesToHost;
pub const StageRefusal = stage.Refusal;
pub const hostObject = object.hostObject;
