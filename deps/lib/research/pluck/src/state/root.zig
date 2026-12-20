const config = @import("config.zig");
const stats = @import("stats.zig");
const callstack = @import("callstack.zig");
const machine = @import("machine.zig");

pub const LazyKCConfig = config.LazyKCConfig;
pub const FallbackMode = config.FallbackMode;
pub const InferenceMode = config.InferenceMode;

pub const LimitReason = stats.LimitReason;
pub const LazyKCStats = stats.LazyKCStats;

pub const CallstackKey = callstack.CallstackKey;
pub const CallstackHashContext = callstack.CallstackHashContext;
pub const compareCallstacks = callstack.compareCallstacks;

pub const LazyKCState = machine.LazyKCState;
pub const init = machine.init;
pub const initChecked = machine.initChecked;
pub const deinit = machine.deinit;
pub const startTimeLimit = machine.startTimeLimit;
pub const stopTimeLimit = machine.stopTimeLimit;
pub const checkLimits = machine.checkLimits;
pub const recordBddSample = machine.recordBddSample;
pub const maybeSampleBdd = machine.maybeSampleBdd;
pub const recordFinalBddSample = machine.recordFinalBddSample;
pub const recordManagerStats = machine.recordManagerStats;
pub const clearSampledFlips = machine.clearSampledFlips;
pub const currentAddress = machine.currentAddress;
pub const currentAddressForCallstack = machine.currentAddressForCallstack;
pub const findInsertPosition = machine.findInsertPosition;
pub const pushCallstack = machine.pushCallstack;
pub const popCallstack = machine.popCallstack;
