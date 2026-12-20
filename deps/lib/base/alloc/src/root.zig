const boundary = @import("boundary.zig");
const diagnostics = @import("diagnostics.zig");
const heap = @import("heap.zig");
const limit = @import("alloc_limit");
const locked = @import("alloc_locked");
const owner = @import("owner.zig");
const policy = @import("policy.zig");
const process = @import("process.zig");
const profile = @import("profile.zig");
const toaster = @import("toaster.zig");

pub const phase = @import("alloc_phase");
pub const wasm = @import("alloc_wasm");

pub const TestAllocatorMode = policy.TestAllocatorMode;
pub const test_allocator_mode = policy.test_allocator_mode;
pub const allocator_diagnostics_mode = diagnostics.mode;
pub const ProcessPhaseMode = process.ProcessPhaseMode;
pub const process_phase_mode = process.mode;
pub const MemoryProfile = profile.MemoryProfile;
pub const memory_profile_env = profile.memory_profile_env;
pub const memoryProfile = profile.current;
pub const setMemoryProfile = profile.set;
pub const isToasterProfile = profile.isToaster;

pub const longLivedProcessAllocator = policy.longLivedProcessAllocator;
pub const interactiveSessionAllocator = policy.interactiveSessionAllocator;
pub const standaloneProcessAllocator = policy.standaloneProcessAllocator;
pub const workerAllocator = policy.workerAllocator;
pub const threadedIoAllocator = policy.threadedIoAllocator;
pub const temporaryScratchAllocator = policy.temporaryScratchAllocator;
pub const testIntegrationAllocator = policy.testIntegrationAllocator;
pub const toasterHeapAllocator = heap.toasterHeapAllocator;
pub const processHeapConfigForProfile = heap.processHeapConfigForProfile;
pub const ProcessHeapRetention = heap.ProcessHeapRetention;
pub const ProcessHeapTrimOptions = heap.ProcessHeapTrimOptions;
pub const ProcessHeapTrimReport = heap.ProcessHeapTrimReport;
pub const processHeapRetention = heap.processHeapRetention;
pub const trimProcessHeap = heap.trimProcessHeap;
pub const allocatorRetention = heap.allocatorRetention;
pub const trimAllocator = heap.trimAllocator;

pub const diagnosticAllocatorConfig = diagnostics.config;
pub const diagnosticAllocatorReport = diagnostics.report;

pub const sealProcessAllocatorPhase = policy.sealProcessAllocatorPhase;
pub const beginProcessAllocatorTeardown = policy.beginProcessAllocatorTeardown;
pub const processAllocatorPhase = process.currentPhase;
pub const processAllocatorPhaseViolations = process.violations;
pub const processAllocatorPhaseViolationSites = process.violationSites;

pub const ProcessAllocatorOwner = owner.ProcessAllocatorOwner;
pub const ProcessAllocatorFinish = owner.ProcessAllocatorFinish;
pub const LimitAllocator = limit.LimitAllocator;
pub const LockedAllocator = locked.LockedAllocator;
pub const RegionAllocator = @import("region.zig").RegionAllocator;
pub const ToasterSlab = toaster.ToasterSlab;
pub const ToasterAllocator = toaster.ToasterAllocator;
pub const ToasterBudget = toaster.ToasterBudget;
pub const ToasterConfig = toaster.ToasterConfig;
pub const ToasterStats = toaster.ToasterStats;
pub const StaticToaster = toaster.StaticToaster;
pub const ToasterStorageOwner = toaster.ToasterStorageOwner;
pub const reservation = phase.reservation;

pub const PhaseBoundary = boundary.PhaseBoundary;
pub const PhaseBoundaryState = boundary.PhaseBoundaryState;
pub const writePhaseReport = boundary.writePhaseReport;
