const capabilities = @import("sys").capabilities;

pub const abi = @import("abi.zig");
pub const cubin = @import("cubin.zig");
pub const qmd = @import("qmd.zig");
pub const linux = @import("linux.zig");
pub const va = @import("va.zig");
pub const device = @import("device.zig");
pub const context = @import("context.zig");

pub const required_capabilities = capabilities.noLibc(&.{
    .descriptors,
    .filesystem,
    .memory_mapping,
});

pub const supported = linux.supported;
pub const Descriptor = linux.Descriptor;
pub const DriverBranch = linux.DriverBranch;
pub const DriverVersion = linux.DriverVersion;
pub const driverBranch = linux.driverBranch;
pub const parseDriverVersion = linux.parseDriverVersion;
pub const isSupportedDriverVersion = linux.isSupportedDriverVersion;

pub const Architecture = abi.Architecture;
pub const ArchSpec = abi.ArchSpec;
pub const archSpecFor = abi.archSpecFor;
pub const archSpecFromMcInfo = abi.archSpecFromMcInfo;
pub const selectArchSpec = abi.selectArchSpec;

pub const VaDomain = va.VaDomain;
pub const VaRange = va.VaRange;
pub const VaError = va.VaError;
pub const VaPool = va.VaPool;
pub const FixedVaAllocator = va.FixedVaAllocator;

pub const Error = device.Error;
pub const ErrorDetail = device.ErrorDetail;
pub const InitOptions = device.InitOptions;
pub const DeviceInfo = device.DeviceInfo;
pub const ClockCorrelation = device.ClockCorrelation;
pub const FaultAccessKind = device.FaultAccessKind;
pub const UvmFaultRecord = device.UvmFaultRecord;
pub const WaiterRegistration = device.WaiterRegistration;
pub const SemaphoreSurfaceInfo = device.SemaphoreSurfaceInfo;
pub const MemoryKind = device.MemoryKind;
pub const MemoryPageSize = device.MemoryPageSize;
pub const SurfaceFormat = device.SurfaceFormat;
pub const MemoryOptions = device.MemoryOptions;
pub const MapGpuOptions = device.MapGpuOptions;
pub const Device = device.Device;
pub const Vaspace = device.Vaspace;
pub const ChannelGroup = device.ChannelGroup;
pub const ChannelConfig = device.ChannelConfig;
pub const Channel = device.Channel;
pub const PhysicalMemory = device.PhysicalMemory;
pub const GpuMapping = device.GpuMapping;
pub const CpuMapping = device.CpuMapping;
pub const OsEvent = device.OsEvent;
pub const SemaphoreSurface = device.SemaphoreSurface;
pub const UvmFaultTracker = device.UvmFaultTracker;

pub const StreamId = context.StreamId;
pub const Dimensions = context.Dimensions;
pub const WaitOptions = context.WaitOptions;
pub const SubmitOptions = context.SubmitOptions;
pub const DispatchTiming = context.DispatchTiming;
pub const LaunchOptions = context.LaunchOptions;
pub const Event = context.Event;
pub const Copy2dParams = context.Copy2dParams;
pub const FaultSyndrome = context.FaultSyndrome;
pub const Buffer = context.Buffer;
pub const Program = context.Program;
pub const Context = context.Context;
pub const KernelImage = cubin.KernelImage;
pub const CubinError = cubin.Error;
pub const RelocType = cubin.RelocType;
pub const SectionAddresses = cubin.SectionAddresses;
pub const Qmd = qmd.Qmd;
pub const QmdVersion = qmd.Version;
pub const CacheInvalidation = qmd.CacheInvalidation;
