const capabilities = @import("sys").capabilities;

pub const abi = @import("abi.zig");
pub const iokit = @import("iokit.zig");
pub const memory = @import("memory.zig");
pub const queue = @import("queue.zig");
pub const archive = @import("archive.zig");
pub const encode = @import("encode.zig");
pub const compute = @import("compute.zig");

pub const required_capabilities = capabilities.host(&.{.platform_frameworks});

pub const supported = abi.supported;
pub const Error = abi.Error;
pub const Stamp = abi.Stamp;
pub const DriverIdentity = abi.DriverIdentity;
pub const BufferKind = abi.BufferKind;
pub const SegmentResource = abi.SegmentResource;

pub const probeIdentity = iokit.probeIdentity;
pub const Connection = iokit.Connection;
pub const Buffer = memory.Buffer;
pub const IOSurface = memory.IOSurface;
pub const SharedRegion = memory.SharedRegion;
pub const NotificationRing = queue.NotificationRing;
pub const CommandQueue = queue.CommandQueue;
pub const Completion = queue.Completion;
pub const SharedEvent = queue.SharedEvent;
pub const UniformKind = archive.UniformKind;
pub const UniformBinding = archive.UniformBinding;
pub const BufferBinding = archive.BufferBinding;
pub const KernelImage = archive.KernelImage;
pub const findKernel = archive.findKernel;
pub const listKernels = archive.listKernels;
pub const Dimensions = encode.Dimensions;
pub const Shader = compute.Shader;
pub const InlineScalar = compute.InlineScalar;
pub const Dispatch = compute.Dispatch;
pub const BakedChainStorage = compute.BakedChainStorage;
pub const BakedChain = compute.BakedChain;
pub const BakedChainBuilder = compute.BakedChainBuilder;
pub const ComputeConfig = compute.Config;
pub const ComputeContext = compute.ComputeContext;
