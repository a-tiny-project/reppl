pub const spirv = @import("spirv/root.zig");
pub const nvptx = @import("nvptx/root.zig");
pub const metal = @import("metal/root.zig");
pub const webgpu = @import("webgpu/root.zig");
pub const cpu = @import("cpu/root.zig");
pub const control = @import("control.zig");
pub const simt = @import("simt.zig");
pub const lowering = @import("lowering.zig");
pub const requirements = @import("requirements.zig");
pub const registration = @import("registration.zig");
pub const numerics = @import("numerics.zig");
pub const layout = @import("layout.zig");
pub const service = @import("service.zig");
pub const target_service = service;
pub const Refusal = @import("gpu_abi").Refusal;

const features = @import("features.zig");
const subgroup = @import("subgroup.zig");

pub const CudaEmitOptions = nvptx.CudaEmitOptions;
pub const emitCudaArtifact = nvptx.emitCudaArtifact;

pub const TargetLowering = lowering.TargetLowering;
pub const addTargetLoweringPipeline = lowering.addTargetLoweringPipeline;

pub const dialect_registrations = registration.dialect_registrations;
pub const package_extension = registration.package_extension;
pub const registerTargetDialects = registration.registerTargetDialects;
pub const prepareCompilationDialects = registration.prepareCompilationDialects;

pub const featureRequirementsForModule = features.requirementsForModule;
pub const subgroupRequirementsForModule = subgroup.requirementsForModule;

pub const native_cpu_artifacts_supported = service.native_cpu_artifacts_supported;
pub const nativeCpuVectorBytes = service.nativeCpuVectorBytes;
pub const automaticCpuVectorWidth = service.automaticCpuVectorWidth;
pub const EmitOptions = service.EmitOptions;
pub const emitOptionsForFormat = service.emitOptionsForFormat;
pub const emitOptionsForFormatAndDType = service.emitOptionsForFormatAndDType;
pub const EmitStage = service.EmitStage;
pub const EmitFailure = service.EmitFailure;
pub const EmitError = service.EmitError;
pub const EmitSource = service.EmitSource;
pub const EmitRequest = service.EmitRequest;
pub const inspectBodyResources = service.inspectBodyResources;
pub const finishBodyResources = service.finishBodyResources;
pub const emitTarget = service.emitTarget;
pub const emitEncodedTarget = service.emitEncodedTarget;
pub const FloatControls = service.FloatControls;
pub const spirv_magic = service.spirv_magic;
pub const StageEntries = service.StageEntries;
pub const StageRefusal = service.StageRefusal;
pub const ModuleEntryKind = service.ModuleEntryKind;
pub const ModuleEntry = service.ModuleEntry;
pub const ModuleManifest = service.ModuleManifest;
pub const ModuleEmitOptions = service.ModuleEmitOptions;
pub const HostObjectOptions = service.HostObjectOptions;
pub const StageBundle = service.StageBundle;
pub const StageCompileOptions = service.StageCompileOptions;
pub const StageError = service.StageError;
pub const ParsedModule = service.ParsedModule;
pub const parseSource = service.parseSource;
pub const emitModuleTarget = service.emitModuleTarget;
pub const compileHostObject = service.compileHostObject;
pub const compileStages = service.compileStages;
pub const compileSourceModule = service.compileSourceModule;
pub const lowerKernelHostLoop = service.lowerKernelHostLoop;
