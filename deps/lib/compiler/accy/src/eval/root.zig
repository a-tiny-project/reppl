const evaluator = @import("evaluator.zig");

pub const EvalError = evaluator.EvalError;
pub const shared_alloc_sentinel = evaluator.shared_alloc_sentinel;
pub const Diagnostic = evaluator.Diagnostic;
pub const Machine = evaluator.Machine;
pub const ScalarKind = evaluator.ScalarKind;
pub const Scalar = evaluator.Scalar;
pub const KernelArgument = evaluator.KernelArgument;
pub const executeKernelFunction = evaluator.executeKernelFunction;
pub const executeKernelFunctionWithDiagnostic = evaluator.executeKernelFunctionWithDiagnostic;
pub const tf32RoundF32 = evaluator.tf32RoundF32;
pub const fmaF64 = evaluator.fmaF64;
