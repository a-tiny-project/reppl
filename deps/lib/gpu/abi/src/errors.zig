pub const Error = error{
    RequirementFactsIncomplete,
    RequirementUndischarged,
    RecipeBudgetExceeded,
    WorkOverflow,
    BodyAdmissionRefused,
    ArithmeticShiftUnsupported,

    UnsupportedOperation,
    UnsupportedArtifactFormat,
    InvalidArtifact,
    CapabilityMismatch,
    CompilationFailed,
    OutOfMemory,
};
