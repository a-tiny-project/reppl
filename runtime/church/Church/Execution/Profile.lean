import Church.ArtifactInfo
import RePPL.Execution.Identity

set_option autoImplicit false

namespace Church.Execution.Profile

def strictNumericDescriptor : ByteArray :=
  "RPACCP01".toUTF8 ++
    ByteArray.mk #[77, 0, 1, 1, 64, 64, 3, 0, 0, 1, 1, 2, 0, 1, 0, 8, 12, 4, 1, 1, 1, 0, 0, 0, 0, 0,
      0, 0, 0] ++
    "ff2f71f635e95d395a6646b7e7b2c72e7b03a5d8".toUTF8

def f32StrictNumericDescriptor : ByteArray :=
  "RPACCP01".toUTF8 ++
    ByteArray.mk #[77, 0, 1, 1, 32, 64, 3, 0, 0, 1, 1, 2, 0, 1, 0, 0, 12, 4, 1, 1, 1, 0, 0, 0, 0, 0,
      0, 0, 0] ++
    "ff2f71f635e95d395a6646b7e7b2c72e7b03a5d8".toUTF8

def f32MetalNumericDescriptor : ByteArray :=
  "RPACCP01".toUTF8 ++
    ByteArray.mk #[77, 0, 1, 1, 32, 64, 3, 0, 0, 1, 1, 2, 0, 1, 0, 0, 12, 4, 1, 1, 1, 0, 1, 1, 1, 1,
      0, 0, 0] ++
    "ff2f71f635e95d395a6646b7e7b2c72e7b03a5d8".toUTF8

def profileFromArtifact (info : ArtifactInfo)
    (narrowing : RePPL.Execution.Identity.NarrowingKey := .rounded) :
    Except String RePPL.Execution.Identity.ProfileKey := do
  let (scalarPrecision, scalarContract, rounding, underflow, metalPolicy) ←
    if info.numericProfile == strictNumericDescriptor then
      pure (RePPL.Execution.Identity.ScalarPrecision.f64,
        "reppl-lanes-f64-i64-v1",
        "arithmetic-policy-v4-law1-default-rn-premise",
        "preserved-subnormals",
        false)
    else if info.numericProfile == f32StrictNumericDescriptor then
      pure (RePPL.Execution.Identity.ScalarPrecision.f32,
        "reppl-lanes-f32-i64-v1",
        "arithmetic-policy-v4-law1-default-rn-premise",
        "preserved-subnormals",
        false)
    else if info.numericProfile == f32MetalNumericDescriptor then
      pure (RePPL.Execution.Identity.ScalarPrecision.f32,
        "reppl-lanes-f32-i64-v1",
        "arithmetic-policy-v4-law1-metal-native-f32",
        "flush-permitted",
        true)
    else
      throw "the actual numeric descriptor is not a supported profile"
  unless info.weightMode == 0 && info.mathTier == 0 do
    throw "the artifact numeric options disagree with its descriptor"
  let backend ← match info.source with
    | .cpu =>
        unless !metalPolicy do
          throw "a Metal numeric policy descriptor is not valid on CPU"
        unless info.backendKind == "cpu".toUTF8 && !info.backendKindTruncated && info.device.isNone do
          throw "the loaded CPU identity is inconsistent"
        pure RePPL.Execution.Identity.BackendKey.accyCPU
    | .cuda =>
        unless !metalPolicy do
          throw "a Metal numeric policy descriptor is not valid on CUDA"
        let some device := info.device | throw "the CUDA artifact has no physical device identity"
        unless info.backendKind == "cuda".toUTF8 && !info.backendKindTruncated &&
            0 ≤ device.selectedOrdinal && device.selectedOrdinal < 2147483648 do
          throw "the loaded CUDA identity is inconsistent"
        pure (RePPL.Execution.Identity.BackendKey.accyCUDA device.selectedOrdinal.toNat)
    | .metal =>
        unless scalarPrecision == .f32 do
          throw "Metal artifacts require an f32 numeric descriptor"
        unless info.backendKind == "metal".toUTF8 && !info.backendKindTruncated && info.device.isNone do
          throw "the loaded Metal identity is inconsistent"
        pure RePPL.Execution.Identity.BackendKey.accyMetal
    | .recording => throw "a recording backend has no executable strict profile"
  let drawProtocol ← if info.randomProtocol == 2 && info.drawSites == 0 then
    pure RePPL.Execution.Identity.DrawProtocol.deterministicAccyZero
  else if info.randomProtocol == 1 && info.drawSites > 0 then
    pure (RePPL.Execution.Identity.DrawProtocol.modelInvocationPhilox 1
      "philox_model_key_v1:entry".toUTF8)
  else throw "the loaded draw protocol is inconsistent"
  return {
    backend, drawProtocol, weightMode := .wide, narrowing
    scalarContract, rounding, underflow
    contraction := "strict-no-contraction"
    reassociation := "source-reduction-v1"
    libraryBinding := info.numericProfile.extract 37 77
    reductionContract := info.numericProfile.extract 10 25
    compilerOptions := info.numericProfile
    checkMode := 0
    scalarPrecision }

def fragmentSelectionMatches (backend : ChurchRuntime.CompileBackend) (info : Option ArtifactInfo) :
    Bool :=
  match info with
  | none => false
  | some actual =>
      actual.drawSites == 0 &&
        actual.randomProtocol == 2 &&
        match backend, actual.source with
        | .cpu, .cpu => true
        | .cuda ordinal, .cuda =>
            match actual.device with
            | none => false
            | some device => device.selectedOrdinal == ordinal.toInt
        | .metal, .metal => true
        | _, _ => false

end Church.Execution.Profile
