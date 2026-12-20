module

public import RePPL.Inference.Core.Reading
public import RePPL.Inference.Exact.Reading
public import RePPL.Inference.Exact.Normalized.Law
public import RePPL.Inference.Exact.Forms.Bounds
public import RePPL.Inference.Exact.Forms.MonteCarlo
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Density.Condition.Request
public import RePPL.Inference.Density.Calibration.Pivotal
public meta import RePPL.Inference.Core.Reading
public meta import RePPL.Inference.Exact.Reading
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Proposition reading rules across RePPL inference request families

Registers `Core.Reading` rules with nested semantic spans (`Span[]`) for every
inference discipline in RePPL: analytical marginalization (`Collapsed`),
normalized sampling, MCMC invariance and faithful Markov couplings, auxiliary
marginal invariance, Radon-Nikodym densities and conditioning (`Conditions`),
ADEV directional derivatives and Stein/Monte Carlo unbiasedness, divergences
(`KL`, Jeffreys, chi-square, Rényi-2, SDOS), directional bounds and sandwiches,
and simulation-based calibration (`PivotalUniform`). -/

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Derive.Reading

open Lean Meta Core.Reading
open RePPL.Inference.Exact.Reading (encoded?)

private meta def readOrFallback (term : Expr) : ReadM Read := do
  try
    read term
  catch _ =>
    let context ← readThe Core.Reading.Context
    let (text, spans) ← exprSpans term context.atoms 80
    return { text, spans, tight := !text.contains ' ' }

private meta def readSectionLaw (term : Expr) : ReadM Read := do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let kernel := args[args.size - 2]!
  let place := args[args.size - 1]!
  let family ← readOrFallback kernel
  let placeRead ← readOrFallback ((encoded? place).getD place)
  let text := s!"⟦{family.text} {placeRead.text}⟧"
  let parts := #[spanText "⟦"] ++ family.spans ++ #[spanText " "] ++ placeRead.spans ++ #[spanText "⟧"]
  return {
    text
    spans := #[spanRefParts ``RePPL.Inference.Exact.Law.sectionLaw parts] }

meta initialize registerRule ``RePPL.Inference.Exact.Law.sectionLaw readSectionLaw

meta initialize registerRule `RePPL.Inference.MCMC.Invariant.Law.sectionLaw readSectionLaw

meta initialize registerRule ``Probability.QuasiBorel.SFinite.map fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let proj := args[args.size - 2]!
  let law ← readOrFallback args[args.size - 1]!
  let (sym, ref) :=
    if proj.isAppOf ``Probability.QuasiBorel.Space.first then ("π₁", ``Probability.QuasiBorel.SFinite.map)
    else if proj.isAppOf ``Probability.QuasiBorel.Space.second then ("π₂", ``Probability.QuasiBorel.SFinite.map)
    else ("map", ``Probability.QuasiBorel.SFinite.map)
  return {
    text := s!"{sym}({law.text})"
    spans := compactSpans (#[spanRef ref sym, spanText "("] ++ law.spans ++ #[spanText ")"]) }

meta initialize registerRule ``Probability.QuasiBorel.SFinite.mass fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  let law ← readOrFallback args.back!
  return {
    text := s!"mass {law.argument}"
    spans := compactSpans (#[spanRef ``Probability.QuasiBorel.SFinite.mass "mass", spanText " "] ++ law.argSpans)
    tight := false }

meta initialize registerRule ``Probability.QuasiBorel.SFinite.rescale fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  let law ← readOrFallback args.back!
  return {
    text := s!"normalize {law.argument}"
    spans := compactSpans (#[spanRef ``Probability.QuasiBorel.SFinite.rescale "normalize", spanText " "] ++ law.argSpans)
    tight := false }

meta initialize registerRule ``Probability.QuasiBorel.SFinite.weight fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let density ← readOrFallback args[args.size - 2]!
  let reference ← readOrFallback args[args.size - 1]!
  return {
    text := s!"{density.argument} · {reference.argument}"
    spans := compactSpans (density.argSpans ++ #[spanText " ", spanRef ``Probability.QuasiBorel.SFinite.weight "·", spanText " "] ++ reference.argSpans)
    tight := false }

meta initialize registerRule ``RePPL.Inference.Density.Law.sectionWeight fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let density ← readOrFallback args[args.size - 2]!
  let place ← readOrFallback args[args.size - 1]!
  return {
    text := s!"{density.argument} {place.argument}"
    spans := compactSpans (#[spanRefParts ``RePPL.Inference.Density.Law.sectionWeight (density.argSpans ++ #[spanText " "] ++ place.argSpans)])
    tight := false }

meta initialize registerRule ``Probability.Measure.Measure.IsDensity fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 3 do failure
  let target ← readOrFallback args[args.size - 3]!
  let reference ← readOrFallback args[args.size - 2]!
  let density ← readOrFallback args[args.size - 1]!
  return {
    text := s!"{target.text} = {density.argument} · {reference.argument}"
    spans := compactSpans (target.spans ++ #[spanText " ", spanRef ``Probability.Measure.Measure.IsDensity "=", spanText " "] ++
      density.argSpans ++ #[spanText " · "] ++ reference.argSpans)
    tight := false }

meta initialize registerRule ``Probability.Measure.ENNRealMeasurable fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  let fn ← readOrFallback args.back!
  return {
    text := s!"Measurable({fn.text})"
    spans := compactSpans (#[spanRef ``Probability.Measure.ENNRealMeasurable "Measurable", spanText "("] ++ fn.spans ++ #[spanText ")"]) }

meta initialize registerRule ``Probability.Measure.Measure.IsProbability fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  let law ← readOrFallback args.back!
  return {
    text := s!"IsProbability({law.text})"
    spans := compactSpans (#[spanRef ``Probability.Measure.Measure.IsProbability "IsProbability", spanText "("] ++ law.spans ++ #[spanText ")"]) }

meta initialize registerRule ``Probability.Measure.Measure.IsNormalizable fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  let law ← readOrFallback args.back!
  return {
    text := s!"IsNormalizable({law.text})"
    spans := compactSpans (#[spanRef ``Probability.Measure.Measure.IsNormalizable "IsNormalizable", spanText "("] ++ law.spans ++ #[spanText ")"]) }

meta initialize registerRule ``Probability.Real.ENNReal.finite fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  readOrFallback args.back!

meta initialize registerRule ``Probability.Measure.Divergence.EReal.ofENNReal fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  readOrFallback args.back!

meta initialize registerRule ``RePPL.Inference.Exact.Normalized.Law.normalizerGuard fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let target ← readOrFallback args[args.size - 2]!
  let point ← readOrFallback args[args.size - 1]!
  return {
    text := s!"mass ⟦{target.text} {point.text}⟧ = {point.text}.1 ∧ IsNormalizable ⟦{target.text} {point.text}⟧"
    spans := compactSpans <|
      #[spanRef ``Probability.QuasiBorel.SFinite.mass "mass", spanText " ",
        spanRefParts `RePPL.Ch.Meaning.Safe.Meaning.meaning (#[spanText "⟦"] ++ target.spans ++ #[spanText " "] ++ point.spans ++ #[spanText "⟧"]),
        spanText " = "] ++ point.spans ++ #[spanText ".1 ∧ ",
        spanRef ``Probability.Measure.Measure.IsNormalizable "IsNormalizable", spanText " ",
        spanRefParts `RePPL.Ch.Meaning.Safe.Meaning.meaning (#[spanText "⟦"] ++ target.spans ++ #[spanText " "] ++ point.spans ++ #[spanText "⟧"])]
    tight := false }

meta initialize registerRule ``RePPL.Inference.Exact.Normalized.Law.normalizedView fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 3 do failure
  let target ← readOrFallback args[args.size - 3]!
  let point ← readOrFallback args[args.size - 2]!
  return {
    text := s!"normalize ⟦{target.text} {point.text}⟧"
    spans := compactSpans <|
      #[spanRef ``Probability.QuasiBorel.SFinite.rescale "normalize", spanText " ",
        spanRefParts `RePPL.Ch.Meaning.Safe.Meaning.meaning (#[spanText "⟦"] ++ target.spans ++ #[spanText " "] ++ point.spans ++ #[spanText "⟧"])]
    tight := false }

meta initialize registerRule ``Probability.Inference.KernelInvariant fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let target ← readOrFallback args[args.size - 2]!
  let kernel ← readOrFallback args[args.size - 1]!
  return {
    text := s!"Invariant({target.text}, {kernel.text})"
    spans := compactSpans <|
      #[spanRef ``Probability.Inference.KernelInvariant "Invariant", spanText "("] ++
        target.spans ++ #[spanText ", "] ++ kernel.spans ++ #[spanText ")"] }

meta initialize registerRule ``Probability.Measure.Kernel.IsCoupling fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 3 do failure
  let left ← readOrFallback args[args.size - 3]!
  let right ← readOrFallback args[args.size - 2]!
  let coupled ← readOrFallback args[args.size - 1]!
  return {
    text := s!"Coupling({left.text}, {right.text}, {coupled.text})"
    spans := compactSpans <|
      #[spanRef ``Probability.Measure.Kernel.IsCoupling "Coupling", spanText "("] ++
        left.spans ++ #[spanText ", "] ++ right.spans ++ #[spanText ", "] ++ coupled.spans ++ #[spanText ")"] }

meta initialize registerRule ``Probability.Measure.Kernel.IsFaithful fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  let coupled ← readOrFallback args.back!
  return {
    text := s!"Faithful({coupled.text})"
    spans := compactSpans <|
      #[spanRef ``Probability.Measure.Kernel.IsFaithful "Faithful", spanText "("] ++
        coupled.spans ++ #[spanText ")"] }

meta initialize registerRule ``RePPL.Inference.Density.Condition.ConditionsLaw fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 3 do failure
  let joint ← readOrFallback args[args.size - 3]!
  let obsRef ← readOrFallback args[args.size - 2]!
  let slice ← readOrFallback args[args.size - 1]!
  return {
    text := s!"{joint.text} = {obsRef.argument} ⋊ {slice.argument}"
    spans := compactSpans <|
      joint.spans ++ #[spanText " = "] ++ obsRef.argSpans ++
        #[spanText " ", spanRef ``RePPL.Inference.Density.Condition.ConditionsLaw "⋊", spanText " "] ++
        slice.argSpans
    tight := false }

meta initialize registerRule ``RePPL.Inference.Density.Condition.reverseSemiproductLaw fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let obsRef ← readOrFallback args[args.size - 2]!
  let slice ← readOrFallback args[args.size - 1]!
  return {
    text := s!"{obsRef.argument} ⋊ {slice.argument}"
    spans := compactSpans <|
      obsRef.argSpans ++ #[spanText " ", spanRef ``RePPL.Inference.Density.Condition.reverseSemiproductLaw "⋊", spanText " "] ++
        slice.argSpans
    tight := false }

meta initialize registerRule ``RePPL.Inference.Density.Condition.ConditionsKernel fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 4 do failure
  let joint ← readOrFallback args[args.size - 4]!
  let obsRef ← readOrFallback args[args.size - 3]!
  let slice ← readOrFallback args[args.size - 2]!
  return {
    text := s!"Conditions({joint.text}, {obsRef.text}, {slice.text})"
    spans := compactSpans <|
      #[spanRef ``RePPL.Inference.Density.Condition.ConditionsKernel "Conditions", spanText "("] ++
        joint.spans ++ #[spanText ", "] ++ obsRef.spans ++ #[spanText ", "] ++ slice.spans ++ #[spanText ")"] }

meta initialize registerRule `RePPL.Inference.ADEV.Requests.Directional.DirectionalLaw fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let kernel ← readOrFallback args[args.size - 2]!
  let jet ← readOrFallback args[args.size - 1]!
  return {
    text := s!"DirectionalLaw({kernel.text}, {jet.text})"
    spans := compactSpans <|
      #[spanRef `RePPL.Inference.ADEV.Requests.Directional.DirectionalLaw "DirectionalLaw", spanText "("] ++
        kernel.spans ++ #[spanText ", "] ++ jet.spans ++ #[spanText ")"] }

meta initialize registerRule `RePPL.Inference.ADEV.Requests.Directional.estimatesJet fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let jet ← readOrFallback args[args.size - 2]!
  let est ← readOrFallback args[args.size - 1]!
  return {
    text := s!"UnbiasedJet({jet.text}, {est.text})"
    spans := compactSpans <|
      #[spanRef `RePPL.Inference.ADEV.Requests.Directional.estimatesJet "UnbiasedJet", spanText "("] ++
        jet.spans ++ #[spanText ", "] ++ est.spans ++ #[spanText ")"] }

meta initialize registerRule ``Probability.Measure.HasRealIntegral fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 3 do failure
  let measure ← readOrFallback args[args.size - 3]!
  let integrand ← readOrFallback args[args.size - 2]!
  let value ← readOrFallback args[args.size - 1]!
  return {
    text := s!"∫ {integrand.argument} d{measure.argument} = {value.text}"
    spans := compactSpans <|
      #[spanRef ``Probability.Measure.HasRealIntegral "∫", spanText " "] ++
        integrand.argSpans ++ #[spanText " d"] ++ measure.argSpans ++ #[spanText " = "] ++ value.spans
    tight := false }

meta initialize registerRule ``RePPL.Inference.Exact.Forms.MonteCarlo.Unbiased fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 3 do failure
  let kernel ← readOrFallback args[args.size - 3]!
  let target ← readOrFallback args[args.size - 1]!
  return {
    text := s!"𝔼[{kernel.text}] = {target.text}"
    spans := compactSpans <|
      #[spanRef ``RePPL.Inference.Exact.Forms.MonteCarlo.Unbiased "𝔼", spanText "["] ++
        kernel.spans ++ #[spanText "] = "] ++ target.spans
    tight := false }

meta initialize registerRule ``RePPL.Inference.Exact.Forms.Bounds.logMass fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  let mu ← readOrFallback args.back!
  return {
    text := s!"log Z({mu.text})"
    spans := compactSpans <|
      #[spanRef ``RePPL.Inference.Exact.Forms.Bounds.logMass "log Z", spanText "("] ++ mu.spans ++ #[spanText ")"] }

private meta def readBinaryDivergence (ref : Name) (sym sep : String) (term : Expr) : ReadM Read := do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let left ← readOrFallback args[args.size - 2]!
  let right ← readOrFallback args[args.size - 1]!
  return {
    text := s!"{sym}({left.text}{sep}{right.text})"
    spans := compactSpans <|
      #[spanRef ref sym, spanText "("] ++ left.spans ++ #[spanText sep] ++ right.spans ++ #[spanText ")"] }

meta initialize do
  registerRule ``RePPL.Inference.Exact.Forms.Bounds.klEReal
    (readBinaryDivergence ``Probability.Measure.Divergence.kl "KL" " ‖ ")
  registerRule ``Probability.Measure.Divergence.kl
    (readBinaryDivergence ``Probability.Measure.Divergence.kl "KL" " ‖ ")
  registerRule ``RePPL.Inference.Exact.Forms.Bounds.jeffreysEReal
    (readBinaryDivergence ``Probability.Measure.Divergence.jeffreys "J" ", ")
  registerRule ``Probability.Measure.Divergence.jeffreys
    (readBinaryDivergence ``Probability.Measure.Divergence.jeffreys "J" ", ")
  registerRule ``RePPL.Inference.Exact.Forms.Bounds.chiSquareEReal
    (readBinaryDivergence ``Probability.Measure.Divergence.chiSquare "χ²" " ‖ ")
  registerRule ``Probability.Measure.Divergence.chiSquare
    (readBinaryDivergence ``Probability.Measure.Divergence.chiSquare "χ²" " ‖ ")
  registerRule ``RePPL.Inference.Exact.Forms.Bounds.renyi2EReal
    (readBinaryDivergence ``RePPL.Inference.Exact.Forms.Bounds.renyi2EReal "D₂" " ‖ ")

meta initialize registerRule ``RePPL.Inference.Exact.Forms.Bounds.jointJeffreysAgainst fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 3 do failure
  let joint ← readOrFallback args[args.size - 3]!
  let prop ← readOrFallback args[args.size - 2]!
  return {
    text := s!"𝔼[J({joint.text}, {prop.text})]"
    spans := compactSpans <|
      #[spanRef ``RePPL.Inference.Exact.Forms.Bounds.jointJeffreysAgainst "𝔼[J", spanText "("] ++
        joint.spans ++ #[spanText ", "] ++ prop.spans ++ #[spanText ")]"] }

private meta def readDirectionalBound (ref : Name) (isLower : Bool) (term : Expr) : ReadM Read := do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let exact ← readOrFallback args[args.size - 2]!
  let bound ← readOrFallback args[args.size - 1]!
  if isLower then
    return {
      text := s!"𝔼[{bound.text}] ≤ {exact.text}"
      spans := compactSpans <|
        #[spanRef ref "𝔼", spanText "["] ++ bound.spans ++ #[spanText "] ", spanRef ref "≤", spanText " "] ++ exact.spans
      tight := false }
  else
    return {
      text := s!"{exact.text} ≤ 𝔼[{bound.text}]"
      spans := compactSpans <|
        exact.spans ++ #[spanText " ", spanRef ref "≤", spanText " ", spanRef ref "𝔼", spanText "["] ++
          bound.spans ++ #[spanText "]"]
      tight := false }

private meta def readSandwichBound (ref : Name) (term : Expr) : ReadM Read := do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let exact ← readOrFallback args[args.size - 2]!
  let pair ← readOrFallback args[args.size - 1]!
  return {
    text := s!"𝔼[{pair.text}.1] ≤ {exact.text} ≤ 𝔼[{pair.text}.2]"
    spans := compactSpans <|
      #[spanRef ref "𝔼", spanText "["] ++ pair.spans ++ #[spanText ".1] ", spanRef ref "≤", spanText " "] ++
        exact.spans ++ #[spanText " ", spanRef ref "≤", spanText " ", spanRef ref "𝔼", spanText "["] ++
        pair.spans ++ #[spanText ".2]"]
    tight := false }

meta initialize do
  registerRule ``RePPL.Inference.Core.Bounds.upperBoundEReal
    (readDirectionalBound ``RePPL.Inference.Core.Bounds.upperBoundEReal false)
  registerRule ``RePPL.Inference.Core.Bounds.lowerBoundEReal
    (readDirectionalBound ``RePPL.Inference.Core.Bounds.lowerBoundEReal true)
  registerRule ``RePPL.Inference.Core.Bounds.sandwichEReal
    (readSandwichBound ``RePPL.Inference.Core.Bounds.sandwichEReal)
  registerRule ``RePPL.Inference.Core.Bounds.upperBoundExt
    (readDirectionalBound ``RePPL.Inference.Core.Bounds.upperBoundExt false)
  registerRule ``RePPL.Inference.Core.Bounds.lowerBoundExt
    (readDirectionalBound ``RePPL.Inference.Core.Bounds.lowerBoundExt true)
  registerRule ``RePPL.Inference.Core.Bounds.sandwichExt
    (readSandwichBound ``RePPL.Inference.Core.Bounds.sandwichExt)
  registerRule ``RePPL.Inference.Core.Bounds.upperBoundReal
    (readDirectionalBound ``RePPL.Inference.Core.Bounds.upperBoundReal false)
  registerRule ``RePPL.Inference.Core.Bounds.lowerBoundReal
    (readDirectionalBound ``RePPL.Inference.Core.Bounds.lowerBoundReal true)
  registerRule ``RePPL.Inference.Core.Bounds.sandwichReal
    (readSandwichBound ``RePPL.Inference.Core.Bounds.sandwichReal)

meta initialize registerRule ``RePPL.Inference.Density.Calibration.PosteriorAgreementAt fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let joint ← readOrFallback args[args.size - 2]!
  let candidate ← readOrFallback args[args.size - 1]!
  return {
    text := s!"PosteriorAgreement({joint.text}, {candidate.text})"
    spans := compactSpans <|
      #[spanRef ``RePPL.Inference.Density.Calibration.PosteriorAgreementAt "PosteriorAgreement", spanText "("] ++
        joint.spans ++ #[spanText ", "] ++ candidate.spans ++ #[spanText ")"] }

meta initialize registerRule ``Probability.Measure.Pi.IsProduct fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let law ← readOrFallback args[args.size - 2]!
  let factor := args[args.size - 1]!
  let factorRead ← match factor with
    | .lam _ _ body _ =>
        if !body.hasLooseBVars then readOrFallback body else readOrFallback factor
    | _ => readOrFallback factor
  return {
    text := s!"{law.text} = ({factorRead.text})^⊗"
    spans := compactSpans <|
      law.spans ++ #[spanText " ", spanRef ``Probability.Measure.Pi.IsProduct "=", spanText " ("] ++
        factorRead.spans ++ #[spanText ")^⊗"]
    tight := false }

meta initialize registerRule ``Probability.Statistics.SimultaneousECDF.uniformFin fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 1 do failure
  let count ← readOrFallback args.back!
  return {
    text := s!"Uniform(Fin {count.argument})"
    spans := compactSpans <|
      #[spanRef ``Probability.Statistics.SimultaneousECDF.uniformFin "Uniform", spanText "(Fin "] ++
        count.argSpans ++ #[spanText ")"] }

meta initialize registerRule ``Probability.Inference.jointDrawRankMeasure fun term => do
  let args := term.getAppArgs
  let joint ← match args[args.size - 5]? with
    | some expr => readOrFallback expr
    | none => pure (Read.ofRef ``Probability.Inference.jointDrawRankMeasure "joint")
  return {
    text := s!"RankLaw({joint.text})"
    spans := compactSpans <|
      #[spanRef ``Probability.Inference.jointDrawRankMeasure "RankLaw", spanText "("] ++
        joint.spans ++ #[spanText ")"] }

meta initialize registerRule ``Probability.Inference.ProperlyWeighted fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let target ← readOrFallback args[args.size - 2]!
  let sampler ← readOrFallback args[args.size - 1]!
  return {
    text := s!"ProperlyWeighted({target.text}, {sampler.text})"
    spans := compactSpans <|
      #[spanRef ``Probability.Inference.ProperlyWeighted "ProperlyWeighted", spanText "("] ++
        target.spans ++ #[spanText ", "] ++ sampler.spans ++ #[spanText ")"] }

meta initialize registerRule ``Probability.Inference.UnbiasedEstimate fun term => do
  let args := term.getAppArgs
  unless args.size ≥ 2 do failure
  let target ← readOrFallback args[args.size - 2]!
  let est ← readOrFallback args[args.size - 1]!
  return {
    text := s!"UnbiasedEstimate({target.text}, {est.text})"
    spans := compactSpans <|
      #[spanRef ``Probability.Inference.UnbiasedEstimate "UnbiasedEstimate", spanText "("] ++
        target.spans ++ #[spanText ", "] ++ est.spans ++ #[spanText ")"] }

end RePPL.Inference.Derive.Reading

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
