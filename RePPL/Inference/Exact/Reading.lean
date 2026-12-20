module

public import RePPL.Inference.Core.Reading
public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Inference.Exact.Law
public meta import RePPL.Inference.Core.Reading
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # How the laws a request states are read

The rules for the constants a law request's proposition is built from. A law
family applied at the parameters is the measure the program denotes there,
written `⟦program θ⟧`. The encoding that carries the parameters into the
program's environment is left out: `θ` stands for the parameters on both of
its sides. -/

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Exact.Reading

open Lean Meta Core.Reading

/-- A term read through the parameters' encoding, when it is the encoding
applied. -/
meta def encoded? (term : Expr) : Option Expr :=
  let term := term.consumeMData
  if term.isAppOf ``Probability.QuasiBorel.Hom.apply && term.getAppNumArgs ≥ 2 &&
      (term.appFn!.appArg!.isAppOf ``Encoded.lawEncoding) then
    some term.appArg!
  else none

/-- `⟦family place⟧`: the measure a family of laws gives at a place. -/
meta def denoted (family place : Expr) : ReadM Read := do
  let family ← read family
  let place ← read ((encoded? place).getD place)
  unless family.tight && place.tight do failure
  let text := s!"⟦{family.text} {place.text}⟧"
  let parts := #[spanText "⟦"] ++ family.spans ++ #[spanText " "] ++ place.spans ++ #[spanText "⟧"]
  return {
    text
    spans := #[spanRefParts `RePPL.Ch.Meaning.Safe.Meaning.meaning parts] }

meta initialize registerRule ``Probability.QuasiBorel.Hom.apply fun term => do
  unless term.getAppNumArgs ≥ 2 do failure
  if let some place := encoded? term then return ← read place
  denoted term.appFn!.appArg! term.appArg!

meta initialize registerRule ``Probability.Measure.Kernel.toFun fun term => do
  unless term.getAppNumArgs ≥ 2 do failure
  let kernel := term.appFn!.appArg!.headBeta
  let law :=
    if kernel.isAppOf ``Probability.QuasiBorel.SFinite.toKernel then kernel.appArg!.headBeta
    else kernel
  let family :=
    if law.isAppOf ``Probability.QuasiBorel.Hom.comp && law.getAppNumArgs ≥ 2 &&
        law.appArg!.isAppOf ``Encoded.lawEncoding then law.appFn!.appArg!
    else law
  denoted family term.appArg!

meta initialize registerRule ``Probability.QuasiBorel.SFinite.bind fun term => do
  unless term.getAppNumArgs ≥ 2 do failure
  let measure ← read term.appFn!.appArg!
  let kernel ← read term.appArg!
  return {
    text := s!"bind {measure.argument} {kernel.argument}"
    spans := compactSpans <|
      #[spanRef ``Probability.QuasiBorel.SFinite.bind "bind", spanText " "] ++
        measure.argSpans ++ #[spanText " "] ++ kernel.argSpans
    tight := false }

meta initialize registerRule ``Probability.QuasiBorel.SFinite.weightedLane fun term => do
  unless term.getAppNumArgs == 1 do failure
  return {
    text := "(x, w) ↦ w · δ x"
    spans := #[spanRefParts ``Probability.QuasiBorel.SFinite.weightedLane
      #[spanText "(x, w) ↦ w · ", spanRef ``Probability.Measure.Measure.dirac "δ", spanText " x"]]
    tight := false }

meta initialize registerRule ``Probability.Measure.lintegral fun term => do
  unless term.getAppNumArgs ≥ 2 do failure
  let measure ← read term.appFn!.appArg!
  let integrand ← match term.appArg! with
    | .lam _ _ body _ => if body.hasLooseBVars then failure else read body
    | other => read other
  return {
    text := s!"∫ {integrand.argument} d{measure.argument}"
    spans := compactSpans <|
      #[spanRef ``Probability.Measure.lintegral "∫", spanText " "] ++
        integrand.argSpans ++ #[spanText " d"] ++ measure.argSpans
    tight := false }

meta initialize registerRule ``Probability.Real.ENNReal.one fun _ =>
  return Read.ofRef ``Probability.Real.ENNReal.one "1"

end RePPL.Inference.Exact.Reading

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
