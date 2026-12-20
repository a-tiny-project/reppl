module

public import RePPL.Ch.Meaning.Fold.Emission
public import RePPL.Ch.Surface
public import RePPL.Choir.Law.Refinement
public import RePPL.Choir.Law.Fusion.Default
public import RePPL.Choir.Dialect.Inspect
import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Ch.Meaning.Fold.Emission
meta import RePPL.Choir.Dialect.Inspect
meta import RePPL.Choir.Law.Fusion.Default
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.DeferredEmission

open Probability RePPL Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Fold.Emission
open Ch.Meaning.Space.Monad Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open Choir Choir.Lower

abbrev Input : Ty := ty% List 𝔹
abbrev Answer : Ty := ty% 𝔹 × 𝔹

def sensor : Fold.Program [Input] .bool .bool .prob .prob where
  State := .bool
  initial := ch% events ⊢ pure false
  step := ch% events, on, toggle ⊢ pure (if toggle then (if on then false else true) else on)
  finish := ch% events, on ⊢ do
    let u ← uniform
    return u < (if on then (3/4) else (1/4))
  initialSafe := by safe
  stepSafe := by safe
  finishSafe := by safe

ch def everyReading (events : Input) ⊢ Prob Answer := (each sensor).run events

ch def lastReading (events : Input) ⊢ Prob Answer := (last sensor).run events

@[trust_claim] theorem delay : Rewrite.LawRefines everyReading lastReading :=
  Fold.Emission.refines sensor (Safe.var _)

theorem everyReading_safe : Safe everyReading Measure.Set.univ :=
  (each sensor).run_safe (Safe.var _)

@[trust_claim] theorem moduleLaw :
    lowerWithinAt .exact lastReading = some (moduleAt .exact lastReading) ∧
      Dialect.Module.lawAt Input Answer (moduleAt .exact lastReading) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space Answer))
          (meaning everyReading everyReading_safe)) :=
  Choir.Law.Open.lowerWithinAt_refines delay everyReading_safe
    (.program (last sensor) ⟨rfl, rfl⟩ rfl (.lowered rfl) (.lowered rfl) (.lowered rfl))

end Examples.DeferredEmission
