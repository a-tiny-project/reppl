module

public import RePPL.Inference.ADEV.Sound
public import RePPL.Inference.ADEV.Reverse.Staging
meta import Trust.Claim

@[expose] public section

/-! The staged root.

A sound build of a real-valued program estimates the fold's value and slope
along every line that stays valid near its point. A staging of its generated
program moves those estimates onto its latent law. So the staged readouts
`x · b` and `dx · b + x · db`, read off a law that no direction moves, estimate
the same value and slope in every direction (`Staging.lineEstimates`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Continuous.ADEV

open Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open Probability.Inference.Derivative.Continuous (Estimates)
open RePPL.Inference.ADEV.Reverse.Interface

namespace Staging

variable {ty : Ty} {grade : Grade} {program : Code [ty] grade (ty% ℝ)} {side : Side}

/-- Under a sound build, the latent law's staged readouts estimate the fold's
value and slope along every line that stays valid near its point. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Staging.lineEstimates
    (euclidean : ADEV.Requests.Directional.Euclidean ty) {valid : ty.denote base → Prop}
    (built : ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (ADEV.Rules.Loss.identity [ty] (ADEV.Sound.validDomain valid) side))
    (staging : ADEV.Reverse.Staging euclidean.trackedCtx
      (trivial : ADEV.Reverse.Staging.Tracked (.real .all)) built.generated)
    (point direction : ty.denote base)
    (inside : NearZeroOn side fun step => valid (euclidean.line point direction step)) :
    Estimates (staging.law (point, ()))
      (fun sample =>
        (ADEV.Reverse.Staging.stagedReadout (staging.primal (point, ()) sample)
          (staging.tangent (point, ()) sample
            (ADEV.Reverse.Staging.lineDirection euclidean point direction))).1)
      (fun sample =>
        (ADEV.Reverse.Staging.stagedReadout (staging.primal (point, ()) sample)
          (staging.tangent (point, ()) sample
            (ADEV.Reverse.Staging.lineDirection euclidean point direction))).2)
      (ADEV.Sound.foldExpectation euclidean built point)
      (ADEV.Sound.foldSlope euclidean built point direction) := by
  have estimates := (ADEV.Sound.built_line euclidean built point direction inside).2.2
  have kernel :=
    staging.reconstructs (point, ()) (ADEV.Reverse.Staging.lineDirection euclidean point direction)
  rw [ADEV.Reverse.Staging.zipEnv_line] at kernel
  rw [kernel,
    Probability.Inference.Derivative.Continuous.Estimates.map_iff _ _ _
      ((ADEV.Rules.Loss.identity [ty]).primalReadout_measurable
        (ADEV.Dual.lineJet euclidean point direction, ()))
      ((ADEV.Rules.Loss.identity [ty]).tangentReadout_measurable
        (ADEV.Dual.lineJet euclidean point direction, ()))] at estimates
  exact estimates

end Staging

end RePPL.Inference.Continuous.ADEV
