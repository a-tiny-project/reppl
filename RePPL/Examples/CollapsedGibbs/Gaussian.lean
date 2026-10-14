import RePPL.Examples.CollapsedGibbs.Step
import RePPL.Examples.CollapsedFilter.Conjugate

set_option autoImplicit false

/-! # The collapsed Gibbs scan for the Gaussian mixture

Appendix D's table of means (`CollapsedFilter.block`) is a key certificate:
each item's score is the Gaussian density of its observation at the value,
which reads no assignment, and the body is the Normal prior at every key. Its
mass and posterior at a key are the conjugate evidence and the Normal law at
the final parameters (`CollapsedFilter.block_scored`). The leave-one-out scan
over a Pitman–Yor mixture of Gaussians therefore keeps the collapsed posterior
(`gaussian_scan_invariant`).
-/

namespace RePPL.Examples.CollapsedGibbs

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Examples.CollapsedFilter RePPL.Distributions
open Problib Problib.Real Problib.Measure Problib.Inference
open Problib.Real.Construction.Dedekind
open scoped Problib.Real.Grind

noncomputable section

variable {context : Ctx} {n : Nat} {priorVariance likelihoodVariance : Val context .positive}
  {observations : Fin n → Val context .real}
  (priorI : Interpretable priorVariance) (likelihoodI : Interpretable likelihoodVariance)
  (observationsI : ∀ item, Interpretable (observations item))

include priorI likelihoodI observationsI in
/-- Each item's score is the Gaussian density of its observation, at every
assignment. -/
theorem block_ignores :
    (block priorVariance likelihoodVariance observations).ScoresIgnore (block_ready priorI likelihoodI observationsI) :=
  fun item value first second outer => by
    have read : ∀ assignment : (space (Assignment n)).Carrier,
        interpret ((block priorVariance likelihoodVariance observations).score item)
            ((block_ready priorI likelihoodI observationsI).score item) (value, (assignment, outer)) =
          Analysis.Gaussian.density value (interpret likelihoodVariance likelihoodI outer).val
            (interpret (observations item) (observationsI item) outer) := fun assignment => by
      refine (itemWeight_call ((observations item).rename beneathValue) (.var .head)
        (likelihoodVariance.rename beneathValue) ((observationsI item).rename beneathValue) (by exact True.intro)
        (likelihoodI.rename beneathValue) _ _).trans ?_
      rw [interpret_rename_at likelihoodVariance likelihoodI beneathValue _ _ outer (fun _ => rfl),
        interpret_rename_at (observations item) (observationsI item) beneathValue _ _ outer (fun _ => rfl)]
      rfl
    exact (read first).trans (read second).symm

include priorI likelihoodI observationsI in
/-- The body is the Normal prior at every key. -/
theorem block_bodyIgnores :
    (block priorVariance likelihoodVariance observations).BodyIgnoresKey (block_ready priorI likelihoodI observationsI) :=
  fun first second outer => by
    have read : ∀ key, lawMeasure .prob (block_ready priorI likelihoodI observationsI).firstOrder
        (interpret (block priorVariance likelihoodVariance observations).body
          (block_ready priorI likelihoodI observationsI).body (key, outer)) =
          Normal.kernel (Normal.decode (interpret (.pair (.real 0) (priorVariance.weaken .nat))
            ⟨True.intro, priorI.rename _⟩ (key, outer))) := fun key =>
      gaussian_call_law (.pair (.real 0) (priorVariance.weaken .nat)) ⟨True.intro, priorI.rename _⟩
        (PitmanYor.means_interpretable priorI) (key, outer)
    have pair : ∀ key : Nat, interpret (.pair (.real 0) (priorVariance.weaken .nat)) ⟨True.intro, priorI.rename _⟩
        ((key, outer) : (environment (.nat :: context)).Carrier) =
          (interpret (.real 0 : Val context .real) True.intro outer, interpret priorVariance priorI outer) :=
      fun key => Prod.ext rfl (interpret_rename_at priorVariance priorI (Renaming.weaken Ty.nat) (priorI.rename _)
        (key, outer) outer fun _ => rfl)
    rw [read first, read second, pair first, pair second]

/-- Appendix D's table of means as a key certificate. -/
def gaussianCertificate : KeyCertificate context n .real where
  block := block priorVariance likelihoodVariance observations
  ready := block_ready priorI likelihoodI observationsI
  ignores := block_ignores priorI likelihoodI observationsI
  bodyIgnores := block_bodyIgnores priorI likelihoodI observationsI
  mass := keyMass priorVariance likelihoodVariance observations
  massI := keyMass_interpretable priorI likelihoodI observationsI
  posterior := keyPosterior priorVariance likelihoodVariance observations
  posteriorI := keyPosterior_interpretable priorI likelihoodI observationsI
  scored := fun ⟨key, assignment, outer⟩ => block_scored priorI likelihoodI observationsI assignment outer key

/-- The leave-one-out scan over a Pitman–Yor mixture of Gaussians keeps the
collapsed posterior. -/
@[trust_claim] theorem gaussian_scan_invariant {n : Nat} {observations : Fin (n + 1) → Val context .real}
    (observationsI : ∀ item, Interpretable (observations item)) (outer : (environment context).Carrier)
    {θ d : selection.Carrier} (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) :
    KernelInvariant (target (gaussianCertificate priorI likelihoodI observationsI) outer θ d)
      (scan (gaussianCertificate priorI likelihoodI observationsI) outer θ d) :=
  scan_invariant _ outer θ d regime

end

end RePPL.Examples.CollapsedGibbs
