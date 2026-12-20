module
meta import Trust.Claim

public import Examples.Studies.CollapsedGibbs.Step
public import Examples.Studies.CollapsedFilter.Conjugate
public import RePPL.Inference.Density.Distributions.Normal

@[expose] public section

set_option autoImplicit false

/-! # The collapsed Gibbs scan for the Gaussian mixture

The collapsed-filter example's table of means (`CollapsedFilter.block`) is a key certificate:
each item's score is the Gaussian density of its observation at the value,
which reads no assignment, and the body is the Normal prior at every key. Its
mass and posterior at a key are the conjugate evidence and the Normal law at
the final parameters (`CollapsedFilter.block_scored`). The leave-one-out scan
over a Pitman–Yor mixture of Gaussians therefore keeps the collapsed posterior
(`gaussian_scan_invariant`).
-/

namespace Examples.Studies.CollapsedGibbs.Gaussian

open Examples.Studies.CollapsedFilter.Support.Assignment

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe.Meaning Examples.Studies.CollapsedFilter.Support RePPL.Ch.Meaning.Space.Types Examples.Studies.CollapsedFilter.Conjugate RePPL.Distributions
open Probability Probability.Real Probability.Measure Probability.Inference
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

noncomputable section

variable {context : Ctx} {n : Nat}
  {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))} {active : Val context (.index [n + 1])}
  (priorS : Safe priorVariance Set.univ) (likelihoodS : Safe likelihoodVariance Set.univ)
  (observationsS : Safe observations Set.univ) (activeS : Safe active Set.univ)

include priorS likelihoodS observationsS activeS in
/-- Each item's score is the Gaussian density of its observation, at every
assignment. -/
theorem block_ignores :
    MemoBlock.ScoresIgnore (block priorVariance likelihoodVariance observations active)
      (block_ready priorS likelihoodS observationsS activeS) :=
  fun item value first second outer =>
    (blockScore_apply (priorVariance := priorVariance) likelihoodS observationsS activeS
        (block_ready priorS likelihoodS observationsS activeS) item value first outer).trans
      (blockScore_apply (priorVariance := priorVariance) likelihoodS observationsS activeS
        (block_ready priorS likelihoodS observationsS activeS) item value second outer).symm

include priorS likelihoodS observationsS activeS in
/-- The body is the Normal prior at every key. -/
theorem block_bodyIgnores :
    MemoBlock.BodyIgnoresKey (block priorVariance likelihoodVariance observations active)
      (block_ready priorS likelihoodS observationsS activeS) := fun first second outer => by
  have argumentS : Safe (.pair ((.rat .all ⟨0, rfl⟩)) (priorVariance.weaken .nat)) Set.univ :=
    Safe.pair (by safe) (Safe.rename _ _ priorS)
  have read : ∀ key,
      lawMeasure .prob (block_ready priorS likelihoodS observationsS activeS).firstOrder
          (meaning (block priorVariance likelihoodVariance observations active).body
            (block_ready priorS likelihoodS observationsS activeS).body (key, outer)) =
        (Normal.kernel (Normal.decode (meaning
            (.pair ((.rat .all ⟨0, rfl⟩)) (priorVariance.weaken .nat)) argumentS (key, outer)))).map
          Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := fun key =>
            gaussian_call_law (.pair ((.rat .all ⟨0, rfl⟩)) (priorVariance.weaken .nat)) argumentS
              (PitmanYorFilter.Model.means_safe priorS) (key, outer)
  have pair : ∀ key : Nat,
      meaning (.pair ((.rat .all ⟨0, rfl⟩)) (priorVariance.weaken .nat)) argumentS
          ((key, outer) : (environment (.nat :: context)).Carrier) =
        (meaning ((.rat .all ⟨0, rfl⟩) : Val context (.real .all))
            (by safe) outer, meaning priorVariance priorS outer) := fun key =>
              (pair_apply _ _ argumentS
                  (by safe) (Safe.rename _ _ priorS) (key, outer)).trans (Prod.ext
                    ((literal_apply _ _ _ _).trans (literal_apply _ _ _ _).symm)
                    (rename_at priorVariance priorS (Renaming.weaken Ty.nat)
                      (Safe.rename _ _ priorS) (key, outer) outer fun _ => rfl))
  rw [read first, read second, pair first, pair second]

/-- The collapsed-filter example's table of means as a key certificate. -/
def gaussianCertificate : Likelihood.KeyCertificate context n (.real .all) where
  block := block priorVariance likelihoodVariance observations active
  ready := block_ready priorS likelihoodS observationsS activeS
  ignores := block_ignores priorS likelihoodS observationsS activeS
  bodyIgnores := block_bodyIgnores priorS likelihoodS observationsS activeS
  mass := keyMass priorVariance likelihoodVariance observations active
  massS := keyMass_safe priorS likelihoodS observationsS activeS
  posterior := keyPosterior priorVariance likelihoodVariance observations active
  posteriorS := keyPosterior_safe priorS likelihoodS observationsS activeS
  scored := fun ⟨key, assignment, outer⟩ =>
    block_scored priorS likelihoodS observationsS activeS assignment outer key

/-- The leave-one-out scan over a Pitman–Yor mixture of Gaussians keeps the
collapsed posterior. -/
@[trust_claim] theorem gaussian_scan_invariant {n : Nat}
    {observations : Val context (.tensor [n + 1] (.real .all))}
    (observationsS : Safe observations Set.univ) (outer : (environment context).Carrier)
    {θ d : selection.Carrier} (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) :
    KernelInvariant
      (Target.target
        (gaussianCertificate (active := fullCount (current := context) (n := (n + 1))) priorS
          likelihoodS observationsS fullCount_safe)
        outer θ d)
      (Step.scan
        (gaussianCertificate (active := fullCount (current := context) (n := (n + 1))) priorS
          likelihoodS observationsS fullCount_safe)
        outer θ d) :=
  Step.scan_invariant _ outer θ d regime

end

end Examples.Studies.CollapsedGibbs.Gaussian
