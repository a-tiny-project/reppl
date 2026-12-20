module

public import RePPL.Inference.Exact.Normalized.Law
meta import Trust.Claim

@[expose] public section

/-!
# Normalization read on first-order carriers

A law's measure on a first-order carrier has the law's mass
(`lawMeasure_univ`), is normalizable exactly when the law's own measure is
(`normalizable_iff`), and the rescaled law's measure is that measure
normalized (`lawMeasure_rescale`). These are the facts a first-order proof of
normalized sampling needs to answer `Requests.Normalized.Law.normalizedAt`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Normalized.Kernel

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal)
open Ch Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values

variable {τ : Ty}

/-- A law's measure on a first-order carrier has the law's mass. -/
@[trust_claim] theorem lawMeasure_univ (o : Ch.Syntax.FirstOrder τ) (law : SFinite.Law (space τ)) :
    lawMeasure .sfin o law Set.univ = law.val Set.univ := by
  rw [lawMeasure_eq]
  refine (Measure.map_apply _ _ _ o.space.univ).trans ?_
  rw [Set.preimage_univ]
  rfl

/-- A law's measure on a first-order carrier is normalizable exactly when the
law's own measure is. -/
@[trust_claim] theorem normalizable_iff (o : Ch.Syntax.FirstOrder τ) (law : SFinite.Law (space τ)) :
    Measure.IsNormalizable (lawMeasure .sfin o law) ↔ Measure.IsNormalizable law.val := by
  constructor
  · intro ready
    exact ⟨⟨lawMeasure_univ o law ▸ ready.finite.univ_finite⟩,
      fun zero => ready.nonzero ((lawMeasure_univ o law).trans zero)⟩
  · intro ready
    exact ⟨⟨(lawMeasure_univ o law).symm ▸ ready.finite.univ_finite⟩,
      fun zero => ready.nonzero ((lawMeasure_univ o law).symm.trans zero)⟩

/-- The rescaled law's measure on a first-order carrier is the law's measure
there, normalized. -/
@[trust_claim] theorem lawMeasure_rescale (o : Ch.Syntax.FirstOrder τ) (law : SFinite.Law (space τ))
    (ready : Measure.IsNormalizable (lawMeasure .sfin o law)) :
    lawMeasure .sfin o (SFinite.rescale (space τ) law) =
      Measure.normalize (lawMeasure .sfin o law) ready := by
  have inner := (normalizable_iff o law).mp ready
  rw [lawMeasure_eq]
  show (SFinite.rescale (space τ) law).val.map _ _ = _
  rw [SFinite.rescale_eq_normalize law inner, ← Measure.normalize_map]
  exact Measure.normalize_congr (lawMeasure_eq .sfin o law).symm _ _

end RePPL.Inference.Exact.Normalized.Kernel
