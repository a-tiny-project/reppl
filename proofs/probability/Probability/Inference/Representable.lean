module

public import Probability.Inference.Weighting
public import Probability.Measure.Additive.SFinite
public import Probability.Analysis.Count.Geometric

/-! Properly weighted representations of s-finite targets.

A target with a properly weighted representation is s-finite: its barycenter is
the image of a probability weighted by a finite weight. On an inhabited space
the converse holds (`exists_properlyWeighted_of_sfinite`).

Split an s-finite target into finite components `μₙ`, and give component `n` the
positive share `pₙ` of the geometric law at one half. The representation draws
`n` with probability `pₙ`, then `x` from `μₙ` normalized, and carries the weight
`μₙ(univ) / pₙ`. The draws at `n` contribute `μₙ` to the barycenter, so the
contributions sum to the target. A component of zero mass carries the weight
zero at a fixed point instead, and contributes nothing; this is where the space
must be inhabited.

The target may have infinite mass. Its representation then has unbounded
weights, since a bounded weight gives a finite barycenter.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace Probability.Inference

open Probability.Real Probability.Measure
open Probability.Measure.Real (UnitInterval)
open Probability.Real.Construction.Dedekind (lt le selection)

public section

noncomputable section

universe u

variable {α : Type u} {space : Space α}

/-! ### Positive shares that sum to one -/

private theorem half_positive : lt Construction.Dedekind.zero (selection.ofRat (1 / 2)) := by
  rw [← Construction.Dedekind.ofRat_zero]
  exact (Construction.Dedekind.ofRat_lt_iff 0 (1 / 2)).mpr (by decide +kernel)

private theorem half_below_one : lt (selection.ofRat (1 / 2)) Construction.Dedekind.one := by
  rw [← Construction.Dedekind.ofRat_one]
  exact (Construction.Dedekind.ofRat_lt_iff (1 / 2) 1).mpr (by decide +kernel)

/-- One half, as a success probability. -/
private def half : UnitInterval :=
  ⟨selection.ofRat (1 / 2), Construction.Dedekind.le_of_lt half_positive,
    Construction.Dedekind.le_of_lt half_below_one⟩

/-- The share of component `n`: the geometric mass at one half. -/
private def share (count : Nat) : NNReal :=
  Analysis.Count.Geometric.mass (selection.ofRat (1 / 2)) count

private theorem power_positive {base : selection.Carrier}
    (positive : lt Construction.Dedekind.zero base) :
    ∀ count : Nat, lt Construction.Dedekind.zero (Analysis.Real.SignedSeries.power base count)
  | 0 => by
    rw [Analysis.Real.SignedSeries.power_zero]
    exact Construction.Dedekind.one_positive
  | count + 1 => by
    rw [Analysis.Real.SignedSeries.power_succ]
    exact Construction.Dedekind.mul_positive positive (power_positive positive count)

private theorem share_ne_zero (count : Nat) : share count ≠ NNReal.zero := by
  intro vanishing
  rw [share, Analysis.Count.Geometric.mass_of_positive half_positive,
    NNReal.ofReal_eq_zero_iff] at vanishing
  exact (Construction.Dedekind.mul_positive half_positive
    (power_positive (Construction.Dedekind.sub_positive_iff.mpr half_below_one) count)).2
    vanishing

private theorem share_total :
    ENNReal.tsum (fun count => ENNReal.finite (share count)) = ENNReal.one := by
  have total := (Analysis.Count.Geometric.law_isProbability half).univ_eq_one
  rw [Analysis.Count.Geometric.law, Analysis.Count.ofMass_univ] at total
  exact total

/-! ### One component -/

/-- The total mass of a finite measure, as a finite weight. -/
private def totalMass (measure : Measure space) (finite : Measure.IsFinite measure) : NNReal :=
  Classical.choose (ENNReal.exists_finite_of_finite finite.univ_finite)

private theorem totalMass_spec (measure : Measure space) (finite : Measure.IsFinite measure) :
    measure Set.univ = ENNReal.finite (totalMass measure finite) :=
  Classical.choose_spec (ENNReal.exists_finite_of_finite finite.univ_finite)

private theorem pairing_measurable (space : Space α) (weight : NNReal) :
    MeasurableMap space (Space.product space nonnegativeBorel) fun point => (point, weight) :=
  Space.pair_measurable (MeasurableMap.identity space)
    (MeasurableMap.constant space nonnegativeBorel weight)

/-- The weighted draws of one component at share `share`: a draw from the
component normalized, at weight mass over share, scaled to total `share`. A
component of zero mass puts the share on the weight zero at `point`. -/
private def piece (point : α) (measure : Measure space) (mass share : NNReal) :
    Measure (Space.product space nonnegativeBorel) := by
  classical
  exact if mass = NNReal.zero then
      Measure.smul (ENNReal.finite share) (Measure.dirac _ (point, NNReal.zero))
    else
      Measure.smul (ENNReal.finite (NNReal.div NNReal.one (NNReal.div mass share)))
        (measure.map (fun value => (value, NNReal.div mass share))
          (pairing_measurable space (NNReal.div mass share)))

private theorem ratio_ne_zero {mass share : NNReal} (massNonzero : mass ≠ NNReal.zero)
    (shareNonzero : share ≠ NNReal.zero) : NNReal.div mass share ≠ NNReal.zero := by
  intro vanishing
  have restored := NNReal.div_mul_cancel mass shareNonzero
  rw [vanishing, NNReal.zero_mul] at restored
  exact massNonzero restored.symm

private theorem piece_univ (point : α) (measure : Measure space) {mass share : NNReal}
    (total : measure Set.univ = ENNReal.finite mass) (shareNonzero : share ≠ NNReal.zero) :
    piece point measure mass share Set.univ = ENNReal.finite share := by
  unfold piece
  split
  · rw [Measure.smul_apply_measurable _ _ (Space.univ _), Measure.dirac_apply_univ,
      ENNReal.mul_one]
  · rename_i massNonzero
    rw [Measure.smul_apply_measurable _ _ (Space.univ _),
      Measure.map_apply _ _ (pairing_measurable space _) (Space.univ _)]
    change ENNReal.mul _ (measure Set.univ) = _
    rw [total, ENNReal.finite_mul_finite]
    refine congrArg ENNReal.finite ?_
    have restored := NNReal.div_mul_cancel mass shareNonzero
    calc NNReal.mul (NNReal.div NNReal.one (NNReal.div mass share)) mass
        = NNReal.mul (NNReal.div NNReal.one (NNReal.div mass share))
            (NNReal.mul (NNReal.div mass share) share) := by rw [restored]
      _ = NNReal.mul (NNReal.mul (NNReal.div NNReal.one (NNReal.div mass share))
            (NNReal.div mass share)) share := (NNReal.mul_assoc _ _ _).symm
      _ = share := by
        rw [NNReal.div_mul_cancel NNReal.one (ratio_ne_zero massNonzero shareNonzero),
          NNReal.one_mul]

private theorem piece_lintegral (point : α) (measure : Measure space) {mass share : NNReal}
    (total : measure Set.univ = ENNReal.finite mass) (shareNonzero : share ≠ NNReal.zero)
    {function : α → ENNReal} (measurable : ENNRealMeasurable space function) :
    lintegral (piece point measure mass share)
        (fun draw => ENNReal.mul (drawWeight draw) (function draw.1)) =
      lintegral measure function := by
  unfold piece
  split
  · rename_i massZero
    have empty : measure = Measure.zero space :=
      (Measure.eq_zero_iff_univ_eq_zero measure).mpr
        (total.trans (congrArg ENNReal.finite massZero))
    rw [lintegral_smul_measure, lintegral_dirac _ _ (weighted_integrand_measurable measurable),
      empty, lintegral_zero_measure]
    change ENNReal.mul _ (ENNReal.mul ENNReal.zero _) = ENNReal.zero
    rw [ENNReal.zero_mul, ENNReal.mul_zero]
  · rename_i massNonzero
    rw [lintegral_smul_measure, lintegral_map _ _ (pairing_measurable space _)
      (weighted_integrand_measurable measurable)]
    change ENNReal.mul _ (lintegral measure fun value =>
      ENNReal.mul (ENNReal.finite (NNReal.div mass share)) (function value)) = _
    rw [lintegral_smul _ _ measurable, ← ENNReal.mul_assoc, ENNReal.finite_mul_finite,
      NNReal.div_mul_cancel NNReal.one (ratio_ne_zero massNonzero shareNonzero)]
    exact ENNReal.one_mul _

/-! ### The representation -/

/-- An s-finite target on an inhabited space has a properly weighted
representation. -/
theorem exists_properlyWeighted_of_sfinite (point : α) {target : Measure space}
    (sfinite : Measure.SFinite target) :
    ∃ weighted, ProperlyWeighted target weighted := by
  let mass := fun count => totalMass (sfinite.components count) (sfinite.finite count)
  refine ⟨Measure.sum fun count =>
    piece point (sfinite.components count) (mass count) (share count),
    properlyWeighted_iff_lintegral.mpr ⟨⟨?_⟩, fun function measurable => ?_⟩⟩
  · rw [Measure.sum_apply _ (Space.univ _)]
    refine (ENNReal.tsum_congr fun count => ?_).trans share_total
    exact piece_univ point _ (totalMass_spec _ _) (share_ne_zero count)
  · rw [lintegral_sum_measure]
    refine Eq.trans ?_ (congrArg (fun measure => lintegral measure function) sfinite.sum_eq)
    rw [lintegral_sum_measure]
    exact ENNReal.tsum_congr fun count =>
      piece_lintegral point _ (totalMass_spec _ _) (share_ne_zero count) measurable

end

end

end Probability.Inference
