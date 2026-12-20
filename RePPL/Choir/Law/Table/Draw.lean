module

public import RePPL.Choir.Semantics.Draw.Step
public import RePPL.Choir.Law.Table.Weights
public import Probability.Measure.Uniform.Band
public import Probability.Measure.Integral.Lebesgue.Algebra
public import Probability.Measure.Integral.Lebesgue.Measure
public import Probability.Measure.Additive.Restrict
meta import Trust.Claim

@[expose] public section

/-! # A threshold tree under the uniform draw

The block a live draw runs grows a threshold tree, and `integrate` turns the
tree into a table. The table's rows, at their weights, integrate an extended
integrand as the uniform measure integrates the leaf the tree selects at each
draw, over the band the table covers. The integrand is any function into the
extended nonnegative reals, so a leaf may continue into a measure of infinite
mass, and the leaves need no measurable structure: each band the tree cuts is
measurable, and the integrand is constant on each.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Draw

open RePPL.Ch
open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction

export Carrier.UniformPartition (uniform01_band lintegral_restrict_congr restrict_unitBand_split)

/-- The table `integrate` answers integrates any extended integrand as the
uniform measure integrates the leaf the tree selects, over the band inside the
unit interval the endpoints denote. -/
@[trust_claim] theorem lintegral_integrate {α : Type} (integrand : α → ENNReal) :
    (tree : Semantics.Draw.Step.Core.Step α) →
      ∀ (lower upper : Exact.Term) {table : Exact.Table α},
        Semantics.Draw.Step.Core.integrate lower upper tree = some table →
          Dedekind.le Dedekind.zero lower.denote →
          Dedekind.le upper.denote Dedekind.one →
          lintegral (uniform01.restrict (unitBand lower.denote upper.denote))
              (fun point => integrand (tree.at point.val)) = Weights.weigh table integrand
  | .leaf value, lower, upper, table, found, nonnegative, atMostOne => by
      rcases Semantics.Draw.Step.integrate_leaf found with ⟨empty, rfl⟩ | ⟨nonempty, wide, rfl⟩
      · rw [unitBand_empty empty, Measure.restrict_empty, lintegral_zero_measure,
          Weights.weigh_zero]
      · have ordered := Dedekind.le_of_lt (Dedekind.lt_of_not_le wide)
        change lintegral _ (fun _ => integrand value) = _
        rw [lintegral_const, Measure.restrict_apply_univ,
          uniform01_band _ _ nonnegative ordered atMostOne]
        change _ = ENNReal.add (ENNReal.mul _ (integrand value)) ENNReal.zero
        rw [ENNReal.add_zero, ENNReal.mul_comm,
          ENNReal.ofReal_of_nonnegative (Dedekind.sub_nonnegative ordered)]
        congr 2
        exact NNReal.ext (Exact.Term.denote_difference upper lower).symm
  | .branch threshold below above, lower, upper, table, found, nonnegative, atMostOne => by
      rcases Semantics.Draw.Step.integrate_branch found with ⟨empty, rfl⟩ |
          ⟨_, cut, rise, first, second, cutFound, riseFound, firstFound, secondFound, rfl⟩
      · rw [unitBand_empty empty, Measure.restrict_empty, lintegral_zero_measure,
          Weights.weigh_zero]
      · have cutEqual := Semantics.Draw.Step.smaller_denote cutFound
        have riseEqual := Semantics.Draw.Step.larger_denote riseFound
        have lowHalf : lintegral (uniform01.restrict (unitBand lower.denote cut.denote))
              (fun point =>
                integrand
                  ((Semantics.Draw.Step.Core.Step.branch threshold below above).at point.val)) =
            lintegral (uniform01.restrict (unitBand lower.denote cut.denote))
              (fun point => integrand (below.at point.val)) :=
          lintegral_restrict_congr uniform01 (unitBand_measurable _ _) fun point member => by
            have both := Carrier.UniformPartition.lt_smaller_iff.mp (cutEqual ▸ member.2)
            rw [Semantics.Draw.Step.Core.Step.at, ite_eq_left both.2]
        have highHalf : lintegral (uniform01.restrict (unitBand rise.denote upper.denote))
              (fun point =>
                integrand
                  ((Semantics.Draw.Step.Core.Step.branch threshold below above).at point.val)) =
            lintegral (uniform01.restrict (unitBand rise.denote upper.denote))
              (fun point => integrand (above.at point.val)) :=
          lintegral_restrict_congr uniform01 (unitBand_measurable _ _) fun point member => by
            have both := Carrier.UniformPartition.larger_le_iff.mp (riseEqual ▸ member.1)
            rw [Semantics.Draw.Step.Core.Step.at, ite_eq_right (not_lt_iff_le.mpr both.2)]
        rw [restrict_unitBand_split _ _ threshold.denote, lintegral_add_measure, Weights.weigh_add,
          ← cutEqual, ← riseEqual, lowHalf, highHalf,
          lintegral_integrate integrand below lower cut firstFound nonnegative
            (cutEqual ▸ Dedekind.le_trans (Carrier.UniformPartition.smaller_le_left _ _) atMostOne),
          lintegral_integrate integrand above rise upper secondFound
            (riseEqual ▸ Dedekind.le_trans nonnegative (Carrier.UniformPartition.left_le_larger _ _))
            atMostOne]

/-- The band used by the executable uniform integrator omits only its null
upper endpoint. This is the restriction identity already used in Draw. -/
theorem uniform01_restrict_unit :
    Probability.Measure.Real.uniform01.restrict
        (Probability.Measure.Real.unitBand (Exact.Term.rat 0).denote (Exact.Term.rat 1).denote) =
      Probability.Measure.Real.uniform01 := by
  simpa only [Exact.Term.denote_rat, Dedekind.ofRat_zero,
    Dedekind.ofRat_one] using Carrier.UniformPartition.uniform01_restrict_unit

/-- A uniform draw's integral of the leaf a tree selects is the table
`integrate` answers over the whole unit interval: the band misses only the
point one, which the uniform measure does not see. -/
@[trust_claim] theorem lintegral_integrate_unit {α : Type} (integrand : α → ENNReal)
    (tree : Semantics.Draw.Step.Core.Step α) {table : Exact.Table α}
    (found : Semantics.Draw.Step.Core.integrate (.rat 0) (.rat 1) tree = some table) :
    lintegral uniform01 (fun point => integrand (tree.at point.val)) =
      Weights.weigh table integrand := by
  have zero : (Exact.Term.rat 0).denote = Dedekind.zero := by
    rw [Exact.Term.denote_rat, Dedekind.ofRat_zero]
  have one : (Exact.Term.rat 1).denote = Dedekind.one := by
    rw [Exact.Term.denote_rat, Dedekind.ofRat_one]
  rw [← uniform01_restrict_unit]
  exact lintegral_integrate integrand tree _ _ found (zero ▸ Dedekind.le_refl _)
    (one ▸ Dedekind.le_refl _)

end RePPL.Choir.Law.Table.Draw
