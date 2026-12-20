module

public import Probability.Measure.Product
public import Probability.QuasiBorel.Equality
public import Probability.QuasiBorel.Measurable.Basic

/-!
# Key equality from a measurable diagonal

Over a measurable source, a measurable space whose diagonal is measurable in
the product σ-algebra has a quasi-Borel equality test
(`KeyEquality.ofMeasurableDiagonal`). The event that a random pair is diagonal
is the preimage of the diagonal under the paired plot, and the test glues the
two constant Boolean plots along it.

The diagonal premise is discharged at its measure owner: by an injective
natural code on a discrete space (`Measure.Space.discrete_diagonal_measurable`),
with no inhabitant, and on the reals by `Measure.Real.real_diagonal_measurable`.

This presentation and `Space.tags` are not identified here. They agree only
where a comparison theorem is proved.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel

public section

universe u w

variable {Ω : Type u}

open Classical in
/-- Equality on a measurable space with a measurable diagonal is a morphism. -/
theorem KeyEquality.ofMeasurableDiagonal (space : Probability.Measure.Space Ω) {α : Type w}
    (target : Probability.Measure.Space α)
    (diagonal : (Probability.Measure.Space.product target target).Measurable
      (fun pair : α × α => pair.1 = pair.2)) :
    KeyEquality (Space.ofMeasurable space target) := by
  refine of_test
    ⟨fun pair => if pair.1 = pair.2 then Sum.inr () else Sum.inl (), ?_⟩ ?_
  · intro random accepted
    have paired : Probability.Measure.MeasurableMap space (Probability.Measure.Space.product target target)
        random :=
      Probability.Measure.Space.pair_measurable accepted.1 accepted.2
    exact Space.ite_random (paired diagonal)
      ((Space.sum (Space.terminal _) (Space.terminal _)).constant (Sum.inr ()))
      ((Space.sum (Space.terminal _) (Space.terminal _)).constant (Sum.inl ()))
  · intro x y
    by_cases equal : x = y <;> simp [equal, Hom.apply] <;> exact rfl

end

end Probability.QuasiBorel
