module

public import Probability.Inference.Density
public import Probability.Inference.Weighting
public import Probability.Measure.Additive.Atom
public import Probability.Measure.Integral.Density.Atoms
public import Probability.Discrete.Finite.Interpretation
meta import Trust.Claim

@[expose] public section

/-! Equations of measures read at one point.

An agreement route states a density equation. Read at a measurable point, it
becomes an equation of masses, which law lemmas can reduce. Masses that differ
at one point refute the equation (`IsDensity.apply_singleton`), and masses that
agree at every point of a countable carrier prove it (`isDensity_of_atoms`). -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Refute.Point

open Probability.Measure Probability.Real
open Probability.Inference

universe u

variable {α : Type u} {space : Space α}

/-- Integrating against a measure restricted to one point weighs the
integrand's value there by the point's mass. -/
@[trust_claim] theorem lintegral_restrict_singleton (measure : Measure space) {point : α}
    (pointMeasurable : space.Measurable (Set.singleton point)) (function : α → ENNReal) :
    lintegral (measure.restrict (Set.singleton point)) function =
      ENNReal.mul (function point) (measure (Set.singleton point)) :=
  Probability.Measure.lintegral_restrict_singleton measure pointMeasurable function

/-- A reweighted measure's mass at a point is the weight there times the
point's mass. -/
@[trust_claim] theorem withDensity_apply_singleton (measure : Measure space) (density : α → ENNReal)
    {point : α} (pointMeasurable : space.Measurable (Set.singleton point)) :
    measure.withDensity density (Set.singleton point) =
      ENNReal.mul (density point) (measure (Set.singleton point)) :=
  Measure.withDensity_singleton _ _ pointMeasurable

/-- A finite measure's mass at a measurable point is its table's integral of
the point's decidable indicator, so a closed table's mass reduces in the
kernel. -/
@[trust_claim] theorem toMeasure_apply_singleton [DecidableEq α]
    (measure : Probability.Discrete.FiniteMeasure α) {point : α}
    (pointMeasurable : space.Measurable (Set.singleton point)) :
    measure.toMeasure space (Set.singleton point) =
      (measure.integral fun value => if value = point then 1 else 0).toENNReal := by
  rw [Probability.Discrete.FiniteMeasure.toMeasure_apply _ _ pointMeasurable]
  refine congrArg _ (congrArg _ (funext fun value => ?_))
  by_cases same : value = point <;> simp [Set.singleton, same]

/-- Rationals are equal as extended reals exactly when they are equal. -/
@[trust_claim] theorem toENNReal_eq_iff {left right : Probability.Discrete.NNRat} :
    left.toENNReal = right.toENNReal ↔ left = right :=
  ⟨fun equal => Probability.Discrete.NNRat.toENNReal_injective equal, congrArg _⟩

/-- `Bool.toNat` tells the two points of `Bool` apart. -/
theorem boolToNat_injective : Function.Injective Bool.toNat := by
  intro left right
  cases left <;> cases right <;> decide

/-- A point mass's mean weight is the weight at the point. -/
@[trust_claim] theorem lintegral_dirac_finite (value : NNReal) :
    lintegral (Measure.dirac (Probability.Measure.Real.nonnegativeBorel) value)
        (fun weight => ENNReal.finite weight) = ENNReal.finite value :=
  lintegral_dirac _ _ weight_value_measurable

/-- A density, read at a measurable point: the candidate's mass there is the
density there times the base's mass. -/
@[trust_claim] theorem IsDensity.apply_singleton {candidate base : Measure space}
    {density : α → ENNReal} (isDensity : Measure.IsDensity candidate base density) {point : α}
    (pointMeasurable : space.Measurable (Set.singleton point)) :
    candidate (Set.singleton point) = ENNReal.mul (density point) (base (Set.singleton point)) :=
  isDensity.apply_singleton pointMeasurable

@[trust_claim] theorem isDensity_iff_at_point {candidate base : Measure space}
    {density : α → ENNReal} {point : α} (measurable : space.Measurable (Set.singleton point)) :
    Measure.IsDensity candidate base density ↔
      candidate (Set.singleton point) = ENNReal.mul (density point) (base (Set.singleton point)) ∧
      Measure.IsDensity (candidate.restrict (Set.complement (Set.singleton point)))
        (base.restrict (Set.complement (Set.singleton point))) density :=
  Measure.isDensity_iff_at_point measurable

/-- A density is checked at points: on a countable carrier whose points are
measurable, a candidate whose mass at every point is the density there times
the base's mass has that density. -/
@[trust_claim] theorem isDensity_of_atoms (code : α → Nat) (injective : Function.Injective code)
    (singletons : ∀ value, space.Measurable (Set.singleton value)) {candidate base : Measure space}
    {density : α → ENNReal}
    (atoms : ∀ value,
      candidate (Set.singleton value) = ENNReal.mul (density value) (base (Set.singleton value))) :
    Measure.IsDensity candidate base density :=
  (Measure.isDensity_iff_atoms code injective singletons).2 atoms

end RePPL.Inference.Derive.Refute.Point
