module

public import Probability.Measure.Integral.Real.Piecewise
public import Probability.Inference.Derivative.Continuous.Integral
public import Probability.Analysis.Real.Splice
import Probability.Real.Arithmetic

set_option autoImplicit false

namespace Probability.Inference.Derivative.Continuous.Threshold

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open scoped Probability.Real.AC

universe u
variable {α : Type u} {space : Space α}

open Classical in
@[expose] public noncomputable def read (coordinate : α → Carrier) (inside outside : Carrier → Carrier)
    (parameter : Carrier) (sample : α) : Carrier :=
  if lt (coordinate sample) parameter then inside parameter else outside parameter

@[expose] public noncomputable def belowMass (measure : Measure space) (coordinate : α → Carrier)
    (parameter : Carrier) : Carrier :=
  ENNReal.toReal (measure (Set.preimage coordinate (Iio parameter)))

@[expose] public noncomputable def mean (total : Carrier) (below inside outside : Carrier → Carrier)
    (parameter : Carrier) : Carrier :=
  add (mul (below parameter) (inside parameter)) (mul (sub total (below parameter)) (outside parameter))

@[expose] public noncomputable def slope (total below rate inside outside dInside dOutside : Carrier) : Carrier :=
  add (add (mul below dInside) (mul (sub total below) dOutside)) (mul rate (sub inside outside))

public theorem integral {measure : Measure space} (finite : Measure.IsFinite measure)
    {coordinate : α → Carrier} (measurable : MeasurableMap space borel coordinate)
    (inside outside : Carrier → Carrier) (parameter : Carrier) :
    HasRealIntegral measure (read coordinate inside outside parameter)
      (mean (ENNReal.toReal (measure Set.univ)) (belowMass measure coordinate) inside outside parameter) :=
  hasRealIntegral_ite_const_of_finite finite (measurable (measurable_iio parameter)) _ _

public theorem hasDerivative_mean {total point rate dInside dOutside : Carrier}
    {below inside outside : Carrier → Carrier} (mass : HasDerivative below point rate)
    (first : HasDerivative inside point dInside) (second : HasDerivative outside point dOutside) :
    HasDerivative (mean total below inside outside) point
      (slope total (below point) rate (inside point) (outside point) dInside dOutside) := by
  have derivative := hasDerivative_add (hasDerivative_mul mass first)
    (hasDerivative_mul (hasDerivative_sub (hasDerivative_const total point) mass) second)
  rw [zero_sub, neg_mul] at derivative
  have equal : slope total (below point) rate (inside point) (outside point) dInside dOutside =
      add (add (mul rate (inside point)) (mul (below point) dInside))
        (add (neg (mul rate (outside point))) (mul (sub total (below point)) dOutside)) := by
    unfold slope
    rw [mul_sub, sub_eq_add_neg (mul rate (inside point))]
    ac_rfl
  rw [equal]
  exact derivative

@[expose] public noncomputable def mixedMean (measure : Measure space) (coordinate : α → Carrier)
    (atom : α) (weight : NNReal) (inside outside : Carrier → Carrier) (parameter : Carrier) : Carrier :=
  add (mean (ENNReal.toReal (measure Set.univ)) (belowMass measure coordinate) inside outside parameter)
    (mul weight.toReal (strictSplice (coordinate atom) outside inside parameter))

public theorem integral_add_atom {measure : Measure space} (finite : Measure.IsFinite measure)
    {coordinate : α → Carrier} (measurable : MeasurableMap space borel coordinate)
    (atom : α) (weight : NNReal) (inside outside : Carrier → Carrier) (parameter : Carrier) :
    HasRealIntegral (Measure.add measure (Measure.smul (ENNReal.finite weight) (Measure.dirac space atom)))
      (read coordinate inside outside parameter)
      (mixedMean measure coordinate atom weight inside outside parameter) :=
  add_hasRealIntegral (integral finite measurable inside outside parameter)
    (smul_hasRealIntegral _ _ _ (hasRealIntegral_dirac space atom
      (measurable_piecewise (measurable (measurable_iio parameter))
        (MeasurableMap.constant _ _ _) (MeasurableMap.constant _ _ _))))

public theorem hasDerivative_iff_of_integrals {measure : Measure space} (finite : Measure.IsFinite measure)
    {coordinate : α → Carrier} (measurable : MeasurableMap space borel coordinate)
    {atom : α} {weight : NNReal} {inside outside objective : Carrier → Carrier} {point d : Carrier}
    (certified : IsNeighborhood (fun t => HasRealIntegral
      (Measure.add measure (Measure.smul (ENNReal.finite weight) (Measure.dirac space atom)))
      (read coordinate inside outside t) (objective t)) point) :
    HasDerivative objective point d ↔ HasDerivative (mixedMean measure coordinate atom weight inside outside) point d := by
  have agree : IsNeighborhood (fun t => objective t = mixedMean measure coordinate atom weight inside outside t) point :=
    certified.mono fun step law => law.unique (integral_add_atom finite measurable atom weight inside outside (add point step))
  exact ⟨HasDerivative.congr_near agree, HasDerivative.congr_near (agree.mono fun _ h => h.symm)⟩

public theorem hasDerivative_at_atom_iff {measure : Measure space} {coordinate : α → Carrier}
    {atom : α} {weight : NNReal} {inside outside : Carrier → Carrier} {rate dInside dOutside d : Carrier}
    (mass : HasDerivative (belowMass measure coordinate) (coordinate atom) rate)
    (first : HasDerivative inside (coordinate atom) dInside)
    (second : HasDerivative outside (coordinate atom) dOutside) :
    let p := coordinate atom
    let background := slope (ENNReal.toReal (measure Set.univ)) (belowMass measure coordinate p) rate
      (inside p) (outside p) dInside dOutside
    HasDerivative (mixedMean measure coordinate atom weight inside outside) p d ↔
      (weight.toReal = zero ∨ (inside p = outside p ∧ dInside = dOutside)) ∧
      d = add background (mul weight.toReal dOutside) := by
  dsimp only
  have smooth := hasDerivative_mean (total := ENNReal.toReal (measure Set.univ)) mass first second
  by_cases absent : weight.toReal = zero
  · have equal : mixedMean measure coordinate atom weight inside outside =
        mean (ENNReal.toReal (measure Set.univ)) (belowMass measure coordinate) inside outside := by
      funext t
      rw [mixedMean, absent, zero_mul, add_zero]
    simp only [equal, absent, zero_mul, add_zero, true_or, true_and]
    exact ⟨fun h => h.unique smooth, fun h => h ▸ smooth⟩
  · simp only [absent, false_or]
    exact (hasDerivative_add_mul_strictSplice_iff smooth absent second.left (first.atSide .right)).trans
      ⟨fun ⟨v, s, d⟩ => ⟨⟨v, s⟩, d⟩, fun ⟨⟨v, s⟩, d⟩ => ⟨v, s, d⟩⟩

public theorem hasDerivative_off_atom {measure : Measure space} {coordinate : α → Carrier}
    {atom : α} {weight : NNReal} {inside outside : Carrier → Carrier} {point rate dInside dOutside : Carrier}
    (away : coordinate atom ≠ point)
    (mass : HasDerivative (belowMass measure coordinate) point rate)
    (first : HasDerivative inside point dInside) (second : HasDerivative outside point dOutside) :
    HasDerivative (mixedMean measure coordinate atom weight inside outside) point
      (add (slope (ENNReal.toReal (measure Set.univ)) (belowMass measure coordinate point) rate
        (inside point) (outside point) dInside dOutside)
        (mul weight.toReal (read coordinate (fun _ => dInside) (fun _ => dOutside) point atom))) := by
  apply hasDerivative_add (hasDerivative_mean mass first second)
  apply hasDerivative_smul
  rcases lt_trichotomy (coordinate atom) point with past | equal | before
  · rw [read, ite_eq_left past]
    exact (hasDerivative_strictSplice_of_lt past).2 first
  · exact False.elim (away equal)
  · rw [read, ite_eq_right (not_lt_iff_le.mpr before.1)]
    exact (hasDerivative_strictSplice_of_gt before).2 second

end Probability.Inference.Derivative.Continuous.Threshold
