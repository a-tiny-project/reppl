module

public import Probability.Measure.Integral.Real
public import Probability.Measure.Additive.Finite
import Probability.Measure.Additive.Partition

set_option autoImplicit false

namespace Probability.Measure

open Probability.Real Probability.Real.Construction.Dedekind Probability.Measure.Real

universe u

private theorem lintegral_ite_const {α : Type u} {space : Space α} (measure : Measure space)
    {region : Set α} (measurable : space.Measurable region) (insideMass outsideMass : NNReal)
    (inside : measure region = ENNReal.finite insideMass)
    (outside : measure (Set.complement region) = ENNReal.finite outsideMass)
    (first second : NNReal) :
    lintegral measure
        (ennrealPiecewise region (fun _ => ENNReal.finite first) (fun _ => ENNReal.finite second)) =
      ENNReal.finite
        (NNReal.add (NNReal.mul first insideMass) (NNReal.mul second outsideMass)) := by
  rw [lintegral_piecewise measure measurable,
    lintegral_const, lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    inside, outside, ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
  rfl

public theorem hasRealIntegral_ite_const {α : Type u} {space : Space α} (measure : Measure space)
    {region : Set α} (measurable : space.Measurable region) (insideMass outsideMass : NNReal)
    (inside : measure region = ENNReal.finite insideMass)
    (outside : measure (Set.complement region) = ENNReal.finite outsideMass)
    (first second : selection.Carrier) :
    HasRealIntegral measure
      (fun point => @ite selection.Carrier (region point) (Classical.propDecidable _) first second)
      (add (mul insideMass.toReal first) (mul outsideMass.toReal second)) := by
  classical
  let positive := fun point => if region point then NNReal.ofReal first else NNReal.ofReal second
  let negative := fun point =>
    if region point then NNReal.ofReal (neg first) else NNReal.ofReal (neg second)
  have positiveEqual : (fun point => ENNReal.finite (positive point)) =
      ennrealPiecewise region (fun _ => ENNReal.finite (NNReal.ofReal first))
        (fun _ => ENNReal.finite (NNReal.ofReal second)) := by
    funext point
    by_cases member : region point <;>
      simp only [positive, ennrealPiecewise, member, ite_true, ite_false]
  have negativeEqual : (fun point => ENNReal.finite (negative point)) =
      ennrealPiecewise region (fun _ => ENNReal.finite (NNReal.ofReal (neg first)))
        (fun _ => ENNReal.finite (NNReal.ofReal (neg second))) := by
    funext point
    by_cases member : region point <;>
      simp only [negative, ennrealPiecewise, member, ite_true, ite_false]
  refine ⟨{
    positive := positive
    negative := negative
    positive_measurable := by
      rw [positiveEqual]
      exact ENNRealMeasurable.piecewise measurable
        (ENNRealMeasurable.constant space _) (ENNRealMeasurable.constant space _)
    negative_measurable := by
      rw [negativeEqual]
      exact ENNRealMeasurable.piecewise measurable
        (ENNRealMeasurable.constant space _) (ENNRealMeasurable.constant space _)
    decomposition := by
      intro point
      by_cases member : region point
      · simpa only [positive, negative, member, ite_true] using
          IntegralParts.scalar_decomposition first
      · simpa only [positive, negative, member, ite_false] using
          IntegralParts.scalar_decomposition second
    positiveMass := NNReal.add (NNReal.mul (NNReal.ofReal first) insideMass)
      (NNReal.mul (NNReal.ofReal second) outsideMass)
    negativeMass := NNReal.add (NNReal.mul (NNReal.ofReal (neg first)) insideMass)
      (NNReal.mul (NNReal.ofReal (neg second)) outsideMass)
    positive_integral := by
      rw [positiveEqual]
      exact lintegral_ite_const measure measurable insideMass outsideMass inside outside _ _
    negative_integral := by
      rw [negativeEqual]
      exact lintegral_ite_const measure measurable insideMass outsideMass inside outside _ _ },
    ?_⟩
  change sub (NNReal.add (NNReal.mul (NNReal.ofReal first) insideMass)
      (NNReal.mul (NNReal.ofReal second) outsideMass)).toReal
    (NNReal.add (NNReal.mul (NNReal.ofReal (neg first)) insideMass)
      (NNReal.mul (NNReal.ofReal (neg second)) outsideMass)).toReal = _
  rw [NNReal.toReal_add, NNReal.toReal_add, NNReal.toReal_mul, NNReal.toReal_mul,
    NNReal.toReal_mul, NNReal.toReal_mul, add_sub_add_comm, ← sub_mul, ← sub_mul,
    ← IntegralParts.scalar_decomposition first, ← IntegralParts.scalar_decomposition second,
    mul_comm first insideMass.toReal, mul_comm second outsideMass.toReal]

public theorem hasRealIntegral_ite_const_of_finite {α : Type u} {space : Space α}
    {measure : Measure space} (finite : Measure.IsFinite measure) {region : Set α}
    (measurable : space.Measurable region) (first second : Carrier) :
    HasRealIntegral measure
      (fun point => @ite Carrier (region point) (Classical.propDecidable _) first second)
      (add (mul (ENNReal.toReal (measure region)) first)
        (mul (sub (ENNReal.toReal (measure Set.univ)) (ENNReal.toReal (measure region))) second)) := by
  obtain ⟨inside, hi⟩ := ENNReal.exists_finite_of_finite (finite.apply region)
  obtain ⟨outside, ho⟩ := ENNReal.exists_finite_of_finite (finite.apply (Set.complement region))
  have total := congrArg ENNReal.toReal (measure.add_complement measurable)
  rw [hi, ho] at total
  change add inside.toReal outside.toReal = _ at total
  rw [← total, hi, ENNReal.toReal_finite, add_sub_self]
  exact hasRealIntegral_ite_const measure measurable inside outside hi ho first second

end Probability.Measure
