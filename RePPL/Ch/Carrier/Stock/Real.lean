module

public import RePPL.Ch.Carrier.Stock.Discrete
public import Probability.Measure.Additive.Comap.Finite
public import Probability.Measure.Real.Finiteness
meta import Trust.Claim

@[expose] public section

/-! Lebesgue stocks on real carriers. Pulling volume along a measurable
embedding gives restricted volume on its range, rather than a normalized law. -/

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Stock.Real

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Carrier.Base Syntax Carrier.Space

/-- Volume on a real subcarrier is the pullback along its measurable inclusion. -/
@[reducible, trust_claim] noncomputable def realCarrier {α : Type} {space : Space α}
    (inclusion : MeasurableEmbedding space borel) : Discrete.MeasureData space :=
  ⟨volume.comap inclusion, volumeSFinite.comap inclusion⟩

/-- Inclusion recovers precisely the volume restricted to the carrier's range. -/
@[trust_claim] theorem realCarrier_map {α : Type} {space : Space α}
    (inclusion : MeasurableEmbedding space borel) :
    (realCarrier inclusion).measure.map inclusion.function inclusion.measurable =
      volume.restrict (Probability.Measure.Set.range inclusion.function) :=
  Measure.map_comap volume inclusion

noncomputable def refinedInclusion (domain : Type.Domain) :
    MeasurableEmbedding (FirstOrder.real domain).space borel :=
  MeasurableEmbedding.subtype domain.Holds (domain_measurable domain)

theorem refinedInclusion_range (domain : Type.Domain) :
    Probability.Measure.Set.range (refinedInclusion domain).function = domain.Holds :=
  MeasurableEmbedding.subtype_range domain.Holds (domain_measurable domain)

@[reducible] noncomputable def refined (domain : Type.Domain) :
    Discrete.MeasureData (FirstOrder.real domain).space :=
  realCarrier (refinedInclusion domain)

theorem refined_map (domain : Type.Domain) :
    (refined domain).measure.map (refinedInclusion domain).function
        (refinedInclusion domain).measurable = volume.restrict domain.Holds := by
  rw [refined, realCarrier_map, refinedInclusion_range]

/-- Lebesgue measure on the real line. -/
@[reducible] noncomputable def real : Discrete.MeasureData (FirstOrder.real .all).space :=
  refined .all

theorem real_map :
    real.measure.map (refinedInclusion .all).function (refinedInclusion .all).measurable =
      volume := by
  rw [real, refined_map]
  exact Measure.restrict_univ volume

def realLift (value : Carrier) : (Type.Ty.real .all).denote base := ⟨value, base.in_all value⟩

theorem realLift_measurable : MeasurableMap borel (FirstOrder.real .all).space realLift :=
  subtype_measurable (MeasurableMap.identity borel)

noncomputable def realEquivalence : MeasurableEquivalence (FirstOrder.real .all).space borel where
  forward := Subtype.val
  inverse := realLift
  inverse_forward := fun _ => rfl
  forward_inverse := fun _ => rfl
  forward_measurable := (refinedInclusion .all).measurable
  inverse_measurable := realLift_measurable

theorem realEquivalence_embedding : realEquivalence.toEmbedding = refinedInclusion .all := rfl

theorem real_eq_map : real.measure = volume.map realLift realLift_measurable := by
  change volume.comap (refinedInclusion .all) = _
  rw [← realEquivalence_embedding]
  exact Measure.comap_equivalence volume realEquivalence

/-- Lebesgue measure on the positive ray, read on the existing subtype carrier. -/
noncomputable def positive : Discrete.MeasureData (FirstOrder.real .positive).space :=
  refined .positive

/-- Lebesgue measure on the nonzero reals, read on the existing subtype carrier. -/
noncomputable def nonzero : Discrete.MeasureData (FirstOrder.real .nonzero).space :=
  refined .nonzero

/-- Lebesgue measure on the ray above minus one, read on the existing subtype
carrier. -/
noncomputable def aboveMinusOne : Discrete.MeasureData (FirstOrder.real .aboveMinusOne).space :=
  refined .aboveMinusOne

/-- Lebesgue measure on the closed unit interval. -/
noncomputable def unitInterval : Discrete.MeasureData (FirstOrder.real .unitInterval).space :=
  refined .unitInterval

@[trust_claim] theorem nnreal_range : Probability.Measure.Set.range NNReal.toReal = Ici zero := by
  apply Probability.Measure.Set.ext
  intro value
  exact ⟨fun ⟨point, equal⟩ => equal ▸ point.property, fun member => ⟨⟨value, member⟩, rfl⟩⟩

@[trust_claim] noncomputable def nnrealInclusion :
    MeasurableEmbedding (FirstOrder.real .nonneg).space borel :=
  refinedInclusion .nonneg

/-- Lebesgue measure on the nonnegative ray. -/
noncomputable def nnreal : Discrete.MeasureData (FirstOrder.real .nonneg).space := refined .nonneg

end RePPL.Ch.Carrier.Stock.Real
