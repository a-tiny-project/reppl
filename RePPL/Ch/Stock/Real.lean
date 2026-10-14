import RePPL.Ch.Stock.Discrete
import Problib.Measure.Additive.Comap.Finite
import Problib.Measure.Real.Finiteness
import Trust.Claim

/-! Lebesgue stocks on real carriers. Pulling volume along a measurable
embedding gives restricted volume on its range, rather than a normalized law. -/

set_option autoImplicit false

namespace RePPL.Ch.Stock

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Semantics

/-- Volume on a real subcarrier is the pullback along its measurable inclusion. -/
@[trust_claim] noncomputable def realCarrier {α : Type} {space : Space α}
    (inclusion : MeasurableEmbedding space borel) : MeasureData space :=
  ⟨volume.comap inclusion, volumeSFinite.comap inclusion⟩

/-- Inclusion recovers precisely the volume restricted to the carrier's range. -/
@[trust_claim] theorem realCarrier_map {α : Type} {space : Space α}
    (inclusion : MeasurableEmbedding space borel) :
    (realCarrier inclusion).measure.map inclusion.function inclusion.measurable =
      volume.restrict (Problib.Measure.Set.range inclusion.function) :=
  Measure.map_comap volume inclusion

/-- Lebesgue measure on the real line. -/
noncomputable def real : MeasureData FirstOrder.real.space := ⟨volume, volumeSFinite⟩

/-- Lebesgue measure on the positive ray, read on the existing subtype carrier. -/
noncomputable def positive : MeasureData FirstOrder.positive.space :=
  realCarrier (MeasurableEmbedding.subtype (Ioi zero) (measurable_ioi zero))

/-- Lebesgue measure on the closed unit interval. -/
noncomputable def unitInterval : MeasureData FirstOrder.unitInterval.space :=
  realCarrier (MeasurableEmbedding.subtype unitSet (measurable_icc zero one))

@[trust_claim] theorem nnreal_range : Problib.Measure.Set.range NNReal.toReal = Ici zero := by
  apply Problib.Measure.Set.ext
  intro value
  exact ⟨fun ⟨point, equal⟩ => equal ▸ point.property,
    fun member => ⟨⟨value, member⟩, rfl⟩⟩

/-- The nonnegative carrier uses its established extended-real pullback space.
Its inclusion and clamp are measurable inverses on the inclusion's range. -/
@[trust_claim] noncomputable def nnrealInclusion :
    MeasurableEmbedding FirstOrder.nnreal.space borel :=
  MeasurableEmbedding.ofLeftInverse NNReal.toReal NNReal.ofReal NNReal.ofReal_toReal
    nnrealToReal_measurable toNNReal_measurable
    (by rw [nnreal_range]; exact measurable_ici zero)

/-- Lebesgue measure on the nonnegative ray. -/
noncomputable def nnreal : MeasureData FirstOrder.nnreal.space := realCarrier nnrealInclusion

end RePPL.Ch.Stock
