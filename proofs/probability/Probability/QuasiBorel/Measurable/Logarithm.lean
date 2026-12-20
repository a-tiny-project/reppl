module

public import Probability.QuasiBorel.Measurable.Positive
public import Probability.QuasiBorel.Measurable.Sum
public import Probability.Analysis.Logarithm.Coordinate

/-!
# Log coordinates as quasi-Borel isomorphisms

Over any measurable source, the two measurable equivalences of the log
coordinates are quasi-Borel isomorphisms. `positiveLogHom` and `positiveExpHom`
carry `ℝ>0 ≅ ℝ`. `encodeHom` and `decodeHom` carry `ℝ≥0 ≅ Unit + ℝ`, where the
coordinate side is the quasi-Borel sum of the unit and the reals, the space of
RePPL's `.sum .unit .real`. Each hom is `Hom.ofMeasurable` of its measurable map,
followed or preceded on the coordinate side by the isomorphism between the
generated sum and the sum of generated spaces.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel

open Probability.Measure hiding Space
open Probability.Measure.Real (Carrier Positive positiveBorel borel)
open Probability.Real (NNReal ENNReal)
open Probability.Analysis.Logarithm (Coordinate encode decode coordinateBorel)

universe u

variable {Ω : Type u}

noncomputable section

/-- The log coordinate of the positive reals, a quasi-Borel morphism. -/
public def positiveLogHom (source : Probability.Measure.Space Ω) :
    Hom (positiveSpace source) (Space.ofMeasurable source borel) :=
  Hom.ofMeasurable Positive.log_measurable

/-- The exponential into the positive reals, a quasi-Borel morphism. -/
public def positiveExpHom (source : Probability.Measure.Space Ω) :
    Hom (Space.ofMeasurable source borel) (positiveSpace source) :=
  Hom.ofMeasurable Positive.exp_measurable

public theorem positiveLogHom_apply (source : Probability.Measure.Space Ω) (value : Positive) :
    positiveLogHom source value = value.log := by
  unfold positiveLogHom
  rfl

public theorem positiveExpHom_apply (source : Probability.Measure.Space Ω) (value : Carrier) :
    positiveExpHom source value = Positive.exp value := by
  unfold positiveExpHom
  rfl

public theorem positiveExpHom_comp_positiveLogHom (source : Probability.Measure.Space Ω) :
    Hom.comp (positiveExpHom source) (positiveLogHom source) =
      Hom.identity (positiveSpace source) := by
  apply Hom.ext
  intro value
  rw [Hom.comp_apply, positiveLogHom_apply, positiveExpHom_apply, Positive.exp_log]
  rfl

public theorem positiveLogHom_comp_positiveExpHom (source : Probability.Measure.Space Ω) :
    Hom.comp (positiveLogHom source) (positiveExpHom source) =
      Hom.identity (Space.ofMeasurable source borel) := by
  apply Hom.ext
  intro value
  rw [Hom.comp_apply, positiveExpHom_apply, positiveLogHom_apply, Positive.log_exp]
  rfl

/-- The quasi-Borel sum of the unit and the reals, the space of RePPL's
`.sum .unit .real`. -/
public abbrev coordinateSpace (source : Probability.Measure.Space Ω) :=
  Space.sum (Space.ofMeasurable source (Probability.Measure.Space.discrete Unit))
    (Space.ofMeasurable source borel)

/-- Zero-extended log coordinates, a quasi-Borel morphism into the sum. -/
public def encodeHom (source : Probability.Measure.Space Ω) :
    Hom (Space.ofMeasurable source Probability.Measure.Real.nonnegativeBorel)
      (coordinateSpace source) :=
  Hom.comp (Space.sumOfMeasurable source _ _) (Hom.ofMeasurable Probability.Analysis.Logarithm.encode_measurable)

/-- Decoding out of the sum, a quasi-Borel morphism. -/
public def decodeHom (source : Probability.Measure.Space Ω) :
    Hom (coordinateSpace source)
      (Space.ofMeasurable source Probability.Measure.Real.nonnegativeBorel) :=
  Hom.comp (Hom.ofMeasurable Probability.Analysis.Logarithm.decode_measurable)
    (Space.sumToMeasurable source _ _)

public theorem encodeHom_apply (source : Probability.Measure.Space Ω) (value : NNReal) :
    encodeHom source value = encode value := by
  unfold encodeHom
  rfl

public theorem decodeHom_apply (source : Probability.Measure.Space Ω) (value : Coordinate) :
    decodeHom source value = decode value := by
  unfold decodeHom
  rfl

public theorem decodeHom_comp_encodeHom (source : Probability.Measure.Space Ω) :
    Hom.comp (decodeHom source) (encodeHom source) =
      Hom.identity
        (Space.ofMeasurable source Probability.Measure.Real.nonnegativeBorel) := by
  apply Hom.ext
  intro value
  rw [Hom.comp_apply, encodeHom_apply, decodeHom_apply,
    Probability.Analysis.Logarithm.decode_encode]
  rfl

public theorem encodeHom_comp_decodeHom (source : Probability.Measure.Space Ω) :
    Hom.comp (encodeHom source) (decodeHom source) = Hom.identity (coordinateSpace source) := by
  apply Hom.ext
  intro value
  exact (congrArg (encodeHom source) (decodeHom_apply source value)).trans
    ((encodeHom_apply source _).trans (Probability.Analysis.Logarithm.encode_decode value))

end

end Probability.QuasiBorel
