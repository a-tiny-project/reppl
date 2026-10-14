import RePPL.Ch.Finite.Representation
import Trust.Claim

/-! # Reading a rational table's measure

A table whose weights are rational literals is a rational table read as terms
(`Table.rational?_spec`). Its measure is then the rational table's measure, so
an answer that sums rational weights, such as a mass, an integral or the weight
of a region, is a statement about the kernel.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Probability

/-- A rational table read as terms represents the rational table's measure. -/
@[trust_claim] theorem embedTable_ofFinite {ty : Ty} (evidence : FirstOrder ty)
    (measure : FiniteMeasure (ty.denote base)) :
    embedTable evidence (Table.ofFinite measure) =
      (measure.map (embed evidence)).toMeasure evidence.space := by
  rw [embedTable, Table.ofFinite_map, Table.toMeasure_ofFinite]

/-- Whether a value lies in a region, as a rational weight. -/
noncomputable def regionWeight {carrier : Type} (region : Set carrier) (value : carrier) : NNRat :=
  if @decide (region value) (Classical.propDecidable _) then 1 else 0

/-- The measure a rational table represents assigns a measurable region the
table's weight of that region. -/
@[trust_claim] theorem embedTable_ofFinite_apply {ty : Ty} (evidence : FirstOrder ty)
    (measure : FiniteMeasure (ty.denote base)) {region : Set (ty.denote Semantics.base)}
    (measurable : evidence.space.Measurable region) :
    embedTable evidence (Table.ofFinite measure) region =
      (measure.integral fun value => regionWeight region (embed evidence value)).toENNReal := by
  rw [embedTable_ofFinite, FiniteMeasure.toMeasure_apply _ _ measurable,
    FiniteMeasure.integral_map]
  rfl

end RePPL.Ch.Finite
