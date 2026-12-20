module

public import Probability.Measure.Additive.SFinite
public import Probability.Measure.Normalization
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Law

open Probability.Measure Probability.Real

universe u v w

/-- A continuous trace factorization storing an explicit trace `Space`, an s-finite joint
measure, and a measurable result map. Preserves selected factorizations under map, scaling,
and normalization without constructing syntax-directed factorizations for every term. -/
structure Factorization {alpha : Type u} (result : Space alpha) where
  Trace : Type v
  traceSpace : Space Trace
  joint : Measure traceSpace
  sfinite : Measure.SFinite joint
  resultMap : Trace → alpha
  measurable : MeasurableMap traceSpace result resultMap

namespace Factorization

variable {alpha : Type u} {result : Space alpha}

/-- The output measure obtained by pushing forward the joint trace measure along the result map. -/
noncomputable def output (factorization : Factorization.{u, v} result) : Measure result :=
  factorization.joint.map factorization.resultMap factorization.measurable

/-- The output measure inherits s-finiteness from the joint trace measure. -/
@[trust_claim] noncomputable def outputSFinite (factorization : Factorization.{u, v} result) :
    Measure.SFinite factorization.output :=
  factorization.sfinite.map factorization.resultMap factorization.measurable

/-- Pushforward of a factorization along a measurable map. -/
noncomputable def map {beta : Type w} {target : Space beta}
    (factorization : Factorization.{u, v} result) (function : alpha → beta)
    (measurable : MeasurableMap result target function) : Factorization.{w, v} target where
  Trace := factorization.Trace
  traceSpace := factorization.traceSpace
  joint := factorization.joint
  sfinite := factorization.sfinite
  resultMap := fun trace => function (factorization.resultMap trace)
  measurable := MeasurableMap.comp measurable factorization.measurable

/-- Mapping a factorization commutes with pushforward on the output measure. -/
@[trust_claim] theorem output_map {beta : Type w} {target : Space beta}
    (factorization : Factorization.{u, v} result) (function : alpha → beta)
    (measurable : MeasurableMap result target function) :
    (factorization.map function measurable).output = factorization.output.map function measurable :=
  (Measure.map_comp _ _ _ factorization.measurable measurable).symm

/-- Scaling a factorization by a finite nonnegative scalar. -/
noncomputable def smul (factorization : Factorization.{u, v} result) (factor : ENNReal)
    (finite : ENNReal.Finite factor) : Factorization.{u, v} result where
  Trace := factorization.Trace
  traceSpace := factorization.traceSpace
  joint := Measure.smul factor factorization.joint
  sfinite := factorization.sfinite.smul factor finite
  resultMap := factorization.resultMap
  measurable := factorization.measurable

/-- Scaling a factorization commutes with scalar multiplication on the output measure. -/
@[trust_claim] theorem output_smul (factorization : Factorization.{u, v} result) (factor : ENNReal)
    (finite : ENNReal.Finite factor) :
    (factorization.smul factor finite).output = Measure.smul factor factorization.output :=
  Measure.map_smul _ _ _ factorization.measurable

/-- Normalizability of the output measure implies normalizability of the joint trace measure. -/
@[trust_claim] theorem normalizable_joint (factorization : Factorization.{u, v} result)
    (defined : Measure.IsNormalizable factorization.output) :
    Measure.IsNormalizable factorization.joint := by
  have total : factorization.output Set.univ = factorization.joint Set.univ := by
    rw [output, Measure.map_apply _ _ _ result.univ, Set.preimage_univ]
  exact ⟨⟨total ▸ defined.finite.univ_finite⟩, total ▸ defined.nonzero⟩

/-- Normalization of a factorization whose output is normalizable, scaling the joint trace measure. -/
noncomputable def normalize (factorization : Factorization.{u, v} result)
    (defined : Measure.IsNormalizable factorization.output) : Factorization.{u, v} result where
  Trace := factorization.Trace
  traceSpace := factorization.traceSpace
  joint := Measure.normalize factorization.joint (factorization.normalizable_joint defined)
  sfinite := Measure.SFinite.ofFinite (Measure.normalize_isProbability _ _).to_finite
  resultMap := factorization.resultMap
  measurable := factorization.measurable

/-- Output of the normalized factorization equals the normalized output measure. -/
@[trust_claim] theorem output_normalize (factorization : Factorization.{u, v} result)
    (defined : Measure.IsNormalizable factorization.output) :
    (factorization.normalize defined).output = Measure.normalize factorization.output defined :=
  (Measure.normalize_map factorization.joint (factorization.normalizable_joint defined)
    factorization.resultMap factorization.measurable).symm

end Factorization

end RePPL.Ch.Carrier.Law
