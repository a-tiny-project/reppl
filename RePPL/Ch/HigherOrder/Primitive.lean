import RePPL.Ch.HigherOrder.Monad
import RePPL.Ch.HigherOrder.Types
import RePPL.Ch.Semantics.Analytic
import RePPL.Ch.Semantics.Function
import RePPL.Ch.Semantics.Giry
import RePPL.Ch.Semantics.Lanes
import RePPL.Ch.Semantics.Presentation
import Problib.QuasiBorel.Measurable.Pi
import Problib.QuasiBorel.Probability.StandardBorel
import Problib.QuasiBorel.SFinite.Score
import Trust.Claim

set_option autoImplicit false

/-!
# Primitive laws

Each primitive's law is a Giry law carried across the standard-Borel
isomorphism between Giry laws and quasi-Borel probability laws. The comparison
lemmas below read the Giry law back out.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

/-- A real library call reads the measurable function the kernel semantics
reads. -/
@[trust_claim] noncomputable def realFunctionValue (function : RealFunction) :
    Hom (space .real) (space .real) :=
  Hom.ofMeasurable (Semantics.realFunction_measurable function)

@[trust_claim] theorem realFunctionValue_apply (function : RealFunction) (value : (space .real).Carrier) :
    realFunctionValue function value = Semantics.realFunction function value :=
  rfl

/-- The Uniform primitive's law: the uniform law on the unit interval, carried to
the quasi-Borel unit interval. -/
@[trust_claim] noncomputable def uniformLaw : (laws .prob (space .unitInterval)).Carrier :=
  Semantics.uniformQBSLaw

/-- The Uniform law is the quasi-Borel uniform law already built from the
standard-Borel unit interval. -/
@[trust_claim] theorem uniformLaw_eq : uniformLaw = Semantics.uniformQBSLaw :=
  rfl

/-- Reading the Uniform law back across the isomorphism recovers the uniform
law on the unit interval. -/
@[trust_claim] theorem uniformLaw_toGiry :
    (Probability.StandardBorel.toGiry
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.unitInterval) uniformLaw).val =
      Measure.Real.uniform01 :=
  Semantics.uniformQBSLaw_measure

/-- A tensor of weights, read as the measurable product of weights that the
kernel semantics draws a lane from. Each coordinate evaluates the tensor at
one index. -/
@[trust_claim] noncomputable def tensorWeights (count : Nat) :
    Hom (space (.tensor [count] .nnreal))
      (Space.ofMeasurable Measure.Real.borel
        (Measure.Space.pi fun _ : Shape.Index [count] => Inference.weightSpace)) :=
  Hom.comp (Space.piToMeasurable Measure.Real.borel fun _ => Inference.weightSpace)
    (Space.tuple fun index =>
      Hom.comp (Space.evaluate _ _)
        (Space.pair (Hom.identity _) (Hom.constant _ (space (.index [count])) index)))

@[trust_claim] theorem tensorWeights_apply (count : Nat) (weights : (space (.tensor [count] .nnreal)).Carrier) :
    tensorWeights count weights = fun index => weights index :=
  rfl

/-- The categorical primitive's law at its weights: the kernel semantics' lane
draw, carried to the quasi-Borel lane index. -/
@[trust_claim] noncomputable def categoricalValue (count : Nat) [NeZero count] :
    Hom (space (.tensor [count] .nnreal)) (laws .prob (space (.index [count]))) :=
  Hom.comp
    (Probability.StandardBorel.ofGiryHom
      (Semantics.FirstOrder.standardBorel (Semantics.FirstOrder.index [count])))
    (Hom.comp (Semantics.giryKernelValue (Semantics.laneDraw count) (Semantics.laneDraw_markov count))
      (tensorWeights count))

/-- Reading the categorical law back across the isomorphism recovers the
kernel semantics' lane draw at the same weights. -/
@[trust_claim] theorem categoricalValue_toGiry (count : Nat) [NeZero count]
    (weights : (space (.tensor [count] .nnreal)).Carrier) :
    (Probability.StandardBorel.toGiry
      (Semantics.FirstOrder.standardBorel (Semantics.FirstOrder.index [count]))
      (categoricalValue count weights)).val =
      Semantics.laneDraw count (fun index => weights index) :=
  congrArg Subtype.val (Probability.StandardBorel.toGiry_ofGiry _ _)

/-- A primitive's law at its argument tuple. -/
@[trust_claim] noncomputable def primitiveValue : (primitive : Prim) →
    Hom (environment primitive.parameters) (laws primitive.grade (space primitive.result))
  | .uniform => Hom.constant _ _ uniformLaw
  | .categorical count nonzero _ =>
      Hom.comp (@categoricalValue count nonzero) (Space.first _ _)

/-- Scoring a nonnegative weight is the s-finite law of that weight on the
unit point. The weight enters the extended reals through the measurable
embedding that defines its measurable space. -/
@[trust_claim] noncomputable def scoreValue : Hom (space .nnreal) (laws .sfin (space .unit)) :=
  Hom.comp (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ()))
    (Hom.comp SFinite.score
      (Hom.ofMeasurable (Measure.Space.comap_map Real.ENNReal.finite Measure.ennrealBorel)))

@[trust_claim] theorem scoreValue_apply (weight : (space .nnreal).Carrier) :
    scoreValue weight =
      SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
        (SFinite.score (Real.ENNReal.finite weight)) :=
  rfl

end RePPL.Ch.HigherOrder
