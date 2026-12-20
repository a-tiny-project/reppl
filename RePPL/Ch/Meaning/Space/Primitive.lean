module

public import RePPL.Ch.Meaning.Space.Monad
public import RePPL.Ch.Meaning.Space.Types
public import RePPL.Ch.Carrier.Law.Function
public import RePPL.Ch.Carrier.Law.Giry
public import RePPL.Ch.Carrier.Lanes
public import RePPL.Ch.Carrier.Presentation
public import Probability.QuasiBorel.Measurable.Pi
public import Probability.QuasiBorel.Probability.StandardBorel
public import Probability.QuasiBorel.SFinite.Score
meta import Trust.Claim

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-!
# Primitive laws

Each primitive's law is a Giry law carried across the standard-Borel
isomorphism between Giry laws and quasi-Borel probability laws. The comparison
lemmas below read the Giry law back out.
-/

namespace RePPL.Ch.Meaning.Space.Primitive

open Probability Probability.QuasiBorel

/-- The Uniform primitive's law: the uniform law on the unit interval, carried to
the quasi-Borel unit interval. -/
@[trust_claim] noncomputable def uniformLaw :
    (Monad.laws .prob (Types.space (.real .unitInterval))).Carrier :=
  Carrier.Law.Function.uniformQBSLaw

/-- The Uniform law is the quasi-Borel uniform law already built from the
standard-Borel unit interval. -/
@[trust_claim] theorem uniformLaw_eq : uniformLaw = Carrier.Law.Function.uniformQBSLaw := rfl

/-- Reading the Uniform law back across the isomorphism recovers the uniform
law on the unit interval.

`uniformLaw` is the primitive's quasi-Borel probability law. `toGiry` converts
it to the ordinary probability measure on the standard-Borel unit interval,
and `.val` forgets the mass-one certification. The equality is with the exact
continuous uniform measure, not a finite pseudorandom grid. -/
@[trust_claim] theorem uniformLaw_toGiry :
    (Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .unitInterval)) uniformLaw).val =
      Measure.Real.uniform01 :=
  Carrier.Law.Function.uniformQBSLaw_measure

/-- A tensor of weights, read as the measurable product of weights that the
kernel semantics draws a lane from. Each coordinate evaluates the tensor at
one index. -/
@[trust_claim] noncomputable def tensorWeights (count : Nat) :
    Hom (Types.space (.tensor [count] (.real .nonneg)))
      (Space.ofMeasurable Measure.Real.borel
        (Measure.Space.pi fun _ : Syntax.Type.Shape.Index [count] => nonnegativeBorel)) :=
  Hom.comp (Space.piToMeasurable Measure.Real.borel fun _ => nonnegativeBorel)
    (Space.tuple fun index =>
      Hom.comp (Space.evaluate _ _)
        (Space.pair (Hom.identity _) (Hom.constant _ (Types.space (.index [count])) index)))

@[trust_claim] theorem tensorWeights_apply (count : Nat)
    (weights : (Types.space (.tensor [count] (.real .nonneg))).Carrier) :
    tensorWeights count weights = fun index => weights index :=
  rfl

@[trust_claim] noncomputable def categoricalValue (count : Nat) [NeZero count] :
    Hom (Types.space (.tensor [count] (.real .nonneg)))
      (Monad.laws .prob (Types.space (.index [count]))) :=
  Hom.comp
    (Probability.StandardBorel.ofGiryHom
      (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.index [count])))
    (Hom.comp
      (Carrier.Law.Giry.giryKernelValue (Carrier.Lanes.laneDraw count)
        (Carrier.Lanes.laneDraw_markov count))
      (tensorWeights count))

/-- Reading the categorical law back across the isomorphism recovers the
kernel semantics' lane draw at the same weights.

`count` must be positive and `weights` contains a finite nonnegative weight
for each index. `toGiry` converts the quasi-Borel law to an ordinary measure.
`laneDraw` draws an index proportionally to its weight when the total is
positive and uniformly over the indices when all weights are zero. The
comparison includes that zero-total case. -/
@[trust_claim] theorem categoricalValue_toGiry (count : Nat) [NeZero count]
    (weights : (Types.space (.tensor [count] (.real .nonneg))).Carrier) :
    (Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.index [count]))
        (categoricalValue count weights)).val =
      Carrier.Lanes.laneDraw count (fun index => weights index) :=
  congrArg Subtype.val (Probability.StandardBorel.toGiry_ofGiry _ _)

/-- A primitive's law at its argument tuple. -/
@[trust_claim] noncomputable def primitiveValue :
    (primitive : Syntax.Core.Prim) →
      Hom (Types.environment primitive.parameters)
        (Monad.laws primitive.grade (Types.space primitive.result))
  | .uniform => Hom.constant _ _ uniformLaw
  | .require _ => Hom.comp (Monad.Laws.unit .prob _) (Space.first _ _)

theorem primitiveValue_require_apply {ty : Syntax.Type.Ty}
    (requirement : Syntax.Core.ExecutionRequirement ty)
    (arguments : (Types.environment [ty]).Carrier) :
    primitiveValue (.require requirement) arguments = Monad.Laws.unit .prob _ arguments.1 :=
  rfl

/-- Scoring a nonnegative weight is the s-finite law of that weight on the
unit point. The weight enters the extended reals through the measurable
embedding that defines its measurable space. -/
@[trust_claim] noncomputable def scoreValue :
    Hom (Types.space (.real .nonneg)) (Monad.laws .sfin (Types.space .unit)) :=
  Hom.comp (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (Types.space .unit) ()))
    (Hom.comp SFinite.score (Hom.ofMeasurable Probability.Measure.Real.finite_measurable))

@[trust_claim] theorem scoreValue_apply (weight : (Types.space (.real .nonneg)).Carrier) :
    scoreValue weight =
      SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (Types.space .unit) ())
        (SFinite.score (Real.ENNReal.finite weight)) :=
  rfl

end RePPL.Ch.Meaning.Space.Primitive
