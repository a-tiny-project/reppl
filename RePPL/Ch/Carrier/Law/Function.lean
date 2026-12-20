module

public import Probability.QuasiBorel.Probability
public import RePPL.Ch.Carrier.Uniform
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Law.Function

open Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Measure.Real (borel unitBorel UnitInterval uniform01 uniform01_isProbability)

abbrev intervalQBS := Space.ofMeasurable borel unitBorel

/-- The uniform probability law on the quasi-Borel unit interval obtained from the standard Borel unit interval law. -/
@[trust_claim] noncomputable def uniformQBSLaw : Probability.Law intervalQBS :=
  Probability.StandardBorel.ofGiry Probability.Measure.StandardBorel.unitInterval
    ⟨uniform01, uniform01_isProbability⟩

/-- The probability law on constant endofunctions over the unit interval induced by pushforward along curried projection. -/
@[trust_claim] noncomputable def uniformConstantFunctionLaw :
    Probability.Law (Space.exponential intervalQBS intervalQBS) :=
  Probability.map (Space.curry (Space.first intervalQBS intervalQBS)) uniformQBSLaw

/-- The quasi-Borel morphism evaluating an endofunction from the unit-interval exponential space at a chosen point. -/
@[trust_claim] noncomputable def uniformFunctionEvaluation (point : UnitInterval) :
    Hom (Space.exponential intervalQBS intervalQBS) intervalQBS :=
  Hom.comp (Space.evaluate intervalQBS intervalQBS)
    (Space.pair (Hom.identity (Space.exponential intervalQBS intervalQBS))
      (Hom.constant (Space.exponential intervalQBS intervalQBS) intervalQBS point))

/-- Evaluating the uniform constant function law at any point recovers the uniform probability law on the unit interval. -/
@[trust_claim] theorem uniformConstantFunctionLaw_evaluation (point : UnitInterval) :
    Probability.map (uniformFunctionEvaluation point) uniformConstantFunctionLaw =
      uniformQBSLaw := by
  unfold uniformConstantFunctionLaw
  change (Hom.comp (Probability.map (uniformFunctionEvaluation point))
    (Probability.map (Space.curry (Space.first intervalQBS intervalQBS)))) uniformQBSLaw = _
  rw [← Probability.map_comp]
  have equal : Hom.comp (uniformFunctionEvaluation point)
        (Space.curry (Space.first intervalQBS intervalQBS)) = Hom.identity intervalQBS := by
    apply Hom.ext
    intro value
    rfl
  rw [equal, Probability.map_id]
  rfl

/-- Joint two-point evaluation of the uniform constant function law factors through the diagonal pushforward of the uniform law. -/
@[trust_claim] theorem uniformConstantFunctionLaw_joint (first second : UnitInterval) :
    Probability.map
        (Space.pair (uniformFunctionEvaluation first) (uniformFunctionEvaluation second))
        uniformConstantFunctionLaw =
      Probability.map (Space.pair (Hom.identity intervalQBS) (Hom.identity intervalQBS))
        uniformQBSLaw := by
  unfold uniformConstantFunctionLaw
  change (Hom.comp
    (Probability.map (Space.pair (uniformFunctionEvaluation first) (uniformFunctionEvaluation second)))
    (Probability.map (Space.curry (Space.first intervalQBS intervalQBS)))) uniformQBSLaw = _
  rw [← Probability.map_comp]
  have equal : Hom.comp
        (Space.pair (uniformFunctionEvaluation first) (uniformFunctionEvaluation second))
        (Space.curry (Space.first intervalQBS intervalQBS)) =
      Space.pair (Hom.identity intervalQBS) (Hom.identity intervalQBS) := by
    apply Hom.ext
    intro value
    rfl
  rw [equal]

/-- The Giry probability measure underlying the uniform quasi-Borel unit interval law is the Lebesgue measure on the unit interval. -/
@[trust_claim] theorem uniformQBSLaw_measure :
    (Probability.StandardBorel.toGiry Probability.Measure.StandardBorel.unitInterval
        uniformQBSLaw).val = uniform01 :=
  congrArg Subtype.val
    (Probability.StandardBorel.toGiry_ofGiry Probability.Measure.StandardBorel.unitInterval
      (⟨uniform01, uniform01_isProbability⟩ : Giry.Law unitBorel))

end RePPL.Ch.Carrier.Law.Function
