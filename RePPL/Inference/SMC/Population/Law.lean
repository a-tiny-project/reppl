module

public import RePPL.Api
public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Law
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.Core.Reading
public meta import RePPL.Inference.Core.Reading
public import RePPL.Inference.Core.Algebra
public import Probability.QuasiBorel.SFinite.Weighting
meta import Trust.Claim
public import RePPL.Inference.Weighted.Request
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-!
# Weighted populations at the law

A population of `count` weighted draws is a tensor of pairs. Its lanes, in
index order, are a quasi-Borel map into Probability's populations (`lanes`),
at any result type.

`weightedPopulationAt` asks for probability code of population type whose
uniformly picked lane is a weighted sampler for the target at every
environment an encoding reaches: it qualifies the count-one request
`Requests.Law.weightedSamplerAt` through the picked lane's law
(`pickedLaneLaw`). The population's empirical law is `laneEmpirical`, and
the request says exactly that its expectation is the target
(`sat_weightedPopulationAt_empirical`): Probability's proper weighting when
the lanes have a probability law (`properlyWeighted_of_sat`).
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Law

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types

variable {context : Ctx} {X : Core.Law.QSpace}

/-- A population's lanes: the tensor's entry at each lane, in index order. -/
noncomputable def lanes (count : Nat) (result : Ty) :
    Hom (space (.tensor [count] (.product result (.real .nonneg))))
      (SFinite.Population (space result) count) :=
  Space.tuple fun lane =>
    Hom.comp (Space.evaluate (atomic (.index [count])) (space (.product result (.real .nonneg))))
      (Space.pair (Hom.identity _) (Hom.constant _ (atomic (.index [count])) (lane, ())))

/-- A lane of a population is the tensor's entry there. -/
@[trust_claim] theorem lanes_apply (count : Nat) (result : Ty)
    (population : (space (.tensor [count] (.product result (.real .nonneg)))).Carrier)
    (lane : Fin count) :
    lanes count result population lane = population (lane, ()) :=
  rfl

/-- A population's empirical law: the average of its lanes' weighted point
masses. -/
noncomputable def laneEmpirical (count : Nat) [NeZero count] (result : Ty) :
    Hom (space (.tensor [count] (.product result (.real .nonneg))))
      (SFinite.object (space result)) :=
  Hom.comp (SFinite.empirical (space result) count (Nat.pos_of_neZero count)) (lanes count result)

/-- The law of one lane picked uniformly from a population law. -/
noncomputable def pickedLaneLaw (count : Nat) [NeZero count] (result : Ty)
    (population : Core.Law.LawFamily (environment context)
      (space (.tensor [count] (.product result (.real .nonneg))))) :
    Core.Law.LawFamily (environment context) (space (.product result (.real .nonneg))) :=
  Hom.comp
    (SFinite.extend
      (Hom.comp (SFinite.uniformLanes (space result) count (Nat.pos_of_neZero count))
        (lanes count result)))
    population

/-- Law-level request specification for a properly weighted particle population
of size `count > 0` at the environments reached by `encode`: asks for
normalized `Prob` λCh code returning a tensor of `count` `(value, weight)`
lanes whose uniformly picked lane is a weighted sampler for the target
(equivalently, whose expected weighted empirical measure equals the target's
unnormalized `Measure` law).

Satisfaction requires safe `Prob` realization of the population program and
exact equality between its expected empirical law and the target at every
encoded parameter, preserving absolute scale and zero mass.

Underlying request behind `request pop : WeightedSampler target (count := n) := ...`
(and `Encoded.WeightedPopulationAnswer`). Surface users write `WeightedSampler`
with `(count := n)` rather than calling `weightedPopulationAt` directly. -/
@[api requests]
noncomputable def weightedPopulationAt (encode : Hom X (environment context)) (result : Ty)
    (count : Nat) [NeZero count] :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Core.Guarantee.qualify (Exact.Law.weightedSamplerAt encode result)
    (Exact.Law.lawInterface context (.tensor [count] (.product result (.real .nonneg))))
    (Core.Guarantee.graph (pickedLaneLaw count result))

/-- A population satisfies the request exactly when its picked lane is a
weighted sampler for the target. -/
@[trust_claim] theorem sat_weightedPopulationAt (encode : Hom X (environment context))
    (result : Ty) (count : Nat) [NeZero count]
    (target : Core.Law.LawFamily (environment context) (space result))
    (population : Core.Law.LawFamily (environment context)
      (space (.tensor [count] (.product result (.real .nonneg))))) :
    Core.Request.Sat (weightedPopulationAt encode result count) target population ↔
      Core.Request.Sat (Exact.Law.weightedSamplerAt encode result) target
        (pickedLaneLaw count result population) :=
  Core.Algebra.sat_qualify_graph _ _ _ _ _

/-- Picking a lane uniformly and weighting it is the population's empirical
law. -/
@[trust_claim] theorem weightedLane_pickedLane (count : Nat) [NeZero count] (result : Ty) :
    Hom.comp (SFinite.extend (SFinite.weightedLane (space result)))
        (Hom.comp (SFinite.uniformLanes (space result) count (Nat.pos_of_neZero count))
          (lanes count result)) =
      laneEmpirical count result := by
  rw [← Hom.comp_assoc, SFinite.extend_weightedLane_uniformLanes]
  rfl

/-- A population satisfies the request exactly when its expected empirical law
is the target at every environment the encoding reaches. -/
@[trust_claim] theorem sat_weightedPopulationAt_empirical (encode : Hom X (environment context))
    (result : Ty) (count : Nat) [NeZero count]
    (target : Core.Law.LawFamily (environment context) (space result))
    (population : Core.Law.LawFamily (environment context)
      (space (.tensor [count] (.product result (.real .nonneg))))) :
    Core.Request.Sat (weightedPopulationAt encode result count) target population ↔
      ∀ x, SFinite.bind (population (encode x)) (laneEmpirical count result) =
        target (encode x) := by
  rw [sat_weightedPopulationAt]
  refine forall_congr' fun x => ?_
  show SFinite.bind (SFinite.bind (population (encode x)) _) _ = _ ↔ _
  rw [SFinite.bind_assoc, weightedLane_pickedLane]

/-- A satisfying population whose lanes have a probability law is properly
weighted for the target, in Probability's sense. -/
@[trust_claim] theorem properlyWeighted_of_sat {encode : Hom X (environment context)}
    {result : Ty} {count : Nat} [NeZero count]
    {target : Core.Law.LawFamily (environment context) (space result)}
    {population : Core.Law.LawFamily (environment context)
      (space (.tensor [count] (.product result (.real .nonneg))))}
    (sat : Core.Request.Sat (weightedPopulationAt encode result count) target population)
    (x : X.Carrier) (sampler : Probability.Law (SFinite.Population (space result) count))
    (reads : SFinite.map (lanes count result) (population (encode x)) =
      SFinite.ofProbability sampler) :
    SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count) (target (encode x)) sampler := by
  show SFinite.bind (SFinite.ofProbability sampler) _ = _
  rw [← reads, SFinite.bind_map]
  exact (sat_weightedPopulationAt_empirical encode result count target population).mp sat x

/-- An answer at one encoding answers at any encoding whose environments the
first reaches, with the same code. -/
@[macro_inline, trust_claim] def reencode {Y : Core.Law.QSpace} {encode : Hom X (environment context)}
    {encode' : Hom Y (environment context)} {result : Ty} {count : Nat} [NeZero count]
    {grade : Grade} {source : Code context grade result}
    (answer : Core.Law.LawAnswer (weightedPopulationAt encode result count) source)
    (covers : ∀ y, ∃ x, encode x = encode' y) :
    Core.Law.LawAnswer (weightedPopulationAt encode' result count) source where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := answer.holds
    refine ⟨target, witness, denotes,
      (sat_weightedPopulationAt_empirical encode' result count _ _).mpr fun y => ?_, realizes⟩
    obtain ⟨x, same⟩ := covers y
    rw [← same]
    exact (sat_weightedPopulationAt_empirical encode result count _ _).mp satisfied x

end RePPL.Inference.SMC.Population.Law

namespace RePPL.Inference.Exact.Encoded

open Probability Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Space

abbrev WeightedPopulationAnswer {α : Type} {context : Ctx} {ty : Ty} (source : Measure.Space α)
    (environment : FirstOrderContext context) (count : Nat) [NeZero count]
    {grade : Grade} (target : Code context grade ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    (SMC.Population.Law.weightedPopulationAt (lawEncoding encoding.measurable) ty count) target

end RePPL.Inference.Exact.Encoded

namespace RePPL.Inference.SMC.Population.Law

request_metadata {
  key := ``weightedPopulationAt
  constant := `RePPL.Inference.Weighted.Request.WeightedSampler
  form := { answer := `RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer
            programs := #[`target], count? := some `count }
  construction := .population
  lawAnswer? := some `RePPL.Inference.Exact.Parameters.PopulationAnswer
  printHeads := #[`RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer]
  explanation := "Church probability populations with a nonzero lane count whose expected empirical law equals the target law at every encoded parameter, preserving its exact scale and mass including zero."
  reading := {
    noun := "a sampler of weighted populations for `{program}`"
    run := "each run returns `{count}` values, each with a nonnegative weight"
    returns := "`{count}` pairs of a value `x : {value}` and a weight `w ≥ 0`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. Runs of `{answer}` estimate integrals against this measure: \
      for any measurable `f ≥ 0`, the mean of `w · f(x)` over the `{count}` pairs of one run \
      is an unbiased estimate of ∫ f d⟦`{program}` θ⟧, and with `f = 1` the mean weight \
      estimates the total mass."
    characterization? := some ``sat_weightedPopulationAt_empirical } }

open Lean Meta in
meta initialize Core.Reading.registerRule ``laneEmpirical fun term => do
  unless term.getAppNumArgs == 3 do failure
  let count ← ppExpr term.getAppArgs[0]!
  return {
    text := s!"(xᵢ, wᵢ)ᵢ ↦ (1/{count}) Σᵢ wᵢ · δ xᵢ"
    spans := #[Core.Reading.spanRefParts ``laneEmpirical
      #[Core.Reading.spanText s!"(xᵢ, wᵢ)ᵢ ↦ (1/{count}) Σᵢ wᵢ · ",
        Core.Reading.spanRef ``Probability.Measure.Measure.dirac "δ",
        Core.Reading.spanText " xᵢ"]]
    tight := false }

request_facts {
  key := ``weightedPopulationAt
  category := some .weightedDraw }

end RePPL.Inference.SMC.Population.Law

namespace RePPL.Inference.Exact.Parameters

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Encoded (LawEncoding)

variable {X : Core.Law.QSpace} {context : Ctx} {ty : Ty} {grade : Grade}

abbrev PopulationAnswer (count : Nat) [NeZero count] (target : Code context grade ty)
    (encoding : LawEncoding X context) :=
  Core.Law.LawAnswer
    (SMC.Population.Law.weightedPopulationAt encoding.encode ty count) target

end RePPL.Inference.Exact.Parameters

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
