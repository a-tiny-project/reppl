module

public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Exact.Encoded.LawHelpers
public import RePPL.Inference.Weighted.ComposeQBS
public import RePPL.Ch.Meaning.Fold.Rule
public import Probability.QuasiBorel.SFinite.Weighting.Reading
public import Probability.QuasiBorel.SFinite.Weighting.Compose
meta import Trust.Claim
public import RePPL.Inference.Weighted.Request

@[expose] public section

/-!
# Weighted sampling at the law, and its encoded view

The authority for weighted sampling is the law request at an encoding,
`Requests.Law.weightedSamplerAt`. Its composition rules are stated there, at
the law: `reencode` moves an answer between encodings that reach the same
environments, and `bindAt` composes a first step with its continuation.

An encoded kernel answer (`Algorithms.Requests.ChurchWeightedSamplerAnswer`),
the frame derive's cells are registered in, is the law answer at the
encoding's first-order parameters (`Encoded.lawEncoding`): `toLaw` and `ofLaw` carry
an answer between the two with the same code. On a first-order carrier,
standard Borel by construction, probability's comparison lifts the kernel
reading to the counted contract `ProperlyWeightedLaw`
(`weightedSampler_properlyWeightedLaw`), which is how the two meet.

An encoded cell is then its law cell carried through `toLaw` and `ofLaw`.
The cells here are bind (`bindAt`), the case split (`casesAt`) and the loop
(`foldAt`). The loop pastes one square per row (`Square.Commutes.foldM_valid`):
the weighted lane is the exit, and each row's square is the bind's square at a
point mass.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Law

open Probability Probability.QuasiBorel

section Cells

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Weighted.Compose Weighted.ComposeQBS

/-- An answer at one encoding answers at any encoding whose environments the
first reaches. -/
@[macro_inline, trust_claim] def reencode {context : Ctx} {grade : Grade} {result : Ty}
    {X Y : Core.Law.QSpace} {encode : Hom X (environment context)}
    {encode' : Hom Y (environment context)} {source : Code context grade result}
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) source)
    (covers : ∀ y, ∃ x, encode x = encode' y) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode' result) source where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := answer.holds
    refine ⟨target, witness, denotes, fun y => ?_, realizes⟩
    obtain ⟨x, same⟩ := covers y
    rw [← same]
    exact satisfied x

/-- Weighted answers for a first step and for its continuation, at every value
beside the encoded environments, answer the bind. The exhibit is the weighted
bind of the two exhibits, whose law is the first step's pairs extended by the
continuation's steps (`ComposeQBS.weightedBind_law`), properly weighted by
`SFinite.ProperlyWeightedLaw.bind`. -/
@[macro_inline, trust_claim] def bindAt {context : Ctx} {left right : Grade} {current result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {source : Code context left current} {body : Code (current :: context) right result}
    (first : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode current) source)
    (next : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding current encode) result) body) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) (.bind source body) where
  exhibit := weightedBind first.exhibit next.exhibit
  holds := by
    obtain ⟨_, _, ⟨sourceSafe, rfl⟩, firstSatisfied, ⟨firstSafe, rfl⟩⟩ := first.holds
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, nextSatisfied, ⟨nextSafe, rfl⟩⟩ := next.holds
    refine ⟨_, _, Core.Law.lawDenotation _ (Safe.bind sourceSafe bodySafe), fun x => ?_,
      ⟨weightedBind_safe firstSafe nextSafe, rfl⟩⟩
    let input := encode x
    have firstProper : SFinite.ProperlyWeightedLaw 1 Nat.one_pos
        (Laws.embed left (space current) (meaning source sourceSafe input))
        (Probability.map (SFinite.singletonPopulation (space current))
          (meaning first.exhibit firstSafe input)) :=
      (SFinite.properlyWeightedLaw_one_iff _ _).mpr (firstSatisfied x)
    have proper := firstProper.bind (weightedSteps nextSafe input)
    have continuation :
        Hom.comp (Laws.embed right (space result))
            (Hom.comp (meaning body bodySafe)
              (Space.pair (Hom.identity (space current)) (Hom.constant _ _ input))) =
          SFinite.stepBarycenter (weightedSteps nextSafe input) :=
      Hom.ext fun point => (nextSatisfied (point, x)).symm
    have sourceReading := bind_embed_everywhere source body
      (Safe.bind sourceSafe bodySafe) sourceSafe bodySafe input
    rw [continuation] at sourceReading
    refine (SFinite.properlyWeightedLaw_one_iff
      (Laws.embed (Grade.join left right) (space result)
        (meaning (Code.bind source body) (Safe.bind sourceSafe bodySafe) input))
      (meaning (weightedBind first.exhibit next.exhibit) (weightedBind_safe firstSafe nextSafe)
        input)).mp ?_
    erw [sourceReading, weightedBind_law]
    exact proper

/-- Weighted answers for each arm of a case split, at every payload beside the
encoded environments, answer the split. The exhibit splits on the same
scrutinee and runs the arm's exhibit. -/
@[macro_inline, trust_claim] def casesAt {context : Ctx} {grade : Grade} {left right result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) grade result} {second : Code (right :: context) grade result}
    (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstAnswer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding left encode) result) first)
    (secondAnswer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding right encode) result) second) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) (Code.sumCases scrutinee first second) where
  exhibit := Code.sumCases scrutinee firstAnswer.exhibit secondAnswer.exhibit
  holds := by
    obtain ⟨_, _, ⟨firstSafe, rfl⟩, firstSatisfied, ⟨firstSamplerSafe, rfl⟩⟩ := firstAnswer.holds
    obtain ⟨_, _, ⟨secondSafe, rfl⟩, secondSatisfied, ⟨secondSamplerSafe, rfl⟩⟩ :=
      secondAnswer.holds
    let safe : Safe (Code.sumCases scrutinee first second) Measure.Set.univ :=
      Safe.sumCases scrutineeSafe (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
        (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)
    let samplerSafe : Safe (Code.sumCases scrutinee firstAnswer.exhibit secondAnswer.exhibit)
        Measure.Set.univ :=
      Safe.sumCases scrutineeSafe
        (Safe.safe_restrict firstAnswer.exhibit (fun _ _ => trivial) firstSamplerSafe)
        (Safe.safe_restrict secondAnswer.exhibit (fun _ _ => trivial) secondSamplerSafe)
    refine ⟨_, _, Core.Law.lawDenotation _ safe, fun x => ?_, ⟨samplerSafe, rfl⟩⟩
    change SFinite.bind
        (Laws.embed .prob _ (meaning (Code.sumCases scrutinee firstAnswer.exhibit
          secondAnswer.exhibit) samplerSafe (encode x)))
        (SFinite.weightedLane (space result)) =
      Laws.embed grade (space result) (meaning (Code.sumCases scrutinee first second) safe (encode x))
    rw [sumCases_everywhere scrutinee first second safe scrutineeSafe firstSafe secondSafe,
      sumCases_everywhere scrutinee firstAnswer.exhibit secondAnswer.exhibit samplerSafe
        scrutineeSafe firstSamplerSafe secondSamplerSafe,
      Space.Operations.sumCases_apply, Space.Operations.sumCases_apply]
    generalize meaning scrutinee scrutineeSafe (encode x) = value
    cases value with
    | inl value => exact firstSatisfied (value, x)
    | inr value => exact secondSatisfied (value, x)

/-- An answer at the environments a renaming reads an encoding as answers the
renamed program at the encoding. The exhibit is the answer's, renamed the same
way. -/
@[macro_inline, trust_claim] def renameAt {source target : Ctx} {grade : Grade} {result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment target)}
    {program : Code source grade result} (contextMap : Ch.Syntax.Binding.Renaming source target)
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt
        (Hom.comp (Ch.Meaning.Space.Renaming.renameEnvironment contextMap) encode) result)
      program) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) (program.rename contextMap) :=
  Exact.Law.renameAt contextMap answer fun _ _ satisfied => satisfied

theorem weakenEncoding_covers {context : Ctx} {X : Core.Law.QSpace}
    (entry : Ty) (encode : Hom X (environment context)) :
    ∀ y, ∃ x, encode x =
      Hom.comp (Ch.Meaning.Space.Renaming.renameEnvironment (Ch.Syntax.Binding.Renaming.weaken entry))
        (extendEncoding entry encode) y :=
  fun y => ⟨y.2, (renameEnvironment_weaken (bound := entry) (y.1, encode y.2)).symm⟩

/-- A proposal whose draws are paired with a density answers a source whose
law, at every encoded environment, is the proposal's law reweighted by the
density. The exhibit is the weighted program (`Requests.Tools.weightedProgram`).
A score (`scoreAt`) and an exact sampler at unit weight (`unitAt`) are its two
instances here. -/
@[macro_inline, trust_claim] def importanceAt {context : Ctx} {grade : Grade} {result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {source : Code context grade result} (sourceSafe : Safe source Measure.Set.univ)
    (proposal : Code context .prob result) (density : Val (result :: context) (.real .nonneg))
    (proposalSafe : Safe proposal Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ)
    (reweights : ∀ x,
      SFinite.bind (Laws.embed .prob (space result) (meaning proposal proposalSafe (encode x)))
          (Hom.comp (SFinite.weightedLane (space result)) (densityPair densitySafe (encode x))) =
        Laws.embed grade (space result) (meaning source sourceSafe (encode x))) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) source where
  exhibit := Exact.Tools.weightedProgram proposal density
  holds := ⟨_, _, Core.Law.lawDenotation _ sourceSafe, fun x => by
      change SFinite.bind
          (SFinite.ofProbability (meaning (Exact.Tools.weightedProgram proposal density)
            (weightedProgram_safe proposalSafe densitySafe) (encode x)))
          (SFinite.weightedLane (space result)) = _
      rw [weightedProgram_law proposalSafe densitySafe (encode x), SFinite.ofProbability_map,
        SFinite.bind_map]
      exact reweights x,
    ⟨weightedProgram_safe proposalSafe densitySafe, rfl⟩⟩

/-- The unit value paired with a weakened weight reweights to the score of the
weight. -/
@[trust_claim] theorem score_reweights {context : Ctx} {weight : Val context (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ)
    (weakenedSafe : Safe (weight.weaken .unit) Measure.Set.univ)
    (input : (environment context).Carrier) :
    SFinite.bind (Laws.embed .prob (space .unit)
        (meaning (Phrase.ret Phrase.unit : Code context .prob .unit) (Safe.ret Safe.unit) input))
        (Hom.comp (SFinite.weightedLane (space .unit)) (densityPair weakenedSafe input)) =
      Laws.embed .sfin (space .unit) (meaning (Code.score weight) (Safe.score weightSafe) input) := by
  rw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ Safe.unit, Ch.Meaning.Space.Laws.embed_unit,
    SFinite.pure_bind, Hom.comp_apply, Ch.Meaning.Safe.Rules.unit_apply]
  have weakened : meaning (weight.weaken .unit) weakenedSafe ((), input) =
      meaning weight weightSafe input :=
    Ch.Meaning.Safe.Meaning.rename_at weight weightSafe _ weakenedSafe _ _ (fun _ => rfl)
  rw [densityPair_apply, weakened, Ch.Meaning.Square.weightedLane_point,
    Ch.Meaning.Square.weightedPoint_scale, SFinite.scale_pure,
    Ch.Meaning.Safe.Rules.score_apply _ _ weightSafe,
    Ch.Meaning.Space.Primitive.scoreValue_apply]
  rfl

/-- A score answers itself: the unit value, carrying the weight. -/
@[macro_inline, trust_claim] def scoreAt {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {weight : Val context (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode .unit) (.score weight) :=
  importanceAt (Safe.score weightSafe) (.ret .unit) (weight.weaken .unit) (Safe.ret Safe.unit)
    (Safe.rename _ _ weightSafe) fun x => score_reweights weightSafe _ (encode x)

/-- An exact sampler of a probability program, at unit weight, answers the
program. -/
@[macro_inline, trust_claim] def unitAt {context : Ctx} {result : Ty} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {source sampler : Code context .prob result}
    (sourceSafe : Safe source Measure.Set.univ) (samplerSafe : Safe sampler Measure.Set.univ)
    (same : ∀ x, meaning sampler samplerSafe (encode x) = meaning source sourceSafe (encode x)) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) source :=
  importanceAt sourceSafe sampler (ch% 1) samplerSafe (Safe.literal _ _) fun x => by
    rw [densityPair_one, unitPair_weighted, SFinite.bind_unit, same x]

/-- A program whose result is dropped for a value of the environment has the
law of that value's point mass weighed by the program's mass. -/
@[trust_claim] theorem keep_law {context : Ctx} {grade : Grade} {current result : Ty}
    {program : Code context grade current} {value : Val context result}
    (programSafe : Safe program Measure.Set.univ) (valueSafe : Safe value Measure.Set.univ)
    (keptSafe : Safe (Code.bind program (.ret (value.weaken current))) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed (Grade.join grade .prob) (space result)
        (meaning (Code.bind program (.ret (value.weaken current))) keptSafe input) =
      SFinite.scale (space result)
        (SFinite.mass (space current)
          (Laws.embed grade (space current) (meaning program programSafe input)),
          SFinite.pure (space result) (meaning value valueSafe input)) := by
  have weakenedValueSafe : Safe (value.weaken current) Measure.Set.univ := Safe.rename _ _ valueSafe
  rw [bind_embed_everywhere program _ keptSafe programSafe (Safe.ret weakenedValueSafe) input]
  have constant : Hom.comp (Laws.embed .prob (space result))
      (Hom.comp (meaning (Phrase.ret (value.weaken current) : Code (current :: context) .prob result)
          (Safe.ret weakenedValueSafe))
        (Space.pair (Hom.identity (space current))
          (Hom.constant (space current) (environment context) input))) =
      Hom.constant (space current) (SFinite.object (space result))
        (SFinite.pure (space result) (meaning value valueSafe input)) := by
    apply Hom.ext
    intro draw
    change Laws.embed .prob (space result) (meaning (Phrase.ret (value.weaken current))
      (Safe.ret weakenedValueSafe) (draw, input)) = _
    rw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ weakenedValueSafe,
      Ch.Meaning.Space.Laws.embed_unit]
    exact congrArg (SFinite.pure (space result))
      (Ch.Meaning.Safe.Meaning.rename_at value valueSafe _ weakenedValueSafe _ _ (fun _ => rfl))
  rw [constant, SFinite.bind_const]

/-- The kept value paired with a weight equal to the dropped program's mass
reweights to the kept program's law. -/
@[trust_claim] theorem keep_reweights {context : Ctx} {grade : Grade} {current result : Ty}
    {program : Code context grade current} {value : Val context result}
    {weight : Val context (.real .nonneg)}
    (programSafe : Safe program Measure.Set.univ) (valueSafe : Safe value Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ)
    (weakenedSafe : Safe (weight.weaken result) Measure.Set.univ)
    (keptSafe : Safe (Code.bind program (.ret (value.weaken current))) Measure.Set.univ)
    (input : (environment context).Carrier)
    (mass : Real.ENNReal.finite (meaning weight weightSafe input) =
      SFinite.mass (space current)
        (Laws.embed grade (space current) (meaning program programSafe input))) :
    SFinite.bind (Laws.embed .prob (space result)
        (meaning (Phrase.ret value : Code context .prob result) (Safe.ret valueSafe) input))
        (Hom.comp (SFinite.weightedLane (space result)) (densityPair weakenedSafe input)) =
      Laws.embed (Grade.join grade .prob) (space result)
        (meaning (Code.bind program (.ret (value.weaken current))) keptSafe input) := by
  rw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ valueSafe, Ch.Meaning.Space.Laws.embed_unit,
    SFinite.pure_bind, Hom.comp_apply, densityPair_apply,
    Ch.Meaning.Square.weightedLane_point, Ch.Meaning.Square.weightedPoint_scale,
    keep_law programSafe valueSafe keptSafe input]
  have weakened : meaning (weight.weaken result) weakenedSafe
      (meaning value valueSafe input, input) = meaning weight weightSafe input :=
    Ch.Meaning.Safe.Meaning.rename_at weight weightSafe _ weakenedSafe _ _ (fun _ => rfl)
  rw [weakened, mass]

/-- A program whose result is dropped for a value of the environment is
answered by the value at a weight that is the program's mass: the weighted
program returns the value and the mass answer's scalar. -/
@[macro_inline, trust_claim] def keepAt {context : Ctx} {grade : Grade} {current result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {program : Code context grade current} {value : Val context result}
    (valueSafe : Safe value Measure.Set.univ)
    (mass : Exact.Law.Continuous.Law.IntegralAnswer encode program fun _ => Real.ENNReal.one) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode result)
      (.bind program (.ret (value.weaken current))) :=
  importanceAt
    (by
      obtain ⟨_, _, ⟨programSafe, _⟩, _⟩ := mass.holds
      exact Safe.bind programSafe (Safe.ret (Safe.rename _ _ valueSafe)))
    (.ret value) (mass.exhibit.value.weaken result) (Safe.ret valueSafe)
    (Safe.rename _ _ mass.exhibit.safe) fun x => by
      obtain ⟨_, _, ⟨programSafe, _⟩, _⟩ := mass.holds
      exact keep_reweights programSafe valueSafe mass.exhibit.safe _ _ (encode x)
        (Exact.Law.Continuous.Law.IntegralAnswer.mass mass programSafe x)

/-- Two values beside an encoding's environments, exchanged, reach what the
exchanged order reaches. -/
theorem swapEncoding_covers {context : Ctx} {X : Core.Law.QSpace} {first second : Ty}
    (encode : Hom X (environment context)) :
    ∀ y, ∃ x, extendEncoding second (extendEncoding first encode) x =
      Hom.comp (Ch.Meaning.Space.Renaming.renameEnvironment
          (Ch.Meaning.Space.Laws.swap (first := first) (second := second)))
        (extendEncoding first (extendEncoding second encode)) y :=
  fun y => ⟨(y.2.1, (y.1, y.2.2)),
    (Ch.Meaning.Safe.Substitution.environment_ext _ _ fun boundVar =>
      (Ch.Meaning.Space.Traversal.lookup_assemble
          (fun boundVar => Ch.Meaning.Space.Types.lookup (Ch.Meaning.Space.Laws.swap boundVar))
          boundVar _).trans
        (Ch.Meaning.Space.Laws.swap_agreement _ _ _ boundVar)).symm⟩

/-- A weighted answer for a program over two values beside the encoded
environments answers the program with the two binders exchanged. The exhibit
is the answer's, renamed the same way. -/
@[macro_inline] def swapAt {context : Ctx} {grade : Grade} {first second result : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {program : Code (second :: first :: context) grade result}
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding second (extendEncoding first encode)) result)
      program) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding first (extendEncoding second encode)) result)
      (program.rename Ch.Meaning.Space.Laws.swap) :=
  renameAt Ch.Meaning.Space.Laws.swap (reencode answer (swapEncoding_covers encode))

/-- The step of the loop a weighted fold runs: the step's exhibit at the row
and the carried state, its weight multiplied into the carried one. -/
def weightedStep {context : Ctx} {row state : Ty}
    (step : Code (row :: state :: context) .prob (.product state (.real .nonneg))) :
    Code (row :: .product state (.real .nonneg) :: context) .prob
      (.product state (.real .nonneg)) :=
  (reweightCode (step.rename Ch.Meaning.Space.Laws.swap)).rename Ch.Meaning.Space.Laws.swap

@[safe_rule] theorem weightedStep_safe {context : Ctx} {row state : Ty}
    {step : Code (row :: state :: context) .prob (.product state (.real .nonneg))}
    (stepSafe : Safe step Measure.Set.univ) : Safe (weightedStep step) Measure.Set.univ :=
  Safe.renameOn _ _ (fun _ => trivial)
    (reweight_safe (Safe.renameOn _ _ (fun _ => trivial) stepSafe))

/-- At a row and a weighted state, the loop's step extends the state's lane by
the step's exhibit at the row and the state. -/
@[trust_claim] theorem weightedStep_apply {context : Ctx} {row state : Ty}
    {step : Code (row :: state :: context) .prob (.product state (.real .nonneg))}
    (stepSafe : Safe step Measure.Set.univ) (value : (space row).Carrier)
    (lane : (SFinite.Lane (space state)).Carrier) (input : (environment context).Carrier) :
    meaning (weightedStep step) (weightedStep_safe stepSafe) (value, lane, input) =
      SFinite.bindStep
        (weightedSteps (Safe.renameOn step Ch.Meaning.Space.Laws.swap (fun _ => trivial) stepSafe)
          (value, input)) lane := by
  have swappedSafe : Safe (step.rename Ch.Meaning.Space.Laws.swap) Measure.Set.univ :=
    Safe.renameOn step Ch.Meaning.Space.Laws.swap (fun _ => trivial) stepSafe
  exact (rename_at (reweightCode (step.rename Ch.Meaning.Space.Laws.swap))
    (reweight_safe swappedSafe) Ch.Meaning.Space.Laws.swap
    (weightedStep_safe stepSafe) (value, lane, input) (lane, value, input)
    (Ch.Meaning.Space.Laws.swap_agreement (first := row)
      (second := .product state (.real .nonneg)) value lane input)).trans
    (reweight_law swappedSafe (value, input) lane)

/-- Weighted answers for a loop's start, and for its step at every row and
state beside the encoded environments, answer the loop. The exhibit runs the
start's exhibit, then `weightedStep` at each row. -/
@[macro_inline, trust_claim] def foldAt {context : Ctx} {grade : Grade} {row state : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {initial : Code context grade state} {step : Code (row :: state :: context) grade state}
    {rows : Val context (.list row)} (rowsSafe : Safe rows Measure.Set.univ)
    (initialAnswer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) initial)
    (stepAnswer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) (Code.foldM initial step rows) where
  exhibit := Code.foldM initialAnswer.exhibit (weightedStep stepAnswer.exhibit) rows
  holds := by
    obtain ⟨_, _, ⟨initialSafe, rfl⟩, initialSatisfied, ⟨initialSamplerSafe, rfl⟩⟩ :=
      initialAnswer.holds
    obtain ⟨_, _, ⟨stepSafe, rfl⟩, stepSatisfied, ⟨stepSamplerSafe, rfl⟩⟩ := stepAnswer.holds
    let safe := Ch.Meaning.Fold.Rule.Fold.foldM_safe initialSafe stepSafe rowsSafe
    let samplerSafe := Ch.Meaning.Fold.Rule.Fold.foldM_safe initialSamplerSafe
      (weightedStep_safe stepSamplerSafe) rowsSafe
    refine ⟨_, _, Core.Law.lawDenotation _ safe, fun x => ?_, ⟨samplerSafe, rfl⟩⟩
    let input := encode x
    let swappedSafe : Safe (stepAnswer.exhibit.rename Ch.Meaning.Space.Laws.swap) Measure.Set.univ :=
      Safe.renameOn stepAnswer.exhibit Ch.Meaning.Space.Laws.swap (fun _ => trivial) stepSamplerSafe
    have barycenter : ∀ value, SFinite.stepBarycenter (weightedSteps swappedSafe (value, input)) =
        Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe input value := fun value =>
      Hom.ext fun current => by
        change SFinite.bind
            (Laws.embed .prob _ (meaning (stepAnswer.exhibit.rename Ch.Meaning.Space.Laws.swap)
              swappedSafe (current, value, input)))
            (SFinite.weightedLane (space state)) =
          Laws.embed grade (space state) (meaning step stepSafe (value, current, input))
        rw [rename_at stepAnswer.exhibit stepSamplerSafe Ch.Meaning.Space.Laws.swap swappedSafe
          (current, value, input) (value, current, input)
          (Ch.Meaning.Space.Laws.swap_agreement current value input)]
        exact stepSatisfied (value, current, x)
    have square : ∀ value lane, True →
        Ch.Meaning.Square.Commutes (SFinite.weightedLane (space state))
          (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe input value)
          (Ch.Meaning.Fold.Rule.Fold.stepKernel (weightedStep stepAnswer.exhibit)
            (weightedStep_safe stepSamplerSafe) input value)
          (SFinite.weightedLane (space state)) lane := fun value lane _ => by
      have point : SFinite.ProperlyWeightedLaw 1 Nat.one_pos
          (SFinite.weightedLane (space state) lane)
          (Probability.map (SFinite.singletonPopulation (space state))
            (Probability.pure _ lane)) :=
        (SFinite.properlyWeightedLaw_one_iff _ _).mpr
          (by rw [SFinite.ofProbability_pure, SFinite.pure_bind])
      have bound := point.bind (weightedSteps swappedSafe (value, input))
      rw [Probability.pure_bind] at bound
      have law := (SFinite.properlyWeightedLaw_one_iff _ _).mp bound
      rw [barycenter value] at law
      change SFinite.bind (SFinite.weightedLane (space state) lane)
          (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe input value) =
        SFinite.bind
          (Laws.embed .prob _ (meaning (weightedStep stepAnswer.exhibit)
            (weightedStep_safe stepSamplerSafe) (value, lane, input)))
          (SFinite.weightedLane (space state))
      rw [weightedStep_apply stepSamplerSafe value lane input]
      exact law.symm
    have folded := Ch.Meaning.Square.Commutes.foldM_valid (fun _ => True) square
      (fun _ _ _ _ _ _ agree => congrArg _ (Hom.ext fun point => agree point trivial))
    have initialLaw : SFinite.bind
        (Laws.embed .prob _ (meaning initialAnswer.exhibit initialSamplerSafe input))
        (SFinite.weightedLane (space state)) =
      Laws.embed grade (space state) (meaning initial initialSafe input) := initialSatisfied x
    change SFinite.bind
        (Laws.embed .prob _ (meaning (Code.foldM initialAnswer.exhibit
          (weightedStep stepAnswer.exhibit) rows) samplerSafe input))
        (SFinite.weightedLane (space state)) =
      Laws.embed grade (space state) (meaning (Code.foldM initial step rows) safe input)
    rw [Ch.Meaning.Fold.Rule.foldM_embed initial step rows safe initialSafe stepSafe rowsSafe input,
      Ch.Meaning.Fold.Rule.foldM_embed initialAnswer.exhibit (weightedStep stepAnswer.exhibit) rows
        samplerSafe initialSamplerSafe (weightedStep_safe stepSamplerSafe) rowsSafe input,
      ← initialLaw, SFinite.bind_assoc, SFinite.bind_assoc]
    exact congrArg (SFinite.bind _) (Hom.ext fun lane => (folded _ lane trivial).symm)

end Cells

open Exact.Encoded (lawEncoding)

variable {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
  {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}
  {p : Ch.Syntax.Core.Code Γ g τ} {α : Type} {source : Measure.Space α}
  {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ}
  {measurable : Measure.MeasurableMap source e.space encode}

/-- The measurable-kernel and quasi-Borel formulations of proper weighting
are equivalent at every encoded parameter. Proper weighting means that, for
every nonnegative measurable test function `f`, the expectation of `W * f(X)`
for a returned value and weight `(X, W)` equals the integral of `f` against
the target measure. The weight is finite and nonnegative, while either side
of the expectation identity may be infinite.

`e` and `o` provide the first-order interpretations of the source environment
and output type, and `measurable` says that `encode` maps parameters measurably
into those environments. `familyView` reads the target law as a measurable
kernel at these parameters. `pairs parameter` is a probability law of
value-weight pairs in the quasi-Borel space generated by the output's
measurable space. The `reads` premise says its ordinary measurable reading,
given by `laneRead`, is exactly `weighted parameter`.

On the right, `atParameter` reads the same target in that generated space,
and `singletonPopulation` places each pair in a population of size one.
`ProperlyWeightedLaw 1` says that the expected weighted point mass of this
one-particle population is the target law. The equivalence uses the standard
Borel structure supplied by the first-order output interpretation. -/
@[trust_claim] theorem weightedSampleLaw_iff_properlyWeightedLaw
    (target : Core.Law.LawFamily (Ch.Meaning.Space.Types.environment Γ)
      (Ch.Meaning.Space.Types.space τ))
    (weighted : Measure.Kernel source (Measure.Space.product o.space nonnegativeBorel))
    (pairs : α → Probability.Law (SFinite.Lane (Ch.Meaning.Space.Types.atomic o)))
    (reads : ∀ parameter, (pairs parameter).val.val.map (SFinite.laneRead fun value => value)
        (SFinite.laneRead_measurable (SFinite.standardRead o.standardBorel)) =
      weighted parameter) :
    Exact.Plan.WeightedSampleLaw
        (Exact.Plan.familyView source e o encode measurable target) weighted ↔
      ∀ parameter, SFinite.ProperlyWeightedLaw 1 Nat.one_pos
        (atParameter (e := e) (o := o) (encode := encode) target parameter)
        (Probability.map (SFinite.singletonPopulation _) (pairs parameter)) := by
  constructor
  · intro law parameter
    apply (SFinite.properlyWeightedLaw_one_iff_properlyWeighted o.standardBorel).mpr
    have satisfied := law parameter
    simp only [Exact.Plan.familyView] at satisfied
    rw [Measure.Kernel.precomp_apply,
      Ch.Meaning.FirstOrder.Values.firstOrderKernel_apply] at satisfied
    rw [reads]
    exact satisfied
  · intro law parameter
    have proper := (SFinite.properlyWeightedLaw_one_iff_properlyWeighted
      o.standardBorel).mp (law parameter)
    rw [reads] at proper
    simp only [Exact.Plan.familyView]
    rw [Measure.Kernel.precomp_apply,
      Ch.Meaning.FirstOrder.Values.firstOrderKernel_apply]
    exact proper

/-- A quasi-Borel pair law that reads as a weighted sampler's delivered draw
is properly weighted, at count one, for the law meaning.

`answer` is a completed weighted-sampling answer for source program `p`:
its `target` is the source's mathematical law, its `witness` is a measurable
kernel of value-weight pairs, and its delivery interface relates the supplied
representation to that kernel. The request is pulled back through
`familyView`, which reads the law at environments obtained from the measurable
parameter encoding `encode`. The first-order interpretations `e` and `o`
supply the environment and output measurable spaces.

At the chosen `parameter`, the premise `reads` identifies the measurable
reading of the probability law `pairs` with `answer.witness parameter`.
`laneRead` reads a pair as an output value and a finite nonnegative weight.
`atParameter` reads the target in the quasi-Borel space generated by the
output's measurable space, and `singletonPopulation` turns a pair into a
one-particle population. The conclusion `ProperlyWeightedLaw 1` says that
this population's expected weighted point mass is the target law. Equivalently,
the expectation of `W * f(X)` is the target integral of `f` for every
nonnegative measurable test function, with infinite integrals allowed. -/
@[trust_claim] theorem weightedSampler_properlyWeightedLaw
    {delivery : Core.Request.Interface
      (Measure.Kernel source (Measure.Space.product o.space nonnegativeBorel))}
    (answer : Core.Law.LawAnswer
      ((Weighted.Request.weightedSamplerRequest delivery).pullback
        (Exact.Plan.familyView source e o encode measurable))
      p)
    (parameter : α) (pairs : Probability.Law (SFinite.Lane (Ch.Meaning.Space.Types.atomic o)))
    (reads : pairs.val.val.map (SFinite.laneRead fun value => value)
        (SFinite.laneRead_measurable (SFinite.standardRead o.standardBorel)) =
      (show Measure.Kernel source (Measure.Space.product o.space nonnegativeBorel)
          from answer.witness)
        parameter) :
    SFinite.ProperlyWeightedLaw 1 Nat.one_pos
      (atParameter (e := e) (o := o) (encode := encode) answer.target parameter)
      (Probability.map (SFinite.singletonPopulation _) pairs) := by
  apply (SFinite.properlyWeightedLaw_one_iff_properlyWeighted o.standardBorel).mpr
  have satisfied := (show Exact.Plan.WeightedSampleLaw _ _ from answer.satisfaction) parameter
  simp only [Exact.Plan.familyView] at satisfied
  rw [Measure.Kernel.precomp_apply,
    Ch.Meaning.FirstOrder.Values.firstOrderKernel_apply] at satisfied
  rw [reads]
  exact satisfied

private theorem ofAtomic_comp_toAtomic :
    Hom.comp (Ch.Meaning.Space.Comparison.ofAtomic o) (Ch.Meaning.Space.Comparison.toAtomic o) =
      Hom.identity (Ch.Meaning.Space.Types.space τ) :=
  Hom.ext fun value => Ch.Meaning.Space.Comparison.ofAtomic_toAtomic o value

private theorem singleton_after_lanes :
    Hom.comp (SFinite.populationMap (Ch.Meaning.Space.Comparison.ofAtomic o) 1)
        (Hom.comp (SFinite.singletonPopulation (Ch.Meaning.Space.Types.atomic o))
          (SFinite.laneMap (Ch.Meaning.Space.Comparison.toAtomic o))) =
      SFinite.singletonPopulation (Ch.Meaning.Space.Types.space τ) := by
  apply Hom.ext
  intro lane
  funext index
  exact Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic o lane.1) rfl

/-- The pair law of a weighted sampler's code, its value carried to the atomic
carrier, reads as the code's first-order kernel. -/
private theorem lanes_read {code : Ch.Syntax.Core.Code Γ .prob (.product τ (.real .nonneg))}
    (reading : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e
      (Ch.Syntax.FirstOrder.product o (Ch.Syntax.FirstOrder.real .nonneg)) code)
    (point : Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ) :
    (Probability.map (SFinite.laneMap (Ch.Meaning.Space.Comparison.toAtomic o))
        (Ch.Meaning.Safe.Meaning.meaning code reading.safe
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e point))).val.val.map
        (SFinite.laneRead fun value => value)
        (SFinite.laneRead_measurable (SFinite.standardRead o.standardBorel)) =
      reading.kernel point := by
  rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Ch.Meaning.FirstOrder.Values.lawMeasure_eq, Probability.map_val]
  exact (Measure.Measure.map_comp _ _ _
    (SFinite.laneMap (Ch.Meaning.Space.Comparison.toAtomic o)).toMeasurable _).trans rfl

/-- At every encoded parameter, the delivered program of a first-order
weighted-sampling answer satisfies the one-particle proper-weighting contract
for its source program's law. `sourceSafe` and `samplerSafe` select safe
interpretations of the source `p` and the delivered probability code
`answer.exhibit`. `encode` maps the parameter into a first-order environment,
and `ofAtomicEnvironmentHom` carries that environment into the general
quasi-Borel semantics. The first-order interpretations are supplied by `e`
for the context and `o` for the output type.

`Laws.embed` reads the source's graded meaning as an s-finite law.
`singletonPopulation` turns each pair of an output value and a weight into a
population of size one. `ProperlyWeightedLaw 1` says that its expected weighted point mass
is the source law. The correspondence between the delivered code's law and the
answer's kernel witness follows from `answer.realization` and the first-order
carrier comparison, so no separate `reads` premise is required. The guarantee
is at `encode parameter`. It does not extend to unreached environments. -/
@[trust_claim] theorem weightedSampler_counted
    (answer : RePPL.Inference.Weighted.Answer.ChurchWeightedSamplerAnswer source e o encode measurable p)
    (sourceSafe : Ch.Meaning.Safe p Measure.Set.univ)
    (samplerSafe : Ch.Meaning.Safe answer.exhibit Measure.Set.univ) (parameter : α) :
    SFinite.ProperlyWeightedLaw 1 Nat.one_pos
      (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ)
        (Ch.Meaning.Safe.Meaning.meaning p sourceSafe
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e (encode parameter))))
      (Probability.map (SFinite.singletonPopulation (Ch.Meaning.Space.Types.space τ))
        (Ch.Meaning.Safe.Meaning.meaning answer.exhibit samplerSafe
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e (encode parameter)))) := by
  let point := Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e (encode parameter)
  let drawn := Ch.Meaning.Safe.Meaning.meaning answer.exhibit samplerSafe point
  obtain ⟨reading, read⟩ := answer.realization
  have proper := weightedSampler_properlyWeightedLaw answer parameter
    (Probability.map (SFinite.laneMap (Ch.Meaning.Space.Comparison.toAtomic o)) drawn) (by
      rw [← read, Measure.Kernel.precomp_apply]
      exact lanes_read reading (encode parameter))
  obtain ⟨safe, target⟩ := (Core.Law.sem_churchLaw_iff p answer.target).mp answer.denotation
  have mapped := proper.map (Ch.Meaning.Space.Comparison.ofAtomic o)
  simp only [atParameter, target] at mapped
  have law : ∀ law : SFinite.Law (Ch.Meaning.Space.Types.space τ),
      SFinite.map (Ch.Meaning.Space.Comparison.ofAtomic o)
          (SFinite.map (Ch.Meaning.Space.Comparison.toAtomic o) law) = law := fun law => by
    change Hom.comp (SFinite.map _) (SFinite.map _) law = law
    rw [← SFinite.map_comp, ofAtomic_comp_toAtomic, SFinite.map_id]
    rfl
  have pairs : Probability.map (SFinite.populationMap (Ch.Meaning.Space.Comparison.ofAtomic o) 1)
      (Probability.map (SFinite.singletonPopulation (Ch.Meaning.Space.Types.atomic o))
        (Probability.map (SFinite.laneMap (Ch.Meaning.Space.Comparison.toAtomic o)) drawn)) =
      Probability.map (SFinite.singletonPopulation (Ch.Meaning.Space.Types.space τ)) drawn := by
    change Hom.comp (Probability.map _)
      (Hom.comp (Probability.map _) (Probability.map _)) drawn = _
    rw [← Probability.map_comp, ← Probability.map_comp, singleton_after_lanes]
  rw [law, pairs] at mapped
  exact mapped

/-- Convert an encoded first-order weighted-sampling answer to a
law-level answer, keeping both source program and delivered code unchanged.
The input answer certifies a kernel of value-weight pairs at the parameters
mapped by `encode`, whose measurability is supplied by `measurable`.
`e` and `o` give the first-order context and output interpretations.
`lawEncoding measurable` expresses the same encoding as a morphism into the
general quasi-Borel environment space.

The resulting `weightedSamplerAt` answer proves that, at every encoded
parameter, replacing each delivered pair `(x, w)` by the point mass at `x`
scaled by `w` and averaging recovers the source law. The source denotation and
safe interpretation of the delivered code come from the input answer.
`weightedSampler_counted` derives the correspondence with its kernel witness
from realization evidence, so this conversion takes no external `reads`
assumption. Its proper-weighting guarantee covers precisely the environments
reached by the encoding, although the delivered code is safe everywhere. -/
@[macro_inline, trust_claim] def toLaw
    (answer : RePPL.Inference.Weighted.Answer.ChurchWeightedSamplerAnswer source e o encode measurable p) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (lawEncoding measurable) τ) p where
  exhibit := answer.exhibit
  holds :=
    let sourceSafe := (Exact.Plan.law_meaning answer).safe
    let samplerSafe := (Classical.choose answer.realization).safe
    ⟨_, _, Core.Law.lawDenotation p sourceSafe,
      fun parameter => (SFinite.properlyWeightedLaw_one_iff _ _).mp
        (weightedSampler_counted answer sourceSafe samplerSafe parameter),
      ⟨samplerSafe, rfl⟩⟩

/-- Convert a law-level weighted-sampling answer at a first-order
parameter encoding into an answer stated using measurable kernels. The source
program and delivered code stay unchanged. `e` and `o` provide first-order
interpretations of the context and output, and `lawEncoding measurable` is
the quasi-Borel form of the measurable parameter map `encode`.

The input answer proves that the expected weighted point mass of the delivered
code is the source law at each encoded environment. Its realization and
denotation evidence supply safe interpretations of the code and source.
Their first-order kernels, evaluated at `encode`, become the output answer's
witness and target view. The standard Borel comparison supplied by `o` carries
proper weighting between these kernels and their quasi-Borel laws, and the
code's interpretation supplies its realization evidence. No additional
correspondence assumption is needed, and no guarantee is added at environments
outside the encoding's image. -/
@[macro_inline, trust_claim] def ofLaw
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (lawEncoding measurable) τ) p) :
    RePPL.Inference.Weighted.Answer.ChurchWeightedSamplerAnswer source e o encode measurable p where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨sourceSafe, target⟩ :=
      (Core.Law.sem_churchLaw_iff p answer.target).mp answer.denotation
    obtain ⟨samplerSafe, law⟩ := answer.realization
    have satisfied := answer.satisfaction
    rw [target, law] at satisfied
    let program : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p := ⟨sourceSafe⟩
    let delivered : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e
        (Ch.Syntax.FirstOrder.product o (Ch.Syntax.FirstOrder.real .nonneg)) answer.exhibit :=
      ⟨samplerSafe⟩
    refine Exact.Plan.law_view_of program
      ⟨delivered.kernel.precomp encode measurable, ?_, delivered, rfl⟩
    rw [← Exact.Plan.familyView_meaning source e o encode measurable program]
    refine (weightedSampleLaw_iff_properlyWeightedLaw _ _
      (fun parameter => Probability.map (SFinite.laneMap (Ch.Meaning.Space.Comparison.toAtomic o))
        (Ch.Meaning.Safe.Meaning.meaning answer.exhibit samplerSafe
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e (encode parameter))))
      fun parameter => (Measure.Kernel.precomp_apply _ _ _ _).symm ▸
        lanes_read delivered (encode parameter)).mpr fun parameter => ?_
    have proper := ((SFinite.properlyWeightedLaw_one_iff _ _).mpr (satisfied parameter)).map
      (Ch.Meaning.Space.Comparison.toAtomic o)
    have lanes : Hom.comp (SFinite.populationMap (Ch.Meaning.Space.Comparison.toAtomic o) 1)
          (SFinite.singletonPopulation (Ch.Meaning.Space.Types.space τ)) =
        Hom.comp (SFinite.singletonPopulation (Ch.Meaning.Space.Types.atomic o))
          (SFinite.laneMap (Ch.Meaning.Space.Comparison.toAtomic o)) :=
      Hom.ext fun _ => funext fun _ => rfl
    have pairs : ∀ drawn,
        Probability.map (SFinite.populationMap (Ch.Meaning.Space.Comparison.toAtomic o) 1)
            (Probability.map (SFinite.singletonPopulation (Ch.Meaning.Space.Types.space τ)) drawn) =
          Probability.map (SFinite.singletonPopulation (Ch.Meaning.Space.Types.atomic o))
            (Probability.map (SFinite.laneMap (Ch.Meaning.Space.Comparison.toAtomic o)) drawn) :=
      fun drawn => by
        change Hom.comp (Probability.map _) (Probability.map _) drawn =
          Hom.comp (Probability.map _) (Probability.map _) drawn
        rw [← Probability.map_comp, ← Probability.map_comp, lanes]
    rw [pairs] at proper
    exact proper

/-- `ofLaw` at a named carrier: the first-order reading of a law answer. -/
@[macro_inline, trust_claim] abbrev toKernel (o : Ch.Syntax.FirstOrder τ)
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (lawEncoding measurable) τ) p) :
    RePPL.Inference.Weighted.Answer.ChurchWeightedSamplerAnswer source e o encode measurable p :=
  ofLaw answer

/-- The kernel reading of a law answer has the answer's target: one program
denotes one law. -/
@[trust_claim] theorem toKernel_target (o : Ch.Syntax.FirstOrder τ)
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (lawEncoding measurable) τ) p) :
    (toKernel (e := e) (source := source) (encode := encode) o answer).target = answer.target :=
  (Core.Law.churchLawSubject Γ g τ).functional (toKernel o answer).denotation answer.denotation

/-- The first-order reading of a law answer at a named carrier, stated at the
answer's own code: `Plan.law_view` of `toKernel`. The source has a first-order
kernel, a kernel of pairs is properly weighted for it at every encoded
parameter, and the delivered code's first-order kernel is that witness. -/
@[trust_claim] theorem view (o : Ch.Syntax.FirstOrder τ)
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (lawEncoding measurable) τ) p) :
    ∃ (meaning : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p) (witness : _),
      Core.Request.Sat
          (Weighted.Request.weightedSamplerRequest
            (Exact.Tools.churchWeightedFamily source e o encode measurable))
          (meaning.kernel.precomp encode measurable) witness ∧
        Core.Request.Realizes (Exact.Tools.churchWeightedFamily source e o encode measurable)
          answer.exhibit witness :=
  Exact.Plan.law_view (toKernel o answer)

/-- A program answers the law request at an encoding's parameters exactly when
it answers the kernel request there, at any first-order carrier of the result:
`toLaw` and `ofLaw` at one exhibit. -/
@[trust_claim] theorem answers_iff (o : Ch.Syntax.FirstOrder τ)
    {exhibit : Ch.Syntax.Core.Code Γ .prob (.product τ (.real .nonneg))} :
    Core.Agreement.Answers (Core.Law.churchLawSubject Γ g τ)
        (Exact.Law.weightedSamplerAt (lawEncoding measurable) τ) p exhibit ↔
      Core.Agreement.Answers (Core.Law.churchLawSubject Γ g τ)
        ((Weighted.Request.weightedSamplerRequest
            (Exact.Tools.churchWeightedFamily source e o encode measurable)).pullback
          (Exact.Plan.familyView source e o encode measurable))
        p exhibit :=
  ⟨fun answers => (ofLaw (o := o) ⟨exhibit, answers⟩).holds,
    fun answers => (toLaw ⟨exhibit, answers⟩).holds⟩

end RePPL.Inference.Weighted.Law

namespace RePPL.Inference.Weighted.Answer

open Probability.Measure Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space

/-! ### A weighted answer read on first-order kernels

A consumer that holds first-order evidence for the result reads a law answer as
kernels: the readings of the source and of the delivered program, and proper
weighting between their kernels at the encoded parameters. -/

/-- A weighted answer at a first-order result supplies readings of its source
and any explicitly equal delivered program. The weighting law holds at every encoded parameter. -/
@[trust_claim] theorem weightedSampler_law_view {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {grade : Grade} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Exact.Encoded.lawEncoding measurable) ty) program)
    (delivered : Code context .prob (.product ty (.real .nonneg)))
    (same : delivered = answer.exhibit) :
    ∃ meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program,
      ∃ sampled : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
          (.product result (.real .nonneg)) delivered,
        ∀ parameter, ProperlyWeighted (meaning.kernel (encode parameter))
          (sampled.kernel (encode parameter)) := by
  subst delivered
  obtain ⟨meaning, witness, weighted, sampled, realized⟩ :=
    Inference.Exact.Plan.law_view (Weighted.Law.toKernel result answer)
  refine ⟨meaning, sampled, ?_⟩
  rw [← realized] at weighted
  exact weighted

/-- Read a weighted answer at an environment reached by a stated encoding equality. -/
@[trust_claim] theorem weightedSampler_law_view_at {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {grade : Grade} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Exact.Encoded.lawEncoding measurable) ty) program)
    (delivered : Code context .prob (.product ty (.real .nonneg)))
    (same : delivered = answer.exhibit)
    (parameter : α) (input : Env base context) (sameInput : encode parameter = input) :
    ∃ meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program,
      ∃ sampled : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
          (.product result (.real .nonneg)) delivered,
        ProperlyWeighted (meaning.kernel input) (sampled.kernel input) := by
  obtain ⟨meaning, sampled, weighted⟩ := weightedSampler_law_view (result := result) answer delivered same
  refine ⟨meaning, sampled, ?_⟩
  have held := weighted parameter
  rw [sameInput] at held
  exact held

/-- Read a weighted answer at every environment when its parameter encoding
covers the environment carrier. -/
@[trust_claim] theorem weightedSampler_law_view_all {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {grade : Grade} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Exact.Encoded.lawEncoding measurable) ty) program)
    (delivered : Code context .prob (.product ty (.real .nonneg)))
    (same : delivered = answer.exhibit)
    (covers : ∀ input, ∃ parameter, encode parameter = input) :
    ∃ meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program,
      ∃ sampled : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
          (.product result (.real .nonneg)) delivered,
        ∀ input, ProperlyWeighted (meaning.kernel input) (sampled.kernel input) := by
  obtain ⟨meaning, sampled, weighted⟩ := weightedSampler_law_view (result := result) answer delivered same
  refine ⟨meaning, sampled, ?_⟩
  intro input
  obtain ⟨parameter, sameInput⟩ := covers input
  have held := weighted parameter
  rw [sameInput] at held
  exact held

/-- The delivered weight has expectation equal to the source mass at every reached environment. -/
@[trust_claim] theorem weightedSampler_mass {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {grade : Grade} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {program : Code context grade ty}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Exact.Encoded.lawEncoding measurable) ty) program)
    (delivered : Code context .prob (.product ty (.real .nonneg)))
    (same : delivered = answer.exhibit)
    (parameter : α) (input : Env base context) (sameInput : encode parameter = input) :
    ∃ sampled : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
        (.product result (.real .nonneg)) delivered,
      lintegral (sampled.kernel input) drawWeight = meaning.kernel input Set.univ := by
  obtain ⟨actual, sampled, weighted⟩ :=
    weightedSampler_law_view_at (result := result) answer delivered same parameter input sameInput
  refine ⟨sampled, ?_⟩
  have mass := properlyWeighted_mass weighted
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr actual meaning rfl] at mass
  exact mass

/-- A weighted sampler for a lifted probability program has expected weight one. -/
@[trust_claim] theorem weightedSampler_normalized {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {program : Code context .prob ty}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (answer : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Exact.Encoded.lawEncoding measurable) ty)
      (.lift program))
    (delivered : Code context .prob (.product ty (.real .nonneg)))
    (same : delivered = answer.exhibit)
    (parameter : α) (input : Env base context) (sameInput : encode parameter = input) :
    ∃ sampled : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
        (.product result (.real .nonneg)) delivered,
      lintegral (sampled.kernel input) drawWeight = Probability.Real.ENNReal.one := by
  obtain ⟨sampled, mass⟩ :=
    weightedSampler_mass meaning.lift answer delivered same parameter input sameInput
  refine ⟨sampled, mass.trans ?_⟩
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_lift_apply]
  exact (meaning.kernel_isProbability input).univ_eq_one

end RePPL.Inference.Weighted.Answer
