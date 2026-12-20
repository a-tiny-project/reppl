module
public import RePPL.Inference.MCMC.Then

public import RePPL.Inference.SMC.Population.Step
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata

@[expose] public section

set_option autoImplicit false

/-!
# Moves between targets

A move takes a population properly weighted for one target to one properly
weighted for another (`moveAt`), at every environment an encoding reaches. It
is what a sequential Monte Carlo sampler composes between its named targets.
A population step for a kernel is a move from every target to that target
followed by the kernel (`ofStepAt`), so resampling, propagation and
rejuvenation by an invariant kernel are moves. A population for the first
target followed by a move is a population for the second (`runAt`).
-/

namespace RePPL.Inference.SMC.Population.Target

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Square
open MCMC.Invariant.Law (sectionLaw)
open SMC.Population.Law (laneEmpirical weightedPopulationAt sat_weightedPopulationAt_empirical)

variable {context : Ctx} {current next : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)} {left right : Grade}
  {count size : Nat} [NeZero count] [NeZero size]

/-- Request a population program that moves one target to another: at every
environment an encoding reaches, it takes any population law properly weighted
for the first target to one properly weighted for the second. -/
noncomputable def moveAt (encode : Hom X (environment context)) (current next : Ty)
    (count size : Nat) [NeZero count] [NeZero size] :
    Core.Request (Core.Law.LawFamily (environment context) (space current) ×
      Core.Law.LawFamily (environment context) (space next)) :=
  Core.Request.request
    (Exact.Law.lawInterface (.tensor [count] (.product current (.real .nonneg)) :: context)
      (.tensor [size] (.product next (.real .nonneg))))
    fun targets step => ∀ x
      (population : SFinite.Law (space (.tensor [count] (.product current (.real .nonneg))))),
      SFinite.bind population (laneEmpirical count current) = targets.1 (encode x) →
        SFinite.bind (SFinite.bind population (sectionLaw step (encode x)))
            (laneEmpirical size next) =
          targets.2 (encode x)

request_metadata {
  key := ``moveAt
  constant := `RePPL.Inference.SMC.Templates.Move
  form := { answer := `RePPL.Inference.SMC.Templates.Encoded.MoveAnswer
            programs := #[`first, `second], count? := some `count }
  construction := .move
  printHeads := #[`RePPL.Inference.SMC.Templates.MoveAnswer, `RePPL.Inference.SMC.Templates.Encoded.MoveAnswer]
  explanation := "Church probability steps on populations with a nonzero lane count, read at the quasi-Borel s-finite law: at every reached environment, binding the step carries every population law whose expected empirical measure is the first target to one whose expected empirical measure is the second, preserving the exact scale."
  reading := {
    noun := "a move from `{first}` to `{second}`"
    run := "each run takes a population of `{count}` weighted values and returns one"
    returns := "`{count}` pairs of a value and a weight `w ≥ 0`, given `{count}` such pairs"
    gloss := "A population is `{count}` values, each with a nonnegative weight. Its empirical \
      measure is the average over the pairs of the weight placed at the value. For each \
      choice of the parameters θ, `{first}` and `{second}` denote measures, written \
      ⟦`{first}` θ⟧ and ⟦`{second}` θ⟧. When the expected empirical measure of the \
      population given is ⟦`{first}` θ⟧, the expected empirical measure of the population \
      returned is ⟦`{second}` θ⟧, with its total mass." } }

request_facts {
  key := ``moveAt
  category := some .invariant }

/-- A move between two target programs, delivered as a population program. -/
abbrev MoveAnswer (encode : Hom X (environment context)) (count size : Nat) [NeZero count]
    [NeZero size] {left right : Grade} (first : Code context left current)
    (second : Code context right next) :=
  Core.Answer
    ((Core.Law.churchLawSubject context left current).product
      (Core.Law.churchLawSubject context right next))
    (moveAt encode current next count size) (first, second)

/-- A population for the first target, followed by a move to the second, is a
population for the second. -/
@[macro_inline] def runAt {first : Code context left current} {second : Code context right next}
    (population : Core.Law.LawAnswer (weightedPopulationAt encode current count) first)
    (move : MoveAnswer encode count size first second) :
    Core.Law.LawAnswer (weightedPopulationAt encode next size) second where
  exhibit := .bind population.exhibit move.exhibit
  holds := by
    obtain ⟨populationSafe, populationReading⟩ := population.realization
    obtain ⟨⟨firstLaw, secondLaw⟩, stepLaw, ⟨firstReads, secondReads⟩, moves,
      ⟨stepSafe, rfl⟩⟩ := move.holds
    have same : population.target = firstLaw :=
      (Core.Law.churchLawSubject context left current).functional population.denotation firstReads
    have safe := Safe.bind populationSafe stepSafe
    refine ⟨secondLaw, _, secondReads, ?_, ⟨safe, rfl⟩⟩
    apply (sat_weightedPopulationAt_empirical _ _ _ _ _).mpr
    intro x
    have proper := (sat_weightedPopulationAt_empirical _ _ _ _ _).mp population.satisfaction x
    rw [populationReading, same] at proper
    refine Eq.trans ?_ (moves x _ proper)
    exact congrArg (fun law => SFinite.bind law (laneEmpirical size next))
      ((bind_embed_everywhere population.exhibit move.exhibit safe populationSafe stepSafe
        (encode x)).trans (SFinite.bind_congr rfl fun _ => rfl))

/-- A population step for a kernel moves every target to the target followed
by the kernel. -/
@[macro_inline] def ofStepAt {grade : Grade} {body : Code (current :: context) grade next}
    {first : Code context left current} {second : Code context right next}
    {firstLaw : Core.Law.LawFamily (environment context) (space current)}
    {secondLaw : Core.Law.LawFamily (environment context) (space next)}
    (step : Step.StepAnswer encode count size body)
    (firstReads : Core.Answer.Sem (Core.Law.churchLawSubject context left current) first firstLaw)
    (secondReads :
      Core.Answer.Sem (Core.Law.churchLawSubject context right next) second secondLaw)
    (carries : ∀ x, SFinite.bind (firstLaw (encode x)) (sectionLaw step.target (encode x)) =
      secondLaw (encode x)) :
    MoveAnswer encode count size first second where
  exhibit := step.exhibit
  holds := by
    refine ⟨(firstLaw, secondLaw), step.witness, ⟨firstReads, secondReads⟩,
      fun x population proper => ?_, step.realization⟩
    have pasted := Carries.Commutes.under population (step.satisfaction x)
    rw [proper] at pasted
    exact pasted.symm.trans (carries x)

/-- Two moves in sequence, along their shared middle target, are a move from
the first target to the last. -/
@[macro_inline] def andThen {middle : Ty} {between : Grade} {middleCount : Nat}
    [NeZero middleCount] {first : Code context left current}
    {mid : Code context between middle} {second : Code context right next}
    (one : MoveAnswer encode count middleCount first mid)
    (two : MoveAnswer encode middleCount size mid second) :
    MoveAnswer encode count size first second where
  exhibit := MCMC.Then.thenProgram one.exhibit two.exhibit
  holds := by
    obtain ⟨⟨firstLaw, midLaw⟩, _, ⟨firstReads, midReads⟩, oneMoves, ⟨oneSafe, rfl⟩⟩ :=
      one.holds
    obtain ⟨⟨midLaw', secondLaw⟩, _, ⟨midReads', secondReads⟩, twoMoves, ⟨twoSafe, rfl⟩⟩ :=
      two.holds
    have same : midLaw = midLaw' :=
      (Core.Law.churchLawSubject context between middle).functional midReads midReads'
    subst same
    have safe := MCMC.Invariant.Then.thenProgram_safe oneSafe twoSafe
    refine ⟨(firstLaw, secondLaw), _, ⟨firstReads, secondReads⟩,
      fun x population proper => ?_, ⟨safe, rfl⟩⟩
    rw [MCMC.Invariant.Then.sectionLaw_thenProgram oneSafe twoSafe safe]
    refine Eq.trans ?_ (twoMoves x _ (oneMoves x population proper))
    exact congrArg (fun law => SFinite.bind law (laneEmpirical size next))
      (SFinite.bind_assoc _ _ _).symm

end RePPL.Inference.SMC.Population.Target
