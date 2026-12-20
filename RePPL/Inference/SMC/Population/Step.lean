module
public import RePPL.Inference.MCMC.Then

public import RePPL.Inference.SMC.Population.Move

@[expose] public section

set_option autoImplicit false

/-! # Population steps

A kernel program `body`, with one more variable than its context, has a law
from that variable's values to results. A population step for it is
probability code from populations of its inputs to populations of its
results that commutes with the empirical readout: at every environment an
encoding reaches and at every population, the population's empirical law
pushed through `body`'s law is the expected empirical law of the stepped
population (`populationStepAt`). It is one commuting square with the two
readouts as entry and exit, `body` as source and the step as target, and it
names no target law: it says that a population program realizes a kernel, not
that the kernel carries one law to another.

The rules are the operations on squares:
- a population for `source` and a step for `body` give a population for
  `bind source body` (`advance`), the square pasted under the population's law;
- a step for the kernel that returns its input leaves a population's target
  as it was (`preserve`);
- steps for two kernels in sequence give a step for their composite
  (`andThen`), by `Commutes.seq`, and a step followed or preceded by a step
  for the kernel that returns its input is a step for the first kernel
  (`settle`, `ready`); the population returned as it is is such a step
  (`stay`).
- two steps for one kernel, chosen by a test of the population, give a step
  for it (`branch`): the square is asked at every population, so it survives
  a choice the population makes.

Steps come from a weighted sampler of the body (`Bind.stepAt`), a value
(`Map.stepAt`) and resampling (`Resample.stepAt`). That the kernel carries a
target to itself is the invariant request, and a population is rejuvenated by
the two together (`Rejuvenate.rejuvenateAt`).
-/

namespace RePPL.Inference.SMC.Population.Step

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Square
open MCMC.Invariant.Law (sectionLaw)
open SMC.Population.Law (laneEmpirical weightedPopulationAt)

variable {context : Ctx} {current middle next : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)}
  {count between size : Nat} [NeZero count] [NeZero between] [NeZero size]

/-- Request a population step for a kernel program at the environments an
encoding reaches: probability code from populations of `count` inputs to
populations of `size` results whose section, at every reached environment and
every population, commutes with the empirical readouts along the kernel's
law. -/
noncomputable def populationStepAt (encode : Hom X (environment context)) (current next : Ty)
    (count size : Nat) [NeZero count] [NeZero size] :
    Core.Request (Core.Law.LawFamily (environment (current :: context)) (space next)) :=
  Core.Request.request
    (Exact.Law.lawInterface (.tensor [count] (.product current (.real .nonneg)) :: context)
      (.tensor [size] (.product next (.real .nonneg))))
    fun body step => ∀ x draws,
      Commutes (laneEmpirical count current) (sectionLaw body (encode x))
        (sectionLaw step (encode x)) (laneEmpirical size next) draws

/-- A population step for a kernel program, delivered as a population
program. -/
abbrev StepAnswer (encode : Hom X (environment context)) (count size : Nat) [NeZero count]
    [NeZero size] {grade : Grade} (body : Code (current :: context) grade next) :=
  Core.Law.LawAnswer
    (populationStepAt encode current next count size) body

/-- A population program whose section commutes with the empirical readouts
along a kernel program's law, at every reached environment, is a step for
it. -/
@[macro_inline] def ofSquare {grade : Grade} {body : Code (current :: context) grade next}
    {step : Code (.tensor [count] (.product current (.real .nonneg)) :: context) .prob
      (.tensor [size] (.product next (.real .nonneg)))}
    (bodySafe : Safe body Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (square : ∀ x draws, Commutes (laneEmpirical count current)
      (sectionLaw (Hom.comp (Laws.embed grade _) (meaning body bodySafe)) (encode x))
      (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning step stepSafe)) (encode x))
      (laneEmpirical size next) draws) :
    StepAnswer encode count size body where
  exhibit := step
  holds := ⟨_, _, ⟨bodySafe, rfl⟩, square, ⟨stepSafe, rfl⟩⟩

/-- A population for a source and a step for a kernel answer their bind: the
population, then the step. -/
@[macro_inline] def advance {left right : Grade} {source : Code context left current}
    {body : Code (current :: context) right next}
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode current count) source)
    (step : StepAnswer encode count size body) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode next size) (.bind source body) where
  exhibit := .bind population.exhibit step.exhibit
  holds := by
    obtain ⟨sourceSafe, sourceReading⟩ := population.denotation
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, square, ⟨stepSafe, rfl⟩⟩ := step.holds
    let targetSafe := Safe.bind sourceSafe bodySafe
    apply (Move.advanceAt population (targetReads := ⟨targetSafe, rfl⟩)
      (stepReads := ⟨stepSafe, rfl⟩)
      (transition := fun x =>
        sectionLaw (Hom.comp (Laws.embed right _) (meaning body bodySafe)) (encode x)) ?_
      square).holds
    intro x
    rw [sourceReading]
    erw [bind_embed_everywhere _ _ targetSafe sourceSafe bodySafe]
    rfl

/-- The kernel that returns its input has the unit as its section. -/
theorem sectionLaw_stay (safe : Safe (Phrase.ret (.var .head) : Code (current :: context) .prob current)
      Measure.Set.univ) (input : (environment context).Carrier) :
    sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (Phrase.ret (.var .head)) safe)) input =
      SFinite.unit (space current) :=
  Hom.ext fun value =>
    ((congrArg (Laws.embed .prob (space current))
      (Ch.Meaning.Safe.Rules.ret_everywhere_of _ safe (Safe.var _)
        ((value, input) : (environment (current :: context)).Carrier))).trans
      (Ch.Meaning.Space.Laws.embed_unit .prob _)).trans
      (congrArg (SFinite.pure (space current)) (Safe.Values.var_apply _ _ _))

/-- A step for the kernel that returns its input leaves a population's target
as it was. -/
@[macro_inline] def preserve {grade : Grade} {source : Code context grade current}
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode current count) source)
    (step : StepAnswer encode count size
      (Phrase.ret (.var .head) : Code (current :: context) .prob current)) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode current size) source where
  exhibit := .bind population.exhibit step.exhibit
  holds := by
    obtain ⟨_, _, ⟨staySafe, rfl⟩, square, ⟨stepSafe, rfl⟩⟩ := step.holds
    apply (Move.preserveAt population (stepReads := ⟨stepSafe, rfl⟩) ?_).holds
    intro x draws
    have commutes := square x draws
    rw [sectionLaw_stay staySafe (encode x)] at commutes
    exact commutes.symm.trans (SFinite.bind_unit _)

/-- A population returned as it is is a step for the kernel that returns its
input. -/
@[macro_inline] def stay :
    StepAnswer encode count count
      (Phrase.ret (.var .head) : Code (current :: context) .prob current) :=
  ofSquare (step := Phrase.ret (.var .head)) (Safe.ret (Safe.var .head))
    (Safe.ret (Safe.var .head)) fun x draws => by
    unfold Commutes
    rw [sectionLaw_stay, sectionLaw_stay]
    exact (SFinite.bind_unit _).trans (SFinite.pure_bind _ _).symm

/-- Two kernels in sequence, at one environment, compose their sections: the
first kernel's law bound into the second's. -/
theorem sectionLaw_bind {left right : Grade} {first : Code (current :: context) left middle}
    {second : Code (middle :: context) right next} (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ)
    (safe : Safe (Phrase.bind first (second.rename (Renaming.lift (Renaming.weaken current))))
      Measure.Set.univ)
    (input : (environment context).Carrier) :
    sectionLaw (Hom.comp (Laws.embed (Grade.join left right) (space next))
        (meaning (Phrase.bind first (second.rename (Renaming.lift (Renaming.weaken current))))
          safe)) input =
      Hom.comp
        (SFinite.extend
          (sectionLaw (Hom.comp (Laws.embed right (space next)) (meaning second secondSafe)) input))
        (sectionLaw (Hom.comp (Laws.embed left (space middle)) (meaning first firstSafe)) input) := by
  refine Hom.ext fun value => ?_
  refine (bind_embed_everywhere first _ safe firstSafe (Safe.rename second _ secondSafe)
    (value, input)).trans ?_
  refine congrArg (SFinite.bind _) (Hom.ext fun arrived => ?_)
  exact congrArg (Laws.embed right (space next))
    (rename_at second secondSafe (Renaming.lift (Renaming.weaken current))
      (Safe.rename second _ secondSafe)
      ((arrived, value, input) : (environment (middle :: current :: context)).Carrier)
      ((arrived, input) : (environment (middle :: context)).Carrier)
      (Space.Renaming.renamed_agreement (Renaming.weaken current)
        ((value, input) : (environment (current :: context)).Carrier) input (fun _ => rfl)
        arrived))

/-- Steps for two kernels in sequence are a step for their composite: the
first step, then the second on the population it left. -/
@[macro_inline] def andThen {left right : Grade} {first : Code (current :: context) left middle}
    {second : Code (middle :: context) right next}
    (one : StepAnswer encode count between first)
    (two : StepAnswer encode between size second) :
    StepAnswer encode count size
      (Phrase.bind first (second.rename (Renaming.lift (Renaming.weaken current)))) where
  exhibit := MCMC.Then.thenProgram one.exhibit two.exhibit
  holds := by
    obtain ⟨_, _, ⟨firstSafe, rfl⟩, firstSquare, ⟨oneSafe, rfl⟩⟩ := one.holds
    obtain ⟨_, _, ⟨secondSafe, rfl⟩, secondSquare, ⟨twoSafe, rfl⟩⟩ := two.holds
    let safe := Safe.bind firstSafe
      (Safe.rename second (Renaming.lift (Renaming.weaken current)) secondSafe)
    refine ⟨_, _, ⟨safe, rfl⟩, fun x draws => ?_,
      ⟨MCMC.Invariant.Then.thenProgram_safe oneSafe twoSafe, rfl⟩⟩
    rw [sectionLaw_bind firstSafe secondSafe safe (encode x)]
    exact Move.thenProgram_square oneSafe twoSafe _ _ (encode x) (firstSquare x)
      (secondSquare x) draws

/-- A step for a kernel, then a step for the kernel that returns its input, is
a step for the first kernel: what resampling does after a move. -/
@[macro_inline] def settle {grade : Grade} {body : Code (current :: context) grade next}
    (one : StepAnswer encode count between body)
    (two : StepAnswer encode between size
      (Phrase.ret (.var .head) : Code (next :: context) .prob next)) :
    StepAnswer encode count size body where
  exhibit := MCMC.Then.thenProgram one.exhibit two.exhibit
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, firstSquare, ⟨oneSafe, rfl⟩⟩ := one.holds
    obtain ⟨_, _, ⟨staySafe, rfl⟩, secondSquare, ⟨twoSafe, rfl⟩⟩ := two.holds
    refine ⟨_, _, ⟨bodySafe, rfl⟩, fun x draws => ?_,
      ⟨MCMC.Invariant.Then.thenProgram_safe oneSafe twoSafe, rfl⟩⟩
    have pasted := Move.thenProgram_square oneSafe twoSafe _ _ (encode x) (firstSquare x)
      (secondSquare x) draws
    rw [sectionLaw_stay staySafe (encode x)] at pasted
    have kept : Hom.comp (SFinite.extend (SFinite.unit (space next)))
        (sectionLaw (Hom.comp (Laws.embed grade _) (meaning body bodySafe)) (encode x)) =
        sectionLaw (Hom.comp (Laws.embed grade _) (meaning body bodySafe)) (encode x) :=
      Hom.ext fun _ => SFinite.bind_unit _
    exact kept ▸ pasted

/-- A step for the kernel that returns its input, then a step for a kernel, is
a step for the kernel: what resampling does before a move. -/
@[macro_inline] def ready {grade : Grade} {body : Code (current :: context) grade next}
    (one : StepAnswer encode count between
      (Phrase.ret (.var .head) : Code (current :: context) .prob current))
    (two : StepAnswer encode between size body) :
    StepAnswer encode count size body where
  exhibit := MCMC.Then.thenProgram one.exhibit two.exhibit
  holds := by
    obtain ⟨_, _, ⟨staySafe, rfl⟩, firstSquare, ⟨oneSafe, rfl⟩⟩ := one.holds
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, secondSquare, ⟨twoSafe, rfl⟩⟩ := two.holds
    refine ⟨_, _, ⟨bodySafe, rfl⟩, fun x draws => ?_,
      ⟨MCMC.Invariant.Then.thenProgram_safe oneSafe twoSafe, rfl⟩⟩
    have pasted := Move.thenProgram_square oneSafe twoSafe _ _ (encode x) (firstSquare x)
      (secondSquare x) draws
    rw [sectionLaw_stay staySafe (encode x)] at pasted
    have kept : Hom.comp
        (SFinite.extend
          (sectionLaw (Hom.comp (Laws.embed grade _) (meaning body bodySafe)) (encode x)))
        (SFinite.unit (space current)) =
        sectionLaw (Hom.comp (Laws.embed grade _) (meaning body bodySafe)) (encode x) :=
      Hom.ext fun _ => SFinite.pure_bind _ _
    exact kept ▸ pasted

/-- Two steps for one kernel, chosen by a test of the population, are a step
for the kernel: the square holds at every population, whichever arm runs
there. Invariance at one target is not closed under such a choice
(`Probability.Inference.Necessity.Population.adaptive_selection_not_invariant`). -/
@[macro_inline] def branch {grade : Grade} {left right : Ty}
    {body : Code (current :: context) grade next}
    {scrutinee : Val (.tensor [count] (.product current (.real .nonneg)) :: context)
      (.sum left right)}
    (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (first second : StepAnswer encode count size body) :
    StepAnswer encode count size body where
  exhibit := Code.sumCases scrutinee (first.exhibit.weaken left) (second.exhibit.weaken right)
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, firstSquare, ⟨firstSafe, rfl⟩⟩ := first.holds
    obtain ⟨_, _, ⟨_, rfl⟩, secondSquare, ⟨secondSafe, rfl⟩⟩ := second.holds
    have weakFirst : Safe (first.exhibit.weaken left) Measure.Set.univ :=
      Safe.rename first.exhibit (Renaming.weaken left) firstSafe
    have weakSecond : Safe (second.exhibit.weaken right) Measure.Set.univ :=
      Safe.rename second.exhibit (Renaming.weaken right) secondSafe
    have stepSafe : Safe (Code.sumCases scrutinee (first.exhibit.weaken left)
        (second.exhibit.weaken right)) Measure.Set.univ :=
      Safe.sumCases scrutineeSafe (Safe.safe_restrict _ (fun _ _ => trivial) weakFirst)
        (Safe.safe_restrict _ (fun _ _ => trivial) weakSecond)
    refine ⟨_, _, ⟨bodySafe, rfl⟩, fun x draws => ?_, ⟨stepSafe, rfl⟩⟩
    change SFinite.bind (laneEmpirical count current draws)
        (sectionLaw (Hom.comp (Laws.embed grade _) (meaning body bodySafe)) (encode x)) =
      SFinite.bind
        (Laws.embed .prob _ (meaning (Code.sumCases scrutinee (first.exhibit.weaken left)
          (second.exhibit.weaken right)) stepSafe (draws, encode x)))
        (laneEmpirical size next)
    rw [sumCases_everywhere scrutinee _ _ stepSafe scrutineeSafe weakFirst weakSecond,
      Space.Operations.sumCases_apply]
    generalize meaning scrutinee scrutineeSafe (draws, encode x) = value
    cases value with
    | inl payload =>
        have same := rename_at first.exhibit firstSafe (Renaming.weaken left) weakFirst
          (payload, draws, encode x) (draws, encode x) (fun _ => rfl)
        exact (firstSquare x draws).trans (congrArg
          (fun law => SFinite.bind (Laws.embed .prob _ law) (laneEmpirical size next)) same.symm)
    | inr payload =>
        have same := rename_at second.exhibit secondSafe (Renaming.weaken right) weakSecond
          (payload, draws, encode x) (draws, encode x) (fun _ => rfl)
        exact (secondSquare x draws).trans (congrArg
          (fun law => SFinite.bind (Laws.embed .prob _ law) (laneEmpirical size next)) same.symm)

end RePPL.Inference.SMC.Population.Step
