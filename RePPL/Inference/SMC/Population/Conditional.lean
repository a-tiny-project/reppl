module
public import RePPL.Inference.MCMC.Then

public import RePPL.Inference.SMC.Population.Pinned.Weighted
public import RePPL.Inference.MCMC.Invariant.Then
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata

@[expose] public section

set_option autoImplicit false

/-!
# Conditional populations

A conditional population for a target, beside a forward population program,
is probability code from a value to a marked population whose law, at every
environment an encoding reaches, is a conditional law of the target along the
lane-share marking of the forward program's law (`conditionalAt`): it
disintegrates the marked law of the forward population along the marked
value, and holds its value at the mark
(`Probability.QuasiBorel.SFinite.ConditionalLaw`).

The forward program is named because a conditional population is used beside
the forward run it conditions: each rule here states the forward program its
answer conditions, and that program is the one the population rules build
(`Population.Bind.stepAt`, `Population.Resample.stepAt`). Particle Gibbs needs
only that some population is conditioned, and forgets the name.

A conditional move between two targets, beside a forward population step,
is a transformer of conditional programs whose lift is a conditional step
(`Probability.QuasiBorel.SFinite.ConditionalStep`) between the targets
(`conditionalMoveAt`). Moves compose (`ConditionalMoveAnswer.andThen`) and
apply to a conditional population (`applyAt`), so a sweep can be composed
before it is seeded.

Conditional sequential Monte Carlo builds one by its rules. The unit
population under a uniform mark answers the unit value (`Empty.emptyAt`).
Extension by a weighted sampler of a continuation is a move from a source to
its bind (`extendMove`, applied by `extendAt`), when the sampler's value
determines its weight and the new value remembers its parent: the exhibit
draws the held population at the parent and moves it
(`Pinned.Move.liftProgram`). Conditional resampling is a move from a target to
itself (`resampleMove`, applied by `resampleAt`, in
`Conditional.Resample.Move`).

Particle Gibbs reads a conditional population as an invariant kernel
(`Invariant.ParticleGibbs.gibbsAt`).
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Conditional

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population (populationTy laneProgram)
open Population.Marked (markedTy mark reference)
open MCMC.Invariant.Law (sectionLaw)
open Weighted.Compose (reweightCode)
open Weighted.ComposeQBS (reweight_safe weightedSteps)
open Pinned.Move (liftProgram lift_safe lift_law lift_step parentAt)
open Pinned.Weighted (pinValue pinValue_safe pinValue_at weightAt weighs)

variable {context : Ctx} {current next : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {count : Nat} [NeZero count]

/-- Request a conditional population beside a forward population program, at
the environments an encoding reaches: probability code from a value to a
marked population whose section, at every reached environment, is a
conditional law of the target along the lane-share marking of the forward
program's law. -/
noncomputable def conditionalAt (encode : Hom X (environment context)) (current : Ty)
    (count : Nat) [NeZero count] (forward : Code context .prob (populationTy count current)) :
    Core.Request (Core.Law.LawFamily (environment context) (space current)) :=
  Core.Request.request (Exact.Law.lawInterface (current :: context) (markedTy count current))
    fun target conditional =>
      ∃ forwardSafe : Safe forward Measure.Set.univ, ∀ x,
        SFinite.ConditionalLaw (mark count current) (reference count current)
          (Laws.embed .prob _ (meaning forward forwardSafe (encode x)))
          (target (encode x)) (sectionLaw conditional (encode x))

/-- A conditional population for a target program beside a forward population
program, delivered as a program from a value to a marked population. -/
abbrev ConditionalAnswer (encode : Hom X (environment context)) (count : Nat) [NeZero count]
    (forward : Code context .prob (populationTy count current))
    {grade : Grade} (target : Code context grade current) :=
  Core.Law.LawAnswer (conditionalAt encode current count forward) target

/-- The forward step of a proposal weighed by a density: every lane proposes
and multiplies its weight by the density. -/
abbrev proposeStep (count : Nat) (proposal : Code (current :: context) .prob next)
    (density : Val (next :: current :: context) (.real .nonneg)) :
    Code (populationTy count current :: context) .prob (populationTy count next) :=
  laneProgram count (reweightCode (Exact.Tools.weightedProgram proposal density))

/-- A program whose section is a conditional law of the target along the
forward program's marking, at every reached environment, is a conditional
population for it. -/
@[macro_inline] def ofLaw {grade : Grade} {target : Code context grade current}
    {forward : Code context .prob (populationTy count current)}
    {conditional : Code (current :: context) .prob (markedTy count current)}
    (forwardSafe : Safe forward Measure.Set.univ) (targetSafe : Safe target Measure.Set.univ)
    (conditionalSafe : Safe conditional Measure.Set.univ)
    (law : ∀ x,
      SFinite.ConditionalLaw (mark count current) (reference count current)
        (Laws.embed .prob _ (meaning forward forwardSafe (encode x)))
        (Laws.embed grade (space current) (meaning target targetSafe (encode x)))
        (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning conditional conditionalSafe))
          (encode x))) :
    ConditionalAnswer encode count forward target where
  exhibit := conditional
  holds := ⟨_, _, ⟨targetSafe, rfl⟩, ⟨forwardSafe, law⟩, ⟨conditionalSafe, rfl⟩⟩

/-- The target of a conditional population is safe. -/
theorem ConditionalAnswer.safe {grade : Grade} {target : Code context grade current}
    {forward : Code context .prob (populationTy count current)}
    (held : ConditionalAnswer encode count forward target) : Safe target Measure.Set.univ := by
  obtain ⟨_, _, ⟨targetSafe, rfl⟩, _, _⟩ := held.holds
  exact targetSafe

/-! ### Conditional moves -/

/-- A conditional program: at a value, a marked population. -/
abbrev Program (context : Ctx) (current : Ty) (count : Nat) : Type :=
  Code (current :: context) .prob (markedTy count current)

/-- Lifts of conditional kernels, at every parameter. -/
abbrev Lift (X : Core.Law.QSpace) (current next : Ty) (count : Nat) : Type :=
  X.Carrier → Hom (space current) (SFinite.object (space (markedTy count current))) →
    Hom (space next) (SFinite.object (space (markedTy count next)))

/-- Transformers of conditional programs, delivered for a lift: every safe
program is carried to a safe program whose section, at every reached
environment, is the lift of the program's section. -/
noncomputable def moveInterface (encode : Hom X (environment context)) (current next : Ty)
    (count : Nat) : Core.Request.Interface (Lift X current next count) where
  Exhibit := Program context current count → Program context next count
  realizes transform lift :=
    ∀ conditional (conditionalSafe : Safe conditional Measure.Set.univ),
      ∃ movedSafe : Safe (transform conditional) Measure.Set.univ, ∀ x,
        sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (transform conditional) movedSafe))
            (encode x) =
          lift x (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning conditional conditionalSafe))
            (encode x))

/-- Request a conditional move between two targets beside a forward
population step: a transformer of conditional programs whose lift, at every
reached environment, carries every conditional law of the first target, along
the lane-share marking of any population law, to a conditional law of the
second along the marking of that law followed by the step. -/
noncomputable def conditionalMoveAt (encode : Hom X (environment context)) (current next : Ty)
    (count : Nat) [NeZero count]
    (step : Code (populationTy count current :: context) .prob (populationTy count next)) :
    Core.Request (Core.Law.LawFamily (environment context) (space current) ×
      Core.Law.LawFamily (environment context) (space next)) :=
  Core.Request.request (moveInterface encode current next count) fun targets lift =>
    ∃ stepSafe : Safe step Measure.Set.univ, ∀ x,
      SFinite.ConditionalStep (mark count current) (reference count current) (mark count next)
        (reference count next) (targets.1 (encode x)) (targets.2 (encode x))
        (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning step stepSafe)) (encode x)) (lift x)

request_facts {
  key := ``conditionalMoveAt
  category := some .invariant }

/-- A conditional move between two target programs beside a forward step,
delivered as a transformer of conditional programs. -/
abbrev ConditionalMoveAnswer (encode : Hom X (environment context)) (count : Nat) [NeZero count]
    (step : Code (populationTy count current :: context) .prob (populationTy count next))
    {left right : Grade} (first : Code context left current) (second : Code context right next) :=
  Core.Answer
    ((Core.Law.churchLawSubject context left current).product
      (Core.Law.churchLawSubject context right next))
    (conditionalMoveAt encode current next count step) (first, second)

/-- A conditional population followed by a conditional move is a conditional
population for the move's second target, beside the forward population
followed by the move's step. -/
@[macro_inline] def applyAt {left right : Grade} {first : Code context left current}
    {second : Code context right next} {forward : Code context .prob (populationTy count current)}
    {step : Code (populationTy count current :: context) .prob (populationTy count next)}
    (held : ConditionalAnswer encode count forward first)
    (move : ConditionalMoveAnswer encode count step first second) :
    ConditionalAnswer encode count (.bind forward step) second where
  exhibit := move.exhibit held.exhibit
  holds := by
    obtain ⟨_, _, ⟨_, rfl⟩, ⟨forwardSafe, law⟩, ⟨conditionalSafe, rfl⟩⟩ := held.holds
    obtain ⟨⟨_, _⟩, lift, ⟨⟨_, rfl⟩, ⟨secondSafe, rfl⟩⟩, ⟨stepSafe, steps⟩, realizes⟩ :=
      move.holds
    obtain ⟨movedSafe, moved⟩ := realizes held.exhibit conditionalSafe
    refine ⟨_, _, ⟨secondSafe, rfl⟩, ⟨Safe.bind forwardSafe stepSafe, fun x => ?_⟩,
      ⟨movedSafe, rfl⟩⟩
    have carried := steps x _ _ (law x)
    have bound : Laws.embed .prob (space (populationTy count next))
        (meaning (.bind forward step) (Safe.bind forwardSafe stepSafe) (encode x)) =
      SFinite.bind (Laws.embed .prob _ (meaning forward forwardSafe (encode x)))
        (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning step stepSafe)) (encode x)) :=
      (bind_embed_everywhere _ _ (Safe.bind forwardSafe stepSafe) forwardSafe stepSafe
        (encode x)).trans (SFinite.bind_congr rfl fun _ => rfl)
    show SFinite.ConditionalLaw _ _
      (Laws.embed .prob (space (populationTy count next))
        (meaning (.bind forward step) (Safe.bind forwardSafe stepSafe) (encode x))) _
      (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (move.exhibit held.exhibit) movedSafe))
        (encode x))
    rw [bound, moved x]
    exact carried

/-- Conditional moves compose: transform by the first move, then by the
second, beside the first step followed by the second. -/
@[macro_inline] def ConditionalMoveAnswer.andThen {middle : Ty} {left between right : Grade}
    {first : Code context left current} {middleTarget : Code context between middle}
    {last : Code context right next}
    {step : Code (populationTy count current :: context) .prob (populationTy count middle)}
    {following : Code (populationTy count middle :: context) .prob (populationTy count next)}
    (move : ConditionalMoveAnswer encode count step first middleTarget)
    (rest : ConditionalMoveAnswer encode count following middleTarget last) :
    ConditionalMoveAnswer encode count (MCMC.Then.thenProgram step following) first last where
  exhibit := fun conditional => rest.exhibit (move.exhibit conditional)
  holds := by
    obtain ⟨⟨_, _⟩, lift, ⟨⟨firstSafe, rfl⟩, ⟨_, rfl⟩⟩, ⟨stepSafe, steps⟩, realizes⟩ :=
      move.holds
    obtain ⟨⟨_, _⟩, restLift, ⟨⟨_, rfl⟩, ⟨lastSafe, rfl⟩⟩, ⟨followingSafe, restSteps⟩,
      restRealizes⟩ := rest.holds
    refine ⟨(_, _), fun x conditional => restLift x (lift x conditional),
      ⟨⟨firstSafe, rfl⟩, ⟨lastSafe, rfl⟩⟩,
      ⟨MCMC.Invariant.Then.thenProgram_safe stepSafe followingSafe, fun x => ?_⟩,
      fun conditional conditionalSafe => ?_⟩
    · rw [MCMC.Invariant.Then.sectionLaw_thenProgram stepSafe followingSafe]
      exact (steps x).comp (restSteps x)
    · obtain ⟨movedSafe, moved⟩ := realizes conditional conditionalSafe
      obtain ⟨lastMovedSafe, lastMoved⟩ := restRealizes _ movedSafe
      exact ⟨lastMovedSafe, fun x => (lastMoved x).trans (congrArg (restLift x) (moved x))⟩

/-- Extension by a weighted sampler of a continuation is a conditional move
from a source to its bind, when the sampler's value determines its weight and
the new value remembers its parent. The forward step runs the sampler's lane;
the transformer draws the held population at the parent and moves it
(`Pinned.Move.liftProgram`). -/
@[macro_inline] def extendMove {left right : Grade} {source : Code context left current}
    {body : Code (current :: context) right next}
    (sourceSafe : Safe source Measure.Set.univ)
    (continuation : Core.Answer (Core.Law.churchLawSubject (current :: context) right next)
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding current encode) next) body)
    {weight : Val (next :: current :: context) (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ)
    {parent : Val (next :: context) current} (parentSafe : Safe parent Measure.Set.univ)
    (determined : ∀ (samplerSafe : Safe continuation.exhibit Measure.Set.univ) x point,
      SFinite.Concentrated (SFinite.ofProbability (weightedSteps samplerSafe (encode x) point))
        fun drawn => drawn.2 = weightAt (encode x) weight weightSafe (point, drawn.1))
    (parented : ∀ (samplerSafe : Safe continuation.exhibit Measure.Set.univ) x point,
      SFinite.Concentrated (SFinite.stepBarycenter (weightedSteps samplerSafe (encode x)) point)
        fun arrival => parentAt parent parentSafe (encode x) arrival = point) :
    ConditionalMoveAnswer encode count (laneProgram count (reweightCode continuation.exhibit))
      source (.bind source body) where
  exhibit := liftProgram count (reweightCode continuation.exhibit) (pinValue weight) parent
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, satisfied, ⟨samplerSafe, rfl⟩⟩ := continuation.holds
    refine ⟨(_, _),
      fun x held => SFinite.bindContext (Hom.comp held (parentAt parent parentSafe (encode x)))
        (Pinned.Move.moveAt count (reweightCode continuation.exhibit) (reweight_safe samplerSafe)
          (pinValue weight) (pinValue_safe weight weightSafe) (encode x)),
      ⟨⟨sourceSafe, rfl⟩, ⟨Safe.bind sourceSafe bodySafe, rfl⟩⟩,
      ⟨Bind.laneProgram_safe count (reweight_safe samplerSafe), fun x => ?_⟩,
      fun conditional conditionalSafe =>
        ⟨lift_safe count _ (reweight_safe samplerSafe) _ (pinValue_safe weight weightSafe) parent
          parentSafe _ conditionalSafe,
        fun x => lift_law count (reweightCode continuation.exhibit) (reweight_safe samplerSafe)
          (pinValue weight) (pinValue_safe weight weightSafe) parent parentSafe conditional
          conditionalSafe (encode x)⟩⟩
    have same : SFinite.stepBarycenter (weightedSteps samplerSafe (encode x)) =
        sectionLaw (Hom.comp (Laws.embed right _) (meaning body bodySafe)) (encode x) :=
      Hom.ext fun arrived => satisfied (arrived, x)
    have lifted := lift_step count _ (reweight_safe samplerSafe) _
      (pinValue_safe weight weightSafe) parent parentSafe (encode x)
      (Laws.embed left (space current) (meaning source sourceSafe (encode x)))
      (SFinite.stepBarycenter (weightedSteps samplerSafe (encode x)))
      (parented samplerSafe x)
      (fun entry arrival => by rw [pinValue_at (encode x) weight weightSafe]; rfl)
      (by
        rw [pinValue_at (encode x) weight weightSafe]
        exact weighs samplerSafe (encode x) _ (determined samplerSafe x))
    rw [same] at lifted
    have target : Laws.embed (Grade.join left right) (space next)
        (meaning (.bind source body) (Safe.bind sourceSafe bodySafe) (encode x)) =
      SFinite.bind (Laws.embed left (space current) (meaning source sourceSafe (encode x)))
        (sectionLaw (Hom.comp (Laws.embed right _) (meaning body bodySafe)) (encode x)) := by
      erw [bind_embed_everywhere _ _ (Safe.bind sourceSafe bodySafe) sourceSafe bodySafe]
      rfl
    show SFinite.ConditionalStep _ _ _ _ _
      (Laws.embed (Grade.join left right) (space next)
        (meaning (.bind source body) (Safe.bind sourceSafe bodySafe) (encode x))) _ _
    rw [target]
    exact lifted

/-- A conditional population for a source and a weighted sampler of a
continuation answer their bind, when the sampler's value determines its
weight and the new value remembers its parent: the population followed by
`extendMove`. -/
@[macro_inline] def extendAt {left right : Grade} {source : Code context left current}
    {body : Code (current :: context) right next}
    {forward : Code context .prob (populationTy count current)}
    (held : ConditionalAnswer encode count forward source)
    (continuation : Core.Answer (Core.Law.churchLawSubject (current :: context) right next)
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding current encode) next) body)
    {weight : Val (next :: current :: context) (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ)
    {parent : Val (next :: context) current} (parentSafe : Safe parent Measure.Set.univ)
    (determined : ∀ (samplerSafe : Safe continuation.exhibit Measure.Set.univ) x point,
      SFinite.Concentrated (SFinite.ofProbability (weightedSteps samplerSafe (encode x) point))
        fun drawn => drawn.2 = weightAt (encode x) weight weightSafe (point, drawn.1))
    (parented : ∀ (samplerSafe : Safe continuation.exhibit Measure.Set.univ) x point,
      SFinite.Concentrated (SFinite.stepBarycenter (weightedSteps samplerSafe (encode x)) point)
        fun arrival => parentAt parent parentSafe (encode x) arrival = point) :
    ConditionalAnswer encode count
      (.bind forward (laneProgram count (reweightCode continuation.exhibit)))
      (.bind source body) :=
  applyAt held (extendMove held.safe continuation weightSafe parentSafe determined parented)

/-- Extension along a proposal weighed by a density is a conditional move from
a source to its bind, when the reweighted proposal is the continuation and the
proposal's draws remember the value they left. The density determines the
weight, so `extendMove`'s premises are met. -/
@[macro_inline] def proposeMove {left right : Grade} {source : Code context left current}
    {body : Code (current :: context) right next}
    (sourceSafe : Safe source Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (proposal : Code (current :: context) .prob next)
    (density : Val (next :: current :: context) (.real .nonneg))
    (proposalSafe : Safe proposal Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ)
    (reweights : ∀ x,
      SFinite.bind
          (Laws.embed .prob (space next)
            (meaning proposal proposalSafe (Weighted.Law.extendEncoding current encode x)))
          (Hom.comp (SFinite.weightedLane (space next))
            (Weighted.ComposeQBS.densityPair densitySafe
              (Weighted.Law.extendEncoding current encode x))) =
        Laws.embed right (space next)
          (meaning body bodySafe (Weighted.Law.extendEncoding current encode x)))
    {parent : Val (next :: context) current} (parentSafe : Safe parent Measure.Set.univ)
    (remembers : ∀ x point,
      SFinite.Concentrated
        (SFinite.ofProbability (meaning proposal proposalSafe
          ((point, encode x) : (environment (current :: context)).Carrier)))
        fun arrival => parentAt parent parentSafe (encode x) arrival = point) :
    ConditionalMoveAnswer encode count (proposeStep count proposal density) source
      (.bind source body) :=
  extendMove sourceSafe
    (Weighted.Law.importanceAt bodySafe proposal density proposalSafe densitySafe reweights)
    densitySafe parentSafe
    (fun _ x point =>
      Pinned.Weighted.determined_weightedProgram (encode x) density densitySafe proposalSafe point)
    (fun _ x point =>
      Pinned.Weighted.parented_weightedProgram (encode x) density densitySafe proposalSafe
        parentSafe point (remembers x point))

/-- A conditional population for a source extends along a proposal weighed by
a density: the population followed by `proposeMove`. -/
@[macro_inline] def proposeAt {left right : Grade} {source : Code context left current}
    {body : Code (current :: context) right next}
    {forward : Code context .prob (populationTy count current)}
    (held : ConditionalAnswer encode count forward source)
    (bodySafe : Safe body Measure.Set.univ)
    (proposal : Code (current :: context) .prob next)
    (density : Val (next :: current :: context) (.real .nonneg))
    (proposalSafe : Safe proposal Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ)
    (reweights : ∀ x,
      SFinite.bind
          (Laws.embed .prob (space next)
            (meaning proposal proposalSafe (Weighted.Law.extendEncoding current encode x)))
          (Hom.comp (SFinite.weightedLane (space next))
            (Weighted.ComposeQBS.densityPair densitySafe
              (Weighted.Law.extendEncoding current encode x))) =
        Laws.embed right (space next)
          (meaning body bodySafe (Weighted.Law.extendEncoding current encode x)))
    {parent : Val (next :: context) current} (parentSafe : Safe parent Measure.Set.univ)
    (remembers : ∀ x point,
      SFinite.Concentrated
        (SFinite.ofProbability (meaning proposal proposalSafe
          ((point, encode x) : (environment (current :: context)).Carrier)))
        fun arrival => parentAt parent parentSafe (encode x) arrival = point) :
    ConditionalAnswer encode count (.bind forward (proposeStep count proposal density))
      (.bind source body) :=
  applyAt held (proposeMove held.safe bodySafe proposal density proposalSafe densitySafe reweights
    parentSafe remembers)

end RePPL.Inference.SMC.Population.Conditional
