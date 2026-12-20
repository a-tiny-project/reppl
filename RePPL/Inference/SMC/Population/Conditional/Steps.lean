module

public import RePPL.Inference.SMC.Population.Conditional
public import RePPL.Inference.MCMC.Invariant.Bind

@[expose] public section

set_option autoImplicit false

/-!
# Two conditional steps

A conditional step needs the new value to remember the value it left
(`extendAt`), so the value a conditional population carries is a history.

`recordAt` extends the history: it draws a step from the current value and
keeps the value beside the draw. The draw has unit weight and its parent is
the first component.

`observeAt` weighs the history: it scores at the current value and keeps it.
The proposal returns the value, the density is the score, and the parent is
the value itself.

With `Empty.emptyAt`, `resampleAt` and `Invariant.ParticleGibbs.gibbsAt` these
are particle Gibbs for a model written as draws and scores along a history.
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Conditional

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Safe.Values Ch.Meaning.Safe.Rules
open Forms.Population (populationTy)
open MCMC.Invariant.Bind (ret_law)
open Weighted.ComposeQBS (densityPair densityPair_apply densityPair_one unitPair_weighted)
open Pinned.Move (parentAt)

variable {context : Ctx} {current drawn : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {count : Nat} [NeZero count]

/-- Draw a step from the current value and keep the value beside the draw. -/
def recordProgram {grade : Grade} (step : Code (current :: context) grade drawn) :
    Code (current :: context) (grade.join .prob) (.product current drawn) :=
  ch% previous ⊢ do
    let value ← step
    return (previous, value)

theorem record_safe {grade : Grade} {step : Code (current :: context) grade drawn}
    (stepSafe : Safe step Measure.Set.univ) : Safe (recordProgram step) Measure.Set.univ :=
  Safe.bind stepSafe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))

/-- A recorded step's law is the step's law, each draw paired with the
current value. -/
theorem record_law {grade : Grade} {step : Code (current :: context) grade drawn}
    (stepSafe : Safe step Measure.Set.univ) (input : (environment (current :: context)).Carrier) :
    Laws.embed (grade.join .prob) (space (.product current drawn))
        (meaning (recordProgram step) (record_safe stepSafe) input) =
      SFinite.bind (Laws.embed grade (space drawn) (meaning step stepSafe input))
        (Hom.comp (SFinite.unit (space (.product current drawn)))
          (Space.pair (Hom.constant (space drawn) (space current) input.1)
            (Hom.identity (space drawn)))) := by
  erw [bind_embed_everywhere _ _ (record_safe stepSafe) stepSafe
    (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))]
  refine SFinite.bind_congr rfl fun value => ?_
  show Laws.embed .prob (space (.product current drawn))
    (meaning (.ret (.pair (.var (.tail .head)) (.var .head))) _
      ((value, input) : (environment (drawn :: current :: context)).Carrier)) = _
  rw [ret_law (Safe.pair (Safe.var _) (Safe.var _)), pair_apply _ _ _ (Safe.var _) (Safe.var _),
    var_apply, var_apply]
  rfl

/-- A recorded draw reweights as its draw does: when a proposal weighed by a
density has a step's law, the recorded proposal weighed by a density that reads
the draw's density at the recorded pair has the recorded step's law. -/
theorem record_reweights {right : Grade} {proposal : Code (current :: context) .prob drawn}
    {step : Code (current :: context) right drawn}
    {density : Val (drawn :: current :: context) (.real .nonneg)}
    {recorded : Val (.product current drawn :: current :: context) (.real .nonneg)}
    (proposalSafe : Safe proposal Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (densitySafe : Safe density Measure.Set.univ) (recordedSafe : Safe recorded Measure.Set.univ)
    (input : (environment (current :: context)).Carrier)
    (reads : ∀ value : (space drawn).Carrier,
      meaning recorded recordedSafe
          (((input.1, value) : (space (.product current drawn)).Carrier), input) =
        meaning density densitySafe (value, input))
    (reweights :
      SFinite.bind (Laws.embed .prob (space drawn) (meaning proposal proposalSafe input))
          (Hom.comp (SFinite.weightedLane (space drawn)) (densityPair densitySafe input)) =
        Laws.embed right (space drawn) (meaning step stepSafe input)) :
    SFinite.bind
        (Laws.embed .prob (space (.product current drawn))
          (meaning (recordProgram proposal) (record_safe proposalSafe) input))
        (Hom.comp (SFinite.weightedLane (space (.product current drawn)))
          (densityPair recordedSafe input)) =
      Laws.embed (right.join .prob) (space (.product current drawn))
        (meaning (recordProgram step) (record_safe stepSafe) input) := by
  refine (congrArg (fun law => SFinite.bind law _) (record_law proposalSafe input)).trans ?_
  rw [record_law stepSafe input, ← reweights, SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  show SFinite.bind (SFinite.pure (space (.product current drawn)) (input.1, value))
      (Hom.comp (SFinite.weightedLane (space (.product current drawn)))
        (densityPair recordedSafe input)) =
    SFinite.bind (SFinite.weightedLane (space drawn) (densityPair densitySafe input value))
      (Hom.comp (SFinite.unit (space (.product current drawn)))
        (Space.pair (Hom.constant (space drawn) (space current) input.1)
          (Hom.identity (space drawn))))
  rw [SFinite.pure_bind, Hom.comp_apply, densityPair_apply, densityPair_apply, reads value,
    Ch.Meaning.Square.weightedLane_point, Ch.Meaning.Square.weightedLane_point,
    Ch.Meaning.Square.weightedPoint_scale, Ch.Meaning.Square.weightedPoint_scale,
    ← SFinite.scale_bind, SFinite.pure_bind]
  rfl

/-- A recorded draw remembers the value it left: its first component. -/
theorem record_remembers {step : Code (current :: context) .prob drawn}
    (stepSafe : Safe step Measure.Set.univ) (input : (environment context).Carrier)
    (point : (space current).Carrier) :
    SFinite.Concentrated
      (SFinite.ofProbability (meaning (recordProgram step) (record_safe stepSafe)
        ((point, input) : (environment (current :: context)).Carrier)))
      fun arrival =>
        parentAt (.projectFirst (.var .head) : Val (.product current drawn :: context) current)
          (Safe.projectFirst (Safe.var _)) input arrival = point := by
  show SFinite.Concentrated (Laws.embed .prob (space (.product current drawn))
    (meaning (recordProgram step) (record_safe stepSafe)
      ((point, input) : (environment (current :: context)).Carrier))) _
  erw [bind_embed_everywhere _ _ (record_safe stepSafe) stepSafe
    (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))]
  refine SFinite.concentrated_bind _ _ fun value => ?_
  show SFinite.Concentrated (Laws.embed .prob (space (.product current drawn))
    (meaning (.ret (.pair (.var (.tail .head)) (.var .head))) _
      ((value, point, input) : (environment (drawn :: current :: context)).Carrier))) _
  rw [ret_law (Safe.pair (Safe.var _) (Safe.var _))]
  refine SFinite.concentrated_pure _ ?_
  show meaning (.projectFirst (.var .head) : Val (.product current drawn :: context) current)
      (Safe.projectFirst (Safe.var _))
      (meaning (.pair (.var (.tail .head)) (.var .head)) (Safe.pair (Safe.var _) (Safe.var _))
        ((value, point, input) : (environment (drawn :: current :: context)).Carrier), input) =
    point
  rw [projectFirst_apply _ _ (Safe.var _), var_apply,
    pair_apply _ _ _ (Safe.var _) (Safe.var _), var_apply]
  rfl

/-- A recorded draw from the current value is a conditional move. -/
@[macro_inline] def recordMove {left : Grade} {source : Code context left current}
    (sourceSafe : Safe source Measure.Set.univ)
    {step : Code (current :: context) .prob drawn} (stepSafe : Safe step Measure.Set.univ) :
    ConditionalMoveAnswer encode count (proposeStep count (recordProgram step) (ch% 1)) source
      (.bind source (recordProgram step)) :=
  proposeMove sourceSafe (record_safe stepSafe) (recordProgram step) (ch% 1)
    (record_safe stepSafe) (Safe.literal _ _)
    (fun x => by rw [densityPair_one, unitPair_weighted, SFinite.bind_unit]; rfl)
    (parent := .projectFirst (.var .head)) (Safe.projectFirst (Safe.var _))
    (fun x point => record_remembers stepSafe (encode x) point)

/-- A conditional population extends by a recorded draw from the current
value. -/
@[macro_inline] def recordAt {left : Grade} {source : Code context left current}
    {forward : Code context .prob (populationTy count current)}
    (held : ConditionalAnswer encode count forward source)
    {step : Code (current :: context) .prob drawn} (stepSafe : Safe step Measure.Set.univ) :
    ConditionalAnswer encode count
      (.bind forward (proposeStep count (recordProgram step) (ch% 1)))
      (.bind source (recordProgram step)) :=
  applyAt held (recordMove held.safe stepSafe)

/-- Score at the current value and keep it. -/
def observeProgram (weight : Val (current :: context) (.real .nonneg)) :
    Code (current :: context) .sfin current :=
  ch% state ⊢ do
    score weight
    return state

theorem observe_safe {weight : Val (current :: context) (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ) : Safe (observeProgram weight) Measure.Set.univ :=
  Safe.bind (Safe.score weightSafe) (Safe.ret (Safe.var _))

/-- The value returned at the weight is the score followed by the value. -/
theorem observe_reweights {weight : Val (current :: context) (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ)
    (weakenedSafe : Safe (weight.weaken current) Measure.Set.univ)
    (input : (environment context).Carrier) (point : (space current).Carrier) :
    SFinite.bind
        (Laws.embed .prob (space current)
          (meaning (Phrase.ret (.var .head) : Code (current :: context) .prob current)
            (Safe.ret (Safe.var _))
            ((point, input) : (environment (current :: context)).Carrier)))
        (Hom.comp (SFinite.weightedLane (space current))
          (densityPair weakenedSafe
            ((point, input) : (environment (current :: context)).Carrier))) =
      Laws.embed .sfin (space current)
        (meaning (observeProgram weight) (observe_safe weightSafe)
          ((point, input) : (environment (current :: context)).Carrier)) := by
  have weakened : meaning (weight.weaken current) weakenedSafe
        ((point, point, input) : (environment (current :: current :: context)).Carrier) =
      meaning weight weightSafe (point, input) :=
    rename_at weight weightSafe _ weakenedSafe _ _ (fun _ => rfl)
  rw [ret_law (Safe.var _), SFinite.pure_bind, Hom.comp_apply, var_apply]
  show SFinite.weightedLane (space current)
      (point, meaning (weight.weaken current) weakenedSafe (point, point, input)) = _
  rw [weakened, Ch.Meaning.Square.weightedLane_point, Ch.Meaning.Square.weightedPoint_scale]
  refine Eq.symm ((bind_embed_everywhere _ _ (observe_safe weightSafe) (Safe.score weightSafe)
    (Safe.ret (Safe.var _)) (point, input)).trans ?_)
  erw [score_apply _ _ weightSafe, Ch.Meaning.Space.Primitive.scoreValue_apply,
    ← SFinite.scale_pure, ← SFinite.scale_bind, SFinite.pure_bind]
  refine congrArg (fun law => SFinite.scale (space current) (_, law)) ?_
  exact (ret_law (Safe.var _) _ _).trans (congrArg (SFinite.pure _) (var_apply _ _ _))

/-- A score at the current value is a conditional move. -/
@[macro_inline] def observeMove {left : Grade} {source : Code context left current}
    (sourceSafe : Safe source Measure.Set.univ)
    {weight : Val (current :: context) (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ) :
    ConditionalMoveAnswer encode count
      (proposeStep count (.ret (.var .head)) (weight.weaken current)) source
      (.bind source (observeProgram weight)) :=
  proposeMove sourceSafe (observe_safe weightSafe) (.ret (.var .head)) (weight.weaken current)
    (Safe.ret (Safe.var _)) (Safe.rename _ _ weightSafe)
    (fun x => observe_reweights weightSafe _ (encode x.2) x.1)
    (parent := .var .head) (Safe.var _)
    (fun x point => by
      show SFinite.Concentrated (Laws.embed .prob (space current)
        (meaning (Phrase.ret (.var .head) : Code (current :: context) .prob current)
          (Safe.ret (Safe.var _))
          ((point, encode x) : (environment (current :: context)).Carrier))) _
      rw [ret_law (Safe.var _)]
      refine SFinite.concentrated_pure _ ?_
      show meaning (.var .head : Val (current :: context) current) (Safe.var _)
          ((meaning (.var .head : Val (current :: context) current) (Safe.var _)
            ((point, encode x) : (environment (current :: context)).Carrier), encode x) :
            (environment (current :: context)).Carrier) = point
      rw [var_apply, var_apply]
      rfl)

/-- A conditional population is weighed by a score at the current value. -/
@[macro_inline] def observeAt {left : Grade} {source : Code context left current}
    {forward : Code context .prob (populationTy count current)}
    (held : ConditionalAnswer encode count forward source)
    {weight : Val (current :: context) (.real .nonneg)}
    (weightSafe : Safe weight Measure.Set.univ) :
    ConditionalAnswer encode count
      (.bind forward (proposeStep count (.ret (.var .head)) (weight.weaken current)))
      (.bind source (observeProgram weight)) :=
  applyAt held (observeMove held.safe weightSafe)

end RePPL.Inference.SMC.Population.Conditional
