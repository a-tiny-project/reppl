module

public import RePPL.Inference.SMC.Population.Overwrite
public import RePPL.Inference.SMC.Population.Marked

@[expose] public section

set_option autoImplicit false

/-!
# A conditional propagation step

A propagation step runs a lane program on every lane (`step`). Its
conditional counterpart draws the new value at the marked lane's value, runs
the same step, and writes the new value's entry over the marked lane, keeping
the mark (`placed`).

The two markings and that move complete a square (`square`) whenever the lane
program, weighed by the weight it returns, is the extension of the target at
the lane's value, weighed by the lane's weight and returned as the pinned
entry (`weighs`). The square is checked one lane at a time: weighing the new
population at a lane is drawing that lane at its weight and writing it over
(`Probability.QuasiBorel.SFinite.bind_written`), because a lane program's
population keeps its law under such a write (`Overwrite.laneProgram_overwrite`).

So the step is a conditional step from the target to its extension
(`conditional_step`). The move is a premise at each point (`moves`): any
program whose law is the step followed by the write supplies it.
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Pinned

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population (populationTy laneProgram)
open Population.Marked (markedTy mark markAt reference)
open Population.Overwrite (overwriteAt overwriteAt_apply laneProgram_overwrite)
open MCMC.Invariant.Law (sectionLaw)

variable {context : Ctx} {current next : Ty} (count : Nat)
  {lane : Code (.product current (.real .nonneg) :: context) .prob (.product next (.real .nonneg))}
  (laneSafe : Safe lane Measure.Set.univ)

/-- A population with an entry written over one lane, marked there. -/
noncomputable def placed (index : Fin count)
    (held : (space (.product next (.real .nonneg))).Carrier) :
    Hom (space (populationTy count next)) (space (markedTy count next)) :=
  Space.pair
    (Hom.comp (overwriteAt count ((index, ()) : Shape.Index [count]))
      (Space.pair (Hom.constant _ _ held) (Hom.identity _)))
    (Hom.constant _ (atomic (.index [count])) (index, ()))

/-- The written lane holds the entry. -/
theorem overwriteAt_here (index : Fin count)
    (held : (space (.product next (.real .nonneg))).Carrier)
    (population : (space (populationTy count next)).Carrier) :
    overwriteAt count ((index, ()) : Shape.Index [count]) (held, population) (index, ()) =
      held := by
  rw [overwriteAt_apply, Shape.indexEqual_iff.mpr rfl]
  rfl

/-- The propagation step: the lane program on every lane, at one
environment. -/
noncomputable def step (input : (environment context).Carrier) :
    Hom (space (populationTy count current)) (SFinite.object (space (populationTy count next))) :=
  sectionLaw (Hom.comp (Laws.embed .prob _)
    (meaning (laneProgram count lane) (Bind.laneProgram_safe count laneSafe))) input

variable (input : (environment context).Carrier)
  (extension : Hom (space current) (SFinite.object (space next)))
  (pin : Hom (Space.product (space (.product current (.real .nonneg))) (space next))
    (space (.product next (.real .nonneg))))
  (move : Hom (Space.product (space next) (space (markedTy count current)))
    (SFinite.object (space (markedTy count next))))

/-- The lane's law weighed by the weight it returns is the extension at the
lane's value, weighed by the lane's weight and returned as the pinned
entry. -/
def Weighs : Prop :=
  ∀ entry : (space (.product current (.real .nonneg))).Carrier,
    SFinite.bind (SFinite.ofProbability (meaning lane laneSafe (entry, input)))
        (Hom.comp (SFinite.weightedPoint (space (.product next (.real .nonneg))))
          (Space.pair
            (Hom.comp SFinite.finiteWeight (Space.second (space next) SFinite.finiteWeightSpace))
            (Hom.identity _))) =
      SFinite.scale (space (.product next (.real .nonneg)))
        (SFinite.finiteWeight entry.2, SFinite.map (Space.curry pin entry) (extension entry.1))

/-- The move runs the step and writes the pinned entry over the marked
lane. -/
def Moves : Prop :=
  ∀ (arrival : (space next).Carrier) (population : (space (populationTy count current)).Carrier)
    (index : Fin count),
    move (arrival, (population, (index, ()))) =
      SFinite.map (placed count index (pin (population (index, ()), arrival)))
        (step count laneSafe input population)

/-- An entry's weight. -/
noncomputable def entryWeight (ty : Ty) :
    Hom (space (.product ty (.real .nonneg))) SFinite.weightSpace :=
  Hom.comp SFinite.finiteWeight (Space.second (space ty) SFinite.finiteWeightSpace)

/-- A population's weight at one lane. -/
noncomputable def laneWeight (index : Fin count) :
    Hom (space (populationTy count next)) SFinite.weightSpace :=
  Hom.comp (entryWeight next)
    (Hom.comp (SFinite.laneAt (space next) index) (Law.lanes count next))

/-- A population marked at one lane. -/
noncomputable def marking (index : Fin count) :
    Hom (space (populationTy count next)) (SFinite.object (space (markedTy count next))) :=
  Hom.comp (SFinite.unit (space (markedTy count next)))
    (Space.pair (Hom.identity _) (Hom.constant _ (atomic (.index [count])) (index, ())))

theorem markAt_scale (index : Fin count) :
    markAt count next index =
      Hom.comp (SFinite.scale (space (markedTy count next)))
        (Space.pair (laneWeight count index) (marking count index)) :=
  Hom.ext fun _ => rfl

/-- The square at one lane. -/
theorem lane_square (weighs : Weighs laneSafe input extension pin)
    (moves : Moves count laneSafe input pin move) (index : Fin count)
    (population : (space (populationTy count current)).Carrier) :
    SFinite.bind (step count laneSafe input population) (markAt count next index) =
      SFinite.bind (markAt count current index population)
        (SFinite.bindContext (Hom.comp extension (reference count current))
          (Hom.comp move (Space.swap _ _))) := by
  rw [Marked.markAt_bind, markAt_scale]
  have written := SFinite.bind_written
    (SFinite.ofProbability (meaning lane laneSafe (population (index, ()), input)))
    (step count laneSafe input population)
    (overwriteAt count ((index, ()) : Shape.Index [count]))
    (entryWeight next) (laneWeight count index)
    (laneProgram_overwrite count laneSafe input population index)
    (fun point => congrArg (entryWeight next) (overwriteAt_here count index point.1 point.2))
    (marking count index)
  rw [written]
  have weighed := weighs (population (index, ()))
  unfold entryWeight
  rw [weighed, ← SFinite.scale_bind, SFinite.bind_map, SFinite.bindContext_apply, Law.lanes_apply]
  refine congrArg (fun law => SFinite.scale (space (markedTy count next))
    (SFinite.finiteWeight (population (index, ())).2, law)) ?_
  refine SFinite.bind_congr (congrArg extension
    (Marked.reference_apply count current population (index, ())).symm) fun arrival => ?_
  refine Eq.trans ?_ (moves arrival population index).symm
  show SFinite.bindContext
      (Hom.constant _ (SFinite.object (space (populationTy count next)))
        (step count laneSafe input population))
      (Hom.comp (marking count index) (overwriteAt count ((index, ()) : Shape.Index [count])))
      (pin (population (index, ()), arrival)) = _
  rw [SFinite.bindContext_apply]
  exact SFinite.bind_congr rfl fun reached => rfl

variable [NeZero count]

/-- The markings and the move complete the square of the propagation step. -/
theorem square (weighs : Weighs laneSafe input extension pin)
    (moves : Moves count laneSafe input pin move) :
    Hom.comp (SFinite.extend (mark count next)) (step count laneSafe input) =
      Hom.comp (SFinite.extend (SFinite.bindContext (Hom.comp extension (reference count current))
        (Hom.comp move (Space.swap _ _)))) (mark count current) := by
  unfold mark
  rw [SFinite.bind_laneAverage, SFinite.extend_laneAverage]
  apply Hom.ext
  intro population
  exact SFinite.laneAverage_congr _ population fun index =>
    lane_square count laneSafe input extension pin move weighs moves index population

/-- The propagation step is a conditional step from a target to its
extension, when the extension's values remember their parents and the pinned
entry holds the new value. -/
theorem conditional_step (target : SFinite.Law (space current))
    (parent : Hom (space next) (space current))
    (parented : ∀ point,
      SFinite.Concentrated (extension point) fun arrival => parent arrival = point)
    (holds : ∀ entry arrival, (pin (entry, arrival)).1 = arrival)
    (weighs : Weighs laneSafe input extension pin)
    (moves : Moves count laneSafe input pin move) :
    SFinite.ConditionalStep (mark count current) (reference count current) (mark count next)
      (reference count next) target (SFinite.bind target extension) (step count laneSafe input)
      fun conditional => SFinite.bindContext (Hom.comp conditional parent) move :=
  SFinite.ConditionalStep.of_extension target extension parent move parented
    (square count laneSafe input extension pin move weighs moves) fun arrival held => by
      show SFinite.Concentrated (move (arrival, (held.1, (held.2.1, ())))) _
      rw [moves arrival held.1 held.2.1]
      refine SFinite.concentrated_bind _ _ fun reached => ?_
      show SFinite.Concentrated (SFinite.pure (space (markedTy count next))
        (placed count held.2.1 (pin (held.1 (held.2.1, ()), arrival)) reached)) _
      refine SFinite.concentrated_pure _ ?_
      show (overwriteAt count ((held.2.1, ()) : Shape.Index [count])
        (pin (held.1 (held.2.1, ()), arrival), reached) (held.2.1, ())).1 = arrival
      rw [overwriteAt_here]
      exact holds _ _

end RePPL.Inference.SMC.Population.Pinned
