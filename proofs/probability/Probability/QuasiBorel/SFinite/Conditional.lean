module

public import Probability.QuasiBorel.SFinite.Weight
public import Probability.QuasiBorel.SFinite.Product

set_option autoImplicit false

/-!
# Conditional laws along a marking

A marking is a kernel from populations to marked populations (`mark`) with a
morphism that reads the marked value back (`reference`). A conditional law
disintegrates the marked law of a population law along the marked value: a
kernel from values to marked populations whose bind after a target is that
marked law, and whose law at each value holds the value (`ConditionalLaw`).
When the kernel has mass one, reading the marked law back returns the target
(`ConditionalLaw.reads`).

A population step has a conditional counterpart when it carries conditional
laws to conditional laws (`ConditionalStep`), and such steps compose
(`ConditionalStep.comp`). A step is one for every target when a move on marked
populations completes the square with the two markings and keeps the marked
value (`ConditionalStep.of_move`): the disintegration is associativity and the
square, and the marked value is kept because both kernels keep it.
A step that extends the target, as propagation does, is a conditional step
from the target to its extension when a move pinned at the new value completes
the square after the new value is drawn at the marked one
(`ConditionalStep.of_extension`): the new value and the conditional law
commute.

The reference chain draws a marked population at a value, refreshes it and
reads the marked value (`referenceChain`). It keeps the target of a
conditional law of mass one whenever the refresh keeps the marked law
(`ConditionalLaw.chain_invariant`), which a refresh that keeps the marking of
every population does (`refresh_keeps`). More generally any kernel that reads
the marked law as the marked value does keeps the target
(`ConditionalLaw.reading_invariant`): a particle Gibbs step that redraws a
lane from the weights and reads it never forms the refreshed mark.

A step that draws a population whose law is unchanged when a fresh draw of
one part is written over that part can be weighed at that part in two ways:
weigh the population by what it holds there, or draw the part at its own
weight and write it over an unweighed population (`bind_written`). This is
what lets a conditional step run the unconditional step and write the held
value in.

Everything is an equation of laws in the monad. Neither spaces of populations
nor lanes are named: conditional sequential Monte Carlo is the case where the
marking weighs each lane of a population by its share.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space

universe u

variable {value population marked : Space.{0, u} realSource}
  {result arrived reached : Space.{0, u} realSource}
  {final landed ended : Space.{0, u} realSource}

/-- `conditional` disintegrates the marked law of `draws` along the marked
value, from `target`, and its law at each value holds that value. No law is
asked to have mass one. -/
structure ConditionalLaw (mark : Hom population (object marked)) (reference : Hom marked value)
    (draws : Law population) (target : Law value) (conditional : Hom value (object marked)) :
    Prop where
  disintegrates : bind target conditional = bind draws mark
  pinned : ∀ point, Concentrated (conditional point) fun held => reference held = point

/-- The marked law of a conditional law of mass one reads its target at the
marked value. The mass is needed: the marked value is `point` under
`conditional point`, and only a law of mass one binds a constant to it. -/
theorem ConditionalLaw.reads {mark : Hom population (object marked)}
    {reference : Hom marked value} {draws : Law population} {target : Law value}
    {conditional : Hom value (object marked)}
    (law : ConditionalLaw mark reference draws target conditional)
    (markov : ∀ point, Measure.IsProbability (conditional point).val) :
    bind (bind draws mark) (Hom.comp (unit value) reference) = target := by
  rw [← law.disintegrates, bind_assoc]
  refine (bind_congr rfl fun point => ?_).trans (bind_unit target)
  show bind (conditional point) (Hom.comp (unit value) reference) = pure value point
  rw [law.pinned point (Hom.comp (unit value) reference)
    (Hom.constant marked (object value) (pure value point))
    fun held here => congrArg (pure value) here]
  exact bind_probability_const _ (markov point) _

/-- A population step with a conditional counterpart: `lift` carries every
conditional law of the input for `source` to one of the output for `target`. -/
@[expose] def ConditionalStep (mark : Hom population (object marked))
    (reference : Hom marked value) (next : Hom arrived (object reached))
    (nextReference : Hom reached result) (source : Law value) (target : Law result)
    (step : Hom population (object arrived))
    (lift : Hom value (object marked) → Hom result (object reached)) : Prop :=
  ∀ draws conditional, ConditionalLaw mark reference draws source conditional →
    ConditionalLaw next nextReference (bind draws step) target (lift conditional)

/-- Conditional steps compose. -/
theorem ConditionalStep.comp {mark : Hom population (object marked)}
    {reference : Hom marked value} {next : Hom arrived (object reached)}
    {nextReference : Hom reached result} {last : Hom landed (object ended)}
    {lastReference : Hom ended final} {source : Law value} {middle : Law result}
    {target : Law final} {step : Hom population (object arrived)}
    {following : Hom arrived (object landed)}
    {lift : Hom value (object marked) → Hom result (object reached)}
    {nextLift : Hom result (object reached) → Hom final (object ended)}
    (first : ConditionalStep mark reference next nextReference source middle step lift)
    (second : ConditionalStep next nextReference last lastReference middle target following
      nextLift) :
    ConditionalStep mark reference last lastReference source target
      (Hom.comp (extend following) step) fun conditional => nextLift (lift conditional) := by
  intro draws conditional law
  have carried := second _ _ (first draws conditional law)
  rw [bind_assoc] at carried
  exact carried

/-- A move on marked populations keeps the marked value when its law from each
marked population holds that population's marked value. -/
@[expose] def Retains (reference : Hom marked value) (nextReference : Hom reached value)
    (move : Hom marked (object reached)) : Prop :=
  ∀ held, Concentrated (move held) fun arrival => nextReference arrival = reference held

/-- A step whose markings a move completes to a square, the move keeping the
marked value, is a conditional step for every target, and its lift follows the
conditional law by the move. -/
theorem ConditionalStep.of_move {mark : Hom population (object marked)}
    {reference : Hom marked value} {next : Hom arrived (object reached)}
    {nextReference : Hom reached value} (target : Law value)
    {step : Hom population (object arrived)} {move : Hom marked (object reached)}
    (square : Hom.comp (extend next) step = Hom.comp (extend move) mark)
    (retains : Retains reference nextReference move) :
    ConditionalStep mark reference next nextReference target target step
      fun conditional => Hom.comp (extend move) conditional := by
  intro draws conditional law
  constructor
  · show bind target (Hom.comp (extend move) conditional) = bind (bind draws step) next
    rw [← bind_assoc, law.disintegrates, bind_assoc, bind_assoc, square]
  · intro point
    show Concentrated (bind (conditional point) move) _
    exact concentrated_bind_on (conditional point) move
      (concentrated_mono (law.pinned point) fun held here => here ▸ retains held)

/-- A step that extends the target. The target's extension draws a new value
from each value, and `parent` reads the old value back from the new one. A
pinned move takes the new value and a marked population to a marked population
that holds the new value. The step is a conditional step from the target to
its extension when drawing the new value at the marked value and then moving
completes the square of the two markings; its lift draws the conditional law
at the new value's parent and moves it, pinned at the new value.

The new value and the conditional law are drawn independently once the parent
is known, so the two draws commute: that is the proof. -/
theorem ConditionalStep.of_extension {mark : Hom population (object marked)}
    {reference : Hom marked value} {next : Hom arrived (object reached)}
    {nextReference : Hom reached result} (target : Law value)
    (extension : Hom value (object result)) (parent : Hom result value)
    {step : Hom population (object arrived)}
    (move : Hom (Space.product result marked) (object reached))
    (parented : ∀ point, Concentrated (extension point) fun arrival => parent arrival = point)
    (square : Hom.comp (extend next) step =
      Hom.comp (extend (bindContext (Hom.comp extension reference)
        (Hom.comp move (Space.swap marked result)))) mark)
    (holds : ∀ arrival held,
      Concentrated (move (arrival, held)) fun landing => nextReference landing = arrival) :
    ConditionalStep mark reference next nextReference target (bind target extension) step
      fun conditional => bindContext (Hom.comp conditional parent) move := by
  intro draws conditional law
  constructor
  · show bind (bind target extension) (bindContext (Hom.comp conditional parent) move) =
      bind (bind draws step) next
    rw [bind_assoc draws, square, ← bind_assoc draws, ← law.disintegrates, bind_assoc,
      bind_assoc]
    refine bind_congr rfl fun point => ?_
    show bind (extension point) (bindContext (Hom.comp conditional parent) move) =
      bind (conditional point) (bindContext (Hom.comp extension reference)
        (Hom.comp move (Space.swap marked result)))
    rw [parented point (bindContext (Hom.comp conditional parent) move)
        (bindContext (Hom.constant result (object marked) (conditional point)) move)
        (fun arrival here => by
          rw [bindContext_apply, bindContext_apply]
          exact congrArg (fun law => bind law _) (congrArg conditional here)),
      law.pinned point
        (bindContext (Hom.comp extension reference) (Hom.comp move (Space.swap marked result)))
        (bindContext (Hom.constant marked (object result) (extension point))
          (Hom.comp move (Space.swap marked result)))
        (fun held here => by
          rw [bindContext_apply, bindContext_apply]
          exact congrArg (fun law => bind law _) (congrArg extension here))]
    exact bind_comm (extension point) (conditional point) move
  · intro arrival
    show Concentrated (bindContext (Hom.comp conditional parent) move arrival) _
    rw [bindContext_apply]
    exact concentrated_bind_on (conditional (parent arrival)) (Space.curry move arrival)
      (concentrated_of_forall (conditional (parent arrival))
        (holds := fun held => Concentrated (Space.curry move arrival held)
          fun landing => nextReference landing = arrival)
        fun held => holds arrival held)

/-- A population whose law is kept when a fresh draw of one part is written
over that part, weighed by what it holds there, is the part drawn at its own
weight and written over the population. `held` reads the weight at the written
part, so it is the part's own weight after a write. -/
theorem bind_written {entry target : Space.{0, u} realSource} (lane : Law entry)
    (draws : Law population) (write : Hom (Space.product entry population) population)
    (own : Hom entry weightSpace) (held : Hom population weightSpace)
    (kept : map write (product entry population (lane, draws)) = draws)
    (reads : ∀ point, held (write point) = own point.1)
    (kernel : Hom population (object target)) :
    bind draws (Hom.comp (scale target) (Space.pair held kernel)) =
      bind (bind lane (Hom.comp (weightedPoint entry) (Space.pair own (Hom.identity entry))))
        (bindContext (Hom.constant entry (object population) draws) (Hom.comp kernel write)) := by
  rw [bind_assoc]
  refine (congrArg (fun law => bind law (Hom.comp (scale target) (Space.pair held kernel)))
    kept.symm).trans ?_
  rw [bind_map, product_bind]
  refine bind_congr rfl fun point => ?_
  show bindContext (Hom.constant entry (object population) draws)
      (Hom.comp (Hom.comp (scale target) (Space.pair held kernel)) write) point =
    bind (scale entry (own point, pure entry point))
      (bindContext (Hom.constant entry (object population) draws) (Hom.comp kernel write))
  rw [← scale_bind, pure_bind, bindContext_apply, bindContext_apply]
  refine Eq.trans (bind_congr rfl fun other => ?_)
    ((bind_weight (Hom.constant population weightSpace (own point)) draws
      (Space.curry (Hom.comp kernel write) point)).symm.trans ?_)
  · show scale target (held (write (point, other)), kernel (write (point, other))) =
      scale target (own point, kernel (write (point, other)))
    rw [reads]
  · rw [weight_const, ← scale_bind]
    rfl

/-- The reference chain: draw a marked population at the value, refresh it,
and read the marked value. -/
@[expose] noncomputable def referenceChain (reference : Hom marked value)
    (conditional : Hom value (object marked)) (refresh : Hom marked (object marked)) :
    Hom value (object value) :=
  Hom.comp (extend (Hom.comp (unit value) reference)) (Hom.comp (extend refresh) conditional)

/-- A refresh that keeps the marking of every population keeps the marked law
of every population law. -/
theorem refresh_keeps {mark : Hom population (object marked)}
    {refresh : Hom marked (object marked)} (kept : Hom.comp (extend refresh) mark = mark)
    (draws : Law population) : bind (bind draws mark) refresh = bind draws mark := by
  rw [bind_assoc, kept]

/-- A kernel from marked populations that reads the marked law as the marked
value does, drawn after a conditional law of mass one, keeps the target. The
kernel need not factor through a refresh of the mark: it may redraw a lane and
read it at once. The target need not be normalized. -/
theorem ConditionalLaw.reading_invariant {mark : Hom population (object marked)}
    {reference : Hom marked value} {draws : Law population} {target : Law value}
    {conditional : Hom value (object marked)}
    (law : ConditionalLaw mark reference draws target conditional)
    (markov : ∀ point, Measure.IsProbability (conditional point).val)
    (read : Hom marked (object value))
    (same : bind (bind draws mark) read =
      bind (bind draws mark) (Hom.comp (unit value) reference)) :
    bind target (Hom.comp (extend read) conditional) = target := by
  rw [← bind_assoc, law.disintegrates, same]
  exact law.reads markov

/-- The reference chain keeps the target of a conditional law of mass one,
when the refresh keeps the marked law. The target need not be normalized. -/
theorem ConditionalLaw.chain_invariant {mark : Hom population (object marked)}
    {reference : Hom marked value} {draws : Law population} {target : Law value}
    {conditional : Hom value (object marked)}
    (law : ConditionalLaw mark reference draws target conditional)
    (markov : ∀ point, Measure.IsProbability (conditional point).val)
    (refresh : Hom marked (object marked))
    (kept : bind (bind draws mark) refresh = bind draws mark) :
    bind target (referenceChain reference conditional refresh) = target := by
  have invariant := law.reading_invariant markov
    (Hom.comp (extend (Hom.comp (unit value) reference)) refresh) (by rw [← bind_assoc, kept])
  refine (bind_congr rfl fun point => ?_).trans invariant
  exact bind_assoc (conditional point) refresh _

end

end Probability.QuasiBorel.SFinite
