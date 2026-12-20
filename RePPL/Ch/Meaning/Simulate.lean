module

public import Probability.QuasiBorel.SFinite.Closed
public import Probability.QuasiBorel.SFinite.Commutative
public import Probability.QuasiBorel.SFinite.Monad
public import Probability.QuasiBorel.SFinite.Scale
public import Probability.QuasiBorel.SFinite.Iteration.StateLoop
public import Probability.QuasiBorel.SFinite.Iteration.Transfer

@[expose] public section

set_option autoImplicit false

/-!
# Simulation through a realization

A translation that changes how a program is represented carries something its
source does not have: a record for a closure, a stack for a recursion, a store
for a memo table. A realization reads it back as the source's own material, by
a kernel from the target's state (`Square`'s `realize`). It is random in
general: a store is read back as the table it stands for, its entries overlaid
on a fresh draw of the rest.

A source computation reads the material. A target computation runs from a
state and leaves one. They simulate each other from a state (`Square`) when,
under every pair of continuations related from it, two runs are observed alike
(`Observation`): realize the state, run the source on the material and
continue at its value and the material (`sourceRun`); or run the target and
continue at its value and the state it leaves (`targetRun`). The observation is
equality, or an order on laws for least fixed points. The translation relates
values at a state: a source value read from the material, and a target value,
related at the state it is held at. States are ordered by what a run can leave
(`World`), and continuations are related from a state (`Related`) when, at
related values and every state above it, the target's continuation is observed
as the source's on the realized state. So a value related at a state the
continuation is never resumed below need not be related there. A store, which
a run only grows, gives the order its entries; a translation whose values are
related at every state takes the order that relates every two states
(`World.trivial`).

Defunctionalization, the stack-loop compiler and memo store passing each prove
this square. A record is a value realized deterministically, with no state. A
stack is a state whose realization is the continuation that runs its frames. A
store is a state realized at random. The structural cases need only the monad
laws, the commutativity of s-finite binds, and the quantification over
continuations, so they hold for any realization and any order and are proved
here once: a returned value (`Square.ret`), a sequence (`Square.bind`), whose
rest runs from the state its first part leaves, above the one it started from,
and a draw that reads no material (`Square.draw`). A weaker value relation keeps a square
(`Square.mono`). A computation that reads the material only through a view the
realization keeps (`Keeps`: the realized material has the state's view almost
surely) simulates itself run on the state's view (`Square.keep`). That is how a
translation keeps a subterm it leaves unchanged.

Three squares carry a translation through control. A case split simulates a
case split on a related value (`Square.sumCases`): values of a sum are related
by side (`sumRelation`), and the branches taken simulate each other. A fold
simulates a fold over related rows (`Square.foldM`), the rows read from the
material on the source side, by induction on the rows. A source loop that reads
the material as its parameter simulates a target loop over its own state and
the state, at equality (`Square.stateFix`): their readings agree at every
unfolding, so at the least fixed points (`least_equalize_step`), with the
outcomes of a step related by side.

When the value relation reads each target value back as a source value
(`Realizes`), related continuations are the canonical ones. The target's
continuation realizes the state it leaves and continues as the source would
(`canonical`), so at equality, and for a target that leaves only states above
the one it starts from, the square is its canonical form
(`Square.iff_canonical`).
That form is memo's `Agrees` and Defun's `Records.Square`. At states realized by
probability laws, and a value relation that reads the target's value as the
source's, the square equates the source's law with the law of the target's
value (`Square.law`). That gives a translation's `LawRefines` at its boundary.

A translation's own square over phrases reads this one at each environment.
The translation chooses how its target context holds the state and how a target
environment and the material place a source environment.
-/

namespace RePPL.Ch.Meaning.Simulate

open Probability Probability.QuasiBorel

/-- The relation a square observes its two runs by: equality, or an order on
laws. -/
structure Observation where
  /-- Two laws on one space observed alike. -/
  holds : {space : Space.{0, 0} SFinite.realSource} → SFinite.Law space → SFinite.Law space → Prop
  /-- A law is observed as itself. -/
  refl : ∀ {space : Space.{0, 0} SFinite.realSource} (law : SFinite.Law space), holds law law
  /-- Observation composes. -/
  trans : ∀ {space : Space.{0, 0} SFinite.realSource} {first second third : SFinite.Law space},
    holds first second → holds second third → holds first third
  /-- A bind of one law by pointwise related kernels gives related laws. -/
  bind : ∀ {domain codomain : Space.{0, 0} SFinite.realSource} (law : SFinite.Law domain)
    {first second : Hom domain (SFinite.object codomain)},
    (∀ point, holds (first point) (second point)) →
      holds (SFinite.bind law first) (SFinite.bind law second)

/-- Equality of laws. -/
def Observation.equal : Observation where
  holds := fun first second => first = second
  refl := fun _ => rfl
  trans := Eq.trans
  bind := by
    intro _ _ _ _ _ each
    exact SFinite.bind_congr rfl each

/-- An order on states: a run from a state leaves one above it. -/
structure World (State : Space.{0, 0} SFinite.realSource) where
  /-- That a run from the first state can leave the second. -/
  le : State.Carrier → State.Carrier → Prop
  /-- A run can leave the state it starts from. -/
  refl : ∀ state, le state state
  /-- A run after a run leaves a state above both. -/
  trans : ∀ {first second third : State.Carrier}, le first second → le second third → le first third

/-- The order that relates every two states. -/
def World.trivial (State : Space.{0, 0} SFinite.realSource) : World State where
  le := fun _ _ => True
  refl := fun _ => True.intro
  trans := fun _ _ => True.intro

variable {State Material Value Value' Result : Space.{0, 0} SFinite.realSource}

/-- The source run from a state: realize the state as material, run the source
there, and continue at its value beside the material. -/
noncomputable def sourceRun (realize : Hom State (SFinite.object Material))
    (source : Hom Material (SFinite.object Value))
    (continuation : Hom (Space.product Value Material) (SFinite.object Result))
    (state : State.Carrier) : SFinite.Law Result :=
  SFinite.bind (realize state)
    (SFinite.bindContext source (Hom.comp continuation (Space.swap Material Value)))

/-- The target run from a state: run the target, and continue at its value
beside the state it leaves. -/
noncomputable def targetRun (target : Hom State (SFinite.object (Space.product Value' State)))
    (continuation : Hom (Space.product Value' State) (SFinite.object Result))
    (state : State.Carrier) : SFinite.Law Result :=
  SFinite.bind (target state) continuation

/-- Continuations related from a state under a value relation: at values
related at a state above it, the target's continuation there is observed as the
source's run on the realized state. -/
def Related (observation : Observation) (realize : Hom State (SFinite.object Material))
    (world : World State) (values : Hom Material Value → Value'.Carrier → State.Carrier → Prop)
    (start : State.Carrier)
    (continuation : Hom (Space.product Value Material) (SFinite.object Result))
    (continuation' : Hom (Space.product Value' State) (SFinite.object Result)) : Prop :=
  ∀ (value : Hom Material Value) (value' : Value'.Carrier) (state : State.Carrier),
    world.le start state → values value value' state →
      observation.holds
        (SFinite.bind (realize state)
          (Hom.comp continuation (Space.pair value (Hom.identity Material))))
        (continuation' (value', state))

/-- A source computation on the material and a target computation simulate
each other from a state: under continuations related from it, their runs from
it are observed alike. -/
def Square (observation : Observation) (realize : Hom State (SFinite.object Material))
    (world : World State) (values : Hom Material Value → Value'.Carrier → State.Carrier → Prop)
    (source : Hom Material (SFinite.object Value))
    (target : Hom State (SFinite.object (Space.product Value' State))) (start : State.Carrier) :
    Prop :=
  ∀ {Observed : Space.{0, 0} SFinite.realSource}
    (continuation : Hom (Space.product Value Material) (SFinite.object Observed))
    (continuation' : Hom (Space.product Value' State) (SFinite.object Observed)),
    Related observation realize world values start continuation continuation' →
      observation.holds (sourceRun realize source continuation start)
        (targetRun target continuation' start)

variable {observation : Observation} {realize : Hom State (SFinite.object Material)}
  {world : World State}

/-- Continuations related from a state are related from every state above it. -/
theorem Related.later {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    {start later : State.Carrier}
    {continuation : Hom (Space.product Value Material) (SFinite.object Result)}
    {continuation' : Hom (Space.product Value' State) (SFinite.object Result)}
    (related : Related observation realize world values start continuation continuation')
    (above : world.le start later) :
    Related observation realize world values later continuation continuation' :=
  fun value value' state higher relates => related value value' state (world.trans above higher) relates

/-- A square holds under any value relation that relates more. -/
theorem Square.mono {values wider : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    (widens : ∀ value value' state, values value value' state → wider value value' state)
    {source : Hom Material (SFinite.object Value)}
    {target : Hom State (SFinite.object (Space.product Value' State))} {start : State.Carrier}
    (square : Square observation realize world values source target start) :
    Square observation realize world wider source target start :=
  fun continuation continuation' related =>
    square continuation continuation' fun value value' state above relates =>
      related value value' state above (widens value value' state relates)

/-- A returned value simulates a returned value it is related to, with the
state left as it was. -/
theorem Square.ret {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    {value : Hom Material Value} {value' : Value'.Carrier} {state : State.Carrier}
    (relates : values value value' state) :
    Square observation realize world values (Hom.comp (SFinite.unit Value) value)
      (Hom.comp (SFinite.unit (Space.product Value' State)) (Space.pairLeft Value' State value'))
      state := by
  intro _ continuation continuation' related
  have source : sourceRun realize (Hom.comp (SFinite.unit Value) value) continuation state =
      SFinite.bind (realize state)
        (Hom.comp continuation (Space.pair value (Hom.identity Material))) := by
    unfold sourceRun
    exact SFinite.bind_congr rfl fun material =>
      (SFinite.bindContext_apply _ _ material).trans (SFinite.pure_bind _ _)
  have target : targetRun (Hom.comp (SFinite.unit (Space.product Value' State))
      (Space.pairLeft Value' State value')) continuation' state = continuation' (value', state) :=
    SFinite.pure_bind _ _
  rw [source, target]
  exact related value value' state (world.refl state) relates

/-- A sequence simulates a sequence: the first steps simulate each other, and
the rests do from each state above the start, at each pair of values related
there. -/
theorem Square.bind {Bound Bound' : Space.{0, 0} SFinite.realSource}
    {bound : Hom Material Bound → Bound'.Carrier → State.Carrier → Prop}
    {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    {first : Hom Material (SFinite.object Bound)}
    {first' : Hom State (SFinite.object (Space.product Bound' State))}
    {rest : Hom (Space.product Material Bound) (SFinite.object Value)}
    {rest' : Hom (Space.product Bound' State) (SFinite.object (Space.product Value' State))}
    {start : State.Carrier}
    (firstSquare : Square observation realize world bound first first' start)
    (restSquare : ∀ value value' later, world.le start later → bound value value' later →
      Square observation realize world values
        (Hom.comp rest (Space.pair (Hom.identity Material) value))
        (Hom.comp rest' (Space.pairLeft Bound' State value')) later) :
    Square observation realize world values (SFinite.bindContext first rest)
      (Hom.comp (SFinite.extend rest') first') start := by
  intro Observed continuation continuation' related
  let after : Hom (Space.product Bound Material) (SFinite.object Observed) :=
    SFinite.bindContext (Hom.comp rest (Space.swap Bound Material))
      (Hom.comp continuation
        (Space.pair (Space.second (Space.product Bound Material) Value)
          (Hom.comp (Space.second Bound Material) (Space.first (Space.product Bound Material) Value))))
  let after' : Hom (Space.product Bound' State) (SFinite.object Observed) :=
    Hom.comp (SFinite.extend continuation') rest'
  have afterRelated : Related observation realize world bound start after after' := by
    intro value value' later above relates
    have run := restSquare value value' later above relates continuation continuation'
      (related.later above)
    have source : SFinite.bind (realize later)
          (Hom.comp after (Space.pair value (Hom.identity Material))) =
        sourceRun realize (Hom.comp rest (Space.pair (Hom.identity Material) value))
          continuation later := by
      unfold sourceRun
      refine SFinite.bind_congr rfl fun material => ?_
      show SFinite.bindContext (Hom.comp rest (Space.swap Bound Material))
          (Hom.comp continuation
            (Space.pair (Space.second (Space.product Bound Material) Value)
              (Hom.comp (Space.second Bound Material)
                (Space.first (Space.product Bound Material) Value))))
          (value material, material) = _
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
      rfl
    rw [source]
    exact run
  have source : sourceRun realize (SFinite.bindContext first rest) continuation start =
      sourceRun realize first after start := by
    unfold sourceRun
    refine SFinite.bind_congr rfl fun material => ?_
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bindContext_apply,
      SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun value => ?_
    show _ = SFinite.bindContext (Hom.comp rest (Space.swap Bound Material))
      (Hom.comp continuation
        (Space.pair (Space.second (Space.product Bound Material) Value)
          (Hom.comp (Space.second Bound Material) (Space.first (Space.product Bound Material) Value))))
      (value, material)
    rw [SFinite.bindContext_apply]
    rfl
  have target : targetRun (Hom.comp (SFinite.extend rest') first') continuation' start =
      targetRun first' after' start := by
    show SFinite.bind (SFinite.bind (first' start) rest') continuation' =
      SFinite.bind (first' start) (Hom.comp (SFinite.extend continuation') rest')
    exact SFinite.bind_assoc _ _ _
  rw [source, target]
  exact firstSquare after after' afterRelated

/-- A draw that reads no material simulates the same draw, with the state left
as it was, when equal values are related. -/
theorem Square.draw {values : Hom Material Value → Value.Carrier → State.Carrier → Prop}
    {state : State.Carrier} (constant : ∀ value, values (Hom.constant Material Value value) value state)
    (law : SFinite.Law Value) :
    Square observation realize world values (Hom.constant Material (SFinite.object Value) law)
      (SFinite.bindContext (Hom.constant State (SFinite.object Value) law)
        (Hom.comp (SFinite.unit (Space.product Value State)) (Space.swap State Value))) state := by
  intro _ continuation continuation' related
  have source : sourceRun realize (Hom.constant Material (SFinite.object Value) law) continuation
        state =
      SFinite.bind law (SFinite.bindContext (Hom.constant Value _ (realize state))
        (Hom.comp (Hom.comp continuation (Space.swap Material Value)) (Space.swap Value Material))) :=
    SFinite.bind_comm (realize state) law (Hom.comp continuation (Space.swap Material Value))
  have target : targetRun (SFinite.bindContext (Hom.constant State (SFinite.object Value) law)
        (Hom.comp (SFinite.unit (Space.product Value State)) (Space.swap State Value)))
        continuation' state =
      SFinite.bind law (Hom.comp continuation'
        (Space.pair (Hom.identity Value) (Hom.constant Value State state))) := by
    unfold targetRun
    rw [SFinite.bindContext_apply, SFinite.bind_assoc]
    exact SFinite.bind_congr rfl fun value => SFinite.pure_bind _ _
  rw [source, target]
  refine observation.bind law fun value => ?_
  have reads : SFinite.bindContext (Hom.constant Value (SFinite.object Material) (realize state))
        (Hom.comp (Hom.comp continuation (Space.swap Material Value)) (Space.swap Value Material))
        value =
      SFinite.bind (realize state) (Hom.comp continuation
        (Space.pair (Hom.constant Material Value value) (Hom.identity Material))) :=
    (SFinite.bindContext_apply _ _ value).trans (SFinite.bind_congr rfl fun _ => rfl)
  rw [reads]
  exact related (Hom.constant Material Value value) value state (world.refl state) (constant value)

/-- A realization keeps a view of the material when, from every state, the
realized material has the state's view almost surely. -/
def Keeps {View : Space.{0, 0} SFinite.realSource} (realize : Hom State (SFinite.object Material))
    (view : Hom Material View) (view' : Hom State View) : Prop :=
  ∀ state, SFinite.Concentrated (realize state) fun material => view material = view' state

/-- A computation that reads the material only through a view the realization
keeps simulates the same computation on the state's view, with the state left
as it was, when equal values are related. -/
theorem Square.keep {View : Space.{0, 0} SFinite.realSource}
    {values : Hom Material Value → Value.Carrier → State.Carrier → Prop} {state : State.Carrier}
    (constant : ∀ value, values (Hom.constant Material Value value) value state)
    {view : Hom Material View} {view' : Hom State View} (keeps : Keeps realize view view')
    (kept : Hom View (SFinite.object Value)) :
    Square observation realize world values (Hom.comp kept view)
      (SFinite.bindContext (Hom.comp kept view')
        (Hom.comp (SFinite.unit (Space.product Value State)) (Space.swap State Value))) state := by
  intro _ continuation continuation' related
  have source : sourceRun realize (Hom.comp kept view) continuation state =
      sourceRun realize (Hom.constant Material (SFinite.object Value) (kept (view' state)))
        continuation state := by
    unfold sourceRun
    refine keeps state _ _ fun material here => ?_
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
    exact SFinite.bind_congr (congrArg kept here) fun _ => rfl
  have target : targetRun (SFinite.bindContext (Hom.comp kept view')
        (Hom.comp (SFinite.unit (Space.product Value State)) (Space.swap State Value)))
        continuation' state =
      targetRun (SFinite.bindContext (Hom.constant State (SFinite.object Value) (kept (view' state)))
        (Hom.comp (SFinite.unit (Space.product Value State)) (Space.swap State Value)))
        continuation' state := by
    unfold targetRun
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
    rfl
  rw [source, target]
  exact Square.draw constant (kept (view' state)) continuation continuation' related

/-- The value relation that reads each target value back as a source value,
beside the material, at every state. -/
def Realizes (realizeValue : Hom (Space.product Value' Material) Value) :
    Hom Material Value → Value'.Carrier → State.Carrier → Prop :=
  fun value value' _ => value = Hom.comp realizeValue (Space.pairLeft Value' Material value')

/-- The canonical target continuation: realize the state the target leaves, and
continue at the realized value as the source would. -/
noncomputable def canonical (realize : Hom State (SFinite.object Material))
    (realizeValue : Hom (Space.product Value' Material) Value)
    (continuation : Hom (Space.product Value Material) (SFinite.object Result)) :
    Hom (Space.product Value' State) (SFinite.object Result) :=
  SFinite.bindContext (Hom.comp realize (Space.second Value' State))
    (Hom.comp continuation
      (Space.pair
        (Hom.comp realizeValue
          (Space.pair
            (Hom.comp (Space.first Value' State) (Space.first (Space.product Value' State) Material))
            (Space.second (Space.product Value' State) Material)))
        (Space.second (Space.product Value' State) Material)))

theorem Square.canonical_run {realizeValue : Hom (Space.product Value' Material) Value}
    {source : Hom Material (SFinite.object Value)}
    {target : Hom State (SFinite.object (Space.product Value' State))} {start : State.Carrier}
    (square : Square Observation.equal realize world (Realizes realizeValue) source target start) :
    ∀ {Observed : Space.{0, 0} SFinite.realSource}
      (continuation : Hom (Space.product Value Material) (SFinite.object Observed)),
      sourceRun realize source continuation start =
        targetRun target (canonical realize realizeValue continuation) start := by
  intro _ continuation
  refine square continuation (canonical realize realizeValue continuation) ?_
  intro value value' later _ relates
  subst relates
  rw [show canonical realize realizeValue continuation (value', later) =
      SFinite.bind (realize later) (Hom.comp continuation
        (Space.pair (Hom.comp realizeValue (Space.pairLeft Value' Material value'))
          (Hom.identity Material))) from SFinite.bindContext_apply _ _ _]
  rfl

/-- Under a value relation that realizes target values, and at equality, a
square from a state is its canonical form there, when the target leaves only
states above it: the source run is equal to the target run continued
canonically. -/
theorem Square.iff_canonical {realizeValue : Hom (Space.product Value' Material) Value}
    {source : Hom Material (SFinite.object Value)}
    {target : Hom State (SFinite.object (Space.product Value' State))} {start : State.Carrier}
    (reaches : SFinite.Concentrated (target start) fun point => world.le start point.2) :
    Square Observation.equal realize world (Realizes realizeValue) source target start ↔
      ∀ {Observed : Space.{0, 0} SFinite.realSource}
        (continuation : Hom (Space.product Value Material) (SFinite.object Observed)),
        sourceRun realize source continuation start =
          targetRun target (canonical realize realizeValue continuation) start := by
  constructor
  · intro square _ continuation
    exact Square.canonical_run square continuation
  · intro canonicalRun _ continuation continuation' related
    refine (canonicalRun continuation).trans ?_
    refine reaches _ _ fun point above => ?_
    rw [show canonical realize realizeValue continuation point =
        SFinite.bind (realize point.2) (Hom.comp continuation
          (Space.pair (Hom.comp realizeValue (Space.pairLeft Value' Material point.1))
            (Hom.identity Material))) from SFinite.bindContext_apply _ _ _]
    exact related _ point.1 point.2 above rfl

/-- At states realized by probability laws, a square that reads the target's
value as the source's equates the source's law, drawn on the realized material,
with the law of the target's value. -/
theorem Square.law
    (normalized : ∀ state, Measure.Measure.IsProbability (realize state).val)
    {source : Hom Material (SFinite.object Value)}
    {target : Hom State (SFinite.object (Space.product Value State))}
    {state : State.Carrier}
    (square : Square Observation.equal realize world (Realizes (Space.first Value Material)) source
      target state) :
    SFinite.bind (realize state) source =
      SFinite.bind (target state) (Hom.comp (SFinite.unit Value) (Space.first Value State)) := by
  have run : sourceRun realize source
        (Hom.comp (SFinite.unit Value) (Space.first Value Material)) state =
      targetRun target (Hom.comp (SFinite.unit Value) (Space.first Value State)) state :=
    square _ _ ?_
  · refine Eq.trans ?_ run
    unfold sourceRun
    refine SFinite.bind_congr rfl fun material => ?_
    rw [SFinite.bindContext_apply]
    exact (SFinite.bind_unit _).symm
  · intro value value' later _ relates
    subst relates
    show SFinite.bind (realize later) _ = SFinite.pure Value value'
    rw [← SFinite.bind_probability_const (realize later) (normalized later)
      (SFinite.pure Value value')]
    exact SFinite.bind_congr rfl fun _ => rfl

/-- Values of a sum related by side at a state: a source value that is a left
injection of a value related there to the target's left value, or likewise on
the right. -/
def sumRelation {Left Right Left' Right' : Space.{0, 0} SFinite.realSource}
    (left : Hom Material Left → Left'.Carrier → State.Carrier → Prop)
    (right : Hom Material Right → Right'.Carrier → State.Carrier → Prop) :
    Hom Material (Space.sum Left Right) → (Space.sum Left' Right').Carrier → State.Carrier → Prop :=
  fun value value' state =>
    (∃ leftValue leftValue', value' = Sum.inl leftValue' ∧
      value = Hom.comp (Space.inl Left Right) leftValue ∧ left leftValue leftValue' state) ∨
    (∃ rightValue rightValue', value' = Sum.inr rightValue' ∧
      value = Hom.comp (Space.inr Left Right) rightValue ∧ right rightValue rightValue' state)

/-- A case split simulates a case split on a related value: the branches taken
simulate each other at the injected values. -/
theorem Square.sumCases {Left Right Left' Right' : Space.{0, 0} SFinite.realSource}
    {left : Hom Material Left → Left'.Carrier → State.Carrier → Prop}
    {right : Hom Material Right → Right'.Carrier → State.Carrier → Prop}
    {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    {scrutinee : Hom Material (Space.sum Left Right)} {scrutinee' : (Space.sum Left' Right').Carrier}
    {start : State.Carrier} (splits : sumRelation left right scrutinee scrutinee' start)
    {first : Hom (Space.product Left Material) (SFinite.object Value)}
    {second : Hom (Space.product Right Material) (SFinite.object Value)}
    {first' : Hom (Space.product Left' State) (SFinite.object (Space.product Value' State))}
    {second' : Hom (Space.product Right' State) (SFinite.object (Space.product Value' State))}
    (firstSquare : ∀ value value', left value value' start →
      Square observation realize world values
        (Hom.comp first (Space.pair value (Hom.identity Material)))
        (Hom.comp first' (Space.pairLeft Left' State value')) start)
    (secondSquare : ∀ value value', right value value' start →
      Square observation realize world values
        (Hom.comp second (Space.pair value (Hom.identity Material)))
        (Hom.comp second' (Space.pairLeft Right' State value')) start) :
    Square observation realize world values
      (Hom.comp (Space.uncurry (Space.copair (Space.curry first) (Space.curry second)))
        (Space.pair scrutinee (Hom.identity Material)))
      (Hom.comp (Space.uncurry (Space.copair (Space.curry first') (Space.curry second')))
        (Space.pairLeft (Space.sum Left' Right') State scrutinee')) start := by
  rcases splits with ⟨value, value', same', same, relates⟩ | ⟨value, value', same', same, relates⟩
  · subst same' same
    exact firstSquare value value' relates
  · subst same' same
    exact secondSquare value value' relates

section Fold

variable {Row Row' Accumulated Accumulated' : Space.{0, 0} SFinite.realSource}

/-- Two lists related one by one. -/
inductive RowsRelated {α β : Type} (relation : α → β → Prop) : List α → List β → Prop
  | nil : RowsRelated relation [] []
  | cons {row : α} {row' : β} {rows : List α} {rows' : List β} :
      relation row row' → RowsRelated relation rows rows' →
        RowsRelated relation (row :: rows) (row' :: rows')

/-- A fold over rows read from the material: each step reads its row and the
accumulated value, beside the material. -/
noncomputable def foldSource
    (step : Hom (Space.product Material (Space.product Row Accumulated)) (SFinite.object Accumulated)) :
    List (Hom Material Row) →
      Hom (Space.product Material Accumulated) (SFinite.object Accumulated)
  | [] => Hom.comp (SFinite.unit Accumulated) (Space.second Material Accumulated)
  | row :: rows =>
      SFinite.bindContext
        (Hom.comp step
          (Space.pair (Space.first Material Accumulated)
            (Space.pair (Hom.comp row (Space.first Material Accumulated))
              (Space.second Material Accumulated))))
        (Hom.comp (foldSource step rows)
          (Space.pair
            (Hom.comp (Space.first Material Accumulated)
              (Space.first (Space.product Material Accumulated) Accumulated))
            (Space.second (Space.product Material Accumulated) Accumulated)))

/-- A fold over rows from a state: each step runs at its row from the
accumulated value and the state, and leaves both. -/
noncomputable def foldTarget
    (step' : Row'.Carrier →
      Hom (Space.product Accumulated' State) (SFinite.object (Space.product Accumulated' State))) :
    List Row'.Carrier →
      Hom (Space.product Accumulated' State) (SFinite.object (Space.product Accumulated' State))
  | [] => SFinite.unit _
  | row' :: rows' => Hom.comp (SFinite.extend (foldTarget step' rows')) (step' row')

/-- A fold simulates a fold over related rows from related starting values,
from every state above a start, when each step does from every state above it,
at related rows and at values related there. -/
theorem Square.foldM {rowRelation : Hom Material Row → Row'.Carrier → Prop}
    {accumulated : Hom Material Accumulated → Accumulated'.Carrier → State.Carrier → Prop}
    {step : Hom (Space.product Material (Space.product Row Accumulated)) (SFinite.object Accumulated)}
    {step' : Row'.Carrier →
      Hom (Space.product Accumulated' State) (SFinite.object (Space.product Accumulated' State))}
    {start : State.Carrier}
    (stepSquare : ∀ row row' value value' state, world.le start state → rowRelation row row' →
      accumulated value value' state →
        Square observation realize world accumulated
          (Hom.comp step (Space.pair (Hom.identity Material) (Space.pair row value)))
          (Hom.comp (step' row') (Space.pairLeft Accumulated' State value')) state)
    {rows : List (Hom Material Row)} {rows' : List Row'.Carrier}
    (related : RowsRelated rowRelation rows rows') :
    ∀ {initial : Hom Material Accumulated} {initial' : Accumulated'.Carrier} state,
      world.le start state → accumulated initial initial' state →
        Square observation realize world accumulated
          (Hom.comp (foldSource step rows) (Space.pair (Hom.identity Material) initial))
          (Hom.comp (foldTarget step' rows') (Space.pairLeft Accumulated' State initial')) state := by
  induction related with
  | nil =>
      intro initial initial' state _ relates
      have source : Hom.comp (foldSource step []) (Space.pair (Hom.identity Material) initial) =
          Hom.comp (SFinite.unit Accumulated) initial := by
        rw [foldSource]
        exact Hom.ext fun _ => rfl
      have target : Hom.comp (foldTarget step' []) (Space.pairLeft Accumulated' State initial') =
          Hom.comp (SFinite.unit _) (Space.pairLeft Accumulated' State initial') := by
        rw [foldTarget]
      rw [source, target]
      intro _ continuation continuation' relatedNext
      exact Square.ret relates continuation continuation' relatedNext
  | @cons row row' rows rows' relatesRow _ rest =>
      intro initial initial' state above relates
      have source : Hom.comp (foldSource step (row :: rows)) (Space.pair (Hom.identity Material) initial) =
          SFinite.bindContext
            (Hom.comp step (Space.pair (Hom.identity Material) (Space.pair row initial)))
            (foldSource step rows) := by
        refine Hom.ext fun material => ?_
        rw [Hom.comp_apply, foldSource, SFinite.bindContext_apply, SFinite.bindContext_apply]
        exact SFinite.bind_congr rfl fun _ => rfl
      have target : Hom.comp (foldTarget step' (row' :: rows')) (Space.pairLeft Accumulated' State initial') =
          Hom.comp (SFinite.extend (foldTarget step' rows'))
            (Hom.comp (step' row') (Space.pairLeft Accumulated' State initial')) := by
        rw [foldTarget]
        exact Hom.ext fun _ => rfl
      rw [source, target]
      intro _ continuation continuation' relatedNext
      exact Square.bind (stepSquare row row' initial initial' state above relatesRow relates)
        (fun value value' later higher relatesValue =>
          rest later (world.trans above higher) relatesValue) continuation continuation' relatedNext

end Fold

section Loop

variable {Loop Loop' Answer Answer' : Space.{0, 0} SFinite.realSource}

/-- A target outcome beside the state, distributed: a continuing state or an
answer, each beside the state. -/
noncomputable def distribute :
    Hom (Space.product (Space.sum Loop' Answer') State)
      (Space.sum (Space.product Loop' State) (Space.product Answer' State)) :=
  Space.uncurry (Space.copair (Space.curry (Space.inl _ _)) (Space.curry (Space.inr _ _)))

/-- A target step as a state-loop step over the loop's state and the state. -/
noncomputable def loopStep
    (step' : Hom (Space.product Loop' State)
      (SFinite.object (Space.product (Space.sum Loop' Answer') State))) :
    SFinite.FamilyHom (Space.product Loop' State)
      (Space.sum (Space.product Loop' State) (Space.product Answer' State)) :=
  Hom.comp (SFinite.extend (Hom.comp (SFinite.unit _) distribute)) step'

/-- After a source step: a continuing state runs the family beside the
material, then the continuation; an answer goes to the continuation. -/
noncomputable def resumeSource {Observed : Space.{0, 0} SFinite.realSource}
    (family : SFinite.FamilyHom (Space.product Loop Material) Answer)
    (after : Hom (Space.product Answer Material) (SFinite.object Observed)) :
    Hom (Space.product (Space.sum Loop Answer) Material) (SFinite.object Observed) :=
  Space.uncurry (Space.copair
    (Space.curry (SFinite.bindContext family
      (Hom.comp after (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))))
    (Space.curry after))

theorem resumeSource_inl {Observed : Space.{0, 0} SFinite.realSource}
    (family : SFinite.FamilyHom (Space.product Loop Material) Answer)
    (after : Hom (Space.product Answer Material) (SFinite.object Observed))
    (moved : Loop.Carrier) (material : Material.Carrier) :
    resumeSource family after (Sum.inl moved, material) =
      SFinite.bind (family (moved, material))
        (Space.curry (Hom.comp after (Space.swap Material Answer)) material) :=
  (SFinite.bindContext_apply family
      (Hom.comp after (Space.pair (Space.second (Space.product Loop Material) Answer)
        (Hom.comp (Space.second Loop Material) (Space.first (Space.product Loop Material) Answer))))
      (moved, material)).trans (SFinite.bind_congr rfl fun _ => rfl)

theorem resumeSource_inr {Observed : Space.{0, 0} SFinite.realSource}
    (family : SFinite.FamilyHom (Space.product Loop Material) Answer)
    (after : Hom (Space.product Answer Material) (SFinite.object Observed))
    (done : Answer.Carrier) (material : Material.Carrier) :
    resumeSource family after (Sum.inr done, material) = after (done, material) :=
  rfl

/-- After a target step: a continuing state runs the family from it and the
state it left, then the continuation; an answer goes to the continuation. -/
noncomputable def resumeTarget {Observed : Space.{0, 0} SFinite.realSource}
    (family : SFinite.FamilyHom (Space.product Loop' State) (Space.product Answer' State))
    (after : Hom (Space.product Answer' State) (SFinite.object Observed)) :
    Hom (Space.product (Space.sum Loop' Answer') State) (SFinite.object Observed) :=
  Space.uncurry (Space.copair (Space.curry (Hom.comp (SFinite.extend after) family)) (Space.curry after))

theorem resumeTarget_inl {Observed : Space.{0, 0} SFinite.realSource}
    (family : SFinite.FamilyHom (Space.product Loop' State) (Space.product Answer' State))
    (after : Hom (Space.product Answer' State) (SFinite.object Observed))
    (moved : Loop'.Carrier) (state : State.Carrier) :
    resumeTarget family after (Sum.inl moved, state) = SFinite.bind (family (moved, state)) after :=
  rfl

theorem resumeTarget_inr {Observed : Space.{0, 0} SFinite.realSource}
    (family : SFinite.FamilyHom (Space.product Loop' State) (Space.product Answer' State))
    (after : Hom (Space.product Answer' State) (SFinite.object Observed))
    (done : Answer'.Carrier) (state : State.Carrier) :
    resumeTarget family after (Sum.inr done, state) = after (done, state) :=
  rfl

/-- One step of a target loop, read at a state: run the step, then resume. -/
theorem loopStep_operator {Observed : Space.{0, 0} SFinite.realSource}
    (step' : Hom (Space.product Loop' State)
      (SFinite.object (Space.product (Space.sum Loop' Answer') State)))
    (family : SFinite.FamilyHom (Space.product Loop' State) (Space.product Answer' State))
    (after : Hom (Space.product Answer' State) (SFinite.object Observed))
    (point : (Space.product Loop' State).Carrier) :
    SFinite.bind ((SFinite.stateLoop (loopStep step')).operator family point) after =
      SFinite.bind (step' point) (resumeTarget family after) := by
  rw [SFinite.stateLoop_operator, Hom.comp_apply]
  show SFinite.bind (SFinite.bind (SFinite.bind (step' point) (Hom.comp (SFinite.unit _) distribute))
    (Space.copair family (SFinite.unit _))) after = _
  rw [SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun outcome => ?_
  obtain ⟨outcome, later⟩ := outcome
  cases outcome with
  | inl moved =>
      rw [resumeTarget_inl]
      exact SFinite.pure_bind (domain := Space.sum (Space.product Loop' State) (Space.product Answer' State))
        (Sum.inl (moved, later)) _
  | inr done =>
      rw [resumeTarget_inr]
      exact (SFinite.pure_bind (domain := Space.sum (Space.product Loop' State) (Space.product Answer' State))
        (Sum.inr (done, later)) _).trans (SFinite.pure_bind (domain := Space.product Answer' State) _ _)

/-- One step of a source loop that carries the material, read at a material:
run the step, then resume. -/
theorem carried_resume {Observed : Space.{0, 0} SFinite.realSource}
    (step : Hom (Space.product Loop Material) (SFinite.object (Space.sum Loop Answer)))
    (family : SFinite.FamilyHom (Space.product Loop Material) Answer)
    (after : Hom (Space.product Answer Material) (SFinite.object Observed))
    (current : Loop.Carrier) (material : Material.Carrier) :
    SFinite.bind ((SFinite.stateLoop (SFinite.carried step)).operator family (current, material))
        (Space.curry (Hom.comp after (Space.swap Material Answer)) material) =
      SFinite.bind (step (current, material))
        (Space.curry (Hom.comp (resumeSource family after) (Space.swap Material _)) material) := by
  rw [SFinite.carried_operator, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun outcome => ?_
  cases outcome with
  | inl moved => exact (resumeSource_inl family after moved material).symm
  | inr done =>
      exact (SFinite.pure_bind (domain := Answer) done _).trans (resumeSource_inr family after done material).symm

/-- A source loop reading the material as its parameter simulates a target loop
over its state and the state, at equality, from related starting states, when
each step does from every state above the start, at loop states related there,
with outcomes related by side. The two loops
agree at every unfolding, read through the realization, so at their least
fixed points (`least_equalize_step`). -/
theorem Square.stateFix {states : Hom Material Loop → Loop'.Carrier → State.Carrier → Prop}
    {values : Hom Material Answer → Answer'.Carrier → State.Carrier → Prop}
    {step : Hom (Space.product Loop Material) (SFinite.object (Space.sum Loop Answer))}
    {step' : Hom (Space.product Loop' State)
      (SFinite.object (Space.product (Space.sum Loop' Answer') State))}
    {start : State.Carrier}
    (stepSquare : ∀ state state' at_, world.le start at_ → states state state' at_ →
      Square Observation.equal realize world (sumRelation states values)
        (Hom.comp step (Space.pair state (Hom.identity Material)))
        (Hom.comp step' (Space.pairLeft Loop' State state')) at_)
    {initial : Hom Material Loop} {initial' : Loop'.Carrier} (relates : states initial initial' start) :
    Square Observation.equal realize world values
      (Hom.comp (SFinite.least (SFinite.stateLoop (SFinite.carried step)))
        (Space.pair initial (Hom.identity Material)))
      (Hom.comp (SFinite.least (SFinite.stateLoop (loopStep step')))
        (Space.pairLeft Loop' State initial')) start := by
  intro Observed continuation continuation' related
  let Point := { point : Hom Material Loop × Loop'.Carrier × State.Carrier ×
      Hom (Space.product Answer Material) (SFinite.object Observed) ×
      Hom (Space.product Answer' State) (SFinite.object Observed) //
    states point.1 point.2.1 point.2.2.1 ∧ world.le start point.2.2.1 ∧
      Related Observation.equal realize world values point.2.2.1 point.2.2.2.1 point.2.2.2.2 }
  have equal := SFinite.least_equalize_step
    (SFinite.stateLoop (SFinite.carried step)) (SFinite.stateLoop (loopStep step'))
    (fun family (point : Point) => sourceRun realize
      (Hom.comp family (Space.pair point.1.1 (Hom.identity Material))) point.1.2.2.2.1 point.1.2.2.1)
    (fun family (point : Point) => targetRun (Hom.comp family (Space.pairLeft Loop' State point.1.2.1))
      point.1.2.2.2.2 point.1.2.2.1)
    ?zero ?step ?leftContinuous ?rightContinuous
  · exact congrFun equal
      ⟨(initial, initial', start, continuation, continuation'), relates, world.refl start, related⟩
  case zero =>
    funext point
    show SFinite.bind _ _ = SFinite.bind (SFinite.zero _) _
    rw [SFinite.zero_bind]
    refine (SFinite.bind_congr (right := Hom.constant _ _ (SFinite.zero Observed)) rfl
      fun material => ?_).trans (SFinite.bind_zero _)
    rw [SFinite.bindContext_apply]
    exact SFinite.zero_bind _
  case step =>
    intro n agrees
    funext point
    obtain ⟨⟨current, current', at_, after, after'⟩, relatesState, above, relatesAfter⟩ := point
    have nextRelated : Related Observation.equal realize world (sumRelation states values) at_
        (resumeSource (SFinite.unroll (SFinite.stateLoop (SFinite.carried step)) n) after)
        (resumeTarget (SFinite.unroll (SFinite.stateLoop (loopStep step')) n) after') := by
      intro outcome outcome' later higher relatesOutcome
      rcases relatesOutcome with ⟨moved, moved', same', same, relatesMoved⟩ |
        ⟨done, done', same', same, relatesDone⟩
      · subst same' same
        refine Eq.trans ?_ ((congrFun agrees
          ⟨(moved, moved', later, after, after'), relatesMoved, world.trans above higher,
            relatesAfter.later higher⟩).trans
            (resumeTarget_inl _ after' moved' later).symm)
        refine SFinite.bind_congr rfl fun material => ?_
        rw [Hom.comp_apply, SFinite.bindContext_apply]
        exact resumeSource_inl _ after (moved material) material
      · subst same' same
        refine Eq.trans ?_ ((relatesAfter done done' later higher relatesDone).trans
          (resumeTarget_inr _ after' done' later).symm)
        refine SFinite.bind_congr rfl fun material => ?_
        rw [Hom.comp_apply]
        exact resumeSource_inr _ after (done material) material
    have run := stepSquare current current' at_ above relatesState _ _ nextRelated
    refine Eq.trans ?_ (run.trans ?_)
    · refine SFinite.bind_congr rfl fun material => ?_
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply, Hom.comp_apply, Hom.comp_apply]
      exact carried_resume step _ after (current material) material
    · exact (loopStep_operator step' _ after' (current', at_)).symm
  case leftContinuous =>
    intro family point _ measurable
    exact SFinite.mixture_continuous _ _ _ family measurable
  case rightContinuous =>
    intro family point _ measurable
    exact SFinite.extend_continuous family _ _ measurable

end Loop

end RePPL.Ch.Meaning.Simulate
