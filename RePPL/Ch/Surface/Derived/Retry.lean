module
public import RePPL.Ch.Syntax.Binding.Renaming
public import RePPL.Ch.Syntax.Core

import RePPL.Ch.Surface.Core
import RePPL.Ch.Surface.Notation.Core
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Code

/-! ### The state loop -/

/-- The recursion a state loop binds: the loop from a state, suspended. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Code.stateAgain (state ty : Syntax.Type.Ty) : Syntax.Type.Ty :=
  .arrow state (.thunk .sfin ty)

/-- The continuation a state loop binds its step into: a left state calls
`again` there, and a right result is the answer, lifted to the loop's grade. -/
@[trust_claim] def _root_.RePPL.Ch.Syntax.Core.Code.stateTail (context : Syntax.Core.Ctx)
    (state ty : Syntax.Type.Ty) :
    Syntax.Core.Code (.sum state ty :: state :: Syntax.Core.Code.stateAgain state ty :: context)
      .sfin ty :=
  ch% again, _old, outcome ⊢ match outcome with
    | inl next => force (again next)
    | inr done => lift (pure done)

/-- A step bound into `stateTail`. Either grade of step joins `sfin` to `sfin`. -/
@[trust_claim] def _root_.RePPL.Ch.Syntax.Core.Code.stateBody {context : Syntax.Core.Ctx}
    {state ty : Syntax.Type.Ty} :
    {grade : Syntax.Type.Grade} →
      Syntax.Core.Code (state :: Syntax.Core.Code.stateAgain state ty :: context) grade
        (.sum state ty) →
      Syntax.Core.Code (state :: Syntax.Core.Code.stateAgain state ty :: context) .sfin ty
  | .prob, step =>
      ch% do
          let outcome ← step
          Syntax.Core.Code.stateTail context state ty
  | .sfin, step =>
      ch% do
          let outcome ← step
          Syntax.Core.Code.stateTail context state ty

/-- A step beneath `again`: it reads the state and the loop's context, never
`again`. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Core.Code.stateSource {context : Syntax.Core.Ctx}
    {state ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (step : Syntax.Core.Code (state :: context) grade (.sum state ty)) :
    Syntax.Core.Code (state :: Syntax.Core.Code.stateAgain state ty :: context) grade
      (.sum state ty) :=
  step.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken _))

/-- Repeatedly run a probabilistic transition step from an initial state until
the step signals completion (`inr answer`), continuing with the updated state
whenever the step returns `inl nextState`.

Because its semantics is the least fixed point over unbounded iterations,
`stateFix` has unnormalized grade `.sfin` (`Code context .sfin ty`). Use
`Code.stateLoop` when the loop terminates almost surely with probability mass
`1`. -/
abbrev _root_.RePPL.Ch.Syntax.Core.Code.stateFix {context : Syntax.Core.Ctx}
    {state ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade} (init : Syntax.Core.Val context state)
    (step : Syntax.Core.Code (state :: context) grade (.sum state ty)) :
    Syntax.Core.Code context .sfin ty :=
  ch% fix init fun current again => Syntax.Core.Code.stateBody (Syntax.Core.Code.stateSource step)

/-- Run a stateful probabilistic loop from `init` until `step` returns an answer
(`inr value`), promoted to a normalized probability distribution (`Prob ty`).

Wraps `Code.stateFix init step` in `Code.promote`, so interpreting `stateLoop`
as a `Prob` kernel requires safety evidence that the loop terminates with total
mass `1`. -/
@[trust_claim] def _root_.RePPL.Ch.Syntax.Core.Code.stateLoop {context : Syntax.Core.Ctx}
    {state ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade} (init : Syntax.Core.Val context state)
    (step : Syntax.Core.Code (state :: context) grade (.sum state ty)) :
    Syntax.Core.Code context .prob ty :=
  ch% promote (Syntax.Core.Code.stateFix init step)

/-- The state loop's size is its init's and step's plus a fixed frame. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Code.stateLoop_size {context : Syntax.Core.Ctx}
    {state ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade} (init : Syntax.Core.Val context state)
    (step : Syntax.Core.Code (state :: context) grade (.sum state ty)) :
    (Syntax.Core.Code.stateLoop init step).size = init.size + step.size + 12 := by
  cases grade <;>
    simp only [Syntax.Core.Code.stateLoop, Syntax.Core.Code.stateFix, Syntax.Core.Code.stateSource,
      Syntax.Core.Code.stateBody, Syntax.Core.Code.stateTail, Syntax.Core.Phrase.size,
      Syntax.Core.Phrase.size_rename] <;>
    omega

end RePPL.Ch.Code

namespace RePPL.Ch.Surface.Derived.Retry

/-- Perform rejection sampling by repeatedly running a trial `attempt` until it
accepts (`inr value`), discarding rejected draws (`inl ()`).

Implemented as `Code.stateFix ()` over the unit state, returning
`Phrase context (.code .sfin ty)`. -/
@[trust_claim] def retry {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty))) :
    Syntax.Core.Phrase context (.code .sfin ty) :=
  ch% Syntax.Core.Code.stateFix () fun current => attempt

end RePPL.Ch.Surface.Derived.Retry
