module
public import RePPL.Ch.Syntax.Core

public import RePPL.Ch.Surface.Derived.Retry
import RePPL.Ch.Surface.Core
import RePPL.Ch.Surface.Notation.Core
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.RetryWithin

variable {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}

/-- Zero fuel or the predecessor fuel, without the recursive binder. -/
@[reducible] def withinSplit : Syntax.Core.Phrase (.nat :: context) (.val (.sum .unit .nat)) :=
  ch% fuel ⊢ if fuel == 0 then none else some (fuel - 1)

/-- Zero fuel terminates with the program's exhausted answer. -/
@[reducible] def withinExhausted :
    Syntax.Core.Phrase (.unit :: .nat :: context) (.code .sfin (.sum .nat (.sum .unit ty))) :=
  ch% lift (pure (inr none))

/-- The attempt under the predecessor and current fuel. -/
@[reducible] def withinSource (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty))) :
    Syntax.Core.Phrase (.nat :: .nat :: context) (.code .prob (.sum .unit ty)) :=
  (attempt.weaken .nat).weaken .nat

/-- Rejection continues at the predecessor fuel. -/
@[reducible] def withinReject :
    Syntax.Core.Phrase (.unit :: .sum .unit ty :: .nat :: .nat :: context)
      (.code .sfin (.sum .nat (.sum .unit ty))) :=
  ch% _fuel, next, _outcome, _rejected ⊢ lift (pure (inl next))

/-- Acceptance terminates with the payload. -/
@[reducible] def withinAccept :
    Syntax.Core.Phrase (ty :: .sum .unit ty :: .nat :: .nat :: context)
      (.code .sfin (.sum .nat (.sum .unit ty))) :=
  ch% _fuel, _next, _outcome, accepted ⊢ lift (pure (inr (some accepted)))

@[reducible] def withinOutcome :
    Syntax.Core.Phrase (.sum .unit ty :: .nat :: .nat :: context)
      (.code .sfin (.sum .nat (.sum .unit ty))) :=
  ch% _fuel, _next, outcome ⊢ match outcome with
    | none => withinReject
    | some accepted => withinAccept

@[reducible] def withinAttempt
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty))) :
    Syntax.Core.Phrase (.nat :: .nat :: context) (.code .sfin (.sum .nat (.sum .unit ty))) :=
  ch% do
    let outcome ← withinSource attempt
    withinOutcome

/-- One independent state-loop step: no attempt at zero fuel, otherwise a
fresh attempt with a next fuel or terminal result. -/
@[trust_claim, reducible] def withinStep
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty))) :
    Syntax.Core.Phrase (.nat :: context) (.code .sfin (.sum .nat (.sum .unit ty))) :=
  ch% fuel ⊢ match withinSplit with
    | none => withinExhausted
    | some next => withinAttempt attempt

/-- Perform bounded rejection sampling by running `attempt` at most `fuel`
times, returning `some value` on the first acceptance or `none` if all attempts
reject.

Implemented via `Code.stateFix` stepping `withinStep attempt` from `fuel`,
returning `Phrase context (.code .sfin (.sum .unit ty))`. -/
@[trust_claim] def retryWithin (fuel : Syntax.Core.Phrase context (.val .nat))
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty))) :
    Syntax.Core.Phrase context (.code .sfin (.sum .unit ty)) :=
  ch% Syntax.Core.Code.stateFix fuel fun current => withinStep attempt

end RePPL.Ch.Surface.Derived.RetryWithin
