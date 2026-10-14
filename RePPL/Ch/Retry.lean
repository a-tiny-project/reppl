import RePPL.Ch.Substitution
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Code

/-- Run at most `count` attempts. A left unit retries, a right payload succeeds,
and exhausting the budget returns left unit. The original parameters are retained. -/
@[trust_claim] def retry {context : Ctx} {ty : Ty} (attempt : Code context .prob (.sum .unit ty)) :
    Nat → Code context .prob (.sum .unit ty)
  | 0 => .ret (.inl .unit)
  | count + 1 => .bind attempt (.sumCases (.var .head)
      ((retry attempt count).rename (fun boundVar => .tail (.tail boundVar)))
      (.ret (.inr (.var .head))))

/-- Bounded retry stays within the admitted syntax when its attempt and result do. -/
@[trust_claim] theorem retry_admitted {context : Ctx} {ty : Ty} (attempt : Code context .prob (.sum .unit ty))
    (admitted : attempt.admitted = true) (total : ty.total = true) (count : Nat) :
    (retry attempt count).admitted = true := by
  induction count with
  | zero => simp [retry, Phrase.admitted, Ty.total, total]
  | succ count induction =>
    simp [retry, Phrase.admitted, Phrase.admitted_rename, Ty.total, total, admitted, induction]

/-- The recursion thunk a guarded loop binds: the loop's own result, suspended. -/
abbrev loopThunk (ty : Ty) : Ty := .thunk .prob ty

/-- The body `recur` binds. One attempt runs, a left unit forces the bound
thunk and runs the loop again at the original parameters, and a right payload
is the loop's result. It is `retry`'s successor body with the counted
continuation replaced by the recursive thunk, under the same two binders and
therefore the same `.tail (.tail ·)` shift. -/
@[trust_claim] def loopBody {context : Ctx} {ty : Ty} (attempt : Code context .prob (.sum .unit ty)) :
    Code (loopThunk ty :: context) .prob ty :=
  .bind (attempt.weaken (loopThunk ty))
    (.sumCases (.var .head) (.force (.var (.tail (.tail .head)))) (.ret (.var .head)))

/-- The guarded loop. It retries the same attempt without a budget and returns
only a successful payload, so its result type carries no failure summand. -/
@[trust_claim] def loop {context : Ctx} {ty : Ty} (attempt : Code context .prob (.sum .unit ty)) :
    Code context .prob ty :=
  .rec (loopBody attempt)

@[trust_claim] theorem loop_expands {context : Ctx} {ty : Ty}
    (attempt : Code context .prob (.sum .unit ty)) :
    loop attempt = .rec (loopBody attempt) := rfl

/-- One unrolling of the guarded loop. It is `retry`'s successor body with the
counted continuation replaced by the loop itself, so the fixed-point equation
is an equation between two actual Church programs. -/
@[trust_claim] def loopUnfold {context : Ctx} {ty : Ty} (attempt : Code context .prob (.sum .unit ty)) :
    Code context .prob ty :=
  .bind attempt (.sumCases (.var .head)
    ((loop attempt).rename (fun boundVar => .tail (.tail boundVar)))
    (.ret (.var .head)))

/-- A loop body determines its attempt. Instantiating the thunk binder that
`loopBody` introduced returns the attempt, so two attempts with the same body
are the same attempt. -/
@[trust_claim] theorem loopBody_injective {context : Ctx} {ty : Ty}
    (first second : Code context .prob (.sum .unit ty))
    (equal : loopBody first = loopBody second) : first = second := by
  have bound : first.weaken (loopThunk ty) = second.weaken (loopThunk ty) := by
    injection equal
  have instantiated := congrArg
    (fun code : Code (loopThunk ty :: context) .prob (.sum .unit ty) =>
      code.instantiate (Val.thunk (loop first))) bound
  rw [Phrase.subst_single_rename, Phrase.subst_single_rename] at instantiated
  exact instantiated

@[trust_claim] theorem loop_injective {context : Ctx} {ty : Ty}
    (first second : Code context .prob (.sum .unit ty))
    (equal : loop first = loop second) : first = second :=
  loopBody_injective first second (by injection equal)

/-- Bounded retry copies its attempt once per budgeted step, so its node count
grows linearly in the budget. -/
@[trust_claim] theorem retry_size {context : Ctx} {ty : Ty} (attempt : Code context .prob (.sum .unit ty))
    (count : Nat) : (retry attempt count).size = count * (attempt.size + 6) + 3 := by
  induction count with
  | zero => simp [retry, Phrase.size]
  | succ count induction =>
    simp only [retry, Phrase.size, Phrase.size_rename, induction, Nat.succ_mul]
    omega

/-- The loop's size is its attempt's plus a fixed frame, so the budget no
longer appears in program size. -/
@[trust_claim] theorem loop_size {context : Ctx} {ty : Ty} (attempt : Code context .prob (.sum .unit ty)) :
    (loop attempt).size = attempt.size + 8 := by
  simp only [loop, loopBody, Phrase.weaken, Phrase.size, Phrase.size_rename]

/-- Renaming a loop body under its own thunk binder renames the attempt. The
thunk binder is fresh, so the body's shift commutes with the caller's context
map. -/
@[trust_claim] theorem loopBody_rename {context target : Ctx} {ty : Ty}
    (attempt : Code context .prob (.sum .unit ty)) (contextMap : Renaming context target) :
    (loopBody attempt).rename contextMap.lift = loopBody (attempt.rename contextMap) := by
  have shifted : (attempt.weaken (loopThunk ty)).rename contextMap.lift =
      (attempt.rename contextMap).weaken (loopThunk ty) := by
    rw [Phrase.weaken, Phrase.rename_comp, Phrase.weaken, Phrase.rename_comp]
    rfl
  simp only [loopBody, Phrase.rename, shifted]
  rfl

/-- Renaming a loop renames its attempt. -/
@[trust_claim] theorem loop_rename {context target : Ctx} {ty : Ty}
    (attempt : Code context .prob (.sum .unit ty)) (contextMap : Renaming context target) :
    (loop attempt).rename contextMap = loop (attempt.rename contextMap) :=
  congrArg Phrase.recur (loopBody_rename attempt contextMap)

/-- The guarded loop is outside the admitted generative fragment, as every
`recur` is. Running it needs a separate realization judgment. -/
@[trust_claim] theorem loop_not_admitted {context : Ctx} {ty : Ty}
    (attempt : Code context .prob (.sum .unit ty)) : (loop attempt).admitted = false := rfl

end RePPL.Ch.Code
