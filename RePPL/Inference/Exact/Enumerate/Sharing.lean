module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Inference.Exact.Enumerate.Walk.Basic
public import RePPL.Ch.Syntax.Binding.Share

@[expose] public section

/-! # Naming a closed function once in an emission

An emission writes some closed functions `Share.marked`: the row carrier's
tidying of a table, and the function a call applies. An emission that writes
one of them at several places holds a copy at each. `sharing` binds each
closed function an emission writes at least twice, the largest first, by
`Share.bound?`, and `emits_shared` says the emission with the bindings is still
the program's.

A writer applies `sharing` to the emission of the program that is run. Under it
every marked function the program reaches is written once, however many places
write it: the functions of an emission that has not been shared are closed, so
a function written inside two others is still found to be one function. A
shared emission keeps its bindings inside itself, where another `sharing` does
not look for them, so an emission that becomes part of another is left
unshared. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Sharing

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning Probability.Measure Probability.Real
open Walk

variable (ops : ListOps.Carrier) {context : Ctx} {grade : Grade} {ty : Ty}

/-- An emission whose code is a body at a pure value emits as the body with the
value bound once. -/
@[trust_claim] theorem emits_shared {bound : Ty} {source : Code context grade ty}
    {code : Val context (Accum ops ty)} {value : Val context bound}
    {body : Val (bound :: context) (Accum ops ty)} (emits : Emits ops source code)
    (restores : body.instantiate value = code) (bodyPure : Core.Pure body)
    (valuePure : Core.Pure value) (boundTotal : bound.total = true)
    (tyTotal : ty.total = true) :
    Emits ops source (.app (.lam body) value) := by
  have accumTotal : (Accum ops ty).total = true := by simp [total_reads, ops.total tyTotal]
  have pure : Core.Pure (.app (.lam body) value : Val context (Accum ops ty)) := by
    simp only [Core.Pure] at bodyPure valuePure
    simp [Core.Pure, Phrase.admitted, boundTotal, accumTotal, bodyPure, valuePure]
  refine ⟨pure, fun environment result => ?_⟩
  obtain ⟨meaning, law⟩ := emits.sound environment result
  refine ⟨meaning, fun input => ?_⟩
  have read : (Phrase.app (Phrase.lam body) value).eval base pure input =
      code.eval base emits.pure input := by
    subst restores
    exact (Phrase.eval_beta base body value input pure emits.pure).symm
  rw [read]
  exact law input

/-- An emission with each closed function it writes at least twice bound once,
the largest first, for at most `fuel` functions. -/
def sharedWithin {source : Code context grade ty} (tyTotal : ty.total = true) :
    Nat → {code : Val context (Accum ops ty) // Emits ops source code} →
      {code : Val context (Accum ops ty) // Emits ops source code}
  | 0, emitted => emitted
  | fuel + 1, ⟨code, emits⟩ =>
      match Share.repeated? (Share.markedValues code) with
      | none => ⟨code, emits⟩
      | some held =>
          match Share.bound? held code with
          | none => ⟨code, emits⟩
          | some ⟨body, restores⟩ =>
              if bodyPure : Core.Pure body then
                if heldPure : Core.Pure (Share.marked held.phrase : Val context held.ty) then
                  if heldTotal : held.ty.total = true then
                    sharedWithin tyTotal fuel
                      ⟨.app (.lam body) (Share.marked held.phrase),
                        emits_shared ops emits restores bodyPure heldPure heldTotal tyTotal⟩
                  else ⟨code, emits⟩
                else ⟨code, emits⟩
              else ⟨code, emits⟩

/-- An emission with each closed function it writes at least twice bound once. -/
def shared {source : Code context grade ty} (tyTotal : ty.total = true)
    (emitted : {code : Val context (Accum ops ty) // Emits ops source code}) :
    {code : Val context (Accum ops ty) // Emits ops source code} :=
  sharedWithin ops tyTotal (Share.markedValues emitted.1).length emitted

/-- A program's emission with each closed function it writes at least twice
bound once. The result is a pair as written, so a rule that takes the emission
apart has its code and its proof without running the naming. -/
@[instance_reducible] def sharing {source : Code context grade ty}
    (emitted : Emitted ops source) : Emitted ops source where
  result :=
    match emitted.result with
    | .error refusal => .error refusal
    | .ok table =>
        if tyTotal : ty.total = true then
          .ok ⟨(shared ops tyTotal table).1, (shared ops tyTotal table).2⟩
        else .ok table

end RePPL.Inference.Exact.Enumerate.Sharing
