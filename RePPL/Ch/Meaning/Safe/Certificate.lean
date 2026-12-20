module

public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Syntax.Walk.PhraseEq
public import RePPL.Ch.Syntax.Walk.Instance
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Safety certificates

A promoted loop's safety is its termination: the least law of its `fix` has
mass one. No test on its syntax decides that, so a syntactic acceptance holds
no promote of its own. A `Certificate` supplies one from outside: a probability
code over a context of parameters, with its safety on every environment, proved
once (the polar Gaussian by `gaussian_safe`, a user's recursion by its
termination argument).

A certificate covers a code that is its code at admitted arguments
(`Certificate.covers`). `Ch.Syntax.Walk.Instance.instance?` guesses the arguments; the
test rebuilds the substituted code and compares it with the code by the
decidable equality on phrases, so nothing rests on the guess. A covered code is
safe everywhere (`covers_safe`): admitted values are safe everywhere, and
substituting values safe everywhere keeps safety.
-/

namespace RePPL.Ch.Meaning.Safe

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Syntax.Binding (Substitution)

/-- A probability code safe on every environment of its context. -/
structure Certificate where
  context : Ctx
  ty : Ty
  code : Code context .prob ty
  safe : Safe code Probability.Measure.Set.univ

/-- Whether every value of a substitution is admitted. -/
def Admitted : {source target : Ctx} → Substitution source target → Bool
  | [], _, _ => true
  | _ :: _, _, substitution =>
      (substitution .head).admitted && Admitted fun boundVar => substitution (.tail boundVar)

theorem Admitted.at : {source target : Ctx} → {substitution : Substitution source target} →
    Admitted substitution = true → {ty : Ty} → (boundVar : Var source ty) →
      (substitution boundVar).admitted = true
  | _ :: _, _, _, admitted, _, .head => ((Bool.and_eq_true _ _).mp admitted).1
  | _ :: _, _, _, admitted, _, .tail boundVar =>
      Admitted.at ((Bool.and_eq_true _ _).mp admitted).2 boundVar

namespace Certificate

/-- The certified code at a result type. -/
def at? (certificate : Certificate) (ty : Ty) : Option (Code certificate.context .prob ty) :=
  if same : certificate.ty = ty then some (same ▸ certificate.code) else none

theorem at?_safe {certificate : Certificate} {ty : Ty} {code : Code certificate.context .prob ty}
    (found : certificate.at? ty = some code) : Safe code Probability.Measure.Set.univ := by
  unfold at? at found
  split at found
  next same =>
    cases found
    obtain ⟨context, ty', code', safe⟩ := certificate
    dsimp only at same ⊢
    subst same
    exact safe
  next => cases found

/-- Whether a code is the certified code at admitted arguments. -/
def covers (certificate : Certificate) {context : Ctx} {ty : Ty} (code : Code context .prob ty) :
    Bool :=
  match certificate.at? ty with
  | some certified =>
      match Ch.Syntax.Walk.Instance.instance? certified code with
      | some arguments => Admitted arguments && decide (certified.subst arguments = code)
      | none => false
  | none => false

/-- A covered code is safe everywhere. -/
@[trust_claim] theorem covers_safe (certificate : Certificate) {context : Ctx} {ty : Ty}
    {code : Code context .prob ty} (covered : certificate.covers code = true) :
    Safe code Probability.Measure.Set.univ := by
  unfold covers at covered
  split at covered
  next certified found =>
    split at covered
    next arguments _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at covered
      obtain ⟨admitted, same⟩ := covered
      rw [← same]
      exact Safe.subst certified arguments
        (fun boundVar => Safe.of_pure (Admitted.at admitted boundVar) _)
        (at?_safe found)
    next => cases covered
  next => cases covered

end Certificate

/-- Whether some certificate of a list covers a code. -/
def Covered (certificates : List Certificate) {context : Ctx} {ty : Ty}
    (code : Code context .prob ty) : Bool :=
  certificates.any fun certificate => certificate.covers code

theorem covered_safe {certificates : List Certificate} {context : Ctx} {ty : Ty}
    {code : Code context .prob ty} (covered : Covered certificates code = true) :
    Safe code Probability.Measure.Set.univ := by
  obtain ⟨certificate, _, covers⟩ := List.any_eq_true.mp covered
  exact certificate.covers_safe covers

end RePPL.Ch.Meaning.Safe
