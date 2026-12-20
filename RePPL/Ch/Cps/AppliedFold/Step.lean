module

public import RePPL.Ch.Cps.AppliedFold.UnifiedApplied
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Cps.AppliedFold

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Cps.Translate (again loop)
open RePPL.Ch.Cps.Compile (compile compile_translates paths mem_paths)

section Step

@[expose] def applyFold (k : ReturnKind) (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {head argTy resTy : Ty}
    (alg : Val context (Ty.algebra (.cons list .nil) [head]))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy)
    (eq : head = k.resTy argTy resTy) : Option (Code context .prob resTy) := by
  cases eq
  exact match alg with
  | .lam body => compileRoot? k accept list body tree arg
  | _ => none

private theorem applyFold_lawRefines (k : ReturnKind) (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {head argTy resTy : Ty}
    (alg : Val context (Ty.algebra (.cons list .nil) [head]))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy)
    (eq : head = k.resTy argTy resTy)
    {out : Code context .prob resTy}
    (found : applyFold k accept list alg tree arg eq = some out) :
    Rewrite.LawRefines
      (k.rootCode (.app (.fold (children := [ctors]) (fields := .cons list .nil)
        (results := [head]) (sort := 0) alg tree ⟨eq⟩) arg))
      out := by
  cases eq
  unfold applyFold at found
  cases alg with
  | lam body => exact compileRoot?_lawRefines k accept list body tree arg found
  | _ => cases found

@[expose] def admitsRoot (k : ReturnKind) (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {argTy resTy : Ty}
    (body : Val (Ty.sumOf (list.parts (fun sort => [k.resTy argTy resTy].getD sort .unit)) :: context)
      (k.resTy argTy resTy))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy) : Bool :=
  if hz : ctorsAllZero ctors = true then
    accept.val tree && accept.val arg &&
      (compileAppliedVal k (k.mkAccept accept) (mkRootEnv k list hz argTy resTy)
        (.tail (.tail .head)) body (.var .head)).isSome
  else false

private theorem admitsRoot_safe (k : ReturnKind) (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {argTy resTy : Ty}
    (body : Val (Ty.sumOf (list.parts (fun sort => [k.resTy argTy resTy].getD sort .unit)) :: context)
      (k.resTy argTy resTy))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy)
    (admitted : admitsRoot k accept list body tree arg = true) :
    Safe (k.rootCode (.app (.fold (children := [ctors]) (fields := .cons list .nil)
      (results := [k.resTy argTy resTy]) (sort := 0) (.lam body) tree ⟨rfl⟩) arg)) Measure.Set.univ := by
  unfold admitsRoot at admitted
  by_cases hz : ctorsAllZero ctors = true
  · rw [dite_eq_left hz] at admitted
    have hAnd := Bool.and_eq_true_iff.mp admitted
    have hVals := Bool.and_eq_true_iff.mp hAnd.1
    obtain ⟨step, hComp⟩ := Option.isSome_iff_exists.mp hAnd.2
    obtain ⟨algBodySafe, _, _⟩ :=
      compileAppliedVal_sound k (k.mkAccept accept) (mkRootEnv_safe k list hz argTy resTy)
        (.tail (.tail .head)) body (Safe.var .head) hComp
    exact k.rootCode_safe (Safe.app (Safe.fold (Safe.lam algBodySafe) (accept.val_safe tree hVals.1))
      (accept.val_safe arg hVals.2))
  · rw [dite_eq_right hz] at admitted; cases admitted

@[expose] def admitsFold (k : ReturnKind) (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {head argTy resTy : Ty}
    (alg : Val context (Ty.algebra (.cons list .nil) [head]))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy)
    (eq : head = k.resTy argTy resTy) : Bool := by
  cases eq
  exact match alg with
  | .lam body => admitsRoot k accept list body tree arg
  | _ => false

private theorem admitsFold_safe (k : ReturnKind) (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {head argTy resTy : Ty}
    (alg : Val context (Ty.algebra (.cons list .nil) [head]))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy)
    (eq : head = k.resTy argTy resTy)
    (admitted : admitsFold k accept list alg tree arg eq = true) :
    Safe (k.rootCode (.app (.fold (children := [ctors]) (fields := .cons list .nil)
      (results := [head]) (sort := 0) alg tree ⟨eq⟩) arg)) Measure.Set.univ := by
  cases eq
  unfold admitsFold at admitted
  cases alg with
  | lam body => exact admitsRoot_safe k accept list body tree arg admitted
  | _ => cases admitted

inductive AppliedRootView {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type where
  | matched (k : ReturnKind) {ctors : List (List Nat)} (list : FieldList ctors)
      {head argTy resTy : Ty}
      (alg : Val context (Ty.algebra (.cons list .nil) [head]))
      (tree : Val context (.data [ctors] (.cons list .nil) 0))
      (arg : Val context argTy)
      (eq : head = k.resTy argTy resTy) :
      AppliedRootView (k.rootCode (.app (.fold (children := [ctors]) (fields := .cons list .nil)
        (results := [head]) (sort := 0) alg tree ⟨eq⟩) arg))
  | other {judgment : Judgment} (phrase : Phrase context judgment) : AppliedRootView phrase

@[expose] def classifyAppliedRoot {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    AppliedRootView phrase :=
  match phrase with
  | @Phrase.force _ .prob _ suspended =>
      match suspended with
      | .app fn arg =>
          match fn with
          | .fold (children := [_]) (fields := .cons list .nil) (results := [_]) (sort := 0)
              alg tree ⟨eq⟩ => .matched .thunk list alg tree arg eq
          | _ => .other _
      | _ => .other _
  | .ret value =>
      match value with
      | .app fn arg =>
          match fn with
          | .fold (children := [_]) (fields := .cons list .nil) (results := [_]) (sort := 0)
              alg tree ⟨eq⟩ => .matched .pure list alg tree arg eq
          | _ => .other _
      | _ => .other _
  | _ => .other _

/-- Whether a `Code` phrase is an applied single-sort arrow-returning fold that
this pass admits and certifies safe everywhere. -/
@[expose] def admitsApplied (accept : Safe.Accept) {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) : Bool :=
  match classifyAppliedRoot code with
  | .matched k list alg tree arg eq => admitsFold k accept list alg tree arg eq
  | .other _ => false

theorem admitsApplied_safe (accept : Safe.Accept) {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} (admitted : admitsApplied accept code = true) :
    Safe code Measure.Set.univ := by
  unfold admitsApplied at admitted
  cases h : classifyAppliedRoot code with
  | matched k list alg tree arg eq =>
      rw [h] at admitted
      exact admitsFold_safe k accept list alg tree arg eq admitted
  | other _ => rw [h] at admitted; cases admitted

/-- Apply the applied-fold rewrite at a phrase's root for either thunk-returning
(`force ((fold (.lam body) tree) arg)`) or pure (`ret ((fold (.lam body) tree) arg)`)
single-sort folds. -/
@[expose] def apply (accept : Safe.Accept) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Option (Phrase context judgment) :=
  match classifyAppliedRoot phrase with
  | .matched k list alg tree arg eq => applyFold k accept list alg tree arg eq
  | .other _ => none

/-- THE LAW. Whenever `apply` rewrites an applied arrow-returning fold into a
top-down explicit-stack loop (or promoted `fix`), the rewritten phrase refines
the original. -/
@[trust_claim] theorem apply_lawRefines (accept : Safe.Accept) {context : Ctx}
    {judgment : Judgment} (phrase rewritten : Phrase context judgment)
    (found : apply accept phrase = some rewritten) :
    Rewrite.LawRefines phrase rewritten := by
  unfold apply at found
  cases h : classifyAppliedRoot phrase with
  | matched k list alg tree arg eq =>
      rw [h] at found
      exact applyFold_lawRefines k accept list alg tree arg eq found
  | other _ => rw [h] at found; cases found

/-- Certified `Rewrite.Pass.Step` lowering applied arrow-returning data folds
directly into explicit-stack `Code.stateLoop`s (or promoted `fix`es). -/
@[expose] def step (accept : Safe.Accept) : Rewrite.Pass.Step where
  apply := apply accept
  sound := apply_lawRefines accept
  occurrences := .removes

end Step

end RePPL.Ch.Cps.AppliedFold
