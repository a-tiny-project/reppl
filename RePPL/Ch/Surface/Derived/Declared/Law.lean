module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Surface.Derived.Declared.Term

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Declared.Law

open Probability

section Layer

variable (base : Syntax.Core.Base) (child : Nat → Syntax.Type.Ty)

theorem childrenOf_childrenAt :
    (head : Nat) →
      (rest : List Nat) →
      (value : (Syntax.Type.Ty.children child head rest).denote base) →
      Syntax.Type.Ty.childrenOf base child head rest
          (Syntax.Type.Ty.childrenAt base child head rest value) = value
  | _, [], _ => rfl
  | _, next :: rest, value => Prod.ext rfl (childrenOf_childrenAt next rest value.2)

theorem closePart_openPart :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      (value : (Syntax.Type.Ty.part child kids field).denote base) →
      Syntax.Type.Ty.closePart base child kids field
          (Syntax.Type.Ty.openPart base child kids field value) = value
  | [], _, _ => rfl
  | head :: rest, _, value => Prod.ext rfl (childrenOf_childrenAt base child head rest value.2)

theorem FieldList.closeLayer_openLayer :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (value : (Syntax.Type.Ty.sumOf (list.parts child)).denote base) →
      Syntax.Type.FieldList.closeLayer base child list
          (Syntax.Type.FieldList.openLayer base child list value) = value
  | _, .nil, value => value.1.elim0
  | kids :: _, .cons field .nil, value => closePart_openPart base child kids field value
  | kids :: _ :: _, .cons field (.cons next rest), value => by
      revert value
      change ∀ value : (Syntax.Type.Ty.part child kids field).denote base ⊕
        (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons next rest).parts child)).denote base, _ = value
      rintro (part | later)
      · exact congrArg Sum.inl (closePart_openPart base child kids field part)
      · exact congrArg Sum.inr (FieldList.closeLayer_openLayer (.cons next rest) later)

theorem Fields.closeLayer_openLayer :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      (value : (fields.layerOver child sort).denote base) →
      Syntax.Type.Fields.closeLayer base child fields sort
          (Syntax.Type.Fields.openLayer base child fields sort value) = value
  | _, .nil, _, value => value.1.elim0
  | _, .cons head _, 0, value => FieldList.closeLayer_openLayer base child head value
  | _, .cons _ tail, sort + 1, value => Fields.closeLayer_openLayer tail sort value

end Layer

/-- The meaning of `inject`: the `index`th injection into a right-nested sum. -/
def injectDenote (base : Syntax.Core.Base) :
    {types : List Syntax.Type.Ty} →
      (index : Nat) →
      index < types.length →
      (types.getD index .unit).denote base →
      (Syntax.Type.Ty.sumOf types).denote base
  | [], _, bound, _ => absurd bound (Nat.not_lt_zero _)
  | [_], 0, _, value => value
  | [_], _ + 1, bound, _ => absurd bound (by simp)
  | _ :: _ :: _, 0, _, value => Sum.inl value
  | _ :: next :: rest, index + 1, bound, value =>
      Sum.inr (injectDenote (types := next :: rest) base index (Nat.lt_of_succ_lt_succ bound) value)

theorem inject_pure {context : Syntax.Core.Ctx} :
    {types : List Syntax.Type.Ty} →
      (index : Nat) →
      (bound : index < types.length) →
      (value : Syntax.Core.Val context (types.getD index .unit)) →
      Syntax.Core.Pure (Term.inject index bound value) →
      Syntax.Core.Pure value
  | [], _, bound, _, _ => absurd bound (Nat.not_lt_zero _)
  | [_], 0, _, _, pure => pure
  | [_], _ + 1, bound, _, _ => absurd bound (by simp)
  | _ :: _ :: _, 0, _, _, pure => Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)
  | _ :: next :: rest, index + 1, bound, value, pure =>
      inject_pure (types := next :: rest) index (Nat.lt_of_succ_lt_succ bound) value
        (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure))

theorem eval_inject (base : Syntax.Core.Base) {context : Syntax.Core.Ctx} :
    {types : List Syntax.Type.Ty} →
      (index : Nat) →
      (bound : index < types.length) →
      (value : Syntax.Core.Val context (types.getD index .unit)) →
      (pure : Syntax.Core.Pure (Term.inject index bound value)) →
      (environment : Syntax.Core.Env base context) →
      (Term.inject index bound value).eval base pure environment =
        injectDenote base index bound
          (value.eval base (inject_pure index bound value pure) environment)
  | [], _, bound, _, _, _ => absurd bound (Nat.not_lt_zero _)
  | [_], 0, _, _, _, _ => rfl
  | [_], _ + 1, bound, _, _, _ => absurd bound (by simp)
  | _ :: _ :: _, 0, _, value, pure, environment => by
      simp only [Term.inject, phrase_eval]
      rfl
  | _ :: next :: rest, index + 1, bound, value, pure, environment => by
      simp only [Term.inject, phrase_eval]
      exact congrArg Sum.inr
        (eval_inject base (types := next :: rest) index (Nat.lt_of_succ_lt_succ bound) value
          (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment)

theorem construct_pure {context : Syntax.Core.Ctx} {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort index : Nat}
    {bound : index < (Term.parts fields (.data children fields) sort).length}
    {part : Syntax.Core.Val context
      ((Term.parts fields (.data children fields) sort).getD index .unit)}
    (pure : Syntax.Core.Pure (Term.construct sort index bound part)) : Syntax.Core.Pure part :=
  inject_pure index bound part (Syntax.Core.Pure.right pure)

/-- A constructor's value: the tree whose root layer its part opens to. -/
theorem eval_construct (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} (sort index : Nat)
    (bound : index < (Term.parts fields (.data children fields) sort).length)
    (part : Syntax.Core.Val context
      ((Term.parts fields (.data children fields) sort).getD index .unit))
    (pure : Syntax.Core.Pure (Term.construct sort index bound part))
    (environment : Syntax.Core.Env base context) :
    (Term.construct sort index bound part).eval base pure environment =
      Tree.roll (Syntax.Type.Fields.openLayer base _ fields sort
        (injectDenote base index bound (part.eval base (construct_pure pure) environment))) := by
  simp only [Term.construct, phrase_eval]
  exact congrArg
    (fun value =>
      Tree.roll (Syntax.Type.Fields.openLayer base (.data children fields) fields sort value))
    (eval_inject base index bound part _ environment)

/-- Unrolling a value opens its root layer back into the sort's sum. -/
theorem eval_unroll (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
    (tree : Syntax.Core.Val context (.data children fields sort))
    (pure : Syntax.Core.Pure (Syntax.Core.Phrase.unroll
      (layer := Syntax.Type.Ty.sumOf (Term.parts fields (.data children fields) sort)) tree ⟨rfl⟩))
    (environment : Syntax.Core.Env base context) :
    (Syntax.Core.Phrase.unroll
          (layer := Syntax.Type.Ty.sumOf (Term.parts fields (.data children fields) sort)) tree
          ⟨rfl⟩).eval
        base pure environment =
      Syntax.Type.Fields.closeLayer base (.data children fields) fields sort
        (Tree.unroll (tree.eval base (Syntax.Core.Pure.right pure) environment)) := by
  simp only [phrase_eval]

/-- Every arm admitted. -/
def _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.admitted {result : Syntax.Type.Ty} :
    {context : Syntax.Core.Ctx} →
      {types : List Syntax.Type.Ty} →
      Term.Arms result context types →
      Bool
  | _, _, .last arm => arm.admitted
  | _, _, .cons arm rest => arm.admitted && rest.admitted

/-- The arms' meaning on a value of the sum they case on. -/
def _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.denote (base : Syntax.Core.Base)
    {result : Syntax.Type.Ty} :
    {context : Syntax.Core.Ctx} →
      {types : List Syntax.Type.Ty} →
      (arms : Term.Arms result context types) →
      arms.admitted = true →
      (Syntax.Type.Ty.sumOf types).denote base →
      Syntax.Core.Env base context →
      result.denote base
  | _, _, .last arm, pure, value, environment => arm.eval base pure (value, environment)
  | _, ty :: next :: rest, .cons arm others, pure, value, environment =>
      match (value : ty.denote base ⊕ (Syntax.Type.Ty.sumOf (next :: rest)).denote base) with
      | .inl part => arm.eval base (Syntax.Core.Pure.left pure) (part, environment)
      | .inr later => others.denote base (Syntax.Core.Pure.right pure) later (later, environment)

theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.select_pure {result : Syntax.Type.Ty} :
    {context : Syntax.Core.Ctx} →
      {types : List Syntax.Type.Ty} →
      (arms : Term.Arms result context types) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf types)) →
      Syntax.Core.Pure (arms.select value) →
      arms.admitted = true ∧ Syntax.Core.Pure value
  | _, _, .last _, _, pure =>
      ⟨Syntax.Core.Pure.right (Syntax.Core.Pure.right (Syntax.Core.Pure.left pure)),
        Syntax.Core.Pure.right pure⟩
  | _, _ :: _ :: _, .cons _ rest, _, pure =>
      ⟨Bool.and_eq_true_iff.mpr ⟨Syntax.Core.Pure.left (Syntax.Core.Pure.right pure),
          (Term.Arms.select_pure rest _ (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure))).1⟩,
        Syntax.Core.Pure.left pure⟩

theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.eval_select (base : Syntax.Core.Base)
    {result : Syntax.Type.Ty} :
    {context : Syntax.Core.Ctx} →
      {types : List Syntax.Type.Ty} →
      (arms : Term.Arms result context types) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf types)) →
      (pure : Syntax.Core.Pure (arms.select value)) →
      (environment : Syntax.Core.Env base context) →
      (arms.select value).eval base pure environment =
        arms.denote base (Term.Arms.select_pure arms value pure).1
          (value.eval base (Term.Arms.select_pure arms value pure).2 environment) environment
  | _, _, .last arm, value, pure, environment => by
      simp only [Term.Arms.select, phrase_eval]
      rfl
  | _, ty :: next :: rest, .cons arm others, value, pure, environment => by
      simp only [Term.Arms.select, phrase_eval, Term.Arms.denote]
      dsimp only [Syntax.Type.Ty.sumOf]
      generalize @Syntax.Core.Phrase.eval base _ (.val (.sum ty (Syntax.Type.Ty.sumOf (next :: rest)))) value _ environment =
        scrutinee
      rcases scrutinee with part | later
      · rfl
      · show (others.select (.var .head)).eval base _ (later, environment) =
          others.denote base _ later (later, environment)
        rw [Term.Arms.eval_select base others]
        simp only [phrase_eval]
        rfl

/-- The `index`th arm's meaning on its summand. -/
def _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.at (base : Syntax.Core.Base)
    {result : Syntax.Type.Ty} :
    {context : Syntax.Core.Ctx} →
      {types : List Syntax.Type.Ty} →
      (arms : Term.Arms result context types) →
      arms.admitted = true →
      (index : Nat) →
      index < types.length →
      (types.getD index .unit).denote base →
      Syntax.Core.Env base context →
      result.denote base
  | _, _, .last arm, pure, 0, _, value, environment => arm.eval base pure (value, environment)
  | _, _, .last _, _, _ + 1, bound, _, _ => absurd bound (by simp)
  | _, _ :: _ :: _, .cons arm _, pure, 0, _, value, environment =>
      arm.eval base (Syntax.Core.Pure.left pure) (value, environment)
  | _, _ :: next :: rest, .cons _ others, pure, index + 1, bound, value, environment =>
      others.at base (Syntax.Core.Pure.right pure) index (Nat.lt_of_succ_lt_succ bound) value
        (injectDenote (types := next :: rest) base index (Nat.lt_of_succ_lt_succ bound) value,
          environment)

/-- Case analysis selects the injected summand's arm. -/
theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.denote_inject (base : Syntax.Core.Base)
    {result : Syntax.Type.Ty} :
    {context : Syntax.Core.Ctx} →
      {types : List Syntax.Type.Ty} →
      (arms : Term.Arms result context types) →
      (pure : arms.admitted = true) →
      (index : Nat) →
      (bound : index < types.length) →
      (value : (types.getD index .unit).denote base) →
      (environment : Syntax.Core.Env base context) →
      arms.denote base pure (injectDenote base index bound value) environment =
        arms.at base pure index bound value environment
  | _, _, .last _, _, 0, _, _, _ => rfl
  | _, _, .last _, _, _ + 1, bound, _, _ => absurd bound (by simp)
  | _, _ :: _ :: _, .cons _ _, _, 0, _, _, _ => rfl
  | _, _ :: next :: rest, .cons _ others, pure, index + 1, bound, value, environment =>
      Term.Arms.denote_inject base others (Syntax.Core.Pure.right pure) index
        (Nat.lt_of_succ_lt_succ bound) value _

theorem cases_pure {context : Syntax.Core.Ctx} {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {result : Syntax.Type.Ty}
    {tree : Syntax.Core.Val context (.data children fields sort)}
    {arms : Term.Arms result context (Term.parts fields (.data children fields) sort)}
    (pure : Syntax.Core.Pure (Term.cases tree arms)) :
    arms.admitted = true ∧ Syntax.Core.Pure tree :=
  ⟨(Term.Arms.select_pure arms _ pure).1,
    Syntax.Core.Pure.right (Term.Arms.select_pure arms _ pure).2⟩

/-- A match reads the root layer of its value. -/
theorem eval_cases (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {sort : Nat}
    {result : Syntax.Type.Ty} (tree : Syntax.Core.Val context (.data children fields sort))
    (arms : Term.Arms result context (Term.parts fields (.data children fields) sort))
    (pure : Syntax.Core.Pure (Term.cases tree arms)) (environment : Syntax.Core.Env base context) :
    (Term.cases tree arms).eval base pure environment =
      arms.denote base (cases_pure pure).1
        (Syntax.Type.Fields.closeLayer base _ fields sort
          (Tree.unroll (tree.eval base (cases_pure pure).2 environment)))
        environment := by
  have selected := Term.Arms.eval_select base arms (.unroll tree ⟨rfl⟩) pure environment
  rw [eval_unroll] at selected
  exact selected

/-- A fold over a value folds its children and applies the algebra at its root. -/
theorem eval_fold (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
    {results : List Syntax.Type.Ty} {sort : Nat}
    (algebra : Syntax.Core.Val context (Syntax.Type.Ty.algebra fields results))
    (tree : Syntax.Core.Val context (.data children fields sort))
    (pure : Syntax.Core.Pure (Syntax.Core.Phrase.fold algebra tree ⟨rfl⟩))
    (environment : Syntax.Core.Env base context) :
    (Syntax.Core.Phrase.fold algebra tree ⟨rfl⟩).eval base pure environment =
      Tree.fold
        (fun sort layer =>
          Syntax.Type.Fields.algebraAt base (fun child => results.getD child .unit) fields
            (fun child => results.getD child .unit)
            (algebra.eval base (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) environment)
            sort
            (Syntax.Type.Fields.closeLayer base (fun child => results.getD child .unit) fields sort
              layer))
        (tree.eval base (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) environment) := by
  simp only [phrase_eval]

end RePPL.Ch.Surface.Derived.Declared.Law
