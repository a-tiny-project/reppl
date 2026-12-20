module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Surface.Derived.Declared.Law
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# Reducing a value

`reduce` rewrites a value to one that evaluates the same and is smaller to
read: an applied function is its body at the argument, a projection of a pair
is the component, a match on an injection is its arm, an unrolled roll is the
layer, a list's fold at an empty or a nonempty list is the algebra at that
layer, and a sum or product of reals drops a zero or a one. Each step is a
`Reduced`: the value it gives, with the proofs that purity and evaluation are
kept. `reduce` composes steps, so its answer needs no proof by the caller.

Evaluation is kept at every base whose reals satisfy the unit laws
(`Base.Unital`). `fuel` bounds the steps; a value that outlasts it is returned
as far as it was reduced.
-/

namespace RePPL.Ch.Surface.Derived.Reduce

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open Probability

variable {context : Ctx} {ty : Ty}

/-- The unit laws of a base's reals at the rationals zero and one. -/
structure _root_.RePPL.Ch.Syntax.Core.Base.Unital (base : Base) : Prop where
  zero_add (x : base.real) : base.add (base.rat 0) x = x
  add_zero (x : base.real) : base.add x (base.rat 0) = x
  one_mul (x : base.real) : base.mul (base.rat 1) x = x
  mul_one (x : base.real) : base.mul x (base.rat 1) = x
  zero_mul (x : base.real) : base.mul (base.rat 0) x = base.rat 0
  mul_zero (x : base.real) : base.mul x (base.rat 0) = base.rat 0

/-- A value reduced: a value that is pure where the first is, and evaluates as
it does at every base with the unit laws. -/
structure Reduced (value : Val context ty) where
  result : Val context ty
  pure : Pure value → Pure result
  eval : ∀ (base : Base) (_ : base.Unital) (held : Pure value) (environment : Env base context),
    result.eval base (pure held) environment = value.eval base held environment

def Reduced.refl (value : Val context ty) : Reduced value := ⟨value, id, fun _ _ _ _ => rfl⟩

def Reduced.trans {value : Val context ty} (first : Reduced value) (next : Reduced first.result) :
    Reduced value where
  result := next.result
  pure held := next.pure (first.pure held)
  eval base unital held environment :=
    (next.eval base unital (first.pure held) environment).trans (first.eval base unital held environment)

theorem eval_instantiate (base : Base) {argument result : Ty}
    (body : Val (argument :: context) result) (value : Val context argument)
    (environment : Env base context) (bodyPure : Pure body) (valuePure : Pure value)
    (instantiatedPure : Pure (body.instantiate value)) :
    (body.instantiate value).eval base instantiatedPure environment =
      body.eval base bodyPure (value.eval base valuePure environment, environment) := by
  have agrees : Substitution.Agrees base (Substitution.single value)
      (value.eval base valuePure environment, environment) environment := by
    intro ty boundVar _
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        exact (by intro _; simp only [phrase_eval] : ∀ evidence : Pure (Val.var boundVar),
            Phrase.eval base (Val.var boundVar) evidence environment =
              boundVar.get base environment)
          _
  have substituted := Phrase.eval_subst base body (Substitution.single value) _ environment
    agrees bodyPure instantiatedPure
  simp only [JDen.Agree] at substituted
  exact substituted

theorem instantiate_pure {argument result : Ty} {body : Val (argument :: context) result}
    {value : Val context argument} (bodyPure : Pure body) (valuePure : Pure value) :
    Pure (body.instantiate value) :=
  Phrase.admitted_subst body (Substitution.Admits.single (fun _ => valuePure)) bodyPure

def Reduced.pair {left right : Ty} {first : Val context left} {second : Val context right}
    (a : Reduced first) (b : Reduced second) : Reduced (Phrase.pair first second) where
  result := .pair a.result b.result
  pure held := Bool.and_eq_true_iff.mpr ⟨a.pure (Pure.left held), b.pure (Pure.right held)⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.left held) environment, b.eval base unital (Pure.right held) environment]

def Reduced.projectFirst {left right : Ty} {child : Val context (.product left right)}
    (a : Reduced child) : Reduced (Phrase.projectFirst child) where
  result := .projectFirst a.result
  pure held := Bool.and_eq_true_iff.mpr ⟨Pure.left held,
    Bool.and_eq_true_iff.mpr ⟨Pure.left (Pure.right held), a.pure (Pure.right (Pure.right held))⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.right (Pure.right held)) environment]

def Reduced.projectSecond {left right : Ty} {child : Val context (.product left right)}
    (a : Reduced child) : Reduced (Phrase.projectSecond child) where
  result := .projectSecond a.result
  pure held := Bool.and_eq_true_iff.mpr ⟨Pure.left held,
    Bool.and_eq_true_iff.mpr ⟨Pure.left (Pure.right held), a.pure (Pure.right (Pure.right held))⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.right (Pure.right held)) environment]

def Reduced.first {left right : Ty} {first : Val context left} {second : Val context right} :
    Reduced (Phrase.projectFirst (Phrase.pair first second)) where
  result := first
  pure held := Pure.left (Pure.right (Pure.right held))
  eval base unital held environment := by
    simp only [phrase_eval]

def Reduced.second {left right : Ty} {first : Val context left} {second : Val context right} :
    Reduced (Phrase.projectSecond (Phrase.pair first second)) where
  result := second
  pure held := Pure.right (Pure.right (Pure.right held))
  eval base unital held environment := by
    simp only [phrase_eval]

def Reduced.inl {left right : Ty} {child : Val context left} (a : Reduced child) :
    Reduced (Phrase.inl (right := right) child) where
  result := .inl a.result
  pure held := Bool.and_eq_true_iff.mpr ⟨Pure.left held,
    Bool.and_eq_true_iff.mpr ⟨Pure.left (Pure.right held), a.pure (Pure.right (Pure.right held))⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.right (Pure.right held)) environment]

def Reduced.inr {left right : Ty} {child : Val context right} (a : Reduced child) :
    Reduced (Phrase.inr (left := left) child) where
  result := .inr a.result
  pure held := Bool.and_eq_true_iff.mpr ⟨Pure.left held,
    Bool.and_eq_true_iff.mpr ⟨Pure.left (Pure.right held), a.pure (Pure.right (Pure.right held))⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.right (Pure.right held)) environment]

def Reduced.lam {argument result : Ty} {body : Val (argument :: context) result}
    (a : Reduced body) : Reduced (Phrase.lam body) where
  result := .lam a.result
  pure held := Bool.and_eq_true_iff.mpr ⟨Pure.left held,
    Bool.and_eq_true_iff.mpr ⟨Pure.left (Pure.right held), a.pure (Pure.right (Pure.right held))⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    funext value
    rw [a.eval base unital (Pure.right (Pure.right held))]

def Reduced.app {argument result : Ty} {function : Val context (.arrow argument result)}
    {value : Val context argument} (a : Reduced function) (b : Reduced value) :
    Reduced (Phrase.app function value) where
  result := .app a.result b.result
  pure held := Bool.and_eq_true_iff.mpr ⟨a.pure (Pure.left held), b.pure (Pure.right held)⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.left held) environment, b.eval base unital (Pure.right held) environment]

def Reduced.binary {left right result : Ty} (op : BinaryOp left right result)
    {first : Val context left} {second : Val context right}
    (a : Reduced first) (b : Reduced second) : Reduced (Phrase.binary op first second) where
  result := .binary op a.result b.result
  pure held := Bool.and_eq_true_iff.mpr ⟨a.pure (Pure.left held), b.pure (Pure.right held)⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.left held) environment, b.eval base unital (Pure.right held) environment]

def Reduced.cases {left right result : Ty} {scrutinee : Val context (.sum left right)}
    {first : Val (left :: context) result} {second : Val (right :: context) result}
    (s : Reduced scrutinee) (a : Reduced first) (b : Reduced second) :
    Reduced (Phrase.valueSumCases scrutinee first second) where
  result := .valueSumCases s.result a.result b.result
  pure held := Bool.and_eq_true_iff.mpr ⟨s.pure (Pure.left held),
    Bool.and_eq_true_iff.mpr ⟨a.pure (Pure.left (Pure.right held)), b.pure (Pure.right (Pure.right held))⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [s.eval base unital (Pure.left held) environment]
    cases scrutinee.eval base (Pure.left held) environment with
    | inl value => exact a.eval base unital (Pure.left (Pure.right held)) (value, environment)
    | inr value => exact b.eval base unital (Pure.right (Pure.right held)) (value, environment)

def Reduced.beta {argument result : Ty} {body : Val (argument :: context) result}
    {value : Val context argument} : Reduced (Phrase.app (Phrase.lam body) value) where
  result := body.instantiate value
  pure held := instantiate_pure (Pure.right (Pure.right (Pure.left held))) (Pure.right held)
  eval base _ held environment := Phrase.eval_beta base body value environment held _

def Reduced.caseLeft {left right result : Ty} {value : Val context left}
    {first : Val (left :: context) result} {second : Val (right :: context) result} :
    Reduced (Phrase.valueSumCases (Phrase.inl value) first second) where
  result := first.instantiate value
  pure held := instantiate_pure (Pure.left (Pure.right held)) (Pure.right (Pure.right (Pure.left held)))
  eval base unital held environment := by
    rw [eval_instantiate base first value environment (Pure.left (Pure.right held))
      (Pure.right (Pure.right (Pure.left held)))]
    simp only [phrase_eval]

def Reduced.caseRight {left right result : Ty} {value : Val context right}
    {first : Val (left :: context) result} {second : Val (right :: context) result} :
    Reduced (Phrase.valueSumCases (Phrase.inr value) first second) where
  result := second.instantiate value
  pure held := instantiate_pure (Pure.right (Pure.right held)) (Pure.right (Pure.right (Pure.left held)))
  eval base unital held environment := by
    rw [eval_instantiate base second value environment (Pure.right (Pure.right held))
      (Pure.right (Pure.right (Pure.left held)))]
    simp only [phrase_eval]

def Reduced.roll {children : Children} {fields : Fields children} {sort : Nat}
    {child : Val context (Ty.layer children fields sort)} (a : Reduced child) :
    Reduced (Phrase.roll child) where
  result := .roll a.result
  pure held := Bool.and_eq_true_iff.mpr ⟨Pure.left held, a.pure (Pure.right held)⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.right held) environment]

def Reduced.unroll {children : Children} {fields : Fields children} {sort : Nat} {layer : Ty}
    {child : Val context (.data children fields sort)} (a : Reduced child)
    (same : PLift (Ty.layer children fields sort = layer)) :
    Reduced (Phrase.unroll child same) where
  result := .unroll a.result same
  pure held := Bool.and_eq_true_iff.mpr ⟨Pure.left held, a.pure (Pure.right held)⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.right held) environment]

def Reduced.fold {children : Children} {fields : Fields children} {results : List Ty}
    {sort : Nat} {result : Ty} {algebra : Val context (Ty.algebra fields results)}
    {tree : Val context (.data children fields sort)} (a : Reduced algebra) (b : Reduced tree)
    (same : PLift (results.getD sort .unit = result)) :
    Reduced (Phrase.fold algebra tree same) where
  result := .fold a.result b.result same
  pure held := Bool.and_eq_true_iff.mpr ⟨Pure.left held,
    Bool.and_eq_true_iff.mpr ⟨a.pure (Pure.left (Pure.right held)), b.pure (Pure.right (Pure.right held))⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital (Pure.left (Pure.right held)) environment,
      b.eval base unital (Pure.right (Pure.right held)) environment]

def Reduced.unrollRoll {children : Children} {fields : Fields children} {sort : Nat}
    {child : Val context (Ty.layer children fields sort)} :
    Reduced (Phrase.unroll (Phrase.roll child) ⟨rfl⟩) where
  result := child
  pure held := Pure.right (Pure.right held)
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [Tree.unroll_roll]
    exact (RePPL.Ch.Surface.Derived.Declared.Law.Fields.closeLayer_openLayer base _ fields sort _).symm

def Reduced.foldNil {element result : Ty}
    {algebra : Val context (.arrow (.sum .unit (.product element result)) result)}
    {last : Val context .unit} :
    Reduced (Phrase.fold (children := Ty.list.children) (fields := Ty.list.fields element)
      (results := [result]) (sort := 0) algebra (Phrase.roll (Phrase.inl last)) ⟨rfl⟩) where
  result := .app algebra (.inl last)
  pure held := by
    have layer := Pure.right (Pure.right (Pure.right held))
    have cellTotal : (Ty.product element (.list element)).total = true := Pure.left (Pure.right layer)
    have elementTotal : element.total = true := Pure.left cellTotal
    have resultTotal : result.total = true := Pure.left held
    have total : (Ty.product element result).total = true :=
      Bool.and_eq_true_iff.mpr ⟨elementTotal, resultTotal⟩
    exact Bool.and_eq_true_iff.mpr ⟨Pure.left (Pure.right held),
      Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨total, Pure.right (Pure.right layer)⟩⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rfl

def Reduced.foldCons {element result : Ty}
    {algebra : Val context (.arrow (.sum .unit (.product element result)) result)}
    {cell : Val context (.product element (.list element))} :
    Reduced (Phrase.fold (children := Ty.list.children) (fields := Ty.list.fields element)
      (results := [result]) (sort := 0) algebra (Phrase.roll (Phrase.inr cell)) ⟨rfl⟩) where
  result := .app algebra (.inr (.pair (.projectFirst cell)
    (Phrase.fold (children := Ty.list.children) (fields := Ty.list.fields element)
      (results := [result]) (sort := 0) algebra (.projectSecond cell) ⟨rfl⟩)))
  pure held := by
    have layer := Pure.right (Pure.right (Pure.right held))
    have unitTotal : Ty.unit.total = true := rfl
    have cellTotal : (Ty.product element (.list element)).total = true := Pure.left (Pure.right layer)
    have elementTotal : element.total = true := Pure.left cellTotal
    have listTotal : (Ty.list element).total = true := Pure.right cellTotal
    have resultTotal : result.total = true := Pure.left held
    have algebraPure := Pure.left (Pure.right held)
    have cellPure := Pure.right (Pure.right layer)
    have total : (Ty.product element result).total = true :=
      Bool.and_eq_true_iff.mpr ⟨elementTotal, resultTotal⟩
    have firstPure : Syntax.Core.Pure (Phrase.projectFirst cell) :=
      Bool.and_eq_true_iff.mpr ⟨elementTotal, Bool.and_eq_true_iff.mpr ⟨listTotal, cellPure⟩⟩
    have secondPure : Syntax.Core.Pure (Phrase.projectSecond cell) :=
      Bool.and_eq_true_iff.mpr ⟨elementTotal, Bool.and_eq_true_iff.mpr ⟨listTotal, cellPure⟩⟩
    have foldPure : Syntax.Core.Pure (Phrase.fold (children := Ty.list.children)
        (fields := Ty.list.fields element) (results := [result]) (sort := 0) algebra
        (.projectSecond cell) ⟨rfl⟩) :=
      Bool.and_eq_true_iff.mpr ⟨resultTotal, Bool.and_eq_true_iff.mpr ⟨algebraPure, secondPure⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨algebraPure,
      Bool.and_eq_true_iff.mpr ⟨unitTotal, Bool.and_eq_true_iff.mpr ⟨total,
        Bool.and_eq_true_iff.mpr ⟨firstPure, foldPure⟩⟩⟩⟩
  eval base unital held environment := by
    simp only [phrase_eval]
    rfl

/-- The rational a value is, where it is a real literal. -/
def rat? : Val context ty → Option Rat
  | .literal form value => form.rat? value
  | _ => none

theorem eval_of_rat? (base : Base) {d : Domain} {value : Val context (.real d)} {q : Rat}
    (found : rat? value = some q) (held : Pure value) (environment : Env base context) :
    (value.eval base held environment).val = base.rat q := by
  unfold rat? at found
  split at found
  · next form literal =>
    cases form with
    | real =>
      cases Option.some.inj found
      simp only [phrase_eval]
      rfl
  · cases found

def Reduced.unary {argument result : Ty} (op : UnaryOp argument result)
    {child : Val context argument} (a : Reduced child) : Reduced (Phrase.unary op child) where
  result := .unary op a.result
  pure held := a.pure held
  eval base unital held environment := by
    simp only [phrase_eval]
    rw [a.eval base unital held environment]

def Reduced.zeroAdd {d e : Domain} (row : Domain.addRow d e = some e)
    {first : Val context (.real d)} {second : Val context (.real e)}
    (zero : rat? first = some 0) : Reduced (Phrase.binary (.add row) first second) where
  result := second
  pure held := Pure.right held
  eval base unital held environment := by
    simp only [phrase_eval]
    exact Subtype.ext ((congrArg (fun x => base.add x _)
      (eval_of_rat? base zero (Pure.left held) environment)).trans (unital.zero_add _)).symm

def Reduced.addZero {d e : Domain} (row : Domain.addRow d e = some d)
    {first : Val context (.real d)} {second : Val context (.real e)}
    (zero : rat? second = some 0) : Reduced (Phrase.binary (.add row) first second) where
  result := first
  pure held := Pure.left held
  eval base unital held environment := by
    simp only [phrase_eval]
    exact Subtype.ext ((congrArg (fun x => base.add _ x)
      (eval_of_rat? base zero (Pure.right held) environment)).trans (unital.add_zero _)).symm

def Reduced.oneMul {d e : Domain} (row : Domain.mulRow d e = some e)
    {first : Val context (.real d)} {second : Val context (.real e)}
    (one : rat? first = some 1) : Reduced (Phrase.binary (.mul row) first second) where
  result := second
  pure held := Pure.right held
  eval base unital held environment := by
    simp only [phrase_eval]
    exact Subtype.ext ((congrArg (fun x => base.mul x _)
      (eval_of_rat? base one (Pure.left held) environment)).trans (unital.one_mul _)).symm

def Reduced.mulOne {d e : Domain} (row : Domain.mulRow d e = some d)
    {first : Val context (.real d)} {second : Val context (.real e)}
    (one : rat? second = some 1) : Reduced (Phrase.binary (.mul row) first second) where
  result := first
  pure held := Pure.left held
  eval base unital held environment := by
    simp only [phrase_eval]
    exact Subtype.ext ((congrArg (fun x => base.mul _ x)
      (eval_of_rat? base one (Pure.right held) environment)).trans (unital.mul_one _)).symm

def Reduced.zeroMul {d e r : Domain} (row : Domain.mulRow d e = some r)
    {first : Val context (.real d)} {second : Val context (.real e)}
    (zero : rat? first = some 0) (holds : r.HoldsRat 0 = true) :
    Reduced (Phrase.binary (.mul row) first second) where
  result := Phrase.rat r ⟨0, holds⟩
  pure _ := rfl
  eval base unital held environment := by
    simp only [phrase_eval]
    exact Subtype.ext ((congrArg (fun x => base.mul x _)
      (eval_of_rat? base zero (Pure.left held) environment)).trans (unital.zero_mul _)).symm

def Reduced.mulZero {d e r : Domain} (row : Domain.mulRow d e = some r)
    {first : Val context (.real d)} {second : Val context (.real e)}
    (zero : rat? second = some 0) (holds : r.HoldsRat 0 = true) :
    Reduced (Phrase.binary (.mul row) first second) where
  result := Phrase.rat r ⟨0, holds⟩
  pure _ := rfl
  eval base unital held environment := by
    simp only [phrase_eval]
    exact Subtype.ext ((congrArg (fun x => base.mul _ x)
      (eval_of_rat? base zero (Pure.right held) environment)).trans (unital.mul_zero _)).symm

def headAdd {d e r : Domain} (row : Domain.addRow d e = some r) (first : Val context (.real d))
    (second : Val context (.real e)) : Reduced (Phrase.binary (.add row) first second) :=
  if zero : rat? first = some 0 ∧ e = r then
    match r, zero.2, row with
    | _, rfl, row => Reduced.zeroAdd row zero.1
  else if zero : rat? second = some 0 ∧ d = r then
    match r, zero.2, row with
    | _, rfl, row => Reduced.addZero row zero.1
  else .refl _

def headMul {d e r : Domain} (row : Domain.mulRow d e = some r) (first : Val context (.real d))
    (second : Val context (.real e)) : Reduced (Phrase.binary (.mul row) first second) :=
  if zero : rat? first = some 0 ∧ r.HoldsRat 0 = true then Reduced.zeroMul row zero.1 zero.2
  else if zero : rat? second = some 0 ∧ r.HoldsRat 0 = true then Reduced.mulZero row zero.1 zero.2
  else if one : rat? first = some 1 ∧ e = r then
    match r, one.2, row with
    | _, rfl, row => Reduced.oneMul row one.1
  else if one : rat? second = some 1 ∧ d = r then
    match r, one.2, row with
    | _, rfl, row => Reduced.mulOne row one.1
  else .refl _

def headBinary : {left right result : Ty} → (op : BinaryOp left right result) →
    (first : Val context left) → (second : Val context right) →
    Reduced (Phrase.binary op first second)
  | _, _, _, .add row, first, second => headAdd row first second
  | _, _, _, .mul row, first, second => headMul row first second
  | _, _, _, op, first, second => .refl (.binary op first second)

def headFirst {left right : Ty} : (child : Val context (.product left right)) →
    Reduced (Phrase.projectFirst child)
  | .pair _ _ => Reduced.first
  | child => .refl (.projectFirst child)

def headSecond {left right : Ty} : (child : Val context (.product left right)) →
    Reduced (Phrase.projectSecond child)
  | .pair _ _ => Reduced.second
  | child => .refl (.projectSecond child)

def headApp (again : {context : Ctx} → {ty : Ty} → (value : Val context ty) → Reduced value)
    {argument result : Ty} : (function : Val context (.arrow argument result)) →
    (value : Val context argument) → Reduced (Phrase.app function value)
  | .lam body, value => Reduced.beta.trans (again (body.instantiate value))
  | function, value => .refl (.app function value)

def headCases (again : {context : Ctx} → {ty : Ty} → (value : Val context ty) → Reduced value)
    {left right result : Ty} : (scrutinee : Val context (.sum left right)) →
    (first : Val (left :: context) result) → (second : Val (right :: context) result) →
    Reduced (Phrase.valueSumCases scrutinee first second)
  | .inl value, first, _ => Reduced.caseLeft.trans (again (first.instantiate value))
  | .inr value, _, second => Reduced.caseRight.trans (again (second.instantiate value))
  | scrutinee, first, second => Reduced.cases (.refl scrutinee) (again first) (again second)

def headUnroll {children : Children} {fields : Fields children} {sort : Nat} :
    {layer : Ty} → (child : Val context (.data children fields sort)) →
    (same : PLift (Ty.layer children fields sort = layer)) → Reduced (Phrase.unroll child same)
  | _, .roll _, ⟨rfl⟩ => Reduced.unrollRoll
  | _, child, same => .refl (.unroll child same)

def foldLayer (again : {context : Ctx} → {ty : Ty} → (value : Val context ty) → Reduced value)
    {element result : Ty}
    (algebra : Val context (.arrow (.sum .unit (.product element result)) result)) :
    (layer : Val context (.sum .unit (.product element (.list element)))) →
    Reduced (Phrase.fold (children := Ty.list.children) (fields := Ty.list.fields element)
      (results := [result]) (sort := 0) algebra (Phrase.roll layer) ⟨rfl⟩)
  | .inl _ => Reduced.foldNil.trans (again _)
  | .inr _ => Reduced.foldCons.trans (again _)
  | layer => .refl (Phrase.fold (children := Ty.list.children) (fields := Ty.list.fields element)
      (results := [result]) (sort := 0) algebra (Phrase.roll layer) ⟨rfl⟩)

def headFoldList (again : {context : Ctx} → {ty : Ty} → (value : Val context ty) → Reduced value)
    {element result : Ty}
    (algebra : Val context (.arrow (.sum .unit (.product element result)) result)) :
    (tree : Val context (.data Ty.list.children (Ty.list.fields element) 0)) →
    Reduced (Phrase.fold (children := Ty.list.children) (fields := Ty.list.fields element)
      (results := [result]) (sort := 0) algebra tree ⟨rfl⟩)
  | .roll layer => foldLayer again algebra layer
  | tree => .refl (Phrase.fold (children := Ty.list.children) (fields := Ty.list.fields element)
      (results := [result]) (sort := 0) algebra tree ⟨rfl⟩)

def headFold (again : {context : Ctx} → {ty : Ty} → (value : Val context ty) → Reduced value) :
    {children : Children} → {fields : Fields children} → {results : List Ty} → {sort : Nat} →
    {result : Ty} → (algebra : Val context (Ty.algebra fields results)) →
    (tree : Val context (.data children fields sort)) →
    (same : PLift (results.getD sort .unit = result)) → Reduced (Phrase.fold algebra tree same)
  | [[[], [0]]], .cons (.cons .unit (.cons element .nil)) .nil, [result], 0, _, algebra, tree, ⟨rfl⟩ =>
      headFoldList again (element := element) (result := result) algebra tree
  | _, _, _, _, _, algebra, tree, same => .refl (.fold algebra tree same)

/-- A value of a product as a pair: itself where it is one, and the pair of
its projections otherwise. -/
def paired {left right : Ty} : (value : Val context (.product left right)) → Reduced value
  | .pair first second => .refl (.pair first second)
  | value =>
      { result := .pair (.projectFirst value) (.projectSecond value)
        pure := fun held =>
          have total := value.admitted_total held
          have each : Syntax.Core.Pure (Phrase.projectFirst value) :=
            Bool.and_eq_true_iff.mpr ⟨Pure.left total,
              Bool.and_eq_true_iff.mpr ⟨Pure.right total, held⟩⟩
          Bool.and_eq_true_iff.mpr ⟨each, each⟩
        eval := fun base _ held environment => by
          simp only [phrase_eval]
          rfl }

/-- A value reduced, in at most `fuel` nested steps. -/
def reduce : (fuel : Nat) → {context : Ctx} → {ty : Ty} → (value : Val context ty) → Reduced value
  | 0, _, _, value => .refl value
  | fuel + 1, _, _, .pair first second => .pair (reduce fuel first) (reduce fuel second)
  | fuel + 1, _, _, .projectFirst child =>
      let inner := reduce fuel child
      (Reduced.projectFirst inner).trans (headFirst inner.result)
  | fuel + 1, _, _, .projectSecond child =>
      let inner := reduce fuel child
      (Reduced.projectSecond inner).trans (headSecond inner.result)
  | fuel + 1, _, _, .inl child => .inl (reduce fuel child)
  | fuel + 1, _, _, .inr child => .inr (reduce fuel child)
  | fuel + 1, _, _, .lam body => .lam (reduce fuel body)
  | fuel + 1, _, _, .app function value =>
      let first := reduce fuel function
      let second := reduce fuel value
      (Reduced.app first second).trans (headApp (reduce fuel) first.result second.result)
  | fuel + 1, _, _, .binary op first second =>
      let left := reduce fuel first
      let right := reduce fuel second
      (Reduced.binary op left right).trans (headBinary op left.result right.result)
  | fuel + 1, _, _, .unary op child => .unary op (reduce fuel child)
  | fuel + 1, _, _, .valueSumCases scrutinee first second =>
      let inner := reduce fuel scrutinee
      (Reduced.cases inner (.refl first) (.refl second)).trans
        (headCases (reduce fuel) inner.result first second)
  | fuel + 1, _, _, .roll child => .roll (reduce fuel child)
  | fuel + 1, _, _, .unroll child same =>
      let inner := reduce fuel child
      (Reduced.unroll inner same).trans (headUnroll inner.result same)
  | fuel + 1, _, _, .fold algebra tree same =>
      let first := reduce fuel algebra
      let second := reduce fuel tree
      (Reduced.fold first second same).trans (headFold (reduce fuel) first.result second.result same)
  | _ + 1, _, _, value => .refl value

end RePPL.Ch.Surface.Derived.Reduce

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
