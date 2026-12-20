module

import RePPL.Ch.Surface.Core
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Syntax.Declared.Command

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Declared.Term

/-- The parts of a sort's layer, one per constructor, each child typed `child`. -/
abbrev parts {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (child : Nat → Syntax.Type.Ty) (sort : Nat) : List Syntax.Type.Ty :=
  (fields.at sort).parts child

/-- The `index`th injection into a right-nested sum. -/
@[reducible] def inject {context : Syntax.Core.Ctx} :
    {types : List Syntax.Type.Ty} →
      (index : Nat) →
      index < types.length →
      Syntax.Core.Val context (types.getD index .unit) →
      Syntax.Core.Val context (Syntax.Type.Ty.sumOf types)
  | [], _, bound, _ => absurd bound (Nat.not_lt_zero _)
  | [_], 0, _, value => value
  | [_], _ + 1, bound, _ => absurd bound (by simp)
  | _ :: _ :: _, 0, _, value => .inl value
  | _ :: next :: rest, index + 1, bound, value =>
      .inr (inject (types := next :: rest) index (Nat.lt_of_succ_lt_succ bound) value)

/-- A constructor applied to its part: its field, then its children. -/
abbrev construct {context : Syntax.Core.Ctx} {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} (sort index : Nat)
    (bound : index < (parts fields (.data children fields) sort).length)
    (part : Syntax.Core.Val context
      ((parts fields (.data children fields) sort).getD index .unit)) :
    Syntax.Core.Val context (.data children fields sort) :=
  .roll (inject index bound part)

/-- One value arm per summand, each with its summand bound and the remaining
sum bound beneath the later arms. -/
inductive Arms (result : Syntax.Type.Ty) : Syntax.Core.Ctx → List Syntax.Type.Ty → Type where
  | last {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} : Syntax.Core.Val (ty :: context) result → Arms result context [ty]
  | cons {context : Syntax.Core.Ctx} {ty next : Syntax.Type.Ty} {rest : List Syntax.Type.Ty} :
      Syntax.Core.Val (ty :: context) result → Arms result (Syntax.Type.Ty.sumOf (next :: rest) :: context) (next :: rest) →
      Arms result context (ty :: next :: rest)

/-- The arm a sum's value selects. -/
def Arms.select {result : Syntax.Type.Ty} :
    {context : Syntax.Core.Ctx} →
      {types : List Syntax.Type.Ty} →
      Arms result context types →
      Syntax.Core.Val context (Syntax.Type.Ty.sumOf types) →
      Syntax.Core.Val context result
  | _, _, .last arm, value => ch% let payload := value; arm
  | _, _ :: _ :: _, .cons arm rest, value => .valueSumCases value arm (rest.select (.var .head))

/-- One computation arm per summand, as `Arms`. -/
inductive CodeArms (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty) : Syntax.Core.Ctx → List Syntax.Type.Ty → Type where
  | last {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} : Syntax.Core.Code (ty :: context) grade result →
      CodeArms grade result context [ty]
  | cons {context : Syntax.Core.Ctx} {ty next : Syntax.Type.Ty} {rest : List Syntax.Type.Ty} :
      Syntax.Core.Code (ty :: context) grade result →
      CodeArms grade result (Syntax.Type.Ty.sumOf (next :: rest) :: context) (next :: rest) →
      CodeArms grade result context (ty :: next :: rest)

def CodeArms.select {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} :
    {context : Syntax.Core.Ctx} →
      {types : List Syntax.Type.Ty} →
      CodeArms grade result context types →
      Syntax.Core.Val context (Syntax.Type.Ty.sumOf types) →
      Syntax.Core.Code context grade result
  | _, _, .last arm, value =>
      ch% do
          let payload := value
          arm
  | _, _ :: _ :: _, .cons arm rest, value => .sumCases value arm (rest.select (.var .head))

/-- A value match on a declared value. -/
def cases {context : Syntax.Core.Ctx} {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {result : Syntax.Type.Ty}
    (tree : Syntax.Core.Val context (.data children fields sort))
    (arms : Arms result context (parts fields (.data children fields) sort)) :
    Syntax.Core.Val context result :=
  arms.select (.unroll tree ⟨rfl⟩)

/-- A computation match on a declared value. -/
def casesCode {context : Syntax.Core.Ctx} {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {grade : Syntax.Type.Grade}
    {result : Syntax.Type.Ty} (tree : Syntax.Core.Val context (.data children fields sort))
    (arms : CodeArms grade result context (parts fields (.data children fields) sort)) :
    Syntax.Core.Code context grade result :=
  arms.select (.unroll tree ⟨rfl⟩)

/-- Code at either grade sequenced into code of the same grade. -/
def seq {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty} :
    (grade : Syntax.Type.Grade) →
      Syntax.Core.Code context grade first →
      Syntax.Core.Code (first :: context) grade result →
      Syntax.Core.Code context grade result
  | .prob, source, body => .bind source body
  | .sfin, source, body => .bind source body

/-- A value returned at either grade. -/
def give {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} :
    (grade : Syntax.Type.Grade) → Syntax.Core.Val context ty → Syntax.Core.Code context grade ty
  | .prob, value => ch% pure value
  | .sfin, value => ch% lift (pure value)

/-- A nonempty right-nested product: `first`, then the rest. -/
def childrenOf : Syntax.Type.Ty → List Syntax.Type.Ty → Syntax.Type.Ty
  | first, [] => first
  | first, next :: rest => .product first (childrenOf next rest)

/-- A constructor's part over children of these types: its field, then its
children, as `Ty.part` lays it out. -/
def partOf (field : Syntax.Type.Ty) : List Syntax.Type.Ty → Syntax.Type.Ty
  | [] => field
  | first :: rest => .product field (childrenOf first rest)

/-- Force each suspension of a product of children, left to right, and answer
the product of their results. -/
def forceAll {context : Syntax.Core.Ctx} (grade : Syntax.Type.Grade) :
    (first : Syntax.Type.Ty) →
      (rest : List Syntax.Type.Ty) →
      Syntax.Core.Code (childrenOf (.thunk grade first) (rest.map (.thunk grade)) :: context) grade
        (childrenOf first rest)
  | _first, [] => ch% suspension ⊢ force suspension
  | _first, next :: rest =>
      ch% suspensions ⊢
        seq grade (force suspensions.1) fun firstResult => do
          let remaining := suspensions.2
          seq grade (forceAll grade next rest) fun results =>
            give grade (firstResult, results)

/-- A part whose children are suspensions, run to the part of their results:
its field kept, and its children forced left to right. -/
def forcePart {context : Syntax.Core.Ctx} (grade : Syntax.Type.Grade) (field : Syntax.Type.Ty) :
    (results : List Syntax.Type.Ty) →
      Syntax.Core.Code (partOf field (results.map (.thunk grade)) :: context) grade
        (partOf field results)
  | [] => ch% part ⊢ give grade part
  | first :: rest =>
      ch% part ⊢ do
        let suspensions := part.2
        seq grade (forceAll grade first rest) fun results =>
          give grade (part.1, results)

/-- A computation fold's alternative at one constructor: the suspension that
forces the part's children left to right, then runs `arm` at the part of their
results. -/
def sequenced {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (field : Syntax.Type.Ty) (results : List Syntax.Type.Ty)
    (arm : Syntax.Core.Code
      (partOf field results :: partOf field (results.map (.thunk grade)) :: context) grade result) :
    Syntax.Core.Val (partOf field (results.map (.thunk grade)) :: context) (.thunk grade result) :=
  ch% thunk (seq grade (forcePart grade field results) arm)

end RePPL.Ch.Surface.Derived.Declared.Term
