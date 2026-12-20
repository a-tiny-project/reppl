module

public import RePPL.Ch.Syntax.Countable
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# First-order types

The Church types whose values have concrete measurable carriers, as syntax:
the family and its inversions. Deciding it reads no measure, so the surface
decides it with the core's decision, and the carriers' spaces sit in
`Semantics.Carrier` over it.
-/

namespace RePPL.Ch.Syntax.FirstOrder
mutual
/-- Evidence that a `λCh` type represents concrete data (such as numbers,
Booleans, vectors, lists, or countable-key lookup tables) that carries a
standard measurable space, so a model returning this type defines an ordinary
measure and can cross the native execution boundary.

`FirstOrder ty` is a proposition built structurally from the `λCh` type `ty`.
It admits base scalars, products, sums, finite tensors, declared finite trees,
and tables (`arrow key result`) whose keys satisfy `Core.Key`. Arbitrary
higher-order functions and suspended thunks have no constructor here. This
evidence selects the measurable carrier (`FirstOrder.space`) used when reading a
program's law as a `Measure`. -/
inductive _root_.RePPL.Ch.Syntax.FirstOrder : Type.Ty → Prop where
  | unit : FirstOrder (ty% Unit)
  | bool : FirstOrder (ty% 𝔹)
  | atom : FirstOrder (ty% String)
  | nat : FirstOrder (ty% ℕ)
  | real (domain : Type.Domain) : FirstOrder (.real domain)
  | index (shape : Type.Shape) : FirstOrder (ty% Fin shape)
  | product {left right : Type.Ty} : FirstOrder left → FirstOrder right →
      FirstOrder (ty% left × right)
  | sum {left right : Type.Ty} : FirstOrder left → FirstOrder right →
      FirstOrder (ty% left ⊕ right)
  | tensor (shape : Type.Shape) {element : Type.Ty} : FirstOrder element →
      FirstOrder (ty% element^shape)
  /-- Countable-key tables carry the coordinate-generated sigma algebra over
  their result's space. -/
  | memo {key result : Type.Ty} : Core.Key key → FirstOrder result → FirstOrder (ty% key → result)
  | data {children : Type.Children} {fields : Type.Fields children} (sort : Nat) :
      FirstOrderFields fields → FirstOrder (.data children fields sort)
/-- Every field of every sort of a declaration is first order. -/
inductive FirstOrderFields : {children : Type.Children} → Type.Fields children → Prop where
  | nil : FirstOrderFields .nil
  | cons {ctors : List (List Nat)} {rest : Type.Children} {head : Type.FieldList ctors} {tail : Type.Fields rest} :
      FirstOrderFieldList head → FirstOrderFields tail → FirstOrderFields (.cons head tail)
/-- Every constructor's field is first order. -/
inductive FirstOrderFieldList : {ctors : List (List Nat)} → Type.FieldList ctors → Prop where
  | nil : FirstOrderFieldList .nil
  | cons {children : List Nat} {rest : List (List Nat)} {field : Type.Ty} {tail : Type.FieldList rest} :
      FirstOrder field → FirstOrderFieldList tail →
        FirstOrderFieldList (.cons (children := children) field tail)
end

attribute [class] FirstOrder

theorem FirstOrderFields.head {ctors : List (List Nat)} {rest : Type.Children}
    {head : Type.FieldList ctors} {tail : Type.Fields rest}
    (evidence : FirstOrderFields (.cons head tail)) : FirstOrderFieldList head := by
  cases evidence; assumption

theorem FirstOrderFields.tail {ctors : List (List Nat)} {rest : Type.Children}
    {head : Type.FieldList ctors} {tail : Type.Fields rest}
    (evidence : FirstOrderFields (.cons head tail)) : FirstOrderFields tail := by
  cases evidence; assumption

theorem FirstOrderFieldList.head {children : List Nat} {rest : List (List Nat)} {field : Type.Ty}
    {tail : Type.FieldList rest}
    (evidence : FirstOrderFieldList (.cons (children := children) field tail)) :
    FirstOrder field := by
  cases evidence; assumption

theorem FirstOrderFieldList.tail {children : List Nat} {rest : List (List Nat)} {field : Type.Ty}
    {tail : Type.FieldList rest}
    (evidence : FirstOrderFieldList (.cons (children := children) field tail)) :
    FirstOrderFieldList tail := by
  cases evidence; assumption

private theorem firstOrder_children (child : Nat → Type.Ty)
    (evidence : ∀ sort, FirstOrder (child sort)) (head : Nat) (rest : List Nat) :
    FirstOrder (Type.Ty.children child head rest) := by
  induction rest generalizing head with
  | nil => exact evidence head
  | cons next rest ih => exact .product (evidence head) (ih next)

private theorem firstOrder_part (child : Nat → Type.Ty) (children : List Nat) {field : Type.Ty}
    (childEvidence : ∀ sort, FirstOrder (child sort)) (fieldEvidence : FirstOrder field) :
    FirstOrder (Type.Ty.part child children field) := by
  cases children with
  | nil => exact fieldEvidence
  | cons head rest =>
      exact .product fieldEvidence (firstOrder_children child childEvidence head rest)

private def firstOrderAlgebra :
    Type.Fold.TyFold.Algebra (fun _ => True)
      (fun fields => FirstOrderFields fields → (sort : Nat) → FirstOrderFieldList (fields.at sort))
      (fun fields =>
        ∀ (child : Nat → Type.Ty),
          (∀ sort, FirstOrder (child sort)) →
            FirstOrderFieldList fields →
            FirstOrder (Type.Ty.sumOf (fields.parts child))) where
  unit := trivial
  bool := trivial
  atom := trivial
  nat := trivial
  real := fun _ => trivial
  index := fun _ => trivial
  product := fun _ _ _ _ => trivial
  sum := fun _ _ _ _ => trivial
  arrow := fun _ _ _ _ => trivial
  tensor := fun _ _ _ => trivial
  thunk := fun _ _ _ => trivial
  data := fun _ _ _ _ => trivial
  fieldsNil := fun _ _ => .nil
  fieldsCons := fun _ _ _ rest evidence sort => by
    cases sort with
    | zero => exact evidence.head
    | succ sort => exact rest evidence.tail sort
  listNil := fun _ _ _ => .index [0]
  listCons := fun {kids _} field tail _ rest child childEvidence evidence => by
    cases tail with
    | nil => exact firstOrder_part child kids childEvidence evidence.head
    | cons next tail =>
        exact .sum (firstOrder_part child kids childEvidence evidence.head)
          (rest child childEvidence evidence.tail)

theorem FirstOrderFields.at {children : Type.Children} {fields : Type.Fields children}
    (evidence : FirstOrderFields fields) (sort : Nat) : FirstOrderFieldList (fields.at sort) :=
  Type.Fold.TyFold.walkFields firstOrderAlgebra fields evidence sort

namespace FirstOrder

theorem _root_.RePPL.Ch.Syntax.FirstOrder.product_left {left right : Type.Ty}
    (evidence : FirstOrder (ty% left × right)) : FirstOrder left := by
  cases evidence; assumption

theorem _root_.RePPL.Ch.Syntax.FirstOrder.product_right {left right : Type.Ty}
    (evidence : FirstOrder (ty% left × right)) : FirstOrder right := by
  cases evidence; assumption

theorem _root_.RePPL.Ch.Syntax.FirstOrder.sum_left {left right : Type.Ty}
    (evidence : FirstOrder (ty% left ⊕ right)) : FirstOrder left := by
  cases evidence; assumption

theorem _root_.RePPL.Ch.Syntax.FirstOrder.sum_right {left right : Type.Ty}
    (evidence : FirstOrder (ty% left ⊕ right)) : FirstOrder right := by
  cases evidence; assumption

/-- The element carrier of a first-order tensor. It is public because the
continuous graph reads it off the result evidence a `vmap` is given. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.tensor_element {shape : Type.Shape}
    {element : Type.Ty} (evidence : FirstOrder (ty% element^shape)) : FirstOrder element := by
  cases evidence; assumption

/-- The result carrier of a first-order table. -/
theorem _root_.RePPL.Ch.Syntax.FirstOrder.memo_result {key result : Type.Ty}
    (evidence : FirstOrder (ty% key → result)) : FirstOrder result := by
  cases evidence; assumption

/-- The fields of a first-order declaration. -/
theorem _root_.RePPL.Ch.Syntax.FirstOrder.data_fields {children : Type.Children}
    {fields : Type.Fields children} {sort : Nat}
    (evidence : FirstOrder (.data children fields sort)) : FirstOrderFields fields := by
  cases evidence; assumption

theorem _root_.RePPL.Ch.Syntax.FirstOrder.list {element : Type.Ty} (evidence : FirstOrder element) :
    FirstOrder (.list element) :=
  .data 0 (.cons (.cons .unit (.cons evidence .nil)) .nil)

end FirstOrder

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.UnaryOp.operand_firstOrder
    {operand result : Type.Ty} (op : Core.UnaryOp operand result) : FirstOrder operand := by
  cases op <;> first | exact .nat | exact .real _

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.UnaryOp.result_firstOrder
    {operand result : Type.Ty} (op : Core.UnaryOp operand result) : FirstOrder result := by
  cases op <;> first | exact .nat | exact .real _ | exact .sum .unit (.real _)

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.NullaryOp.firstOrder {result : Type.Ty}
    (op : Core.NullaryOp result) : FirstOrder result := by
  cases op
  · exact .real _
  · exact FirstOrder.list (.index _)

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.BinaryOp.left_firstOrder
    {left right result : Type.Ty} (op : Core.BinaryOp left right result) : FirstOrder left := by
  cases op <;> first | exact .nat | exact .real _

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.BinaryOp.right_firstOrder
    {left right result : Type.Ty} (op : Core.BinaryOp left right result) : FirstOrder right := by
  cases op <;> first | exact .nat | exact .real _

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.BinaryOp.result_firstOrder
    {left right result : Type.Ty} (op : Core.BinaryOp left right result) : FirstOrder result := by
  cases op <;> first | exact .bool | exact .nat | exact .real _

end RePPL.Ch.Syntax.FirstOrder
