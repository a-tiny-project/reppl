module
public import RePPL.Choir.Dialect
meta import Trust.Claim

public import RePPL.Choir.Dialect.Value
public import RePPL.Ch.Syntax.Type.Fold
public import RePPL.Ch.Syntax.List.Declaration

@[expose] public section

/-! The operations of recursive data, over Probability's trees.

`church.data_roll` takes a layer to a tree, `church.data_unroll` is its inverse,
and `church.data_fold` is the catamorphism that sends each node's layer, with
each child replaced by its fold, to its sort's arrow. A layer is the `Ty.layer`
value: a right-nested sum over a sort's constructors, each part a field paired
with the right-nested product of its children. `layerOpen` and `layerClose` read
that value as a `Probability.Tree.Layer` and back, so all three operations are
Probability's `roll`, `unroll` and `fold`.

These semantics hold no arena. A tree here is a finite value and rolling one
cannot fail, so arena exhaustion is the backend's answer alone, on the left of
the `sum(unit, value)` that `Choir.Signature` gives a program with a roll or a
fold. The tag, the node record and the boundary image belong to the lowering and
the boundary, and this file never sees them. -/

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Data

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

variable {carrier : Dialect.Carrier}

/-! ### One constructor's part -/

/-- The children of a constructor, with each one's value typed by `child`. -/
abbrev ChildValues (carrier : Dialect.Carrier) (child : Nat → Ty) (kids : List Nat) : Type :=
  (index : Fin kids.length) → carrier.Value (child (kids.get index))

/-- The children of a constructor as a product's components. -/
def childrenOpen (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      carrier.Value (Ty.children child head rest) →
      ChildValues carrier child (head :: rest)
  | _, [], value, ⟨0, _⟩ => value
  | _, _ :: _, value, ⟨0, _⟩ => value.1
  | _, next :: rest, value, ⟨index + 1, bound⟩ =>
      childrenOpen child next rest value.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- A product from a constructor's children. -/
def childrenClose (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      ChildValues carrier child (head :: rest) →
      carrier.Value (Ty.children child head rest)
  | _, [], values => values ⟨0, Nat.zero_lt_succ _⟩
  | _, next :: rest, values =>
      (values ⟨0, Nat.zero_lt_succ _⟩, childrenClose child next rest fun index => values index.succ)

theorem childrenOpen_close (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (values : ChildValues carrier child (head :: rest)) →
      childrenOpen child head rest (childrenClose child head rest values) = values
  | _, [], _ =>
      funext fun
        | ⟨0, _⟩ => rfl
  | _, next :: rest, values =>
      funext fun
        | ⟨0, _⟩ => rfl
        | ⟨index + 1, bound⟩ =>
            congrFun (childrenOpen_close child next rest fun index => values index.succ)
              ⟨index, Nat.lt_of_succ_lt_succ bound⟩

theorem childrenClose_open (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (value : carrier.Value (Ty.children child head rest)) →
      childrenClose child head rest (childrenOpen child head rest value) = value
  | _, [], _ => rfl
  | _, next :: rest, value => Prod.ext rfl (childrenClose_open child next rest value.2)

/-- A constructor's part as its field and its children. -/
def partOpen (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      carrier.Value (Ty.part child kids field) →
      carrier.Value field × ChildValues carrier child kids
  | [], _, value => (value, fun index => index.elim0)
  | head :: rest, _, value => (value.1, childrenOpen child head rest value.2)

/-- A constructor's part from its field and its children. -/
def partClose (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      carrier.Value field × ChildValues carrier child kids →
      carrier.Value (Ty.part child kids field)
  | [], _, value => value.1
  | head :: rest, _, value => (value.1, childrenClose child head rest value.2)

theorem partOpen_close (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      (value : carrier.Value field × ChildValues carrier child kids) →
      partOpen child kids field (partClose child kids field value) = value
  | [], _, _ => Prod.ext rfl (funext fun index => index.elim0)
  | head :: rest, _, value => Prod.ext rfl (childrenOpen_close child head rest value.2)

theorem partClose_open (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      (value : carrier.Value (Ty.part child kids field)) →
      partClose child kids field (partOpen child kids field value) = value
  | [], _, _ => rfl
  | head :: rest, _, value => Prod.ext rfl (childrenClose_open child head rest value.2)

/-! ### One sort's layer -/

/-- A layer read apart: a constructor, its field, its children. -/
abbrev Opened (carrier : Dialect.Carrier) (child : Nat → Ty) (ctors : List (List Nat))
    (list : FieldList ctors) : Type :=
  Σ ctor : Fin ctors.length,
    carrier.FieldListValue list ctor.val × ChildValues carrier child (ctors.get ctor)

/-- A later constructor's reading, one position on. -/
def sumShift {child : Nat → Ty} {kids : List Nat} {ctors : List (List Nat)} {field : Ty}
    {list : FieldList ctors} :
    Opened carrier child ctors list → Opened carrier child (kids :: ctors) (.cons field list)
  | ⟨⟨ctor, bound⟩, opened⟩ => ⟨⟨ctor + 1, Nat.succ_lt_succ bound⟩, opened⟩

/-- A right-nested sum over a sort's constructors, read apart. The empty sum is
the empty index type, which holds no value. -/
def sumOpen (child : Nat → Ty) :
    {ctors : List (List Nat)} →
      (list : FieldList ctors) →
      carrier.Value (Ty.sumOf (list.parts child)) →
      Opened carrier child ctors list
  | _, .nil, value => value.1.elim0
  | _ :: _, .cons field .nil, value => ⟨⟨0, Nat.zero_lt_succ _⟩, partOpen child _ field value⟩
  | _ :: _ :: _, .cons field (.cons next rest), value =>
      match (value : Sum _ _) with
      | .inl part => ⟨⟨0, Nat.zero_lt_succ _⟩, partOpen child _ field part⟩
      | .inr more => sumShift (sumOpen child (.cons next rest) more)

/-- A right-nested sum over a sort's constructors, from its parts. -/
def sumClose (child : Nat → Ty) :
    {ctors : List (List Nat)} →
      (list : FieldList ctors) →
      Opened carrier child ctors list →
      carrier.Value (Ty.sumOf (list.parts child))
  | _, .nil, ⟨ctor, _⟩ => ctor.elim0
  | _ :: _, .cons field .nil, ⟨⟨0, _⟩, opened⟩ => partClose child _ field opened
  | _ :: _ :: _, .cons field (.cons _ _), ⟨⟨0, _⟩, opened⟩ =>
      Sum.inl (partClose child _ field opened)
  | _ :: _ :: _, .cons _ (.cons next rest), ⟨⟨ctor + 1, bound⟩, opened⟩ =>
      Sum.inr (sumClose child (.cons next rest) ⟨⟨ctor, Nat.lt_of_succ_lt_succ bound⟩, opened⟩)

theorem sumOpen_close (child : Nat → Ty) :
    {ctors : List (List Nat)} →
      (list : FieldList ctors) →
      (opened : Opened carrier child ctors list) →
      sumOpen child list (sumClose child list opened) = opened
  | _, .nil, ⟨ctor, _⟩ => ctor.elim0
  | _ :: _, .cons field .nil, ⟨⟨0, _⟩, opened⟩ =>
      congrArg (Sigma.mk _) (partOpen_close child _ field opened)
  | _ :: _ :: _, .cons field (.cons _ _), ⟨⟨0, _⟩, opened⟩ =>
      congrArg (Sigma.mk _) (partOpen_close child _ field opened)
  | _ :: _ :: _, .cons _ (.cons next rest), ⟨⟨ctor + 1, bound⟩, opened⟩ =>
      congrArg sumShift
        (sumOpen_close child (.cons next rest) ⟨⟨ctor, Nat.lt_of_succ_lt_succ bound⟩, opened⟩)

theorem sumClose_open (child : Nat → Ty) :
    {ctors : List (List Nat)} →
      (list : FieldList ctors) →
      (value : carrier.Value (Ty.sumOf (list.parts child))) →
      sumClose child list (sumOpen child list value) = value
  | _, .nil, value => value.1.elim0
  | _ :: _, .cons field .nil, value => partClose_open child _ field value
  | kids :: later :: _, .cons field (.cons next rest), value =>
      have shift (opened : Opened carrier child (later :: _) (.cons next rest)) : sumClose child
            (.cons (children := kids) field (.cons next rest)) (sumShift opened) =
          (Sum.inr (sumClose child (.cons next rest) opened) : Sum
            (carrier.Value (Ty.part child kids field))
            (carrier.Value (Ty.sumOf ((FieldList.cons next rest).parts child)))) := by
        obtain ⟨⟨_, _⟩, _⟩ := opened
        rfl
      have bySide : (value : Sum (carrier.Value (Ty.part child kids field))
          (carrier.Value (Ty.sumOf ((FieldList.cons (children := later) next rest).parts child)))) →
          sumClose child
            (FieldList.cons (children := kids) field (.cons (children := later) next rest))
            (sumOpen child
              (FieldList.cons (children := kids) field (.cons (children := later) next rest))
              value) = value
        | .inl part => congrArg Sum.inl (partClose_open child kids field part)
        | .inr more =>
            (shift _).trans (congrArg Sum.inr (sumClose_open child (.cons next rest) more))
      bySide value

/-! ### A declaration's layer -/

/-- A sort's fields read through `Fields.at` are its fields. -/
theorem fieldListValue_at :
    {children : Children} →
      (fields : Fields children) →
      (sort ctor : Nat) →
      carrier.FieldListValue (fields.at sort) ctor =
        carrier.FieldsValue fields sort ctor
  | _, .nil, _, _ => rfl
  | _, .cons _ _, 0, _ => rfl
  | _, .cons _ tail, sort + 1, ctor => fieldListValue_at tail sort ctor

/-- A layer of a declaration at a sort, with each child's value typed by
`child`, as Probability reads one. -/
abbrev DataLayer (carrier : Dialect.Carrier) {children : Children} (fields : Fields children)
    (Child : Nat → Type) (sort : Nat) : Type :=
  Probability.Tree.Layer (Children.signature children)
    (fun sort ctor => carrier.FieldsValue fields sort ctor.val) Child sort

/-- A reading through `Fields.at` as Probability's layer. -/
def openedLayer {children : Children} {fields : Fields children} {child : Nat → Ty} {sort : Nat}
    (opened : Opened carrier child (Children.ctors children sort) (fields.at sort)) :
    DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort :=
  ⟨opened.1, cast (fieldListValue_at fields sort opened.1.val) opened.2.1, opened.2.2⟩

/-- Probability's layer as a reading through `Fields.at`. -/
def layerOpened {children : Children} {fields : Fields children} {child : Nat → Ty} {sort : Nat}
    (layer : DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort) :
    Opened carrier child (Children.ctors children sort) (fields.at sort) :=
  ⟨layer.1, cast (fieldListValue_at fields sort layer.1.val).symm layer.2.1, layer.2.2⟩

private theorem cast_round {α β : Type} (forth : α = β) (back : β = α) (value : α) :
    cast back (cast forth value) = value := by
  subst forth
  rfl

theorem openedLayer_layerOpened {children : Children} {fields : Fields children} {child : Nat → Ty}
    {sort : Nat} (layer : DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort) :
    openedLayer (layerOpened layer) = layer := by
  obtain ⟨ctor, field, kids⟩ := layer
  exact congrArg (Sigma.mk ctor) (Prod.ext (cast_round _ _ field) rfl)

theorem layerOpened_openedLayer {children : Children} {fields : Fields children} {child : Nat → Ty}
    {sort : Nat} (opened : Opened carrier child (Children.ctors children sort) (fields.at sort)) :
    layerOpened (openedLayer opened) = opened := by
  obtain ⟨ctor, field, kids⟩ := opened
  exact congrArg (Sigma.mk ctor) (Prod.ext (cast_round _ _ field) rfl)

/-- A layer value as Probability's layer. -/
def layerOpen {children : Children} (fields : Fields children) (child : Nat → Ty) (sort : Nat)
    (value : carrier.Value (fields.layerOver child sort)) :
    DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort :=
  openedLayer (sumOpen child (fields.at sort) value)

/-- Probability's layer as a layer value. -/
def layerClose {children : Children} (fields : Fields children) (child : Nat → Ty) (sort : Nat)
    (layer : DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort) :
    carrier.Value (fields.layerOver child sort) :=
  sumClose child (fields.at sort) (layerOpened layer)

theorem layerOpen_close {children : Children} (fields : Fields children) (child : Nat → Ty)
    (sort : Nat) (layer : DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort) :
    layerOpen fields child sort (layerClose fields child sort layer) = layer := by
  simp only [layerOpen, layerClose, sumOpen_close, openedLayer_layerOpened]

theorem layerClose_open {children : Children} (fields : Fields children) (child : Nat → Ty)
    (sort : Nat) (value : carrier.Value (fields.layerOver child sort)) :
    layerClose fields child sort (layerOpen fields child sort value) = value := by
  simp only [layerOpen, layerClose, layerOpened_openedLayer]
  exact sumClose_open child (fields.at sort) value

/-! ### The three operations -/

/-- `church.data_roll`: the tree of a layer. -/
def rollData {children : Children} (fields : Fields children) (sort : Nat)
    (layer : carrier.Value (Ty.layer children fields sort)) :
    carrier.Value (.data children fields sort) :=
  Probability.Tree.roll (layerOpen fields (.data children fields) sort layer)

/-- `church.data_unroll`: the layer of a tree. -/
def unrollData {children : Children} (fields : Fields children) (sort : Nat)
    (tree : carrier.Value (.data children fields sort)) :
    carrier.Value (Ty.layer children fields sort) :=
  layerClose fields (.data children fields) sort (Probability.Tree.unroll tree)

@[trust_claim] theorem unrollData_rollData {children : Children} (fields : Fields children)
    (sort : Nat) (layer : carrier.Value (Ty.layer children fields sort)) :
    unrollData fields sort (rollData fields sort layer) = layer :=
  layerClose_open fields (.data children fields) sort layer

@[trust_claim] theorem rollData_unrollData {children : Children} (fields : Fields children)
    (sort : Nat) (tree : carrier.Value (.data children fields sort)) :
    rollData fields sort (unrollData fields sort tree) = tree := by
  simp only [rollData, unrollData, layerOpen_close]
  exact Probability.Tree.roll_unroll tree

/-- One sort's arrow of a fold, partial because the region behind it may fail. -/
abbrev FoldStep (carrier : Dialect.Carrier) {children : Children} (fields : Fields children)
    (results : List Ty) : Type :=
  (sort : Nat) →
    carrier.Value (Ty.layerWith fields results sort) →
    Option (carrier.effect (carrier.Value (results.getD sort .unit)))

/-- A fold's answer at a sort. -/
abbrev FoldAnswer (carrier : Dialect.Carrier) (results : List Ty) (sort : Nat) : Type :=
  Option (carrier.effect (carrier.Value (results.getD sort .unit)))

/-- One node of a fold: every child answered, their effects sequenced, then its
sort's arrow on the layer of their answers. -/
def foldNode {children : Children} {fields : Fields children} {results : List Ty}
    (step : FoldStep carrier fields results) (sort : Nat)
    (layer : DataLayer carrier fields (FoldAnswer carrier results) sort) :
    FoldAnswer carrier results sort := do
  let children ← Probability.Fin.optionPi layer.2.2
  carrier.bind (carrier.pi children) fun kids =>
    step sort
      (layerClose fields (fun child => results.getD child .unit) sort ⟨layer.1, layer.2.1, kids⟩)

/-- `church.data_fold`, given each sort's arrow. -/
def foldData {children : Children} {fields : Fields children} {results : List Ty}
    (step : FoldStep carrier fields results) {sort : Nat}
    (tree : carrier.Value (.data children fields sort)) : FoldAnswer carrier results sort :=
  Probability.Tree.fold (foldNode step) tree

/-- The fold equation, on a rolled layer. -/
theorem foldData_rollData {children : Children} {fields : Fields children} {results : List Ty}
    (step : FoldStep carrier fields results) {sort : Nat}
    (layer : carrier.Value (Ty.layer children fields sort)) :
    foldData step (rollData fields sort layer) =
      foldNode step sort
        ((layerOpen fields (.data children fields) sort layer).map fun _ => foldData step) :=
  rfl

/-! ### Reading an algebra -/

/-- The result types an algebra over `count` sorts names, each its component
arrow's codomain. The evaluator reads them from the operand's stored type and
checks that type against `Ty.algebra`, since the operation names only the
fold's own result. -/
def algebraResults : Nat → Ty → Option (List Ty)
  | 0, .unit => some []
  | 1, .arrow _ result => some [result]
  | count + 2, .product (.arrow _ result) rest =>
      (algebraResults (count + 1) rest).map (result :: ·)
  | _, _ => none

private theorem algebraResults_algebraOver (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (result : Nat → Ty) →
      algebraResults children.length (fields.algebraOver child result) =
        some ((List.range children.length).map result)
  | _, .nil, _ => rfl
  | _, .cons _ .nil, _ => rfl
  | _, .cons _ (.cons next rest), result => by
      have read := algebraResults_algebraOver child (.cons next rest) fun sort => result (sort + 1)
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg (Option.map (result 0 :: ·)) read

/-- Every algebra type names its results back, so the evaluator's reading of them
refuses no well-typed fold. -/
@[trust_claim] theorem algebraResults_algebra {children : Children} (fields : Fields children)
    {results : List Ty} (length : results.length = children.length) :
    algebraResults children.length (Ty.algebra fields results) = some results := by
  refine (algebraResults_algebraOver _ fields _).trans (congrArg some ?_)
  apply List.ext_getElem (by simp [length])
  intro index _ inside
  simp [List.getD, List.getElem?_eq_getElem inside]

/-- One sort's arrow of an algebra, applied to the sort's layer. A sort past the
last refuses. -/
def algebraArrow (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (result : Nat → Ty) →
      carrier.Value (fields.algebraOver child result) →
      (sort : Nat) →
      carrier.Value (fields.layerOver child sort) →
      Option (carrier.effect (carrier.Value (result sort)))
  | _, .nil, _, _, _, _ => none
  | _, .cons _ .nil, _, function, 0, layer => function layer
  | _, .cons _ .nil, _, _, _ + 1, _ => none
  | _, .cons _ (.cons _ _), _, arrows, 0, layer => arrows.1 layer
  | _, .cons _ (.cons next rest), result, arrows, sort + 1, layer =>
      algebraArrow child (.cons next rest) (fun sort => result (sort + 1)) arrows.2 sort layer

/-- Each sort's arrow, read from the algebra. -/
def algebraStep {children : Children} (fields : Fields children) (results : List Ty)
    (algebra : carrier.Value (Ty.algebra fields results)) : FoldStep carrier fields results :=
  algebraArrow (fun child => results.getD child .unit) fields (fun sort => results.getD sort .unit)
    algebra

/-! ### Evaluation -/

/-- A stored tree with its declaration. -/
structure StoredTree (carrier : Dialect.Carrier) where
  children : Children
  fields : Fields children
  sort : Nat
  value : carrier.Value (.data children fields sort)

/-- A value read as a stored tree. -/
def storedTreeAlgebra (carrier : Dialect.Carrier) :
    TyFold.Lazy.Algebra (fun ty => carrier.Value ty → Option (StoredTree carrier)) (fun _ => Unit)
      (fun _ => Unit) where
  unit := fun _ => none
  bool := fun _ => none
  atom := fun _ => none
  nat := fun _ => none
  real := fun _ _ => none
  index := fun _ _ => none
  product := fun _ _ _ _ _ => none
  sum := fun _ _ _ _ _ => none
  arrow := fun _ _ _ _ _ => none
  tensor := fun _ _ _ _ => none
  thunk := fun _ _ _ _ => none
  data := fun children fields sort _ value => some ⟨children, fields, sort, value⟩
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def _root_.RePPL.Choir.Dialect.Value.Entry.tree? (entry : Dialect.Value.Entry) :
    Option (StoredTree Dialect.carrier) :=
  TyFold.Lazy.walk (storedTreeAlgebra Dialect.carrier) entry.ty entry.value

theorem _root_.RePPL.Choir.Dialect.Value.Entry.tree?_data (children : Children)
    (fields : Fields children) (sort : Nat) (value : Dialect.Value (.data children fields sort)) :
    Dialect.Value.Entry.tree? ⟨.data children fields sort, value⟩ =
      some ⟨children, fields, sort, value⟩ :=
  rfl

/-- Roll a stored layer at the operation's result type, which names the
declaration. -/
def rollAt (store : Dialect.Value.Store) (layer : Nat) : Ty → Option Dialect.Value.Entry
  | .data children fields sort =>
      (store.read layer (Ty.layer children fields sort)).map fun value =>
        ⟨.data children fields sort, rollData fields sort value⟩
  | _ => none

/-! ### A shape's positions -/

/-- The list of indices, rolled from its last element to its first. -/
def positionsData (carrier : Dialect.Carrier) (shape : Shape) :
    List (Shape.Index shape) → carrier.Value (.list (.index shape))
  | [] => rollData (Ty.list.fields (.index shape)) 0 (Sum.inl ())
  | head :: rest =>
      rollData (Ty.list.fields (.index shape)) 0
        (Sum.inr (head, positionsData carrier shape rest))

/-- The shape a `church.positions` result type names: the shape of a list's
index elements. -/
def positionsShape? : Ty → Option Shape
  | .data _ (.cons (.cons _ (.cons (.index shape) _)) _) _ => some shape
  | _ => none

theorem positionsShape?_list (shape : Shape) :
    positionsShape? (.list (.index shape)) = some shape :=
  rfl

/-- `church.positions`: the shape's indices in `Shape.enumerate` order, at the
result type that names the shape. Any other result type refuses. -/
def positionsAt (carrier : Dialect.Carrier) (result : Ty) : Option (carrier.Value result) :=
  (positionsShape? result).bind fun shape =>
    if same : Ty.list (.index shape) = result then
      some (same ▸ positionsData carrier shape (Shape.enumerate shape))
    else none

theorem positionsAt_list (carrier : Dialect.Carrier) (shape : Shape) :
    positionsAt carrier (.list (.index shape)) =
      some (positionsData carrier shape (Shape.enumerate shape)) := by
  unfold positionsAt
  rw [positionsShape?_list, Option.bind_some, dite_eq_left rfl]

/-- Evaluate a recursive-data operation. Operand types come from the store and
the result type from the operation, so a mismatch refuses here. -/
def evalData (store : Dialect.Value.Store) : Dialect.Op → Option Dialect.Value.Entry
  | .mk .dataRoll [layer] result _ [] => rollAt store layer result
  | .mk .dataUnroll [tree] result _ [] =>
      ((store tree).bind Dialect.Value.Entry.tree?).bind fun tree =>
        if same : Ty.layer tree.children tree.fields tree.sort = result then
          some ⟨result, same ▸ unrollData tree.fields tree.sort tree.value⟩
        else none
  | .mk .dataFold [algebra, tree] result _ [] =>
      ((store tree).bind Dialect.Value.Entry.tree?).bind fun tree =>
        (store algebra).bind fun operand =>
          (algebraResults tree.children.length operand.ty).bind fun results =>
            if same : results.getD tree.sort .unit = result then
              (operand.read (Ty.algebra tree.fields results)).bind fun tuple =>
                (foldData (algebraStep tree.fields results tuple) tree.value).map fun answer =>
                  ⟨result, same ▸ answer⟩
            else none
  | .mk .positions [] result _ [] =>
      (positionsAt Dialect.carrier result).map fun value => ⟨result, value⟩
  | _ => none

/-- A fold of a stored tree under a stored algebra of its declaration answers the
tree's fold at the tree's sort, so the checks `evalData` makes refuse nothing
well typed. -/
@[trust_claim] theorem evalData_fold {store : Dialect.Value.Store} {children : Children}
    {fields : Fields children} {sort : Nat} {results : List Ty}
    {value : Dialect.Value (.data children fields sort)}
    {tuple : Dialect.Value (Ty.algebra fields results)} {algebra tree : Nat}
    (length : results.length = children.length)
    (treeAt : store tree = some ⟨.data children fields sort, value⟩)
    (algebraAt : store algebra = some ⟨Ty.algebra fields results, tuple⟩) :
    evalData store (.mk .dataFold [algebra, tree] (results.getD sort .unit) [] []) =
      (foldData (algebraStep fields results tuple) value).map fun answer =>
        ⟨results.getD sort .unit, answer⟩ := by
  have stored : Dialect.Value.Entry.tree? ⟨.data children fields sort, value⟩ =
      some ⟨children, fields, sort, value⟩ := rfl
  simp [evalData, treeAt, stored, algebraAt, algebraResults_algebra fields length,
    Dialect.Value.Entry.read]

end RePPL.Choir.Semantics.Data
