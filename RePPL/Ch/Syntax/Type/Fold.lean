module

public import RePPL.Ch.Syntax.Type
import RePPL.Ch.Syntax.Type.WalkSimp

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Type.Fold.TyFold

open RePPL.Ch.Syntax.Type.Domain

universe u

set_option genInjectivity false in

structure Algebra (onTy : Ty → Sort u)
    (onFields : {children : Children} → Fields children → Sort u)
    (onList : {ctors : List (List Nat)} → FieldList ctors → Sort u) where
  unit : onTy .unit
  bool : onTy .bool
  atom : onTy .atom
  nat : onTy .nat
  real : (domain : Domain) → onTy (.real domain)
  index : (shape : Shape) → onTy (.index shape)
  product : (left right : Ty) → onTy left → onTy right → onTy (.product left right)
  sum : (left right : Ty) → onTy left → onTy right → onTy (.sum left right)
  arrow : (argument result : Ty) → onTy argument → onTy result → onTy (.arrow argument result)
  tensor : (shape : Shape) → (element : Ty) → onTy element → onTy (.tensor shape element)
  thunk : (grade : Grade) → (result : Ty) → onTy result → onTy (.thunk grade result)
  data : (children : Children) → (fields : Fields children) → (sort : Nat) → onFields fields →
    onTy (.data children fields sort)
  fieldsNil : onFields .nil
  fieldsCons : {ctors : List (List Nat)} → {rest : Children} → (head : FieldList ctors) →
    (tail : Fields rest) → onList head → onFields tail → onFields (.cons head tail)
  listNil : onList .nil
  listCons : {children : List Nat} → {rest : List (List Nat)} → (field : Ty) →
    (tail : FieldList rest) → onTy field → onList tail → onList (.cons (children := children) field tail)

variable {onTy : Ty → Sort u} {onFields : {children : Children} → Fields children → Sort u}
  {onList : {ctors : List (List Nat)} → FieldList ctors → Sort u}

noncomputable def walk (alg : Algebra onTy onFields onList) (ty : Ty) : onTy ty :=
  Ty.rec (motive_1 := onTy) (motive_2 := fun _ fields => onFields fields)
    (motive_3 := fun _ list => onList list) alg.unit alg.bool alg.atom alg.nat alg.real alg.index
    alg.product alg.sum alg.arrow alg.tensor alg.thunk alg.data alg.fieldsNil
    (fun head tail => alg.fieldsCons head tail) alg.listNil
    (fun field tail => alg.listCons field tail) ty

noncomputable def walkFields (alg : Algebra onTy onFields onList) {children : Children}
    (fields : Fields children) : onFields fields :=
  Fields.rec (motive_1 := onTy) (motive_2 := fun _ fields => onFields fields)
    (motive_3 := fun _ list => onList list) alg.unit alg.bool alg.atom alg.nat alg.real alg.index
    alg.product alg.sum alg.arrow alg.tensor alg.thunk alg.data alg.fieldsNil
    (fun head tail => alg.fieldsCons head tail) alg.listNil
    (fun field tail => alg.listCons field tail) fields

noncomputable def walkList (alg : Algebra onTy onFields onList) {ctors : List (List Nat)}
    (list : FieldList ctors) : onList list :=
  FieldList.rec (motive_1 := onTy) (motive_2 := fun _ fields => onFields fields)
    (motive_3 := fun _ list => onList list) alg.unit alg.bool alg.atom alg.nat alg.real alg.index
    alg.product alg.sum alg.arrow alg.tensor alg.thunk alg.data alg.fieldsNil
    (fun head tail => alg.fieldsCons head tail) alg.listNil
    (fun field tail => alg.listCons field tail) list

mutual
def walkImpl (alg : Algebra onTy onFields onList) : (ty : Ty) → onTy ty
  | .unit => alg.unit
  | .bool => alg.bool
  | .atom => alg.atom
  | .nat => alg.nat
  | .real domain => alg.real domain
  | .index shape => alg.index shape
  | .product left right => alg.product left right (walkImpl alg left) (walkImpl alg right)
  | .sum left right => alg.sum left right (walkImpl alg left) (walkImpl alg right)
  | .arrow argument result =>
      alg.arrow argument result (walkImpl alg argument) (walkImpl alg result)
  | .tensor shape element => alg.tensor shape element (walkImpl alg element)
  | .thunk grade result => alg.thunk grade result (walkImpl alg result)
  | .data children fields sort => alg.data children fields sort (walkFieldsImpl alg fields)
def walkFieldsImpl (alg : Algebra onTy onFields onList) {children : Children} :
    (fields : Fields children) → onFields fields
  | .nil => alg.fieldsNil
  | .cons head tail => alg.fieldsCons head tail (walkListImpl alg head) (walkFieldsImpl alg tail)
def walkListImpl (alg : Algebra onTy onFields onList) {ctors : List (List Nat)} :
    (list : FieldList ctors) → onList list
  | .nil => alg.listNil
  | .cons field tail => alg.listCons field tail (walkImpl alg field) (walkListImpl alg tail)
end

@[csimp] theorem walk_eq_walkImpl : @walk = @walkImpl := by
  funext onTy onFields onList alg ty
  induction ty using Ty.rec
    (motive_2 := fun _ fields => (walkFields alg fields) = walkFieldsImpl alg fields)
    (motive_3 := fun _ fields => (walkList alg fields) = walkListImpl alg fields)
  all_goals simp_all only [walk, walkFields, walkList, walkImpl, walkFieldsImpl, walkListImpl]

@[csimp] theorem walkFields_eq_walkFieldsImpl : @walkFields = @walkFieldsImpl := by
  funext onTy onFields onList alg children fields
  induction fields using Fields.rec
    (motive_1 := fun ty => (walk alg ty) = walkImpl alg ty)
    (motive_3 := fun _ fields => (walkList alg fields) = walkListImpl alg fields)
  all_goals simp_all only [walk, walkFields, walkList, walkImpl, walkFieldsImpl, walkListImpl]

@[csimp] theorem walkList_eq_walkListImpl : @walkList = @walkListImpl := by
  funext onTy onFields onList alg ctors fields
  induction fields using FieldList.rec
    (motive_1 := fun ty => (walk alg ty) = walkImpl alg ty)
    (motive_2 := fun _ fields => (walkFields alg fields) = walkFieldsImpl alg fields)
  all_goals simp_all only [walk, walkFields, walkList, walkImpl, walkFieldsImpl, walkListImpl]

@[ty_walk] theorem walk_unit (alg : Algebra onTy onFields onList) : walk alg .unit = alg.unit := rfl

@[ty_walk] theorem walk_bool (alg : Algebra onTy onFields onList) : walk alg .bool = alg.bool := rfl

@[ty_walk] theorem walk_atom (alg : Algebra onTy onFields onList) : walk alg .atom = alg.atom := rfl

@[ty_walk] theorem walk_nat (alg : Algebra onTy onFields onList) : walk alg .nat = alg.nat := rfl

@[ty_walk] theorem walk_real (alg : Algebra onTy onFields onList) (domain : Domain) :
    walk alg (.real domain) = alg.real domain :=
  rfl

@[ty_walk] theorem walk_index (alg : Algebra onTy onFields onList) (shape : Shape) :
    walk alg (.index shape) = alg.index shape :=
  rfl

@[ty_walk] theorem walk_product (alg : Algebra onTy onFields onList) (left right : Ty) :
    walk alg (.product left right) = alg.product left right (walk alg left) (walk alg right) :=
  rfl

@[ty_walk] theorem walk_sum (alg : Algebra onTy onFields onList) (left right : Ty) :
    walk alg (.sum left right) = alg.sum left right (walk alg left) (walk alg right) :=
  rfl

@[ty_walk] theorem walk_arrow (alg : Algebra onTy onFields onList) (argument result : Ty) :
    walk alg (.arrow argument result) =
      alg.arrow argument result (walk alg argument) (walk alg result) :=
  rfl

@[ty_walk] theorem walk_tensor (alg : Algebra onTy onFields onList) (shape : Shape) (element : Ty) :
    walk alg (.tensor shape element) = alg.tensor shape element (walk alg element) :=
  rfl

@[ty_walk] theorem walk_thunk (alg : Algebra onTy onFields onList) (grade : Grade) (result : Ty) :
    walk alg (.thunk grade result) = alg.thunk grade result (walk alg result) :=
  rfl

@[ty_walk] theorem walk_data (alg : Algebra onTy onFields onList) (children : Children)
    (fields : Fields children) (sort : Nat) :
    walk alg (.data children fields sort) = alg.data children fields sort (walkFields alg fields) :=
  rfl

@[ty_walk] theorem walkFields_nil (alg : Algebra onTy onFields onList) :
    walkFields alg .nil = alg.fieldsNil :=
  rfl

@[ty_walk] theorem walkFields_cons (alg : Algebra onTy onFields onList) {ctors : List (List Nat)}
    {rest : Children} (head : FieldList ctors) (tail : Fields rest) :
    walkFields alg (.cons head tail) =
      alg.fieldsCons head tail (walkList alg head) (walkFields alg tail) :=
  rfl

@[ty_walk] theorem walkList_nil (alg : Algebra onTy onFields onList) :
    walkList alg .nil = alg.listNil :=
  rfl

@[ty_walk] theorem walkList_cons (alg : Algebra onTy onFields onList) {children : List Nat}
    {rest : List (List Nat)} (field : Ty) (tail : FieldList rest) :
    walkList alg (.cons (children := children) field tail) =
      alg.listCons field tail (walk alg field) (walkList alg tail) :=
  rfl

namespace Lazy

set_option genInjectivity false in
structure Algebra (onTy : Ty → Sort u)
    (onFields : {children : Children} → Fields children → Sort u)
    (onList : {ctors : List (List Nat)} → FieldList ctors → Sort u) where
  unit : onTy .unit
  bool : onTy .bool
  atom : onTy .atom
  nat : onTy .nat
  real : (domain : Domain) → onTy (.real domain)
  index : (shape : Shape) → onTy (.index shape)
  product : (left right : Ty) → (Unit → onTy left) → (Unit → onTy right) → onTy (.product left right)
  sum : (left right : Ty) → (Unit → onTy left) → (Unit → onTy right) → onTy (.sum left right)
  arrow : (argument result : Ty) → (Unit → onTy argument) → (Unit → onTy result) → onTy (.arrow argument result)
  tensor : (shape : Shape) → (element : Ty) → (Unit → onTy element) → onTy (.tensor shape element)
  thunk : (grade : Grade) → (result : Ty) → (Unit → onTy result) → onTy (.thunk grade result)
  data : (children : Children) → (fields : Fields children) → (sort : Nat) → (Unit → onFields fields) →
    onTy (.data children fields sort)
  fieldsNil : onFields .nil
  fieldsCons : {ctors : List (List Nat)} → {rest : Children} → (head : FieldList ctors) →
    (tail : Fields rest) → (Unit → onList head) → (Unit → onFields tail) → onFields (.cons head tail)
  listNil : onList .nil
  listCons : {children : List Nat} → {rest : List (List Nat)} → (field : Ty) →
    (tail : FieldList rest) → (Unit → onTy field) → (Unit → onList tail) → onList (.cons (children := children) field tail)

variable {onTy : Ty → Sort u} {onFields : {children : Children} → Fields children → Sort u}
  {onList : {ctors : List (List Nat)} → FieldList ctors → Sort u}

noncomputable def walk (alg : Algebra onTy onFields onList) (ty : Ty) : onTy ty :=
  Ty.rec (motive_1 := fun ty => Unit → onTy ty) (motive_2 := fun _ fields => Unit → onFields fields)
    (motive_3 := fun _ list => Unit → onList list) (fun _ => alg.unit) (fun _ => alg.bool)
    (fun _ => alg.atom) (fun _ => alg.nat) (fun d _ => alg.real d) (fun shape _ => alg.index shape)
    (fun left right a b _ => alg.product left right a b)
    (fun left right a b _ => alg.sum left right a b)
    (fun argument result a b _ => alg.arrow argument result a b)
    (fun shape element child _ => alg.tensor shape element child)
    (fun grade result child _ => alg.thunk grade result child)
    (fun children fields sort child _ => alg.data children fields sort child)
    (fun _ => alg.fieldsNil) (fun head tail a b _ => alg.fieldsCons head tail a b)
    (fun _ => alg.listNil) (fun field tail a b _ => alg.listCons field tail a b) ty ()

noncomputable def walkFields (alg : Algebra onTy onFields onList) {children : Children}
    (fields : Fields children) : onFields fields :=
  Fields.rec (motive_1 := fun ty => Unit → onTy ty)
    (motive_2 := fun _ fields => Unit → onFields fields)
    (motive_3 := fun _ list => Unit → onList list) (fun _ => alg.unit) (fun _ => alg.bool)
    (fun _ => alg.atom) (fun _ => alg.nat) (fun d _ => alg.real d) (fun shape _ => alg.index shape)
    (fun left right a b _ => alg.product left right a b)
    (fun left right a b _ => alg.sum left right a b)
    (fun argument result a b _ => alg.arrow argument result a b)
    (fun shape element child _ => alg.tensor shape element child)
    (fun grade result child _ => alg.thunk grade result child)
    (fun children fields sort child _ => alg.data children fields sort child)
    (fun _ => alg.fieldsNil) (fun head tail a b _ => alg.fieldsCons head tail a b)
    (fun _ => alg.listNil) (fun field tail a b _ => alg.listCons field tail a b) fields ()

noncomputable def walkList (alg : Algebra onTy onFields onList) {ctors : List (List Nat)}
    (list : FieldList ctors) : onList list :=
  FieldList.rec (motive_1 := fun ty => Unit → onTy ty)
    (motive_2 := fun _ fields => Unit → onFields fields)
    (motive_3 := fun _ list => Unit → onList list) (fun _ => alg.unit) (fun _ => alg.bool)
    (fun _ => alg.atom) (fun _ => alg.nat) (fun d _ => alg.real d) (fun shape _ => alg.index shape)
    (fun left right a b _ => alg.product left right a b)
    (fun left right a b _ => alg.sum left right a b)
    (fun argument result a b _ => alg.arrow argument result a b)
    (fun shape element child _ => alg.tensor shape element child)
    (fun grade result child _ => alg.thunk grade result child)
    (fun children fields sort child _ => alg.data children fields sort child)
    (fun _ => alg.fieldsNil) (fun head tail a b _ => alg.fieldsCons head tail a b)
    (fun _ => alg.listNil) (fun field tail a b _ => alg.listCons field tail a b) list ()

mutual
def walkImpl (alg : Algebra onTy onFields onList) : (ty : Ty) → onTy ty
  | .unit => alg.unit
  | .bool => alg.bool
  | .atom => alg.atom
  | .nat => alg.nat
  | .real domain => alg.real domain
  | .index shape => alg.index shape
  | .product left right =>
      alg.product left right (fun _ => walkImpl alg left) (fun _ => walkImpl alg right)
  | .sum left right => alg.sum left right (fun _ => walkImpl alg left) (fun _ => walkImpl alg right)
  | .arrow argument result =>
      alg.arrow argument result (fun _ => walkImpl alg argument) (fun _ => walkImpl alg result)
  | .tensor shape element => alg.tensor shape element (fun _ => walkImpl alg element)
  | .thunk grade result => alg.thunk grade result (fun _ => walkImpl alg result)
  | .data children fields sort => alg.data children fields sort (fun _ => walkFieldsImpl alg fields)
def walkFieldsImpl (alg : Algebra onTy onFields onList) {children : Children} :
    (fields : Fields children) → onFields fields
  | .nil => alg.fieldsNil
  | .cons head tail =>
      alg.fieldsCons head tail (fun _ => walkListImpl alg head) (fun _ => walkFieldsImpl alg tail)
def walkListImpl (alg : Algebra onTy onFields onList) {ctors : List (List Nat)} :
    (list : FieldList ctors) → onList list
  | .nil => alg.listNil
  | .cons field tail =>
      alg.listCons field tail (fun _ => walkImpl alg field) (fun _ => walkListImpl alg tail)
end

@[csimp] theorem walk_eq_walkImpl : @walk = @walkImpl := by
  funext onTy onFields onList alg ty
  induction ty using Ty.rec
    (motive_2 := fun _ fields => walkFields alg fields = walkFieldsImpl alg fields)
    (motive_3 := fun _ fields => walkList alg fields = walkListImpl alg fields)
  all_goals simp_all only [walk, walkFields, walkList, walkImpl, walkFieldsImpl, walkListImpl]
  all_goals congr 1 <;> funext token <;> cases token <;> assumption

@[csimp] theorem walkFields_eq_walkFieldsImpl : @walkFields = @walkFieldsImpl := by
  funext onTy onFields onList alg children fields
  induction fields using Fields.rec
    (motive_1 := fun ty => walk alg ty = walkImpl alg ty)
    (motive_3 := fun _ fields => walkList alg fields = walkListImpl alg fields)
  all_goals simp_all only [walk, walkFields, walkList, walkImpl, walkFieldsImpl, walkListImpl]
  all_goals congr 1 <;> funext token <;> cases token <;> assumption

@[csimp] theorem walkList_eq_walkListImpl : @walkList = @walkListImpl := by
  funext onTy onFields onList alg ctors fields
  induction fields using FieldList.rec
    (motive_1 := fun ty => walk alg ty = walkImpl alg ty)
    (motive_2 := fun _ fields => walkFields alg fields = walkFieldsImpl alg fields)
  all_goals simp_all only [walk, walkFields, walkList, walkImpl, walkFieldsImpl, walkListImpl]
  all_goals congr 1 <;> funext token <;> cases token <;> assumption

@[ty_walk] theorem walk_unit (alg : Algebra onTy onFields onList) : walk alg .unit = alg.unit := rfl

@[ty_walk] theorem walk_bool (alg : Algebra onTy onFields onList) : walk alg .bool = alg.bool := rfl

@[ty_walk] theorem walk_atom (alg : Algebra onTy onFields onList) : walk alg .atom = alg.atom := rfl

@[ty_walk] theorem walk_nat (alg : Algebra onTy onFields onList) : walk alg .nat = alg.nat := rfl

@[ty_walk] theorem walk_real (alg : Algebra onTy onFields onList) (domain : Domain) :
    walk alg (.real domain) = alg.real domain :=
  rfl

@[ty_walk] theorem walk_index (alg : Algebra onTy onFields onList) (shape : Shape) :
    walk alg (.index shape) = alg.index shape :=
  rfl

@[ty_walk] theorem walk_product (alg : Algebra onTy onFields onList) (left right : Ty) :
    walk alg (.product left right) =
      alg.product left right (fun _ => walk alg left) (fun _ => walk alg right) :=
  rfl

@[ty_walk] theorem walk_sum (alg : Algebra onTy onFields onList) (left right : Ty) :
    walk alg (.sum left right) =
      alg.sum left right (fun _ => walk alg left) (fun _ => walk alg right) :=
  rfl

@[ty_walk] theorem walk_arrow (alg : Algebra onTy onFields onList) (argument result : Ty) :
    walk alg (.arrow argument result) =
      alg.arrow argument result (fun _ => walk alg argument) (fun _ => walk alg result) :=
  rfl

@[ty_walk] theorem walk_tensor (alg : Algebra onTy onFields onList) (shape : Shape) (element : Ty) :
    walk alg (.tensor shape element) = alg.tensor shape element (fun _ => walk alg element) :=
  rfl

@[ty_walk] theorem walk_thunk (alg : Algebra onTy onFields onList) (grade : Grade) (result : Ty) :
    walk alg (.thunk grade result) = alg.thunk grade result (fun _ => walk alg result) :=
  rfl

@[ty_walk] theorem walk_data (alg : Algebra onTy onFields onList) (children : Children)
    (fields : Fields children) (sort : Nat) :
    walk alg (.data children fields sort) =
      alg.data children fields sort (fun _ => walkFields alg fields) :=
  rfl

@[ty_walk] theorem walkFields_nil (alg : Algebra onTy onFields onList) :
    walkFields alg .nil = alg.fieldsNil :=
  rfl

@[ty_walk] theorem walkFields_cons (alg : Algebra onTy onFields onList) {ctors : List (List Nat)}
    {rest : Children} (head : FieldList ctors) (tail : Fields rest) :
    walkFields alg (.cons head tail) =
      alg.fieldsCons head tail (fun _ => walkList alg head) (fun _ => walkFields alg tail) :=
  rfl

@[ty_walk] theorem walkList_nil (alg : Algebra onTy onFields onList) :
    walkList alg .nil = alg.listNil :=
  rfl

@[ty_walk] theorem walkList_cons (alg : Algebra onTy onFields onList) {children : List Nat}
    {rest : List (List Nat)} (field : Ty) (tail : FieldList rest) :
    walkList alg (.cons (children := children) field tail) =
      alg.listCons field tail (fun _ => walk alg field) (fun _ => walkList alg tail) :=
  rfl

end Lazy

end RePPL.Ch.Syntax.Type.Fold.TyFold

namespace RePPL.Ch.Syntax.Type.Fold

/-- What a field list's index promises: nothing at `[]`, and at `kids :: rest`
its first field and the list of the rest. -/
abbrev _root_.RePPL.Ch.Syntax.Type.FieldList.Split : List (List Nat) → Type
  | [] => PUnit
  | _ :: rest => Ty × FieldList rest

/-- What a declaration's index promises: nothing at `[]`, and at
`ctors :: rest` its first sort's fields and the fields of the rest. -/
abbrev _root_.RePPL.Ch.Syntax.Type.Fields.Split : Children → Type
  | [] => PUnit
  | ctors :: rest => FieldList ctors × Fields rest

/-- The fold that splits a field list or a declaration's fields at its first
member. -/
def splitAlgebra :
    TyFold.Algebra (fun _ => PUnit) (fun {children} _ => Fields.Split children)
      (fun {ctors} _ => FieldList.Split ctors) where
  unit := ⟨⟩
  bool := ⟨⟩
  atom := ⟨⟩
  nat := ⟨⟩
  real _ := ⟨⟩
  index _ := ⟨⟩
  product _ _ _ _ := ⟨⟩
  sum _ _ _ _ := ⟨⟩
  arrow _ _ _ _ := ⟨⟩
  tensor _ _ _ := ⟨⟩
  thunk _ _ _ := ⟨⟩
  data _ _ _ _ := ⟨⟩
  fieldsNil := ⟨⟩
  fieldsCons head tail _ _ := (head, tail)
  listNil := ⟨⟩
  listCons field tail _ _ := (field, tail)

/-- The first field of a field list its index makes nonempty. -/
def _root_.RePPL.Ch.Syntax.Type.FieldList.head {kids : List Nat} {rest : List (List Nat)}
    (fields : FieldList (kids :: rest)) : Ty :=
  (TyFold.walkList splitAlgebra fields).1

/-- The fields after the first. -/
def _root_.RePPL.Ch.Syntax.Type.FieldList.tail {kids : List Nat} {rest : List (List Nat)}
    (fields : FieldList (kids :: rest)) : FieldList rest :=
  (TyFold.walkList splitAlgebra fields).2

/-- The first sort's fields of a declaration its index makes nonempty. -/
def _root_.RePPL.Ch.Syntax.Type.Fields.head {ctors : List (List Nat)} {rest : Children}
    (fields : Fields (ctors :: rest)) : FieldList ctors :=
  (TyFold.walkFields splitAlgebra fields).1

/-- The fields of the sorts after the first. -/
def _root_.RePPL.Ch.Syntax.Type.Fields.tail {ctors : List (List Nat)} {rest : Children}
    (fields : Fields (ctors :: rest)) : Fields rest :=
  (TyFold.walkFields splitAlgebra fields).2

@[simp] theorem _root_.RePPL.Ch.Syntax.Type.FieldList.head_cons {kids : List Nat}
    {rest : List (List Nat)} (field : Ty) (tail : FieldList rest) :
    (FieldList.cons (children := kids) field tail).head = field :=
  rfl

@[simp] theorem _root_.RePPL.Ch.Syntax.Type.FieldList.tail_cons {kids : List Nat}
    {rest : List (List Nat)} (field : Ty) (tail : FieldList rest) :
    (FieldList.cons (children := kids) field tail).tail = tail :=
  rfl

@[simp] theorem _root_.RePPL.Ch.Syntax.Type.Fields.head_cons {ctors : List (List Nat)}
    {rest : Children} (head : FieldList ctors) (tail : Fields rest) :
    (Fields.cons head tail).head = head :=
  rfl

@[simp] theorem _root_.RePPL.Ch.Syntax.Type.Fields.tail_cons {ctors : List (List Nat)}
    {rest : Children} (head : FieldList ctors) (tail : Fields rest) :
    (Fields.cons head tail).tail = tail :=
  rfl

theorem _root_.RePPL.Ch.Syntax.Type.FieldList.eq_nil (fields : FieldList []) : fields = .nil := by
  cases fields
  rfl

theorem _root_.RePPL.Ch.Syntax.Type.Fields.eq_nil (fields : Fields []) : fields = .nil := by
  cases fields
  rfl

theorem _root_.RePPL.Ch.Syntax.Type.FieldList.cons_head_tail {kids : List Nat}
    {rest : List (List Nat)} (fields : FieldList (kids :: rest)) :
    FieldList.cons fields.head fields.tail = fields := by
  cases fields
  rfl

theorem _root_.RePPL.Ch.Syntax.Type.Fields.cons_head_tail {ctors : List (List Nat)}
    {rest : Children} (fields : Fields (ctors :: rest)) :
    Fields.cons fields.head fields.tail = fields := by
  cases fields
  rfl

end RePPL.Ch.Syntax.Type.Fold
