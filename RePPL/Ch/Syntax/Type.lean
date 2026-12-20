module

public import RePPL.Api
public import Probability.IndexedList
public import Probability.Tree
public import Init.Data.List.FinRange
public import RePPL.Ch.Syntax.Type.Domain
public import RePPL.Ch.Syntax.Type.Grade
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Type

/-- The list of axis lengths of a finite array or tensor, such as `[3]` for a
length-3 vector or `[4, 4]` for a 4-by-4 matrix.

A `Shape` is a Lean `List Nat` fixed statically in the `λCh` type so indexing
and reductions know their bounds at compile time. An empty shape `[]` holds a
single scalar position, and any zero extent describes an empty tensor. -/
abbrev Shape := List Nat

namespace Shape

/-- The finite index set of a tensor shape.

A `Shape` is a list of natural-number extents. `Index [n₁, …, nₖ]` is their
Cartesian product of finite sets, represented by nested pairs ending in unit.
The empty shape has the single index `()`, and a shape with a zero extent has
no indices. For example, a two-dimensional shape `[m, n]` has indices
`(i, (j, ()))` with `i < m` and `j < n`. -/
@[implicit_reducible] def Index : Shape → Type
  | [] => Unit
  | extent :: rest => Fin extent × Index rest

/-- Index equality is decidable, by nested `Fin` equality. -/
def decideEq : (shape : Shape) → DecidableEq (Shape.Index shape)
  | [], _, _ => isTrue rfl
  | _ :: rest, left, right => @instDecidableEqProd _ _ _ (decideEq rest) left right

/-- Whether two indices are equal: the meaning of `indexEq`. -/
def indexEqual (shape : Shape) (left right : Index shape) : Bool :=
  (decideEq shape left right).decide

@[trust_claim] theorem indexEqual_iff {shape : Shape} {left right : Index shape} :
    indexEqual shape left right = true ↔ left = right :=
  @decide_eq_true_iff _ (decideEq shape left right)

/-- Every index of a shape, in row-major order. A tensor reduction folds over
this list, so it is the one order in which every interpretation combines. -/
def enumerate : (shape : Shape) → List (Shape.Index shape)
  | [] => [()]
  | extent :: rest =>
      (List.finRange extent).flatMap fun coordinate =>
        (enumerate rest).map fun index => (coordinate, index)

/-- Combine the entries of a tensor in enumeration order, starting from a unit. -/
def fold {α : Type} {shape : Shape} (step : α → α → α) (unit : α) (tensor : Index shape → α) : α :=
  (enumerate shape).foldr (fun index total => step (tensor index) total) unit

/-- Combine the entries of a tensor in enumeration order, starting from the
first entry. An operation without a unit uses this form, and a tensor with no
entries gives `empty`. -/
def foldFirst {α : Type} {shape : Shape} (step : α → α → α) (empty : α) (tensor : Index shape → α) :
    α :=
  match enumerate shape with
  | [] => empty
  | first :: rest => rest.foldr (fun index total => step (tensor index) total) (tensor first)

/-- A tensor as Lean data writes it: one curried argument per extent, so a row
of four rationals is `Fin 4 → Rat` and a matrix is `Fin h → Fin w → Rat`. It is
reducible, so such a function is a literal's carrier with no conversion. -/
@[reducible] def Curried : Shape → Type → Type
  | [], entry => entry
  | extent :: rest, entry => Fin extent → Curried rest entry

/-- Read a curried tensor at an index. -/
def Curried.apply {entry : Type} : {shape : Shape} → Curried shape entry → Index shape → entry
  | [], value, _ => value
  | _ :: _, tensor, index => Curried.apply (tensor index.1) index.2

/-- Apply a function to every entry of a curried tensor. -/
def Curried.map {entry image : Type} (function : entry → image) :
    {shape : Shape} → Curried shape entry → Curried shape image
  | [], value => function value
  | _ :: _, tensor => fun coordinate => Curried.map function (tensor coordinate)

/-- A value in a box. The second field keeps the box an object in compiled
code, where a structure with one field is that field. The compiler gives an
expression of function type the function's argument as a binder and moves the
expression's work under it, so a table that compiled to a function would be
built again at every read. A box is built once, where it is bound. -/
structure Boxed (α : Type) where
  value : α
  boxed : Unit := ()

/-- A tensor's table: one lazy entry per index, computed at its first read.
Building it allocates a row per index prefix and a thunk per index. -/
def table {α : Type} : (shape : Shape) → (Index shape → α) → Boxed (Index shape → α)
  | [], tensor =>
      let entry := Thunk.mk fun _ => tensor ()
      { value := fun _ => entry.get }
  | _ :: rest, tensor =>
      let rows := Vector.ofFn fun coordinate => table rest fun index => tensor (coordinate, index)
      { value := fun index => rows[index.1].value index.2 }

/-- A table reads its tensor. -/
theorem table_value {α : Type} :
    (shape : Shape) → (tensor : Index shape → α) → (table shape tensor).value = tensor
  | [], _ => funext fun _ => rfl
  | _ :: rest, tensor =>
      funext fun index => by
        simp only [table, Fin.getElem_fin, Vector.getElem_ofFn, table_value rest]
        rfl

/-- The most rows and thunks a table may hold. A tensor whose table would hold
more is read as it is. -/
def tableCap : Nat := 1024

/-- The rows and thunks a shape's table holds, counted no further than one past
the cap, so the count's work is bounded by the shape's rank. -/
def cells : Shape → Nat
  | [] => 1
  | extent :: rest => min (tableCap + 1) (1 + min extent (tableCap + 1) * cells rest)

def boxedRow {entry : Type} : (entries : List entry) → Boxed (Fin entries.length → entry)
  | [] => ⟨Fin.elim0, ()⟩
  | head :: tail => ⟨fun i => Probability.IndexedList.getD (head :: tail) head i.val, ()⟩

@[macro_inline] def row {entry : Type} (entries : List entry) : Fin entries.length → entry :=
  (boxedRow entries).value

@[trust_claim] theorem row_eq_get {entry : Type} (entries : List entry)
    (coordinate : Fin entries.length) : row entries coordinate = entries.get coordinate := by
  cases entries with
  | nil => exact coordinate.elim0
  | cons head tail =>
    simp only [row, boxedRow, Probability.IndexedList.getD_eq,
      List.getElem?_eq_getElem coordinate.isLt, Option.getD_some]
    rfl

abbrev rowStride := 32

def rowSuffixes {α : Type} : Nat → List α → Array (List α) → Array (List α)
  | 0, _, acc | _ + 1, [], acc => acc
  | count + 1, entries@(_ :: _), acc =>
      rowSuffixes count (entries.drop rowStride) (acc.push entries)

private theorem rowSuffixes_prefix {α : Type} (count : Nat) (entries : List α)
    (acc : Array (List α)) (i : Nat) (inside : i < acc.size) :
    (rowSuffixes count entries acc)[i]? = acc[i]? := by
  induction count generalizing entries acc with
  | zero => rfl
  | succ count ih =>
    cases entries with
    | nil => rfl
    | cons x xs =>
      rw [rowSuffixes, ih _ _ (by simpa using Nat.lt_succ_of_lt inside)]
      rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt inside)]

private theorem rowSuffixes_get {α : Type} (count : Nat) (entries : List α)
    (acc : Array (List α)) (i : Nat) (inside : i < count) :
    (rowSuffixes count entries acc)[acc.size + i]?.getD [] = entries.drop (i * rowStride) := by
  induction count generalizing entries acc i with
  | zero => omega
  | succ count ih =>
    cases entries with
    | nil => simp [rowSuffixes]
    | cons x xs =>
      rw [rowSuffixes]
      cases i with
      | zero =>
        simp only [Nat.add_zero, Nat.zero_mul, List.drop_zero]
        rw [rowSuffixes_prefix _ _ _ _ (by simp), Array.getElem?_push_size]
        rfl
      | succ i =>
        have offset : acc.size + (i + 1) = (acc.push (x :: xs)).size + i := by
          simp only [Array.size_push]
          omega
        rw [offset, ih _ _ _ (by omega), List.drop_drop, Nat.succ_mul, Nat.add_comm rowStride]

@[noinline] def rowChunks {α : Type} (fallback : α) (width : Nat) (positive : 0 < width)
    (entries : List α) : Boxed (Nat → α) :=
  match entries with
  | [] => ⟨fun _ => fallback, ()⟩
  | head :: tail =>
      let entries := head :: tail
      let suffixes := Thunk.mk fun _ => rowSuffixes ((width - 1) / rowStride + 1) entries #[]
      let more := Thunk.mk fun _ => rowChunks fallback (width + width) (by omega) (entries.drop width)
      ⟨fun i => if width ≤ i then more.get.value (i - width)
        else if i < rowStride then entries.getD i fallback
        else (suffixes.get[i / rowStride]?.getD [])[i % rowStride]?.getD fallback, ()⟩
termination_by entries.length
decreasing_by simp; omega

theorem rowChunks_get {α : Type} (fallback : α) (width : Nat) (positive : 0 < width)
    (entries : List α) (i : Nat) :
    (rowChunks fallback width positive entries).value i = entries[i]?.getD fallback := by
  cases entries with
  | nil => simp [rowChunks]
  | cons head tail =>
    rw [rowChunks]
    dsimp only
    split
    · rename_i outside
      change (rowChunks fallback (width + width) _ ((head :: tail).drop width)).value _ = _
      rw [rowChunks_get, List.getElem?_drop, Nat.add_sub_of_le outside]
    · rename_i inside
      split
      · exact List.getD_eq_getElem?_getD
      · have suffix := rowSuffixes_get ((width - 1) / rowStride + 1) (head :: tail) #[]
          (i / rowStride) (by unfold rowStride; omega)
        simp only [Array.size_empty, Nat.zero_add] at suffix
        change ((rowSuffixes _ _ #[])[i / rowStride]?.getD [])[i % rowStride]?.getD fallback = _
        rw [suffix, List.getElem?_drop, Nat.div_add_mod']
termination_by entries.length
decreasing_by simp; omega

@[noinline] def boxedRowByChunks {α : Type} : (entries : List α) → Boxed (Fin entries.length → α)
  | [] => ⟨Fin.elim0, ()⟩
  | head :: tail =>
      let rest := Thunk.mk fun _ => rowChunks head rowStride (by decide) tail
      ⟨fun i => match i.val with
        | 0 => head
        | j + 1 => rest.get.value j, ()⟩

@[csimp] theorem boxedRow_eq_byChunks : @boxedRow = @boxedRowByChunks := by
  funext α entries
  cases entries with
  | nil => rfl
  | cons head tail =>
    simp only [boxedRow, boxedRowByChunks, Boxed.mk.injEq, and_true]
    funext ⟨i, bound⟩
    cases i with
    | zero => rfl
    | succ i =>
      change Probability.IndexedList.getD (head :: tail) head (i + 1) = (rowChunks head rowStride _ tail).value i
      rw [Probability.IndexedList.getD_eq, rowChunks_get]
      rfl

@[trust_claim] theorem Curried.apply_map {entry image : Type} (function : entry → image) :
    {shape : Shape} →
      (tensor : Curried shape entry) →
      (index : Index shape) →
      (Curried.map function tensor).apply index = function (tensor.apply index)
  | [], _, _ => rfl
  | _ :: _, tensor, index => Curried.apply_map function (tensor index.1) index.2

end Shape

/-- A declaration's shape: for each sort, sort `0` first, its constructors, each
named by the sorts of its direct children. -/
abbrev Children := List (List (List Nat))

mutual

/-- A data type in RePPL's generative modeling language (`λCh`), naming the kind
of quantity a model parameter, latent variable, or observation can hold: numbers
with support bounds, Booleans, text atoms, pairs, tagged choices, fixed-shape
tensors, functions, suspended programs, and algebraic data such as lists.

`Ty` is the reified object-language type syntax. Base scalars cover `unit`,
`bool`, `atom`, `nat`, and domain-refined `real d`, while compound types add
`index shape`, `product`, `sum`, `arrow`, `tensor`, `thunk grade result`, and
inductive `data`.

**Obligations.** `Ty` classifies object-language syntax alone. Measure-theoretic
carriers and native execution separately require compatibility evidence such as
`FirstOrder`.

**Surface spelling.** Written in `ch def` headers with mathematical notation:
`Unit`, `𝔹`, `ℕ`, `ℝ`, `ℝ≥0`, `ℝ>0`, `𝕀`, `τ × σ`, `τ ⊕ σ`, `τ → σ`,
`List τ`, and `τ ^ [n]`. -/
@[api programs]
inductive Ty where
  /-- The type with one value. -/
  | unit
  /-- The Booleans. -/
  | bool
  /-- The symbols: strings compared for equality. -/
  | atom
  /-- The natural numbers. -/
  | nat
  /-- The reals lying in `domain`. -/
  | real (domain : Domain)
  /-- The finite positions of a tensor with the given shape. Its values are
  `Shape.Index shape`: one bounded coordinate per extent. The empty shape
  has one position, and a shape with a zero extent has none. -/
  | index (shape : Shape)
  /-- The pairs of a `left` and a `right`. -/
  | product (left right : Ty)
  /-- The values of `left` or of `right`, tagged by side. -/
  | sum (left right : Ty)
  /-- The functions from `argument` to `result`. -/
  | arrow (argument result : Ty)
  /-- A value of type `element` at each position of the finite shape.
  A tensor denotes a function from `Shape.Index shape` to the interpretation
  of `element`. The shape fixes its extents, including any zero extent. -/
  | tensor (shape : Shape) (element : Ty)
  /-- The suspended computations of `result` at `grade`. Forcing one runs it
  again, with fresh draws. -/
  | thunk (grade : Grade) (result : Ty)
  /-- The finite trees of one sort of a declaration: its shape, and a field type
  for each of its constructors. Identity is structural: two declarations with
  the same shape and fields are the same type. A sort past the last one, or a
  sort with no constructors, is empty. -/
  | data (children : Children) (fields : Fields children) (sort : Nat)

/-- The field types of a declaration, one list per sort of its shape. -/
inductive Fields : Children → Type where
  | nil : Fields []
  | cons {ctors : List (List Nat)} {rest : Children} :
      FieldList ctors → Fields rest → Fields (ctors :: rest)

/-- The field types of one sort, one per constructor. A field can't name the
declaration it sits in, so every recursive occurrence is a child. -/
inductive FieldList : List (List Nat) → Type where
  | nil : FieldList []
  | cons {children : List Nat} {rest : List (List Nat)} :
      Ty → FieldList rest → FieldList (children :: rest)
end
deriving instance DecidableEq for Ty, Fields, FieldList
deriving instance Repr for Ty, Fields, FieldList

/-- The constructors of a sort, none past the last sort. -/
def Children.ctors : Children → Nat → List (List Nat)
  | [], _ => []
  | ctors :: _, 0 => ctors
  | _ :: rest, sort + 1 => Children.ctors rest sort

/-- The signature of a declaration's trees: at each sort, its constructors'
positions, each with its children's sorts. It reads the shape alone, so every
declaration of one shape has one signature. -/
@[reducible] def Children.signature (children : Children) : Probability.Signature.{0, 0} Nat where
  Ctor := fun sort => Fin (Children.ctors children sort).length
  arity := fun sort ctor => ((Children.ctors children sort).get ctor).length
  childSort := fun sort ctor index => ((Children.ctors children sort).get ctor).get index

/-- A declaration's constructors are coded by their positions. -/
def Children.fibreCode (children : Children) : (Children.signature children).FibreCode where
  code := fun _ ctor => ctor.val
  code_injective := fun _ _ _ same => Fin.ext same

namespace Shape

/-- The lanes of a schema, read by position, are its range. -/
theorem enumerate_map (m : Nat) {α : Type} (term : Nat → α) :
    (Shape.enumerate [m]).map (fun lane => term lane.1.val) = (List.range m).map term := by
  have flatten : ∀ coordinates : List (Fin m),
      coordinates.flatMap (fun item => [(item, ())]) =
        coordinates.map (fun item => (item, ())) := by
    intro coordinates
    induction coordinates with
    | nil => rfl
    | cons item coordinates ih => exact congrArg (List.cons (item, ())) ih
  have whole : Shape.enumerate [m] = (List.finRange m).map (fun item => (item, ())) := flatten _
  rw [whole, List.map_map]
  apply List.ext_getElem (by simp)
  intro index first second
  simp

end Shape

end RePPL.Ch.Syntax.Type

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
