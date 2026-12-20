module

public import RePPL.Ch.Syntax
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# Closure types and the records that replace them

Defunctionalization replaces each closure of a program by a record: a tag that
names the closure's site, with a tuple of the locals the site captures. This
file fixes the types of that replacement.

- A **key** is a closure type: a function type or a thunk type.
- A key's **sites** are the `lam` or `thunk` occurrences that build its
  closures. They are laid out as a binary tree (`Layout`), and a site is a path
  in it. A leaf holds the types of the locals its site captures.
- A key's **record** is a sum over its sites of the tuples of their translated
  captures. A key with one site has a leaf and no tag. A key with no site has
  the empty index type as its record, since no closure of it is ever built.
- `translate` sends each key to its record and every other type to itself,
  structurally. The program context is never captured, so the variables a
  closure reads there are read again at each call.
- A **rank** orders the keys so that a site captures only types of lower
  level (`level`). Then no record contains itself, and realizing a record as
  the closure it stands for recurses on the rank. A closure that captures a
  closure of its own type is a chain, which this translation refuses
  (`Refusal.recursiveClosure`).

`Records` holds the layouts, the records and the rank of a program, with the
two equations that tie a record to its layout and the rank condition. The
untrusted compiler chooses them, and Lean checks the equations.
-/

namespace RePPL.Ch.Defun.Records

/-- A closure type: a function type, or the type of a suspended computation. -/
inductive Key where
  | arrow (argument result : Syntax.Type.Ty)
  | thunk (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty)
  deriving DecidableEq, Repr

namespace Key

/-- The type a key names. -/
@[reducible] def ty : Key → Syntax.Type.Ty
  | .arrow argument result => .arrow argument result
  | .thunk grade result => .thunk grade result

/-- The locals a site body binds above its captures: a function's argument,
and nothing for a thunk. -/
@[reducible] def parameters : Key → Syntax.Core.Ctx
  | .arrow argument _ => [argument]
  | .thunk _ _ => []

/-- A site body's judgment: a function's result value, or a thunk's code. -/
@[reducible] def body : Key → Syntax.Core.Judgment
  | .arrow _ result => .val result
  | .thunk grade result => .code grade result

end Key

/-- A right-nested tuple of types, closed by `unit`. -/
@[reducible] def tuple : List Syntax.Type.Ty → Syntax.Type.Ty
  | [] => .unit
  | ty :: types => .product ty (tuple types)

/-- One key's sites as a binary tree. A leaf is one site, given by the types of
the locals it captures. A node tags its halves as the two sides of a sum. -/
inductive Layout where
  | leaf (captures : Syntax.Core.Ctx)
  | node (left right : Layout)
  deriving DecidableEq, Repr

namespace Layout

/-- A layout's record type, given the translation of capture types: the sum
over its sites of the tuples of their translated captures. -/
@[reducible] def ty (translate : Syntax.Type.Ty → Syntax.Type.Ty) : Layout → Syntax.Type.Ty
  | .leaf captures => tuple (captures.map translate)
  | .node left right => .sum (left.ty translate) (right.ty translate)

/-- A site of a layout: the path to its leaf. -/
inductive Path : Layout → Type where
  | here {captures : Syntax.Core.Ctx} : Path (.leaf captures)
  | left {left right : Layout} : Path left → Path (.node left right)
  | right {left right : Layout} : Path right → Path (.node left right)

/-- The types of the locals a site captures. -/
@[reducible] def Path.captures : {layout : Layout} → Path layout → Syntax.Core.Ctx
  | .leaf captures, .here => captures
  | .node _ _, .left path => path.captures
  | .node _ _, .right path => path.captures

/-- The capture contexts of a layout's sites, from left to right. -/
def captures : Layout → List Syntax.Core.Ctx
  | .leaf captures => [captures]
  | .node left right => left.captures ++ right.captures

/-- The number of sites. -/
def size : Layout → Nat
  | .leaf _ => 1
  | .node left right => left.size + right.size

/-- A path's capture context is one of the layout's. -/
theorem Path.captures_mem :
    {layout : Layout} → (path : Path layout) → path.captures ∈ layout.captures
  | .leaf _, .here => List.mem_singleton_self _
  | .node _ _, .left path => List.mem_append_left _ path.captures_mem
  | .node _ _, .right path => List.mem_append_right _ path.captures_mem

end Layout

mutual
/-- Translate a type, given each key's record: a key becomes its record, and
every other type is translated structurally. A declaration translates its
fields. -/
@[reducible] def translate (record : Key → Syntax.Type.Ty) : Syntax.Type.Ty → Syntax.Type.Ty
  | .unit => .unit
  | .bool => .bool
  | .atom => .atom
  | .nat => .nat
  | .real domain => .real domain
  | .index shape => .index shape
  | .product left right => .product (translate record left) (translate record right)
  | .sum left right => .sum (translate record left) (translate record right)
  | .arrow argument result => record (.arrow argument result)
  | .tensor shape element => .tensor shape (translate record element)
  | .thunk grade result => record (.thunk grade result)
  | .data children fields sort => .data children (translateFields record fields) sort
/-- A declaration with every field translated. Its shape stays, so its trees
keep their signature. -/
@[reducible] def translateFields (record : Key → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} → Syntax.Type.Fields children → Syntax.Type.Fields children
  | _, .nil => .nil
  | _, .cons head tail => .cons (translateFieldList record head) (translateFields record tail)
/-- Constructors with every field translated. -/
@[reducible] def translateFieldList (record : Key → Syntax.Type.Ty) :
    {ctors : List (List Nat)} → Syntax.Type.FieldList ctors → Syntax.Type.FieldList ctors
  | _, .nil => .nil
  | _, .cons field tail => .cons (translate record field) (translateFieldList record tail)
end

mutual
/-- Whether a type holds no closure type. -/
def closureFree : Syntax.Type.Ty → Bool
  | .product left right => closureFree left && closureFree right
  | .sum left right => closureFree left && closureFree right
  | .arrow _ _ => false
  | .tensor _ element => closureFree element
  | .thunk _ _ => false
  | .data _ fields _ => fieldsClosureFree fields
  | .unit | .bool | .atom | .nat | .real _ | .index _ => true
/-- Whether no field of a declaration holds a closure type. -/
def fieldsClosureFree : {children : Syntax.Type.Children} → Syntax.Type.Fields children → Bool
  | _, .nil => true
  | _, .cons head tail => fieldListClosureFree head && fieldsClosureFree tail
/-- Whether no constructor's field holds a closure type. -/
def fieldListClosureFree : {ctors : List (List Nat)} → Syntax.Type.FieldList ctors → Bool
  | _, .nil => true
  | _, .cons field tail => closureFree field && fieldListClosureFree tail
end

mutual
/-- A type with no closure type in it translates to itself. -/
@[trust_claim] theorem translate_of_closureFree (record : Key → Syntax.Type.Ty) :
    {ty : Syntax.Type.Ty} → closureFree ty = true → translate record ty = ty
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .real _, _ | .index _, _ => rfl
  | .product left right, free =>
      (congr
        (congrArg Syntax.Type.Ty.product
          (translate_of_closureFree record (ty := left) (Bool.and_eq_true_iff.mp free).1))
        (translate_of_closureFree record (ty := right) (Bool.and_eq_true_iff.mp free).2) :
        Syntax.Type.Ty.product (translate record left) (translate record right) =
          Syntax.Type.Ty.product left right)
  | .sum left right, free =>
      (congr
        (congrArg Syntax.Type.Ty.sum
          (translate_of_closureFree record (ty := left) (Bool.and_eq_true_iff.mp free).1))
        (translate_of_closureFree record (ty := right) (Bool.and_eq_true_iff.mp free).2) :
        Syntax.Type.Ty.sum (translate record left) (translate record right) =
          Syntax.Type.Ty.sum left right)
  | .tensor shape element, free =>
      congrArg (Syntax.Type.Ty.tensor shape) (translate_of_closureFree record (ty := element) free)
  | .data children fields sort, free =>
      congrArg (Syntax.Type.Ty.data children · sort)
        (translateFields_of_closureFree record (fields := fields) free)
/-- A declaration with no closure type in it translates to itself. -/
@[trust_claim] theorem translateFields_of_closureFree (record : Key → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      {fields : Syntax.Type.Fields children} →
      fieldsClosureFree fields = true →
      translateFields record fields = fields
  | _, .nil, _ => rfl
  | _, .cons head tail, free =>
      (congr
        (congrArg Syntax.Type.Fields.cons
          (translateFieldList_of_closureFree record (fields := head)
            (Bool.and_eq_true_iff.mp free).1))
        (translateFields_of_closureFree record (fields := tail) (Bool.and_eq_true_iff.mp free).2) :
        Syntax.Type.Fields.cons (translateFieldList record head) (translateFields record tail) =
          Syntax.Type.Fields.cons head tail)
/-- Constructors with no closure type in them translate to themselves. -/
@[trust_claim] theorem translateFieldList_of_closureFree (record : Key → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      {fields : Syntax.Type.FieldList ctors} →
      fieldListClosureFree fields = true →
      translateFieldList record fields = fields
  | _, .nil, _ => rfl
  | children :: _, .cons field tail, free =>
      (congr
        (congrArg (Syntax.Type.FieldList.cons (children := children))
          (translate_of_closureFree record (ty := field) (Bool.and_eq_true_iff.mp free).1))
        (translateFieldList_of_closureFree record (fields := tail)
          (Bool.and_eq_true_iff.mp free).2) :
        Syntax.Type.FieldList.cons (children := children) (translate record field)
            (translateFieldList record tail) = Syntax.Type.FieldList.cons field tail)
end

/-- A sum of types translates to the sum of their translations. -/
theorem translate_sumOf (record : Key → Syntax.Type.Ty) :
    (types : List Syntax.Type.Ty) →
      translate record (Syntax.Type.Ty.sumOf types) =
        Syntax.Type.Ty.sumOf (types.map (translate record))
  | [] => rfl
  | [_] => rfl
  | ty :: next :: rest =>
      congrArg (Syntax.Type.Ty.sum (translate record ty)) (translate_sumOf record (next :: rest))

/-- A constructor's children translate to their translations. -/
theorem translate_children (record : Key → Syntax.Type.Ty) (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      translate record (Syntax.Type.Ty.children child head rest) =
        Syntax.Type.Ty.children (fun sort => translate record (child sort)) head rest
  | _, [] => rfl
  | head, next :: rest =>
      congrArg (Syntax.Type.Ty.product (translate record (child head)))
        (translate_children record child next rest)

/-- A constructor's part of a layer translates to the part of its translated field. -/
theorem translate_part (record : Key → Syntax.Type.Ty) (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      translate record (Syntax.Type.Ty.part child kids field) =
        Syntax.Type.Ty.part (fun sort => translate record (child sort)) kids
          (translate record field)
  | [], _ => rfl
  | head :: rest, field =>
      congrArg (Syntax.Type.Ty.product (translate record field))
        (translate_children record child head rest)

/-- The parts of a sort's constructors translate to the parts of their translations. -/
private def translatePartsAlgebra (record : Key → Syntax.Type.Ty) :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => True)
      (fun fields =>
        ∀ sort,
          (translateFields record fields).at sort = translateFieldList record (fields.at sort))
      (fun fields =>
        ∀ child : Nat → Syntax.Type.Ty,
          (fields.parts child).map (translate record) =
            (translateFieldList record fields).parts
              (fun sort => translate record (child sort))) where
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
  fieldsNil := fun _ => rfl
  fieldsCons := fun _ _ _ rest sort => by
    cases sort with
    | zero => rfl
    | succ sort => exact rest sort
  listNil := fun _ => rfl
  listCons := fun {kids _} field tail _ rest child => by
    change (Syntax.Type.Ty.part child kids field :: tail.parts child).map (translate record) = _
    simp only [List.map_cons]
    exact congr (congrArg List.cons (translate_part record child kids field)) (rest child)

theorem translate_parts (record : Key → Syntax.Type.Ty) (child : Nat → Syntax.Type.Ty)
    {ctors : List (List Nat)} (fields : Syntax.Type.FieldList ctors) :
    (fields.parts child).map (translate record) =
      (translateFieldList record fields).parts (fun sort => translate record (child sort)) :=
  Syntax.Type.Fold.TyFold.walkList (translatePartsAlgebra record) fields child

theorem translateFields_at (record : Key → Syntax.Type.Ty) {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat) :
    (translateFields record fields).at sort = translateFieldList record (fields.at sort) :=
  Syntax.Type.Fold.TyFold.walkFields (translatePartsAlgebra record) fields sort

/-- A sort's sum of parts translates to the translated constructors' sum of
parts, with children read through the translated child types. -/
theorem translate_sumOf_parts (record : Key → Syntax.Type.Ty) {child child' : Nat → Syntax.Type.Ty}
    (same : ∀ sort, translate record (child sort) = child' sort) {ctors : List (List Nat)}
    (fields : Syntax.Type.FieldList ctors) :
    translate record (Syntax.Type.Ty.sumOf (fields.parts child)) =
      Syntax.Type.Ty.sumOf ((translateFieldList record fields).parts child') := by
  rw [translate_sumOf, translate_parts,
    show (fun sort => translate record (child sort)) = child' from funext same]

/-- A layer translates to the translated declaration's layer, with children read
through the translated child types. -/
theorem translate_layerOver (record : Key → Syntax.Type.Ty) {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) {child child' : Nat → Syntax.Type.Ty}
    (same : ∀ sort, translate record (child sort) = child' sort) (sort : Nat) :
    translate record (fields.layerOver child sort) =
      (translateFields record fields).layerOver child' sort := by
  unfold Syntax.Type.Fields.layerOver
  rw [translateFields_at]
  exact translate_sumOf_parts record same (fields.at sort)

/-- A declaration's layer translates to the translated declaration's layer. -/
@[trust_claim] theorem translate_layer (record : Key → Syntax.Type.Ty)
    (children : Syntax.Type.Children) (fields : Syntax.Type.Fields children) (sort : Nat) :
    translate record (Syntax.Type.Ty.layer children fields sort) =
      Syntax.Type.Ty.layer children (translateFields record fields) sort :=
  translate_layerOver record fields (fun _ => rfl) sort

/-- A result read from a translated list is the translated result. -/
theorem translate_getD (record : Key → Syntax.Type.Ty) :
    (results : List Syntax.Type.Ty) →
      (sort : Nat) →
      translate record (results.getD sort .unit) = (results.map (translate record)).getD sort .unit
  | [], 0 | [], _ + 1 | _ :: _, 0 => rfl
  | _ :: rest, sort + 1 => translate_getD record rest sort

mutual
/-- The level of a type under a rank of keys: one above the highest rank of a
key that occurs in it outside every other key, and zero when it holds none. -/
def level (rank : Key → Nat) : Syntax.Type.Ty → Nat
  | .product left right => max (level rank left) (level rank right)
  | .sum left right => max (level rank left) (level rank right)
  | .arrow argument result => rank (.arrow argument result) + 1
  | .tensor _ element => level rank element
  | .thunk grade result => rank (.thunk grade result) + 1
  | .data _ fields _ => fieldsLevel rank fields
  | _ => 0
/-- The highest level of a declaration's fields. -/
def fieldsLevel (rank : Key → Nat) :
    {children : Syntax.Type.Children} → Syntax.Type.Fields children → Nat
  | _, .nil => 0
  | _, .cons head tail => max (fieldListLevel rank head) (fieldsLevel rank tail)
/-- The highest level of a sort's fields. -/
def fieldListLevel (rank : Key → Nat) :
    {ctors : List (List Nat)} → Syntax.Type.FieldList ctors → Nat
  | _, .nil => 0
  | _, .cons field tail => max (level rank field) (fieldListLevel rank tail)
end

/-- The records of a program's closures. Each key has its sites laid out, or
none, and a record type. A key's record with sites is the record type of its
layout, and without sites the empty index type. Every capture of a key's site
has a level at most the key's rank, so no record contains itself. -/
@[trust_claim] structure _root_.RePPL.Ch.Defun.Records where
  layout : Key → Option Layout
  record : Key → Syntax.Type.Ty
  rank : Key → Nat
  record_some : ∀ {key : Key} {sites : Layout}, layout key = some sites →
    record key = sites.ty (translate record)
  record_none : ∀ {key : Key}, layout key = none → record key = .index [0]
  ranked : ∀ {key : Key} {sites : Layout}, layout key = some sites →
    ∀ (path : sites.Path), ∀ capture ∈ path.captures, level rank capture ≤ rank key

namespace Records

variable (records : Records)

/-- A type's translation under these records. -/
@[reducible] def _root_.RePPL.Ch.Defun.Records.ty : Syntax.Type.Ty → Syntax.Type.Ty :=
  translate records.record

/-- A context's translation, type by type. -/
@[reducible] def _root_.RePPL.Ch.Defun.Records.ctx (context : Syntax.Core.Ctx) : Syntax.Core.Ctx :=
  context.map records.ty

/-- A judgment's translation. Code keeps its grade. -/
@[reducible] def _root_.RePPL.Ch.Defun.Records.judgment :
    Syntax.Core.Judgment → Syntax.Core.Judgment
  | .val ty => .val (records.ty ty)
  | .code grade ty => .code grade (records.ty ty)
  | .args types => .args (types.map records.ty)

end Records

/-- The largest translated program the translation accepts from a source of
`source` nodes: eight times the source and 64 nodes more. A key called at many
places with many sites can grow the program by more, and the translation
refuses it (`Refusal.dispatchGrowth`). -/
def growthBudget (source : Nat) : Nat := 8 * source + 64

/-- Why the translation refuses a program. -/
inductive Refusal where
  /-- `mem` builds a function with no lambda site. Over an infinite key its
  table is infinite, and no finite record holds it. -/
  | memoFunction
  /-- A site of this key captures a closure of the same key, so its record
  would contain itself. The closure is a chain. -/
  | recursiveClosure (key : Key)
  /-- A fixed point binds a recursive state call. -/
  | recursion
  /-- A site body of this key normalizes, memoizes, recurses, promotes or
  fails. Its closure need not have a meaning at every capture, or would answer
  the zero law there. -/
  | partialSite (key : Key)
  /-- The program context or the result holds a closure type, so a closure
  would cross the program's boundary. -/
  | functionBoundary
  /-- A site of this key calls a closure of the same key, so inlining its
  dispatch would not end. -/
  | dispatchCycle (key : Key)
  /-- The translated program is larger than `growthBudget` of the source. -/
  | dispatchGrowth (source target : Nat)
  /-- A construct the translation does not reach. -/
  | betaLimit
  | unsupported (construct : String)
  deriving DecidableEq, Repr

namespace Refusal

/-- The reason derive reports for a refusal. -/
def message : Refusal → String
  | .memoFunction => "a memoized function has no lambda site, and no finite record holds its table"
  | .recursiveClosure key =>
      s!"a closure of {repr key} captures a closure of its own type: a chain, which needs a loop"
  | .recursion => "automatic defunctionalization does not plan `fix`; use a checked recursive translation"
  | .partialSite key =>
      s!"automatic safety was not established for a site of {repr key}; provide checked source-site safety"
  | .dispatchCycle key =>
      s!"a site of {repr key} calls a closure of its own type, so inlined dispatch would not end"
  | .functionBoundary => "a closure type crosses the program's context or result"
  | .dispatchGrowth source target =>
      s!"inlined dispatch grows {source} nodes to {target}, above the budget {growthBudget source}"
  | .betaLimit => "administrative beta analysis exhausted its reduction budget"
  | .unsupported construct => s!"defunctionalization does not reach {construct}"

end Refusal

end RePPL.Ch.Defun.Records

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
