module

public import RePPL.Api
public import Probability.Discrete.NNRat
public import Probability.Tree
public import Init.Data.List.FinRange
import RePPL.Meta.ArmEquations
public import RePPL.Ch.Syntax.Type
public import RePPL.Ch.Syntax.List.Declaration
public import RePPL.Ch.Syntax.Type.Fold
public meta import RePPL.Ch.Syntax.Type.FoldStep
meta import RePPL.Meta.ArmEquations
public meta import RePPL.Meta.ArmEquations.Simproc
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Type.Grade
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Core

open Probability.Discrete

/-- The field types of a sort, none past the last sort. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Fields.at :
    {children : Type.Children} →
      Type.Fields children →
      (sort : Nat) →
      Type.FieldList (Type.Children.ctors children sort)
  | _, .nil, _ => .nil
  | _, .cons head _, 0 => head
  | _, .cons _ tail, sort + 1 => tail.at sort

/-- The right-nested sum of the types, with no wrapper on the last. No types
give the empty index type. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Ty.sumOf : List Type.Ty → Type.Ty
  | [] => .index [0]
  | [ty] => ty
  | ty :: rest => .sum ty (sumOf rest)

/-- The right-nested product of the types, with no wrapper on the last. No
types give `unit`. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.productOf : List Type.Ty → Type.Ty
  | [] => .unit
  | [ty] => ty
  | ty :: rest => .product ty (productOf rest)

/-- A constructor's children read through `child`, right-nested, with no wrapper
on the last. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Ty.children (child : Nat → Type.Ty) :
    Nat → List Nat → Type.Ty
  | head, [] => child head
  | head, next :: rest => .product (child head) (RePPL.Ch.Syntax.Type.Ty.children child next rest)

/-- One constructor's part of a layer: its field, paired with its children's
types read through `child` when it has any. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Ty.part (child : Nat → Type.Ty) :
    List Nat → Type.Ty → Type.Ty
  | [], field => field
  | head :: rest, field => .product field (Type.Ty.children child head rest)

/-- One part of a layer per constructor. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.FieldList.parts (child : Nat → Type.Ty) :
    {ctors : List (List Nat)} → Type.FieldList ctors → List Type.Ty
  | _, .nil => []
  | children :: _, .cons field rest => Type.Ty.part child children field :: rest.parts child

/-- One layer of a declaration at a sort, with each child of sort `c` typed
`child c`: the sum over the sort's constructors of their parts. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Fields.layerOver {children : Type.Children}
    (fields : Type.Fields children) (child : Nat → Type.Ty) (sort : Nat) : Type.Ty :=
  Type.Ty.sumOf ((fields.at sort).parts child)

/-- One layer of a declaration at a sort, its children trees. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Ty.layer (children : Type.Children)
    (fields : Type.Fields children) (sort : Nat) : Type.Ty :=
  fields.layerOver (.data children fields) sort

/-- One layer of a declaration at a sort, with each child of sort `c` replaced
by `results[c]`, or `unit` past the end. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Ty.layerWith {children : Type.Children}
    (fields : Type.Fields children) (results : List Type.Ty) (sort : Nat) : Type.Ty :=
  fields.layerOver (fun child => results.getD child .unit) sort

/-- One arrow per sort of a declaration, right-nested with no wrapper on the
last: from the sort's layer with children read through `child` to `result` at
the sort. It follows the declaration, so reading one sort's arrow is a
projection and needs no transport. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Fields.algebraOver (child : Nat → Type.Ty) :
    {children : Type.Children} → Type.Fields children → (Nat → Type.Ty) → Type.Ty
  | _, .nil, _ => .unit
  | _, .cons head .nil, result => .arrow (Type.Ty.sumOf (head.parts child)) (result 0)
  | _, .cons head (.cons next rest), result =>
      .product (.arrow (Type.Ty.sumOf (head.parts child)) (result 0))
        (RePPL.Ch.Syntax.Type.Fields.algebraOver child (.cons next rest) fun sort =>
          result (sort + 1))

/-- A fold's algebra over a declaration: for each sort, a function from its
layer with children replaced by their results to its own result. -/
@[reducible] def _root_.RePPL.Ch.Syntax.Type.Ty.algebra {children : Type.Children}
    (fields : Type.Fields children) (results : List Type.Ty) : Type.Ty :=
  fields.algebraOver (fun child => results.getD child .unit) fun sort => results.getD sort .unit

/-- Checked rank-one arithmetic carries below, above, or inside, with a
wrapped index in every arm. -/
abbrev Checked (extent : Nat) : Type.Ty :=
  .sum (.sum (.index [extent]) (.index [extent])) (.index [extent])

inductive IndexArith where
  | add
  | sub
  deriving DecidableEq, Repr

/-- Exact arithmetic on indices. An empty left extent has no input, so its
positivity follows from the input index rather than an external premise. -/
def IndexArith.eval {n m : Nat} (op : IndexArith) (left : Type.Shape.Index [n])
    (right : Type.Shape.Index [m]) :
    (Type.Shape.Index [n] ⊕ Type.Shape.Index [n]) ⊕ Type.Shape.Index [n] :=
  let positive : 0 < n := Nat.zero_lt_of_lt left.1.isLt
  match op with
  | .add =>
      if inside : left.1.val + right.1.val < n then .inr (⟨left.1.val + right.1.val, inside⟩, ())
      else .inl (.inr (⟨(left.1.val + right.1.val) % n, Nat.mod_lt _ positive⟩, ()))
  | .sub =>
      if _inside : right.1.val ≤ left.1.val then
        .inr (⟨left.1.val - right.1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) left.1.isLt⟩, ())
      else .inl (.inl (⟨(left.1.val + n - right.1.val % n) % n, Nat.mod_lt _ positive⟩, ()))

namespace TyFold.Lazy

def totalAlgebra :
    Type.Fold.TyFold.Lazy.Algebra (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) where
  unit := true
  bool := true
  atom := true
  nat := true
  real := fun _ => true
  index := fun _ => true
  product := fun _ _ left right => left () && right ()
  sum := fun _ _ left right => left () && right ()
  arrow := fun _ _ left right => left () && right ()
  tensor := fun _ _ element => element ()
  thunk := fun _ _ _ => false
  data := fun _ _ _ fields => fields ()
  fieldsNil := true
  fieldsCons := fun _ _ head tail => head () && tail ()
  listNil := true
  listCons := fun _ _ field tail => field () && tail ()

end TyFold.Lazy

/-- The total simply typed value fragment contains no suspended computation. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.total (ty : Type.Ty) : Bool :=
  Type.Fold.TyFold.Lazy.walk TyFold.Lazy.totalAlgebra ty

/-- Every field of every sort is total. -/
def _root_.RePPL.Ch.Syntax.Type.Fields.total {children : Type.Children}
    (fields : Type.Fields children) : Bool :=
  Type.Fold.TyFold.Lazy.walkFields TyFold.Lazy.totalAlgebra fields

/-- Every constructor's field is total. -/
def _root_.RePPL.Ch.Syntax.Type.FieldList.total {ctors : List (List Nat)}
    (fields : Type.FieldList ctors) : Bool :=
  Type.Fold.TyFold.Lazy.walkList TyFold.Lazy.totalAlgebra fields

run_meta Type.FoldStep.addTyFoldUnfolding ``Type.Ty.total ``Type.Fields.total ``Type.FieldList.total `RePPL.Ch.Syntax.Type.Fold.TyFold.Lazy

dsimproc_decl _root_.RePPL.Ch.Syntax.Type.Ty.total_step (RePPL.Ch.Syntax.Type.Ty.total _) := fun e => RePPL.Ch.Syntax.Type.FoldStep.foldStep 0 e
dsimproc_decl _root_.RePPL.Ch.Syntax.Type.Fields.total_step (RePPL.Ch.Syntax.Type.Fields.total _) := fun e => RePPL.Ch.Syntax.Type.FoldStep.foldStep 1 e
dsimproc_decl _root_.RePPL.Ch.Syntax.Type.FieldList.total_step (RePPL.Ch.Syntax.Type.FieldList.total _) := fun e => RePPL.Ch.Syntax.Type.FoldStep.foldStep 1 e

/-- What `Ty.total` reads at each constructor but a data type's, for `simp` to
read without realizing `Ty.total`'s equations in the client's module. A term
macro, so `simp` keeps no auxiliary equation of the walk. A reduction interface
and no traversal: the walk is `Ty.total`. -/
macro "total_reads" : term =>
  `((⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, (fun element => by
        change ((true && (element.total && true)) && true) = element.total
        cases element.total <;> rfl),
      fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩ :
    (∀ left right : Type.Ty, (Type.Ty.product left right).total = (left.total && right.total)) ∧
    (∀ left right : Type.Ty, (Type.Ty.sum left right).total = (left.total && right.total)) ∧
    (∀ argument result : Type.Ty, (Type.Ty.arrow argument result).total =
      (argument.total && result.total)) ∧
    (∀ (shape : Type.Shape) (element : Type.Ty), (Type.Ty.tensor shape element).total = element.total) ∧
    (∀ element : Type.Ty, (Type.Ty.list element).total = element.total) ∧
    (∀ shape : Type.Shape, (Type.Ty.index shape).total = true) ∧
    (∀ grade result, (Type.Ty.thunk grade result).total = false) ∧
    (∀ domain : Type.Domain, (Type.Ty.real domain).total = true) ∧
    Type.Ty.unit.total = true ∧ Type.Ty.bool.total = true ∧ Type.Ty.atom.total = true ∧
    Type.Ty.nat.total = true))

/-- The list of types of all input parameters and locally bound variables in
scope for a `λCh` expression or generative model.

In core syntax, `Ctx` is `List Type.Ty` ordered innermost first, so each new
binder (`let x ← ...` or a function parameter) prepends its type to the head of
the context. In surface judgments (`[a, b] ⊢ τ`), contexts are written outermost
first and reversed internally into `Ctx`. -/
abbrev Ctx := List Type.Ty

/-- Explicit carriers and deterministic operations for Church base values.

The continuous interpretation instantiates these fields with its analytic
carriers. The exact finite interpretation may instead choose rational carriers.
-/
structure Base where
  real : Type
  In : Type.Domain → real → Prop
  in_all (x : real) : In .all x
  mono {d e : Type.Domain} {x : real} : d ≤ e → In d x → In e x
  rat : Rat → real
  rat_mem {d : Type.Domain} {q : Rat} : d.HoldsRat q = true → In d (rat q)
  /-- Clamp a real at zero: a negative value becomes zero and any other value
  keeps its numeric value. -/
  clamp : real → real
  clamp_mem (x : real) : In .nonneg (clamp x)
  /-- A real read as one in `d` where it is: the value on the right where the
  real lies in `d`, and the unit on the left everywhere else. -/
  classify (d : Type.Domain) : real → Unit ⊕ { x : real // In d x }
  classify_inr {d : Type.Domain} {x : real} {y : { x : real // In d x }} :
    classify d x = .inr y → y.val = x
  add : real → real → real
  add_mem {d e r : Type.Domain} {x y : real} : Type.Domain.addRow d e = some r →
    In d x → In e y → In r (add x y)
  mul : real → real → real
  mul_mem {d e r : Type.Domain} {x y : real} : Type.Domain.mulRow d e = some r →
    In d x → In e y → In r (mul x y)
  sub : real → real → real
  neg : real → real
  /-- A real divided by a nonzero real. -/
  div : real → { y : real // In .nonzero y } → real
  div_mem {d e r : Type.Domain} {x y : real} (row : Type.Domain.divRow d e = some r)
    (left : In d x) (right : In e y) :
    In r (div x ⟨y, mono (Type.Domain.divRow_le row) right⟩)
  /-- The square root of a nonnegative, which is nonnegative, and positive at a
  positive. -/
  sqrt : { x : real // In .nonneg x } → real
  sqrt_mem {d r : Type.Domain} {x : real} (row : Type.Domain.sqrtRow d = some r) (holds : In d x) :
    In r (sqrt ⟨x, mono (Type.Domain.sqrtRow_le row) holds⟩)
  /-- The exponential of a real, which is positive. -/
  exp : real → real
  exp_mem (x : real) : In .positive (exp x)
  /-- The logarithm of a positive real, which is a real. Its argument is
  positive, so it needs no convention at zero. -/
  log : { x : real // In .positive x } → real
  /-- The logarithm of Euler's Gamma at a positive real, which is a real. -/
  lgamma : { x : real // In .positive x } → real
  /-- `log (1 + x)` of a real above `-1`, where `1 + x` is positive. -/
  log1p : { x : real // In .aboveMinusOne x } → real
  /-- The sine of a real. -/
  sin : real → real
  /-- The cosine of a real. -/
  cos : real → real
  /-- The arctangent of a real, which lies strictly between `-π/2` and `π/2`. -/
  atan : real → real
  /-- The standard Gaussian distribution function Φ at a real, which is a
  probability. -/
  normalCdf : real → real
  normalCdf_mem (x : real) : In .unitInterval (normalCdf x)
  /-- `log Φ(x)` at a real, which is nonpositive. -/
  logNormalCdf : real → real
  /-- The hyperbolic tangent of a real, bounded strictly inside `(-1, 1)`. -/
  tanh : real → real
  /-- The logistic sigmoid `1 / (1 + exp (-x))`, lying in `[0, 1]`. -/
  logistic : real → real
  logistic_mem (x : real) : In .unitInterval (logistic x)
  /-- The constant π, which is positive. -/
  pi : real
  pi_mem : In .positive pi
  /-- The floor of a real as a natural: `⌊x⌋` at `x ≥ 0`, and zero below. -/
  natFloor : real → Nat
  lt : real → real → Bool

abbrev Base.Refined (base : Base) (d : Type.Domain) : Type := { x : base.real // base.In d x }

/-- The operations a tensor reduction combines entries with. Each is
commutative and associative, so no interpretation depends on the order of
combination, and a compiled reduction may run sequentially, as a tree, or in
lanes. New operations are cases here, not new syntax. -/
inductive Reduction where
  | sum
  | max
  | min
  | prod
  deriving DecidableEq, Repr

/-- The numeric carriers a reduction ranges over. Every operation is admitted
at each of them. -/
inductive Numeric : Type.Ty → Type where
  | real (domain : Type.Domain) (row : Type.Domain.numericRow domain = true) : Numeric (.real domain)
  deriving DecidableEq, Repr

/-- The domain of a numeric carrier. -/
def Numeric.domain : {ty : Type.Ty} → Numeric ty → Type.Domain
  | _, .real domain _ => domain

/-- Reduce a tensor over one carrier, given that carrier's arithmetic and
comparison. A sum or product starts from its unit. A maximum or minimum starts
from the first entry, because no real is a unit for it, and a tensor with no
entries reduces to zero by convention. On the nonnegative carrier
zero is the unit of the maximum, so only the minimum uses that convention there.
Every carrier's reduction is this one definition, so they cannot disagree. -/
def Reduction.apply {α : Type} {shape : Type.Shape} (add mul : α → α → α) (lt : α → α → Bool)
    (zero one : α) : Reduction → (Type.Shape.Index shape → α) → α
  | .sum => Type.Shape.fold add zero
  | .prod => Type.Shape.fold mul one
  | .max => Type.Shape.foldFirst (fun left right => bif lt left right then right else left) zero
  | .min => Type.Shape.foldFirst (fun left right => bif lt left right then left else right) zero

/-- Reduce a tensor of reals in a numeric domain with the base's arithmetic. -/
def Base.reduceAt (base : Base) {shape : Type.Shape} (op : Reduction) (d : Type.Domain)
    (row : Type.Domain.numericRow d = true) :
    (Type.Shape.Index shape → base.Refined d) → base.Refined d :=
  op.apply
    (fun x y =>
      ⟨base.add x.val y.val, base.add_mem (Type.Domain.numeric_add row) x.property y.property⟩)
    (fun x y =>
      ⟨base.mul x.val y.val, base.mul_mem (Type.Domain.numeric_mul row) x.property y.property⟩)
    (fun x y => base.lt x.val y.val) ⟨base.rat 0, base.rat_mem (Type.Domain.numeric_zero row)⟩
    ⟨base.rat 1, base.rat_mem (Type.Domain.numeric_one row)⟩

/-- Axis-pairing specification for a batched tensor contraction (`dotGeneral`):
`lhsBatch` and `rhsBatch` name paired batch axes preserved in the output,
`lhsContract` and `rhsContract` name paired contracting axes summed over, and
all remaining axes become free output axes in ascending order
(`batch ++ lhsFree ++ rhsFree`). -/
structure DotGeneralSpec where
  lhsBatch : List Nat
  rhsBatch : List Nat
  lhsContract : List Nat
  rhsContract : List Nat
  deriving DecidableEq, Repr

namespace DotGeneralSpec

/-- Whether every axis in `axes` is strictly below `rank` and pairwise distinct. -/
def axesDistinctIn (rank : Nat) (axes : List Nat) : Bool :=
  let rec go (seen : List Nat) : List Nat → Bool
    | [] => true
    | axis :: rest => axis < rank && !seen.contains axis && go (axis :: seen) rest
  go [] axes

/-- Whether paired axis lists have the same length, stay in bounds, and agree on extents. -/
def matchingExtents (lhsShape rhsShape : Type.Shape) : List Nat → List Nat → Bool
  | [], [] => true
  | lhsAxis :: lhsRest, rhsAxis :: rhsRest =>
      match lhsShape[lhsAxis]?, rhsShape[rhsAxis]? with
      | some lhsExtent, some rhsExtent =>
          lhsExtent == rhsExtent && matchingExtents lhsShape rhsShape lhsRest rhsRest
      | _, _ => false
  | _, _ => false

/-- Axes below `rank` not appearing in `used`, in ascending order. -/
def freeAxes (rank : Nat) (used : List Nat) : List Nat :=
  (List.range rank).filter fun axis => !used.contains axis

/-- Extents extracted from `shape` along `axes`. -/
def shapeAlong (shape : Type.Shape) (axes : List Nat) : Type.Shape :=
  axes.map fun axis => shape.getD axis 0

def batchShape (spec : DotGeneralSpec) (lhsShape : Type.Shape) : Type.Shape :=
  shapeAlong lhsShape spec.lhsBatch

def contractShape (spec : DotGeneralSpec) (lhsShape : Type.Shape) : Type.Shape :=
  shapeAlong lhsShape spec.lhsContract

def lhsFreeAxes (spec : DotGeneralSpec) (lhsShape : Type.Shape) : List Nat :=
  freeAxes lhsShape.length (spec.lhsBatch ++ spec.lhsContract)

def rhsFreeAxes (spec : DotGeneralSpec) (rhsShape : Type.Shape) : List Nat :=
  freeAxes rhsShape.length (spec.rhsBatch ++ spec.rhsContract)

def lhsFreeShape (spec : DotGeneralSpec) (lhsShape : Type.Shape) : Type.Shape :=
  shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)

def rhsFreeShape (spec : DotGeneralSpec) (rhsShape : Type.Shape) : Type.Shape :=
  shapeAlong rhsShape (spec.rhsFreeAxes rhsShape)

def validShapes (spec : DotGeneralSpec) (lhsShape rhsShape : Type.Shape) : Bool :=
  axesDistinctIn lhsShape.length (spec.lhsBatch ++ spec.lhsContract) &&
  axesDistinctIn rhsShape.length (spec.rhsBatch ++ spec.rhsContract) &&
  matchingExtents lhsShape rhsShape spec.lhsBatch spec.rhsBatch &&
  matchingExtents lhsShape rhsShape spec.lhsContract spec.rhsContract

def outputShape (spec : DotGeneralSpec) (lhsShape rhsShape : Type.Shape) : Type.Shape :=
  spec.batchShape lhsShape ++ (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)

def outputShape? (spec : DotGeneralSpec) (lhsShape rhsShape : Type.Shape) : Option Type.Shape :=
  if spec.validShapes lhsShape rhsShape then some (spec.outputShape lhsShape rhsShape) else none

def indexSplit : {left right : Type.Shape} → Type.Shape.Index (left ++ right) →
    Type.Shape.Index left × Type.Shape.Index right
  | [], _, index => ((), index)
  | _ :: _, _, (coord, rest) =>
      let (leftIndex, rightIndex) := indexSplit rest
      ((coord, leftIndex), rightIndex)

def ofCoords : (shape : Type.Shape) →
    ((axis : Fin shape.length) → Fin (shape.getD axis.val 0)) →
    Type.Shape.Index shape
  | [], _ => ()
  | _ :: rest, coord =>
      (coord ⟨0, Nat.succ_pos _⟩,
        ofCoords rest fun axis => coord ⟨axis.val + 1, Nat.succ_lt_succ axis.isLt⟩)

def findAxisCoord (shape : Type.Shape) (target : Nat) :
    (axes : List Nat) → Type.Shape.Index (shapeAlong shape axes) →
    Option (Fin (shape.getD target 0))
  | [], _ => none
  | axis :: rest, (coord, tail) =>
      if h : axis = target then
        some (h ▸ coord)
      else
        findAxisCoord shape target rest tail

theorem findAxisCoord_none_iff (shape : Type.Shape) (target : Nat) :
    (axes : List Nat) → (index : Type.Shape.Index (shapeAlong shape axes)) →
    (findAxisCoord shape target axes index = none ↔ target ∉ axes)
  | [], _ => by simp [findAxisCoord]
  | axis :: rest, (coord, tail) => by
      simp only [findAxisCoord]
      by_cases h : axis = target
      · subst h
        simp
      · simp [h, findAxisCoord_none_iff shape target rest tail, Ne.symm h]

theorem matchingExtents_head {lhsShape rhsShape : Type.Shape} {a b : Nat} {as bs : List Nat}
    (h : matchingExtents lhsShape rhsShape (a :: as) (b :: bs) = true) :
    lhsShape.getD a 0 = rhsShape.getD b 0 ∧ matchingExtents lhsShape rhsShape as bs = true := by
  simp only [matchingExtents] at h
  cases ha : lhsShape[a]? with
  | none => simp [ha] at h
  | some d1 =>
      cases hb : rhsShape[b]? with
      | none => simp [ha, hb] at h
      | some d2 =>
          simp only [ha, hb, Bool.and_eq_true, beq_iff_eq] at h
          refine ⟨?_, h.2⟩
          simp only [List.getD_eq_getElem?_getD, ha, hb, Option.getD_some, h.1]

def findPairedAxisCoord (lhsShape rhsShape : Type.Shape) (target : Nat) :
    (lhsAxes rhsAxes : List Nat) →
    matchingExtents lhsShape rhsShape lhsAxes rhsAxes = true →
    Type.Shape.Index (shapeAlong lhsShape lhsAxes) →
    Option (Fin (rhsShape.getD target 0))
  | [], [], _, _ => none
  | a :: as, b :: bs, hmatch, (coord, tail) =>
      let ⟨heq, htail⟩ := matchingExtents_head hmatch
      if hb : b = target then
        some ((heq.trans (congrArg (fun axis => rhsShape.getD axis 0) hb)) ▸ coord)
      else
        findPairedAxisCoord lhsShape rhsShape target as bs htail tail
  | [], _ :: _, hmatch, _ => absurd hmatch (by simp [matchingExtents])
  | _ :: _, [], hmatch, _ => absurd hmatch (by simp [matchingExtents])

theorem findPairedAxisCoord_none_iff (lhsShape rhsShape : Type.Shape) (target : Nat) :
    (lhsAxes rhsAxes : List Nat) →
    (hmatch : matchingExtents lhsShape rhsShape lhsAxes rhsAxes = true) →
    (index : Type.Shape.Index (shapeAlong lhsShape lhsAxes)) →
    (findPairedAxisCoord lhsShape rhsShape target lhsAxes rhsAxes hmatch index = none ↔
      target ∉ rhsAxes)
  | [], [], _, _ => by simp [findPairedAxisCoord]
  | a :: as, b :: bs, hmatch, (coord, tail) => by
      simp only [findPairedAxisCoord]
      by_cases hb : b = target
      · subst hb
        simp
      · simp [hb, findPairedAxisCoord_none_iff lhsShape rhsShape target as bs
          (matchingExtents_head hmatch).2 tail, Ne.symm hb]
  | [], _ :: _, hmatch, _ => absurd hmatch (by simp [matchingExtents])
  | _ :: _, [], hmatch, _ => absurd hmatch (by simp [matchingExtents])

theorem validShapes_of_outputShape? {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Type.Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    spec.validShapes lhsShape rhsShape = true := by
  unfold outputShape? at valid
  cases hv : spec.validShapes lhsShape rhsShape <;> simp [hv] at valid
  rfl

theorem outputShape_of_outputShape? {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Type.Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    spec.outputShape lhsShape rhsShape = outShape := by
  unfold outputShape? at valid
  cases hv : spec.validShapes lhsShape rhsShape <;> simp [hv] at valid
  exact valid

theorem matchingBatch_of_valid {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Type.Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    matchingExtents lhsShape rhsShape spec.lhsBatch spec.rhsBatch = true := by
  have hv := validShapes_of_outputShape? valid
  simp only [validShapes, Bool.and_eq_true] at hv
  exact hv.1.2

theorem matchingContract_of_valid {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Type.Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    matchingExtents lhsShape rhsShape spec.lhsContract spec.rhsContract = true := by
  have hv := validShapes_of_outputShape? valid
  simp only [validShapes, Bool.and_eq_true] at hv
  exact hv.2

/-- Route an output position and contracting position to the left operand's index. -/
def lhsIndex {lhsShape rhsShape outShape : Type.Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Type.Shape.Index outShape)
    (kIdx : Type.Shape.Index (spec.contractShape lhsShape)) :
    Type.Shape.Index lhsShape :=
  let (batchIdx, freeIdx) := indexSplit ((outputShape_of_outputShape? valid).symm ▸ outIdx)
  let (lhsFreeIdx, _) := indexSplit freeIdx
  ofCoords lhsShape fun axis =>
    match hBatch : findAxisCoord lhsShape axis.val spec.lhsBatch batchIdx with
    | some coord => coord
    | none =>
        match hContract : findAxisCoord lhsShape axis.val spec.lhsContract kIdx with
        | some coord => coord
        | none =>
            match hFree : findAxisCoord lhsShape axis.val (spec.lhsFreeAxes lhsShape) lhsFreeIdx with
            | some coord => coord
            | none =>
                False.elim (by
                  have hnb := (findAxisCoord_none_iff lhsShape axis.val spec.lhsBatch batchIdx).mp hBatch
                  have hnc := (findAxisCoord_none_iff lhsShape axis.val spec.lhsContract kIdx).mp hContract
                  have hnf := (findAxisCoord_none_iff lhsShape axis.val (spec.lhsFreeAxes lhsShape) lhsFreeIdx).mp hFree
                  apply hnf
                  simp [lhsFreeAxes, freeAxes, List.mem_filter, List.mem_range, axis.isLt, hnb, hnc])

/-- Route an output position and contracting position to the right operand's index. -/
def rhsIndex {lhsShape rhsShape outShape : Type.Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Type.Shape.Index outShape)
    (kIdx : Type.Shape.Index (spec.contractShape lhsShape)) :
    Type.Shape.Index rhsShape :=
  let (batchIdx, freeIdx) := indexSplit ((outputShape_of_outputShape? valid).symm ▸ outIdx)
  let (_, rhsFreeIdx) := indexSplit freeIdx
  let hBatchMatch := matchingBatch_of_valid valid
  let hContractMatch := matchingContract_of_valid valid
  ofCoords rhsShape fun axis =>
    match hBatch : findPairedAxisCoord lhsShape rhsShape axis.val spec.lhsBatch spec.rhsBatch hBatchMatch batchIdx with
    | some coord => coord
    | none =>
        match hContract : findPairedAxisCoord lhsShape rhsShape axis.val spec.lhsContract spec.rhsContract hContractMatch kIdx with
        | some coord => coord
        | none =>
            match hFree : findAxisCoord rhsShape axis.val (spec.rhsFreeAxes rhsShape) rhsFreeIdx with
            | some coord => coord
            | none =>
                False.elim (by
                  have hnb := (findPairedAxisCoord_none_iff lhsShape rhsShape axis.val spec.lhsBatch spec.rhsBatch hBatchMatch batchIdx).mp hBatch
                  have hnc := (findPairedAxisCoord_none_iff lhsShape rhsShape axis.val spec.lhsContract spec.rhsContract hContractMatch kIdx).mp hContract
                  have hnf := (findAxisCoord_none_iff rhsShape axis.val (spec.rhsFreeAxes rhsShape) rhsFreeIdx).mp hFree
                  apply hnf
                  simp [rhsFreeAxes, freeAxes, List.mem_filter, List.mem_range, axis.isLt, hnb, hnc])

end DotGeneralSpec

/-- Batched tensor contraction over a numeric domain with the base's arithmetic. -/
def Base.dotGeneralAt (base : Base) {lhsShape rhsShape outShape : Type.Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (d : Type.Domain) (row : Type.Domain.numericRow d = true)
    (lhs : Type.Shape.Index lhsShape → base.Refined d)
    (rhs : Type.Shape.Index rhsShape → base.Refined d) :
    Type.Shape.Index outShape → base.Refined d :=
  fun outIdx =>
    base.reduceAt .sum d row fun kIdx =>
      let left := lhs (spec.lhsIndex valid outIdx kIdx)
      let right := rhs (spec.rhsIndex valid outIdx kIdx)
      ⟨base.mul left.val right.val,
        base.mul_mem (Type.Domain.numeric_mul row) left.property right.property⟩

/-- Sparse additive tensor update over a numeric domain with the base's arithmetic. -/
def Base.scatterAddAt (base : Base) {targetShape updateShape : Type.Shape}
    (d : Type.Domain) (row : Type.Domain.numericRow d = true)
    (baseTensor : Type.Shape.Index targetShape → base.Refined d)
    (indices : Type.Shape.Index updateShape → Type.Shape.Index targetShape)
    (updates : Type.Shape.Index updateShape → base.Refined d) :
    Type.Shape.Index targetShape → base.Refined d :=
  let zero : base.Refined d := ⟨base.rat 0, base.rat_mem (Type.Domain.numeric_zero row)⟩
  fun position =>
    let delta :=
      base.reduceAt .sum d row fun updateIdx =>
        if Type.Shape.indexEqual targetShape (indices updateIdx) position then
          updates updateIdx
        else
          zero
    let baseEntry := baseTensor position
    ⟨base.add baseEntry.val delta.val,
      base.add_mem (Type.Domain.numeric_add row) baseEntry.property delta.property⟩

namespace TyFold

def denoteAlgebra (base : Base) :
    Type.Fold.TyFold.Algebra (fun _ => Type) (fun _ => Nat → Nat → Type) (fun _ => Nat → Type) where
  unit := Unit
  bool := Bool
  atom := String
  nat := Nat
  real := base.Refined
  index := fun shape => Type.Shape.Index shape
  product := fun _ _ left right => left × right
  sum := fun _ _ left right => Sum left right
  arrow := fun _ _ argument result => argument → result
  tensor := fun shape _ element => Type.Shape.Index shape → element
  thunk := fun _ _ _ => Unit
  data := fun children _ sort carrier =>
    Probability.Tree (Type.Children.signature children) (fun sort ctor => carrier sort ctor.val)
      sort
  fieldsNil := fun _ _ => Unit
  fieldsCons := fun _ _ head tail sort ctor =>
    match sort with
    | 0 => head ctor
    | sort + 1 => tail sort ctor
  listNil := fun _ => Unit
  listCons := fun _ _ field tail ctor =>
    match ctor with
    | 0 => field
    | ctor + 1 => tail ctor

end TyFold

/-- Decode a reified value type relative to explicit base carriers. A real type
has the base's reals in its domain. A thunk has the unit carrier: code carries
no value at the base, so a suspended computation carries none either. Data are Probability's finite trees over the
declaration's signature. -/
@[implicit_reducible] def _root_.RePPL.Ch.Syntax.Type.Ty.denote (ty : Type.Ty) (base : Base) :
    Type :=
  Type.Fold.TyFold.walk (TyFold.denoteAlgebra base) ty

/-- The carrier of a constructor's field, by sort and constructor position. A
position past the end has `Unit`, which no tree reaches. -/
@[implicit_reducible] def _root_.RePPL.Ch.Syntax.Type.Fields.fieldDenote {children : Type.Children}
    (fields : Type.Fields children) (base : Base) (sort ctor : Nat) : Type :=
  Type.Fold.TyFold.walkFields (TyFold.denoteAlgebra base) fields sort ctor

/-- The carrier of a constructor's field, by position. -/
@[implicit_reducible] def _root_.RePPL.Ch.Syntax.Type.FieldList.fieldDenote
    {ctors : List (List Nat)} (fields : Type.FieldList ctors) (base : Base) (ctor : Nat) : Type :=
  Type.Fold.TyFold.walkList (TyFold.denoteAlgebra base) fields ctor

run_meta Type.FoldStep.addTyFoldUnfolding ``Type.Ty.denote ``Type.Fields.fieldDenote ``Type.FieldList.fieldDenote `RePPL.Ch.Syntax.Type.Fold.TyFold

/-- A constructor's children, right-nested, read by position. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.childrenAt (base : Base) (child : Nat → Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (Type.Ty.children child head rest).denote base →
      (index : Fin (head :: rest).length) →
      (child ((head :: rest).get index)).denote base
  | _, [], value, ⟨0, _⟩ => value
  | _, [], _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, value, ⟨0, _⟩ => value.1
  | _, next :: rest, value, ⟨position + 1, bound⟩ =>
      RePPL.Ch.Syntax.Type.Ty.childrenAt base child next rest value.2
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩

/-- A constructor's children by position, right-nested. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.childrenOf (base : Base) (child : Nat → Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      ((index : Fin (head :: rest).length) → (child ((head :: rest).get index)).denote base) →
      (Type.Ty.children child head rest).denote base
  | _, [], values => values ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, values =>
      (values ⟨0, Nat.succ_pos _⟩,
        RePPL.Ch.Syntax.Type.Ty.childrenOf base child next rest fun index =>
          values ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)

/-- One constructor's part of a layer, as its field and its children by position. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.openPart (base : Base) (child : Nat → Type.Ty) :
    (kids : List Nat) →
      (field : Type.Ty) →
      (Type.Ty.part child kids field).denote base →
      field.denote base × ((index : Fin kids.length) → (child (kids.get index)).denote base)
  | [], _, value => (value, fun index => index.elim0)
  | head :: rest, _, value => (value.1, Type.Ty.childrenAt base child head rest value.2)

/-- A constructor's field and its children by position, as its part of a layer. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.closePart (base : Base) (child : Nat → Type.Ty) :
    (kids : List Nat) →
      (field : Type.Ty) →
      (field.denote base × ((index : Fin kids.length) → (child (kids.get index)).denote base)) →
      (Type.Ty.part child kids field).denote base
  | [], _, opened => opened.1
  | head :: rest, _, opened => (opened.1, Type.Ty.childrenOf base child head rest opened.2)

/-- One sort's layer, as Probability's: a constructor by position, its field, and
its children by position. -/
def _root_.RePPL.Ch.Syntax.Type.FieldList.openLayer (base : Base) (child : Nat → Type.Ty) :
    {ctors : List (List Nat)} →
      (list : Type.FieldList ctors) →
      (Type.Ty.sumOf (list.parts child)).denote base →
      Σ ctor : Fin ctors.length, list.fieldDenote base ctor.val ×
        ((index : Fin (ctors.get ctor).length) →
          (child ((ctors.get ctor).get index)).denote base)
  | _, .nil, value => value.1.elim0
  | kids :: _, .cons field .nil, value =>
      ⟨⟨0, Nat.succ_pos _⟩, Type.Ty.openPart base child kids field value⟩
  | kids :: _ :: _, .cons field (.cons next rest), value =>
      match (value : (Type.Ty.part child kids field).denote base ⊕
          (Type.Ty.sumOf ((Type.FieldList.cons next rest).parts child)).denote base) with
      | .inl part => ⟨⟨0, Nat.succ_pos _⟩, Type.Ty.openPart base child kids field part⟩
      | .inr others =>
          match RePPL.Ch.Syntax.Type.FieldList.openLayer base child (.cons next rest) others with
          | ⟨ctor, opened⟩ => ⟨⟨ctor.val + 1, Nat.succ_lt_succ ctor.isLt⟩, opened⟩

/-- Probability's layer of one sort, as the sort's right-nested sum. -/
def TyFold.closeLayerAlgebra (base : Base) (child : Nat → Type.Ty) :
    Type.Fold.TyFold.Lazy.Algebra (fun _ => Unit)
      (fun {children} fields =>
        (sort : Nat) →
          Probability.Tree.Layer (Type.Children.signature children)
            (fun sort ctor => fields.fieldDenote base sort ctor.val)
            (fun sort => (child sort).denote base) sort →
          (fields.layerOver child sort).denote base)
      (fun {ctors} list =>
        (Σ ctor : Fin ctors.length, list.fieldDenote base ctor.val ×
          ((index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote base)) →
          (Type.Ty.sumOf (list.parts child)).denote base) where
  unit := ()
  bool := ()
  atom := ()
  nat := ()
  real := fun _ => ()
  index := fun _ => ()
  product := fun _ _ _ _ => ()
  sum := fun _ _ _ _ => ()
  arrow := fun _ _ _ _ => ()
  tensor := fun _ _ _ => ()
  thunk := fun _ _ _ => ()
  data := fun _ _ _ _ => ()
  fieldsNil := fun _ layer => layer.1.elim0
  fieldsCons := fun _ _ head tail sort => by
    cases sort with
    | zero => exact head ()
    | succ sort => exact tail () sort
  listNil := fun layer => layer.1.elim0
  listCons := fun {kids _} field tail _ rest => by
    cases tail with
    | nil =>
        intro layer
        rcases layer with ⟨⟨ctor, bound⟩, opened⟩
        cases ctor with
        | zero => exact Type.Ty.closePart base child kids field opened
        | succ ctor => exact absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
    | cons next tail =>
        intro layer
        rcases layer with ⟨⟨ctor, bound⟩, opened⟩
        cases ctor with
        | zero => exact Sum.inl (Type.Ty.closePart base child kids field opened)
        | succ ctor => exact Sum.inr (rest () ⟨⟨ctor, Nat.lt_of_succ_lt_succ bound⟩, opened⟩)

def TyFold.closeLayerUnit (base : Base) (child : Nat → Type.Ty) (ty : Type.Ty) : Unit :=
  Type.Fold.TyFold.Lazy.walk (TyFold.closeLayerAlgebra base child) ty

def _root_.RePPL.Ch.Syntax.Type.FieldList.closeLayer (base : Base) (child : Nat → Type.Ty) :
    {ctors : List (List Nat)} →
      (list : Type.FieldList ctors) →
      (Σ ctor : Fin ctors.length, list.fieldDenote base ctor.val ×
        ((index : Fin (ctors.get ctor).length) →
          (child ((ctors.get ctor).get index)).denote base)) →
      (Type.Ty.sumOf (list.parts child)).denote base :=
  fun list => Type.Fold.TyFold.Lazy.walkList (TyFold.closeLayerAlgebra base child) list

/-- A declaration's layer at a sort, as Probability's layer of its trees. -/
def _root_.RePPL.Ch.Syntax.Type.Fields.openLayer (base : Base) (child : Nat → Type.Ty) :
    {children : Type.Children} →
      (fields : Type.Fields children) →
      (sort : Nat) →
      (fields.layerOver child sort).denote base →
      Probability.Tree.Layer (Type.Children.signature children)
        (fun sort ctor => fields.fieldDenote base sort ctor.val)
        (fun sort => (child sort).denote base) sort
  | _, .nil, _, value => value.1.elim0
  | _, .cons head _, 0, value => Type.FieldList.openLayer base child head value
  | _, .cons _ tail, sort + 1, value =>
      RePPL.Ch.Syntax.Type.Fields.openLayer base child tail sort value

/-- Probability's layer at a sort, as a declaration's. -/
def _root_.RePPL.Ch.Syntax.Type.Fields.closeLayer (base : Base) (child : Nat → Type.Ty) :
    {children : Type.Children} →
      (fields : Type.Fields children) →
      (sort : Nat) →
      Probability.Tree.Layer (Type.Children.signature children)
        (fun sort ctor => fields.fieldDenote base sort ctor.val)
        (fun sort => (child sort).denote base) sort →
      (fields.layerOver child sort).denote base :=
  fun fields => Type.Fold.TyFold.Lazy.walkFields (TyFold.closeLayerAlgebra base child) fields

run_meta Type.FoldStep.addTyFoldUnfolding ``TyFold.closeLayerUnit ``Type.Fields.closeLayer ``Type.FieldList.closeLayer `RePPL.Ch.Syntax.Type.Fold.TyFold.Lazy

/-- One sort's arrow of an algebra, applied to the sort's layer. A sort past
the last has an empty layer. -/
def _root_.RePPL.Ch.Syntax.Type.Fields.algebraAt (base : Base) (child : Nat → Type.Ty) :
    {children : Type.Children} →
      (fields : Type.Fields children) →
      (result : Nat → Type.Ty) →
      (Type.Fields.algebraOver child fields result).denote base →
      (sort : Nat) →
      (fields.layerOver child sort).denote base →
      (result sort).denote base
  | _, .nil, _, _, _, layer => layer.1.elim0
  | _, .cons _ .nil, _, function, 0, layer => function layer
  | _, .cons _ .nil, _, _, _ + 1, layer => layer.1.elim0
  | _, .cons _ (.cons _ _), _, value, 0, layer => value.1 layer
  | _, .cons _ (.cons next rest), result, value, sort + 1, layer =>
      RePPL.Ch.Syntax.Type.Fields.algebraAt base child (.cons next rest)
        (fun sort => result (sort + 1)) value.2 sort layer

/-- The carriers every base shares compare by their own equality, and a pair
or a sum by its components', so `decide +kernel` decides an equation between
values that `Ty.denote` spells. Instance search does not unfold `Ty.denote`,
so these name the denotation itself. -/
instance _root_.RePPL.Ch.Syntax.Type.Ty.unitDecidableEq {base : Base} :
    DecidableEq (Type.Ty.unit.denote base) :=
  inferInstanceAs (DecidableEq Unit)

instance _root_.RePPL.Ch.Syntax.Type.Ty.boolDecidableEq {base : Base} :
    DecidableEq (Type.Ty.bool.denote base) :=
  inferInstanceAs (DecidableEq Bool)

instance _root_.RePPL.Ch.Syntax.Type.Ty.atomDecidableEq {base : Base} :
    DecidableEq (Type.Ty.atom.denote base) :=
  inferInstanceAs (DecidableEq String)

instance _root_.RePPL.Ch.Syntax.Type.Ty.natDecidableEq {base : Base} :
    DecidableEq (Type.Ty.nat.denote base) :=
  inferInstanceAs (DecidableEq Nat)

instance _root_.RePPL.Ch.Syntax.Type.Ty.productDecidableEq {base : Base} {left right : Type.Ty}
    [DecidableEq (left.denote base)] [DecidableEq (right.denote base)] :
    DecidableEq ((Type.Ty.product left right).denote base) :=
  inferInstanceAs (DecidableEq (left.denote base × right.denote base))

instance _root_.RePPL.Ch.Syntax.Type.Ty.sumDecidableEq {base : Base} {left right : Type.Ty}
    [DecidableEq (left.denote base)] [DecidableEq (right.denote base)] :
    DecidableEq ((Type.Ty.sum left right).denote base) :=
  inferInstanceAs (DecidableEq (Sum (left.denote base) (right.denote base)))

/-- A function's argument as it enters the body's environment. In proofs and
in the kernel it is the value. Compiled code reads it through `Ty.shareTable`
(`share_eq_shareTable`), so a tensor argument within the table cap computes
each entry at most once in a call, however often the body reads it. -/
abbrev _root_.RePPL.Ch.Syntax.Type.Ty.share (base : Base) (ty : Type.Ty) (value : ty.denote base) :
    ty.denote base :=
  value

/-- A value with each tensor in it, at any depth of products and tensors, read
through a table that the function binding it builds at the tensor's first read:
a function it is passed to builds another. The cap is on each table: a tensor
over it is left as it is, with the tensors inside it. An element's own tables
are built when that entry is read. The value is returned in a box, and read out
where it is bound, at a type the compiler cannot see is a function. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.shared (base : Base) :
    (ty : Type.Ty) → ty.denote base → Type.Shape.Boxed (ty.denote base)
  | .tensor shape element, value =>
      if Type.Shape.cells shape ≤ Type.Shape.tableCap then
        let table := Thunk.mk fun _ =>
          Type.Shape.table shape fun index =>
            (RePPL.Ch.Syntax.Type.Ty.shared base element (value index)).value
        { value := fun index => table.get.value index }
      else { value := value }
  | .product left right, value =>
      { value :=
          ((RePPL.Ch.Syntax.Type.Ty.shared base left value.1).value,
            (RePPL.Ch.Syntax.Type.Ty.shared base right value.2).value) }
  | .unit, value | .bool, value | .atom, value | .nat, value | .real _, value
  | .index _, value | .sum _ _, value | .arrow _ _, value | .thunk _ _, value
  | .data _ _ _, value => { value := value }

/-- Sharing keeps the value. -/
theorem _root_.RePPL.Ch.Syntax.Type.Ty.shared_value (base : Base) :
    (ty : Type.Ty) → (value : ty.denote base) → (Type.Ty.shared base ty value).value = value
  | .tensor shape element, value => by
      simp only [Type.Ty.shared]
      split
      · exact (Type.Shape.table_value shape _).trans
          (funext fun index => RePPL.Ch.Syntax.Type.Ty.shared_value base element (value index))
      · rfl
  | .product left right, value => by
      simp only [Type.Ty.shared, RePPL.Ch.Syntax.Type.Ty.shared_value base left,
        RePPL.Ch.Syntax.Type.Ty.shared_value base right]
      rfl
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .real _, _ | .index _, _ | .sum _ _, _
  | .arrow _ _, _ | .thunk _ _, _ | .data _ _ _, _ => rfl

/-- A value read out of its shared box. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.shareTable (base : Base) (ty : Type.Ty)
    (value : ty.denote base) : ty.denote base :=
  (Type.Ty.shared base ty value).value

@[csimp] theorem _root_.RePPL.Ch.Syntax.Type.Ty.share_eq_shareTable :
    @Type.Ty.share = @Type.Ty.shareTable := by
  funext base ty value
  exact (Type.Ty.shared_value base ty value).symm

/-- Reduce a tensor over a numeric carrier. -/
def Base.reduce (base : Base) {shape : Type.Shape} (op : Reduction) :
    {element : Type.Ty} →
      Numeric element →
      (Type.Shape.Index shape → element.denote base) →
      element.denote base
  | _, .real d row => base.reduceAt op d row

/-- Batched tensor contraction over a numeric carrier. -/
def Base.dotGeneral (base : Base) {lhsShape rhsShape outShape : Type.Shape}
    (spec : DotGeneralSpec) :
    {element : Type.Ty} →
      Numeric element →
      spec.outputShape? lhsShape rhsShape = some outShape →
      (Type.Shape.Index lhsShape → element.denote base) →
      (Type.Shape.Index rhsShape → element.denote base) →
      (Type.Shape.Index outShape → element.denote base)
  | _, .real d row, valid => base.dotGeneralAt spec valid d row

/-- Sparse additive tensor update over a numeric carrier. -/
def Base.scatterAdd (base : Base) {targetShape updateShape : Type.Shape} :
    {element : Type.Ty} →
      Numeric element →
      (Type.Shape.Index targetShape → element.denote base) →
      (Type.Shape.Index updateShape → Type.Shape.Index targetShape) →
      (Type.Shape.Index updateShape → element.denote base) →
      (Type.Shape.Index targetShape → element.denote base)
  | _, .real d row => base.scatterAddAt d row

inductive LiteralPlace where
  | top
  | entry
  deriving DecidableEq, Repr

/-- The form of a literal at its place: a scalar, an index, or a tensor of
literal entries. An atom is a form only at the top and a pair only as a tensor's
entry, so a pair at the top keeps its `pair` and every value has one spelling. -/
inductive LiteralForm : LiteralPlace → Type.Ty → Type where
  | bool {place : LiteralPlace} : LiteralForm place .bool
  | nat {place : LiteralPlace} : LiteralForm place .nat
  | real {place : LiteralPlace} (domain : Type.Domain) : LiteralForm place (.real domain)
  | index {place : LiteralPlace} (shape : Type.Shape) : LiteralForm place (.index shape)
  | tensor {place : LiteralPlace} (shape : Type.Shape) {element : Type.Ty} :
      LiteralForm .entry element → LiteralForm place (.tensor shape element)
  | atom : LiteralForm .top .atom
  | product {left right : Type.Ty} :
      LiteralForm .entry left → LiteralForm .entry right →
        LiteralForm .entry (.product left right)
  deriving DecidableEq, Repr

/-- The Lean carrier of a literal form. -/
@[reducible] def LiteralForm.Carrier {place : LiteralPlace} :
    {ty : Type.Ty} → LiteralForm place ty → Type
  | _, .bool => Bool
  | _, .nat => Nat
  | _, .real d => Type.Domain.RatIn d
  | _, .index shape => Type.Shape.Index shape
  | _, .tensor shape element => Type.Shape.Curried shape element.Carrier
  | _, .atom => String
  | _, .product left right => left.Carrier × right.Carrier

/-- A literal's meaning over a base: each real through the base's `rat`, and
every other form unchanged in structure. -/
def LiteralForm.denote (base : Base) {place : LiteralPlace} :
    {ty : Type.Ty} → (form : LiteralForm place ty) → form.Carrier → ty.denote base
  | _, .bool, value => value
  | _, .nat, value => value
  | _, .real _, value => ⟨base.rat value.val, base.rat_mem value.property⟩
  | _, .index _, value => value
  | _, .tensor _ element, value => fun index => element.denote base (value.apply index)
  | _, .atom, value => value
  | _, .product left right, value => (left.denote base value.1, right.denote base value.2)

/-- The rational a real literal carries, and none for every other form. A match
on a phrase reads a literal through it, so the match takes no type apart. -/
def LiteralForm.rat? {place : LiteralPlace} :
    {ty : Type.Ty} → (form : LiteralForm place ty) → form.Carrier → Option Rat
  | _, .real _, value => some value.val
  | _, _, _ => none

/-- The Boolean a Boolean literal carries, and none for every other form. -/
def LiteralForm.bool? {place : LiteralPlace} :
    {ty : Type.Ty} → (form : LiteralForm place ty) → form.Carrier → Option Bool
  | _, .bool, value => some value
  | _, _, _ => none

/-- A concrete tuple assigning one value to every parameter and local variable
in a typing context `Ctx`.

`Env base context` mirrors `Ctx` from head to tail as nested pairs ending in
`Unit`, using `ty.denote base` for each variable's carrier type. -/
@[implicit_reducible] def Env (base : Base) : Ctx → Type
  | [] => Unit
  | ty :: context => ty.denote base × Env base context

/-- A typed reference to one parameter or local variable currently in scope in
a `λCh` program.

Represented as an intrinsically typed de Bruijn index (`Var context ty`):
`.head` refers to the most recently bound variable, and `.tail v` steps past the
innermost binder to an outer variable. The type index guarantees that out-of-scope
or mismatched variable lookups cannot be constructed. -/
inductive Var : Ctx → Type.Ty → Type where
  | head {context : Ctx} {ty : Type.Ty} : Var (ty :: context) ty
  | tail {context : Ctx} {ty other : Type.Ty} :
      Var context ty → Var (other :: context) ty
  deriving DecidableEq

/-- What `var_cases%` proves at a variable: nothing at the empty context, and
at a context with a newest type, a motive there from its two cases. -/
def Var.CasesMotive.{u} : (context : Ctx) → (ty : Type.Ty) → Var context ty → Sort (imax (u + 1) u)
  | [], _, _ => PUnit
  | bound :: source, ty, boundVar =>
      (motive : (ty : Type.Ty) → Var (bound :: source) ty → Sort u) → motive bound .head →
        ((ty : Type.Ty) → (rest : Var source ty) → motive ty (.tail rest)) → motive ty boundVar

/-- `var_cases% motive head tail` is the function on the variables of a context
with a newest type that is `head` at the newest and `tail _ rest` at an older
one. A `match` on such a variable equates its context with a `::` and casts
along that equation, and reduction then runs those casts at every variable it
meets. This is `Var.casesOn` at a motive that reads the context, so it
reduces in one step of `Var.rec`, in the kernel and in `whnfCore`, and both of
its equations hold by `rfl`. A function that reduction runs over programs is
written with it and states its two equations. -/
macro "var_cases% " motive:term:max ppSpace head:term:max ppSpace tail:term:max : term =>
  `(fun {_} boundVar =>
      (Var.casesOn (motive := fun context ty boundVar => Var.CasesMotive context ty boundVar)
        boundVar (fun _ head _ => head) (fun rest _ _ tail => tail _ rest)) $motive $head $tail)

def Var.get (base : Base) :
    {context : Ctx} → {ty : Type.Ty} → Var context ty → Env base context → ty.denote base
  | _, _, .head, environment => environment.1
  | _, _, .tail boundVar, environment => boundVar.get base environment.2

/-- Whether two variables are the same, at whatever types they carry. It
compares positions and never types, so it decides at types that are not closed. -/
def Var.same? :
    {context : Ctx} →
      {first second : Type.Ty} →
      (left : Var context first) →
      (right : Var context second) →
      Option (PLift ((⟨first, left⟩ : Σ ty, Var context ty) = ⟨second, right⟩))
  | _, _, _, .head, .head => some ⟨rfl⟩
  | other :: rest, _, _, .tail left, .tail right =>
      (Var.same? left right).map fun same =>
        ⟨congrArg
            (fun found : Σ ty, Var rest ty =>
              (⟨found.1, .tail found.2⟩ : Σ ty, Var (other :: rest) ty))
            same.down⟩
  | _, _, _, _, _ => none

namespace Args

/-- Semantic aligned tuples for a reified parameter telescope. -/
@[implicit_reducible] def Denote (base : Base) : List Type.Ty → Type
  | [] => Unit
  | ty :: types => ty.denote base × Denote base types

end Args

/-- Conditions required by primitive execution. `positiveTotal` requires a
nonnegative tensor to have positive total weight. -/
inductive ExecutionRequirement : Type.Ty → Type where
  | positiveTotal (shape : Type.Shape) : ExecutionRequirement (.tensor shape (.real .nonneg))
  deriving DecidableEq, Repr

inductive Prim where
  | uniform
  | require {ty : Type.Ty} (requirement : ExecutionRequirement ty)
  deriving DecidableEq, Repr

namespace Prim

/-! The signature of a primitive is reducible. `Phrase.prim` is indexed by all
three projections, so a term mentioning a primitive is well typed only once
they unfold. A tactic that works below default transparency, `simp` and `rw`
among them, otherwise reads such a term as ill typed and declines to touch it.
Reducibility rather than `abbrev` keeps the names and the pattern match. -/

@[reducible] def parameters : Prim → List Type.Ty
  | .uniform => []
  | .require (ty := ty) _ => [ty]

@[reducible] def result : Prim → Type.Ty
  | .uniform => .real .unitInterval
  | .require (ty := ty) _ => ty

@[reducible] def grade : Prim → Type.Grade
  | .uniform => .prob
  | .require _ => .prob

end Prim

mutual
/-- Syntactic evidence for the countable discrete key types accepted by `mem`.

The constructors admit unit, Boolean, natural-number, and finite-index keys,
and close these under finite products, sums, tensors, and declared finite
trees with key-valued fields. Evidence is structural in the type. It supplies
the countable index set used by memoization and countable superposition,
without requiring that set to be finite. -/
inductive Key : Type.Ty → Type where
  | unit : Key .unit
  | bool : Key .bool
  | nat : Key .nat
  | index (shape : Type.Shape) : Key (.index shape)
  | product {left right : Type.Ty} :
      Key left → Key right → Key (.product left right)
  | sum {left right : Type.Ty} :
      Key left → Key right → Key (.sum left right)
  | tensor (shape : Type.Shape) {element : Type.Ty} :
      Key element → Key (.tensor shape element)
  /-- A declaration's trees key a table when every field does. -/
  | data {children : Type.Children} {fields : Type.Fields children} (sort : Nat) :
      KeyFields fields → Key (.data children fields sort)
/-- Every field of every sort of a declaration is a key. -/
inductive KeyFields : {children : Type.Children} → Type.Fields children → Type where
  | nil : KeyFields .nil
  | cons {ctors : List (List Nat)} {rest : Type.Children} {head : Type.FieldList ctors} {tail : Type.Fields rest} :
      KeyFieldList head → KeyFields tail → KeyFields (.cons head tail)
/-- Every constructor's field is a key. -/
inductive KeyFieldList : {ctors : List (List Nat)} → Type.FieldList ctors → Type where
  | nil : KeyFieldList .nil
  | cons {children : List Nat} {rest : List (List Nat)} {field : Type.Ty} {tail : Type.FieldList rest} :
      Key field → KeyFieldList tail → KeyFieldList (.cons (children := children) field tail)
end

/-- The unary scalar operations. The indices are the operand and result types,
so matching on an operation fixes both and no signature needs unfolding. Each
operation's meaning is a field of `Base`, read by `UnaryOp.eval`. -/
inductive UnaryOp : Type.Ty → Type.Ty → Type where
  | widen {d e : Type.Domain} (le : d ≤ e) : UnaryOp (.real d) (.real e)
  | clamp : UnaryOp (.real .all) (.real .nonneg)
  /-- A real read as one in `d` where it is, and the unit elsewhere. It is the
  guard a program cases on before using a value in a narrower domain. -/
  | classify (d : Type.Domain) : UnaryOp (.real .all) (.sum .unit (.real d))
  | sqrt {d r : Type.Domain} (row : Type.Domain.sqrtRow d = some r) : UnaryOp (.real d) (.real r)
  | exp : UnaryOp (.real .all) (.real .positive)
  | log : UnaryOp (.real .positive) (.real .all)
  /-- `log (1 + x)` of a real `x` above `-1`. -/
  | log1p : UnaryOp (.real .aboveMinusOne) (.real .all)
  | natToReal : UnaryOp .nat (.real .all)
  /-- The floor of a real as a natural, zero below zero. -/
  | natFloor : UnaryOp (.real .all) .nat
  | neg : UnaryOp (.real .all) (.real .all)
  /-- `log Γ(x)` at a positive `x`. Its exact-base value is a symbolic term,
  so the row is not exact. -/
  | lgamma : UnaryOp (.real .positive) (.real .all)
  /-- The sine of a real. -/
  | sin : UnaryOp (.real .all) (.real .all)
  /-- The cosine of a real. -/
  | cos : UnaryOp (.real .all) (.real .all)
  /-- The arctangent of a real. -/
  | atan : UnaryOp (.real .all) (.real .all)
  /-- The standard Gaussian distribution function Φ, the law of `(-∞, x]`. -/
  | normalCdf : UnaryOp (.real .all) (.real .unitInterval)
  /-- `log Φ(x)`, which stays accurate where Φ underflows. -/
  | logNormalCdf : UnaryOp (.real .all) (.real .all)
  /-- The hyperbolic tangent `tanh(x)`, bounded smoothly in `(-1, 1)`. -/
  | tanh : UnaryOp (.real .all) (.real .all)
  /-- The logistic sigmoid `1 / (1 + exp(-x))`, bounded smoothly in `[0, 1]`. -/
  | logistic : UnaryOp (.real .all) (.real .unitInterval)

/-- The constants that are not literals, indexed by their type. `pi`'s meaning
is a field of `Base`; `positions shape` is the indices of `shape` as a list, in
`Shape.enumerate`'s order. -/
inductive NullaryOp : Type.Ty → Type where
  | pi : NullaryOp (.real .positive)
  | positions (shape : Type.Shape) : NullaryOp (.list (.index shape))

/-- The binary scalar operations, indexed by both operand types and the result
type. -/
inductive BinaryOp : Type.Ty → Type.Ty → Type.Ty → Type where
  | add {d e r : Type.Domain} (row : Type.Domain.addRow d e = some r) :
      BinaryOp (.real d) (.real e) (.real r)
  | mul {d e r : Type.Domain} (row : Type.Domain.mulRow d e = some r) :
      BinaryOp (.real d) (.real e) (.real r)
  | sub : BinaryOp (.real .all) (.real .all) (.real .all)
  | div {d e r : Type.Domain} (row : Type.Domain.divRow d e = some r) :
      BinaryOp (.real d) (.real e) (.real r)
  | lt (d : Type.Domain) : BinaryOp (.real d) (.real d) .bool
  /-- Equality of naturals. Its meaning is `Nat.beq` at every base, since a
  natural denotes a `Nat` everywhere. -/
  | natEq : BinaryOp .nat .nat .bool
  /-- Addition of naturals, `Nat.add` at every base. -/
  | natAdd : BinaryOp .nat .nat .nat
  /-- Truncated subtraction of naturals, `Nat.sub` at every base: a difference
  below zero is zero. -/
  | natSub : BinaryOp .nat .nat .nat
  /-- Multiplication of naturals, `Nat.mul` at every base. -/
  | natMul : BinaryOp .nat .nat .nat
  /-- Floor division of naturals, `Nat.div` at every base: a quotient by zero is
  zero. -/
  | natDiv : BinaryOp .nat .nat .nat
  /-- The remainder of naturals, `Nat.mod` at every base: a remainder by zero is
  the dividend. -/
  | natMod : BinaryOp .nat .nat .nat
  /-- The strict order of naturals, `Nat.blt` at every base. -/
  | natLt : BinaryOp .nat .nat .bool

/-- A unary operation's meaning over a base: the `Base` field it names, on the
operand's underlying real, with the membership its result's domain needs. It is
an abbreviation, so unification unfolds it to that field before anything else. -/
abbrev UnaryOp.eval (base : Base) :
    {operand result : Type.Ty} → UnaryOp operand result → operand.denote base → result.denote base
  | _, _, .widen le => fun x => ⟨x.val, base.mono le x.property⟩
  | _, _, .clamp => fun x => ⟨base.clamp x.val, base.clamp_mem x.val⟩
  | _, _, .classify d => fun x => base.classify d x.val
  | _, _, .sqrt row =>
      fun x =>
        ⟨base.sqrt ⟨x.val, base.mono (Type.Domain.sqrtRow_le row) x.property⟩,
          base.sqrt_mem row x.property⟩
  | _, _, .exp => fun x => ⟨base.exp x.val, base.exp_mem x.val⟩
  | _, _, .log => fun x => ⟨base.log x, base.in_all _⟩
  | _, _, .log1p => fun x => ⟨base.log1p x, base.in_all _⟩
  | _, _, .natToReal => fun (n : Nat) => ⟨base.rat (n : Rat), base.in_all _⟩
  | _, _, .natFloor => fun x => base.natFloor x.val
  | _, _, .neg => fun x => ⟨base.neg x.val, base.in_all _⟩
  | _, _, .lgamma => fun x => ⟨base.lgamma x, base.in_all _⟩
  | _, _, .sin => fun x => ⟨base.sin x.val, base.in_all _⟩
  | _, _, .cos => fun x => ⟨base.cos x.val, base.in_all _⟩
  | _, _, .atan => fun x => ⟨base.atan x.val, base.in_all _⟩
  | _, _, .normalCdf => fun x => ⟨base.normalCdf x.val, base.normalCdf_mem x.val⟩
  | _, _, .logNormalCdf => fun x => ⟨base.logNormalCdf x.val, base.in_all _⟩
  | _, _, .tanh => fun x => ⟨base.tanh x.val, base.in_all _⟩
  | _, _, .logistic => fun x => ⟨base.logistic x.val, base.logistic_mem x.val⟩

/-- A Lean list of values as a Church list over a base. -/
def encodeList (base : Base) (element : Type.Ty) :
    List (element.denote base) → (Type.Ty.list element).denote base
  | [] =>
      Probability.Tree.node (signature := Type.Children.signature List.Declaration.children)
        (Field := fun sort ctor => (List.Declaration.fields element).fieldDenote base sort ctor.val)
        (sort := 0) ⟨0, by decide⟩ () (fun index => index.elim0)
  | head :: tail =>
      Probability.Tree.node (signature := Type.Children.signature List.Declaration.children)
        (Field := fun sort ctor => (List.Declaration.fields element).fieldDenote base sort ctor.val)
        (sort := 0) ⟨1, by decide⟩ head (fun index => by
          cases index with
          | mk index bound =>
              cases index with
              | zero => exact encodeList base element tail
              | succ index =>
                  change index + 1 < 1 at bound
                  omega)

/-- A constant's meaning over a base: for `pi` the `Base` field it names, with
the membership its domain needs, and for `positions shape` the list of the
shape's indices. It is an abbreviation, so unification unfolds it before
anything else. -/
abbrev NullaryOp.eval (base : Base) : {result : Type.Ty} → NullaryOp result → result.denote base
  | _, .pi => ⟨base.pi, base.pi_mem⟩
  | _, .positions shape => encodeList base (.index shape) (Type.Shape.enumerate shape)

/-- A binary operation's meaning over a base: the `Base` field it names, on the
operands' underlying reals, with the membership its result's domain needs. It is
an abbreviation, so unification unfolds it to that field before anything else. -/
abbrev BinaryOp.eval (base : Base) :
    {left right result : Type.Ty} →
      BinaryOp left right result →
      left.denote base →
      right.denote base →
      result.denote base
  | _, _, _, .add row => fun x y => ⟨base.add x.val y.val, base.add_mem row x.property y.property⟩
  | _, _, _, .mul row => fun x y => ⟨base.mul x.val y.val, base.mul_mem row x.property y.property⟩
  | _, _, _, .sub => fun x y => ⟨base.sub x.val y.val, base.in_all _⟩
  | _, _, _, .div row =>
      fun x y =>
        ⟨base.div x.val ⟨y.val, base.mono (Type.Domain.divRow_le row) y.property⟩,
          base.div_mem row x.property y.property⟩
  | _, _, _, .lt _ => fun x y => base.lt x.val y.val
  | _, _, _, .natEq => Nat.beq
  | _, _, _, .natAdd => Nat.add
  | _, _, _, .natSub => Nat.sub
  | _, _, _, .natMul => Nat.mul
  | _, _, _, .natDiv => Nat.div
  | _, _, _, .natMod => Nat.mod
  | _, _, _, .natLt => Nat.blt

/-- Whether a unary operation's meaning over the exact base is its meaning.
Rational arithmetic has no square root, exponential, logarithm, `log Γ`,
`log (1 + x)`, sine, cosine, arctangent, `Φ` or `log Φ`, so those ten rows are
not exact, and `table?` refuses any phrase that uses them. -/
def UnaryOp.exact : {operand result : Type.Ty} → UnaryOp operand result → Bool
  | _, _, .sqrt _ => false
  | _, _, .exp => false
  | _, _, .log => false
  | _, _, .lgamma => false
  | _, _, .log1p => false
  | _, _, .sin => false
  | _, _, .cos => false
  | _, _, .atan => false
  | _, _, .normalCdf => false
  | _, _, .logNormalCdf => false
  | _, _, .tanh => false
  | _, _, .logistic => false
  | _, _, _ => true

/-- Whether a constant's meaning over the exact base is its meaning. π is not
rational, so its row is not exact; a shape's positions are. -/
def NullaryOp.exact : {result : Type.Ty} → NullaryOp result → Bool
  | _, .pi => false
  | _, .positions _ => true

/-- Whether a binary operation's meaning over the exact base is its meaning.
Every binary row is rational arithmetic, so every one is exact. -/
def BinaryOp.exact {left right result : Type.Ty} (_ : BinaryOp left right result) : Bool := true

/-- The syntactic role of a `λCh` phrase: a deterministic value (`val ty`), a
probabilistic or weighted computation (`code grade ty`), or a tuple of primitive
arguments (`args types`).

Indexing `Phrase` by `Judgment` separates pure expressions from random or
scored computations at the type level, preventing ill-typed combinations from
being represented in syntax. -/
inductive Judgment where
  | val (ty : Type.Ty)
  | code (grade : Type.Grade) (ty : Type.Ty)
  | args (types : List Type.Ty)
  deriving DecidableEq, Repr

/-- The outcome of normalizing an unnormalized model: either a suspended
normalized posterior distribution (`inl` of a `Prob result` thunk) when the
model's total evidence is finite and positive, or a tag distinguishing zero
evidence from infinite evidence (`inr`).

Represented as `.sum (.thunk .prob result) (.sum .unit .unit)`, used as the
result type of `Code.normalizeTotal`. -/
abbrev Normalized (result : Type.Ty) : Type.Ty := .sum (.thunk .prob result) (.sum .unit .unit)

/-- Natural ranks and their lexicographic products. -/
inductive RankType : Type.Ty → Type where
  | nat : RankType .nat
  | product {left right : Type.Ty} : RankType left → RankType right → RankType (.product left right)
  deriving DecidableEq

/-- Strict comparison of a rank, independent of the scalar interpretation. -/
def RankType.lt (base : Base) : {ty : Type.Ty} → RankType ty → ty.denote base → ty.denote base → Prop
  | _, .nat, first, second => Nat.lt first second
  | _, .product left right, first, second =>
      left.lt base first.1 second.1 ∨ (first.1 = second.1 ∧ right.lt base first.2 second.2)

/-- A well-typed expression or generative program in RePPL's core probabilistic
language (`λCh`), parameterized by the types of its free variables (`context`)
and its syntactic role (`judgment`: a deterministic value, a graded computation,
or a primitive argument list).

`Phrase` is the single inductive AST behind `Val` (`Phrase context (.val ty)`),
`Code` (`Phrase context (.code grade ty)`), and `Args`
(`Phrase context (.args types)`). Every constructor that introduces a binder
prepends that binder's type to the child's context, and every recursion over
`Phrase` is structural so closed programs reduce by `rfl`. Typing alone supplies
no semantic safety proof: interpreting draws, promotion, or recursion relies on
`Meaning.Safe` and its premises. -/
inductive Phrase : Ctx → Judgment → Type where
  /-- A variable at a position in the typing context. `Var context ty` carries
  both its position and the evidence that the type at that position is `ty`.
  The resulting phrase reads that variable as a value. -/
  | var {context : Ctx} {ty : Type.Ty} : Var context ty → Phrase context (.val ty)
  | unit {context : Ctx} : Phrase context (.val .unit)
  | atomEq {context : Ctx} :
      Phrase context (.val .atom) → Phrase context (.val .atom) →
      Phrase context (.val .bool)
  | indexEq {context : Ctx} {shape : Type.Shape} :
      Phrase context (.val (.index shape)) → Phrase context (.val (.index shape)) →
      Phrase context (.val .bool)
  | indexArith {context : Ctx} {n m : Nat} (op : IndexArith) :
      Phrase context (.val (.index [n])) → Phrase context (.val (.index [m])) →
      Phrase context (.val (Checked n))
  /-- Lean data as a constant: a scalar, an atom, an index, or a tensor whose
  entries a Lean function gives. The function is one closed term, so a literal
  is one node whatever its shape. -/
  | literal {context : Ctx} {ty : Type.Ty} (form : LiteralForm .top ty) (value : form.Carrier) :
      Phrase context (.val ty)
  | pair {context : Ctx} {left right : Type.Ty} :
      Phrase context (.val left) → Phrase context (.val right) →
      Phrase context (.val (.product left right))
  | projectFirst {context : Ctx} {left right : Type.Ty} :
      Phrase context (.val (.product left right)) → Phrase context (.val left)
  | projectSecond {context : Ctx} {left right : Type.Ty} :
      Phrase context (.val (.product left right)) → Phrase context (.val right)
  | inl {context : Ctx} {left right : Type.Ty} :
      Phrase context (.val left) → Phrase context (.val (.sum left right))
  | inr {context : Ctx} {left right : Type.Ty} :
      Phrase context (.val right) → Phrase context (.val (.sum left right))
  | valueSumCases {context : Ctx} {left right result : Type.Ty} :
      Phrase context (.val (.sum left right)) →
      Phrase (left :: context) (.val result) →
      Phrase (right :: context) (.val result) →
      Phrase context (.val result)
  /-- A function value whose body has one additional free variable of type
  `argument`, at the head of its context. Applying the function supplies that
  variable and returns the body's value of type `result`. A computation can
  appear in the result by being suspended in a thunk. -/
  | lam {context : Ctx} {argument result : Type.Ty} :
      Phrase (argument :: context) (.val result) →
      Phrase context (.val (.arrow argument result))
  | app {context : Ctx} {argument result : Type.Ty} :
      Phrase context (.val (.arrow argument result)) →
      Phrase context (.val argument) → Phrase context (.val result)
  | ite {context : Ctx} {result : Type.Ty} :
      Phrase context (.val .bool) → Phrase context (.val result) →
      Phrase context (.val result) → Phrase context (.val result)
  | nullary {context : Ctx} {result : Type.Ty} (op : NullaryOp result) :
      Phrase context (.val result)
  | unary {context : Ctx} {argument result : Type.Ty} (op : UnaryOp argument result)
      (operand : Phrase context (.val argument)) : Phrase context (.val result)
  | binary {context : Ctx} {left right result : Type.Ty} (op : BinaryOp left right result)
      (leftOperand : Phrase context (.val left)) (rightOperand : Phrase context (.val right)) :
      Phrase context (.val result)
  | reduce {context : Ctx} {shape : Type.Shape} {element : Type.Ty} (op : Reduction)
      (numeric : Numeric element) :
      Phrase context (.val (.tensor shape element)) → Phrase context (.val element)
  | tabulate {context : Ctx} {shape : Type.Shape} {element : Type.Ty} :
      Phrase (.index shape :: context) (.val element) →
      Phrase context (.val (.tensor shape element))
  | tensorIndex {context : Ctx} {shape : Type.Shape} {element : Type.Ty} :
      Phrase context (.val (.tensor shape element)) →
      Phrase context (.val (.index shape)) → Phrase context (.val element)
  /-- Batched general tensor contraction over static batch and contracting axes. -/
  | dotGeneral {context : Ctx} {lhsShape rhsShape outShape : Type.Shape} {element : Type.Ty}
      (spec : DotGeneralSpec) (numeric : Numeric element)
      (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)) :
      Phrase context (.val (.tensor lhsShape element)) →
      Phrase context (.val (.tensor rhsShape element)) →
      Phrase context (.val (.tensor outShape element))
  /-- Sparse additive tensor update accumulating indexed updates into a base tensor. -/
  | scatterAdd {context : Ctx} {targetShape updateShape : Type.Shape} {element : Type.Ty}
      (numeric : Numeric element) :
      Phrase context (.val (.tensor targetShape element)) →
      Phrase context (.val (.tensor updateShape (.index targetShape))) →
      Phrase context (.val (.tensor updateShape element)) →
      Phrase context (.val (.tensor targetShape element))
  | argsNil {context : Ctx} : Phrase context (.args [])
  | argsCons {context : Ctx} {ty : Type.Ty} {types : List Type.Ty} :
      Phrase context (.val ty) → Phrase context (.args types) →
      Phrase context (.args (ty :: types))
  /-- A probability computation that returns the supplied value with no
  random choice. Its mathematical law is the unit point mass at that value
  wherever the value has the required interpretation. -/
  | ret {context : Ctx} {result : Type.Ty} :
      Phrase context (.val result) → Phrase context (.code .prob result)
  /-- An application of a primitive to its typed argument tuple.
  `Prim.parameters`, `Prim.grade`, and `Prim.result` determine the argument
  types, computation grade, and result type. The primitive signature includes
  a uniform draw and explicit execution requirements. -/
  | prim {context : Ctx} (primitive : Prim) :
      Phrase context (.args primitive.parameters) →
      Phrase context (.code primitive.grade primitive.result)
  /-- View a probability computation as an s-finite computation with the
  same law. The result type is unchanged. This changes the grade so the
  computation can compose with scoring and other s-finite operations. -/
  | lift {context : Ctx} {result : Type.Ty} :
      Phrase context (.code .prob result) → Phrase context (.code .sfin result)
  /-- Sequential composition of two computations. The first returns a
  value of type `first`, which becomes the head variable of the second
  computation's context. Its result has type `result`. `Grade.join` makes the
  composite probabilistic exactly when both input grades are `prob`, and
  s-finite otherwise. -/
  | bind {context : Ctx} {first result : Type.Ty} {left right : Type.Grade} :
      Phrase context (.code left first) →
      Phrase (first :: context) (.code right result) →
      Phrase context (.code (Type.Grade.join left right) result)
  /-- Weight a computation by a nonnegative real value and return unit.
  Its law is that value times the unit point mass, so the computation has
  s-finite grade. A zero score contributes no mass. -/
  | score {context : Ctx} :
      Phrase context (.val (.real .nonneg)) → Phrase context (.code .sfin .unit)
  /-- Branch on a sum value, running the left or right computation
  according to its tag. The selected payload becomes the head variable in
  that branch's context. Both branches must have the same result type and
  computation grade. -/
  | sumCases {context : Ctx} {left right result : Type.Ty} {grade : Type.Grade} :
      Phrase context (.val (.sum left right)) →
      Phrase (left :: context) (.code grade result) →
      Phrase (right :: context) (.code grade result) →
      Phrase context (.code grade result)
  /-- Sum the body's s-finite laws over all inhabitants of `index`.
  `Key index` provides structural evidence that this index type is countable.
  The body reads the selected index as its head variable. The operation is a
  countable sum of measures, with no division by the number of indices. -/
  | superpose {context : Ctx} {index result : Type.Ty} :
      Key index → Phrase (index :: context) (.code .sfin result) →
      Phrase context (.code .sfin result)
  /-- A probability computation returning a randomly chosen function from
  keys to results. `Key key` requires a countable key type, and the body is a
  probability computation with that key bound as its head variable. In the
  memo law, each key has its body's law and different keys are independent:
  repeated application to one key reads the same chosen value. Existence of
  this interpretation is supplied by the semantic safety judgment. -/
  | mem {context : Ctx} {key result : Type.Ty} :
      Key key → Phrase (key :: context) (.code .prob result) →
      Phrase context (.code .prob (.arrow key result))
  /-- Run the body for every entry of a finite tensor and return a tensor
  of results with the same shape. The body's head variable is the current
  entry, not its index. All invocations have grade `grade`, which is also the
  grade of the composite. In its law, the per-entry computations combine by
  finite sequencing. -/
  | vmap {context : Ctx} {shape : Type.Shape} {argument result : Type.Ty} {grade : Type.Grade} :
      Phrase context (.val (.tensor shape argument)) →
      Phrase (argument :: context) (.code grade result) →
      Phrase context (.code grade (.tensor shape result))
  /-- Suspend a computation as a value, retaining its grade and result
  type in the thunk type. Constructing this value does not run the suspended
  computation. `force` turns it back into computation syntax. -/
  | thunk {context : Ctx} {grade : Type.Grade} {result : Type.Ty} :
      Phrase context (.code grade result) → Phrase context (.val (.thunk grade result))
  /-- Run the computation represented by a thunk value. Its grade and
  result type are those recorded in the thunk's type. Repeated forcing denotes
  repeated computation, whereas `mem` supplies sharing of chosen results. -/
  | force {context : Ctx} {grade : Type.Grade} {result : Type.Ty} :
      Phrase context (.val (.thunk grade result)) → Phrase context (.code grade result)
  /-- A mass-one s-finite law read as a probability law. It is the only phrase
  that turns `sfin` code into `prob` code, and it never changes the law.

  The constructor records the change of grade but carries no proof of total
  mass one. The separate semantic safety judgment requires that condition
  wherever the promoted code is interpreted. Promotion does not normalize
  an arbitrary s-finite law. -/
  | promote {context : Ctx} {result : Type.Ty} :
      Phrase context (.code .sfin result) → Phrase context (.code .prob result)
  /-- The zero law. It exists only at `sfin`. -/
  | fail {context : Ctx} {result : Type.Ty} : Phrase context (.code .sfin result)
  /-- State recursion. The body reads the current state and `again`, which
  calls the recursion at a new state: a call is `force (app again s)`. The law
  is the least fixed point of the body's positive reading, read at the initial
  state.

  The initial expression supplies a value of type `state`. In the body,
  the current state is the head variable and the recursive function is the
  next variable. That function returns an s-finite thunk, so a recursive call
  must be forced. The constructor supplies no termination proof or iteration
  budget. The least-law interpretation requires its own safety premises. -/
  | fix {context : Ctx} {state result : Type.Ty} :
      Phrase context (.val state) →
      Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result) →
      Phrase context (.code .sfin result)
  /-- Effectful structural recursion over a runtime list: run the initial code,
  then the step once per element of the list, in order, each time from the state
  the last step left. The step reads the element at the head of its context and
  the state beneath it. Its law is the initial law bound against the steps'
  laws, one per element. -/
  | foldM {context : Ctx} {element state : Type.Ty} {grade : Type.Grade} :
      Phrase context (.code grade state) →
      Phrase (element :: state :: context) (.code grade state) →
      Phrase context (.val (.list element)) →
      Phrase context (.code grade state)
  /-- The total normalizer: `ok` of a probability thunk holding the normalized
  law where the body's mass is finite and nonzero, and otherwise the class of
  the mass, zero or infinite.

  `Normalized result` is a sum type: its left case carries the probability
  thunk, and its right case distinguishes zero from infinite mass using two
  unit cases. The output is always probability-graded once the body has its
  s-finite interpretation. A successful case suspends the normalized law
  rather than drawing a value from it immediately. -/
  | normalizeTotal {context : Ctx} {result : Type.Ty} :
      Phrase context (.code .sfin result) → Phrase context (.code .prob (Normalized result))
  | roll {context : Ctx} {children : Type.Children} {fields : Type.Fields children} {sort : Nat} :
      Phrase context (.val (Type.Ty.layer children fields sort)) →
      Phrase context (.val (.data children fields sort))
  | unroll {context : Ctx} {children : Type.Children} {fields : Type.Fields children} {sort : Nat}
      {layer : Type.Ty} :
      Phrase context (.val (.data children fields sort)) →
      PLift (Type.Ty.layer children fields sort = layer) → Phrase context (.val layer)
  | fold {context : Ctx} {children : Type.Children} {fields : Type.Fields children} {results : List Type.Ty}
      {sort : Nat} {result : Type.Ty} :
      Phrase context (.val (Type.Ty.algebra fields results)) →
      Phrase context (.val (.data children fields sort)) →
      PLift (results.getD sort .unit = result) → Phrase context (.val result)
  /-- A ranked recursive probability table. The rank is closed over its key.
  The body reads the key and a handle masked to strictly lower ranks. -/
  | memRec {context : Ctx} {key result rankTy : Type.Ty} :
      Key key → RankType rankTy → Phrase [key] (.val rankTy) →
      Phrase (key :: .arrow key (.sum .unit result) :: context) (.code .prob result) →
      Phrase context (.code .prob (.arrow key result))
  /-- Ranked state recursion. The rank is closed over the state, and the
  body reads the state and a handle masked to strictly lower ranks. -/
  | rankFix {context : Ctx} {state result rankTy : Type.Ty} {grade : Type.Grade} :
      RankType rankTy → Phrase [state] (.val rankTy) →
      Phrase context (.val state) →
      Phrase (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) (.code grade result) →
      Phrase context (.code grade result)

namespace Phrase

@[match_pattern] abbrev bool {context : Ctx} (value : Bool) : Phrase context (.val .bool) :=
  Phrase.literal .bool value
@[match_pattern] abbrev nat {context : Ctx} (value : Nat) : Phrase context (.val .nat) :=
  Phrase.literal .nat value
@[match_pattern] abbrev atom {context : Ctx} (value : String) : Phrase context (.val .atom) :=
  Phrase.literal .atom value
@[match_pattern] abbrev rat {context : Ctx} (d : Type.Domain) (value : Type.Domain.RatIn d) :
    Phrase context (.val (.real d)) :=
  Phrase.literal (.real d) value
@[match_pattern] abbrev widen {context : Ctx} {d e : Type.Domain} (le : d ≤ e) :
    Phrase context (.val (.real d)) → Phrase context (.val (.real e)) :=
  Phrase.unary (.widen le)
@[match_pattern] abbrev clamp {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .nonneg)) :=
  Phrase.unary .clamp
@[match_pattern] abbrev classify {context : Ctx} (d : Type.Domain) :
    Phrase context (.val (.real .all)) → Phrase context (.val (.sum .unit (.real d))) :=
  Phrase.unary (.classify d)
@[match_pattern] abbrev sqrt {context : Ctx} {d r : Type.Domain}
    (row : Type.Domain.sqrtRow d = some r) :
    Phrase context (.val (.real d)) → Phrase context (.val (.real r)) :=
  Phrase.unary (.sqrt row)
@[match_pattern] abbrev exp {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .positive)) :=
  Phrase.unary .exp
@[match_pattern] abbrev log {context : Ctx} :
    Phrase context (.val (.real .positive)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .log
@[match_pattern] abbrev log1p {context : Ctx} :
    Phrase context (.val (.real .aboveMinusOne)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .log1p
@[match_pattern] abbrev natToReal {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val (.real .all)) :=
  Phrase.unary .natToReal
@[match_pattern] abbrev natFloor {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val .nat) :=
  Phrase.unary .natFloor
@[match_pattern] abbrev neg {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .neg
@[match_pattern] abbrev lgamma {context : Ctx} :
    Phrase context (.val (.real .positive)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .lgamma
@[match_pattern] abbrev sin {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .sin
@[match_pattern] abbrev cos {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .cos
@[match_pattern] abbrev atan {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .atan
@[match_pattern] abbrev normalCdf {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .unitInterval)) :=
  Phrase.unary .normalCdf
@[match_pattern] abbrev logNormalCdf {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .logNormalCdf
@[match_pattern] abbrev tanh {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .all)) :=
  Phrase.unary .tanh
@[match_pattern] abbrev logistic {context : Ctx} :
    Phrase context (.val (.real .all)) → Phrase context (.val (.real .unitInterval)) :=
  Phrase.unary .logistic
@[match_pattern] abbrev pi {context : Ctx} : Phrase context (.val (.real .positive)) :=
  Phrase.nullary .pi
@[match_pattern] abbrev add {context : Ctx} {d e r : Type.Domain}
    (row : Type.Domain.addRow d e = some r) :
    Phrase context (.val (.real d)) →
      Phrase context (.val (.real e)) →
      Phrase context (.val (.real r)) :=
  Phrase.binary (.add row)
@[match_pattern] abbrev mul {context : Ctx} {d e r : Type.Domain}
    (row : Type.Domain.mulRow d e = some r) :
    Phrase context (.val (.real d)) →
      Phrase context (.val (.real e)) →
      Phrase context (.val (.real r)) :=
  Phrase.binary (.mul row)
@[match_pattern] abbrev sub {context : Ctx} :
    Phrase context (.val (.real .all)) →
      Phrase context (.val (.real .all)) →
      Phrase context (.val (.real .all)) :=
  Phrase.binary .sub
@[match_pattern] abbrev div {context : Ctx} {d e r : Type.Domain}
    (row : Type.Domain.divRow d e = some r) :
    Phrase context (.val (.real d)) →
      Phrase context (.val (.real e)) →
      Phrase context (.val (.real r)) :=
  Phrase.binary (.div row)
@[match_pattern] abbrev lt {context : Ctx} (d : Type.Domain) :
    Phrase context (.val (.real d)) →
      Phrase context (.val (.real d)) →
      Phrase context (.val .bool) :=
  Phrase.binary (.lt d)
@[match_pattern] abbrev natEq {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .bool) :=
  Phrase.binary .natEq
@[match_pattern] abbrev natAdd {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .nat) :=
  Phrase.binary .natAdd
@[match_pattern] abbrev natSub {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .nat) :=
  Phrase.binary .natSub
@[match_pattern] abbrev natMul {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .nat) :=
  Phrase.binary .natMul
@[match_pattern] abbrev natDiv {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .nat) :=
  Phrase.binary .natDiv
@[match_pattern] abbrev natMod {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .nat) :=
  Phrase.binary .natMod
@[match_pattern] abbrev natLt {context : Ctx} :
    Phrase context (.val .nat) → Phrase context (.val .nat) → Phrase context (.val .bool) :=
  Phrase.binary .natLt

end Phrase

/-- A deterministic expression inside a generative model, such as a parameter,
arithmetic formula, density value, pair, or function, that computes a value of
type `ty` from the variables in `context` without drawing random numbers or
reweighting runs.

Formally, `Val context ty` abbreviates `Phrase context (.val ty)`.

**Obligations.** Syntactic typing alone does not certify measurability or
purity. Inference rules and base evaluation require `ValueMeasurable` or `Pure`
evidence when interpreting a `Val`.

**Surface spelling.** Written as `Γ ⊢ τ` (or `ch def f (x : ℝ) ⊢ ℝ := ...`) in
`ch def` signatures and `ch%` quotations. -/
@[api programs]
abbrev Val (context : Ctx) (ty : Type.Ty) : Type := Phrase context (.val ty)

/-- A generative model or probabilistic computation in RePPL (`λCh`) that takes
inputs typed by `context`, performs random draws and optional likelihood
weighting, and produces outcomes of type `ty`. Its `grade` records whether the
program is a normalized probability distribution (`.prob`) or an unnormalized
weighted measure (`.sfin`).

Formally, `Code context grade ty` abbreviates
`Phrase context (.code grade ty)`.

**Obligations.** Well-typed syntax does not by itself assert safety or
finiteness. Semantic judgments (`Meaning.Safe`, `FirstOrderContext`) supply the
premises under which a `Code` denotes its kernel.

**Surface spelling.** Written as `Γ ⊢ Prob τ` (grade `.prob`) or `Γ ⊢ Measure τ`
(grade `.sfin`) via `ch def` and `do`-notation. -/
@[api programs]
abbrev Code (context : Ctx) (grade : Type.Grade) (ty : Type.Ty) : Type :=
  Phrase context (.code grade ty)

/-- A typed list of value expressions supplied as arguments to a primitive
`λCh` computation constructor in `context`.

Formally, `Args context types` abbreviates `Phrase context (.args types)`.

**Obligations.** Tuple length and element types must match the primitive's
declared `parameters` list statically.

**Surface spelling.** Constructed internally by `ch%` and `ch def` elaboration
when applying primitive draws or operations. -/
@[api programs]
abbrev Args (context : Ctx) (types : List Type.Ty) : Type := Phrase context (.args types)

/-- Draw a continuous random number uniformly between `0` and `1`, serving as
the foundational source of randomness from which continuous and discrete
distributions in RePPL are built.

Typed as a probability-graded computation
`Code context .prob (.real .unitInterval)`.

**Obligations.** Requires no parameters and has total probability mass `1` in
every environment.

**Surface spelling.** Written `let u ← uniform` inside a `ch def` `do`-block
(the two-argument `uniform a b` shifts and scales this primitive to `[a, b]`). -/
@[api programs]
def Uniform {context : Ctx} : Code context .prob (.real .unitInterval) := .prim .uniform .argsNil

/-- Attach a runtime execution check (`requirement`) to a value expression so
compiled samplers verify a numerical side condition (such as a positive total
weight vector) before using `value`.

Typed as `Code context .prob ty` via `Phrase.prim (.require requirement)`. -/
def Code.require {context : Ctx} {ty : Type.Ty} (requirement : ExecutionRequirement ty)
    (value : Val context ty) : Code context .prob ty :=
  .prim (.require requirement) (.argsCons value .argsNil)

/-! Typed views keep the familiar value and computation constructor names. -/

namespace Val

/-- Read a parameter or local variable from the current context as a value. -/
@[match_pattern] abbrev var {context : Ctx} {ty : Type.Ty} : Var context ty → Val context ty :=
  Phrase.var
/-- The unique deterministic value of type `Unit`. -/
@[match_pattern] abbrev unit {context : Ctx} : Val context .unit := Phrase.unit
@[match_pattern] abbrev atomEq {context : Ctx} :
    Val context .atom → Val context .atom → Val context .bool :=
  Phrase.atomEq
@[match_pattern] abbrev indexEq {context : Ctx} {shape : Type.Shape} :
    Val context (.index shape) → Val context (.index shape) → Val context .bool :=
  Phrase.indexEq
@[match_pattern] abbrev indexArith {context : Ctx} {n m : Nat} :
    IndexArith → Val context (.index [n]) → Val context (.index [m]) → Val context (Checked n) :=
  Phrase.indexArith

/-- Embed a constant Lean literal (number, Boolean, atom, index, or literal
tensor) into a `λCh` model expression. -/
@[match_pattern] abbrev literal {context : Ctx} {ty : Type.Ty} :
    (form : LiteralForm .top ty) → form.Carrier → Val context ty :=
  Phrase.literal
/-- Combine two value expressions into an ordered pair `(a, b)`. -/
@[match_pattern] abbrev pair {context : Ctx} {left right : Type.Ty} :
    Val context left → Val context right → Val context (.product left right) :=
  Phrase.pair
/-- Extract the first component of a pair value. -/
@[match_pattern] abbrev fst {context : Ctx} {left right : Type.Ty} :
    Val context (.product left right) → Val context left :=
  Phrase.projectFirst
/-- Extract the second component of a pair value. -/
@[match_pattern] abbrev snd {context : Ctx} {left right : Type.Ty} :
    Val context (.product left right) → Val context right :=
  Phrase.projectSecond
/-- Tag a value as the left branch of a sum type (`left ⊕ right`). -/
@[match_pattern] abbrev inl {context : Ctx} {left right : Type.Ty} :
    Val context left → Val context (.sum left right) :=
  Phrase.inl
/-- Tag a value as the right branch of a sum type (`left ⊕ right`). -/
@[match_pattern] abbrev inr {context : Ctx} {left right : Type.Ty} :
    Val context right → Val context (.sum left right) :=
  Phrase.inr
/-- Branch deterministically on a tagged sum value, evaluating the left or
right expression with the branch payload bound in scope. -/
@[match_pattern] abbrev sumCases {context : Ctx} {left right result : Type.Ty} :
    Val context (.sum left right) →
      Val (left :: context) result →
      Val (right :: context) result →
      Val context result :=
  Phrase.valueSumCases
/-- Build a pure function value (`argument → result`) inside a `λCh` model by
binding one input variable of type `argument`. -/
@[match_pattern] abbrev lam {context : Ctx} {argument result : Type.Ty} :
    Val (argument :: context) result → Val context (.arrow argument result) :=
  Phrase.lam
/-- Apply a pure `λCh` function value to an argument expression. -/
@[match_pattern] abbrev app {context : Ctx} {argument result : Type.Ty} :
    Val context (.arrow argument result) → Val context argument → Val context result :=
  Phrase.app
/-- Choose deterministically between two value expressions according to a
Boolean condition (`if cond then a else b`). -/
@[match_pattern] abbrev ite {context : Ctx} {result : Type.Ty} :
    Val context .bool → Val context result → Val context result → Val context result :=
  Phrase.ite
@[match_pattern] abbrev bool {context : Ctx} : Bool → Val context .bool := Phrase.bool
@[match_pattern] abbrev nat {context : Ctx} : Nat → Val context .nat := Phrase.nat
@[match_pattern] abbrev atom {context : Ctx} : String → Val context .atom := Phrase.atom
@[match_pattern] abbrev rat {context : Ctx} (d : Type.Domain) :
    Type.Domain.RatIn d → Val context (.real d) :=
  Phrase.rat d
@[match_pattern] abbrev widen {context : Ctx} {d e : Type.Domain} (le : d ≤ e) :
    Val context (.real d) → Val context (.real e) :=
  Phrase.widen le
@[match_pattern] abbrev clamp {context : Ctx} :
    Val context (.real .all) → Val context (.real .nonneg) :=
  Phrase.clamp
@[match_pattern] abbrev classify {context : Ctx} (d : Type.Domain) :
    Val context (.real .all) → Val context (.sum .unit (.real d)) :=
  Phrase.classify d
@[match_pattern] abbrev sqrt {context : Ctx} {d r : Type.Domain}
    (row : Type.Domain.sqrtRow d = some r) : Val context (.real d) → Val context (.real r) :=
  Phrase.sqrt row
@[match_pattern] abbrev exp {context : Ctx} :
    Val context (.real .all) → Val context (.real .positive) :=
  Phrase.exp
@[match_pattern] abbrev log {context : Ctx} :
    Val context (.real .positive) → Val context (.real .all) :=
  Phrase.log
@[match_pattern] abbrev log1p {context : Ctx} :
    Val context (.real .aboveMinusOne) → Val context (.real .all) :=
  Phrase.log1p
@[match_pattern] abbrev natToReal {context : Ctx} : Val context .nat → Val context (.real .all) :=
  Phrase.natToReal
@[match_pattern] abbrev natFloor {context : Ctx} : Val context (.real .all) → Val context .nat :=
  Phrase.natFloor
@[match_pattern] abbrev neg {context : Ctx} : Val context (.real .all) → Val context (.real .all) :=
  Phrase.neg
@[match_pattern] abbrev lgamma {context : Ctx} :
    Val context (.real .positive) → Val context (.real .all) :=
  Phrase.lgamma
@[match_pattern] abbrev sin {context : Ctx} : Val context (.real .all) → Val context (.real .all) :=
  Phrase.sin
@[match_pattern] abbrev cos {context : Ctx} : Val context (.real .all) → Val context (.real .all) :=
  Phrase.cos
@[match_pattern] abbrev atan {context : Ctx} :
    Val context (.real .all) → Val context (.real .all) :=
  Phrase.atan
@[match_pattern] abbrev normalCdf {context : Ctx} :
    Val context (.real .all) → Val context (.real .unitInterval) :=
  Phrase.normalCdf
@[match_pattern] abbrev logNormalCdf {context : Ctx} :
    Val context (.real .all) → Val context (.real .all) :=
  Phrase.logNormalCdf
@[match_pattern] abbrev tanh {context : Ctx} :
    Val context (.real .all) → Val context (.real .all) :=
  Phrase.tanh
@[match_pattern] abbrev logistic {context : Ctx} :
    Val context (.real .all) → Val context (.real .unitInterval) :=
  Phrase.logistic
@[match_pattern] abbrev pi {context : Ctx} : Val context (.real .positive) := Phrase.pi
@[match_pattern] abbrev add {context : Ctx} {d e r : Type.Domain}
    (row : Type.Domain.addRow d e = some r) :
    Val context (.real d) → Val context (.real e) → Val context (.real r) :=
  Phrase.add row
@[match_pattern] abbrev mul {context : Ctx} {d e r : Type.Domain}
    (row : Type.Domain.mulRow d e = some r) :
    Val context (.real d) → Val context (.real e) → Val context (.real r) :=
  Phrase.mul row
@[match_pattern] abbrev sub {context : Ctx} :
    Val context (.real .all) → Val context (.real .all) → Val context (.real .all) :=
  Phrase.sub
@[match_pattern] abbrev div {context : Ctx} {d e r : Type.Domain}
    (row : Type.Domain.divRow d e = some r) :
    Val context (.real d) → Val context (.real e) → Val context (.real r) :=
  Phrase.div row
/-- Test whether one real-valued model quantity is strictly less than another
in the same numeric domain, returning a Boolean (`Val context .bool`) for
branching or indicator events.

**Obligations.** Both operands must share the same `Type.Domain` `d` (widen
with `toReal` when comparing across distinct domains).

**Surface spelling.** Written `x < y` inside `ch def` and `ch%` expressions. -/
@[api programs, match_pattern] abbrev lt {context : Ctx} (d : Type.Domain) :
    Val context (.real d) → Val context (.real d) → Val context .bool :=
  Phrase.lt d
@[match_pattern] abbrev natEq {context : Ctx} :
    Val context .nat → Val context .nat → Val context .bool :=
  Phrase.natEq
@[match_pattern] abbrev natAdd {context : Ctx} :
    Val context .nat → Val context .nat → Val context .nat :=
  Phrase.natAdd
@[match_pattern] abbrev natSub {context : Ctx} :
    Val context .nat → Val context .nat → Val context .nat :=
  Phrase.natSub
@[match_pattern] abbrev natMul {context : Ctx} :
    Val context .nat → Val context .nat → Val context .nat :=
  Phrase.natMul
@[match_pattern] abbrev natDiv {context : Ctx} :
    Val context .nat → Val context .nat → Val context .nat :=
  Phrase.natDiv
@[match_pattern] abbrev natMod {context : Ctx} :
    Val context .nat → Val context .nat → Val context .nat :=
  Phrase.natMod
@[match_pattern] abbrev natLt {context : Ctx} :
    Val context .nat → Val context .nat → Val context .bool :=
  Phrase.natLt
/-- Reduce all entries of a fixed-shape numeric tensor into a single scalar
using an associative reduction such as sum, product, minimum, or maximum.

Formally, `Val.reduce op numeric tensor` wraps `Phrase.reduce` over a tensor of
type `Val context (.tensor shape element)`. -/
@[match_pattern] abbrev reduce {context : Ctx} {shape : Type.Shape} {element : Type.Ty}
    (op : Reduction) (numeric : Numeric element) :
    Val context (.tensor shape element) → Val context element :=
  Phrase.reduce op numeric
/-- Build a fixed-shape vector or tensor deterministically by giving a formula
for the entry at each coordinate index, without performing random draws or
likelihood scoring.

Formally, `Val.tabulate` evaluates a `Val (.index shape :: context) element`
over every position in `shape` to produce `Val context (.tensor shape element)`.

**Obligations.** The body must be a value expression (`Val`) in context
`.index shape :: context`. Use `Code.vmap` when each entry needs its own random
draw or score.

**Surface spelling.** Written `tabulate fun i => ...` inside `ch def` and `ch%`. -/
@[api programs, match_pattern] abbrev tabulate {context : Ctx} {shape : Type.Shape} {element : Type.Ty} :
    Val (.index shape :: context) element → Val context (.tensor shape element) :=
  Phrase.tabulate
/-- Look up a single element of a fixed-shape vector or tensor at a statically
checked coordinate index, with bounds verified at compile time.

Formally, indexes a `Val context (.tensor shape element)` by a
`Val context (.index shape)` to yield `Val context element`.

**Obligations.** The index's shape must match the tensor's `shape` statically,
eliminating out-of-bounds failures.

**Surface spelling.** Written `xs[i]` inside `ch def` and `ch%`. -/
@[api programs, match_pattern] abbrev tensorIndex {context : Ctx} {shape : Type.Shape} {element : Type.Ty} :
    Val context (.tensor shape element) → Val context (.index shape) → Val context element :=
  Phrase.tensorIndex
/-- Batched general tensor contraction over static batch and contracting axes. -/
@[match_pattern] abbrev dotGeneral {context : Ctx} {lhsShape rhsShape outShape : Type.Shape}
    {element : Type.Ty} (spec : DotGeneralSpec) (numeric : Numeric element)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    Val context (.tensor lhsShape element) →
      Val context (.tensor rhsShape element) →
      Val context (.tensor outShape element) :=
  Phrase.dotGeneral spec numeric ⟨valid⟩
/-- Sparse additive tensor update accumulating indexed updates into a base tensor. -/
@[match_pattern] abbrev scatterAdd {context : Ctx} {targetShape updateShape : Type.Shape}
    {element : Type.Ty} (numeric : Numeric element) :
    Val context (.tensor targetShape element) →
      Val context (.tensor updateShape (.index targetShape)) →
      Val context (.tensor updateShape element) →
      Val context (.tensor targetShape element) :=
  Phrase.scatterAdd numeric
@[match_pattern] abbrev roll {context : Ctx} {children : Type.Children}
    {fields : Type.Fields children} {sort : Nat} :
    Val context (Type.Ty.layer children fields sort) → Val context (.data children fields sort) :=
  Phrase.roll
@[match_pattern] abbrev unroll {context : Ctx} {children : Type.Children}
    {fields : Type.Fields children} {sort : Nat} {layer : Type.Ty} :
    Val context (.data children fields sort) →
      PLift (Type.Ty.layer children fields sort = layer) →
      Val context layer :=
  Phrase.unroll
/-- Collapse a finite inductive data value (such as a list or tree) into a
summary value by supplying a combining rule for each constructor.

Formally, `Val.fold` applies a pure catamorphism (`Phrase.fold`) with the
algebra `Val context (Type.Ty.algebra fields results)` to a value of type
`.data children fields sort`. For probabilistic or scored iteration over a list,
use `Code.foldM`. -/
@[match_pattern] abbrev fold {context : Ctx} {children : Type.Children}
    {fields : Type.Fields children} {results : List Type.Ty} {sort : Nat} {result : Type.Ty} :
    Val context (Type.Ty.algebra fields results) →
      Val context (.data children fields sort) →
      PLift (results.getD sort .unit = result) →
      Val context result :=
  Phrase.fold
/-- Package a probabilistic computation as a reusable recipe (a thunk) that can
be passed around or returned as data without executing it yet. Each time the
thunk is forced with `Code.force`, the stored model runs afresh with independent
random draws.

Formally, suspends `Code context grade result` into
`Val context (.thunk grade result)`, keeping both its grade and result type.

**Obligations.** Requires only syntactic typing of the suspended body. Running
the stored computation requires `Code.force`.

**Surface spelling.** Written `thunk (do ...)` inside `ch def` and `ch%`
expressions. -/
@[api programs, match_pattern] abbrev thunk {context : Ctx} {grade : Type.Grade} {result : Type.Ty} :
    Code context grade result → Val context (.thunk grade result) :=
  Phrase.thunk

end Val

def _root_.RePPL.Ch.Syntax.Type.Domain.RatIn.toNNRat (value : Type.Domain.RatIn .nonneg) : NNRat :=
  NNRat.ofRat value.val (Type.Domain.holdsRat_nonneg value.property)

/-- The reciprocal of a shape's number of entries, as an exact rational. An empty
shape has none, and the reciprocal is then zero, as totalized division gives. -/
def _root_.RePPL.Ch.Syntax.Type.Shape.reciprocalCount (shape : Type.Shape) : Rat :=
  Rat.divInt 1 (Type.Shape.enumerate shape).length

theorem _root_.RePPL.Ch.Syntax.Type.Shape.reciprocalCount_nonneg (shape : Type.Shape) :
    Type.Domain.nonneg.HoldsRat (Type.Shape.reciprocalCount shape) = true :=
  decide_eq_true (Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _))

namespace Code

/-- Finish a probabilistic step by returning a deterministic value with
certainty (a Dirac point mass at `value`), adding no randomness or likelihood
reweighting.

Typed as a probability-graded computation `Code context .prob result` with
total mass `1`.

**Obligations.** Requires only syntactic typing of the returned value
expression.

**Surface spelling.** Written `return v` or `pure v` inside a `ch def`
`do`-block. -/
@[api programs, match_pattern] abbrev ret {context : Ctx} {result : Type.Ty} :
    Val context result → Code context .prob result :=
  Phrase.ret
/-- Invoke a built-in probabilistic primitive (such as a unit-interval uniform
draw or a runtime requirement) on a typed argument tuple.

`primitive.parameters`, `primitive.grade`, and `primitive.result` fix the
argument types, grade, and result type of the resulting `Code`. -/
@[match_pattern] abbrev prim {context : Ctx} (primitive : Prim) :
    Args context primitive.parameters → Code context primitive.grade primitive.result :=
  Phrase.prim primitive
/-- View a normalized probability distribution (`Prob result`) as an
unnormalized measure (`Measure result`) with the exact same law and total mass
`1`, so it can appear alongside `score` or in a branch returning a `Measure`.

Formally, `Code.lift` upgrades `Code context .prob result` to
`Code context .sfin result` without changing its denoted measure. -/
@[match_pattern] abbrev lift {context : Ctx} {result : Type.Ty} :
    Code context .prob result → Code context .sfin result :=
  Phrase.lift
/-- Chain two steps of a generative model in sequence: run the first step, bind
its sampled value into scope for the second step, and integrate over the
intermediate outcome to obtain the combined distribution or measure.

Formally, `Code.bind` performs Kleisli sequencing of `Code context left first`
and `Code (first :: context) right result`, yielding grade
`Grade.join left right`.

**Obligations.** The composite remains `prob`-graded only when both steps have
grade `.prob`. Any `sfin` step (such as `score`) yields grade `.sfin`.

**Surface spelling.** Written `let x ← m` followed by `body` in a `ch def`
`do`-block. -/
@[api programs, match_pattern] abbrev bind {context : Ctx} {first result : Type.Ty} {left right : Type.Grade} :
    Code context left first →
      Code (first :: context) right result →
      Code context (Type.Grade.join left right) result :=
  Phrase.bind
/-- Sequence two computations that already share the same grade (`prob` or
`sfin`), keeping the output grade unchanged without invoking `Grade.join`. -/
def seq {context : Ctx} {first result : Type.Ty} :
    {grade : Type.Grade} →
      Code context grade first →
      Code (first :: context) grade result →
      Code context grade result
  | .prob, source, body => Phrase.bind (left := .prob) (right := .prob) source body
  | .sfin, source, body => Phrase.bind (left := .sfin) (right := .sfin) source body
/-- Place a normalized probability computation (`Prob result`) at a target
grade, leaving it unchanged at `.prob` and lifting it to `.sfin` when needed. -/
def atGrade {context : Ctx} {result : Type.Ty} :
    (grade : Type.Grade) → Code context .prob result → Code context grade result
  | .prob, code => code
  | .sfin, code => Phrase.lift code
/-- Reweight the current execution path by how well it explains observed data,
multiplying the run's measure weight by a nonnegative likelihood factor (such as
a normal density evaluated at an observation). Paths with weight zero are ruled
out, and normalizing the resulting weighted measure yields the Bayesian
posterior.

Formally, `Code.score` takes a nonnegative real expression
`Val context (.real .nonneg)` and produces `Code context .sfin .unit` whose law
is that weight times the unit point mass.

**Obligations.** The weight argument must have domain `.nonneg` (`ℝ≥0`). Use
`toNNReal` for strictly positive densities such as `normalDensity`. Because
`score` has grade `.sfin`, models containing it have type `Measure τ` rather
than `Prob τ`.

**Surface spelling.** Written `score (toNNReal (normalDensity pos r y))` inside
a `ch def ... ⊢ Measure τ` `do`-block. -/
@[api programs, match_pattern] abbrev score {context : Ctx} :
    Val context (.real .nonneg) → Code context .sfin .unit :=
  Phrase.score
/-- Branch a probabilistic model on a tagged sum value (`left ⊕ right`), running
either the left or right sub-program with the unpacked payload bound in scope.

Both branches share the same `grade` (`prob` or `sfin`) and `result` type. -/
@[match_pattern] abbrev sumCases {context : Ctx} {left right result : Type.Ty}
    {grade : Type.Grade} :
    Val context (.sum left right) →
      Code (left :: context) grade result →
      Code (right :: context) grade result →
      Code context grade result :=
  Phrase.sumCases
/-- Sum an unnormalized measure over every value of a discrete countable index
type, accumulating total mass across all index choices without dividing by the
number of choices.

Requires `Key index` evidence that `index` is countable and an `.sfin`-graded
body with the index bound at the head of its context. -/
@[match_pattern] abbrev superpose {context : Ctx} {index result : Type.Ty} :
    Key index → Code (index :: context) .sfin result → Code context .sfin result :=
  Phrase.superpose
/-- Create a random lookup table (stochastic memoization) that assigns each
distinct key its own latent draw on first access and returns that same value
whenever the key is queried again, allowing models to represent an unbounded
collection of persistent latent properties (such as object attributes or
nonparametric clusters).

Formally, `Code.mem` returns `Code context .prob (.arrow key result)` whose law
draws independently at each key while sharing draws for repeated queries of the
same key. Each fresh call to `mem` creates an independent random table.

**Obligations.** Requires a `Key key` witness certifying countable key
representation and a `prob`-graded body (`Code (key :: context) .prob result`).

**Surface spelling.** Written `let f ← mem fun k => ...` inside a `ch def`
`do`-block. -/
@[api programs, match_pattern] abbrev mem {context : Ctx} {key result : Type.Ty} :
    Key key → Code (key :: context) .prob result → Code context .prob (.arrow key result) :=
  Phrase.mem
/-- Create a recursively defined random lookup table indexed by a countable
key whose entries may query strictly smaller keys according to a well-founded
rank function (such as dynamic programming or recursive stochastic processes).

Requires `Key key`, a `RankType rankTy` with rank expression `Val [key] rankTy`,
and a `prob`-graded body receiving the key and a handle masked to strictly lower
ranks. -/
@[match_pattern] abbrev memRec {context : Ctx} {key result rankTy : Type.Ty} :
    Key key → RankType rankTy → Val [key] rankTy →
      Code (key :: .arrow key (.sum .unit result) :: context) .prob result →
      Code context .prob (.arrow key result) :=
  Phrase.memRec
/-- Run the same probabilistic sub-model independently across every element of
a fixed-shape vector or tensor, returning a tensor of outcomes of the same shape
(the plate pattern for independent observations or latent components).

Formally, `Code.vmap` executes `Code (argument :: context) grade result` at
each lane of `Val context (.tensor shape argument)`, denoting the product of the
per-lane laws.

**Obligations.** Preserves the body's `grade` (`prob` or `sfin`) and static
`shape`. Separate lanes draw independently.

**Surface spelling.** Written `let ys ← vmap xs fun x => ...` inside a `ch def`
`do`-block. -/
@[api programs, match_pattern] abbrev vmap {context : Ctx} {shape : Type.Shape} {argument result : Type.Ty}
    {grade : Type.Grade} :
    Val context (.tensor shape argument) →
      Code (argument :: context) grade result →
      Code context grade (.tensor shape result) :=
  Phrase.vmap
/-- Run a suspended computation packaged by `Val.thunk`, performing its random
draws and any likelihood scoring right now.

Formally, turns `Val context (.thunk grade result)` back into
`Code context grade result` with the same grade and law.

**Obligations.** Forcing a thunk built with `Val.thunk` evaluates the stored
body directly with no memoization across calls.

**Surface spelling.** Written `let x ← force t` inside a `ch def` `do`-block. -/
@[api programs, match_pattern] abbrev force {context : Ctx} {grade : Type.Grade} {result : Type.Ty} :
    Val context (.thunk grade result) → Code context grade result :=
  Phrase.force
/-- Certify that an unnormalized measure computation (`Measure result`) in fact
has total mass `1` everywhere, upgrading its static grade to `Prob result`
without altering its law.

`Code.promote` does not divide by total mass. Semantic safety (`Meaning.Safe`)
requires a proof that the underlying s-finite law is already normalized. -/
@[match_pattern] abbrev promote {context : Ctx} {result : Type.Ty} :
    Code context .sfin result → Code context .prob result :=
  Phrase.promote
/-- Reject the current execution path completely by assigning zero measure
mass, used for hard constraints and impossible branches.

Typed as `Code context .sfin result`, denoting the zero measure on `result`. -/
@[match_pattern] abbrev fail {context : Ctx} {result : Type.Ty} : Code context .sfin result :=
  Phrase.fail
/-- Run a stateful probabilistic loop (`fix`) starting from an initial state
until the body returns a final result instead of calling itself again, useful
for rejection sampling, random walks, or variable-length generative processes.

Formally, `Code.fix` constructs `.sfin`-graded state recursion whose semantic
meaning is the least fixed point of the body's positive operator. In the body,
the current `state` is the head variable and the recursive handle
`state → Thunk (Measure result)` is the next variable. -/
@[match_pattern] abbrev fix {context : Ctx} {state result : Type.Ty} :
    Val context state →
      Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result →
      Code context .sfin result :=
  Phrase.fix
/-- Run a well-founded recursive probabilistic loop whose recursive calls are
restricted to states with a strictly smaller rank, ensuring termination at
either grade (`prob` or `sfin`).

Takes a `RankType rankTy`, a rank expression `Val [state] rankTy`, an initial
state, and a body receiving the state and a handle masked to strictly lower
ranks. -/
@[match_pattern] abbrev rankFix {context : Ctx} {state result rankTy : Type.Ty}
    {grade : Type.Grade} :
    RankType rankTy → Val [state] rankTy → Val context state →
      Code (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) grade result →
      Code context grade result :=
  Phrase.rankFix
/-- Step a probabilistic model sequentially across a list of data points (such
as time-series observations in a state-space model or Kalman filter), starting
from an initial state distribution and updating the state at each element in
order.

Formally, `Code.foldM initial step rows` runs `initial : Code context grade state`
and then binds `step : Code (element :: state :: context) grade state` once per
element of `rows : Val context (.list element)` in list order, preserving
`grade` (`prob` or `sfin`). Surface `for y in ys do` loops inside `ch def`
elaborate to `Code.foldM`. -/
@[match_pattern] abbrev foldM {context : Ctx} {element state : Type.Ty} {grade : Type.Grade} :
    Code context grade state →
      Code (element :: state :: context) grade state →
      Val context (.list element) →
      Code context grade state :=
  Phrase.foldM
/-- Condition an unnormalized model (`Measure result`) into a normalized
posterior distribution whenever its total evidence is finite and positive,
explicitly classifying degenerate zero-mass and infinite-mass cases.

Returns `Code context .prob (Normalized result)`: `inl` holds a suspended
`Prob result` thunk for the normalized posterior, while `inr` tags zero or
infinite total mass. -/
@[match_pattern] abbrev normalizeTotal {context : Ctx} {result : Type.Ty} :
    Code context .sfin result → Code context .prob (Normalized result) :=
  Phrase.normalizeTotal

end Code

/-- Syntactic generative-fragment evidence. It is thunk freedom plus total types
at variables, projections, injections, and abstractions. It rejects `lift`,
`score`, `superpose`, `mem`, `thunk`, `force`, `promote`, `fail`, `fix`, `foldM`, and
`normalizeTotal`, so it cannot gate the denotation of scored code. Runtime support and laws require
their own realization judgment. -/
@[implicit_reducible] def Phrase.admitted :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var (ty := ty) _ => ty.total
  | _, _, .unit => true
  | _, _, .atomEq left right => left.admitted && right.admitted
  | _, _, .indexEq left right => left.admitted && right.admitted
  | _, _, .indexArith _ left right => left.admitted && right.admitted
  | _, _, .literal _ _ => true
  | _, _, .pair left right => left.admitted && right.admitted
  | _, _, .projectFirst (left := left) (right := right) child =>
      left.total && (right.total && child.admitted)
  | _, _, .projectSecond (left := left) (right := right) child =>
      left.total && (right.total && child.admitted)
  | _, _, .inl (left := left) (right := right) child =>
      left.total && (right.total && child.admitted)
  | _, _, .inr (left := left) (right := right) child =>
      left.total && (right.total && child.admitted)
  | _, _, .valueSumCases scrutinee left right =>
      scrutinee.admitted && (left.admitted && right.admitted)
  | _, _, .lam (argument := argument) (result := result) body =>
      argument.total && (result.total && body.admitted)
  | _, _, .app function argument => function.admitted && argument.admitted
  | _, _, .ite condition left right => condition.admitted && (left.admitted && right.admitted)
  | _, _, .binary _ left right => left.admitted && right.admitted
  | _, _, .nullary _ => true
  | _, _, .unary _ child => child.admitted
  | _, _, .reduce _ _ tensor => tensor.admitted
  | _, _, .tabulate body => body.admitted
  | _, _, .tensorIndex tensor index => tensor.admitted && index.admitted
  | _, _, .dotGeneral _ _ _ lhs rhs => lhs.admitted && rhs.admitted
  | _, _, .scatterAdd _ baseTensor indices updates =>
      baseTensor.admitted && (indices.admitted && updates.admitted)
  | _, _, .roll (children := children) (fields := fields) (sort := sort) child =>
      (Type.Ty.data children fields sort).total && child.admitted
  | _, _, .unroll (layer := layer) child _ => layer.total && child.admitted
  | _, _, .fold (result := result) algebra tree _ =>
      result.total && (algebra.admitted && tree.admitted)
  | _, _, .argsNil => true
  | _, _, .argsCons first rest => first.admitted && rest.admitted
  | _, _, .ret value => value.admitted
  | _, _, .prim _ arguments => arguments.admitted
  | _, _, .lift _ => false
  | _, _, .bind source body => source.admitted && body.admitted
  | _, _, .score _ => false
  | _, _, .sumCases scrutinee left right => scrutinee.admitted && (left.admitted && right.admitted)
  | _, _, .superpose _ _ => false
  | _, _, .mem _ _ => false
  | _, _, .memRec _ _ _ _ => false
  | _, _, .vmap values body => values.admitted && body.admitted
  | _, _, .thunk _ => false
  | _, _, .force _ => false
  | _, _, .promote _ => false
  | _, _, .fail => false
  | _, _, .fix _ _ => false
  | _, _, .rankFix _ _ _ _ => false
  | _, _, .foldM _ _ _ => false
  | _, _, .normalizeTotal _ => false
termination_by structural _ _ phrase => phrase

/-- Whether every scalar row in a phrase is exact: whether the phrase's value
over the exact base represents its value over the reals. Code is checked through
its children, so a table built from exact code reads no inexact row. -/
def Phrase.exact : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .atomEq left right => left.exact && right.exact
  | _, _, .indexEq left right => left.exact && right.exact
  | _, _, .indexArith _ left right => left.exact && right.exact
  | _, _, .literal _ _ => true
  | _, _, .pair left right => left.exact && right.exact
  | _, _, .projectFirst child => child.exact
  | _, _, .projectSecond child => child.exact
  | _, _, .inl child => child.exact
  | _, _, .inr child => child.exact
  | _, _, .valueSumCases scrutinee left right => scrutinee.exact && (left.exact && right.exact)
  | _, _, .lam body => body.exact
  | _, _, .app function argument => function.exact && argument.exact
  | _, _, .ite condition left right => condition.exact && (left.exact && right.exact)
  | _, _, .binary op left right => op.exact && (left.exact && right.exact)
  | _, _, .nullary op => op.exact
  | _, _, .unary op child => op.exact && child.exact
  | _, _, .reduce _ _ tensor => tensor.exact
  | _, _, .tabulate body => body.exact
  | _, _, .tensorIndex tensor index => tensor.exact && index.exact
  | _, _, .dotGeneral _ _ _ lhs rhs => lhs.exact && rhs.exact
  | _, _, .scatterAdd _ baseTensor indices updates =>
      baseTensor.exact && (indices.exact && updates.exact)
  | _, _, .roll child => child.exact
  | _, _, .unroll child _ => child.exact
  | _, _, .fold algebra tree _ => algebra.exact && tree.exact
  | _, _, .argsNil => true
  | _, _, .argsCons first rest => first.exact && rest.exact
  | _, _, .ret value => value.exact
  | _, _, .prim _ arguments => arguments.exact
  | _, _, .lift body => body.exact
  | _, _, .bind source body => source.exact && body.exact
  | _, _, .score weight => weight.exact
  | _, _, .sumCases scrutinee left right => scrutinee.exact && (left.exact && right.exact)
  | _, _, .superpose _ body => body.exact
  | _, _, .mem _ body => body.exact
  | _, _, .memRec _ _ rank body => rank.exact && body.exact
  | _, _, .vmap values body => values.exact && body.exact
  | _, _, .thunk body => body.exact
  | _, _, .force child => child.exact
  | _, _, .promote body => body.exact
  | _, _, .fail => true
  | _, _, .fix initial body => initial.exact && body.exact
  | _, _, .rankFix _ rank initial body => rank.exact && (initial.exact && body.exact)
  | _, _, .foldM initial step rows => initial.exact && (step.exact && rows.exact)
  | _, _, .normalizeTotal body => body.exact
termination_by structural _ _ phrase => phrase

/-- Exactness evidence: every scalar row of the phrase is exact. -/
abbrev Exact {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  phrase.exact = true

/-- Evidence that a `λCh` expression sits inside the syntactic base-evaluatable
fragment (excluding suspended thunks and higher-order measure constructs), so
deterministic values can be evaluated directly on raw Lean data.

Concretely, `Pure phrase` states `phrase.admitted = true`. On a `Val`, this
certifies that the expression is free of `thunk` and uses total value types. On
a `Code`, the same syntactic check admits basic forward-sampling constructs
while excluding `score`, `mem`, `fix`, `foldM`, and `normalizeTotal`. `Pure` is
separate from semantic definedness (`Meaning.Safe`). -/
abbrev Pure {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Prop :=
  phrase.admitted = true

/-- Evidence that a probability-graded `λCh` program lies in the basic
syntactic forward-sampling fragment (`code.admitted = true`), used when
evaluating simple generative exhibits directly. -/
abbrev Runnable {context : Ctx} {result : Type.Ty} (code : Code context .prob result) : Prop :=
  code.admitted = true

@[trust_claim] theorem Runnable.ret {context : Ctx} {result : Type.Ty} (value : Val context result)
    (pure : Pure value) : Runnable (Code.ret value) :=
  pure

@[trust_claim] theorem Runnable.uniform (context : Ctx) : Runnable (Uniform (context := context)) :=
  rfl

@[trust_claim] theorem Runnable.bind {context : Ctx} {first result : Type.Ty}
    (source : Code context .prob first) (body : Code (first :: context) .prob result)
    (sourceRuns : Runnable source) (bodyRuns : Runnable body) : Runnable (Code.bind source body) :=
  Bool.and_eq_true_iff.mpr ⟨sourceRuns, bodyRuns⟩

/-- The number of syntax nodes. -/
def Phrase.size : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Nat
  | _, _, .var _ => 1
  | _, _, .unit => 1
  | _, _, .atomEq left right => left.size + right.size + 1
  | _, _, .indexEq left right => left.size + right.size + 1
  | _, _, .indexArith _ left right => left.size + right.size + 1
  | _, _, .literal _ _ => 1
  | _, _, .pair left right => left.size + right.size + 1
  | _, _, .projectFirst child => child.size + 1
  | _, _, .projectSecond child => child.size + 1
  | _, _, .inl child => child.size + 1
  | _, _, .inr child => child.size + 1
  | _, _, .valueSumCases scrutinee left right => scrutinee.size + left.size + right.size + 1
  | _, _, .lam body => body.size + 1
  | _, _, .app function argument => function.size + argument.size + 1
  | _, _, .ite condition left right => condition.size + left.size + right.size + 1
  | _, _, .binary _ left right => left.size + right.size + 1
  | _, _, .nullary _ => 1
  | _, _, .unary _ child => child.size + 1
  | _, _, .reduce _ _ tensor => tensor.size + 1
  | _, _, .tabulate body => body.size + 1
  | _, _, .tensorIndex tensor index => tensor.size + index.size + 1
  | _, _, .dotGeneral _ _ _ lhs rhs => lhs.size + rhs.size + 1
  | _, _, .scatterAdd _ baseTensor indices updates =>
      baseTensor.size + indices.size + updates.size + 1
  | _, _, .roll child => child.size + 1
  | _, _, .unroll child _ => child.size + 1
  | _, _, .fold algebra tree _ => algebra.size + tree.size + 1
  | _, _, .argsNil => 1
  | _, _, .argsCons first rest => first.size + rest.size + 1
  | _, _, .ret value => value.size + 1
  | _, _, .prim _ arguments => arguments.size + 1
  | _, _, .lift body => body.size + 1
  | _, _, .bind source body => source.size + body.size + 1
  | _, _, .score weight => weight.size + 1
  | _, _, .sumCases scrutinee left right => scrutinee.size + left.size + right.size + 1
  | _, _, .superpose _ body => body.size + 1
  | _, _, .mem _ body => body.size + 1
  | _, _, .memRec _ _ rank body => rank.size + body.size + 1
  | _, _, .vmap values body => values.size + body.size + 1
  | _, _, .thunk body => body.size + 1
  | _, _, .force value => value.size + 1
  | _, _, .promote body => body.size + 1
  | _, _, .fail => 1
  | _, _, .fix initial body => initial.size + body.size + 1
  | _, _, .rankFix _ rank initial body => rank.size + initial.size + body.size + 1
  | _, _, .foldM initial step rows => initial.size + step.size + rows.size + 1
  | _, _, .normalizeTotal body => body.size + 1
termination_by structural _ _ phrase => phrase

/-- Judgment-indexed denotations. Values and argument tuples read an
environment. Code carries no evidence-gated denotation here. -/
@[implicit_reducible] def JDen (base : Base) (context : Ctx) : Judgment → Type
  | .val ty => Env base context → ty.denote base
  | .args types => Env base context → Args.Denote base types
  | .code _ _ => PUnit

/-- Precompose a judgment denotation with an environment map. Code is unchanged. -/
def JDen.comap (base : Base) {source target : Ctx}
    (environmentMap : Env base target → Env base source) :
    {judgment : Judgment} → JDen base source judgment → JDen base target judgment
  | .val _, denotation => fun environment => denotation (environmentMap environment)
  | .args _, denotation => fun environment => denotation (environmentMap environment)
  | .code _ _, denotation => denotation

/-- Two judgment denotations agree at their environments. Code agrees
trivially. -/
def JDen.Agree (base : Base) {source target : Ctx} :
    (judgment : Judgment) →
      JDen base source judgment →
      Env base source →
      JDen base target judgment →
      Env base target →
      Prop
  | .val _, left, leftEnvironment, right, rightEnvironment =>
      left leftEnvironment = right rightEnvironment
  | .args _, left, leftEnvironment, right, rightEnvironment =>
      left leftEnvironment = right rightEnvironment
  | .code _ _, _, _, _, _ => True

namespace Pure

theorem left {first second : Bool} (both : (first && second) = true) : first = true :=
  (Bool.and_eq_true_iff.mp both).1

theorem right {first second : Bool} (both : (first && second) = true) : second = true :=
  (Bool.and_eq_true_iff.mp both).2

end Pure

/-- Evaluate a phrase under `Pure` evidence. Values and argument tuples are total
relative to the base interpretation. Thunks are never pure. Exposed and
irreducible: the kernel may compute it, as `decide +kernel` does, while the
elaborator does not unfold it, so importers rewrite it with
`simp only [phrase_eval]`, its arm equations. -/
@[trust_claim, irreducible] def Phrase.eval (base : Base) :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      Pure phrase →
      JDen base context judgment
  | _, _, .var boundVar, _ => fun environment => boundVar.get base environment
  | _, _, .unit, _ => fun _ => ()
  | _, _, .atomEq left right, pure =>
      fun environment =>
        String.decEq (left.eval base (Pure.left pure) environment)
          (right.eval base (Pure.right pure) environment) |>.decide
  | _, _, .indexEq (shape := shape) left right, pure =>
      fun environment =>
        Type.Shape.indexEqual shape (left.eval base (Pure.left pure) environment)
          (right.eval base (Pure.right pure) environment)
  | _, _, .indexArith op left right, pure =>
      fun environment =>
        op.eval (left.eval base (Pure.left pure) environment)
          (right.eval base (Pure.right pure) environment)
  | _, _, .literal form value, _ => fun _ => form.denote base value
  | _, _, .pair left right, pure =>
      fun environment =>
        (left.eval base (Pure.left pure) environment, right.eval base (Pure.right pure) environment)
  | _, _, .projectFirst child, pure =>
      fun environment => (child.eval base (Pure.right (Pure.right pure)) environment).1
  | _, _, .projectSecond child, pure =>
      fun environment => (child.eval base (Pure.right (Pure.right pure)) environment).2
  | _, _, .inl child, pure =>
      fun environment => Sum.inl (child.eval base (Pure.right (Pure.right pure)) environment)
  | _, _, .inr child, pure =>
      fun environment => Sum.inr (child.eval base (Pure.right (Pure.right pure)) environment)
  | _, _, .valueSumCases scrutinee left right, pure =>
      fun environment =>
        match scrutinee.eval base (Pure.left pure) environment with
        | .inl value => left.eval base (Pure.left (Pure.right pure)) (value, environment)
        | .inr value => right.eval base (Pure.right (Pure.right pure)) (value, environment)
  | _, _, .lam (argument := argumentType) body, pure =>
      fun environment argument =>
        body.eval base (Pure.right (Pure.right pure))
          (argumentType.share base argument, environment)
  | _, _, .app function argument, pure =>
      fun environment =>
        function.eval base (Pure.left pure) environment
          (argument.eval base (Pure.right pure) environment)
  | _, _, .ite condition left right, pure =>
      fun environment =>
        match condition.eval base (Pure.left pure) environment with
        | true => left.eval base (Pure.left (Pure.right pure)) environment
        | false => right.eval base (Pure.right (Pure.right pure)) environment
  | _, _, .binary op left right, pure =>
      fun environment =>
        op.eval base (left.eval base (Pure.left pure) environment)
          (right.eval base (Pure.right pure) environment)
  | _, _, .nullary op, _ => fun _ => op.eval base
  | _, _, .unary op child, pure =>
      fun environment => op.eval base (child.eval base pure environment)
  | _, _, .reduce op numeric tensor, pure =>
      fun environment => base.reduce op numeric (tensor.eval base pure environment)
  | _, _, .tabulate body, pure => fun environment index => body.eval base pure (index, environment)
  | _, _, .tensorIndex tensor index, pure =>
      fun environment =>
        tensor.eval base (Pure.left pure) environment
          (index.eval base (Pure.right pure) environment)
  | _, _, .dotGeneral spec numeric valid lhs rhs, pure =>
      fun environment =>
        base.dotGeneral spec numeric valid.down
          (lhs.eval base (Pure.left pure) environment)
          (rhs.eval base (Pure.right pure) environment)
  | _, _, .scatterAdd numeric baseTensor indices updates, pure =>
      fun environment =>
        base.scatterAdd numeric
          (baseTensor.eval base (Pure.left pure) environment)
          (indices.eval base (Pure.left (Pure.right pure)) environment)
          (updates.eval base (Pure.right (Pure.right pure)) environment)
  | _, _, .roll child, pure =>
      fun environment =>
        Probability.Tree.roll
          (Type.Fields.openLayer base _ _ _ (child.eval base (Pure.right pure) environment))
  | _, _, .unroll (fields := fields) child same, pure =>
      fun environment =>
        same.down ▸ Type.Fields.closeLayer base _ fields _
          (Probability.Tree.unroll (child.eval base (Pure.right pure) environment))
  | _, _, .fold (fields := fields) algebra tree same, pure =>
      fun environment =>
        same.down ▸ Probability.Tree.fold (fun sort layer =>
            Type.Fields.algebraAt base _ fields _ (algebra.eval base (Pure.left (Pure.right pure)) environment) sort
              (Type.Fields.closeLayer base _ fields sort layer))
          (tree.eval base (Pure.right (Pure.right pure)) environment)
  | _, _, .argsNil, _ => fun _ => ()
  | _, _, .argsCons first rest, pure =>
      fun environment =>
        (first.eval base (Pure.left pure) environment, rest.eval base (Pure.right pure) environment)
  | _, _, .ret _, _ => ⟨⟩
  | _, _, .prim _ _, _ => ⟨⟩
  | _, _, .lift _, _ => ⟨⟩
  | _, _, .bind _ _, _ => ⟨⟩
  | _, _, .score _, _ => ⟨⟩
  | _, _, .sumCases _ _ _, _ => ⟨⟩
  | _, _, .superpose _ _, _ => ⟨⟩
  | _, _, .mem _ _, _ => ⟨⟩
  | _, _, .memRec _ _ _ _, _ => ⟨⟩
  | _, _, .vmap _ _, _ => ⟨⟩
  | _, _, .thunk _, pure => absurd pure Bool.false_ne_true
  | _, _, .force _, _ => ⟨⟩
  | _, _, .promote _, _ => ⟨⟩
  | _, _, .fail, _ => ⟨⟩
  | _, _, .fix _ _, _ => ⟨⟩
  | _, _, .rankFix _ _ _ _, _ => ⟨⟩
  | _, _, .foldM _ _ _, _ => ⟨⟩
  | _, _, .normalizeTotal _, _ => ⟨⟩
termination_by structural _ _ phrase => phrase

/-- The total erased evaluator. Values and argument tuples evaluate relative to
the base interpretation; a thunk erases to the unit and code to `PUnit`. An
equality of erased evaluations says nothing about meaning except through a
representation theorem. `Phrase.eval`, an irreducible compatibility wrapper, is
this evaluator wherever `Pure` holds (`Phrase.eval_eq_evalV`). -/
@[trust_claim, irreducible] def Phrase.evalV (base : Base) :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      JDen base context judgment
  | _, _, .var boundVar => fun environment => boundVar.get base environment
  | _, _, .unit => fun _ => ()
  | _, _, .atomEq left right =>
      fun environment =>
        String.decEq (left.evalV base environment) (right.evalV base environment) |>.decide
  | _, _, .indexEq (shape := shape) left right =>
      fun environment =>
        Type.Shape.indexEqual shape (left.evalV base environment) (right.evalV base environment)
  | _, _, .indexArith op left right =>
      fun environment => op.eval (left.evalV base environment) (right.evalV base environment)
  | _, _, .literal form value => fun _ => form.denote base value
  | _, _, .pair left right =>
      fun environment => (left.evalV base environment, right.evalV base environment)
  | _, _, .projectFirst child => fun environment => (child.evalV base environment).1
  | _, _, .projectSecond child => fun environment => (child.evalV base environment).2
  | _, _, .inl child => fun environment => Sum.inl (child.evalV base environment)
  | _, _, .inr child => fun environment => Sum.inr (child.evalV base environment)
  | _, _, .valueSumCases scrutinee left right =>
      fun environment =>
        match scrutinee.evalV base environment with
        | .inl value => left.evalV base (value, environment)
        | .inr value => right.evalV base (value, environment)
  | _, _, .lam (argument := argumentType) body =>
      fun environment argument => body.evalV base (argumentType.share base argument, environment)
  | _, _, .app function argument =>
      fun environment => function.evalV base environment (argument.evalV base environment)
  | _, _, .ite condition left right =>
      fun environment =>
        match condition.evalV base environment with
        | true => left.evalV base environment
        | false => right.evalV base environment
  | _, _, .binary op left right =>
      fun environment => op.eval base (left.evalV base environment) (right.evalV base environment)
  | _, _, .nullary op => fun _ => op.eval base
  | _, _, .unary op child => fun environment => op.eval base (child.evalV base environment)
  | _, _, .reduce op numeric tensor =>
      fun environment => base.reduce op numeric (tensor.evalV base environment)
  | _, _, .tabulate body => fun environment index => body.evalV base (index, environment)
  | _, _, .tensorIndex tensor index =>
      fun environment => tensor.evalV base environment (index.evalV base environment)
  | _, _, .dotGeneral spec numeric valid lhs rhs =>
      fun environment =>
        base.dotGeneral spec numeric valid.down
          (lhs.evalV base environment)
          (rhs.evalV base environment)
  | _, _, .scatterAdd numeric baseTensor indices updates =>
      fun environment =>
        base.scatterAdd numeric
          (baseTensor.evalV base environment)
          (indices.evalV base environment)
          (updates.evalV base environment)
  | _, _, .roll child =>
      fun environment =>
        Probability.Tree.roll (Type.Fields.openLayer base _ _ _ (child.evalV base environment))
  | _, _, .unroll (fields := fields) child same =>
      fun environment =>
        same.down ▸ Type.Fields.closeLayer base _ fields _
          (Probability.Tree.unroll (child.evalV base environment))
  | _, _, .fold (fields := fields) algebra tree same =>
      fun environment =>
        same.down ▸ Probability.Tree.fold (fun sort layer =>
            Type.Fields.algebraAt base _ fields _ (algebra.evalV base environment) sort
              (Type.Fields.closeLayer base _ fields sort layer))
          (tree.evalV base environment)
  | _, _, .argsNil => fun _ => ()
  | _, _, .argsCons first rest =>
      fun environment => (first.evalV base environment, rest.evalV base environment)
  | _, _, .ret _ => ⟨⟩
  | _, _, .prim _ _ => ⟨⟩
  | _, _, .lift _ => ⟨⟩
  | _, _, .bind _ _ => ⟨⟩
  | _, _, .score _ => ⟨⟩
  | _, _, .sumCases _ _ _ => ⟨⟩
  | _, _, .superpose _ _ => ⟨⟩
  | _, _, .mem _ _ => ⟨⟩
  | _, _, .memRec _ _ _ _ => ⟨⟩
  | _, _, .vmap _ _ => ⟨⟩
  | _, _, .thunk _ => fun _ => ()
  | _, _, .force _ => ⟨⟩
  | _, _, .promote _ => ⟨⟩
  | _, _, .fail => ⟨⟩
  | _, _, .fix _ _ => ⟨⟩
  | _, _, .rankFix _ _ _ _ => ⟨⟩
  | _, _, .foldM _ _ _ => ⟨⟩
  | _, _, .normalizeTotal _ => ⟨⟩
termination_by structural _ _ phrase => phrase

arm_equations Phrase.admitted Phrase.size
arm_equations (simp := phrase_eval) Phrase.eval

arm_equations (simp := phrase_eval) Phrase.evalV

/-- Evaluation under `Pure` evidence is the evaluation that asks for none. -/
@[trust_claim] theorem Phrase.eval_eq_evalV (base : Base) :
    ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) (pure : Pure phrase),
      phrase.eval base pure = phrase.evalV base := by
  intro context judgment phrase
  induction phrase <;>
    intro pure <;>
    (try (simp only [Pure, Phrase.admitted, Bool.false_eq_true] at pure; done)) <;>
    (simp only [phrase_eval, *] <;> rfl)

/-- A value case reads the arm its scrutinee's value names. -/
@[trust_claim] theorem Val.eval_sumCases (base : Base) {context : Ctx} {left right result : Type.Ty}
    (scrutinee : Val context (.sum left right)) (onLeft : Val (left :: context) result)
    (onRight : Val (right :: context) result) (pure : Pure (Val.sumCases scrutinee onLeft onRight))
    (environment : Env base context) :
    (Val.sumCases scrutinee onLeft onRight).eval base pure environment =
      Sum.elim (fun value => onLeft.eval base (Pure.left (Pure.right pure)) (value, environment))
        (fun value => onRight.eval base (Pure.right (Pure.right pure)) (value, environment))
        (scrutinee.eval base (Pure.left pure) environment) := by
  simp only [phrase_eval]
  cases scrutinee.eval base (Pure.left pure) environment <;> rfl

/-- A value conditional reads the branch its condition's value selects. -/
@[trust_claim] theorem Val.eval_ite (base : Base) {context : Ctx} {result : Type.Ty}
    (condition : Val context .bool) (onTrue onFalse : Val context result)
    (pure : Pure (Val.ite condition onTrue onFalse)) (environment : Env base context) :
    (Val.ite condition onTrue onFalse).eval base pure environment =
      cond (condition.eval base (Pure.left pure) environment)
        (onTrue.eval base (Pure.left (Pure.right pure)) environment)
        (onFalse.eval base (Pure.right (Pure.right pure)) environment) := by
  simp only [phrase_eval]
  cases condition.eval base (Pure.left pure) environment <;> rfl

end RePPL.Ch.Syntax.Core

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
