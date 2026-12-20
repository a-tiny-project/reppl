module
import RePPL.Meta.ArmEquations
import RePPL.Ch.Syntax.Notation
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Interface
public import RePPL.Inference.ADEV.Reverse.Linear.TensorAdjoint
public import RePPL.Ch.Meaning.Space.ValueMeasurable
public import RePPL.Ch.Surface.Derived.ListLaw
public import Probability.Analysis.Real.Calculus
public import Probability.Analysis.Exponential.Derivative
meta import Trust.Claim

@[expose] public section

/-! Linear programs over the fibers of a recorded tape, and their transposes.

A residual runs at a tape: the primal values a forward pass recorded. The tape
is an environment of a Church context, and a linear program maps a fiber over
one primal point to a fiber over another, where each point is a function of the
tape. The coefficients, tags, lane indices and lists the program reads are pure
Church values of the tape (`TapeRead`), so they can be written back as Church
syntax. The points stay semantic functions of the tape: a projection of a pair
point is then the component point by definition, and composition needs no cast.

Every constructor's transpose is a constructor, so `transpose` swaps them:

| constructor | transpose |
| --- | --- |
| `id`, `zero`, `add`, `compose g f` | `id`, `zero`, `add`, `compose fᵀ gᵀ` |
| `scale c` | `scale c` |
| `transport` | `transport` back |
| `leaf` | `leaf` back |
| `pair` | `unpair` |
| `fst`, `snd` | `injectFirst`, `injectSecond` |
| `lane i` | `write i`, a one-lane write |
| `sum` | `broadcast` |
| `map body` | `map bodyᵀ` |
| `case` | `cocase` |
| `select b` | `select b` |
| `foldForward` | `foldReverse` |

`transpose_adjoint` says that a program and its transpose agree under the
pairing at every tape, and `transpose_involution` that transposing twice gives
the program back. Linearity in the fiber follows from adjointness, because the
pairing separates cotangents. It is linearity in the direction, at a fixed
tape. Nothing is linear in the tape or the primal.

A case branches on a tag the tape recorded. Its input is the sum's fiber
together with a side fiber, so a branch reads the selected payload and the
side. `select` branches on a recorded boolean, and each branch may have its own
source and target points, which the same boolean selects.

A fold runs over a list the tape recorded. Its elements are not
differentiated: a list's fiber is `Unit`. The forward fold threads the
accumulator's tangent through each step and hands every step the same captured
tangent. Its transpose runs the steps' transposes from the other end, threads
the accumulator's cotangent back, and adds each step's captured cotangent into
one running total. The accumulator's points change from step to step, so it is
carried between them by `Fiber.transport`, which needs a sum-free accumulator.
A lane sum and a broadcast carry fibers between lanes in the same way. A
summed lane or an accumulator with a sum in it is outside this fragment by
restriction. Tags stay on the primal side, as the case's and the select's tags
do, but that alone does not make an accumulator sum-free.

`transport` is the same carry as a constructor. It needs a sum-free type, so it
never moves a fiber between two tags of a sum, and a select's branches keep
their own points rather than being transported to one. Whether a transport a
residual emits is the one its primitive needs is the emitter's obligation, not
this file's.

`leaf` carries a fiber between two real leaves, the reals whose forward dual
moves (`Domain.dualPrimal` names a domain), whose fibers are each one real. A primitive such as `expPositive` or `logPositive`
changes the leaf its tangent lives at, and `scale` and `transport` keep the
type. Like a transport, a leaf's points are free, and whether a leaf a residual
emits is the one its primitive needs is the emitter's obligation.

`size` counts constructors, and `size_transpose` says the transpose has as many.
It is a statement about syntax, not about time or memory.

`Lin.Reads` is what a later embedding needs, as data: at either end of every
constructor, either the point's type is sum-free, so its fiber does not depend
on it, or a tape read gives the point. A program's code needs the point where
it builds a fiber it does not read, as `zero` and the injections do, and a
transpose builds such fibers at the points of the constructor it came from.
`Lin.Reads.transpose` carries reads to the transpose. No reads are given here
for any program a residual emits. A tape read is pure, so it is measurable on a
first-order tape by `HigherOrder.valueMeasurable`, and no separate measurability
data is kept.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Linear

open Probability.Real.Construction
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Inference.ADEV.Reverse.Interface

/-! ### Tape reads -/

/-- A pure Church value of the tape: a coefficient, a tag, a lane index or a
list. -/
structure TapeRead (context : Ctx) (ty : Ty) where
  value : context ⊢ ty
  pure : Pure value

/-- The read's value at a tape. -/
@[trust_claim] noncomputable def TapeRead.at {context : Ctx} {ty : Ty} (read : TapeRead context ty)
    (tape : Env base context) : ty.denote base :=
  read.value.eval base read.pure tape

/-- Pull a tape read back along a context renaming. -/
def TapeRead.rename {source target : Ctx} {ty : Ty} (read : TapeRead source ty)
    (rename : Renaming source target) : TapeRead target ty where
  value := read.value.rename rename
  pure := (Phrase.admitted_rename read.value rename).trans read.pure

/-- Evaluating a renamed tape read pulls the tape back along the renaming. -/
@[trust_claim] theorem TapeRead.rename_at {source target : Ctx} {ty : Ty}
    (read : TapeRead source ty) (rename : Renaming source target)
    (tape : Env base target) :
    (read.rename rename).at tape = read.at (Renaming.eval base rename tape) := by
  rw [TapeRead.at, TapeRead.at, TapeRead.rename, Phrase.eval_rename]
  rfl

/-! ### Real leaves -/

/-- The types whose fiber at every value is one real: the reals whose forward
dual moves. -/
inductive RealLeaf : Ty → Type where
  | real {domain : Domain} (lane : domain.dualPrimal.isSome = true := by decide) :
      RealLeaf (.real domain)

/-- Every numeric real domain has a moving dual lane. -/
def RealLeaf.numericRow {domain : Domain} (row : domain.numericRow = true) :
    RealLeaf (.real domain) :=
  .real (by cases domain <;> simp_all [Domain.numericRow, Domain.dualPrimal])

/-- A moving lane read as its real. -/
@[trust_claim] def Lane.toReal : {lane : Option Domain} → lane.isSome = true → Lane lane → base.real
  | some _, _, fiber => fiber.val
  | none, lane, _ => nomatch lane

/-- A real read as a moving lane. -/
@[trust_claim] noncomputable def Lane.ofReal :
    {lane : Option Domain} → lane.isSome = true → base.real → Lane lane
  | some _, _, entry => Carrier.Stock.Real.realLift entry
  | none, lane, _ => nomatch lane

/-- Reading back a real put into a moving lane returns the real. -/
theorem Lane.toReal_ofReal :
    {lane : Option Domain} → (h : lane.isSome = true) → (x : base.real) →
    Lane.toReal h (Lane.ofReal h x) = x
  | some _, _, _ => rfl
  | none, h, _ => nomatch h

/-- A real leaf's fiber read as its real. -/
@[trust_claim] def Fiber.toReal :
    {ty : Ty} → RealLeaf ty → {value : ty.denote base} → Fiber ty value → base.real
  | _, .real lane, _, fiber => Lane.toReal lane fiber

/-- A real read as a real leaf's fiber. -/
@[trust_claim] noncomputable def Fiber.ofReal :
    {ty : Ty} → RealLeaf ty → {value : ty.denote base} → base.real → Fiber ty value
  | _, .real lane, _, entry => Lane.ofReal lane entry

/-- Reading back a real put into a real leaf returns the real. -/
theorem Fiber.toReal_ofReal {ty : Ty} (leaf : RealLeaf ty) {value : ty.denote base} (x : base.real) :
    Fiber.toReal leaf (Fiber.ofReal (value := value) leaf x) = x := by
  cases leaf with
  | real lane => exact Lane.toReal_ofReal lane x

/-- Pairing two fibers of a real leaf multiplies their real coordinates. -/
theorem pairing_realLeaf {ty : Ty} (leaf : RealLeaf ty) {value : ty.denote base}
    (left right : Fiber ty value) :
    pairing left right = Dedekind.mul (Fiber.toReal leaf left) (Fiber.toReal leaf right) := by
  cases leaf with
  | @real domain lane =>
      cases domain <;> first | exact rfl | exact nomatch lane

/-! ### Linear programs -/

/-- A linear map from the fiber over `sourcePoint tape` to the fiber over
`targetPoint tape`, at every tape. -/
inductive Lin : (context : Ctx) → (source : Ty) → (Env base context → source.denote base) →
    (target : Ty) → (Env base context → target.denote base) → Type where
  | id {context : Ctx} {ty : Ty} {point : Env base context → ty.denote base} :
      Lin context ty point ty point
  | zero {context : Ctx} {source target : Ty} {sourcePoint : Env base context → source.denote base}
      {targetPoint : Env base context → target.denote base} :
      Lin context source sourcePoint target targetPoint
  | add {context : Ctx} {source target : Ty} {sourcePoint : Env base context → source.denote base}
      {targetPoint : Env base context → target.denote base} :
      Lin context source sourcePoint target targetPoint →
      Lin context source sourcePoint target targetPoint →
      Lin context source sourcePoint target targetPoint
  | compose {context : Ctx} {source middle target : Ty}
      {sourcePoint : Env base context → source.denote base}
      {middlePoint : Env base context → middle.denote base}
      {targetPoint : Env base context → target.denote base} :
      Lin context middle middlePoint target targetPoint →
      Lin context source sourcePoint middle middlePoint →
      Lin context source sourcePoint target targetPoint
  /-- Carry a fiber between two points of a sum-free type, where the fiber
  does not depend on the point. -/
  | transport {context : Ctx} {ty : Ty} {sourcePoint targetPoint : Env base context → ty.denote base}
      (free : SumFree ty) : Lin context ty sourcePoint ty targetPoint
  /-- Carry a fiber between two real leaves, each one real. -/
  | leaf {context : Ctx} {source target : Ty} {sourcePoint : Env base context → source.denote base}
      {targetPoint : Env base context → target.denote base}
      (sourceLeaf : RealLeaf source) (targetLeaf : RealLeaf target) :
      Lin context source sourcePoint target targetPoint
  /-- Multiply by a coefficient the tape recorded. -/
  | scale {context : Ctx} {ty : Ty} {point : Env base context → ty.denote base}
      (coefficient : TapeRead context (.real .all)) : Lin context ty point ty point
  | pair {context : Ctx} {source left right : Ty}
      {sourcePoint : Env base context → source.denote base}
      {leftPoint : Env base context → left.denote base}
      {rightPoint : Env base context → right.denote base} :
      Lin context source sourcePoint left leftPoint →
      Lin context source sourcePoint right rightPoint →
      Lin context source sourcePoint (.product left right)
        (fun tape => (leftPoint tape, rightPoint tape))
  /-- Map each component and add the results. -/
  | unpair {context : Ctx} {left right target : Ty}
      {leftPoint : Env base context → left.denote base}
      {rightPoint : Env base context → right.denote base}
      {targetPoint : Env base context → target.denote base} :
      Lin context left leftPoint target targetPoint →
      Lin context right rightPoint target targetPoint →
      Lin context (.product left right) (fun tape => (leftPoint tape, rightPoint tape))
        target targetPoint
  | fst {context : Ctx} {left right : Ty}
      {point : Env base context → (Ty.product left right).denote base} :
      Lin context (.product left right) point left (fun tape => (point tape).1)
  /-- Put a fiber in the first component and zero in the second. -/
  | injectFirst {context : Ctx} {left right : Ty}
      {point : Env base context → (Ty.product left right).denote base} :
      Lin context left (fun tape => (point tape).1) (.product left right) point
  | snd {context : Ctx} {left right : Ty}
      {point : Env base context → (Ty.product left right).denote base} :
      Lin context (.product left right) point right (fun tape => (point tape).2)
  | injectSecond {context : Ctx} {left right : Ty}
      {point : Env base context → (Ty.product left right).denote base} :
      Lin context right (fun tape => (point tape).2) (.product left right) point
  /-- Read the lane of a tensor at an index the tape recorded. -/
  | lane {context : Ctx} {shape : Shape} {element : Ty}
      {point : Env base context → (Ty.tensor shape element).denote base}
      (index : TapeRead context (.index shape)) :
      Lin context (.tensor shape element) point element (fun tape => point tape (index.at tape))
  /-- Write a fiber at one lane and zero at the others. -/
  | write {context : Ctx} {shape : Shape} {element : Ty}
      {point : Env base context → (Ty.tensor shape element).denote base}
      (index : TapeRead context (.index shape)) :
      Lin context element (fun tape => point tape (index.at tape)) (.tensor shape element) point
  /-- Add every lane of a tensor into one fiber. -/
  | sum {context : Ctx} {shape : Shape} {element : Ty}
      {point : Env base context → (Ty.tensor shape element).denote base}
      {total : Env base context → element.denote base} (free : SumFree element) :
      Lin context (.tensor shape element) point element total
  /-- Copy one fiber into every lane. -/
  | broadcast {context : Ctx} {shape : Shape} {element : Ty}
      {point : Env base context → (Ty.tensor shape element).denote base}
      {total : Env base context → element.denote base} (free : SumFree element) :
      Lin context element total (.tensor shape element) point
  /-- Apply one program lane by lane. The body reads the lane's index. -/
  | map {context : Ctx} {shape : Shape} {source target : Ty}
      {sourcePoint : Env base context → (Ty.tensor shape source).denote base}
      {targetPoint : Env base context → (Ty.tensor shape target).denote base}
      (body : Lin (.index shape :: context) source (fun env => sourcePoint env.2 env.1)
        target (fun env => targetPoint env.2 env.1)) :
      Lin context (.tensor shape source) sourcePoint (.tensor shape target) targetPoint
  /-- Branch on a recorded tag. A branch reads the selected payload's fiber and
  the side fiber. -/
  | case {context : Ctx} {left right side target : Ty} (tag : TapeRead context (.sum left right))
      {sidePoint : Env base context → side.denote base}
      {targetPoint : Env base context → target.denote base}
      (onLeft : Lin (left :: context) (.product left side) (fun env => (env.1, sidePoint env.2))
        target (fun env => targetPoint env.2))
      (onRight : Lin (right :: context) (.product right side) (fun env => (env.1, sidePoint env.2))
        target (fun env => targetPoint env.2)) :
      Lin context (.product (.sum left right) side) (fun tape => (tag.at tape, sidePoint tape))
        target targetPoint
  /-- The transpose of a case: the selected branch writes the payload's and the
  side's fibers. -/
  | cocase {context : Ctx} {left right side target : Ty} (tag : TapeRead context (.sum left right))
      {sidePoint : Env base context → side.denote base}
      {targetPoint : Env base context → target.denote base}
      (onLeft : Lin (left :: context) target (fun env => targetPoint env.2)
        (.product left side) (fun env => (env.1, sidePoint env.2)))
      (onRight : Lin (right :: context) target (fun env => targetPoint env.2)
        (.product right side) (fun env => (env.1, sidePoint env.2))) :
      Lin context target targetPoint
        (.product (.sum left right) side) (fun tape => (tag.at tape, sidePoint tape))
  /-- Branch on a recorded boolean. The boolean selects each branch's points as
  well as its program. -/
  | select {context : Ctx} {source target : Ty} (condition : TapeRead context .bool)
      {sourceTrue sourceFalse : Env base context → source.denote base}
      {targetTrue targetFalse : Env base context → target.denote base}
      (onTrue : Lin context source sourceTrue target targetTrue)
      (onFalse : Lin context source sourceFalse target targetFalse) :
      Lin context source (fun tape => cond (condition.at tape) (sourceTrue tape) (sourceFalse tape))
        target (fun tape => cond (condition.at tape) (targetTrue tape) (targetFalse tape))
  /-- Thread an accumulator's tangent through a step per element of a recorded
  list, from the last element to the first as a right fold does, with one
  captured tangent read by every step. -/
  | foldForward {context : Ctx} {element accumulator captured : Ty} (free : SumFree accumulator)
      (list : TapeRead context (.list element))
      {initial final : Env base context → accumulator.denote base}
      {capturedPoint : Env base context → captured.denote base}
      {before after : Env base (element :: context) → accumulator.denote base}
      (step : Lin (element :: context) (.product accumulator captured)
        (fun env => (before env, capturedPoint env.2)) accumulator after) :
      Lin context (.product accumulator captured) (fun tape => (initial tape, capturedPoint tape))
        accumulator final
  /-- The transpose of a forward fold: the steps' transposes from the first
  element to the last, with the captured cotangents added up. -/
  | foldReverse {context : Ctx} {element accumulator captured : Ty} (free : SumFree accumulator)
      (list : TapeRead context (.list element))
      {initial final : Env base context → accumulator.denote base}
      {capturedPoint : Env base context → captured.denote base}
      {before after : Env base (element :: context) → accumulator.denote base}
      (step : Lin (element :: context) accumulator after (.product accumulator captured)
        (fun env => (before env, capturedPoint env.2))) :
      Lin context accumulator final (.product accumulator captured)
        (fun tape => (initial tape, capturedPoint tape))
  /-- Extend the tape context with one locally computed pure value, used for
  unpacking recorded tapes without projection chains and for local recomputation
  inside `recompute` checkpointing boundaries. -/
  | withLocal {context : Ctx} {bound source target : Ty}
      (localVal : TapeRead context bound)
      {sourcePoint : Env base (bound :: context) → source.denote base}
      {targetPoint : Env base (bound :: context) → target.denote base}
      (body : Lin (bound :: context) source sourcePoint target targetPoint) :
      Lin context source (fun tape => sourcePoint (localVal.at tape, tape))
        target (fun tape => targetPoint (localVal.at tape, tape))
  /-- Reindex a program's tape context along a renaming, emitting zero syntax. -/
  | rebind {sourceCtx targetCtx : Ctx} (rename : Renaming sourceCtx targetCtx)
      {source target : Ty}
      {sourcePoint : Env base sourceCtx → source.denote base}
      {targetPoint : Env base sourceCtx → target.denote base}
      (body : Lin sourceCtx source sourcePoint target targetPoint) :
      Lin targetCtx source (fun tape => sourcePoint (Renaming.eval base rename tape))
        target (fun tape => targetPoint (Renaming.eval base rename tape))
  /-- Left-operand linear map of `dotGeneral`, reading primal `rhs` from the tape. -/
  | dotGeneralLeft {context : Ctx} {lhsShape rhsShape outShape : Shape}
      (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
      {domain : Domain} (row : domain.numericRow = true)
      (rhs : TapeRead context (.tensor rhsShape (.real domain)))
      {sourcePoint : Env base context → (Ty.tensor lhsShape (.real domain)).denote base}
      {targetPoint : Env base context → (Ty.tensor outShape (.real domain)).denote base} :
      Lin context (.tensor lhsShape (.real domain)) sourcePoint
        (.tensor outShape (.real domain)) targetPoint
  /-- Transpose of `dotGeneralLeft`, contracting the output cotangent with taped `rhs`. -/
  | dotGeneralLeftT {context : Ctx} {lhsShape rhsShape outShape : Shape}
      (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
      {domain : Domain} (row : domain.numericRow = true)
      (rhs : TapeRead context (.tensor rhsShape (.real domain)))
      {sourcePoint : Env base context → (Ty.tensor lhsShape (.real domain)).denote base}
      {targetPoint : Env base context → (Ty.tensor outShape (.real domain)).denote base} :
      Lin context (.tensor outShape (.real domain)) targetPoint
        (.tensor lhsShape (.real domain)) sourcePoint
  /-- Right-operand linear map of `dotGeneral`, reading primal `lhs` from the tape. -/
  | dotGeneralRight {context : Ctx} {lhsShape rhsShape outShape : Shape}
      (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
      {domain : Domain} (row : domain.numericRow = true)
      (lhs : TapeRead context (.tensor lhsShape (.real domain)))
      {sourcePoint : Env base context → (Ty.tensor rhsShape (.real domain)).denote base}
      {targetPoint : Env base context → (Ty.tensor outShape (.real domain)).denote base} :
      Lin context (.tensor rhsShape (.real domain)) sourcePoint
        (.tensor outShape (.real domain)) targetPoint
  /-- Transpose of `dotGeneralRight`, contracting taped `lhs` with the output cotangent. -/
  | dotGeneralRightT {context : Ctx} {lhsShape rhsShape outShape : Shape}
      (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
      {domain : Domain} (row : domain.numericRow = true)
      (lhs : TapeRead context (.tensor lhsShape (.real domain)))
      {sourcePoint : Env base context → (Ty.tensor rhsShape (.real domain)).denote base}
      {targetPoint : Env base context → (Ty.tensor outShape (.real domain)).denote base} :
      Lin context (.tensor outShape (.real domain)) targetPoint
        (.tensor rhsShape (.real domain)) sourcePoint
  /-- Sparse additive update scatter into a zero tensor at taped `indices`. -/
  | scatterAddUpdates {context : Ctx} {targetShape updateShape : Shape}
      {domain : Domain} (row : domain.numericRow = true)
      (indices : TapeRead context (.tensor updateShape (.index targetShape)))
      {sourcePoint : Env base context → (Ty.tensor updateShape (.real domain)).denote base}
      {targetPoint : Env base context → (Ty.tensor targetShape (.real domain)).denote base} :
      Lin context (.tensor updateShape (.real domain)) sourcePoint
        (.tensor targetShape (.real domain)) targetPoint
  /-- Bulk gather along taped `indices` (the transpose of `scatterAddUpdates`). -/
  | gather {context : Ctx} {targetShape updateShape : Shape}
      {domain : Domain} (row : domain.numericRow = true)
      (indices : TapeRead context (.tensor updateShape (.index targetShape)))
      {sourcePoint : Env base context → (Ty.tensor updateShape (.real domain)).denote base}
      {targetPoint : Env base context → (Ty.tensor targetShape (.real domain)).denote base} :
      Lin context (.tensor targetShape (.real domain)) targetPoint
        (.tensor updateShape (.real domain)) sourcePoint

/-! ### Denotation -/

/-- The sum of a tensor's lanes, each carried to one value. -/
@[trust_claim] noncomputable def laneSum {shape : Shape} {element : Ty} (free : SumFree element)
    {point : (Ty.tensor shape element).denote base} (total : element.denote base)
    (input : Fiber (.tensor shape element) point) : Fiber element total :=
  (Shape.enumerate shape).foldr
    (fun lane sum => Fiber.add (Fiber.transport free total (input lane)) sum)
    (Fiber.zero element total)

/-- A case's map at one tag. -/
@[trust_claim] noncomputable def caseApply {left right side target : Ty}
    {sidePoint : side.denote base} {targetPoint : target.denote base}
    (onLeft : (value : left.denote base) →
      Fiber (.product left side) (value, sidePoint) →
      Fiber target targetPoint)
    (onRight : (value : right.denote base) →
      Fiber (.product right side) (value, sidePoint) →
      Fiber target targetPoint) :
    (tag : (Ty.sum left right).denote base) →
      Fiber (.product (.sum left right) side) (tag, sidePoint) →
      Fiber target targetPoint
  | Sum.inl value, input => onLeft value input
  | Sum.inr value, input => onRight value input

/-- A cocase's map at one tag. -/
@[trust_claim] noncomputable def cocaseApply {left right side target : Ty}
    {sidePoint : side.denote base} {targetPoint : target.denote base}
    (onLeft : (value : left.denote base) →
      Fiber target targetPoint →
      Fiber (.product left side) (value, sidePoint))
    (onRight : (value : right.denote base) →
      Fiber target targetPoint →
      Fiber (.product right side) (value, sidePoint)) :
    (tag : (Ty.sum left right).denote base) →
      Fiber target targetPoint →
      Fiber (.product (.sum left right) side) (tag, sidePoint)
  | Sum.inl value, input => onLeft value input
  | Sum.inr value, input => onRight value input

/-- A select's map at one boolean. -/
@[trust_claim] noncomputable def selectApply {source target : Ty}
    {sourceTrue sourceFalse : source.denote base} {targetTrue targetFalse : target.denote base}
    (onTrue : Fiber source sourceTrue → Fiber target targetTrue)
    (onFalse : Fiber source sourceFalse → Fiber target targetFalse) :
    (condition : Bool) →
      Fiber source (cond condition sourceTrue sourceFalse) →
      Fiber target (cond condition targetTrue targetFalse)
  | true, input => onTrue input
  | false, input => onFalse input

/-- The forward fold over the list's elements. -/
@[trust_claim] noncomputable def foldForwardApply {element accumulator captured : Ty}
    (free : SumFree accumulator) {initial final : accumulator.denote base}
    {capturedPoint : captured.denote base}
    {before after : element.denote base → accumulator.denote base}
    (step : (entry : element.denote base) →
      Fiber (.product accumulator captured) (before entry, capturedPoint) →
      Fiber accumulator (after entry)) :
    List (element.denote base) →
      Fiber accumulator initial →
      Fiber captured capturedPoint →
      Fiber accumulator final
  | [], start, _ => Fiber.transport free final start
  | entry :: rest, start, side =>
      Fiber.transport free final
        (step entry
          (Fiber.transport free (before entry)
              (foldForwardApply (final := final) free step rest start side),
            side))

/-- The reverse fold over the list's elements. -/
@[trust_claim] noncomputable def foldReverseApply {element accumulator captured : Ty}
    (free : SumFree accumulator) {initial final : accumulator.denote base}
    {capturedPoint : captured.denote base}
    {before after : element.denote base → accumulator.denote base}
    (step : (entry : element.denote base) →
      Fiber accumulator (after entry) →
      Fiber (.product accumulator captured) (before entry, capturedPoint)) :
    List (element.denote base) →
      Fiber accumulator final →
      Fiber (.product accumulator captured) (initial, capturedPoint)
  | [], cotangent => (Fiber.transport free initial cotangent, Fiber.zero captured capturedPoint)
  | entry :: rest, cotangent =>
      let here := step entry (Fiber.transport free (after entry) cotangent)
      let earlier := foldReverseApply free step rest (Fiber.transport free final here.1)
      (earlier.1, Fiber.add earlier.2 here.2)

/-- The linear map a program denotes at a tape. -/
@[trust_claim] noncomputable def Lin.denote :
    {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      Lin context source sourcePoint target targetPoint →
      (tape : Env base context) →
      Fiber source (sourcePoint tape) →
      Fiber target (targetPoint tape)
  | _, _, _, _, _, .id, _, input => input
  | _, _, _, target, targetPoint, .zero, tape, _ => Fiber.zero target (targetPoint tape)
  | _, _, _, _, _, .add left right, tape, input =>
      Fiber.add (left.denote tape input) (right.denote tape input)
  | _, _, _, _, _, .compose outer inner, tape, input => outer.denote tape (inner.denote tape input)
  | _, _, _, _, targetPoint, .transport free, tape, input =>
      Fiber.transport free (targetPoint tape) input
  | _, _, _, _, _, .leaf sourceLeaf targetLeaf, _, input =>
      Fiber.ofReal targetLeaf (Fiber.toReal sourceLeaf input)
  | _, _, _, _, _, .scale coefficient, tape, input => Fiber.scale (coefficient.at tape).val input
  | _, _, _, _, _, .pair left right, tape, input =>
      (left.denote tape input, right.denote tape input)
  | _, _, _, _, _, .unpair left right, tape, input =>
      Fiber.add (left.denote tape input.1) (right.denote tape input.2)
  | _, _, _, _, _, .fst, _, input => input.1
  | _, _, _, _, _, @Lin.injectFirst _ _ right point, tape, input =>
      (input, Fiber.zero right (point tape).2)
  | _, _, _, _, _, .snd, _, input => input.2
  | _, _, _, _, _, @Lin.injectSecond _ left _ point, tape, input =>
      (Fiber.zero left (point tape).1, input)
  | _, _, _, _, _, .lane index, tape, input => input (index.at tape)
  | _, _, _, _, _, .write index, tape, input => Fiber.single (index.at tape) input
  | _, _, _, _, total, .sum free, tape, input => laneSum free (total tape) input
  | _, _, _, _, _, .broadcast free, _, input => fun _ => Fiber.transport free _ input
  | _, _, _, _, _, .map body, tape, input => fun lane => body.denote (lane, tape) (input lane)
  | _, _, _, _, _, .case tag onLeft onRight, tape, input =>
      caseApply (fun value => onLeft.denote (value, tape))
        (fun value => onRight.denote (value, tape)) (tag.at tape) input
  | _, _, _, _, _, .cocase tag onLeft onRight, tape, input =>
      cocaseApply (fun value => onLeft.denote (value, tape))
        (fun value => onRight.denote (value, tape)) (tag.at tape) input
  | _, _, _, _, _, .select condition onTrue onFalse, tape, input =>
      selectApply (onTrue.denote tape) (onFalse.denote tape) (condition.at tape) input
  | _, _, _, _, _, .foldForward free list step, tape, input =>
      foldForwardApply free (fun entry => step.denote (entry, tape))
        (Surface.Derived.ListLaw.denoteDecode base _ (list.at tape)) input.1 input.2
  | _, _, _, _, _, .foldReverse free list step, tape, input =>
      foldReverseApply free (fun entry => step.denote (entry, tape))
        (Surface.Derived.ListLaw.denoteDecode base _ (list.at tape)) input
  | _, _, _, _, _, .withLocal localVal body, tape, input =>
      body.denote (localVal.at tape, tape) input
  | _, _, _, _, _, .rebind rename body, tape, input =>
      body.denote (Renaming.eval base rename tape) input
  | _, _, _, _, _, .dotGeneralLeft spec valid row rhs, tape, input =>
      fun outIdx =>
        Fiber.ofReal (RealLeaf.numericRow row)
          (Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
            Dedekind.mul
              (Fiber.toReal (RealLeaf.numericRow row) (input (spec.lhsIndex valid outIdx kIdx)))
              ((rhs.at tape) (spec.rhsIndex valid outIdx kIdx)).val)
  | _, _, _, _, _, .dotGeneralLeftT spec valid row rhs, tape, input =>
      fun lhsIdx =>
        Fiber.ofReal (RealLeaf.numericRow row)
          (Shape.fold Dedekind.add Dedekind.zero fun rFreeIdx =>
            let bk := TensorAdjoint.bwdL spec valid lhsIdx rFreeIdx
            Dedekind.mul
              (Fiber.toReal (RealLeaf.numericRow row) (input bk.1))
              ((rhs.at tape) (spec.rhsIndex valid bk.1 bk.2)).val)
  | _, _, _, _, _, .dotGeneralRight spec valid row lhs, tape, input =>
      fun outIdx =>
        Fiber.ofReal (RealLeaf.numericRow row)
          (Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
            Dedekind.mul
              ((lhs.at tape) (spec.lhsIndex valid outIdx kIdx)).val
              (Fiber.toReal (RealLeaf.numericRow row) (input (spec.rhsIndex valid outIdx kIdx))))
  | _, _, _, _, _, .dotGeneralRightT spec valid row lhs, tape, input =>
      fun rhsIdx =>
        Fiber.ofReal (RealLeaf.numericRow row)
          (Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
            let bk := TensorAdjoint.bwdR spec valid rhsIdx lFreeIdx
            Dedekind.mul
              ((lhs.at tape) (spec.lhsIndex valid bk.1 bk.2)).val
              (Fiber.toReal (RealLeaf.numericRow row) (input bk.1)))
  | _, _, _, _, _, @Lin.scatterAddUpdates _ targetShape updateShape _ row indices _ _, tape, input =>
      fun position =>
        Fiber.ofReal (RealLeaf.numericRow row)
          (Shape.fold Dedekind.add Dedekind.zero fun u =>
            if Shape.indexEqual targetShape ((indices.at tape) u) position then
              Fiber.toReal (RealLeaf.numericRow row) (input u)
            else
              Dedekind.zero)
  | _, _, _, _, _, @Lin.gather _ targetShape updateShape _ row indices _ _, tape, input =>
      fun u =>
        Fiber.ofReal (RealLeaf.numericRow row)
          (Fiber.toReal (RealLeaf.numericRow row) (input ((indices.at tape) u)))

/-! ### Transpose and size -/

/-- The transpose: each constructor becomes its dual, and composition reverses. -/
@[trust_claim] def Lin.transpose :
    {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      Lin context source sourcePoint target targetPoint →
      Lin context target targetPoint source sourcePoint
  | _, _, _, _, _, .id => .id
  | _, _, _, _, _, .zero => .zero
  | _, _, _, _, _, .add left right => .add left.transpose right.transpose
  | _, _, _, _, _, .compose outer inner => .compose inner.transpose outer.transpose
  | _, _, _, _, _, .transport free => .transport free
  | _, _, _, _, _, .leaf sourceLeaf targetLeaf => .leaf targetLeaf sourceLeaf
  | _, _, _, _, _, .scale coefficient => .scale coefficient
  | _, _, _, _, _, .pair left right => .unpair left.transpose right.transpose
  | _, _, _, _, _, .unpair left right => .pair left.transpose right.transpose
  | _, _, _, _, _, .fst => .injectFirst
  | _, _, _, _, _, .injectFirst => .fst
  | _, _, _, _, _, .snd => .injectSecond
  | _, _, _, _, _, .injectSecond => .snd
  | _, _, _, _, _, @Lin.lane _ shape _ _ index => .write index
  | _, _, _, _, _, @Lin.write _ shape _ _ index => .lane index
  | _, _, _, _, _, @Lin.sum _ shape element _ _ free => .broadcast free
  | _, _, _, _, _, @Lin.broadcast _ shape element _ _ free => .sum free
  | _, _, _, _, _, @Lin.map _ shape source target _ _ body => .map body.transpose
  | _, _, _, _, _, .case tag onLeft onRight => .cocase tag onLeft.transpose onRight.transpose
  | _, _, _, _, _, .cocase tag onLeft onRight => .case tag onLeft.transpose onRight.transpose
  | _, _, _, _, _, .select condition onTrue onFalse =>
      .select condition onTrue.transpose onFalse.transpose
  | _, _, _, _, _, .foldForward free list step => .foldReverse free list step.transpose
  | _, _, _, _, _, .foldReverse free list step => .foldForward free list step.transpose
  | _, _, _, _, _, .withLocal localVal body => .withLocal localVal body.transpose
  | _, _, _, _, _, .rebind rename body => .rebind rename body.transpose
  | _, _, _, _, _, .dotGeneralLeft spec valid row rhs => .dotGeneralLeftT spec valid row rhs
  | _, _, _, _, _, .dotGeneralLeftT spec valid row rhs => .dotGeneralLeft spec valid row rhs
  | _, _, _, _, _, .dotGeneralRight spec valid row lhs => .dotGeneralRightT spec valid row lhs
  | _, _, _, _, _, .dotGeneralRightT spec valid row lhs => .dotGeneralRight spec valid row lhs
  | _, _, _, _, _, @Lin.scatterAddUpdates _ _ _ _ row indices _ _ => .gather row indices
  | _, _, _, _, _, @Lin.gather _ _ _ _ row indices _ _ => .scatterAddUpdates row indices

arm_equations Lin.denote Lin.transpose

/-- The number of constructors. -/
@[trust_claim] def Lin.size :
    {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      Lin context source sourcePoint target targetPoint →
      Nat
  | _, _, _, _, _, .add left right => left.size + right.size + 1
  | _, _, _, _, _, .compose outer inner => outer.size + inner.size + 1
  | _, _, _, _, _, .pair left right => left.size + right.size + 1
  | _, _, _, _, _, .unpair left right => left.size + right.size + 1
  | _, _, _, _, _, .map body => body.size + 1
  | _, _, _, _, _, .case _ onLeft onRight => onLeft.size + onRight.size + 1
  | _, _, _, _, _, .cocase _ onLeft onRight => onLeft.size + onRight.size + 1
  | _, _, _, _, _, .select _ onTrue onFalse => onTrue.size + onFalse.size + 1
  | _, _, _, _, _, .foldForward _ _ step => step.size + 1
  | _, _, _, _, _, .foldReverse _ _ step => step.size + 1
  | _, _, _, _, _, .withLocal _ body => body.size + 1
  | _, _, _, _, _, .rebind _ body => body.size + 1
  | _, _, _, _, _, .id | _, _, _, _, _, .zero | _, _, _, _, _, .transport _
  | _, _, _, _, _, .leaf _ _ | _, _, _, _, _, .scale _ | _, _, _, _, _, .fst
  | _, _, _, _, _, .injectFirst | _, _, _, _, _, .snd | _, _, _, _, _, .injectSecond
  | _, _, _, _, _, .lane _ | _, _, _, _, _, .write _ | _, _, _, _, _, .sum _
  | _, _, _, _, _, .broadcast _
  | _, _, _, _, _, .dotGeneralLeft _ _ _ _ | _, _, _, _, _, .dotGeneralLeftT _ _ _ _
  | _, _, _, _, _, .dotGeneralRight _ _ _ _ | _, _, _, _, _, .dotGeneralRightT _ _ _ _
  | _, _, _, _, _, .scatterAddUpdates _ _ | _, _, _, _, _, .gather _ _ => 1

/-- Transposing twice gives the program back. -/
@[trust_claim] theorem Lin.transpose_involution :
    {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      (program : Lin context source sourcePoint target targetPoint) →
      program.transpose.transpose = program
  | _, _, _, _, _, .add left right => by
      show Lin.add left.transpose.transpose right.transpose.transpose = _
      rw [left.transpose_involution, right.transpose_involution]
  | _, _, _, _, _, .compose outer inner => by
      show Lin.compose outer.transpose.transpose inner.transpose.transpose = _
      rw [outer.transpose_involution, inner.transpose_involution]
  | _, _, _, _, _, .pair left right => by
      show Lin.pair left.transpose.transpose right.transpose.transpose = _
      rw [left.transpose_involution, right.transpose_involution]
  | _, _, _, _, _, .unpair left right => by
      show Lin.unpair left.transpose.transpose right.transpose.transpose = _
      rw [left.transpose_involution, right.transpose_involution]
  | _, _, _, _, _, .map body => by
      show Lin.map body.transpose.transpose = _
      rw [body.transpose_involution]
  | _, _, _, _, _, .case tag onLeft onRight => by
      show Lin.case tag onLeft.transpose.transpose onRight.transpose.transpose = _
      rw [onLeft.transpose_involution, onRight.transpose_involution]
  | _, _, _, _, _, .cocase tag onLeft onRight => by
      show Lin.cocase tag onLeft.transpose.transpose onRight.transpose.transpose = _
      rw [onLeft.transpose_involution, onRight.transpose_involution]
  | _, _, _, _, _, .select condition onTrue onFalse => by
      show Lin.select condition onTrue.transpose.transpose onFalse.transpose.transpose = _
      rw [onTrue.transpose_involution, onFalse.transpose_involution]
  | _, _, _, _, _, .foldForward free list step => by
      show Lin.foldForward free list step.transpose.transpose = _
      rw [step.transpose_involution]
  | _, _, _, _, _, .foldReverse free list step => by
      show Lin.foldReverse free list step.transpose.transpose = _
      rw [step.transpose_involution]
  | _, _, _, _, _, .withLocal localVal body => by
      show Lin.withLocal localVal body.transpose.transpose = _
      rw [body.transpose_involution]
  | _, _, _, _, _, .rebind rename body => by
      show Lin.rebind rename body.transpose.transpose = _
      rw [body.transpose_involution]
  | _, _, _, _, _, .id | _, _, _, _, _, .zero | _, _, _, _, _, .transport _
  | _, _, _, _, _, .leaf _ _ | _, _, _, _, _, .scale _ | _, _, _, _, _, .fst
  | _, _, _, _, _, .injectFirst | _, _, _, _, _, .snd | _, _, _, _, _, .injectSecond
  | _, _, _, _, _, .lane _ | _, _, _, _, _, .write _ | _, _, _, _, _, .sum _
  | _, _, _, _, _, .broadcast _
  | _, _, _, _, _, .dotGeneralLeft _ _ _ _ | _, _, _, _, _, .dotGeneralLeftT _ _ _ _
  | _, _, _, _, _, .dotGeneralRight _ _ _ _ | _, _, _, _, _, .dotGeneralRightT _ _ _ _
  | _, _, _, _, _, .scatterAddUpdates _ _ | _, _, _, _, _, .gather _ _ => rfl

/-- The transpose has as many constructors. This is a statement about syntax,
not a bound on time or memory. -/
@[trust_claim] theorem Lin.size_transpose :
    {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      (program : Lin context source sourcePoint target targetPoint) →
      program.transpose.size = program.size
  | _, _, _, _, _, .add left right => by
      show left.transpose.size + right.transpose.size + 1 = _
      rw [left.size_transpose, right.size_transpose]; rfl
  | _, _, _, _, _, .compose outer inner => by
      show inner.transpose.size + outer.transpose.size + 1 = outer.size + inner.size + 1
      rw [inner.size_transpose, outer.size_transpose, Nat.add_comm inner.size]
  | _, _, _, _, _, .pair left right => by
      show left.transpose.size + right.transpose.size + 1 = _
      rw [left.size_transpose, right.size_transpose]; rfl
  | _, _, _, _, _, .unpair left right => by
      show left.transpose.size + right.transpose.size + 1 = _
      rw [left.size_transpose, right.size_transpose]; rfl
  | _, _, _, _, _, .map body => by
      show body.transpose.size + 1 = _
      rw [body.size_transpose]; rfl
  | _, _, _, _, _, .case _ onLeft onRight => by
      show onLeft.transpose.size + onRight.transpose.size + 1 = _
      rw [onLeft.size_transpose, onRight.size_transpose]; rfl
  | _, _, _, _, _, .cocase _ onLeft onRight => by
      show onLeft.transpose.size + onRight.transpose.size + 1 = _
      rw [onLeft.size_transpose, onRight.size_transpose]; rfl
  | _, _, _, _, _, .select _ onTrue onFalse => by
      show onTrue.transpose.size + onFalse.transpose.size + 1 = _
      rw [onTrue.size_transpose, onFalse.size_transpose]; rfl
  | _, _, _, _, _, .foldForward _ _ step => by
      show step.transpose.size + 1 = _
      rw [step.size_transpose]; rfl
  | _, _, _, _, _, .foldReverse _ _ step => by
      show step.transpose.size + 1 = _
      rw [step.size_transpose]; rfl
  | _, _, _, _, _, .withLocal _ body => by
      show body.transpose.size + 1 = _
      rw [body.size_transpose]; rfl
  | _, _, _, _, _, .rebind _ body => by
      show body.transpose.size + 1 = _
      rw [body.size_transpose]; rfl
  | _, _, _, _, _, .id | _, _, _, _, _, .zero | _, _, _, _, _, .transport _
  | _, _, _, _, _, .leaf _ _ | _, _, _, _, _, .scale _ | _, _, _, _, _, .fst
  | _, _, _, _, _, .injectFirst | _, _, _, _, _, .snd | _, _, _, _, _, .injectSecond
  | _, _, _, _, _, .lane _ | _, _, _, _, _, .write _ | _, _, _, _, _, .sum _
  | _, _, _, _, _, .broadcast _
  | _, _, _, _, _, .dotGeneralLeft _ _ _ _ | _, _, _, _, _, .dotGeneralLeftT _ _ _ _
  | _, _, _, _, _, .dotGeneralRight _ _ _ _ | _, _, _, _, _, .dotGeneralRightT _ _ _ _
  | _, _, _, _, _, .scatterAddUpdates _ _ | _, _, _, _, _, .gather _ _ => rfl

/-! ### Adjointness -/

/-- The pairing of a lane sum is the sum of the lanes' pairings. -/
private theorem pairing_foldr_add {element : Ty} {total : element.denote base} {ι : Type}
    (entry : ι → Fiber element total) (other : Fiber element total) :
    (entries : List ι) →
      pairing
          (entries.foldr (fun lane sum => Fiber.add (entry lane) sum) (Fiber.zero element total))
          other =
        entries.foldr (fun lane sum => Dedekind.add (pairing (entry lane) other) sum) Dedekind.zero
  | [] => pairing_zero_left element total other
  | lane :: rest => by
      show pairing (Fiber.add (entry lane) _) other = Dedekind.add (pairing (entry lane) other) _
      rw [pairing_add_left, pairing_foldr_add entry other rest]

private theorem foldr_congr {ι : Type} {left right : ι → base.real}
    (same : ∀ index, left index = right index) :
    (entries : List ι) →
      entries.foldr (fun index sum => Dedekind.add (left index) sum) Dedekind.zero =
        entries.foldr (fun index sum => Dedekind.add (right index) sum) Dedekind.zero
  | [] => rfl
  | index :: rest => by
      show Dedekind.add (left index) _ = Dedekind.add (right index) _
      rw [same index, foldr_congr same rest]

/-- A lane sum is adjoint to a broadcast. -/
private theorem laneSum_adjoint {shape : Shape} {element : Ty} (free : SumFree element)
    {point : (Ty.tensor shape element).denote base} (total : element.denote base)
    (input : Fiber (.tensor shape element) point) (output : Fiber element total) :
    pairing (laneSum free total input) output =
      pairing (ty := .tensor shape element) input fun lane =>
        Fiber.transport free (point lane) output :=
  (pairing_foldr_add _ output (Shape.enumerate shape)).trans (foldr_congr
    (fun lane => pairing_transport_cross free (input lane) output) (Shape.enumerate shape))

/-- A fold's transpose is adjoint to it, given that each step's is. -/
private theorem fold_adjoint {element accumulator captured : Ty} (free : SumFree accumulator)
    {initial final : accumulator.denote base} {capturedPoint : captured.denote base}
    {before after : element.denote base → accumulator.denote base}
    (step : (entry : element.denote base) →
      Fiber (.product accumulator captured) (before entry, capturedPoint) →
      Fiber accumulator (after entry))
    (stepTranspose : (entry : element.denote base) →
      Fiber accumulator (after entry) →
      Fiber (.product accumulator captured) (before entry, capturedPoint))
    (adjoint : ∀ entry input output,
      pairing (step entry input) output = pairing input (stepTranspose entry output)) :
    (entries : List (element.denote base)) →
      (start : Fiber accumulator initial) →
      (side : Fiber captured capturedPoint) →
      (output : Fiber accumulator final) →
      pairing (foldForwardApply free (final := final) step entries start side) output =
        pairing (ty := .product accumulator captured) (value := (initial, capturedPoint))
          (start, side) (foldReverseApply free (initial := initial) stepTranspose entries output)
  | [], start, side, output => by
      show pairing (Fiber.transport free final start) output =
        Dedekind.add (pairing start (Fiber.transport free initial output))
          (pairing side (Fiber.zero captured capturedPoint))
      rw [pairing_transport_cross, pairing_zero_right, Dedekind.add_zero]
  | entry :: rest, start, side, output => by
      have previous := fold_adjoint (final := final) free step stepTranspose adjoint rest start side
      let forward := foldForwardApply free (final := final) step rest start side
      let here := stepTranspose entry (Fiber.transport free (after entry) output)
      let earlier := foldReverseApply free (initial := initial) stepTranspose rest
        (Fiber.transport free final here.1)
      show pairing
          (Fiber.transport free final
            (step entry (Fiber.transport free (before entry) forward, side)))
          output =
        Dedekind.add (pairing start earlier.1) (pairing side (Fiber.add earlier.2 here.2))
      refine (pairing_transport_cross free _ output).trans ((adjoint entry _ _).trans ?_)
      calc
        Dedekind.add (pairing (Fiber.transport free (before entry) forward) here.1)
            (pairing side here.2) =
          Dedekind.add (pairing forward (Fiber.transport free final here.1))
            (pairing side here.2) :=
          congrArg (Dedekind.add · _) (pairing_transport_cross free forward here.1)
        _ = Dedekind.add (Dedekind.add (pairing start earlier.1) (pairing side earlier.2))
            (pairing side here.2) :=
          congrArg (Dedekind.add · _) (previous (Fiber.transport free final here.1))
        _ = Dedekind.add (pairing start earlier.1)
            (Dedekind.add (pairing side earlier.2) (pairing side here.2)) :=
          Dedekind.add_assoc _ _ _
        _ = Dedekind.add (pairing start earlier.1) (pairing side (Fiber.add earlier.2 here.2)) :=
          congrArg (Dedekind.add _) (pairing_add_right side earlier.2 here.2).symm

private theorem Lane.leaf_adjoint :
    {source target : Option Domain} →
      (sourceLane : source.isSome = true) →
      (targetLane : target.isSome = true) →
      (input : Lane source) →
      (output : Lane target) →
      Lane.pairing (Lane.ofReal targetLane (Lane.toReal sourceLane input)) output =
        Lane.pairing input (Lane.ofReal sourceLane (Lane.toReal targetLane output))
  | some _, some _, _, _, _, _ => rfl
  | none, _, lane, _, _, _ => nomatch lane
  | some _, none, _, lane, _, _ => nomatch lane

/-- A cast between real leaves is adjoint to the cast back: both sides pair
the two reals. -/
private theorem leaf_adjoint {source target : Ty} (sourceLeaf : RealLeaf source)
    (targetLeaf : RealLeaf target) {sourcePoint : source.denote base}
    {targetPoint : target.denote base} (input : Fiber source sourcePoint)
    (output : Fiber target targetPoint) :
    pairing (Fiber.ofReal (value := targetPoint) targetLeaf (Fiber.toReal sourceLeaf input))
        output =
      pairing input
        (Fiber.ofReal (value := sourcePoint) sourceLeaf (Fiber.toReal targetLeaf output)) := by
  cases sourceLeaf
  cases targetLeaf
  exact Lane.leaf_adjoint _ _ input output

/-- A case's map is adjoint to the cocase of its branches' transposes. -/
private theorem case_adjoint {left right side target : Ty} {sidePoint : side.denote base}
    {targetPoint : target.denote base}
    (onLeft : (value : left.denote base) →
      Fiber (.product left side) (value, sidePoint) →
      Fiber target targetPoint)
    (onRight : (value : right.denote base) →
      Fiber (.product right side) (value, sidePoint) →
      Fiber target targetPoint)
    (backLeft : (value : left.denote base) →
      Fiber target targetPoint →
      Fiber (.product left side) (value, sidePoint))
    (backRight : (value : right.denote base) →
      Fiber target targetPoint →
      Fiber (.product right side) (value, sidePoint))
    (leftAdjoint : ∀ value input output,
      pairing (onLeft value input) output = pairing input (backLeft value output))
    (rightAdjoint : ∀ value input output,
      pairing (onRight value input) output = pairing input (backRight value output)) :
    (tag : (Ty.sum left right).denote base) →
      (input : Fiber (.product (.sum left right) side) (tag, sidePoint)) →
      (output : Fiber target targetPoint) →
      pairing (caseApply onLeft onRight tag input) output =
        pairing input (cocaseApply backLeft backRight tag output)
  | Sum.inl value, input, output => leftAdjoint value input output
  | Sum.inr value, input, output => rightAdjoint value input output

/-- A cocase's map is adjoint to the case of its branches' transposes. -/
private theorem cocase_adjoint {left right side target : Ty} {sidePoint : side.denote base}
    {targetPoint : target.denote base}
    (onLeft : (value : left.denote base) →
      Fiber target targetPoint →
      Fiber (.product left side) (value, sidePoint))
    (onRight : (value : right.denote base) →
      Fiber target targetPoint →
      Fiber (.product right side) (value, sidePoint))
    (backLeft : (value : left.denote base) →
      Fiber (.product left side) (value, sidePoint) →
      Fiber target targetPoint)
    (backRight : (value : right.denote base) →
      Fiber (.product right side) (value, sidePoint) →
      Fiber target targetPoint)
    (leftAdjoint : ∀ value input output,
      pairing (onLeft value input) output = pairing input (backLeft value output))
    (rightAdjoint : ∀ value input output,
      pairing (onRight value input) output = pairing input (backRight value output)) :
    (tag : (Ty.sum left right).denote base) →
      (input : Fiber target targetPoint) →
      (output : Fiber (.product (.sum left right) side) (tag, sidePoint)) →
      pairing (cocaseApply onLeft onRight tag input) output =
        pairing input (caseApply backLeft backRight tag output)
  | Sum.inl value, input, output => leftAdjoint value input output
  | Sum.inr value, input, output => rightAdjoint value input output

/-- A select's map is adjoint to the select of its branches' transposes. -/
private theorem select_adjoint {source target : Ty} {sourceTrue sourceFalse : source.denote base}
    {targetTrue targetFalse : target.denote base}
    (onTrue : Fiber source sourceTrue → Fiber target targetTrue)
    (onFalse : Fiber source sourceFalse → Fiber target targetFalse)
    (backTrue : Fiber target targetTrue → Fiber source sourceTrue)
    (backFalse : Fiber target targetFalse → Fiber source sourceFalse)
    (trueAdjoint : ∀ input output, pairing (onTrue input) output = pairing input (backTrue output))
    (falseAdjoint : ∀ input output,
      pairing (onFalse input) output = pairing input (backFalse output)) :
    (condition : Bool) →
      (input : Fiber source (cond condition sourceTrue sourceFalse)) →
      (output : Fiber target (cond condition targetTrue targetFalse)) →
      pairing (selectApply onTrue onFalse condition input) output =
        pairing input (selectApply backTrue backFalse condition output)
  | true, input, output => trueAdjoint input output
  | false, input, output => falseAdjoint input output

/-- A program and its transpose agree under the pairing, at every tape. -/
@[trust_claim] theorem Lin.transpose_adjoint :
    {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      (program : Lin context source sourcePoint target targetPoint) →
      (tape : Env base context) →
      (input : Fiber source (sourcePoint tape)) →
      (output : Fiber target (targetPoint tape)) →
      pairing (program.denote tape input) output =
        pairing input (program.transpose.denote tape output)
  | _, _, _, _, _, .id, _, _, _ => rfl
  | _, _, _, target, targetPoint, .zero, tape, input, _ => by
      show pairing (Fiber.zero target (targetPoint tape)) _ = pairing input (Fiber.zero _ _)
      rw [pairing_zero_left, pairing_zero_right]
  | _, _, _, _, _, .add left right, tape, input, output => by
      show pairing (Fiber.add (left.denote tape input) (right.denote tape input)) output =
        pairing input
          (Fiber.add (left.transpose.denote tape output) (right.transpose.denote tape output))
      rw [pairing_add_left, pairing_add_right, left.transpose_adjoint, right.transpose_adjoint]
  | _, _, _, _, _, .compose outer inner, tape, input, output => by
      show pairing (outer.denote tape (inner.denote tape input)) output =
        pairing input (inner.transpose.denote tape (outer.transpose.denote tape output))
      rw [outer.transpose_adjoint, inner.transpose_adjoint]
  | _, _, _, _, _, .transport free, _, input, output => pairing_transport_cross free input output
  | _, _, _, _, _, .leaf sourceLeaf targetLeaf, _, input, output =>
      leaf_adjoint sourceLeaf targetLeaf input output
  | _, _, _, _, _, .scale coefficient, tape, input, output => by
      show pairing (Fiber.scale (coefficient.at tape).val input) output =
        pairing input (Fiber.scale (coefficient.at tape).val output)
      rw [pairing_scale_left, pairing_scale_right]
  | _, _, _, _, _, .pair left right, tape, input, output => by
      show Dedekind.add (pairing (left.denote tape input) output.1)
          (pairing (right.denote tape input) output.2) =
        pairing input
          (Fiber.add (left.transpose.denote tape output.1) (right.transpose.denote tape output.2))
      rw [pairing_add_right, left.transpose_adjoint, right.transpose_adjoint]
  | _, _, _, _, _, .unpair left right, tape, input, output => by
      show pairing (Fiber.add (left.denote tape input.1) (right.denote tape input.2)) output =
        Dedekind.add (pairing input.1 (left.transpose.denote tape output))
          (pairing input.2 (right.transpose.denote tape output))
      rw [pairing_add_left, left.transpose_adjoint, right.transpose_adjoint]
  | _, _, _, _, _, @Lin.fst _ _ right point, tape, input, output => by
      show pairing input.1 output =
        Dedekind.add (pairing input.1 output) (pairing input.2 (Fiber.zero right (point tape).2))
      rw [pairing_zero_right, Dedekind.add_zero]
  | _, _, _, _, _, @Lin.injectFirst _ _ right point, tape, input, output => by
      show Dedekind.add (pairing input output.1)
          (pairing (Fiber.zero right (point tape).2) output.2) = pairing input output.1
      rw [pairing_zero_left, Dedekind.add_zero]
  | _, _, _, _, _, @Lin.snd _ left _ point, tape, input, output => by
      show pairing input.2 output =
        Dedekind.add (pairing input.1 (Fiber.zero left (point tape).1)) (pairing input.2 output)
      rw [pairing_zero_right, Dedekind.zero_add]
  | _, _, _, _, _, @Lin.injectSecond _ left _ point, tape, input, output => by
      show Dedekind.add (pairing (Fiber.zero left (point tape).1) output.1)
          (pairing input output.2) = pairing input output.2
      rw [pairing_zero_left, Dedekind.zero_add]
  | _, _, _, _, _, .lane index, tape, input, output =>
      (pairing_single_right (index.at tape) input output).symm
  | _, _, _, _, _, .write index, tape, input, output =>
      pairing_single_left (index.at tape) input output
  | _, _, _, _, total, .sum free, tape, input, output =>
      laneSum_adjoint free (total tape) input output
  | _, _, total, _, point, .broadcast free, tape, input, output =>
      ((pairing_comm _ _).trans
        ((laneSum_adjoint free (total tape) output input).trans (pairing_comm _ _))).symm
  | _, _, _, _, _, .map body, tape, input, output =>
      congrArg (Shape.fold Dedekind.add Dedekind.zero)
        (funext fun lane => body.transpose_adjoint (lane, tape) (input lane) (output lane))
  | _, _, _, _, _, .case tag onLeft onRight, tape, input, output =>
      case_adjoint _ _ _ _ (fun value => onLeft.transpose_adjoint (value, tape))
        (fun value => onRight.transpose_adjoint (value, tape)) (tag.at tape) input output
  | _, _, _, _, _, .cocase tag onLeft onRight, tape, input, output =>
      cocase_adjoint _ _ _ _ (fun value => onLeft.transpose_adjoint (value, tape))
        (fun value => onRight.transpose_adjoint (value, tape)) (tag.at tape) input output
  | _, _, _, _, _, .select condition onTrue onFalse, tape, input, output =>
      select_adjoint _ _ _ _ (onTrue.transpose_adjoint tape) (onFalse.transpose_adjoint tape)
        (condition.at tape) input output
  | _, _, _, _, _, .foldForward free list step, tape, input, output => by
      have adjoint := fold_adjoint free (fun entry => step.denote (entry, tape))
        (fun entry => step.transpose.denote (entry, tape))
        (fun entry => step.transpose_adjoint (entry, tape))
        (Surface.Derived.ListLaw.denoteDecode base _ (list.at tape)) input.1 input.2 output
      exact adjoint
  | _, _, _, _, _, .foldReverse free list step, tape, input, output => by
      have adjoint := fold_adjoint free (fun entry => step.transpose.denote (entry, tape))
        (fun entry => step.denote (entry, tape))
        (fun entry first second => by
          rw [pairing_comm, ← step.transpose_adjoint (entry, tape) second first, pairing_comm])
        (Surface.Derived.ListLaw.denoteDecode base _ (list.at tape)) output.1 output.2 input
      exact (pairing_comm _ _).trans adjoint.symm |>.trans (pairing_comm _ _)
  | _, _, _, _, _, .withLocal localVal body, tape, input, output =>
      body.transpose_adjoint (localVal.at tape, tape) input output
  | _, _, _, _, _, .rebind rename body, tape, input, output =>
      body.transpose_adjoint (Renaming.eval base rename tape) input output
  | _, _, _, _, _, .dotGeneralLeft spec valid row rhs, tape, input, output => by
      refine (TensorAdjoint.fold_congr fun outIdx =>
        (pairing_realLeaf (RealLeaf.numericRow row) _ _).trans
          (congrArg (Dedekind.mul · _) (Fiber.toReal_ofReal _ _))).trans ?_
      refine (TensorAdjoint.dotGeneralLeft_sum_adjoint spec valid
        (fun r => (rhs.at tape r).val)
        (fun l => Fiber.toReal (RealLeaf.numericRow row) (input l))
        (fun o => Fiber.toReal (RealLeaf.numericRow row) (output o))).trans ?_
      refine TensorAdjoint.fold_congr fun lhsIdx => ?_
      exact ((pairing_realLeaf (RealLeaf.numericRow row) (input lhsIdx) _).trans
        (congrArg (Dedekind.mul _) (Fiber.toReal_ofReal (RealLeaf.numericRow row) _))).symm
  | _, _, _, _, _, .dotGeneralLeftT spec valid row rhs, tape, input, output => by
      have hAdj := TensorAdjoint.dotGeneralLeft_sum_adjoint spec valid
        (fun r => (rhs.at tape r).val)
        (fun l => Fiber.toReal (RealLeaf.numericRow row) (output l))
        (fun o => Fiber.toReal (RealLeaf.numericRow row) (input o))
      refine (TensorAdjoint.fold_congr fun lhsIdx =>
        (pairing_realLeaf (RealLeaf.numericRow row) _ _).trans
          ((congrArg (Dedekind.mul · _) (Fiber.toReal_ofReal _ _)).trans
            (Dedekind.mul_comm _ _))).trans ?_
      refine hAdj.symm.trans (TensorAdjoint.fold_congr fun outIdx => ?_)
      exact ((pairing_realLeaf (RealLeaf.numericRow row) (input outIdx) _).trans
        ((congrArg (Dedekind.mul _) (Fiber.toReal_ofReal (RealLeaf.numericRow row) _)).trans
          (Dedekind.mul_comm _ _))).symm
  | _, _, _, _, _, .dotGeneralRight spec valid row lhs, tape, input, output => by
      refine (TensorAdjoint.fold_congr fun outIdx =>
        (pairing_realLeaf (RealLeaf.numericRow row) _ _).trans
          (congrArg (Dedekind.mul · _) (Fiber.toReal_ofReal _ _))).trans ?_
      refine (TensorAdjoint.dotGeneralRight_sum_adjoint spec valid
        (fun l => (lhs.at tape l).val)
        (fun r => Fiber.toReal (RealLeaf.numericRow row) (input r))
        (fun o => Fiber.toReal (RealLeaf.numericRow row) (output o))).trans ?_
      refine TensorAdjoint.fold_congr fun rhsIdx => ?_
      exact ((pairing_realLeaf (RealLeaf.numericRow row) (input rhsIdx) _).trans
        (congrArg (Dedekind.mul _) (Fiber.toReal_ofReal (RealLeaf.numericRow row) _))).symm
  | _, _, _, _, _, .dotGeneralRightT spec valid row lhs, tape, input, output => by
      have hAdj := TensorAdjoint.dotGeneralRight_sum_adjoint spec valid
        (fun l => (lhs.at tape l).val)
        (fun r => Fiber.toReal (RealLeaf.numericRow row) (output r))
        (fun o => Fiber.toReal (RealLeaf.numericRow row) (input o))
      refine (TensorAdjoint.fold_congr fun rhsIdx =>
        (pairing_realLeaf (RealLeaf.numericRow row) _ _).trans
          ((congrArg (Dedekind.mul · _) (Fiber.toReal_ofReal _ _)).trans
            (Dedekind.mul_comm _ _))).trans ?_
      refine hAdj.symm.trans (TensorAdjoint.fold_congr fun outIdx => ?_)
      exact ((pairing_realLeaf (RealLeaf.numericRow row) (input outIdx) _).trans
        ((congrArg (Dedekind.mul _) (Fiber.toReal_ofReal (RealLeaf.numericRow row) _)).trans
          (Dedekind.mul_comm _ _))).symm
  | _, _, _, _, _, .scatterAddUpdates row indices, tape, input, output => by
      refine (TensorAdjoint.fold_congr fun pos =>
        (pairing_realLeaf (RealLeaf.numericRow row) _ _).trans
          (congrArg (Dedekind.mul · _) (Fiber.toReal_ofReal _ _))).trans ?_
      refine (TensorAdjoint.scatterAdd_sum_adjoint (indices.at tape)
        (fun u => Fiber.toReal (RealLeaf.numericRow row) (input u))
        (fun pos => Fiber.toReal (RealLeaf.numericRow row) (output pos))).trans ?_
      refine TensorAdjoint.fold_congr fun u => ?_
      exact ((pairing_realLeaf (RealLeaf.numericRow row) (input u) _).trans
        (congrArg (Dedekind.mul _) (Fiber.toReal_ofReal (RealLeaf.numericRow row) _))).symm
  | _, _, _, _, _, .gather row indices, tape, input, output => by
      have hAdj := TensorAdjoint.scatterAdd_sum_adjoint (indices.at tape)
        (fun u => Fiber.toReal (RealLeaf.numericRow row) (output u))
        (fun pos => Fiber.toReal (RealLeaf.numericRow row) (input pos))
      refine (TensorAdjoint.fold_congr fun u =>
        (pairing_realLeaf (RealLeaf.numericRow row) _ _).trans
          ((congrArg (Dedekind.mul · _) (Fiber.toReal_ofReal _ _)).trans
            (Dedekind.mul_comm _ _))).trans ?_
      refine hAdj.symm.trans (TensorAdjoint.fold_congr fun pos => ?_)
      exact ((pairing_realLeaf (RealLeaf.numericRow row) (input pos) _).trans
        ((congrArg (Dedekind.mul _) (Fiber.toReal_ofReal (RealLeaf.numericRow row) _)).trans
          (Dedekind.mul_comm _ _))).symm

/-! ### Linearity -/

/-- Each program is additive in the fiber, at every tape. -/
@[trust_claim] theorem Lin.denote_add {context : Ctx} {source : Ty}
    {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (tape : Env base context)
    (left right : Fiber source (sourcePoint tape)) :
    program.denote tape (Fiber.add left right) =
      Fiber.add (program.denote tape left) (program.denote tape right) :=
  pairing_ext _ _
    fun output => by
      rw [program.transpose_adjoint, pairing_add_left, pairing_add_left, program.transpose_adjoint,
        program.transpose_adjoint]

/-- Each program is homogeneous in the fiber, at every tape. -/
@[trust_claim] theorem Lin.denote_scale {context : Ctx} {source : Ty}
    {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (tape : Env base context)
    (factor : base.real) (input : Fiber source (sourcePoint tape)) :
    program.denote tape (Fiber.scale factor input) =
      Fiber.scale factor (program.denote tape input) :=
  pairing_ext _ _
    fun output => by
      rw [program.transpose_adjoint, pairing_scale_left, pairing_scale_left,
        program.transpose_adjoint]

/-- Each program sends zero to zero, at every tape. -/
@[trust_claim] theorem Lin.denote_zero {context : Ctx} {source : Ty}
    {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (tape : Env base context) :
    program.denote tape (Fiber.zero source (sourcePoint tape)) =
      Fiber.zero target (targetPoint tape) :=
  pairing_ext _ _
    fun output => by rw [program.transpose_adjoint, pairing_zero_left, pairing_zero_left]

/-- Additive and homogeneous in the fiber, at every tape. -/
@[trust_claim] theorem Lin.denote_linear {context : Ctx} {source : Ty}
    {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (tape : Env base context) :
    (∀ left right,
        program.denote tape (Fiber.add left right) =
          Fiber.add (program.denote tape left) (program.denote tape right)) ∧
      (∀ factor input,
        program.denote tape (Fiber.scale factor input) =
          Fiber.scale factor (program.denote tape input)) :=
  ⟨program.denote_add tape, program.denote_scale tape⟩

/-! ### What an embedding needs -/

/-- Data at every constructor of a program, each at its own points, nested as
the node's data, then its children's in constructor order. -/
def Lin.Every
    (property : {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      Lin context source sourcePoint target targetPoint →
      Type) :
    {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      Lin context source sourcePoint target targetPoint →
      Type
  | _, _, _, _, _, node@(.add left right) =>
      property node ×' Lin.Every property left ×' Lin.Every property right
  | _, _, _, _, _, node@(.compose outer inner) =>
      property node ×' Lin.Every property outer ×' Lin.Every property inner
  | _, _, _, _, _, node@(.pair left right) =>
      property node ×' Lin.Every property left ×' Lin.Every property right
  | _, _, _, _, _, node@(.unpair left right) =>
      property node ×' Lin.Every property left ×' Lin.Every property right
  | _, _, _, _, _, node@(.map body) => property node ×' Lin.Every property body
  | _, _, _, _, _, node@(.case _ onLeft onRight) =>
      property node ×' Lin.Every property onLeft ×' Lin.Every property onRight
  | _, _, _, _, _, node@(.cocase _ onLeft onRight) =>
      property node ×' Lin.Every property onLeft ×' Lin.Every property onRight
  | _, _, _, _, _, node@(.select _ onTrue onFalse) =>
      property node ×' Lin.Every property onTrue ×' Lin.Every property onFalse
  | _, _, _, _, _, node@(.foldForward _ _ step) => property node ×' Lin.Every property step
  | _, _, _, _, _, node@(.foldReverse _ _ step) => property node ×' Lin.Every property step
  | _, _, _, _, _, node@(.withLocal _ body) => property node ×' Lin.Every property body
  | _, _, _, _, _, node@(.rebind _ body) => property node ×' Lin.Every property body
  | _, _, _, _, _, node@.id | _, _, _, _, _, node@.zero | _, _, _, _, _, node@(.transport _)
  | _, _, _, _, _, node@(.leaf _ _)
  | _, _, _, _, _, node@(.scale _)
  | _, _, _, _, _, node@.fst | _, _, _, _, _, node@.injectFirst | _, _, _, _, _, node@.snd
  | _, _, _, _, _, node@.injectSecond | _, _, _, _, _, node@(.lane _)
  | _, _, _, _, _, node@(.write _) | _, _, _, _, _, node@(.sum _)
  | _, _, _, _, _, node@(.broadcast _)
  | _, _, _, _, _, node@(.dotGeneralLeft _ _ _ _)
  | _, _, _, _, _, node@(.dotGeneralLeftT _ _ _ _)
  | _, _, _, _, _, node@(.dotGeneralRight _ _ _ _)
  | _, _, _, _, _, node@(.dotGeneralRightT _ _ _ _)
  | _, _, _, _, _, node@(.scatterAddUpdates _ _)
  | _, _, _, _, _, node@(.gather _ _) => property node

/-- Data that carries from each constructor to its transpose carries from a
program to its transpose. The match splits the program alone, and each arm binds
`holds` itself, so splitting does not reduce the type of `holds` at every
constructor. Each arm rewrites `Lin.transpose` by its arm equation instead of
reducing it. -/
noncomputable def Lin.every_transpose
    (property : {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      Lin context source sourcePoint target targetPoint →
      Type)
    (swap : ∀ {context : Ctx} {source : Ty} {sourcePoint : Env base context → source.denote base}
      {target : Ty} {targetPoint : Env base context → target.denote base}
      (node : Lin context source sourcePoint target targetPoint),
      property node → property node.transpose) :
    {context : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base context → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base context → target.denote base} →
      (program : Lin context source sourcePoint target targetPoint) →
      program.Every property →
      program.transpose.Every property
  | _, _, _, _, _, .add left right =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap left holds.2.1,
          every_transpose property swap right holds.2.2⟩
  | _, _, _, _, _, .compose outer inner =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap inner holds.2.2,
          every_transpose property swap outer holds.2.1⟩
  | _, _, _, _, _, .pair left right =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap left holds.2.1,
          every_transpose property swap right holds.2.2⟩
  | _, _, _, _, _, .unpair left right =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap left holds.2.1,
          every_transpose property swap right holds.2.2⟩
  | _, _, _, _, _, .map body =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap body holds.2⟩
  | _, _, _, _, _, .case _ onLeft onRight =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap onLeft holds.2.1,
          every_transpose property swap onRight holds.2.2⟩
  | _, _, _, _, _, .cocase _ onLeft onRight =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap onLeft holds.2.1,
          every_transpose property swap onRight holds.2.2⟩
  | _, _, _, _, _, .select _ onTrue onFalse =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap onTrue holds.2.1,
          every_transpose property swap onFalse holds.2.2⟩
  | _, _, _, _, _, .foldForward _ _ step =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap step holds.2⟩
  | _, _, _, _, _, .foldReverse _ _ step =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap step holds.2⟩
  | _, _, _, _, _, .withLocal _ body =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap body holds.2⟩
  | _, _, _, _, _, .rebind _ body =>
      fun holds => by
        have held := swap _ holds.1
        rw [Lin.transpose] at held ⊢
        exact ⟨held, every_transpose property swap body holds.2⟩
  | _, _, _, _, _, .id | _, _, _, _, _, .zero
  | _, _, _, _, _, .transport _ | _, _, _, _, _, .leaf _ _
  | _, _, _, _, _, .scale _ | _, _, _, _, _, .fst
  | _, _, _, _, _, .injectFirst | _, _, _, _, _, .snd
  | _, _, _, _, _, .injectSecond | _, _, _, _, _, .lane _
  | _, _, _, _, _, .write _ | _, _, _, _, _, .sum _
  | _, _, _, _, _, .broadcast _
  | _, _, _, _, _, .dotGeneralLeft _ _ _ _ | _, _, _, _, _, .dotGeneralLeftT _ _ _ _
  | _, _, _, _, _, .dotGeneralRight _ _ _ _ | _, _, _, _, _, .dotGeneralRightT _ _ _ _
  | _, _, _, _, _, .scatterAddUpdates _ _ | _, _, _, _, _, .gather _ _ =>
      fun holds => by
        have held := swap _ holds
        rw [Lin.transpose] at held ⊢
        exact held

/-- A read gives a point when it evaluates to it at every tape. -/
def TapeRead.Realizes {context : Ctx} {ty : Ty} (read : TapeRead context ty)
    (point : Env base context → ty.denote base) : Prop :=
  ∀ tape, read.at tape = point tape

/-- How a point's fiber is known from the tape: its type is sum-free, so the
fiber does not depend on the point, or a tape read gives the point. -/
abbrev PointReads {context : Ctx} {ty : Ty} (point : Env base context → ty.denote base) : Type :=
  SumFree ty ⊕' ((read : TapeRead context ty) ×' read.Realizes point)

/-- A sum-free point needs no read. -/
abbrev PointReads.free {context : Ctx} {ty : Ty} {point : Env base context → ty.denote base}
    (free : SumFree ty) : PointReads point :=
  .inl free

/-- Both ends of every constructor, as data. Code that builds a fiber it does
not read from its input needs that fiber's point where its type has a sum:
`zero` at its target, `injectFirst` and `injectSecond` at the other component of
their pair, `write` at the other lanes of its tensor, and `foldReverse` at the
captured point, for the empty list. A transpose builds these at the points of
the constructor it came from: `zero`'s source, `fst`'s and `snd`'s other
component, `lane`'s tensor and `foldForward`'s captured point. Holding both ends
of every constructor covers all of them, and `Lin.Reads.transpose` carries the
reads to the transpose. The reads are sufficient and closed under transposition,
not minimal: `id` at a sum passes its input's code through and needs no read,
yet its reads hold one at either end. That a residual's reads exist is its
emitter's obligation. -/
def Lin.Reads {context : Ctx} {source : Ty} {sourcePoint : Env base context → source.denote base}
    {target : Ty} {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) : Type :=
  program.Every fun {_ _ sourcePoint _ targetPoint} _ =>
    PointReads sourcePoint ×' PointReads targetPoint

/-- The transpose of a program with reads has reads: each node's ends swap. -/
@[trust_claim] noncomputable def Lin.Reads.transpose {context : Ctx} {source : Ty}
    {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    {program : Lin context source sourcePoint target targetPoint} :
    program.Reads → program.transpose.Reads :=
  Lin.every_transpose _ (fun _ reads => ⟨reads.2, reads.1⟩) program

/-! ### Smooth activation derivatives (`tanh` and `logistic`) -/

/-- Exact derivative of the logistic sigmoid: `σ'(x) = σ(x) · (1 - σ(x))`. -/
@[trust_claim] theorem hasDerivative_logistic (x : base.real) :
    Probability.Analysis.Real.HasDerivative Carrier.Smooth.logistic x
      (Dedekind.mul (Carrier.Smooth.logistic x) (Dedekind.sub Dedekind.one (Carrier.Smooth.logistic x))) := by
  have constOne : Probability.Analysis.Real.HasDerivative (fun _ => Dedekind.one) x Dedekind.zero :=
    Probability.Analysis.Real.hasDerivative_const Dedekind.one x
  have negId : Probability.Analysis.Real.HasDerivative Dedekind.neg x (Dedekind.neg Dedekind.one) :=
    Probability.Analysis.Real.hasDerivative_neg (Probability.Analysis.Real.hasDerivative_identity x)
  have expNeg : Probability.Analysis.Real.HasDerivative
      (fun t => Probability.Analysis.exp (Dedekind.neg t)) x
      (Dedekind.mul (Probability.Analysis.exp (Dedekind.neg x)) (Dedekind.neg Dedekind.one)) :=
    Probability.Analysis.Real.hasDerivative_comp
      (Probability.Analysis.hasDerivative_exp (Dedekind.neg x)) negId
  have denDeriv := Probability.Analysis.Real.hasDerivative_add constOne expNeg
  have hD : Dedekind.add Dedekind.one (Probability.Analysis.exp (Dedekind.neg x)) ≠ Dedekind.zero :=
    Carrier.Smooth.logistic_denom_nonzero x
  have quot := Probability.Analysis.Real.hasDerivative_div constOne denDeriv hD
  let E := Probability.Analysis.exp (Dedekind.neg x)
  let D := Dedekind.add Dedekind.one E
  have hDD : Dedekind.mul D D ≠ Dedekind.zero :=
    fun h => (Dedekind.mul_eq_zero_iff.mp h).elim hD hD
  have hSlope :
      Dedekind.div
        (Dedekind.sub (Dedekind.mul Dedekind.zero D)
          (Dedekind.mul Dedekind.one
            (Dedekind.add Dedekind.zero (Dedekind.mul E (Dedekind.neg Dedekind.one)))))
        (Dedekind.mul D D) =
      Dedekind.mul (Dedekind.div Dedekind.one D)
        (Dedekind.sub Dedekind.one (Dedekind.div Dedekind.one D)) := by
    apply Dedekind.mul_right_cancel_of_nonzero hDD
    rw [Dedekind.div_mul_cancel _ hDD, Dedekind.zero_mul, Dedekind.zero_add, Dedekind.one_mul,
      Dedekind.mul_neg, Dedekind.mul_one, Dedekind.sub_eq_add_neg, Dedekind.zero_add, Dedekind.neg_neg]
    rw [Dedekind.mul_assoc (Dedekind.div Dedekind.one D),
      Dedekind.sub_mul Dedekind.one (Dedekind.div Dedekind.one D) (Dedekind.mul D D),
      Dedekind.one_mul, ← Dedekind.mul_assoc (Dedekind.div Dedekind.one D) D D,
      Dedekind.div_mul_cancel Dedekind.one hD, Dedekind.one_mul,
      Dedekind.mul_sub (Dedekind.div Dedekind.one D) (Dedekind.mul D D) D,
      ← Dedekind.mul_assoc (Dedekind.div Dedekind.one D) D D,
      Dedekind.div_mul_cancel Dedekind.one hD, Dedekind.one_mul]
    change E = Dedekind.sub (Dedekind.add Dedekind.one E) Dedekind.one
    rw [Dedekind.add_comm Dedekind.one E, Dedekind.sub_eq_add_neg, Dedekind.add_assoc,
      Dedekind.add_neg, Dedekind.add_zero]
  change Probability.Analysis.Real.HasDerivative
      (fun t => Dedekind.div Dedekind.one (Dedekind.add Dedekind.one (Probability.Analysis.exp (Dedekind.neg t))))
      x (Dedekind.mul (Dedekind.div Dedekind.one D) (Dedekind.sub Dedekind.one (Dedekind.div Dedekind.one D)))
  rw [← hSlope]
  exact quot

/-- Pure tape read computing `1 - y * y` from a taped real value `y`, evaluating `y` once. -/
def TapeRead.tanhSlope {context : Ctx} (y : TapeRead context (.real .all)) :
    TapeRead context (.real .all) where
  value :=
    Phrase.app
      (Phrase.lam (Phrase.binary .sub (Phrase.rat .all ⟨1, rfl⟩)
        (Phrase.binary (.mul (d := .all) (e := .all) (r := .all) rfl)
          (Phrase.var .head) (Phrase.var .head))))
      y.value
  pure :=
    Bool.and_eq_true_iff.mpr ⟨rfl, y.pure⟩

/-- `TapeRead.tanhSlope y` evaluates to `1 - (y.at tape)^2`. -/
@[trust_claim] theorem TapeRead.tanhSlope_at {context : Ctx} (y : TapeRead context (.real .all))
    (tape : Env base context) :
    ((TapeRead.tanhSlope y).at tape).val =
      Dedekind.sub (base.rat 1) (Dedekind.mul (y.at tape).val (y.at tape).val) := by
  simp only [TapeRead.at, TapeRead.tanhSlope, phrase_eval, Var.get, BinaryOp.eval]
  rfl

/-- Pure tape read computing `y * (1 - y)` from a taped real value `y`, evaluating `y` once. -/
def TapeRead.logisticSlope {context : Ctx} (y : TapeRead context (.real .all)) :
    TapeRead context (.real .all) where
  value :=
    Phrase.app
      (Phrase.lam (Phrase.binary (.mul (d := .all) (e := .all) (r := .all) rfl) (Phrase.var .head)
        (Phrase.binary .sub (Phrase.rat .all ⟨1, rfl⟩) (Phrase.var .head))))
      y.value
  pure :=
    Bool.and_eq_true_iff.mpr ⟨rfl, y.pure⟩

/-- `TapeRead.logisticSlope y` evaluates to `(y.at tape) * (1 - y.at tape)`. -/
@[trust_claim] theorem TapeRead.logisticSlope_at {context : Ctx} (y : TapeRead context (.real .all))
    (tape : Env base context) :
    ((TapeRead.logisticSlope y).at tape).val =
      Dedekind.mul (y.at tape).val (Dedekind.sub (base.rat 1) (y.at tape).val) := by
  simp only [TapeRead.at, TapeRead.logisticSlope, phrase_eval, Var.get, BinaryOp.eval]
  rfl

/-- Widen a unit-interval taped value to `ℝ`. -/
def TapeRead.widenUnitInterval {context : Ctx} (y : TapeRead context (.real .unitInterval)) :
    TapeRead context (.real .all) where
  value := Phrase.unary (.widen (Domain.le_all .unitInterval)) y.value
  pure := y.pure

/-- Compositional `Lin` derivative of `tanh`, reading taped primal `y = tanh x` once. -/
def Lin.tanhDeriv {context : Ctx} (y : TapeRead context (.real .all))
    {point : Env base context → (Ty.real .all).denote base} :
    Lin context (.real .all) point (.real .all) point :=
  .scale (TapeRead.tanhSlope y)

/-- `Lin.tanhDeriv` multiplies the tangent by `1 - y^2`. -/
@[trust_claim] theorem Lin.tanhDeriv_denote {context : Ctx} (y : TapeRead context (.real .all))
    {point : Env base context → (Ty.real .all).denote base}
    (tape : Env base context) (dx : Fiber (.real .all) (point tape)) :
    ((Lin.tanhDeriv (point := point) y).denote tape dx).val =
      Dedekind.mul (Dedekind.sub (base.rat 1) (Dedekind.mul (y.at tape).val (y.at tape).val)) dx.val := by
  show Dedekind.mul ((TapeRead.tanhSlope y).at tape).val dx.val = _
  rw [TapeRead.tanhSlope_at]

/-- Reads for `Lin.tanhDeriv` (sum-free real ends). -/
def Lin.tanhDeriv_reads {context : Ctx} (y : TapeRead context (.real .all))
    {point : Env base context → (Ty.real .all).denote base} :
    (Lin.tanhDeriv (point := point) y).Reads :=
  ⟨.free (.real .all), .free (.real .all)⟩

/-- Compositional `Lin` derivative of `logistic`, reading taped primal `y = logistic x` once. -/
def Lin.logisticDeriv {context : Ctx} (y : TapeRead context (.real .all))
    {point : Env base context → (Ty.real .all).denote base} :
    Lin context (.real .all) point (.real .all) point :=
  .scale (TapeRead.logisticSlope y)

/-- `Lin.logisticDeriv` multiplies the tangent by `y * (1 - y)`. -/
@[trust_claim] theorem Lin.logisticDeriv_denote {context : Ctx} (y : TapeRead context (.real .all))
    {point : Env base context → (Ty.real .all).denote base}
    (tape : Env base context) (dx : Fiber (.real .all) (point tape)) :
    ((Lin.logisticDeriv (point := point) y).denote tape dx).val =
      Dedekind.mul (Dedekind.mul (y.at tape).val (Dedekind.sub (base.rat 1) (y.at tape).val)) dx.val := by
  show Dedekind.mul ((TapeRead.logisticSlope y).at tape).val dx.val = _
  rw [TapeRead.logisticSlope_at]

/-- Reads for `Lin.logisticDeriv` (sum-free real ends). -/
def Lin.logisticDeriv_reads {context : Ctx} (y : TapeRead context (.real .all))
    {point : Env base context → (Ty.real .all).denote base} :
    (Lin.logisticDeriv (point := point) y).Reads :=
  ⟨.free (.real .all), .free (.real .all)⟩

/-- Compositional `Lin` derivative of `logistic`, reading a unit-interval taped primal `y`. -/
def Lin.logisticUnitDeriv {context : Ctx} (y : TapeRead context (.real .unitInterval))
    {point : Env base context → (Ty.real .all).denote base} :
    Lin context (.real .all) point (.real .all) point :=
  Lin.logisticDeriv (TapeRead.widenUnitInterval y)

/-- `Lin.logisticUnitDeriv` multiplies the tangent by `y * (1 - y)`. -/
@[trust_claim] theorem Lin.logisticUnitDeriv_denote {context : Ctx}
    (y : TapeRead context (.real .unitInterval))
    {point : Env base context → (Ty.real .all).denote base}
    (tape : Env base context) (dx : Fiber (.real .all) (point tape)) :
    ((Lin.logisticUnitDeriv (point := point) y).denote tape dx).val =
      Dedekind.mul (Dedekind.mul (y.at tape).val (Dedekind.sub (base.rat 1) (y.at tape).val)) dx.val := by
  refine (Lin.logisticDeriv_denote (TapeRead.widenUnitInterval y) tape dx).trans ?_
  simp only [TapeRead.at, TapeRead.widenUnitInterval, phrase_eval, UnaryOp.eval]

/-- Reads for `Lin.logisticUnitDeriv`. -/
def Lin.logisticUnitDeriv_reads {context : Ctx} (y : TapeRead context (.real .unitInterval))
    {point : Env base context → (Ty.real .all).denote base} :
    (Lin.logisticUnitDeriv (point := point) y).Reads :=
  ⟨.free (.real .all), .free (.real .all)⟩

end RePPL.Inference.ADEV.Reverse.Linear
