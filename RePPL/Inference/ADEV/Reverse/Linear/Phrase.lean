module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Linear
public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Linear programs as Church code

`Lin.toPhrase` writes a linear program with its reads as a pure Church value
over the input fiber's code and the tape. Each constructor becomes the code of
its map: a transport and a cast between real leaves are the identity on code,
a scale multiplies every real leaf by the read, a lane sum reduces, a map
tabulates, a case and a cocase case on the recorded tag, a select is a
conditional, and both folds fold over the recorded list. A fiber the program
builds without reading it, a zero, is written at the point its reads give,
since a sum's code carries its own tag.

Composition binds its intermediate code once through an applied lambda. No
bound on the emitted code's size is proved: `Lin.size` counts a leaf as one,
while the code embeds whole reads and can repeat a point's syntax. The code is
pure by construction, so its evaluation is measurable on a first-order tape
(`HigherOrder.valueMeasurable`).
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Linear.Phrase

open Probability.Real.Construction
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open RePPL.Inference.ADEV.Reverse.Interface

/-! ### Totality -/

private theorem both {first second : Bool} (left : first = true) (right : second = true) :
    (first && second) = true := by
  rw [left, right]; rfl

private theorem laneTy_total : (lane : Option Domain) → (laneTy lane).total = true
  | some _ | none => rfl

/-- A fiber's Church type is total: it holds no thunk. -/
@[trust_claim] theorem fiberTy_total : (ty : Ty) → (fiberTy ty).total = true
  | .real domain => laneTy_total domain.dualPrimal
  | .product left right => both (fiberTy_total left) (fiberTy_total right)
  | .sum left right => both (fiberTy_total left) (fiberTy_total right)
  | .tensor _ element => fiberTy_total element
  | .unit | .bool | .atom | .nat | .index _ | .arrow _ _ | .data _ _ _ | .thunk _ _ => rfl

private theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.TapeRead.element_total {context : Ctx}
    {element : Ty} (list : TapeRead context (.list element)) : element.total = true :=
  (Surface.Derived.List.Denote.total_eq element).symm.trans
    (Phrase.admitted_total list.value list.pure)

/-! ### Code combinators -/

/-- Bind a value for a body: an applied lambda. -/
abbrev letIn {context : Ctx} {bound result : Ty} (value : Val context bound)
    (body : Val (bound :: context) result) : Val context result :=
  ch% let boundValue := value; body

/-- The code of a lane's zero. -/
def Lane.zeroCode {context : Ctx} : (lane : Option Domain) → Val context (laneTy lane)
  | some _ => ch% (0 : ℝ)
  | none => ch% ()

/-- The code of a lane's sum. -/
def Lane.addCode {context : Ctx} :
    (lane : Option Domain) →
      Val context (laneTy lane) →
      Val context (laneTy lane) →
      Val context (laneTy lane)
  | some _, left, right => ch% left + right
  | none, _, _ => ch% ()

/-- The code of a lane scaled by a real. -/
def Lane.scaleCode {context : Ctx} :
    (lane : Option Domain) →
      Val context (.real .all) →
      Val context (laneTy lane) →
      Val context (laneTy lane)
  | some _, factor, code => ch% factor * code
  | none, _, _ => ch% ()

/-- The code of the sum of a tensor of lanes. -/
def Lane.sumCode {context : Ctx} {shape : Shape} :
    (lane : Option Domain) → Val context (.tensor shape (laneTy lane)) → Val context (laneTy lane)
  | some _, code => ch% sum code
  | none, _ => ch% ()

/-- A cast between moving lanes is the identity on code: both are one real. -/
def Lane.castCode {context : Ctx} :
    {source target : Option Domain} →
      source.isSome = true →
      target.isSome = true →
      Val context (laneTy source) →
      Val context (laneTy target)
  | some _, some _, _, _, code => code
  | none, _, lane, _, _ => nomatch lane
  | some _, none, _, lane, _ => nomatch lane

/-- A code with zero at every real leaf and the left tag at every sum. Over a
sum-free type it is the code of the zero fiber at every value. -/
def zeroCode {context : Ctx} : (ty : Ty) → Val context (fiberTy ty)
  | .real domain => Lane.zeroCode domain.dualPrimal
  | .product left right => ch% (zeroCode left, zeroCode right)
  | .sum left _ => ch% inl (zeroCode left)
  | .tensor _ element => ch% ⟨_ ↦ zeroCode element⟩
  | .unit | .bool | .atom | .nat | .index _ | .arrow _ _ | .data _ _ _ | .thunk _ _ => ch% ()

/-- The code of the zero fiber at the value `point` gives: zero at every real
leaf, and the tag `point` has at every sum. -/
def zeroAt {context : Ctx} : (ty : Ty) → Val context ty → Val context (fiberTy ty)
  | .real domain, _ => Lane.zeroCode domain.dualPrimal
  | .product left right, point => ch% (zeroAt left point.1, zeroAt right point.2)
  | .sum left right, point =>
      ch% match point with
        | inl payload => inl (zeroAt left payload)
        | inr payload => inr (zeroAt right payload)
  | .tensor _ element, point => ch% ⟨i ↦ zeroAt element point[i]⟩
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _ | .arrow _ _, _
  | .data _ _ _, _ | .thunk _ _, _ => ch% ()

/-- Add two codes at one value, leaf by leaf. Where the tags differ, which no
two codes at one value do, it keeps the first. -/
def addOf {context : Ctx} :
    (ty : Ty) → Val context (fiberTy ty) → Val context (fiberTy ty) → Val context (fiberTy ty)
  | .real domain, left, right => Lane.addCode domain.dualPrimal left right
  | .product first second, left, right =>
      ch% (addOf first left.1 right.1,
        addOf second left.2 right.2)
  | .sum first second, left, right =>
      ch% match left with
        | inl leftPayload => match right with
          | inl rightPayload => inl (addOf first leftPayload rightPayload)
          | inr rightPayload => inl leftPayload
        | inr leftPayload => match right with
          | inl rightPayload => inr leftPayload
          | inr rightPayload => inr (addOf second leftPayload rightPayload)
  | .tensor _ element, left, right =>
      ch% ⟨i ↦ addOf element left[i] right[i]⟩
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .data _ _ _, _, _ | .thunk _ _, _, _ => ch% ()

/-- Scale a code by a real, leaf by leaf. -/
def scaleOf {context : Ctx} :
    (ty : Ty) → Val context (.real .all) → Val context (fiberTy ty) → Val context (fiberTy ty)
  | .real domain, factor, code => Lane.scaleCode domain.dualPrimal factor code
  | .product left right, factor, code =>
      ch% (scaleOf left factor code.1, scaleOf right factor code.2)
  | .sum left right, factor, code =>
      ch% match code with
        | inl payload => inl (scaleOf left factor payload)
        | inr payload => inr (scaleOf right factor payload)
  | .tensor _ element, factor, code =>
      ch% ⟨i ↦ scaleOf element factor code[i]⟩
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .data _ _ _, _, _ | .thunk _ _, _, _ => ch% ()

/-- Add a tensor's lanes into one code, leaf by leaf. A real leaf reduces; a
product or a tensor sums each component. -/
def laneSumOf {context : Ctx} {shape : Shape} :
    (ty : Ty) → Val context (.tensor shape (fiberTy ty)) → Val context (fiberTy ty)
  | .real domain, code => Lane.sumCode domain.dualPrimal code
  | .product left right, code =>
      ch% (laneSumOf left ⟨(i : Fin shape) ↦ code[i].1⟩,
        laneSumOf right ⟨(i : Fin shape) ↦ code[i].2⟩)
  | .tensor _ element, code =>
      ch% ⟨outer ↦ laneSumOf element ⟨(inner : Fin shape) ↦ code[inner][outer]⟩⟩
  | .sum left right, _ => zeroCode (.sum left right)
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _ | .arrow _ _, _
  | .data _ _ _, _ | .thunk _ _, _ => ch% ()

/-- A cast between real leaves is the identity on code: both are one real. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.RealLeaf.cast {context : Ctx} :
    {source target : Ty} →
      RealLeaf source →
      RealLeaf target →
      Val context (fiberTy source) →
      Val context (fiberTy target)
  | _, _, .real sourceLane, .real targetLane, code => Lane.castCode sourceLane targetLane code

/-! ### Evaluation of the constructors -/

theorem var_eval {context : Ctx} {ty : Ty} (index : Var context ty)
    (pure : Pure (Phrase.var index : Val context ty)) (environment : Env base context) :
    (Phrase.var index : Val context ty).eval base pure environment =
      index.get base environment := by
  simp only [phrase_eval]

theorem rat_eval {context : Ctx} (domain : Domain) (value : RatIn domain)
    (pure : Pure (Phrase.rat domain value : Val context (.real domain)))
    (environment : Env base context) :
    (Phrase.rat domain value : Val context (.real domain)).eval base pure environment =
      LiteralForm.denote base (LiteralForm.real (place := .top) domain) value := by
  simp only [phrase_eval]

theorem pair_eval {context : Ctx} {left right : Ty} (first : Val context left)
    (second : Val context right)
    (pure : Pure (Phrase.pair first second : Val context (.product left right)))
    (environment : Env base context) :
    (Phrase.pair first second : Val context (.product left right)).eval base pure environment =
      (first.eval base (Pure.left pure) environment,
        second.eval base (Pure.right pure) environment) := by
  simp only [phrase_eval]

theorem projectFirst_eval {context : Ctx} {left right : Ty}
    (code : Val context (.product left right))
    (pure : Pure (Phrase.projectFirst code : Val context left)) (environment : Env base context) :
    (Phrase.projectFirst code : Val context left).eval base pure environment =
      (code.eval base (Pure.right (Pure.right pure)) environment).1 := by
  simp only [phrase_eval]

theorem projectSecond_eval {context : Ctx} {left right : Ty}
    (code : Val context (.product left right))
    (pure : Pure (Phrase.projectSecond code : Val context right)) (environment : Env base context) :
    (Phrase.projectSecond code : Val context right).eval base pure environment =
      (code.eval base (Pure.right (Pure.right pure)) environment).2 := by
  simp only [phrase_eval]

theorem binary_eval {context : Ctx} {left right result : Ty} (op : BinaryOp left right result)
    (leftOperand : Val context left) (rightOperand : Val context right)
    (pure : Pure (Phrase.binary op leftOperand rightOperand : Val context result))
    (environment : Env base context) :
    (Phrase.binary op leftOperand rightOperand : Val context result).eval base pure environment =
      op.eval base (leftOperand.eval base (Pure.left pure) environment)
        (rightOperand.eval base (Pure.right pure) environment) := by
  simp only [phrase_eval]

/-- The arm of `Phrase.reduce`. In this namespace `reduce_eval` is
`Body.reduce`'s. -/
theorem reduction_eval {context : Ctx} {shape : Shape} {element : Ty} (op : Reduction)
    (numeric : Numeric element) (tensor : Val context (.tensor shape element))
    (pure : Pure (Phrase.reduce op numeric tensor : Val context element))
    (environment : Env base context) :
    (Phrase.reduce op numeric tensor : Val context element).eval base pure environment =
      base.reduce op numeric (tensor.eval base pure environment) := by
  simp only [phrase_eval]

theorem tensorIndex_eval {context : Ctx} {shape : Shape} {element : Ty}
    (tensor : Val context (.tensor shape element)) (index : Val context (.index shape))
    (pure : Pure (Phrase.tensorIndex tensor index : Val context element))
    (environment : Env base context) :
    (Phrase.tensorIndex tensor index : Val context element).eval base pure environment =
      tensor.eval base (Pure.left pure) environment
        (index.eval base (Pure.right pure) environment) := by
  simp only [phrase_eval]

theorem dotGeneral_eval {context : Ctx} {lhsShape rhsShape outShape : Shape} {element : Ty}
    (spec : DotGeneralSpec) (numeric : Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : Val context (.tensor lhsShape element))
    (rhs : Val context (.tensor rhsShape element))
    (pure : Pure (Phrase.dotGeneral spec numeric valid lhs rhs))
    (environment : Env base context) :
    (Phrase.dotGeneral spec numeric valid lhs rhs).eval base pure environment =
      base.dotGeneral spec numeric valid.down
        (lhs.eval base (Pure.left pure) environment)
        (rhs.eval base (Pure.right pure) environment) := by
  simp only [phrase_eval]

theorem scatterAdd_eval {context : Ctx} {targetShape updateShape : Shape} {element : Ty}
    (numeric : Numeric element)
    (baseTensor : Val context (.tensor targetShape element))
    (indices : Val context (.tensor updateShape (.index targetShape)))
    (updates : Val context (.tensor updateShape element))
    (pure : Pure (Phrase.scatterAdd numeric baseTensor indices updates))
    (environment : Env base context) :
    (Phrase.scatterAdd numeric baseTensor indices updates).eval base pure environment =
      base.scatterAdd numeric
        (baseTensor.eval base (Pure.left pure) environment)
        (indices.eval base (Pure.left (Pure.right pure)) environment)
        (updates.eval base (Pure.right (Pure.right pure)) environment) := by
  simp only [phrase_eval]

theorem literal_eval {context : Ctx} {ty : Ty} (form : LiteralForm .top ty)
    (value : form.Carrier) (pure : Pure (Phrase.literal form value : Val context ty))
    (environment : Env base context) :
    (Phrase.literal form value : Val context ty).eval base pure environment =
      form.denote base value := by
  simp only [phrase_eval]

/-- Build a curried literal table from an index function. -/
def curriedOfFn {entry : Type} :
    {shape : Shape} → (Shape.Index shape → entry) → Shape.Curried shape entry
  | [], f => f ()
  | _ :: _, f => fun i => curriedOfFn (fun rest => f (i, rest))

theorem curriedOfFn_apply {entry : Type} :
    {shape : Shape} → (f : Shape.Index shape → entry) → (index : Shape.Index shape) →
    Shape.Curried.apply (curriedOfFn f) index = f index
  | [], _, _ => rfl
  | _ :: _, f, (i, rest) => curriedOfFn_apply (fun r => f (i, r)) rest

/-- Widen a tensor of reals in any domain to `ℝ`, emitting zero syntax when already `.all`. -/
def widenTensorToAll {context : Ctx} {shape : Shape} :
    {domain : Domain} → Val context (.tensor shape (.real domain)) →
      Val context (.tensor shape (.real .all))
  | .all, tensor => tensor
  | .nonneg, tensor => ch% ⟨i ↦ toReal tensor[i]⟩
  | .positive, tensor => ch% ⟨i ↦ toReal tensor[i]⟩
  | .nonzero, tensor => ch% ⟨i ↦ toReal tensor[i]⟩
  | .aboveMinusOne, tensor => ch% ⟨i ↦ toReal tensor[i]⟩
  | .unitInterval, tensor => ch% ⟨i ↦ toReal tensor[i]⟩

/-- Emit `dotGeneralLeft` on `.all`-valued tensors. -/
def emitDotGeneralLeftAll {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor lhsShape (.real .all)))
    (rhs : Val context (.tensor rhsShape (.real .all))) :
    Val context (.tensor outShape (.real .all)) :=
  ch% Val.dotGeneral spec (.real .all rfl) valid input rhs

/-- Emit `dotGeneralLeftT` on `.all`-valued tensors, emitting a bare `Phrase.dotGeneral`
for canonical specs and a let-bound `Phrase.dotGeneral` plus index lookup otherwise. -/
def emitDotGeneralLeftTAll {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor outShape (.real .all)))
    (rhs : Val context (.tensor rhsShape (.real .all))) :
    Val context (.tensor lhsShape (.real .all)) :=
  if hCanon : TensorAdjoint.lhsGradIsCanonical spec lhsShape rhsShape = true then
    let validG : (TensorAdjoint.lhsGradSpec spec lhsShape rhsShape).outputShape? outShape rhsShape =
        some lhsShape :=
      (TensorAdjoint.lhsGradSpec_outputShape? spec valid).trans
        (congrArg some (TensorAdjoint.lhsGradSpec_outputShape_canonical spec valid hCanon))
    emitDotGeneralLeftAll (TensorAdjoint.lhsGradSpec spec lhsShape rhsShape) validG input rhs
  else
    let g := TensorAdjoint.lhsGradSpec spec lhsShape rhsShape
    let gOutShape := g.outputShape outShape rhsShape
    let validG := TensorAdjoint.lhsGradSpec_outputShape? spec valid
    let permutation := curriedOfFn (TensorAdjoint.lhsGradOutIdx spec valid)
    ch%
      let contracted := emitDotGeneralLeftAll g validG input rhs
      ⟨i ↦ contracted[(permutation : Fin gOutShape^lhsShape)[i]]⟩

/-- Emit `dotGeneralRight` on `.all`-valued tensors. -/
def emitDotGeneralRightAll {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor rhsShape (.real .all)))
    (lhs : Val context (.tensor lhsShape (.real .all))) :
    Val context (.tensor outShape (.real .all)) :=
  ch% Val.dotGeneral spec (.real .all rfl) valid lhs input

/-- Emit `dotGeneralRightT` on `.all`-valued tensors, emitting a bare `Phrase.dotGeneral`
for canonical or swapped-canonical specs and a let-bound `Phrase.dotGeneral` plus index lookup
otherwise. -/
def emitDotGeneralRightTAll {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor outShape (.real .all)))
    (lhs : Val context (.tensor lhsShape (.real .all))) :
    Val context (.tensor rhsShape (.real .all)) :=
  if hCanon : TensorAdjoint.rhsGradIsCanonical spec lhsShape rhsShape = true then
    let validG : (TensorAdjoint.rhsGradSpec spec lhsShape).outputShape? lhsShape outShape =
        some rhsShape :=
      (TensorAdjoint.rhsGradSpec_outputShape? spec valid).trans
        (congrArg some (TensorAdjoint.rhsGradSpec_outputShape_canonical spec valid hCanon))
    emitDotGeneralRightAll (TensorAdjoint.rhsGradSpec spec lhsShape) validG input lhs
  else if hSwap : TensorAdjoint.rhsGradSwapIsCanonical spec lhsShape rhsShape = true then
    let validG : (TensorAdjoint.rhsGradSwapSpec spec lhsShape).outputShape? outShape lhsShape =
        some rhsShape :=
      (TensorAdjoint.rhsGradSwapSpec_outputShape? spec valid).trans
        (congrArg some (TensorAdjoint.rhsGradSwapSpec_outputShape_canonical spec valid hSwap))
    emitDotGeneralLeftAll (TensorAdjoint.rhsGradSwapSpec spec lhsShape) validG input lhs
  else
    let g := TensorAdjoint.rhsGradSpec spec lhsShape
    let gOutShape := g.outputShape lhsShape outShape
    let validG := TensorAdjoint.rhsGradSpec_outputShape? spec valid
    let permutation := curriedOfFn (TensorAdjoint.rhsGradOutIdx spec valid)
    ch%
      let contracted := emitDotGeneralRightAll g validG input lhs
      ⟨i ↦ contracted[(permutation : Fin gOutShape^rhsShape)[i]]⟩

/-- Emit `scatterAddUpdates` on `.all`-valued tensors. -/
def emitScatterAddUpdatesAll {context : Ctx} {targetShape updateShape : Shape}
    (input : Var context (.tensor updateShape (.real .all)))
    (indices : Val context (.tensor updateShape (.index targetShape))) :
    Val context (.tensor targetShape (.real .all)) :=
  ch% scatterAdd (⟨_ ↦ 0⟩ : ℝ^targetShape) indices input

/-- Emit `gather` on `.all`-valued tensors. -/
def emitGatherAll {context : Ctx} {targetShape updateShape : Shape}
    (input : Var context (.tensor targetShape (.real .all)))
    (indices : Val context (.tensor updateShape (.index targetShape))) :
    Val context (.tensor updateShape (.real .all)) := ch% ⟨i ↦ input[indices[i]]⟩

/-- Domain-dispatched `dotGeneralLeft` emission for numeric domains. -/
def emitDotGeneralLeft {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    {domain : Domain} → (row : domain.numericRow = true) →
    Var context (fiberTy (.tensor lhsShape (.real domain))) →
    Val context (.tensor rhsShape (.real domain)) →
    Val context (fiberTy (.tensor outShape (.real domain)))
  | .all, _, input, rhs => emitDotGeneralLeftAll spec valid input rhs
  | .nonneg, _, input, rhs => emitDotGeneralLeftAll spec valid input (widenTensorToAll rhs)
  | .positive, row, _, _ | .nonzero, row, _, _ | .aboveMinusOne, row, _, _
  | .unitInterval, row, _, _ => nomatch row

/-- Domain-dispatched `dotGeneralLeftT` emission for numeric domains. -/
def emitDotGeneralLeftT {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    {domain : Domain} → (row : domain.numericRow = true) →
    Var context (fiberTy (.tensor outShape (.real domain))) →
    Val context (.tensor rhsShape (.real domain)) →
    Val context (fiberTy (.tensor lhsShape (.real domain)))
  | .all, _, input, rhs => emitDotGeneralLeftTAll spec valid input rhs
  | .nonneg, _, input, rhs => emitDotGeneralLeftTAll spec valid input (widenTensorToAll rhs)
  | .positive, row, _, _ | .nonzero, row, _, _ | .aboveMinusOne, row, _, _
  | .unitInterval, row, _, _ => nomatch row

/-- Domain-dispatched `dotGeneralRight` emission for numeric domains. -/
def emitDotGeneralRight {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    {domain : Domain} → (row : domain.numericRow = true) →
    Var context (fiberTy (.tensor rhsShape (.real domain))) →
    Val context (.tensor lhsShape (.real domain)) →
    Val context (fiberTy (.tensor outShape (.real domain)))
  | .all, _, input, lhs => emitDotGeneralRightAll spec valid input lhs
  | .nonneg, _, input, lhs => emitDotGeneralRightAll spec valid input (widenTensorToAll lhs)
  | .positive, row, _, _ | .nonzero, row, _, _ | .aboveMinusOne, row, _, _
  | .unitInterval, row, _, _ => nomatch row

/-- Domain-dispatched `dotGeneralRightT` emission for numeric domains. -/
def emitDotGeneralRightT {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    {domain : Domain} → (row : domain.numericRow = true) →
    Var context (fiberTy (.tensor outShape (.real domain))) →
    Val context (.tensor lhsShape (.real domain)) →
    Val context (fiberTy (.tensor rhsShape (.real domain)))
  | .all, _, input, lhs => emitDotGeneralRightTAll spec valid input lhs
  | .nonneg, _, input, lhs => emitDotGeneralRightTAll spec valid input (widenTensorToAll lhs)
  | .positive, row, _, _ | .nonzero, row, _, _ | .aboveMinusOne, row, _, _
  | .unitInterval, row, _, _ => nomatch row

/-- Domain-dispatched `scatterAddUpdates` emission for numeric domains. -/
def emitScatterAddUpdates {context : Ctx} {targetShape updateShape : Shape} :
    {domain : Domain} → (row : domain.numericRow = true) →
    Var context (fiberTy (.tensor updateShape (.real domain))) →
    Val context (.tensor updateShape (.index targetShape)) →
    Val context (fiberTy (.tensor targetShape (.real domain)))
  | .all, _, input, indices => emitScatterAddUpdatesAll input indices
  | .nonneg, _, input, indices => emitScatterAddUpdatesAll input indices
  | .positive, row, _, _ | .nonzero, row, _, _ | .aboveMinusOne, row, _, _
  | .unitInterval, row, _, _ => nomatch row

/-- Domain-dispatched `gather` emission for numeric domains. -/
def emitGather {context : Ctx} {targetShape updateShape : Shape} :
    {domain : Domain} → (row : domain.numericRow = true) →
    Var context (fiberTy (.tensor targetShape (.real domain))) →
    Val context (.tensor updateShape (.index targetShape)) →
    Val context (fiberTy (.tensor updateShape (.real domain)))
  | .all, _, input, indices => emitGatherAll input indices
  | .nonneg, _, input, indices => emitGatherAll input indices
  | .positive, row, _, _ | .nonzero, row, _, _ | .aboveMinusOne, row, _, _
  | .unitInterval, row, _, _ => nomatch row

/-! ### Reads of components -/

/-- The first component of a pair point, read through the pair's read. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.PointReads.first {context : Ctx} {left right : Ty}
    {point : Env base context → (Ty.product left right).denote base} :
    PointReads point → PointReads (fun tape => (point tape).1)
  | .inl free => .inl (SumFree.left free)
  | .inr ⟨read, realizes⟩ =>
      have total := Phrase.admitted_total read.value read.pure
      .inr
        ⟨⟨ch% read.value.1,
            Meaning.Space.ValueMeasurable.both (Pure.left total)
              (Meaning.Space.ValueMeasurable.both (Pure.right total) read.pure)⟩,
          fun tape => (projectFirst_eval _ _ tape).trans (congrArg Prod.fst (realizes tape))⟩

/-- The second component of a pair point, read through the pair's read. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.PointReads.second {context : Ctx} {left right : Ty}
    {point : Env base context → (Ty.product left right).denote base} :
    PointReads point → PointReads (fun tape => (point tape).2)
  | .inl free => .inl (SumFree.right free)
  | .inr ⟨read, realizes⟩ =>
      have total := Phrase.admitted_total read.value read.pure
      .inr
        ⟨⟨ch% read.value.2,
            Meaning.Space.ValueMeasurable.both (Pure.left total)
              (Meaning.Space.ValueMeasurable.both (Pure.right total) read.pure)⟩,
          fun tape => (projectSecond_eval _ _ tape).trans (congrArg Prod.snd (realizes tape))⟩

/-- The code of the zero fiber at a point, from its reads, over a context the
tape renames into. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.PointReads.zero {tapeContext context : Ctx} {ty : Ty}
    {point : Env base tapeContext → ty.denote base} :
    PointReads point → Renaming tapeContext context → Val context (fiberTy ty)
  | .inl _, _ => zeroCode ty
  | .inr ⟨read, _⟩, rename => zeroAt ty (read.value.rename rename)

/-- The code of the zero fiber at a tensor point's lane, the head of the
context. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.PointReads.zeroLane {tapeContext context : Ctx}
    {shape : Shape} {element : Ty}
    {point : Env base tapeContext → (Ty.tensor shape element).denote base} :
    PointReads point →
      Renaming tapeContext context →
      Val (.index shape :: context) (fiberTy element)
  | .inl _, _ => zeroCode element
  | .inr ⟨read, _⟩, rename =>
      let entries := read.value.rename rename
      ch% lane ⊢ zeroAt element entries[lane]

/-- Emit `Lin.write`: uses `Phrase.scatterAdd` onto a zero tensor for moving real leaves
(`O(1)` sparse update instead of a full-shape `tabulate` scan) and falls back to `tabulate`
for compound or non-moving elements. -/
def emitWrite {tapeContext context : Ctx} {shape : Shape}
    {element : Ty} {point : Env base tapeContext → (Ty.tensor shape element).denote base}
    (index : TapeRead tapeContext (.index shape))
    (reads : PointReads point) (rename : Renaming tapeContext context)
    (input : Var context (fiberTy element)) : Val context (fiberTy (.tensor shape element)) :=
  match element, point, reads, input with
  | .real .all, _, _, input
  | .real .nonneg, _, _, input
  | .real .positive, _, _, input
  | .real .nonzero, _, _, input
  | .real .aboveMinusOne, _, _, input =>
      let target := index.value.rename rename
      ch% scatterAdd (⟨_ ↦ 0⟩ : ℝ^shape) (⟨_ ↦ target⟩ : Fin shape^([])) (⟨_ ↦ input⟩ : ℝ^([]))
  | .real .unitInterval, _, _, _ =>
      ch% ⟨_ ↦ ()⟩
  | .unit, _, reads, input | .bool, _, reads, input | .atom, _, reads, input
  | .nat, _, reads, input | .index _, _, reads, input | .product _ _, _, reads, input
  | .sum _ _, _, reads, input | .tensor _ _, _, reads, input | .arrow _ _, _, reads, input
  | .data _ _ _, _, reads, input | .thunk _ _, _, reads, input =>
      let target := index.value.rename rename
      ch% ⟨i ↦ if target == i then input else PointReads.zeroLane reads rename⟩

/-! ### Reads of children

Inside the match that emits a node, a select's or a fold's reads do not unfold
to their parts, so these name the parts over the node's own variables. A
select's reads do not project even here, so they are taken apart by a match. -/

/-- A select's reads on its true branch. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.Reads.onTrue {context : Ctx} {source target : Ty}
    {condition : TapeRead context .bool}
    {sourceTrue sourceFalse : Env base context → source.denote base}
    {targetTrue targetFalse : Env base context → target.denote base}
    {onTrue : Lin context source sourceTrue target targetTrue}
    {onFalse : Lin context source sourceFalse target targetFalse}
    (reads : (Lin.select condition onTrue onFalse).Reads) : onTrue.Reads :=
  match reads with
  | ⟨_, trueReads, _⟩ => trueReads

/-- A select's reads on its false branch. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.Reads.onFalse {context : Ctx} {source target : Ty}
    {condition : TapeRead context .bool}
    {sourceTrue sourceFalse : Env base context → source.denote base}
    {targetTrue targetFalse : Env base context → target.denote base}
    {onTrue : Lin context source sourceTrue target targetTrue}
    {onFalse : Lin context source sourceFalse target targetFalse}
    (reads : (Lin.select condition onTrue onFalse).Reads) : onFalse.Reads :=
  match reads with
  | ⟨_, _, falseReads⟩ => falseReads

/-- A forward fold's reads on its step. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.Reads.forwardStep {context : Ctx}
    {element accumulator captured : Ty} {free : SumFree accumulator}
    {list : TapeRead context (.list element)}
    {initial final : Env base context → accumulator.denote base}
    {capturedPoint : Env base context → captured.denote base}
    {before after : Env base (element :: context) → accumulator.denote base}
    {step : Lin (element :: context) (.product accumulator captured)
      (fun env => (before env, capturedPoint env.2)) accumulator after}
    (reads : (Lin.foldForward (initial := initial) (final := final) free list step).Reads) :
    step.Reads :=
  reads.2

/-- A reverse fold's reads on its step. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.Reads.reverseStep {context : Ctx}
    {element accumulator captured : Ty} {free : SumFree accumulator}
    {list : TapeRead context (.list element)}
    {initial final : Env base context → accumulator.denote base}
    {capturedPoint : Env base context → captured.denote base}
    {before after : Env base (element :: context) → accumulator.denote base}
    {step : Lin (element :: context) accumulator after (.product accumulator captured)
      (fun env => (before env, capturedPoint env.2))}
    (reads : (Lin.foldReverse (initial := initial) (final := final) free list step).Reads) :
    step.Reads :=
  reads.2

/-- A reverse fold's read of the captured point, for the empty list's zero. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.Reads.reverseCaptured {context : Ctx}
    {element accumulator captured : Ty} {free : SumFree accumulator}
    {list : TapeRead context (.list element)}
    {initial final : Env base context → accumulator.denote base}
    {capturedPoint : Env base context → captured.denote base}
    {before after : Env base (element :: context) → accumulator.denote base}
    {step : Lin (element :: context) accumulator after (.product accumulator captured)
      (fun env => (before env, capturedPoint env.2))}
    (reads : (Lin.foldReverse (initial := initial) (final := final) free list step).Reads) :
    PointReads capturedPoint :=
  reads.1.2.second

/-! ### Emission -/

/-- The code of a program over a context the tape renames into, with the input
fiber's code at a variable. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emit :
    {tapeContext : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base tapeContext → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base tapeContext → target.denote base} →
      (program : Lin tapeContext source sourcePoint target targetPoint) →
      program.Reads →
      {context : Ctx} →
      Renaming tapeContext context →
      Var context (fiberTy source) →
      Val context (fiberTy target)
  | _, _, _, _, _, .id, _, _, _, input => ch% input
  | _, _, _, _, _, .zero, reads, _, rename, _ => reads.2.zero rename
  | _, _, _, target, _, .add left right, reads, _, rename, input =>
      let rightRename : Renaming _ _ := Renaming.skip _ rename
      ch% let leftResult := left.emit reads.2.1 rename input
          let rightResult := right.emit reads.2.2 rightRename input.tail
          addOf target leftResult rightResult
  | _, _, _, _, _, .compose outer inner, reads, _, rename, input =>
      let outerRename : Renaming _ _ := Renaming.skip _ rename
      ch% let intermediate := inner.emit reads.2.2 rename input
          outer.emit reads.2.1 outerRename intermediate
  | _, _, _, _, _, .transport _, _, _, _, input => ch% input
  | _, _, _, _, _, .leaf sourceLeaf targetLeaf, _, _, _, input =>
      ch% sourceLeaf.cast targetLeaf input
  | _, _, _, target, _, .scale coefficient, _, _, rename, input =>
      ch% let factor := coefficient.value.rename rename
          scaleOf target factor input
  | _, _, _, _, _, .pair left right, reads, _, rename, input =>
      ch% (left.emit reads.2.1 rename input, right.emit reads.2.2 rename input)
  | _, _, _, target, _, .unpair left right, reads, _, rename, input =>
      let firstRename : Renaming _ _ := Renaming.skip _ rename
      let secondRename : Renaming _ _ := Renaming.skip _ (Renaming.skip _ rename)
      ch% let leftResult := (let component := input.1; left.emit reads.2.1 firstRename component)
          let rightResult := (let component := input.2;
            right.emit reads.2.2 secondRename component)
          addOf target leftResult rightResult
  | _, .product _ _, _, _, _, .fst, _, _, _, input =>
      ch% input.1
  | _, .product _ _, _, _, _, .snd, _, _, _, input =>
      ch% input.2
  | _, _, _, .product _ _, _, .injectFirst, reads, _, rename, input =>
      ch% (input, reads.2.second.zero rename)
  | _, _, _, .product _ _, _, .injectSecond, reads, _, rename, input =>
      ch% (reads.2.first.zero rename, input)
  | _, .tensor _ _, _, _, _, .lane index, _, _, rename, input =>
      ch% input[index.value.rename rename]
  | _, _, _, _, _, @Lin.write _ shape _ _ index, reads, _, rename, input =>
      emitWrite index reads.2 rename input
  | _, _, _, _, _, @Lin.sum _ shape element _ _ _, _, _, _, input =>
      ch% laneSumOf element input
  | _, _, _, _, _, @Lin.broadcast _ shape element _ _ _, _, _, _, input =>
      ch% ⟨_ ↦ input⟩
  | _, _, _, _, _, @Lin.map _ shape source target _ _ body, reads, _, rename, input =>
      let bodyRename : Renaming _ _ := Renaming.skip _ (Renaming.lift rename)
      ch% tabulate fun lane =>
        let element := input[lane]
        body.emit reads.2 bodyRename element
  | _, _, _, _, _, .case tag onLeft onRight, reads, _, rename, input =>
      let leftRename : Renaming _ _ := Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))
      let rightRename : Renaming _ _ := Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))
      ch% match tag.value.rename rename with
        | inl recorded => match input.1 with
          | inl payload =>
              let combined := (payload, input.2)
              onLeft.emit reads.2.1 leftRename combined
          | inr payload => zeroCode _
        | inr recorded => match input.1 with
          | inl payload => zeroCode _
          | inr payload =>
              let combined := (payload, input.2)
              onRight.emit reads.2.2 rightRename combined
  | _, _, _, _, _, .cocase tag onLeft onRight, reads, _, rename, input =>
      let leftRename : Renaming _ _ := Renaming.lift rename
      let rightRename : Renaming _ _ := Renaming.lift rename
      ch% match tag.value.rename rename with
        | inl recorded =>
            let result := onLeft.emit reads.2.1 leftRename input.tail
            (inl result.1, result.2)
        | inr recorded =>
            let result := onRight.emit reads.2.2 rightRename input.tail
            (inr result.1, result.2)
  | _, _, _, _, _, .select condition onTrue onFalse, reads, _, rename, input =>
      ch% if condition.value.rename rename then onTrue.emit reads.onTrue rename input
        else onFalse.emit reads.onFalse rename input
  | _, _, _, _, _, .foldForward _ list step, reads, _, rename, input =>
      let stepRename : Renaming _ _ := Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))
      ch% foldr
        (fun item accumulator =>
          let combined := (accumulator, input.2)
          step.emit reads.forwardStep stepRename combined)
        input.1 (list.value.rename rename)
  | _, _, _, _, _, @Lin.foldReverse _ _ accumulator captured _ list _ _ _ _ _ step, reads, context,
      rename, input =>
      let stepRename : Renaming _ _ := Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))
      let capturedZero := reads.reverseCaptured.zero rename
      let initial : Val context
          (.arrow (fiberTy accumulator) (fiberTy (.product accumulator captured))) :=
        ch% fun current => (current, capturedZero)
      ch% (foldr
        (fun item continuation current =>
          let advanced := step.emit reads.reverseStep stepRename current
          let result := continuation advanced.1
          (result.1, addOf captured result.2 advanced.2))
        initial (list.value.rename rename)) input
  | _, _, _, _, _, .withLocal localVal body, reads, _, rename, input =>
      letIn (localVal.value.rename rename)
        (body.emit reads.2 (Renaming.lift rename) input.tail)
  | _, _, _, _, _, .rebind r body, reads, _, rename, input =>
      body.emit reads.2 (fun v => rename (r v)) input
  | _, _, _, _, _, .dotGeneralLeft spec valid row rhs, _, _, rename, input =>
      emitDotGeneralLeft spec valid row input (rhs.value.rename rename)
  | _, _, _, _, _, .dotGeneralLeftT spec valid row rhs, _, _, rename, input =>
      emitDotGeneralLeftT spec valid row input (rhs.value.rename rename)
  | _, _, _, _, _, .dotGeneralRight spec valid row lhs, _, _, rename, input =>
      emitDotGeneralRight spec valid row input (lhs.value.rename rename)
  | _, _, _, _, _, .dotGeneralRightT spec valid row lhs, _, _, rename, input =>
      emitDotGeneralRightT spec valid row input (lhs.value.rename rename)
  | _, _, _, _, _, @Lin.scatterAddUpdates _ _ _ _ row indices _ _, _, _, rename, input =>
      emitScatterAddUpdates row input (indices.value.rename rename)
  | _, _, _, _, _, @Lin.gather _ _ _ _ row indices _ _, _, _, rename, input =>
      emitGather row input (indices.value.rename rename)

/-- A program with its reads as a Church value over the input fiber's code and
the tape. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.toPhrase {context : Ctx} {source : Ty}
    {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (reads : program.Reads) :
    Val (fiberTy source :: context) (fiberTy target) :=
  ch% input ⊢ program.emit reads (Renaming.weaken _) input

/-! ### Purity -/

private theorem pure_rename {source target : Ctx} {ty : Ty} {value : Val source ty}
    (pure : Pure value) (rename : Renaming source target) : Pure (value.rename rename) :=
  (Phrase.admitted_rename value rename).trans pure

private theorem pure_weaken {context : Ctx} {ty : Ty} {value : Val context ty} (pure : Pure value)
    (bound : Ty) : Pure (value.weaken bound) :=
  pure_rename pure (Renaming.weaken bound)

private theorem letIn_pure {context : Ctx} {bound result : Ty} {value : Val context bound}
    {body : Val (bound :: context) result} (valuePure : Pure value) (bodyPure : Pure body) :
    Pure (letIn value body) :=
  both
    (both (Phrase.admitted_total value valuePure)
      (both (Phrase.admitted_total body bodyPure) bodyPure))
    valuePure

private theorem first_pure {context : Ctx} {left right : Ty}
    {code : Val context (fiberTy (.product left right))} (pure : Pure code) :
    Pure (Phrase.projectFirst code : Val context (fiberTy left)) :=
  both (fiberTy_total left) (both (fiberTy_total right) pure)

private theorem second_pure {context : Ctx} {left right : Ty}
    {code : Val context (fiberTy (.product left right))} (pure : Pure code) :
    Pure (Phrase.projectSecond code : Val context (fiberTy right)) :=
  both (fiberTy_total left) (both (fiberTy_total right) pure)

theorem Lane.zeroCode_pure {context : Ctx} :
    (lane : Option Domain) → Pure (Lane.zeroCode (context := context) lane)
  | some _ | none => rfl

theorem Lane.addCode_pure {context : Ctx} :
    (lane : Option Domain) →
      (left right : Val context (laneTy lane)) →
      Pure left →
      Pure right →
      Pure (Lane.addCode lane left right)
  | some _, _, _, leftPure, rightPure => both leftPure rightPure
  | none, _, _, _, _ => rfl

theorem Lane.scaleCode_pure {context : Ctx} :
    (lane : Option Domain) →
      (factor : Val context (.real .all)) →
      (code : Val context (laneTy lane)) →
      Pure factor →
      Pure code →
      Pure (Lane.scaleCode lane factor code)
  | some _, _, _, factorPure, codePure => both factorPure codePure
  | none, _, _, _, _ => rfl

theorem Lane.sumCode_pure {context : Ctx} {shape : Shape} :
    (lane : Option Domain) →
      (code : Val context (.tensor shape (laneTy lane))) →
      Pure code →
      Pure (Lane.sumCode lane code)
  | some _, _, pure => pure
  | none, _, _ => rfl

theorem Lane.castCode_pure {context : Ctx} :
    {source target : Option Domain} →
      (sourceLane : source.isSome = true) →
      (targetLane : target.isSome = true) →
      (code : Val context (laneTy source)) →
      Pure code →
      Pure (Lane.castCode sourceLane targetLane code)
  | some _, some _, _, _, _, pure => pure
  | none, _, lane, _, _, _ => nomatch lane
  | some _, none, _, lane, _, _ => nomatch lane

theorem zeroCode_pure {context : Ctx} : (ty : Ty) → Pure (zeroCode (context := context) ty)
  | .real domain => Lane.zeroCode_pure domain.dualPrimal
  | .product left right => both (zeroCode_pure left) (zeroCode_pure right)
  | .sum left right => both (fiberTy_total left) (both (fiberTy_total right) (zeroCode_pure left))
  | .tensor _ element => zeroCode_pure element
  | .unit | .bool | .atom | .nat | .index _ | .arrow _ _ | .data _ _ _ | .thunk _ _ => rfl

theorem zeroAt_pure {context : Ctx} :
    (ty : Ty) → (point : Val context ty) → Pure point → Pure (zeroAt ty point)
  | .real domain, _, _ => Lane.zeroCode_pure domain.dualPrimal
  | .product left right, point, pure =>
      have total := Phrase.admitted_total point pure
      both
        (zeroAt_pure left (.projectFirst point)
          (both (Pure.left total) (both (Pure.right total) pure)))
        (zeroAt_pure right (.projectSecond point)
          (both (Pure.left total) (both (Pure.right total) pure)))
  | .sum left right, point, pure =>
      have total := Phrase.admitted_total point pure
      both pure
        (both
          (both (fiberTy_total left)
            (both (fiberTy_total right) (zeroAt_pure left (.var .head) (Pure.left total))))
          (both (fiberTy_total left)
            (both (fiberTy_total right) (zeroAt_pure right (.var .head) (Pure.right total)))))
  | .tensor shape element, point, pure =>
      zeroAt_pure element (.tensorIndex (point.weaken (.index shape)) (.var .head))
        (both (pure_weaken pure _) rfl)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .data _ _ _, _, _ | .thunk _ _, _, _ => rfl

theorem addOf_pure {context : Ctx} :
    (ty : Ty) →
      (left right : Val context (fiberTy ty)) →
      Pure left →
      Pure right →
      Pure (addOf ty left right)
  | .real domain, left, right, leftPure, rightPure =>
      Lane.addCode_pure domain.dualPrimal left right leftPure rightPure
  | .product first second, left, right, leftPure, rightPure =>
      both
        (addOf_pure first (.projectFirst left) (.projectFirst right) (first_pure leftPure)
          (first_pure rightPure))
        (addOf_pure second (.projectSecond left) (.projectSecond right) (second_pure leftPure)
          (second_pure rightPure))
  | .sum first second, _, _, leftPure, rightPure =>
      both leftPure
        (both
          (both (pure_weaken rightPure _)
            (both
              (both (fiberTy_total first)
                (both (fiberTy_total second)
                  (addOf_pure first (.var (.tail .head)) (.var .head) (fiberTy_total first)
                    (fiberTy_total first))))
              (both (fiberTy_total first) (both (fiberTy_total second) (fiberTy_total first)))))
          (both (pure_weaken rightPure _)
            (both (both (fiberTy_total first) (both (fiberTy_total second) (fiberTy_total second)))
              (both (fiberTy_total first)
                (both (fiberTy_total second)
                  (addOf_pure second (.var (.tail .head)) (.var .head) (fiberTy_total second)
                    (fiberTy_total second)))))))
  | .tensor shape element, left, right, leftPure, rightPure =>
      addOf_pure element (.tensorIndex (left.weaken (.index shape)) (.var .head))
        (.tensorIndex (right.weaken (.index shape)) (.var .head))
        (both (pure_weaken leftPure _) rfl) (both (pure_weaken rightPure _) rfl)
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _ | .data _ _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ => rfl

theorem scaleOf_pure {context : Ctx} :
    (ty : Ty) →
      (factor : Val context (.real .all)) →
      (code : Val context (fiberTy ty)) →
      Pure factor →
      Pure code →
      Pure (scaleOf ty factor code)
  | .real domain, factor, code, factorPure, codePure =>
      Lane.scaleCode_pure domain.dualPrimal factor code factorPure codePure
  | .product left right, factor, code, factorPure, codePure =>
      both (scaleOf_pure left factor (.projectFirst code) factorPure (first_pure codePure))
        (scaleOf_pure right factor (.projectSecond code) factorPure (second_pure codePure))
  | .sum left right, factor, _, factorPure, codePure =>
      both codePure
        (both
          (both (fiberTy_total left)
            (both (fiberTy_total right)
              (scaleOf_pure left (factor.weaken (fiberTy left)) (.var .head)
                (pure_weaken factorPure _) (fiberTy_total left))))
          (both (fiberTy_total left)
            (both (fiberTy_total right)
              (scaleOf_pure right (factor.weaken (fiberTy right)) (.var .head)
                (pure_weaken factorPure _) (fiberTy_total right)))))
  | .tensor shape element, factor, code, factorPure, codePure =>
      scaleOf_pure element (factor.weaken (.index shape))
        (.tensorIndex (code.weaken (.index shape)) (.var .head)) (pure_weaken factorPure _)
        (both (pure_weaken codePure _) rfl)
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _ | .data _ _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ => rfl

theorem laneSumOf_pure {context : Ctx} {shape : Shape} :
    (ty : Ty) →
      (code : Val context (.tensor shape (fiberTy ty))) →
      Pure code →
      Pure (laneSumOf ty code)
  | .real domain, code, pure => Lane.sumCode_pure domain.dualPrimal code pure
  | .product left right, code, pure =>
      both
        (laneSumOf_pure left
          (.tabulate (.projectFirst (.tensorIndex (code.weaken (.index shape)) (.var .head))))
          (first_pure (both (pure_weaken pure _) rfl)))
        (laneSumOf_pure right
          (.tabulate (.projectSecond (.tensorIndex (code.weaken (.index shape)) (.var .head))))
          (second_pure (both (pure_weaken pure _) rfl)))
  | .tensor inner element, code, pure =>
      laneSumOf_pure (context := .index inner :: context) (shape := shape) element
        (ch% outer ⊢ ⟨lane ↦ code[lane][outer]⟩)
        (both (both (pure_rename pure (Renaming.skip _ (Renaming.weaken _))) rfl) rfl)
  | .sum left right, _, _ => zeroCode_pure (.sum left right)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .data _ _ _, _, _ | .thunk _ _, _, _ => rfl

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.RealLeaf.cast_pure {context : Ctx} {source target : Ty}
    (sourceLeaf : RealLeaf source) (targetLeaf : RealLeaf target)
    (code : Val context (fiberTy source)) (pure : Pure code) :
    Pure (sourceLeaf.cast targetLeaf code) := by
  cases sourceLeaf with
  | real sourceLane =>
      cases targetLeaf with
      | real targetLane => exact Lane.castCode_pure sourceLane targetLane code pure

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.PointReads.zero_pure {tapeContext context : Ctx}
    {ty : Ty} {point : Env base tapeContext → ty.denote base} :
    (reads : PointReads point) →
      (rename : Renaming tapeContext context) →
      Pure (PointReads.zero reads rename)
  | .inl _, _ => zeroCode_pure ty
  | .inr ⟨read, _⟩, rename =>
      zeroAt_pure ty (read.value.rename rename) (pure_rename read.pure rename)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.PointReads.zeroLane_pure {tapeContext context : Ctx}
    {shape : Shape} {element : Ty}
    {point : Env base tapeContext → (Ty.tensor shape element).denote base} :
    (reads : PointReads point) →
      (rename : Renaming tapeContext context) →
      Pure (PointReads.zeroLane reads rename)
  | .inl _, _ => zeroCode_pure element
  | .inr ⟨read, _⟩, rename =>
      zeroAt_pure element
        (.tensorIndex ((read.value.rename rename).weaken (.index shape)) (.var .head))
        (both (pure_weaken (pure_rename read.pure rename) _) rfl)

theorem widenTensorToAll_pure {context : Ctx} {shape : Shape} :
    {domain : Domain} → {tensor : Val context (.tensor shape (.real domain))} →
    Pure tensor → Pure (widenTensorToAll tensor)
  | .all, _, pure => pure
  | .nonneg, _, pure | .positive, _, pure | .nonzero, _, pure
  | .aboveMinusOne, _, pure | .unitInterval, _, pure => both (pure_weaken pure _) rfl

theorem emitWrite_pure {tapeContext context : Ctx} {shape : Shape}
    {element : Ty} {point : Env base tapeContext → (Ty.tensor shape element).denote base}
    (index : TapeRead tapeContext (.index shape))
    (reads : PointReads point) (rename : Renaming tapeContext context)
    (input : Var context (fiberTy element)) :
    Pure (emitWrite index reads rename input) := by
  cases element with
  | real domain =>
      cases domain with
      | unitInterval => exact rfl
      | all | nonneg | positive | nonzero | aboveMinusOne =>
          exact both rfl (both (pure_weaken (pure_rename index.pure rename) _) rfl)
  | unit | bool | atom | nat | index _ | product _ _ | sum _ _ | tensor _ _ | arrow _ _
  | data _ _ _ | thunk _ _ =>
      exact both (both (pure_weaken (pure_rename index.pure rename) _) rfl)
        (both (fiberTy_total _) (PointReads.zeroLane_pure reads rename))

theorem emitDotGeneralLeftAll_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor lhsShape (.real .all)))
    {rhs : Val context (.tensor rhsShape (.real .all))} (rhsPure : Pure rhs) :
    Pure (emitDotGeneralLeftAll spec valid input rhs) :=
  both rfl rhsPure

theorem emitDotGeneralLeftTAll_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor outShape (.real .all)))
    {rhs : Val context (.tensor rhsShape (.real .all))} (rhsPure : Pure rhs) :
    Pure (emitDotGeneralLeftTAll spec valid input rhs) := by
  unfold emitDotGeneralLeftTAll
  split
  · exact both rfl rhsPure
  · exact letIn_pure (both rfl rhsPure) (both rfl (both rfl rfl))

theorem emitDotGeneralRightAll_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor rhsShape (.real .all)))
    {lhs : Val context (.tensor lhsShape (.real .all))} (lhsPure : Pure lhs) :
    Pure (emitDotGeneralRightAll spec valid input lhs) :=
  both lhsPure rfl

theorem emitDotGeneralRightTAll_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor outShape (.real .all)))
    {lhs : Val context (.tensor lhsShape (.real .all))} (lhsPure : Pure lhs) :
    Pure (emitDotGeneralRightTAll spec valid input lhs) := by
  unfold emitDotGeneralRightTAll
  split
  · exact both lhsPure rfl
  · split
    · exact both rfl lhsPure
    · exact letIn_pure (both lhsPure rfl) (both rfl (both rfl rfl))

theorem emitScatterAddUpdatesAll_pure {context : Ctx} {targetShape updateShape : Shape}
    (input : Var context (.tensor updateShape (.real .all)))
    {indices : Val context (.tensor updateShape (.index targetShape))} (indicesPure : Pure indices) :
    Pure (emitScatterAddUpdatesAll input indices) :=
  both rfl (both indicesPure rfl)

theorem emitGatherAll_pure {context : Ctx} {targetShape updateShape : Shape}
    (input : Var context (.tensor targetShape (.real .all)))
    {indices : Val context (.tensor updateShape (.index targetShape))} (indicesPure : Pure indices) :
    Pure (emitGatherAll input indices) :=
  both (pure_weaken indicesPure _) rfl

theorem emitDotGeneralLeft_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    {domain : Domain} → (row : domain.numericRow = true) →
    (input : Var context (fiberTy (.tensor lhsShape (.real domain)))) →
    {rhs : Val context (.tensor rhsShape (.real domain))} → Pure rhs →
    Pure (emitDotGeneralLeft spec valid row input rhs)
  | .all, _, input, _, rhsPure => emitDotGeneralLeftAll_pure spec valid input rhsPure
  | .nonneg, _, input, _, rhsPure =>
      emitDotGeneralLeftAll_pure spec valid input (widenTensorToAll_pure rhsPure)
  | .positive, row, _, _, _ | .nonzero, row, _, _, _ | .aboveMinusOne, row, _, _, _
  | .unitInterval, row, _, _, _ => nomatch row

theorem emitDotGeneralLeftT_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    {domain : Domain} → (row : domain.numericRow = true) →
    (input : Var context (fiberTy (.tensor outShape (.real domain)))) →
    {rhs : Val context (.tensor rhsShape (.real domain))} → Pure rhs →
    Pure (emitDotGeneralLeftT spec valid row input rhs)
  | .all, _, input, _, rhsPure => emitDotGeneralLeftTAll_pure spec valid input rhsPure
  | .nonneg, _, input, _, rhsPure =>
      emitDotGeneralLeftTAll_pure spec valid input (widenTensorToAll_pure rhsPure)
  | .positive, row, _, _, _ | .nonzero, row, _, _, _ | .aboveMinusOne, row, _, _, _
  | .unitInterval, row, _, _, _ => nomatch row

theorem emitDotGeneralRight_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    {domain : Domain} → (row : domain.numericRow = true) →
    (input : Var context (fiberTy (.tensor rhsShape (.real domain)))) →
    {lhs : Val context (.tensor lhsShape (.real domain))} → Pure lhs →
    Pure (emitDotGeneralRight spec valid row input lhs)
  | .all, _, input, _, lhsPure => emitDotGeneralRightAll_pure spec valid input lhsPure
  | .nonneg, _, input, _, lhsPure =>
      emitDotGeneralRightAll_pure spec valid input (widenTensorToAll_pure lhsPure)
  | .positive, row, _, _, _ | .nonzero, row, _, _, _ | .aboveMinusOne, row, _, _, _
  | .unitInterval, row, _, _, _ => nomatch row

theorem emitDotGeneralRightT_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    {domain : Domain} → (row : domain.numericRow = true) →
    (input : Var context (fiberTy (.tensor outShape (.real domain)))) →
    {lhs : Val context (.tensor lhsShape (.real domain))} → Pure lhs →
    Pure (emitDotGeneralRightT spec valid row input lhs)
  | .all, _, input, _, lhsPure => emitDotGeneralRightTAll_pure spec valid input lhsPure
  | .nonneg, _, input, _, lhsPure =>
      emitDotGeneralRightTAll_pure spec valid input (widenTensorToAll_pure lhsPure)
  | .positive, row, _, _, _ | .nonzero, row, _, _, _ | .aboveMinusOne, row, _, _, _
  | .unitInterval, row, _, _, _ => nomatch row

theorem emitScatterAddUpdates_pure {context : Ctx} {targetShape updateShape : Shape} :
    {domain : Domain} → (row : domain.numericRow = true) →
    (input : Var context (fiberTy (.tensor updateShape (.real domain)))) →
    {indices : Val context (.tensor updateShape (.index targetShape))} → Pure indices →
    Pure (emitScatterAddUpdates row input indices)
  | .all, _, input, _, indicesPure => emitScatterAddUpdatesAll_pure input indicesPure
  | .nonneg, _, input, _, indicesPure => emitScatterAddUpdatesAll_pure input indicesPure
  | .positive, row, _, _, _ | .nonzero, row, _, _, _ | .aboveMinusOne, row, _, _, _
  | .unitInterval, row, _, _, _ => nomatch row

theorem emitGather_pure {context : Ctx} {targetShape updateShape : Shape} :
    {domain : Domain} → (row : domain.numericRow = true) →
    (input : Var context (fiberTy (.tensor targetShape (.real domain)))) →
    {indices : Val context (.tensor updateShape (.index targetShape))} → Pure indices →
    Pure (emitGather row input indices)
  | .all, _, input, _, indicesPure => emitGatherAll_pure input indicesPure
  | .nonneg, _, input, _, indicesPure => emitGatherAll_pure input indicesPure
  | .positive, row, _, _, _ | .nonzero, row, _, _, _ | .aboveMinusOne, row, _, _, _
  | .unitInterval, row, _, _, _ => nomatch row

/-- A program's code is pure: it binds only total types and reads the tape
through pure reads. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emit_pure :
    {tapeContext : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base tapeContext → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base tapeContext → target.denote base} →
      (program : Lin tapeContext source sourcePoint target targetPoint) →
      (reads : program.Reads) →
      {context : Ctx} →
      (rename : Renaming tapeContext context) →
      (input : Var context (fiberTy source)) →
      Pure (program.emit reads rename input)
  | _, source, _, _, _, .id, _, _, _, _ => fiberTy_total source
  | _, _, _, _, _, .zero, reads, _, rename, _ => PointReads.zero_pure reads.2 rename
  | _, _, _, target, _, .add left right, reads, _, rename, input =>
      letIn_pure (left.emit_pure reads.2.1 rename input)
        (letIn_pure (right.emit_pure reads.2.2 (Renaming.skip _ rename) input.tail)
          (addOf_pure target (.var (.tail .head)) (.var .head) (fiberTy_total target)
            (fiberTy_total target)))
  | _, _, _, _, _, .compose outer inner, reads, _, rename, input =>
      letIn_pure (inner.emit_pure reads.2.2 rename input)
        (outer.emit_pure reads.2.1 (Renaming.skip _ rename) .head)
  | _, _, _, target, _, .transport _, _, _, _, _ => fiberTy_total target
  | _, _, _, _, _, .leaf sourceLeaf targetLeaf, _, _, _, input =>
      RealLeaf.cast_pure sourceLeaf targetLeaf (.var input) (fiberTy_total _)
  | _, _, _, target, _, .scale coefficient, _, _, rename, input =>
      letIn_pure (pure_rename coefficient.pure rename)
        (scaleOf_pure target (.var .head) (.var input.tail) rfl (fiberTy_total target))
  | _, _, _, _, _, .pair left right, reads, _, rename, input =>
      both (left.emit_pure reads.2.1 rename input) (right.emit_pure reads.2.2 rename input)
  | _, _, _, target, _, .unpair left right, reads, _, rename, input =>
      letIn_pure
        (letIn_pure (first_pure (code := .var input) (fiberTy_total _))
          (left.emit_pure reads.2.1 (Renaming.skip _ rename) .head))
        (letIn_pure
          (letIn_pure (second_pure (code := .var input.tail) (fiberTy_total _))
            (right.emit_pure reads.2.2 (Renaming.skip _ (Renaming.skip _ rename)) .head))
          (addOf_pure target (.var (.tail .head)) (.var .head) (fiberTy_total target)
            (fiberTy_total target)))
  | _, .product _ _, _, _, _, .fst, _, _, _, input =>
      first_pure (code := .var input) (fiberTy_total _)
  | _, .product _ _, _, _, _, .snd, _, _, _, input =>
      second_pure (code := .var input) (fiberTy_total _)
  | _, _, _, .product _ _, _, .injectFirst, reads, _, rename, _ =>
      both (fiberTy_total _) (PointReads.zero_pure reads.2.second rename)
  | _, _, _, .product _ _, _, .injectSecond, reads, _, rename, _ =>
      both (PointReads.zero_pure reads.2.first rename) (fiberTy_total _)
  | _, .tensor _ _, _, _, _, .lane index, _, _, rename, _ =>
      both (fiberTy_total _) (pure_rename index.pure rename)
  | _, _, _, _, _, @Lin.write _ shape _ _ index, reads, _, rename, input =>
      emitWrite_pure index reads.2 rename input
  | _, _, _, _, _, @Lin.sum _ shape element _ _ _, _, _, _, input =>
      laneSumOf_pure element (.var input) (fiberTy_total _)
  | _, _, _, _, _, @Lin.broadcast _ shape element _ _ _, _, _, _, _ => fiberTy_total _
  | _, _, _, _, _, @Lin.map _ shape source target _ _ body, reads, _, rename, _ =>
      letIn_pure (both (fiberTy_total _) rfl)
        (body.emit_pure reads.2 (Renaming.skip _ (Renaming.lift rename)) .head)
  | _, _, _, _, _, .case tag onLeft onRight, reads, _, rename, input =>
      both (pure_rename tag.pure rename)
        (both
          (both (first_pure (code := .var input.tail) (fiberTy_total _))
            (both
              (letIn_pure
                (both (fiberTy_total _)
                  (second_pure (code := .var input.tail.tail) (fiberTy_total _)))
                (onLeft.emit_pure reads.2.1
                  (Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))) .head))
              (zeroCode_pure _)))
          (both (first_pure (code := .var input.tail) (fiberTy_total _))
            (both (zeroCode_pure _)
              (letIn_pure
                (both (fiberTy_total _)
                  (second_pure (code := .var input.tail.tail) (fiberTy_total _)))
                (onRight.emit_pure reads.2.2
                  (Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))) .head)))))
  | _, _, _, _, _, .cocase tag onLeft onRight, reads, _, rename, input =>
      both (pure_rename tag.pure rename)
        (both
          (letIn_pure (onLeft.emit_pure reads.2.1 (Renaming.lift rename) input.tail)
            (both
              (both (fiberTy_total _)
                (both (fiberTy_total _) (first_pure (code := .var .head) (fiberTy_total _))))
              (second_pure (code := .var .head) (fiberTy_total _))))
          (letIn_pure (onRight.emit_pure reads.2.2 (Renaming.lift rename) input.tail)
            (both
              (both (fiberTy_total _)
                (both (fiberTy_total _) (first_pure (code := .var .head) (fiberTy_total _))))
              (second_pure (code := .var .head) (fiberTy_total _)))))
  | _, _, _, _, _, .select condition onTrue onFalse, reads, _, rename, input =>
      both (pure_rename condition.pure rename)
        (both (onTrue.emit_pure reads.onTrue rename input)
          (onFalse.emit_pure reads.onFalse rename input))
  | _, _, _, _, _, .foldForward _ list step, reads, _, rename, input =>
      Surface.Derived.List.foldValue_pure
        (both (TapeRead.element_total list)
          (both (both (fiberTy_total _) (fiberTy_total _))
            (both (fiberTy_total _)
              (both (fiberTy_total _)
                (letIn_pure
                  (both (fiberTy_total _)
                    (second_pure (code := .var input.tail.tail) (fiberTy_total _)))
                  (step.emit_pure reads.forwardStep
                    (Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))) .head))))))
        (first_pure (code := .var input) (fiberTy_total _)) (pure_rename list.pure rename)
  | _, _, _, _, _, @Lin.foldReverse _ _ accumulator captured _ list _ _ _ _ _ step, reads, _,
      rename, _ =>
      both
        (Surface.Derived.List.foldValue_pure
          (both (TapeRead.element_total list)
            (both
              (both (both (fiberTy_total _) (fiberTy_total _))
                (both (fiberTy_total _) (fiberTy_total _)))
              (both (both (fiberTy_total _) (fiberTy_total _))
                (both (both (fiberTy_total _) (fiberTy_total _))
                  (both (fiberTy_total _)
                    (both (fiberTy_total _)
                      (letIn_pure
                        (step.emit_pure reads.reverseStep
                          (Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))) .head)
                        (letIn_pure
                          (both (both (fiberTy_total _) (fiberTy_total _))
                            (first_pure (code := .var .head) (fiberTy_total _)))
                          (both (first_pure (code := .var .head) (fiberTy_total _))
                            (addOf_pure captured _ _
                              (second_pure (code := .var .head) (fiberTy_total _))
                              (second_pure (code := .var (.tail .head)) (fiberTy_total _))))))))))))
          (both (fiberTy_total _)
            (both (fiberTy_total _)
              (both (fiberTy_total _)
                (pure_weaken (PointReads.zero_pure reads.reverseCaptured rename) _))))
          (pure_rename list.pure rename))
        (fiberTy_total accumulator)
  | _, _, _, _, _, .withLocal localVal body, reads, _, rename, input =>
      letIn_pure (pure_rename localVal.pure rename)
        (body.emit_pure reads.2 (Renaming.lift rename) input.tail)
  | _, _, _, _, _, .rebind r body, reads, _, rename, input =>
      body.emit_pure reads.2 (fun v => rename (r v)) input
  | _, _, _, _, _, .dotGeneralLeft spec valid row rhs, _, _, rename, input =>
      emitDotGeneralLeft_pure spec valid row input (pure_rename rhs.pure rename)
  | _, _, _, _, _, .dotGeneralLeftT spec valid row rhs, _, _, rename, input =>
      emitDotGeneralLeftT_pure spec valid row input (pure_rename rhs.pure rename)
  | _, _, _, _, _, .dotGeneralRight spec valid row lhs, _, _, rename, input =>
      emitDotGeneralRight_pure spec valid row input (pure_rename lhs.pure rename)
  | _, _, _, _, _, .dotGeneralRightT spec valid row lhs, _, _, rename, input =>
      emitDotGeneralRightT_pure spec valid row input (pure_rename lhs.pure rename)
  | _, _, _, _, _, @Lin.scatterAddUpdates _ _ _ _ row indices _ _, _, _, rename, input =>
      emitScatterAddUpdates_pure row input (pure_rename indices.pure rename)
  | _, _, _, _, _, @Lin.gather _ _ _ _ row indices _ _, _, _, rename, input =>
      emitGather_pure row input (pure_rename indices.pure rename)

/-! ### Evaluation of the code -/

theorem Val.eval_renamed {source target : Ctx} {ty : Ty} (value : Val source ty)
    (rename : Renaming source target) (pure : Pure (value.rename rename)) (valuePure : Pure value)
    (environment : Env base target) :
    (value.rename rename).eval base pure environment =
      value.eval base valuePure (Renaming.eval base rename environment) := by
  rw [Phrase.eval_rename]
  rfl

theorem Val.eval_weakened {context : Ctx} {ty : Ty} (value : Val context ty) (bound : Ty)
    (pure : Pure (value.weaken bound)) (valuePure : Pure value) (head : bound.denote base)
    (environment : Env base context) :
    (value.weaken bound).eval base pure (head, environment) =
      value.eval base valuePure environment := by
  have renamed := Val.eval_renamed value (Renaming.weaken bound) pure valuePure (head, environment)
  rw [Renaming.eval_weaken] at renamed
  exact renamed

/-- A weakened tensor read at the bound index is that tensor's lane. -/
theorem tensorIndex_weaken_eval {context : Ctx} {shape : Shape} {element : Ty}
    (tensor : Val context (.tensor shape element))
    (pure : Pure (Phrase.tensorIndex (tensor.weaken (.index shape)) (.var .head) : Val
      (.index shape :: context) element))
    (tensorPure : Pure tensor) (index : Shape.Index shape) (environment : Env base context) :
    (Phrase.tensorIndex (tensor.weaken (.index shape)) (.var .head) : Val (.index shape :: context)
          element).eval
        base pure (index, environment) = tensor.eval base tensorPure environment index :=
  (tensorIndex_eval _ _ pure (index, environment)).trans
    ((congrArg ((tensor.weaken (.index shape)).eval base (Pure.left pure) (index, environment))
        (var_eval _ _ _)).trans
      (congrFun
        (Val.eval_weakened tensor (.index shape) (Pure.left pure) tensorPure index environment)
        index))

/-- A read renamed into a context evaluates to the read at the tape the
renaming gives. -/
theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.TapeRead.eval_rename {tapeContext context : Ctx}
    {ty : Ty} (read : TapeRead tapeContext ty) (rename : Renaming tapeContext context)
    (pure : Pure (read.value.rename rename)) (environment : Env base context)
    (tape : Env base tapeContext) (same : Renaming.eval base rename environment = tape) :
    (read.value.rename rename).eval base pure environment = read.at tape :=
  (Val.eval_renamed read.value rename pure read.pure environment).trans (congrArg read.at same)

theorem letIn_eval_of {context : Ctx} {bound result : Ty} (value : Val context bound)
    (body : Val (bound :: context) result) (pure : Pure (letIn value body))
    (environment : Env base context) {code : bound.denote base} {output : result.denote base}
    (valueEqual : value.eval base (Pure.right pure) environment = code)
    (bodyEqual : body.eval base (Pure.right (Pure.right (Pure.left pure))) (code, environment) =
      output) : (letIn value body).eval base pure environment = output := by
  subst valueEqual
  simp only [letIn, phrase_eval]
  exact bodyEqual

theorem app_eval {context : Ctx} {argument result : Ty}
    (function : Val context (.arrow argument result)) (value : Val context argument)
    (pure : Pure (Phrase.app function value)) (environment : Env base context) :
    (Phrase.app function value).eval base pure environment =
      function.eval base (Pure.left pure) environment
        (value.eval base (Pure.right pure) environment) := by
  simp only [phrase_eval] <;> rfl

theorem tabulate_eval {context : Ctx} {shape : Shape} {element : Ty}
    (body : Val (.index shape :: context) element) (pure : Pure (Phrase.tabulate body))
    (environment : Env base context) :
    (Phrase.tabulate body).eval base pure environment =
      fun index => body.eval base pure (index, environment) := by
  simp only [phrase_eval] <;> rfl

theorem lam2_eval {context : Ctx} {first second result : Ty}
    (body : Val (second :: first :: context) result)
    (pure : Pure (Phrase.lam (Phrase.lam body) : Val context (.arrow first (.arrow second result))))
    (environment : Env base context) (firstValue : first.denote base)
    (secondValue : second.denote base) :
    (Phrase.lam (Phrase.lam body) : Val context (.arrow first (.arrow second result))).eval base
        pure environment firstValue secondValue =
      body.eval base (Pure.right (Pure.right (Pure.right (Pure.right pure))))
        (secondValue, (firstValue, environment)) := by
  simp only [phrase_eval] <;> rfl

theorem lam3_eval {context : Ctx} {first second third result : Ty}
    (body : Val (third :: second :: first :: context) result)
    (pure : Pure (Phrase.lam (Phrase.lam (Phrase.lam body)) : Val context
      (.arrow first (.arrow second (.arrow third result)))))
    (environment : Env base context) (firstValue : first.denote base)
    (secondValue : second.denote base) (thirdValue : third.denote base) :
    (Phrase.lam (Phrase.lam (Phrase.lam body)) : Val context
          (.arrow first (.arrow second (.arrow third result)))).eval
        base pure environment firstValue secondValue thirdValue =
      body.eval base
        (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure))))))
        (thirdValue, (secondValue, (firstValue, environment))) := by
  simp only [phrase_eval] <;> rfl

theorem eval_cases_inl {context : Ctx} {left right result : Ty}
    (scrutinee : Val context (.sum left right)) (onLeft : Val (left :: context) result)
    (onRight : Val (right :: context) result)
    (pure : Pure (Phrase.valueSumCases scrutinee onLeft onRight)) (environment : Env base context)
    {value : left.denote base}
    (tag : scrutinee.eval base (Pure.left pure) environment = .inl value) :
    (Phrase.valueSumCases scrutinee onLeft onRight).eval base pure environment =
      onLeft.eval base (Pure.left (Pure.right pure)) (value, environment) := by
  refine (Val.eval_sumCases base scrutinee onLeft onRight pure environment).trans ?_
  rw [tag]
  rfl

theorem eval_cases_inr {context : Ctx} {left right result : Ty}
    (scrutinee : Val context (.sum left right)) (onLeft : Val (left :: context) result)
    (onRight : Val (right :: context) result)
    (pure : Pure (Phrase.valueSumCases scrutinee onLeft onRight)) (environment : Env base context)
    {value : right.denote base}
    (tag : scrutinee.eval base (Pure.left pure) environment = .inr value) :
    (Phrase.valueSumCases scrutinee onLeft onRight).eval base pure environment =
      onRight.eval base (Pure.right (Pure.right pure)) (value, environment) := by
  refine (Val.eval_sumCases base scrutinee onLeft onRight pure environment).trans ?_
  rw [tag]
  rfl

theorem eval_ite_true {context : Ctx} {result : Ty} (condition : Val context .bool)
    (onTrue onFalse : Val context result) (pure : Pure (Phrase.ite condition onTrue onFalse))
    (environment : Env base context)
    (holds : condition.eval base (Pure.left pure) environment = true) :
    (Phrase.ite condition onTrue onFalse).eval base pure environment =
      onTrue.eval base (Pure.left (Pure.right pure)) environment := by
  simp only [phrase_eval, holds]

theorem eval_ite_false {context : Ctx} {result : Ty} (condition : Val context .bool)
    (onTrue onFalse : Val context result) (pure : Pure (Phrase.ite condition onTrue onFalse))
    (environment : Env base context)
    (fails : condition.eval base (Pure.left pure) environment = false) :
    (Phrase.ite condition onTrue onFalse).eval base pure environment =
      onFalse.eval base (Pure.right (Pure.right pure)) environment := by
  simp only [phrase_eval, fails]

/-! ### Evaluation of the combinators -/

/-- Over a sum-free type a fiber's code does not change when it is carried to
another value. -/
theorem Fiber.encode_transport :
    {ty : Ty} →
      (free : SumFree ty) →
      {value : ty.denote base} →
      (other : ty.denote base) →
      (fiber : Fiber ty value) →
      Fiber.encode (Fiber.transport free other fiber) = Fiber.encode fiber
  | _, .real _, _, _, _ => rfl
  | _, .product left right, _, other, fiber =>
      Interface.congrBoth Prod.mk (Fiber.encode_transport left other.1 fiber.1)
        (Fiber.encode_transport right other.2 fiber.2)
  | _, .tensor _ lanes, _, other, fiber =>
      funext fun index => Fiber.encode_transport lanes (other index) (fiber index)
  | _, .unit, _, _, _ | _, .bool, _, _, _ | _, .atom, _, _, _ | _, .nat, _, _, _
  | _, .index _, _, _, _ | _, .arrow _ _, _, _, _ | _, .data _ _ _, _, _, _
  | _, .thunk _ _, _, _, _ => rfl

theorem Lane.zeroCode_eval {context : Ctx} :
    (lane : Option Domain) →
      (pure : Pure (Lane.zeroCode (context := context) lane)) →
      (environment : Env base context) →
      (Lane.zeroCode lane).eval base pure environment = Lane.encode (Lane.zero lane)
  | some _, _, _ => (rat_eval _ _ _ _).trans (Subtype.ext Dedekind.ofRat_zero)
  | none, _, _ => rfl

theorem Lane.addCode_eval {context : Ctx} :
    (lane : Option Domain) →
      (left right : Val context (laneTy lane)) →
      (leftFiber rightFiber : Lane lane) →
      (leftPure : Pure left) →
      (rightPure : Pure right) →
      (pure : Pure (Lane.addCode lane left right)) →
      (environment : Env base context) →
      left.eval base leftPure environment = Lane.encode leftFiber →
      right.eval base rightPure environment = Lane.encode rightFiber →
      (Lane.addCode lane left right).eval base pure environment =
        Lane.encode (Lane.add leftFiber rightFiber)
  | some _, _, _, _, _, _, _, _, _, leftEqual, rightEqual =>
      (binary_eval _ _ _ _ _).trans (Subtype.ext
        (Interface.congrBoth Dedekind.add (congrArg Subtype.val leftEqual) (congrArg Subtype.val rightEqual)))
  | none, _, _, _, _, _, _, _, _, _, _ => rfl

theorem Lane.scaleCode_eval {context : Ctx} :
    (lane : Option Domain) →
      (factor : Val context (.real .all)) →
      (code : Val context (laneTy lane)) →
      (factorValue : (Ty.real .all).denote base) →
      (fiber : Lane lane) →
      (factorPure : Pure factor) →
      (codePure : Pure code) →
      (pure : Pure (Lane.scaleCode lane factor code)) →
      (environment : Env base context) →
      factor.eval base factorPure environment = factorValue →
      code.eval base codePure environment = Lane.encode fiber →
      (Lane.scaleCode lane factor code).eval base pure environment =
        Lane.encode (Lane.scale factorValue.val fiber)
  | some _, _, _, _, _, _, _, _, _, factorEqual, codeEqual =>
      (binary_eval _ _ _ _ _).trans (Subtype.ext (Interface.congrBoth Dedekind.mul
        (congrArg Subtype.val factorEqual) (congrArg Subtype.val codeEqual)))
  | none, _, _, _, _, _, _, _, _, _, _ => rfl

private theorem Lane.reduce_sum {shape : Shape} (primal : Domain)
    (input : Shape.Index shape → Lane (some primal)) :
    base.reduce (shape := shape) .sum (.real .all rfl) (fun index => Lane.encode (input index)) =
      Lane.encode ((Shape.enumerate shape).foldr (fun index sum => Lane.add (input index) sum)
        (Lane.zero (some primal))) := by
  show (Shape.enumerate shape).foldr _ _ = _
  induction Shape.enumerate shape with
  | nil => exact Subtype.ext Dedekind.ofRat_zero
  | cons index rest restEqual =>
      exact Subtype.ext (congrArg (Dedekind.add (input index).val) (congrArg Subtype.val restEqual))

theorem Lane.sumCode_eval {context : Ctx} {shape : Shape} :
    (lane : Option Domain) →
      (code : Val context (.tensor shape (laneTy lane))) →
      (input : Shape.Index shape → Lane lane) →
      (codePure : Pure code) →
      (pure : Pure (Lane.sumCode lane code)) →
      (environment : Env base context) →
      code.eval base codePure environment = (fun index => Lane.encode (input index)) →
      (Lane.sumCode lane code).eval base pure environment =
        Lane.encode ((Shape.enumerate shape).foldr (fun index sum => Lane.add (input index) sum)
          (Lane.zero lane))
  | some primal, code, input, codePure, pure, environment, codeEqual => by
      refine (reduction_eval _ _ _ _ environment).trans ?_
      show base.reduce .sum (.real .all rfl) (code.eval base codePure environment) = _
      rw [codeEqual]
      exact Lane.reduce_sum primal input
  | none, _, _, _, _, _, _ => rfl

theorem Lane.castCode_eval {context : Ctx} :
    {source target : Option Domain} →
      (sourceLane : source.isSome = true) →
      (targetLane : target.isSome = true) →
      (code : Val context (laneTy source)) →
      (codePure : Pure code) →
      (pure : Pure (Lane.castCode sourceLane targetLane code)) →
      (environment : Env base context) →
      (fiber : Lane source) →
      code.eval base codePure environment = Lane.encode fiber →
      (Lane.castCode sourceLane targetLane code).eval base pure environment =
        Lane.encode (Lane.ofReal targetLane (Lane.toReal sourceLane fiber))
  | some _, some _, _, _, _, _, _, _, _, codeEqual => codeEqual
  | none, _, lane, _, _, _, _, _, _, _ => nomatch lane
  | some _, none, _, lane, _, _, _, _, _, _ => nomatch lane

theorem zeroCode_eval {context : Ctx} :
    {ty : Ty} →
      SumFree ty →
      (value : ty.denote base) →
      (pure : Pure (zeroCode (context := context) ty)) →
      (environment : Env base context) →
      (zeroCode ty).eval base pure environment = Fiber.encode (Fiber.zero ty value)
  | _, .real domain, _, pure, environment => Lane.zeroCode_eval domain.dualPrimal pure environment
  | _, .product left right, value, pure, environment =>
      (pair_eval _ _ pure environment).trans (Interface.congrBoth Prod.mk
        (zeroCode_eval left value.1 (Pure.left pure) environment)
        (zeroCode_eval right value.2 (Pure.right pure) environment))
  | _, .tensor _ lanes, value, pure, environment =>
      (tabulate_eval _ pure environment).trans
        (funext fun index => zeroCode_eval lanes (value index) pure (index, environment))
  | _, .unit, _, _, _ | _, .bool, _, _, _ | _, .atom, _, _, _ | _, .nat, _, _, _
  | _, .index _, _, _, _ | _, .arrow _ _, _, _, _ | _, .data _ _ _, _, _, _
  | _, .thunk _ _, _, _, _ => rfl

theorem zeroAt_eval {context : Ctx} :
    (ty : Ty) →
      (point : Val context ty) →
      (pointPure : Pure point) →
      (pure : Pure (zeroAt ty point)) →
      (environment : Env base context) →
      (zeroAt ty point).eval base pure environment =
        Fiber.encode (Fiber.zero ty (point.eval base pointPure environment))
  | .real domain, _, _, pure, environment => Lane.zeroCode_eval domain.dualPrimal pure environment
  | .product left right, point, pointPure, pure, environment =>
      have total := Phrase.admitted_total point pointPure
      (pair_eval _ _ pure environment).trans (Interface.congrBoth Prod.mk
        ((zeroAt_eval left (.projectFirst point)
            (both (Pure.left total) (both (Pure.right total) pointPure)) (Pure.left pure)
            environment).trans
          (congrArg (fun value => Fiber.encode (Fiber.zero left value)) (projectFirst_eval _ _ _)))
        ((zeroAt_eval right (.projectSecond point)
            (both (Pure.left total) (both (Pure.right total) pointPure)) (Pure.right pure)
            environment).trans
          (congrArg (fun value => Fiber.encode (Fiber.zero right value))
            (projectSecond_eval _ _ _))))
  | .sum left right, point, pointPure, pure, environment => by
      have total := Phrase.admitted_total point pointPure
      refine (Val.eval_sumCases base point _ _ pure environment).trans ?_
      show _ = Fiber.encode
          (Fiber.zero (.sum left right) (point.eval base (Pure.left pure) environment))
      cases point.eval base (Pure.left pure) environment with
      | inl value =>
          have leftTotal : left.total = true := Pure.left total
          simp only [phrase_eval]
          exact congrArg Sum.inl
            ((zeroAt_eval (context := left :: context) left (.var .head) leftTotal _
                (value, environment)).trans
              (congrArg (fun value => Fiber.encode (Fiber.zero left value)) (var_eval _ _ _)))
      | inr value =>
          have rightTotal : right.total = true := Pure.right total
          simp only [phrase_eval]
          exact congrArg Sum.inr
            ((zeroAt_eval (context := right :: context) right (.var .head) rightTotal _
                (value, environment)).trans
              (congrArg (fun value => Fiber.encode (Fiber.zero right value)) (var_eval _ _ _)))
  | .tensor shape element, point, pointPure, pure, environment =>
      (tabulate_eval _ pure environment).trans (funext fun index =>
        (zeroAt_eval element (.tensorIndex (point.weaken (.index shape)) (.var .head))
            (both (pure_weaken pointPure _) rfl) pure (index, environment)).trans
          (congrArg (fun value => Fiber.encode (Fiber.zero element value))
            (tensorIndex_weaken_eval point _ pointPure index environment)))
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _ | .data _ _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ => rfl

theorem addOf_eval {context : Ctx} :
    (ty : Ty) →
      {point : ty.denote base} →
      (left right : Val context (fiberTy ty)) →
      (leftFiber rightFiber : Fiber ty point) →
      (leftPure : Pure left) →
      (rightPure : Pure right) →
      (pure : Pure (addOf ty left right)) →
      (environment : Env base context) →
      left.eval base leftPure environment = Fiber.encode leftFiber →
      right.eval base rightPure environment = Fiber.encode rightFiber →
      (addOf ty left right).eval base pure environment =
        Fiber.encode (Fiber.add leftFiber rightFiber)
  | .real domain, _, left, right, leftFiber, rightFiber, leftPure, rightPure, pure, environment,
      leftEqual, rightEqual =>
      Lane.addCode_eval domain.dualPrimal left right leftFiber rightFiber leftPure rightPure pure
        environment leftEqual rightEqual
  | .product first second, _, left, right, leftFiber, rightFiber, leftPure, rightPure, pure,
      environment, leftEqual, rightEqual =>
      (pair_eval _ _ pure environment).trans (Interface.congrBoth Prod.mk
        (addOf_eval first (.projectFirst left) (.projectFirst right) leftFiber.1 rightFiber.1
          (first_pure leftPure) (first_pure rightPure) (Pure.left pure) environment
          ((projectFirst_eval _ _ _).trans (congrArg Prod.fst leftEqual))
          ((projectFirst_eval _ _ _).trans (congrArg Prod.fst rightEqual)))
        (addOf_eval second (.projectSecond left) (.projectSecond right) leftFiber.2 rightFiber.2
          (second_pure leftPure) (second_pure rightPure) (Pure.right pure) environment
          ((projectSecond_eval _ _ _).trans (congrArg Prod.snd leftEqual))
          ((projectSecond_eval _ _ _).trans (congrArg Prod.snd rightEqual))))
  | .sum first second, .inl point, left, right, leftFiber, rightFiber, leftPure, rightPure, pure,
      environment, leftEqual, rightEqual => by
      have inner := addOf_eval (context := fiberTy first :: fiberTy first :: context) first
        (.var (.tail .head)) (.var .head) leftFiber rightFiber (fiberTy_total first)
        (fiberTy_total first) (addOf_pure first _ _ (fiberTy_total first) (fiberTy_total first))
        (Fiber.encode (ty := first) (value := point) rightFiber,
          (Fiber.encode (ty := first) (value := point) leftFiber, environment))
        (var_eval _ _ _) (var_eval _ _ _)
      have rightWeak :=
        (Val.eval_weakened right (fiberTy first) (pure_weaken rightPure _) rightPure
            (Fiber.encode (ty := first) (value := point) leftFiber) environment).trans
          rightEqual
      refine (eval_cases_inl left _ _ pure environment leftEqual).trans ?_
      refine (eval_cases_inl (right.weaken (fiberTy first)) _ _ _ _ rightWeak).trans ?_
      simp only [phrase_eval]
      exact congrArg Sum.inl inner
  | .sum first second, .inr point, left, right, leftFiber, rightFiber, leftPure, rightPure, pure,
      environment, leftEqual, rightEqual => by
      have inner := addOf_eval (context := fiberTy second :: fiberTy second :: context) second
        (.var (.tail .head)) (.var .head) leftFiber rightFiber (fiberTy_total second)
        (fiberTy_total second) (addOf_pure second _ _ (fiberTy_total second) (fiberTy_total second))
        (Fiber.encode (ty := second) (value := point) rightFiber,
          (Fiber.encode (ty := second) (value := point) leftFiber, environment))
        (var_eval _ _ _) (var_eval _ _ _)
      have rightWeak :=
        (Val.eval_weakened right (fiberTy second) (pure_weaken rightPure _) rightPure
            (Fiber.encode (ty := second) (value := point) leftFiber) environment).trans
          rightEqual
      refine (eval_cases_inr left _ _ pure environment leftEqual).trans ?_
      refine (eval_cases_inr (right.weaken (fiberTy second)) _ _ _ _ rightWeak).trans ?_
      simp only [phrase_eval]
      exact congrArg Sum.inr inner
  | .tensor shape element, _, left, right, leftFiber, rightFiber, leftPure, rightPure, pure,
      environment, leftEqual, rightEqual =>
      (tabulate_eval _ pure environment).trans (funext fun index =>
        addOf_eval (context := .index shape :: context) element
          (.tensorIndex (left.weaken (.index shape)) (.var .head))
          (.tensorIndex (right.weaken (.index shape)) (.var .head)) (leftFiber index)
          (rightFiber index) (both (pure_weaken leftPure _) rfl)
          (both (pure_weaken rightPure _) rfl) pure (index, environment)
          ((tensorIndex_weaken_eval left _ leftPure index environment).trans
            (congrFun leftEqual index))
          ((tensorIndex_weaken_eval right _ rightPure index environment).trans
            (congrFun rightEqual index)))
  | .unit, _, _, _, _, _, _, _, _, _, _, _ | .bool, _, _, _, _, _, _, _, _, _, _, _
  | .atom, _, _, _, _, _, _, _, _, _, _, _ | .nat, _, _, _, _, _, _, _, _, _, _, _
  | .index _, _, _, _, _, _, _, _, _, _, _, _
  | .arrow _ _, _, _, _, _, _, _, _, _, _, _, _ | .data _ _ _, _, _, _, _, _, _, _, _, _, _, _
  | .thunk _ _, _, _, _, _, _, _, _, _, _, _, _ => rfl

theorem scaleOf_eval {context : Ctx} :
    (ty : Ty) →
      {point : ty.denote base} →
      (factor : Val context (.real .all)) →
      (code : Val context (fiberTy ty)) →
      (factorValue : (Ty.real .all).denote base) →
      (fiber : Fiber ty point) →
      (factorPure : Pure factor) →
      (codePure : Pure code) →
      (pure : Pure (scaleOf ty factor code)) →
      (environment : Env base context) →
      factor.eval base factorPure environment = factorValue →
      code.eval base codePure environment = Fiber.encode fiber →
      (scaleOf ty factor code).eval base pure environment =
        Fiber.encode (Fiber.scale factorValue.val fiber)
  | .real domain, _, factor, code, factorValue, fiber, factorPure, codePure, pure, environment,
      factorEqual, codeEqual =>
      Lane.scaleCode_eval domain.dualPrimal factor code factorValue fiber factorPure codePure pure
        environment factorEqual codeEqual
  | .product left right, _, factor, code, factorValue, fiber, factorPure, codePure, pure,
      environment, factorEqual, codeEqual =>
      (pair_eval _ _ pure environment).trans (Interface.congrBoth Prod.mk
        (scaleOf_eval left factor (.projectFirst code) factorValue fiber.1 factorPure
          (first_pure codePure) (Pure.left pure) environment factorEqual
          ((projectFirst_eval _ _ _).trans (congrArg Prod.fst codeEqual)))
        (scaleOf_eval right factor (.projectSecond code) factorValue fiber.2 factorPure
          (second_pure codePure) (Pure.right pure) environment factorEqual
          ((projectSecond_eval _ _ _).trans (congrArg Prod.snd codeEqual))))
  | .sum left right, .inl point, factor, code, factorValue, fiber, factorPure, codePure, pure,
      environment, factorEqual, codeEqual => by
      have inner := scaleOf_eval (context := fiberTy left :: context) left
        (factor.weaken (fiberTy left)) (.var .head) factorValue fiber (pure_weaken factorPure _)
        (fiberTy_total left) (scaleOf_pure left _ _ (pure_weaken factorPure _) (fiberTy_total left))
        (Fiber.encode (ty := left) (value := point) fiber, environment)
        ((Val.eval_weakened factor _ (pure_weaken factorPure _) factorPure _ environment).trans
          factorEqual)
        (var_eval _ _ _)
      refine (eval_cases_inl code _ _ pure environment codeEqual).trans ?_
      simp only [phrase_eval]
      exact congrArg Sum.inl inner
  | .sum left right, .inr point, factor, code, factorValue, fiber, factorPure, codePure, pure,
      environment, factorEqual, codeEqual => by
      have inner := scaleOf_eval (context := fiberTy right :: context) right
        (factor.weaken (fiberTy right)) (.var .head) factorValue fiber (pure_weaken factorPure _)
        (fiberTy_total right)
        (scaleOf_pure right _ _ (pure_weaken factorPure _) (fiberTy_total right))
        (Fiber.encode (ty := right) (value := point) fiber, environment)
        ((Val.eval_weakened factor _ (pure_weaken factorPure _) factorPure _ environment).trans
          factorEqual)
        (var_eval _ _ _)
      refine (eval_cases_inr code _ _ pure environment codeEqual).trans ?_
      simp only [phrase_eval]
      exact congrArg Sum.inr inner
  | .tensor shape element, _, factor, code, factorValue, fiber, factorPure, codePure, pure,
      environment, factorEqual, codeEqual =>
      (tabulate_eval _ pure environment).trans (funext fun index =>
        scaleOf_eval (context := .index shape :: context) element (factor.weaken (.index shape))
          (.tensorIndex (code.weaken (.index shape)) (.var .head)) factorValue (fiber index)
          (pure_weaken factorPure _) (both (pure_weaken codePure _) rfl) pure (index, environment)
          ((Val.eval_weakened factor (.index shape) (pure_weaken factorPure _) factorPure index
              environment).trans
            factorEqual)
          ((tensorIndex_weaken_eval code _ codePure index environment).trans
            (congrFun codeEqual index)))
  | .unit, _, _, _, _, _, _, _, _, _, _, _ | .bool, _, _, _, _, _, _, _, _, _, _, _
  | .atom, _, _, _, _, _, _, _, _, _, _, _ | .nat, _, _, _, _, _, _, _, _, _, _, _
  | .index _, _, _, _, _, _, _, _, _, _, _, _
  | .arrow _ _, _, _, _, _, _, _, _, _, _, _, _ | .data _ _ _, _, _, _, _, _, _, _, _, _, _, _
  | .thunk _ _, _, _, _, _, _, _, _, _, _, _, _ => rfl

private theorem laneFold_first {shape : Shape} {left right : Ty}
    (free : SumFree (.product left right))
    {point : (Ty.tensor shape (.product left right)).denote base}
    (total : (Ty.product left right).denote base)
    (input : Fiber (.tensor shape (.product left right)) point) :
    (lanes : List (Shape.Index shape)) →
      (lanes.foldr (fun lane sum => Fiber.add (Fiber.transport free total (input lane)) sum)
          (Fiber.zero (.product left right) total)).1 =
        lanes.foldr
          (fun lane sum => Fiber.add (Fiber.transport free.left total.1 (input lane).1) sum)
          (Fiber.zero left total.1)
  | [] => rfl
  | _ :: rest => congrArg (Fiber.add _) (laneFold_first free total input rest)

private theorem laneFold_second {shape : Shape} {left right : Ty}
    (free : SumFree (.product left right))
    {point : (Ty.tensor shape (.product left right)).denote base}
    (total : (Ty.product left right).denote base)
    (input : Fiber (.tensor shape (.product left right)) point) :
    (lanes : List (Shape.Index shape)) →
      (lanes.foldr (fun lane sum => Fiber.add (Fiber.transport free total (input lane)) sum)
          (Fiber.zero (.product left right) total)).2 =
        lanes.foldr
          (fun lane sum => Fiber.add (Fiber.transport free.right total.2 (input lane).2) sum)
          (Fiber.zero right total.2)
  | [] => rfl
  | _ :: rest => congrArg (Fiber.add _) (laneFold_second free total input rest)

private theorem laneFold_lane {shape inner : Shape} {element : Ty}
    (free : SumFree (.tensor inner element))
    {point : (Ty.tensor shape (.tensor inner element)).denote base}
    (total : (Ty.tensor inner element).denote base)
    (input : Fiber (.tensor shape (.tensor inner element)) point) (index : Shape.Index inner) :
    (lanes : List (Shape.Index shape)) →
      (lanes.foldr (fun lane sum => Fiber.add (Fiber.transport free total (input lane)) sum)
            (Fiber.zero (.tensor inner element) total))
          index =
        lanes.foldr
          (fun lane sum =>
            Fiber.add (Fiber.transport free.element (total index) (input lane index)) sum)
          (Fiber.zero element (total index))
  | [] => rfl
  | _ :: rest => congrArg (Fiber.add _) (laneFold_lane free total input index rest)

theorem laneSumOf_eval {context : Ctx} {shape : Shape} :
    {ty : Ty} →
      (free : SumFree ty) →
      (code : Val context (.tensor shape (fiberTy ty))) →
      {point : (Ty.tensor shape ty).denote base} →
      (total : ty.denote base) →
      (input : Fiber (.tensor shape ty) point) →
      (codePure : Pure code) →
      (pure : Pure (laneSumOf ty code)) →
      (environment : Env base context) →
      code.eval base codePure environment = Fiber.encode input →
      (laneSumOf ty code).eval base pure environment = Fiber.encode (laneSum free total input)
  | _, .real domain, code, _, _, input, codePure, pure, environment, codeEqual =>
      Lane.sumCode_eval domain.dualPrimal code input codePure pure environment codeEqual
  | _, .product left right, code, _, total, input, codePure, pure, environment, codeEqual =>
      (pair_eval _ _ pure environment).trans (Interface.congrBoth Prod.mk
        ((laneSumOf_eval left
            (.tabulate (.projectFirst (.tensorIndex (code.weaken (.index shape)) (.var .head))))
            total.1 (fun lane => (input lane).1) (first_pure (both (pure_weaken codePure _) rfl))
            (Pure.left pure) environment
            ((tabulate_eval _ _ environment).trans (funext fun lane =>
              (projectFirst_eval _ _ _).trans (congrArg Prod.fst
                ((tensorIndex_weaken_eval code _ codePure lane environment).trans
                  (congrFun codeEqual lane)))))).trans
          (congrArg Fiber.encode (laneFold_first (.product left right) total input _).symm))
        ((laneSumOf_eval right
            (.tabulate (.projectSecond (.tensorIndex (code.weaken (.index shape)) (.var .head))))
            total.2 (fun lane => (input lane).2) (second_pure (both (pure_weaken codePure _) rfl))
            (Pure.right pure) environment
            ((tabulate_eval _ _ environment).trans (funext fun lane =>
              (projectSecond_eval _ _ _).trans (congrArg Prod.snd
                ((tensorIndex_weaken_eval code _ codePure lane environment).trans
                  (congrFun codeEqual lane)))))).trans
          (congrArg Fiber.encode (laneFold_second (.product left right) total input _).symm)))
  | _, .tensor inner lanes, code, _, total, input, codePure, pure, environment, codeEqual =>
      (tabulate_eval _ pure environment).trans (funext fun index =>
        (laneSumOf_eval (context := .index inner :: context) lanes
            (ch% outer ⊢ ⟨lane ↦ code[lane][outer]⟩)
            (total index) (fun lane => input lane index)
            (both (both (pure_rename codePure (Renaming.skip _ (Renaming.weaken _))) rfl) rfl)
            pure (index, environment)
            (by
              funext lane
              simp only [phrase_eval, Var.get, Phrase.eval_rename, JDen.comap,
                Renaming.eval_skip, Renaming.eval_weaken, codeEqual]
              rfl)).trans
          (congrArg Fiber.encode (laneFold_lane (.tensor inner lanes) total input index _).symm))
  | _, .unit, _, _, _, _, _, _, _, _ | _, .bool, _, _, _, _, _, _, _, _
  | _, .atom, _, _, _, _, _, _, _, _ | _, .nat, _, _, _, _, _, _, _, _
  | _, .index _, _, _, _, _, _, _, _, _
  | _, .arrow _ _, _, _, _, _, _, _, _, _ | _, .data _ _ _, _, _, _, _, _, _, _, _
  | _, .thunk _ _, _, _, _, _, _, _, _, _ => rfl

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.PointReads.zero_eval {tapeContext context : Ctx}
    {ty : Ty} {point : Env base tapeContext → ty.denote base} :
    (reads : PointReads point) →
      (rename : Renaming tapeContext context) →
      (pure : Pure (PointReads.zero reads rename)) →
      (environment : Env base context) →
      (tape : Env base tapeContext) →
      Renaming.eval base rename environment = tape →
      (PointReads.zero reads rename).eval base pure environment =
        Fiber.encode (Fiber.zero ty (point tape))
  | .inl free, _, pure, environment, tape, _ => zeroCode_eval free (point tape) pure environment
  | .inr ⟨read, realizes⟩, rename, pure, environment, tape, same =>
      (zeroAt_eval ty (read.value.rename rename) (pure_rename read.pure rename) pure
          environment).trans
        (congrArg (fun value => Fiber.encode (Fiber.zero ty value))
          ((TapeRead.eval_rename read rename _ environment tape same).trans (realizes tape)))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.PointReads.zeroLane_eval {tapeContext context : Ctx}
    {shape : Shape} {element : Ty}
    {point : Env base tapeContext → (Ty.tensor shape element).denote base} :
    (reads : PointReads point) →
      (rename : Renaming tapeContext context) →
      (pure : Pure (PointReads.zeroLane reads rename)) →
      (lane : Shape.Index shape) →
      (environment : Env base context) →
      (tape : Env base tapeContext) →
      Renaming.eval base rename environment = tape →
      (PointReads.zeroLane reads rename).eval base pure (lane, environment) =
        Fiber.encode (Fiber.zero element (point tape lane))
  | .inl free, _, pure, lane, environment, tape, _ =>
      zeroCode_eval (SumFree.element free) (point tape lane) pure (lane, environment)
  | .inr ⟨read, realizes⟩, rename, pure, lane, environment, tape, same =>
      (zeroAt_eval element
          (.tensorIndex ((read.value.rename rename).weaken (.index shape)) (.var .head))
          (both (pure_weaken (pure_rename read.pure rename) _) rfl) pure (lane, environment)).trans
        (congrArg (fun value => Fiber.encode (Fiber.zero element value))
          ((tensorIndex_weaken_eval (read.value.rename rename) _ (pure_rename read.pure rename) lane
              environment).trans
            (congrFun
              ((TapeRead.eval_rename read rename _ environment tape same).trans (realizes tape))
              lane)))

/-! ### The code of each constructor -/

/-- A program's code evaluates to the encoded image of a fiber wherever the
renamed tape is `tape` and the input variable holds the fiber's code. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.EmitEval {tapeContext : Ctx} {source : Ty}
    {sourcePoint : Env base tapeContext → source.denote base} {target : Ty}
    {targetPoint : Env base tapeContext → target.denote base}
    (program : Lin tapeContext source sourcePoint target targetPoint) (reads : program.Reads) :
    Prop :=
  ∀ {context : Ctx} (rename : Renaming tapeContext context) (input : Var context (fiberTy source))
    (pure : Pure (program.emit reads rename input)) (environment : Env base context)
    (tape : Env base tapeContext) (fiber : Fiber source (sourcePoint tape)),
    Renaming.eval base rename environment = tape →
      input.get base environment = Fiber.encode fiber →
      (program.emit reads rename input).eval base pure environment =
        Fiber.encode (program.denote tape fiber)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_id {tapeContext : Ctx} {ty : Ty}
    {point : Env base tapeContext → ty.denote base} (reads : (Lin.id (point := point)).Reads) :
    (Lin.id (point := point)).EmitEval reads :=
  fun _ _ _ _ _ _ _ code => (var_eval _ _ _).trans code

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_zero {tapeContext : Ctx}
    {source target : Ty} {sourcePoint : Env base tapeContext → source.denote base}
    {targetPoint : Env base tapeContext → target.denote base}
    (reads : (Lin.zero (sourcePoint := sourcePoint) (targetPoint := targetPoint)).Reads) :
    (Lin.zero (sourcePoint := sourcePoint) (targetPoint := targetPoint)).EmitEval reads :=
  fun rename _ pure environment tape _ same _ =>
    PointReads.zero_eval reads.2 rename pure environment tape same

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_add {tapeContext : Ctx}
    {source target : Ty} {sourcePoint : Env base tapeContext → source.denote base}
    {targetPoint : Env base tapeContext → target.denote base}
    {left right : Lin tapeContext source sourcePoint target targetPoint}
    (reads : (Lin.add left right).Reads) (leftEval : left.EmitEval reads.2.1)
    (rightEval : right.EmitEval reads.2.2) : (Lin.add left right).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  exact letIn_eval_of _ _ pure environment
    (leftEval rename input _ environment tape fiber same code)
    (letIn_eval_of _ _ _ _
      (rightEval (Renaming.skip _ rename) input.tail _ _ tape fiber
        ((Renaming.eval_skip base rename _ environment).trans same) code)
      (addOf_eval (context := fiberTy target :: fiberTy target :: context) target
        (.var (.tail .head)) (.var .head) (left.denote tape fiber) (right.denote tape fiber)
        (fiberTy_total target) (fiberTy_total target) _ _ (var_eval _ _ _) (var_eval _ _ _)))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_compose {tapeContext : Ctx}
    {source middle target : Ty} {sourcePoint : Env base tapeContext → source.denote base}
    {middlePoint : Env base tapeContext → middle.denote base}
    {targetPoint : Env base tapeContext → target.denote base}
    {outer : Lin tapeContext middle middlePoint target targetPoint}
    {inner : Lin tapeContext source sourcePoint middle middlePoint}
    (reads : (Lin.compose outer inner).Reads) (outerEval : outer.EmitEval reads.2.1)
    (innerEval : inner.EmitEval reads.2.2) : (Lin.compose outer inner).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  exact letIn_eval_of _ _ pure environment
    (innerEval rename input _ environment tape fiber same code)
    (outerEval (Renaming.skip _ rename) .head _ _ tape (inner.denote tape fiber)
      ((Renaming.eval_skip base rename _ environment).trans same) rfl)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_transport {tapeContext : Ctx} {ty : Ty}
    {sourcePoint targetPoint : Env base tapeContext → ty.denote base} (free : SumFree ty)
    (reads : (Lin.transport (sourcePoint := sourcePoint) (targetPoint := targetPoint) free).Reads) :
    (Lin.transport (sourcePoint := sourcePoint) (targetPoint := targetPoint) free).EmitEval reads :=
  fun _ _ _ _ tape fiber _ code =>
    ((var_eval _ _ _).trans code).trans (Fiber.encode_transport free (targetPoint tape) fiber).symm

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_leaf {tapeContext : Ctx}
    {source target : Ty} {sourcePoint : Env base tapeContext → source.denote base}
    {targetPoint : Env base tapeContext → target.denote base} (sourceLeaf : RealLeaf source)
    (targetLeaf : RealLeaf target)
    (reads : (Lin.leaf (sourcePoint := sourcePoint) (targetPoint := targetPoint) sourceLeaf
      targetLeaf).Reads) :
    (Lin.leaf (sourcePoint := sourcePoint) (targetPoint := targetPoint) sourceLeaf
        targetLeaf).EmitEval
      reads := by
  intro context rename input pure environment tape fiber same code
  cases sourceLeaf with
  | real sourceLane =>
      cases targetLeaf with
      | real targetLane =>
          exact Lane.castCode_eval sourceLane targetLane (.var input) (laneTy_total _) pure
            environment fiber ((var_eval _ _ _).trans code)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_scale {tapeContext : Ctx} {ty : Ty}
    {point : Env base tapeContext → ty.denote base}
    (coefficient : TapeRead tapeContext (.real .all))
    (reads : (Lin.scale (point := point) coefficient).Reads) :
    (Lin.scale (point := point) coefficient).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  exact letIn_eval_of _ _ pure environment
    (TapeRead.eval_rename coefficient rename _ environment tape same)
    (scaleOf_eval (context := .real .all :: context) ty (.var .head) (.var input.tail)
      (coefficient.at tape) fiber rfl (fiberTy_total ty) _ _ (var_eval _ _ _)
      ((var_eval _ _ _).trans code))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_pair {tapeContext : Ctx}
    {source first second : Ty} {sourcePoint : Env base tapeContext → source.denote base}
    {firstPoint : Env base tapeContext → first.denote base}
    {secondPoint : Env base tapeContext → second.denote base}
    {left : Lin tapeContext source sourcePoint first firstPoint}
    {right : Lin tapeContext source sourcePoint second secondPoint}
    (reads : (Lin.pair left right).Reads) (leftEval : left.EmitEval reads.2.1)
    (rightEval : right.EmitEval reads.2.2) : (Lin.pair left right).EmitEval reads :=
  fun rename input pure environment tape fiber same code =>
    (pair_eval _ _ pure environment).trans (Interface.congrBoth Prod.mk
      (leftEval rename input (Lin.emit_pure left reads.2.1 rename input) environment tape fiber same
        code)
      (rightEval rename input (Lin.emit_pure right reads.2.2 rename input) environment tape fiber
        same code))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_unpair {tapeContext : Ctx}
    {first second target : Ty} {firstPoint : Env base tapeContext → first.denote base}
    {secondPoint : Env base tapeContext → second.denote base}
    {targetPoint : Env base tapeContext → target.denote base}
    {left : Lin tapeContext first firstPoint target targetPoint}
    {right : Lin tapeContext second secondPoint target targetPoint}
    (reads : (Lin.unpair left right).Reads) (leftEval : left.EmitEval reads.2.1)
    (rightEval : right.EmitEval reads.2.2) : (Lin.unpair left right).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  exact letIn_eval_of _ _ pure environment
    (letIn_eval_of _ _ _ _
      ((projectFirst_eval _ _ _).trans (congrArg Prod.fst ((var_eval _ _ _).trans code)))
      (leftEval (Renaming.skip _ rename) .head _ _ tape fiber.1
        ((Renaming.eval_skip base rename _ environment).trans same) rfl))
    (letIn_eval_of _ _ _ _
      (letIn_eval_of _ _ _ _
        ((projectSecond_eval _ _ _).trans
          (congrArg Prod.snd ((var_eval input.tail _ (_, environment)).trans code)))
        (rightEval (Renaming.skip _ (Renaming.skip _ rename)) .head _ _ tape fiber.2
          (((Renaming.eval_skip base _ _ _).trans
              (Renaming.eval_skip base rename _ environment)).trans
            same)
          rfl))
      (addOf_eval (context := fiberTy target :: fiberTy target :: context) target
        (.var (.tail .head)) (.var .head) (left.denote tape fiber.1) (right.denote tape fiber.2)
        (fiberTy_total target) (fiberTy_total target) _ _ (var_eval _ _ _) (var_eval _ _ _)))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_fst {tapeContext : Ctx} {first second : Ty}
    {point : Env base tapeContext → (Ty.product first second).denote base}
    (reads : (Lin.fst (point := point)).Reads) : (Lin.fst (point := point)).EmitEval reads :=
  fun _ _ _ _ _ _ _ code =>
    (projectFirst_eval _ _ _).trans (congrArg Prod.fst ((var_eval _ _ _).trans code))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_snd {tapeContext : Ctx} {first second : Ty}
    {point : Env base tapeContext → (Ty.product first second).denote base}
    (reads : (Lin.snd (point := point)).Reads) : (Lin.snd (point := point)).EmitEval reads :=
  fun _ _ _ _ _ _ _ code =>
    (projectSecond_eval _ _ _).trans (congrArg Prod.snd ((var_eval _ _ _).trans code))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_injectFirst {tapeContext : Ctx}
    {first second : Ty} {point : Env base tapeContext → (Ty.product first second).denote base}
    (reads : (Lin.injectFirst (point := point)).Reads) :
    (Lin.injectFirst (point := point)).EmitEval reads :=
  fun rename _ pure environment tape _ same code =>
    (pair_eval _ _ pure environment).trans (Interface.congrBoth Prod.mk ((var_eval _ _ _).trans code)
      (PointReads.zero_eval reads.2.second rename (PointReads.zero_pure reads.2.second rename)
        environment tape same))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_injectSecond {tapeContext : Ctx}
    {first second : Ty} {point : Env base tapeContext → (Ty.product first second).denote base}
    (reads : (Lin.injectSecond (point := point)).Reads) :
    (Lin.injectSecond (point := point)).EmitEval reads :=
  fun rename _ pure environment tape _ same code =>
    (pair_eval _ _ pure environment).trans (Interface.congrBoth Prod.mk
      (PointReads.zero_eval reads.2.first rename (PointReads.zero_pure reads.2.first rename)
        environment tape same)
      ((var_eval _ _ _).trans code))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_lane {tapeContext : Ctx} {shape : Shape}
    {element : Ty} {point : Env base tapeContext → (Ty.tensor shape element).denote base}
    (index : TapeRead tapeContext (.index shape))
    (reads : (Lin.lane (point := point) index).Reads) :
    (Lin.lane (point := point) index).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  refine (tensorIndex_eval _ _ pure environment).trans ?_
  rw [var_eval input, TapeRead.eval_rename index rename _ environment tape same, code]
  exact rfl

private theorem scatterAdd_single_eval {context : Ctx} {shape : Shape}
    (writtenIndex : Val context (.index shape)) (writtenPure : Pure writtenIndex)
    (input : Var context (.real .all))
    (pure : Pure (Phrase.scatterAdd (.real .all rfl)
      (Phrase.tabulate (Phrase.rat .all ⟨0, rfl⟩))
      (Phrase.tabulate (writtenIndex.weaken (.index [])))
      (Phrase.tabulate (.var input.tail))))
    (environment : Env base context)
    (lane : Shape.Index shape) :
    ((Phrase.scatterAdd (.real .all rfl)
      (Phrase.tabulate (Phrase.rat .all ⟨0, rfl⟩))
      (Phrase.tabulate (writtenIndex.weaken (.index [])))
      (Phrase.tabulate (.var input.tail))).eval base pure environment lane).val =
      if writtenIndex.eval base writtenPure environment = lane then
        (input.get base environment).val
      else
        Dedekind.zero := by
  rw [scatterAdd_eval]
  change Dedekind.add
      ((Phrase.tabulate (Phrase.rat .all ⟨0, rfl⟩)).eval base (Pure.left pure) environment lane).val
      (base.reduceAt .sum .all rfl (fun u : Shape.Index [] =>
        if Shape.indexEqual shape
            ((Phrase.tabulate (writtenIndex.weaken (.index []))).eval base (Pure.left (Pure.right pure)) environment u)
            lane
        then (Phrase.tabulate (.var input.tail)).eval base (Pure.right (Pure.right pure)) environment u
        else ⟨base.rat 0, base.rat_mem rfl⟩)).val = _
  rw [tabulate_eval]
  dsimp only
  rw [rat_eval, TensorAdjoint.reduceAt_all_eq_fold]
  have hZero : base.rat 0 = Dedekind.zero := Dedekind.ofRat_zero
  change Dedekind.add (base.rat 0) (Dedekind.add _ Dedekind.zero) = _
  rw [hZero, Dedekind.zero_add, Dedekind.add_zero]
  dsimp only
  rw [tabulate_eval]
  dsimp only
  simp only [Val.eval_weakened writtenIndex (.index []) _ writtenPure () environment]
  rw [tabulate_eval]
  dsimp only
  rw [var_eval]
  by_cases hit : writtenIndex.eval base writtenPure environment = lane
  · rw [ite_eq_left hit, ite_eq_left (Shape.indexEqual_iff.mpr hit)]
    rfl
  · rw [ite_eq_right hit, ite_eq_right (by intro h; exact hit (Shape.indexEqual_iff.mp h))]

private theorem write_tabulate_eval {tapeContext context : Ctx} {shape : Shape}
    {element : Ty} {point : Env base tapeContext → (Ty.tensor shape element).denote base}
    (index : TapeRead tapeContext (.index shape)) (reads : PointReads point)
    (rename : Renaming tapeContext context) (input : Var context (fiberTy element))
    (pure : Pure (Phrase.tabulate
      (Phrase.ite
        (Phrase.indexEq ((index.value.rename rename).weaken (.index shape)) (.var .head))
        (.var input.tail)
        (PointReads.zeroLane reads rename))))
    (environment : Env base context) (tape : Env base tapeContext)
    (fiber : Fiber element (point tape (index.at tape)))
    (same : Renaming.eval base rename environment = tape)
    (code : input.get base environment = Fiber.encode fiber) :
    (Phrase.tabulate
      (Phrase.ite
        (Phrase.indexEq ((index.value.rename rename).weaken (.index shape)) (.var .head))
        (.var input.tail)
        (PointReads.zeroLane reads rename))).eval base pure environment =
      Fiber.encode (Fiber.single (index.at tape) fiber) := by
  refine (tabulate_eval _ pure environment).trans (funext fun lane => ?_)
  show _ = Fiber.encode (Fiber.single (index.at tape) fiber lane)
  have indexEqual : ((index.value.rename rename).weaken (.index shape)).eval base
        (pure_weaken (pure_rename index.pure rename) _) (lane, environment) = index.at tape :=
    (Val.eval_weakened _ (.index shape) _ (pure_rename index.pure rename) lane environment).trans
      (TapeRead.eval_rename index rename _ environment tape same)
  by_cases hit : index.at tape = lane
  · subst hit
    rw [Fiber.single_self]
    refine (eval_ite_true _ _ _ _ _ ?_).trans ((var_eval _ _ _).trans code)
    simp only [phrase_eval, Var.get]
    exact (congrArg (fun value => Shape.indexEqual shape value (index.at tape)) indexEqual).trans
      (Shape.indexEqual_iff.mpr rfl)
  · rw [Fiber.single_other hit]
    refine (eval_ite_false _ _ _ _ _ ?_).trans
      (PointReads.zeroLane_eval reads rename _ lane environment tape same)
    simp only [phrase_eval, Var.get]
    exact (congrArg (fun value => Shape.indexEqual shape value lane) indexEqual).trans
      (Bool.eq_false_iff.mpr fun equal => hit (Shape.indexEqual_iff.mp equal))

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_write {tapeContext : Ctx} {shape : Shape}
    {element : Ty} {point : Env base tapeContext → (Ty.tensor shape element).denote base}
    (index : TapeRead tapeContext (.index shape))
    (reads : (Lin.write (point := point) index).Reads) :
    (Lin.write (point := point) index).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  cases element with
  | real domain =>
      cases domain with
      | unitInterval => exact funext fun _ => rfl
      | all | nonneg | positive | nonzero | aboveMinusOne =>
          dsimp only [Lin.emit, emitWrite] at pure ⊢
          refine funext fun lane => Subtype.ext ?_
          have hSc := scatterAdd_single_eval (index.value.rename rename)
            (pure_rename index.pure rename) input pure environment lane
          rw [TapeRead.eval_rename index rename _ environment tape same] at hSc
          refine hSc.trans ?_
          show _ = (Fiber.encode (Fiber.single (index.at tape) fiber lane)).val
          by_cases hit : index.at tape = lane
          · subst hit
            rw [ite_eq_left rfl, Fiber.single_self]
            exact congrArg Subtype.val code
          · rw [ite_eq_right hit, Fiber.single_other hit]
            rfl
  | unit | bool | atom | nat | index _ | product _ _ | sum _ _ | tensor _ _ | arrow _ _
  | data _ _ _ | thunk _ _ =>
      dsimp only [Lin.emit, emitWrite] at pure ⊢
      exact write_tabulate_eval index reads.2 rename input pure environment tape fiber same code

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_sum {tapeContext : Ctx} {shape : Shape}
    {element : Ty} {point : Env base tapeContext → (Ty.tensor shape element).denote base}
    {total : Env base tapeContext → element.denote base} (free : SumFree element)
    (reads : (Lin.sum (point := point) (total := total) free).Reads) :
    (Lin.sum (point := point) (total := total) free).EmitEval reads :=
  fun _ input pure environment tape fiber _ code =>
    laneSumOf_eval free (.var input) (total tape) fiber (fiberTy_total _) pure environment
      ((var_eval _ _ _).trans code)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_broadcast {tapeContext : Ctx}
    {shape : Shape} {element : Ty}
    {point : Env base tapeContext → (Ty.tensor shape element).denote base}
    {total : Env base tapeContext → element.denote base} (free : SumFree element)
    (reads : (Lin.broadcast (point := point) (total := total) free).Reads) :
    (Lin.broadcast (point := point) (total := total) free).EmitEval reads :=
  fun _ input pure environment _ fiber _ code =>
    (tabulate_eval _ pure environment).trans (funext fun lane =>
      ((var_eval input.tail _ (lane, environment)).trans code).trans
        (Fiber.encode_transport free _ fiber).symm)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_map {tapeContext : Ctx} {shape : Shape}
    {source target : Ty} {sourcePoint : Env base tapeContext → (Ty.tensor shape source).denote base}
    {targetPoint : Env base tapeContext → (Ty.tensor shape target).denote base}
    {body : Lin (.index shape :: tapeContext) source (fun env => sourcePoint env.2 env.1) target
      (fun env => targetPoint env.2 env.1)}
    (reads : (Lin.map body).Reads) (bodyEval : body.EmitEval reads.2) :
    (Lin.map body).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  refine (tabulate_eval _ pure environment).trans (funext fun lane => ?_)
  exact letIn_eval_of _ _ _ _
    ((tensorIndex_eval _ _ _ _).trans (Interface.congrBoth
      (fun (tensor : (Ty.tensor shape (fiberTy source)).denote base) index => tensor index)
      ((var_eval input.tail _ (lane, environment)).trans code) (var_eval _ _ _)))
    (bodyEval (Renaming.skip _ (Renaming.lift rename)) .head _ _ (lane, tape) (fiber lane)
      ((Renaming.eval_skip base _ _ _).trans
        ((Renaming.eval_lift base rename lane environment).trans (congrArg (Prod.mk lane) same)))
      rfl)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_case {tapeContext : Ctx}
    {first second side target : Ty} (tag : TapeRead tapeContext (.sum first second))
    {sidePoint : Env base tapeContext → side.denote base}
    {targetPoint : Env base tapeContext → target.denote base}
    {onLeft : Lin (first :: tapeContext) (.product first side) (fun env => (env.1, sidePoint env.2))
      target (fun env => targetPoint env.2)}
    {onRight : Lin (second :: tapeContext) (.product second side)
      (fun env => (env.1, sidePoint env.2)) target (fun env => targetPoint env.2)}
    (reads : (Lin.case tag onLeft onRight).Reads) (leftEval : onLeft.EmitEval reads.2.1)
    (rightEval : onRight.EmitEval reads.2.2) : (Lin.case tag onLeft onRight).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  have step : ∀ (value : (Ty.sum first second).denote base)
      (fiber : Fiber (.product (.sum first second) side) (value, sidePoint tape)),
      (tag.value.rename rename).eval base (pure_rename tag.pure rename) environment = value →
        input.get base environment = Fiber.encode fiber →
        ((Lin.case tag onLeft onRight).emit reads rename input).eval base pure environment =
          Fiber.encode (caseApply (sidePoint := sidePoint tape) (targetPoint := targetPoint tape)
            (fun value => onLeft.denote (value, tape)) (fun value => onRight.denote (value, tape))
            value fiber) := by
    intro value
    cases value with
    | inl value =>
        intro fiber tagEqual code
        refine (eval_cases_inl _ _ _ pure environment tagEqual).trans ?_
        refine (eval_cases_inl (.projectFirst (.var input.tail)) _ _ _ (value, environment)
            ((projectFirst_eval _ _ _).trans
              (congrArg Prod.fst ((var_eval input.tail _ (value, environment)).trans code)))).trans
          ?_
        exact letIn_eval_of _ _ _ _
          ((pair_eval _ _ _ _).trans (Interface.congrBoth Prod.mk (var_eval _ _ _)
            ((projectSecond_eval _ _ _).trans (congrArg Prod.snd
              ((var_eval input.tail.tail _ (_, (value, environment))).trans code)))))
          (leftEval (Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))) .head _ _
            (value, tape) fiber
            ((Renaming.eval_skip base _ _ _).trans ((Renaming.eval_skip base _ _ _).trans
              ((Renaming.eval_lift base rename value environment).trans
                (congrArg (Prod.mk value) same))))
            rfl)
    | inr value =>
        intro fiber tagEqual code
        refine (eval_cases_inr _ _ _ pure environment tagEqual).trans ?_
        refine (eval_cases_inr (.projectFirst (.var input.tail)) _ _ _ (value, environment)
            ((projectFirst_eval _ _ _).trans
              (congrArg Prod.fst ((var_eval input.tail _ (value, environment)).trans code)))).trans
          ?_
        exact letIn_eval_of _ _ _ _
          ((pair_eval _ _ _ _).trans (Interface.congrBoth Prod.mk (var_eval _ _ _)
            ((projectSecond_eval _ _ _).trans (congrArg Prod.snd
              ((var_eval input.tail.tail _ (_, (value, environment))).trans code)))))
          (rightEval (Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))) .head _ _
            (value, tape) fiber
            ((Renaming.eval_skip base _ _ _).trans ((Renaming.eval_skip base _ _ _).trans
              ((Renaming.eval_lift base rename value environment).trans
                (congrArg (Prod.mk value) same))))
            rfl)
  exact step (tag.at tape) fiber (TapeRead.eval_rename tag rename _ environment tape same) code

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_cocase {tapeContext : Ctx}
    {first second side target : Ty} (tag : TapeRead tapeContext (.sum first second))
    {sidePoint : Env base tapeContext → side.denote base}
    {targetPoint : Env base tapeContext → target.denote base}
    {onLeft : Lin (first :: tapeContext) target (fun env => targetPoint env.2) (.product first side)
      (fun env => (env.1, sidePoint env.2))}
    {onRight : Lin (second :: tapeContext) target (fun env => targetPoint env.2)
      (.product second side) (fun env => (env.1, sidePoint env.2))}
    (reads : (Lin.cocase tag onLeft onRight).Reads) (leftEval : onLeft.EmitEval reads.2.1)
    (rightEval : onRight.EmitEval reads.2.2) : (Lin.cocase tag onLeft onRight).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  have step : ∀ value : (Ty.sum first second).denote base,
      (tag.value.rename rename).eval base (pure_rename tag.pure rename) environment = value →
        ((Lin.cocase tag onLeft onRight).emit reads rename input).eval base pure environment =
          Fiber.encode (cocaseApply (sidePoint := sidePoint tape) (targetPoint := targetPoint tape)
            (fun value => onLeft.denote (value, tape)) (fun value => onRight.denote (value, tape))
            value fiber) := by
    intro value
    cases value with
    | inl value =>
        intro tagEqual
        refine (eval_cases_inl _ _ _ pure environment tagEqual).trans ?_
        exact letIn_eval_of _ _ _ _
          (leftEval (Renaming.lift rename) input.tail _ _ (value, tape) fiber
            ((Renaming.eval_lift base rename value environment).trans
              (congrArg (Prod.mk value) same))
            code)
          (by simp only [phrase_eval, Var.get] <;> exact rfl)
    | inr value =>
        intro tagEqual
        refine (eval_cases_inr _ _ _ pure environment tagEqual).trans ?_
        exact letIn_eval_of _ _ _ _
          (rightEval (Renaming.lift rename) input.tail _ _ (value, tape) fiber
            ((Renaming.eval_lift base rename value environment).trans
              (congrArg (Prod.mk value) same))
            code)
          (by simp only [phrase_eval, Var.get] <;> exact rfl)
  exact step (tag.at tape) (TapeRead.eval_rename tag rename _ environment tape same)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_select {tapeContext : Ctx}
    {source target : Ty} (condition : TapeRead tapeContext .bool)
    {sourceTrue sourceFalse : Env base tapeContext → source.denote base}
    {targetTrue targetFalse : Env base tapeContext → target.denote base}
    {onTrue : Lin tapeContext source sourceTrue target targetTrue}
    {onFalse : Lin tapeContext source sourceFalse target targetFalse}
    (reads : (Lin.select condition onTrue onFalse).Reads) (trueEval : onTrue.EmitEval reads.onTrue)
    (falseEval : onFalse.EmitEval reads.onFalse) :
    (Lin.select condition onTrue onFalse).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  have step : ∀ (value : Bool)
      (fiber : Fiber source (cond value (sourceTrue tape) (sourceFalse tape))),
      (condition.value.rename rename).eval base (pure_rename condition.pure rename) environment =
          value →
        input.get base environment = Fiber.encode fiber →
        ((Lin.select condition onTrue onFalse).emit reads rename input).eval base pure environment =
          Fiber.encode (selectApply (onTrue.denote tape) (onFalse.denote tape) value fiber) := by
    intro value
    cases value with
    | true =>
        intro fiber conditionEqual code
        exact (eval_ite_true _ _ _ pure environment conditionEqual).trans
          (trueEval rename input _ environment tape fiber same code)
    | false =>
        intro fiber conditionEqual code
        exact (eval_ite_false _ _ _ pure environment conditionEqual).trans
          (falseEval rename input _ environment tape fiber same code)
  exact step (condition.at tape) fiber
    (TapeRead.eval_rename condition rename _ environment tape same) code

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_foldForward {tapeContext : Ctx}
    {element accumulator captured : Ty} (free : SumFree accumulator)
    (list : TapeRead tapeContext (.list element))
    {initial final : Env base tapeContext → accumulator.denote base}
    {capturedPoint : Env base tapeContext → captured.denote base}
    {before after : Env base (element :: tapeContext) → accumulator.denote base}
    {step : Lin (element :: tapeContext) (.product accumulator captured)
      (fun env => (before env, capturedPoint env.2)) accumulator after}
    (reads : (Lin.foldForward (initial := initial) (final := final) free list step).Reads)
    (stepEval : step.EmitEval reads.forwardStep) :
    (Lin.foldForward (initial := initial) (final := final) free list step).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  obtain ⟨stepPure, initialPure, valuesPure⟩ := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure
  refine (Surface.Derived.ListLaw.eval_foldValue base stepPure initialPure valuesPure
      environment).trans
    ?_
  rw [TapeRead.eval_rename list rename _ environment tape same]
  show _ = Fiber.encode (foldForwardApply free (fun entry => step.denote (entry, tape))
    (Surface.Derived.ListLaw.denoteDecode base _ (list.at tape)) fiber.1 fiber.2)
  generalize Surface.Derived.ListLaw.denoteDecode base _ (list.at tape) = entries
  induction entries with
  | nil =>
      exact ((projectFirst_eval _ _ _).trans
          (congrArg Prod.fst ((var_eval _ _ _).trans code))).trans
        (Fiber.encode_transport free _ fiber.1).symm
  | cons entry rest restEqual =>
      rw [List.foldr_cons]
      refine (lam2_eval _ _ _ _ _).trans ?_
      exact letIn_eval_of _ _ _ _
        (code := Fiber.encode (ty := .product accumulator captured)
          (value := (before (entry, tape), capturedPoint tape))
          (Fiber.transport free (before (entry, tape))
              (foldForwardApply (initial := initial tape) (final := final tape)
                (capturedPoint := capturedPoint tape) (before := fun entry => before (entry, tape))
                (after := fun entry => after (entry, tape)) free
                (fun entry => step.denote (entry, tape)) rest fiber.1 fiber.2),
            fiber.2))
        ((pair_eval _ _ _ _).trans (Interface.congrBoth Prod.mk
          ((var_eval _ _ _).trans (restEqual.trans (Fiber.encode_transport free _ _).symm))
          ((projectSecond_eval _ _ _).trans (by
            simp only [Phrase.eval_rename, JDen.comap, Renaming.eval_skip, Renaming.eval_weaken,
              phrase_eval]
            exact congrArg Prod.snd code))))
        ((stepEval (Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))) .head _ _
            (entry, tape)
            (Fiber.transport free (before (entry, tape))
                (foldForwardApply (initial := initial tape) (final := final tape)
                  (capturedPoint := capturedPoint tape)
                  (before := fun entry => before (entry, tape))
                  (after := fun entry => after (entry, tape)) free
                  (fun entry => step.denote (entry, tape)) rest fiber.1 fiber.2),
              fiber.2)
            ((Renaming.eval_skip base _ _ _).trans ((Renaming.eval_skip base _ _ _).trans
              ((Renaming.eval_lift base rename entry environment).trans
                (congrArg (Prod.mk entry) same))))
            rfl).trans
          (Fiber.encode_transport free (final tape) _).symm)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_foldReverse {tapeContext : Ctx}
    {element accumulator captured : Ty} (free : SumFree accumulator)
    (list : TapeRead tapeContext (.list element))
    {initial final : Env base tapeContext → accumulator.denote base}
    {capturedPoint : Env base tapeContext → captured.denote base}
    {before after : Env base (element :: tapeContext) → accumulator.denote base}
    {step : Lin (element :: tapeContext) accumulator after (.product accumulator captured)
      (fun env => (before env, capturedPoint env.2))}
    (reads : (Lin.foldReverse (initial := initial) (final := final) free list step).Reads)
    (stepEval : step.EmitEval reads.reverseStep) :
    (Lin.foldReverse (initial := initial) (final := final) free list step).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  refine (app_eval _ _ pure environment).trans ?_
  obtain ⟨stepPure, initialPure, valuesPure⟩ := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left pure)
  rw [Surface.Derived.ListLaw.eval_foldValue base stepPure initialPure valuesPure environment,
    TapeRead.eval_rename list rename _ environment tape same, var_eval input]
  show List.foldr
      (β := Ty.denote (.arrow (fiberTy accumulator) (fiberTy (.product accumulator captured))) base)
      _ _ (Surface.Derived.ListLaw.denoteDecode base _ (list.at tape))
      (input.get base environment) =
    Fiber.encode (foldReverseApply (initial := initial tape) (final := final tape)
      (capturedPoint := capturedPoint tape) (before := fun entry => before (entry, tape))
      (after := fun entry => after (entry, tape)) free (fun entry => step.denote (entry, tape))
      (Surface.Derived.ListLaw.denoteDecode base _ (list.at tape)) fiber)
  generalize input.get base environment = start at code ⊢
  generalize Surface.Derived.ListLaw.denoteDecode base _ (list.at tape) = entries
  induction entries generalizing start fiber with
  | nil =>
      simp only [List.foldr_nil, phrase_eval, Var.get]
      exact Interface.congrBoth Prod.mk (code.trans (Fiber.encode_transport free _ fiber).symm)
        ((Val.eval_weakened _ _ _ (PointReads.zero_pure reads.reverseCaptured rename) start
            environment).trans
          (PointReads.zero_eval reads.reverseCaptured rename _ environment tape same))
  | cons entry rest restEqual =>
      rw [List.foldr_cons]
      refine (lam3_eval _ _ _ _ _ _).trans ?_
      have restCode := restEqual
        (Fiber.transport free (final tape)
          (step.denote (entry, tape) (Fiber.transport free (after (entry, tape)) fiber)).1)
        _ (Fiber.encode_transport free (final tape) _).symm
      exact letIn_eval_of _ _ _ _
        (stepEval (Renaming.skip _ (Renaming.skip _ (Renaming.lift rename))) .head _ _ (entry, tape)
          (Fiber.transport free (after (entry, tape)) fiber)
          ((Renaming.eval_skip base _ _ _).trans ((Renaming.eval_skip base _ _ _).trans
            ((Renaming.eval_lift base rename entry environment).trans
              (congrArg (Prod.mk entry) same))))
          (code.trans (Fiber.encode_transport free _ fiber).symm))
        (letIn_eval_of _ _ _ _
          ((app_eval _ _ _ _).trans
            (Eq.trans
              (by rw [var_eval, projectFirst_eval, var_eval] <;> exact rfl) restCode))
          ((pair_eval _ _ _ _).trans (Interface.congrBoth Prod.mk
            (by
              exact (projectFirst_eval _ _ _).trans
                ((congrArg Prod.fst (var_eval _ _ _)).trans rfl))
            (addOf_eval
              (context := fiberTy (.product accumulator captured) ::
                fiberTy (.product accumulator captured) ::
                fiberTy accumulator ::
                .arrow (fiberTy accumulator) (fiberTy (.product accumulator captured)) ::
                element ::
                context)
              captured (.projectSecond (.var .head)) (.projectSecond (.var (.tail .head)))
              (foldReverseApply (initial := initial tape) (final := final tape)
                (capturedPoint := capturedPoint tape) (before := fun entry => before (entry, tape))
                (after := fun entry => after (entry, tape)) free
                (fun entry => step.denote (entry, tape)) rest
                (Fiber.transport free (final tape)
                  (step.denote (entry, tape)
                    (Fiber.transport free (after (entry, tape)) fiber)).1)).2
              (step.denote (entry, tape) (Fiber.transport free (after (entry, tape)) fiber)).2
              (second_pure (left := accumulator) (right := captured)
                (fiberTy_total (.product accumulator captured)))
              (second_pure (left := accumulator) (right := captured)
                (fiberTy_total (.product accumulator captured)))
              _ _
              (by
                exact (projectSecond_eval _ _ _).trans
                  ((congrArg Prod.snd (var_eval _ _ _)).trans rfl))
              (by
                exact (projectSecond_eval _ _ _).trans
                  ((congrArg Prod.snd (var_eval _ _ _)).trans rfl))))))

private theorem renaming_eval_comp {a b c : Ctx} (r : Renaming a b) (rename : Renaming b c)
    (environment : Env base c) :
    Renaming.eval base (fun v => rename (r v)) environment =
      Renaming.eval base r (Renaming.eval base rename environment) := by
  apply Env.ext
  intro _ _
  simp only [Renaming.eval, Var.get_tabulate]

theorem widenTensorToAll_eval {context : Ctx} {shape : Shape} :
    {domain : Domain} → (tensor : Val context (.tensor shape (.real domain))) →
    (tensorPure : Pure tensor) → (pure : Pure (widenTensorToAll tensor)) →
    (environment : Env base context) → (idx : Shape.Index shape) →
    ((widenTensorToAll tensor).eval base pure environment idx).val =
      (tensor.eval base tensorPure environment idx).val
  | .all, _, _, _, _, _ => rfl
  | .nonneg, tensor, tensorPure, pure, environment, idx
  | .positive, tensor, tensorPure, pure, environment, idx
  | .nonzero, tensor, tensorPure, pure, environment, idx
  | .aboveMinusOne, tensor, tensorPure, pure, environment, idx
  | .unitInterval, tensor, tensorPure, pure, environment, idx => by
      dsimp only [widenTensorToAll] at pure ⊢
      rw [tabulate_eval]
      simp only [phrase_eval, UnaryOp.eval, Var.get]
      exact congrArg (fun t => (t idx).val)
        (Val.eval_weakened tensor (.index shape) _ tensorPure idx environment)

private theorem dotGeneralAt_shape_eq {lhsShape rhsShape s1 s2 : Shape}
    (spec : DotGeneralSpec)
    (v1 : spec.outputShape? lhsShape rhsShape = some s1)
    (v2 : spec.outputShape? lhsShape rhsShape = some s2)
    (h : s1 = s2)
    (lhs : Shape.Index lhsShape → base.Refined .all)
    (rhs : Shape.Index rhsShape → base.Refined .all)
    (idx : Shape.Index s2) :
    base.dotGeneralAt spec v2 .all rfl lhs rhs idx =
      base.dotGeneralAt spec v1 .all rfl lhs rhs (TensorAdjoint.castIndex h.symm idx) := by
  subst h
  rfl

private theorem emitDotGeneralLeftAll_eval {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor lhsShape (.real .all)))
    (rhs : Val context (.tensor rhsShape (.real .all))) (rhsPure : Pure rhs)
    (pure : Pure (emitDotGeneralLeftAll spec valid input rhs))
    (environment : Env base context) (outIdx : Shape.Index outShape) :
    ((emitDotGeneralLeftAll spec valid input rhs).eval base pure environment outIdx).val =
      Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
        Dedekind.mul
          ((input.get base environment) (spec.lhsIndex valid outIdx kIdx)).val
          ((rhs.eval base rhsPure environment) (spec.rhsIndex valid outIdx kIdx)).val := by
  unfold emitDotGeneralLeftAll at pure ⊢
  rw [dotGeneral_eval]
  change (base.dotGeneralAt spec valid .all rfl _ _ outIdx).val = _
  simp only [Base.dotGeneralAt, TensorAdjoint.reduceAt_all_eq_fold]
  refine TensorAdjoint.fold_congr fun kIdx => ?_
  rw [var_eval]
  rfl

private theorem eval_dite_pos {context : Ctx} {ty : Ty} {P : Prop} [d : Decidable P] (h : P)
    (t : P → Val context ty) (e : ¬P → Val context ty)
    (pure : Pure (dite P t e)) (env : Env base context) :
    (dite P t e).eval base pure env = (t h).eval base (by rwa [dite_eq_left h] at pure) env := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem eval_dite_neg {context : Ctx} {ty : Ty} {P : Prop} [d : Decidable P] (h : ¬P)
    (t : P → Val context ty) (e : ¬P → Val context ty)
    (pure : Pure (dite P t e)) (env : Env base context) :
    (dite P t e).eval base pure env = (e h).eval base (by rwa [dite_eq_right h] at pure) env := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem emitDotGeneralLeftTAll_eval {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor outShape (.real .all)))
    (rhs : Val context (.tensor rhsShape (.real .all))) (rhsPure : Pure rhs)
    (pure : Pure (emitDotGeneralLeftTAll spec valid input rhs))
    (environment : Env base context) (lhsIdx : Shape.Index lhsShape) :
    ((emitDotGeneralLeftTAll spec valid input rhs).eval base pure environment lhsIdx).val =
      Shape.fold Dedekind.add Dedekind.zero fun rFreeIdx =>
        let bk := TensorAdjoint.bwdL spec valid lhsIdx rFreeIdx
        Dedekind.mul
          ((input.get base environment) bk.1).val
          ((rhs.eval base rhsPure environment) (spec.rhsIndex valid bk.1 bk.2)).val := by
  unfold emitDotGeneralLeftTAll emitDotGeneralLeftAll at pure ⊢
  by_cases hCanon : TensorAdjoint.lhsGradIsCanonical spec lhsShape rhsShape = true
  · rw [eval_dite_pos hCanon]
    rw [dotGeneral_eval]
    change (base.dotGeneralAt (TensorAdjoint.lhsGradSpec spec lhsShape rhsShape) _ .all rfl _ _ lhsIdx).val = _
    rw [dotGeneralAt_shape_eq _ (TensorAdjoint.lhsGradSpec_outputShape? spec valid) _
      (TensorAdjoint.lhsGradSpec_outputShape_canonical spec valid hCanon),
      TensorAdjoint.dotGeneralAt_lhsGradSpec_canonical spec valid hCanon]
    refine TensorAdjoint.fold_congr fun rFreeIdx => ?_
    rw [var_eval]
  · rw [eval_dite_neg hCanon]
    refine congrArg Subtype.val (congrFun (letIn_eval_of _ _ _ environment
      (dotGeneral_eval _ _ _ _ _ _ environment)
      (tabulate_eval _ _ _)) lhsIdx) |>.trans ?_
    dsimp only
    rw [tensorIndex_eval, var_eval, tensorIndex_eval, literal_eval, var_eval, var_eval]
    change (base.dotGeneralAt (TensorAdjoint.lhsGradSpec spec lhsShape rhsShape)
      (TensorAdjoint.lhsGradSpec_outputShape? spec valid) .all rfl _ _
      (Shape.Curried.apply (curriedOfFn (TensorAdjoint.lhsGradOutIdx spec valid)) lhsIdx)).val = _
    rw [curriedOfFn_apply, TensorAdjoint.dotGeneralAt_lhsGradSpec spec valid]

private theorem emitDotGeneralRightAll_eval {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor rhsShape (.real .all)))
    (lhs : Val context (.tensor lhsShape (.real .all))) (lhsPure : Pure lhs)
    (pure : Pure (emitDotGeneralRightAll spec valid input lhs))
    (environment : Env base context) (outIdx : Shape.Index outShape) :
    ((emitDotGeneralRightAll spec valid input lhs).eval base pure environment outIdx).val =
      Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
        Dedekind.mul
          ((lhs.eval base lhsPure environment) (spec.lhsIndex valid outIdx kIdx)).val
          ((input.get base environment) (spec.rhsIndex valid outIdx kIdx)).val := by
  unfold emitDotGeneralRightAll at pure ⊢
  rw [dotGeneral_eval]
  change (base.dotGeneralAt spec valid .all rfl _ _ outIdx).val = _
  simp only [Base.dotGeneralAt, TensorAdjoint.reduceAt_all_eq_fold]
  refine TensorAdjoint.fold_congr fun kIdx => ?_
  rw [var_eval]
  rfl

private theorem emitDotGeneralRightTAll_eval {context : Ctx} {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (input : Var context (.tensor outShape (.real .all)))
    (lhs : Val context (.tensor lhsShape (.real .all))) (lhsPure : Pure lhs)
    (pure : Pure (emitDotGeneralRightTAll spec valid input lhs))
    (environment : Env base context) (rhsIdx : Shape.Index rhsShape) :
    ((emitDotGeneralRightTAll spec valid input lhs).eval base pure environment rhsIdx).val =
      Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
        let bk := TensorAdjoint.bwdR spec valid rhsIdx lFreeIdx
        Dedekind.mul
          ((lhs.eval base lhsPure environment) (spec.lhsIndex valid bk.1 bk.2)).val
          ((input.get base environment) bk.1).val := by
  unfold emitDotGeneralRightTAll emitDotGeneralRightAll emitDotGeneralLeftAll at pure ⊢
  by_cases hCanon : TensorAdjoint.rhsGradIsCanonical spec lhsShape rhsShape = true
  · rw [eval_dite_pos hCanon]
    rw [dotGeneral_eval]
    change (base.dotGeneralAt (TensorAdjoint.rhsGradSpec spec lhsShape) _ .all rfl _ _ rhsIdx).val = _
    rw [dotGeneralAt_shape_eq _ (TensorAdjoint.rhsGradSpec_outputShape? spec valid) _
      (TensorAdjoint.rhsGradSpec_outputShape_canonical spec valid hCanon),
      TensorAdjoint.dotGeneralAt_rhsGradSpec_canonical spec valid hCanon]
    refine TensorAdjoint.fold_congr fun lFreeIdx => ?_
    rw [var_eval]
  · rw [eval_dite_neg hCanon]
    by_cases hSwap : TensorAdjoint.rhsGradSwapIsCanonical spec lhsShape rhsShape = true
    · rw [eval_dite_pos hSwap]
      rw [dotGeneral_eval]
      change (base.dotGeneralAt (TensorAdjoint.rhsGradSwapSpec spec lhsShape) _ .all rfl _ _ rhsIdx).val = _
      rw [dotGeneralAt_shape_eq _ (TensorAdjoint.rhsGradSwapSpec_outputShape? spec valid) _
        (TensorAdjoint.rhsGradSwapSpec_outputShape_canonical spec valid hSwap),
        TensorAdjoint.dotGeneralAt_rhsGradSwapSpec_canonical spec valid hSwap]
      refine TensorAdjoint.fold_congr fun lFreeIdx => ?_
      rw [var_eval]
    · rw [eval_dite_neg hSwap]
      refine congrArg Subtype.val (congrFun (letIn_eval_of _ _ _ environment
        (dotGeneral_eval _ _ _ _ _ _ environment)
        (tabulate_eval _ _ _)) rhsIdx) |>.trans ?_
      dsimp only
      rw [tensorIndex_eval, var_eval, tensorIndex_eval, literal_eval, var_eval, var_eval]
      change (base.dotGeneralAt (TensorAdjoint.rhsGradSpec spec lhsShape)
        (TensorAdjoint.rhsGradSpec_outputShape? spec valid) .all rfl _ _
        (Shape.Curried.apply (curriedOfFn (TensorAdjoint.rhsGradOutIdx spec valid)) rhsIdx)).val = _
      rw [curriedOfFn_apply, TensorAdjoint.dotGeneralAt_rhsGradSpec spec valid]

private theorem emitScatterAddUpdatesAll_eval {context : Ctx} {targetShape updateShape : Shape}
    (input : Var context (.tensor updateShape (.real .all)))
    (indices : Val context (.tensor updateShape (.index targetShape))) (indicesPure : Pure indices)
    (pure : Pure (emitScatterAddUpdatesAll input indices))
    (environment : Env base context) (position : Shape.Index targetShape) :
    ((emitScatterAddUpdatesAll input indices).eval base pure environment position).val =
      Shape.fold Dedekind.add Dedekind.zero fun u =>
        if Shape.indexEqual targetShape (indices.eval base indicesPure environment u) position then
          ((input.get base environment) u).val
        else
          Dedekind.zero := by
  unfold emitScatterAddUpdatesAll at pure ⊢
  rw [scatterAdd_eval]
  change Dedekind.add
      ((Phrase.tabulate (Phrase.rat .all ⟨0, rfl⟩)).eval base (Pure.left pure) environment position).val
      (base.reduceAt .sum .all rfl (fun u =>
        if Shape.indexEqual targetShape (indices.eval base (Pure.left (Pure.right pure)) environment u) position
        then (Phrase.var input).eval base (Pure.right (Pure.right pure)) environment u
        else ⟨base.rat 0, base.rat_mem rfl⟩)).val = _
  rw [tabulate_eval]
  dsimp only
  rw [rat_eval, TensorAdjoint.reduceAt_all_eq_fold]
  have hZero : base.rat 0 = Dedekind.zero := Dedekind.ofRat_zero
  change Dedekind.add (base.rat 0) _ = _
  rw [hZero, Dedekind.zero_add]
  refine TensorAdjoint.fold_congr fun u => ?_
  by_cases hit : Shape.indexEqual targetShape (indices.eval base indicesPure environment u) position = true
  · rw [ite_eq_left hit, ite_eq_left hit, var_eval]
  · rw [ite_eq_right hit, ite_eq_right hit]

private theorem emitGatherAll_eval {context : Ctx} {targetShape updateShape : Shape}
    (input : Var context (.tensor targetShape (.real .all)))
    (indices : Val context (.tensor updateShape (.index targetShape))) (indicesPure : Pure indices)
    (pure : Pure (emitGatherAll input indices))
    (environment : Env base context) (u : Shape.Index updateShape) :
    (emitGatherAll input indices).eval base pure environment u =
      (input.get base environment) (indices.eval base indicesPure environment u) := by
  simp only [emitGatherAll, phrase_eval, Var.get, Phrase.weaken, Phrase.eval_rename,
    JDen.comap, Renaming.eval_weaken]

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_withLocal {tapeContext : Ctx}
    {bound source target : Ty} (localVal : TapeRead tapeContext bound)
    {sourcePoint : Env base (bound :: tapeContext) → source.denote base}
    {targetPoint : Env base (bound :: tapeContext) → target.denote base}
    {body : Lin (bound :: tapeContext) source sourcePoint target targetPoint}
    (reads : (Lin.withLocal localVal body).Reads) (bodyEval : body.EmitEval reads.2) :
    (Lin.withLocal localVal body).EmitEval reads :=
  fun rename input pure environment tape fiber same code =>
    letIn_eval_of _ _ pure environment
      (TapeRead.eval_rename localVal rename _ environment tape same)
      (bodyEval (Renaming.lift rename) input.tail _ (localVal.at tape, environment)
        (localVal.at tape, tape) fiber
        ((Renaming.eval_lift base rename (localVal.at tape) environment).trans
          (congrArg (Prod.mk (localVal.at tape)) same))
        code)

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_rebind {sourceCtx targetCtx : Ctx}
    (r : Renaming sourceCtx targetCtx) {source target : Ty}
    {sourcePoint : Env base sourceCtx → source.denote base}
    {targetPoint : Env base sourceCtx → target.denote base}
    {body : Lin sourceCtx source sourcePoint target targetPoint}
    (reads : (Lin.rebind r body).Reads) (bodyEval : body.EmitEval reads.2) :
    (Lin.rebind r body).EmitEval reads :=
  fun rename input pure environment tape fiber same code =>
    bodyEval (fun v => rename (r v)) input pure environment (Renaming.eval base r tape) fiber
      ((renaming_eval_comp r rename environment).trans (congrArg (Renaming.eval base r) same))
      code

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_dotGeneralLeft {tapeContext : Ctx}
    {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    {domain : Domain} (row : domain.numericRow = true)
    (rhs : TapeRead tapeContext (.tensor rhsShape (.real domain)))
    {sourcePoint : Env base tapeContext → (Ty.tensor lhsShape (.real domain)).denote base}
    {targetPoint : Env base tapeContext → (Ty.tensor outShape (.real domain)).denote base}
    (reads : (Lin.dotGeneralLeft (sourcePoint := sourcePoint) (targetPoint := targetPoint) spec valid row rhs).Reads) :
    (Lin.dotGeneralLeft (sourcePoint := sourcePoint) (targetPoint := targetPoint) spec valid row rhs).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  cases domain with
  | all =>
      refine funext fun outIdx => Subtype.ext ?_
      refine (emitDotGeneralLeftAll_eval spec valid input (rhs.value.rename rename)
        (pure_rename rhs.pure rename) pure environment outIdx).trans ?_
      refine TensorAdjoint.fold_congr fun kIdx => ?_
      rw [TapeRead.eval_rename rhs rename _ environment tape same, code]
      rfl
  | nonneg =>
      refine funext fun outIdx => Subtype.ext ?_
      refine (emitDotGeneralLeftAll_eval spec valid input (widenTensorToAll (rhs.value.rename rename))
        (widenTensorToAll_pure (pure_rename rhs.pure rename)) pure environment outIdx).trans ?_
      refine TensorAdjoint.fold_congr fun kIdx => ?_
      rw [widenTensorToAll_eval (rhs.value.rename rename) (pure_rename rhs.pure rename),
        TapeRead.eval_rename rhs rename _ environment tape same, code]
      rfl
  | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_dotGeneralLeftT {tapeContext : Ctx}
    {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    {domain : Domain} (row : domain.numericRow = true)
    (rhs : TapeRead tapeContext (.tensor rhsShape (.real domain)))
    {sourcePoint : Env base tapeContext → (Ty.tensor lhsShape (.real domain)).denote base}
    {targetPoint : Env base tapeContext → (Ty.tensor outShape (.real domain)).denote base}
    (reads : (Lin.dotGeneralLeftT (sourcePoint := sourcePoint) (targetPoint := targetPoint) spec valid row rhs).Reads) :
    (Lin.dotGeneralLeftT (sourcePoint := sourcePoint) (targetPoint := targetPoint) spec valid row rhs).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  cases domain with
  | all =>
      refine funext fun lhsIdx => Subtype.ext ?_
      refine (emitDotGeneralLeftTAll_eval spec valid input (rhs.value.rename rename)
        (pure_rename rhs.pure rename) pure environment lhsIdx).trans ?_
      refine TensorAdjoint.fold_congr fun rFreeIdx => ?_
      rw [TapeRead.eval_rename rhs rename _ environment tape same, code]
      rfl
  | nonneg =>
      refine funext fun lhsIdx => Subtype.ext ?_
      refine (emitDotGeneralLeftTAll_eval spec valid input (widenTensorToAll (rhs.value.rename rename))
        (widenTensorToAll_pure (pure_rename rhs.pure rename)) pure environment lhsIdx).trans ?_
      refine TensorAdjoint.fold_congr fun rFreeIdx => ?_
      dsimp only
      let bk := TensorAdjoint.bwdL spec valid lhsIdx rFreeIdx
      have hL : ((input.get base environment) bk.1).val = (fiber bk.1).val :=
        congrArg (fun t => (t bk.1).val) code
      have hR : ((widenTensorToAll (rhs.value.rename rename)).eval base
          (widenTensorToAll_pure (pure_rename rhs.pure rename)) environment
          (spec.rhsIndex valid bk.1 bk.2)).val =
          ((rhs.at tape) (spec.rhsIndex valid bk.1 bk.2)).val :=
        (widenTensorToAll_eval (rhs.value.rename rename) (pure_rename rhs.pure rename) _ environment _).trans
          (congrArg (fun t => (t (spec.rhsIndex valid bk.1 bk.2)).val)
            (TapeRead.eval_rename rhs rename (pure_rename rhs.pure rename) environment tape same))
      exact (congrArg (fun a => Dedekind.mul a _) hL).trans (congrArg (Dedekind.mul _) hR)
  | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_dotGeneralRight {tapeContext : Ctx}
    {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    {domain : Domain} (row : domain.numericRow = true)
    (lhs : TapeRead tapeContext (.tensor lhsShape (.real domain)))
    {sourcePoint : Env base tapeContext → (Ty.tensor rhsShape (.real domain)).denote base}
    {targetPoint : Env base tapeContext → (Ty.tensor outShape (.real domain)).denote base}
    (reads : (Lin.dotGeneralRight (sourcePoint := sourcePoint) (targetPoint := targetPoint) spec valid row lhs).Reads) :
    (Lin.dotGeneralRight (sourcePoint := sourcePoint) (targetPoint := targetPoint) spec valid row lhs).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  cases domain with
  | all =>
      refine funext fun outIdx => Subtype.ext ?_
      refine (emitDotGeneralRightAll_eval spec valid input (lhs.value.rename rename)
        (pure_rename lhs.pure rename) pure environment outIdx).trans ?_
      refine TensorAdjoint.fold_congr fun kIdx => ?_
      rw [TapeRead.eval_rename lhs rename _ environment tape same, code]
      rfl
  | nonneg =>
      refine funext fun outIdx => Subtype.ext ?_
      refine (emitDotGeneralRightAll_eval spec valid input (widenTensorToAll (lhs.value.rename rename))
        (widenTensorToAll_pure (pure_rename lhs.pure rename)) pure environment outIdx).trans ?_
      refine TensorAdjoint.fold_congr fun kIdx => ?_
      rw [widenTensorToAll_eval (lhs.value.rename rename) (pure_rename lhs.pure rename),
        TapeRead.eval_rename lhs rename _ environment tape same, code]
      rfl
  | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_dotGeneralRightT {tapeContext : Ctx}
    {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    {domain : Domain} (row : domain.numericRow = true)
    (lhs : TapeRead tapeContext (.tensor lhsShape (.real domain)))
    {sourcePoint : Env base tapeContext → (Ty.tensor rhsShape (.real domain)).denote base}
    {targetPoint : Env base tapeContext → (Ty.tensor outShape (.real domain)).denote base}
    (reads : (Lin.dotGeneralRightT (sourcePoint := sourcePoint) (targetPoint := targetPoint) spec valid row lhs).Reads) :
    (Lin.dotGeneralRightT (sourcePoint := sourcePoint) (targetPoint := targetPoint) spec valid row lhs).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  cases domain with
  | all =>
      refine funext fun rhsIdx => Subtype.ext ?_
      refine (emitDotGeneralRightTAll_eval spec valid input (lhs.value.rename rename)
        (pure_rename lhs.pure rename) pure environment rhsIdx).trans ?_
      refine TensorAdjoint.fold_congr fun lFreeIdx => ?_
      rw [TapeRead.eval_rename lhs rename _ environment tape same, code]
      rfl
  | nonneg =>
      refine funext fun rhsIdx => Subtype.ext ?_
      refine (emitDotGeneralRightTAll_eval spec valid input (widenTensorToAll (lhs.value.rename rename))
        (widenTensorToAll_pure (pure_rename lhs.pure rename)) pure environment rhsIdx).trans ?_
      refine TensorAdjoint.fold_congr fun lFreeIdx => ?_
      dsimp only
      let bk := TensorAdjoint.bwdR spec valid rhsIdx lFreeIdx
      have hL : ((widenTensorToAll (lhs.value.rename rename)).eval base
          (widenTensorToAll_pure (pure_rename lhs.pure rename)) environment
          (spec.lhsIndex valid bk.1 bk.2)).val =
          ((lhs.at tape) (spec.lhsIndex valid bk.1 bk.2)).val :=
        (widenTensorToAll_eval (lhs.value.rename rename) (pure_rename lhs.pure rename) _ environment _).trans
          (congrArg (fun t => (t (spec.lhsIndex valid bk.1 bk.2)).val)
            (TapeRead.eval_rename lhs rename (pure_rename lhs.pure rename) environment tape same))
      have hR : ((input.get base environment) bk.1).val = (fiber bk.1).val :=
        congrArg (fun t => (t bk.1).val) code
      exact (congrArg (fun a => Dedekind.mul a _) hL).trans (congrArg (Dedekind.mul _) hR)
  | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_scatterAddUpdates {tapeContext : Ctx}
    {targetShape updateShape : Shape}
    {domain : Domain} (row : domain.numericRow = true)
    (indices : TapeRead tapeContext (.tensor updateShape (.index targetShape)))
    {sourcePoint : Env base tapeContext → (Ty.tensor updateShape (.real domain)).denote base}
    {targetPoint : Env base tapeContext → (Ty.tensor targetShape (.real domain)).denote base}
    (reads : (Lin.scatterAddUpdates (sourcePoint := sourcePoint) (targetPoint := targetPoint) row indices).Reads) :
    (Lin.scatterAddUpdates (sourcePoint := sourcePoint) (targetPoint := targetPoint) row indices).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  cases domain with
  | all | nonneg =>
      refine funext fun pos => Subtype.ext ?_
      refine (emitScatterAddUpdatesAll_eval input (indices.value.rename rename)
        (pure_rename indices.pure rename) pure environment pos).trans ?_
      refine TensorAdjoint.fold_congr fun u => ?_
      rw [TapeRead.eval_rename indices rename _ environment tape same, code]
      rfl
  | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emitEval_gather {tapeContext : Ctx}
    {targetShape updateShape : Shape}
    {domain : Domain} (row : domain.numericRow = true)
    (indices : TapeRead tapeContext (.tensor updateShape (.index targetShape)))
    {sourcePoint : Env base tapeContext → (Ty.tensor updateShape (.real domain)).denote base}
    {targetPoint : Env base tapeContext → (Ty.tensor targetShape (.real domain)).denote base}
    (reads : (Lin.gather (sourcePoint := sourcePoint) (targetPoint := targetPoint) row indices).Reads) :
    (Lin.gather (sourcePoint := sourcePoint) (targetPoint := targetPoint) row indices).EmitEval reads := by
  intro context rename input pure environment tape fiber same code
  cases domain with
  | all | nonneg =>
      refine funext fun u => ?_
      refine (emitGatherAll_eval input (indices.value.rename rename)
        (pure_rename indices.pure rename) pure environment u).trans ?_
      rw [TapeRead.eval_rename indices rename _ environment tape same, code]
      rfl
  | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row

/-- Every program's code evaluates to the encoded image of its input fiber.
Each arm is its constructor's lemma. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.emit_eval :
    {tapeContext : Ctx} →
      {source : Ty} →
      {sourcePoint : Env base tapeContext → source.denote base} →
      {target : Ty} →
      {targetPoint : Env base tapeContext → target.denote base} →
      (program : Lin tapeContext source sourcePoint target targetPoint) →
      (reads : program.Reads) →
      program.EmitEval reads
  | _, _, _, _, _, .id, reads => Lin.emitEval_id reads
  | _, _, _, _, _, .zero, reads => Lin.emitEval_zero reads
  | _, _, _, _, _, .add left right, reads =>
      Lin.emitEval_add reads (left.emit_eval reads.2.1) (right.emit_eval reads.2.2)
  | _, _, _, _, _, .compose outer inner, reads =>
      Lin.emitEval_compose reads (outer.emit_eval reads.2.1) (inner.emit_eval reads.2.2)
  | _, _, _, _, _, .transport free, reads => Lin.emitEval_transport free reads
  | _, _, _, _, _, .leaf sourceLeaf targetLeaf, reads =>
      Lin.emitEval_leaf sourceLeaf targetLeaf reads
  | _, _, _, _, _, .scale coefficient, reads => Lin.emitEval_scale coefficient reads
  | _, _, _, _, _, .pair left right, reads =>
      Lin.emitEval_pair reads (left.emit_eval reads.2.1) (right.emit_eval reads.2.2)
  | _, _, _, _, _, .unpair left right, reads =>
      Lin.emitEval_unpair reads (left.emit_eval reads.2.1) (right.emit_eval reads.2.2)
  | _, .product _ _, _, _, _, .fst, reads => Lin.emitEval_fst reads
  | _, .product _ _, _, _, _, .snd, reads => Lin.emitEval_snd reads
  | _, _, _, .product _ _, _, .injectFirst, reads => Lin.emitEval_injectFirst reads
  | _, _, _, .product _ _, _, .injectSecond, reads => Lin.emitEval_injectSecond reads
  | _, .tensor _ _, _, _, _, .lane index, reads => Lin.emitEval_lane index reads
  | _, _, _, _, _, .write index, reads => Lin.emitEval_write index reads
  | _, _, _, _, _, .sum free, reads => Lin.emitEval_sum free reads
  | _, _, _, _, _, .broadcast free, reads => Lin.emitEval_broadcast free reads
  | _, _, _, _, _, .map body, reads => Lin.emitEval_map reads (body.emit_eval reads.2)
  | _, _, _, _, _, .case tag onLeft onRight, reads =>
      Lin.emitEval_case tag reads (onLeft.emit_eval reads.2.1) (onRight.emit_eval reads.2.2)
  | _, _, _, _, _, .cocase tag onLeft onRight, reads =>
      Lin.emitEval_cocase tag reads (onLeft.emit_eval reads.2.1) (onRight.emit_eval reads.2.2)
  | _, _, _, _, _, .select condition onTrue onFalse, reads =>
      Lin.emitEval_select condition reads (onTrue.emit_eval reads.onTrue)
        (onFalse.emit_eval reads.onFalse)
  | _, _, _, _, _, .foldForward free list step, reads =>
      Lin.emitEval_foldForward free list reads (step.emit_eval reads.forwardStep)
  | _, _, _, _, _, .foldReverse free list step, reads =>
      Lin.emitEval_foldReverse free list reads (step.emit_eval reads.reverseStep)
  | _, _, _, _, _, .withLocal localVal body, reads =>
      Lin.emitEval_withLocal localVal reads (body.emit_eval reads.2)
  | _, _, _, _, _, .rebind r body, reads =>
      Lin.emitEval_rebind r reads (body.emit_eval reads.2)
  | _, _, _, _, _, .dotGeneralLeft spec valid row rhs, reads =>
      Lin.emitEval_dotGeneralLeft spec valid row rhs reads
  | _, _, _, _, _, .dotGeneralLeftT spec valid row rhs, reads =>
      Lin.emitEval_dotGeneralLeftT spec valid row rhs reads
  | _, _, _, _, _, .dotGeneralRight spec valid row lhs, reads =>
      Lin.emitEval_dotGeneralRight spec valid row lhs reads
  | _, _, _, _, _, .dotGeneralRightT spec valid row lhs, reads =>
      Lin.emitEval_dotGeneralRightT spec valid row lhs reads
  | _, _, _, _, _, @Lin.scatterAddUpdates _ _ _ _ row indices _ _, reads =>
      Lin.emitEval_scatterAddUpdates row indices reads
  | _, _, _, _, _, @Lin.gather _ _ _ _ row indices _ _, reads =>
      Lin.emitEval_gather row indices reads

/-! ### The phrase of a program -/

/-- The phrase is pure. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.toPhrase_pure {context : Ctx}
    {source : Ty} {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (reads : program.Reads) :
    Pure (program.toPhrase reads) :=
  program.emit_pure reads (Renaming.weaken _) .head

/-- At a code that sits at the source point, the phrase evaluates to the code
of the program's map at the decoded fiber. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.toPhrase_denote {context : Ctx}
    {source : Ty} {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (reads : program.Reads)
    (tape : Env base context) (code : (fiberTy source).denote base)
    (agrees : Fiber.At source (sourcePoint tape) code) :
    (program.toPhrase reads).eval base (program.toPhrase_pure reads) (code, tape) =
      Fiber.encode (program.denote tape (Fiber.decode code agrees)) :=
  program.emit_eval reads (Renaming.weaken _) .head _ (code, tape) tape (Fiber.decode code agrees)
    (Renaming.eval_weaken base code tape) (Fiber.encode_decode code agrees).symm

/-- At an encoded fiber, the phrase evaluates to the encoded image. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.toPhrase_denote_encode
    {context : Ctx} {source : Ty} {sourcePoint : Env base context → source.denote base}
    {target : Ty} {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (reads : program.Reads)
    (tape : Env base context) (input : Fiber source (sourcePoint tape)) :
    (program.toPhrase reads).eval base (program.toPhrase_pure reads) (Fiber.encode input, tape) =
      Fiber.encode (program.denote tape input) :=
  program.emit_eval reads (Renaming.weaken _) .head _ (Fiber.encode input, tape) tape input
    (Renaming.eval_weaken base (Fiber.encode input) tape) rfl

/-- The phrase's value sits at the target point, so it decodes there. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.toPhrase_at {context : Ctx}
    {source : Ty} {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (reads : program.Reads)
    (tape : Env base context) (code : (fiberTy source).denote base)
    (agrees : Fiber.At source (sourcePoint tape) code) :
    Fiber.At target (targetPoint tape)
      ((program.toPhrase reads).eval base (program.toPhrase_pure reads) (code, tape)) := by
  rw [program.toPhrase_denote reads tape code agrees]
  exact Fiber.encode_at _

/-- The program as a read of its input fiber's code and the tape. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.toRead {context : Ctx} {source : Ty}
    {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (reads : program.Reads) :
    TapeRead (fiberTy source :: context) (fiberTy target) :=
  ⟨program.toPhrase reads, program.toPhrase_pure reads⟩

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.toRead_at {context : Ctx}
    {source : Ty} {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (reads : program.Reads)
    (tape : Env base context) (input : Fiber source (sourcePoint tape)) :
    (program.toRead reads).at (Fiber.encode input, tape) =
      Fiber.encode (program.denote tape input) :=
  program.toPhrase_denote_encode reads tape input

/-- Over a sum-free source, the map at a fixed code is measurable in the tape. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.Lin.denote_measurable {context : Ctx}
    {source : Ty} {sourcePoint : Env base context → source.denote base} {target : Ty}
    {targetPoint : Env base context → target.denote base}
    (program : Lin context source sourcePoint target targetPoint) (reads : program.Reads)
    (environment : FirstOrderContext context) (free : SumFree source)
    (code : (fiberTy source).denote base) :
    Probability.Measure.MeasurableMap environment.space (fiberTy_firstOrder target).space
      (fun tape => Fiber.encode (program.denote tape (Fiber.ofCode free code))) := by
  have joint : Probability.Measure.MeasurableMap
      (FirstOrderContext.cons (fiberTy_firstOrder source) environment).space
      (fiberTy_firstOrder target).space
      ((program.toPhrase reads).eval base (program.toPhrase_pure reads)) :=
    Evidence.valueMeasurable (FirstOrderContext.cons (fiberTy_firstOrder source) environment)
      (fiberTy_firstOrder target) (program.toPhrase reads) (program.toPhrase_pure reads)
  have pairing : Probability.Measure.MeasurableMap environment.space
      (FirstOrderContext.cons (fiberTy_firstOrder source) environment).space
      (fun tape => (code, tape)) :=
    Probability.Measure.Space.pair_measurable (Probability.Measure.MeasurableMap.constant _ _ code)
      (Probability.Measure.MeasurableMap.identity _)
  have same : (fun tape =>
        (program.toPhrase reads).eval base (program.toPhrase_pure reads) (code, tape)) =
      fun tape => Fiber.encode (program.denote tape (Fiber.ofCode free code)) := funext fun tape =>
    program.toPhrase_denote reads tape code (Fiber.at_of_sumFree free _ code)
  rw [← same]
  intro set measurable
  exact Probability.Measure.MeasurableMap.comp joint pairing measurable

end RePPL.Inference.ADEV.Reverse.Linear.Phrase

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
