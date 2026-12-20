module

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Binding.Substitution
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.TensorOps

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding

/-- Build a curried tensor table from a function on indices. -/
def curriedOfFn {α : Type} : (shape : Shape) → (Shape.Index shape → α) → Shape.Curried shape α
  | [], f => f ()
  | _ :: rest, f => fun coord => curriedOfFn rest fun tail => f (coord, tail)

@[trust_claim] theorem curriedOfFn_apply {α : Type} :
    (shape : Shape) → (f : Shape.Index shape → α) → (index : Shape.Index shape) →
    (curriedOfFn shape f).apply index = f index
  | [], _, () => rfl
  | _ :: rest, f, (coord, tail) => curriedOfFn_apply rest (fun t => f (coord, t)) tail

/-- Pointwise carrier-level equivalence: `Base.dotGeneral` is the sum reduction of
paired products over the contracting shape. -/
@[trust_claim] theorem base_dotGeneral_eq_reduce_mul (base : Base)
    {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (d : Domain) (row : Domain.numericRow d = true)
    (lhs : Shape.Index lhsShape → base.Refined d)
    (rhs : Shape.Index rhsShape → base.Refined d)
    (outIdx : Shape.Index outShape) :
    base.dotGeneral spec (.real d row) valid lhs rhs outIdx =
      base.reduce .sum (.real d row) fun kIdx =>
        BinaryOp.eval base (.mul (Domain.numeric_mul row))
          (lhs (spec.lhsIndex valid outIdx kIdx))
          (rhs (spec.rhsIndex valid outIdx kIdx)) :=
  rfl

/-- Pointwise carrier-level equivalence: `Base.scatterAdd` is the base entry plus
the sum reduction of all updates targeting that position. -/
@[trust_claim] theorem base_scatterAdd_eq_add_reduce (base : Base)
    {targetShape updateShape : Shape} (d : Domain) (row : Domain.numericRow d = true)
    (baseTensor : Shape.Index targetShape → base.Refined d)
    (indices : Shape.Index updateShape → Shape.Index targetShape)
    (updates : Shape.Index updateShape → base.Refined d)
    (position : Shape.Index targetShape) :
    base.scatterAdd (.real d row) baseTensor indices updates position =
      BinaryOp.eval base (.add (Domain.numeric_add row)) (baseTensor position)
        (base.reduce .sum (.real d row) fun updateIdx =>
          if Shape.indexEqual targetShape (indices updateIdx) position then
            updates updateIdx
          else
            ⟨base.rat 0, base.rat_mem (Domain.numeric_zero row)⟩) :=
  rfl

/-- Closed routing lookup for the left operand index of a `dotGeneral`. -/
def lhsRouting {context : Ctx} {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    Val (.index (spec.contractShape lhsShape) :: .index outShape :: context) (.index lhsShape) :=
  let table :
      Shape.Curried outShape (Shape.Curried (spec.contractShape lhsShape) (Shape.Index lhsShape)) :=
    curriedOfFn outShape fun outIdx =>
      curriedOfFn (spec.contractShape lhsShape) fun kIdx => spec.lhsIndex valid outIdx kIdx
  .tensorIndex
    (.tensorIndex
      (.literal (.tensor outShape (.tensor (spec.contractShape lhsShape) (.index lhsShape))) table)
      (.var (.tail .head)))
    (.var .head)

/-- Closed routing lookup for the right operand index of a `dotGeneral`. -/
def rhsRouting {context : Ctx} {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    Val (.index (spec.contractShape lhsShape) :: .index outShape :: context) (.index rhsShape) :=
  let table :
      Shape.Curried outShape (Shape.Curried (spec.contractShape lhsShape) (Shape.Index rhsShape)) :=
    curriedOfFn outShape fun outIdx =>
      curriedOfFn (spec.contractShape lhsShape) fun kIdx => spec.rhsIndex valid outIdx kIdx
  .tensorIndex
    (.tensorIndex
      (.literal (.tensor outShape (.tensor (spec.contractShape lhsShape) (.index rhsShape))) table)
      (.var (.tail .head)))
    (.var .head)

/-- Reference `λCh` expansion of `dotGeneral` via `tabulate`, `reduce .sum`, `mul`,
and `tensorIndex`. -/
def dotGeneralRef {context : Ctx} {lhsShape rhsShape outShape : Shape} {element : Ty}
    (spec : DotGeneralSpec) (numeric : Numeric element)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhs : Val context (.tensor lhsShape element))
    (rhs : Val context (.tensor rhsShape element)) :
    Val context (.tensor outShape element) :=
  match numeric with
  | .real d row =>
      .tabulate
        (.reduce .sum (.real d row)
          (.tabulate
            (.mul (Domain.numeric_mul row)
              (.tensorIndex
                ((lhs.weaken (.index outShape)).weaken (.index (spec.contractShape lhsShape)))
                (lhsRouting spec valid))
              (.tensorIndex
                ((rhs.weaken (.index outShape)).weaken (.index (spec.contractShape lhsShape)))
                (rhsRouting spec valid)))))

/-- Reference `λCh` expansion of `scatterAdd` via `tabulate`, `add`, `reduce .sum`,
`ite`, `indexEq`, and `tensorIndex`. -/
def scatterAddRef {context : Ctx} {targetShape updateShape : Shape} {element : Ty}
    (numeric : Numeric element)
    (baseTensor : Val context (.tensor targetShape element))
    (indices : Val context (.tensor updateShape (.index targetShape)))
    (updates : Val context (.tensor updateShape element)) :
    Val context (.tensor targetShape element) :=
  match numeric with
  | .real d row =>
      let zero : Val (.index updateShape :: .index targetShape :: context) (.real d) :=
        .rat d ⟨0, Domain.numeric_zero row⟩
      .tabulate
        (.add (Domain.numeric_add row)
          (.tensorIndex (baseTensor.weaken (.index targetShape)) (.var .head))
          (.reduce .sum (.real d row)
            (.tabulate
              (.ite
                (.indexEq
                  (.tensorIndex
                    ((indices.weaken (.index targetShape)).weaken (.index updateShape))
                    (.var .head))
                  (.var (.tail .head)))
                (.tensorIndex
                  ((updates.weaken (.index targetShape)).weaken (.index updateShape))
                  (.var .head))
                zero))))

@[trust_claim] theorem dotGeneralRef_pure {context : Ctx} {lhsShape rhsShape outShape : Shape}
    {element : Ty} (spec : DotGeneralSpec) (numeric : Numeric element)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhs : Val context (.tensor lhsShape element))
    (rhs : Val context (.tensor rhsShape element))
    (pure : Pure (Val.dotGeneral spec numeric valid lhs rhs)) :
    Pure (dotGeneralRef spec numeric valid lhs rhs) := by
  cases numeric with
  | real d row =>
      simp only [Syntax.Core.Pure, Phrase.admitted, Bool.and_eq_true] at pure
      simp only [dotGeneralRef, lhsRouting, rhsRouting, Syntax.Core.Pure, Phrase.admitted,
        Phrase.weaken, Phrase.admitted_rename, Ty.total, pure.1, pure.2]
      rfl

@[trust_claim] theorem scatterAddRef_pure {context : Ctx} {targetShape updateShape : Shape}
    {element : Ty} (numeric : Numeric element)
    (baseTensor : Val context (.tensor targetShape element))
    (indices : Val context (.tensor updateShape (.index targetShape)))
    (updates : Val context (.tensor updateShape element))
    (pure : Pure (Val.scatterAdd numeric baseTensor indices updates)) :
    Pure (scatterAddRef numeric baseTensor indices updates) := by
  cases numeric with
  | real d row =>
      simp only [Syntax.Core.Pure, Phrase.admitted, Bool.and_eq_true] at pure
      simp only [scatterAddRef, Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
        Ty.total, pure.1, pure.2.1, pure.2.2]
      rfl

/-- Exact definitional equivalence of `Val.dotGeneral` and its `tabulate + mul + reduce .sum`
reference expansion for every `Base` interpretation. -/
@[trust_claim] theorem dotGeneral_evalV_eq_ref (base : Base) {context : Ctx}
    {lhsShape rhsShape outShape : Shape} {element : Ty}
    (spec : DotGeneralSpec) (numeric : Numeric element)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhs : Val context (.tensor lhsShape element))
    (rhs : Val context (.tensor rhsShape element))
    (environment : Env base context) :
    (Val.dotGeneral spec numeric valid lhs rhs).evalV base environment =
      (dotGeneralRef spec numeric valid lhs rhs).evalV base environment := by
  cases numeric with
  | real d row =>
      funext outIdx
      simp only [Val.dotGeneral, dotGeneralRef, lhsRouting, rhsRouting, phrase_eval,
        Base.dotGeneral, Base.dotGeneralAt, Base.reduce, Phrase.weaken, Phrase.evalV_rename,
        JDen.comap, Renaming.eval_weaken, Var.get]
      congr 1
      funext kIdx
      change BinaryOp.eval base (.mul (Domain.numeric_mul row))
          (lhs.evalV base environment (spec.lhsIndex valid outIdx kIdx))
          (rhs.evalV base environment (spec.rhsIndex valid outIdx kIdx)) =
        BinaryOp.eval base (.mul (Domain.numeric_mul row))
          (lhs.evalV base environment
            (((curriedOfFn outShape fun o =>
              curriedOfFn (spec.contractShape lhsShape) fun k =>
                spec.lhsIndex valid o k).apply outIdx).apply kIdx))
          (rhs.evalV base environment
            (((curriedOfFn outShape fun o =>
              curriedOfFn (spec.contractShape lhsShape) fun k =>
                spec.rhsIndex valid o k).apply outIdx).apply kIdx))
      rw [curriedOfFn_apply, curriedOfFn_apply, curriedOfFn_apply, curriedOfFn_apply]

/-- Pure-evaluation equivalence of `Val.dotGeneral` and its reference expansion. -/
@[trust_claim] theorem dotGeneral_eval_eq_ref (base : Base) {context : Ctx}
    {lhsShape rhsShape outShape : Shape} {element : Ty}
    (spec : DotGeneralSpec) (numeric : Numeric element)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhs : Val context (.tensor lhsShape element))
    (rhs : Val context (.tensor rhsShape element))
    (pure : Pure (Val.dotGeneral spec numeric valid lhs rhs))
    (environment : Env base context) :
    (Val.dotGeneral spec numeric valid lhs rhs).eval base pure environment =
      (dotGeneralRef spec numeric valid lhs rhs).eval base
        (dotGeneralRef_pure spec numeric valid lhs rhs pure) environment := by
  rw [Phrase.eval_eq_evalV, Phrase.eval_eq_evalV]
  exact dotGeneral_evalV_eq_ref base spec numeric valid lhs rhs environment

/-- Exact definitional equivalence of `Val.scatterAdd` and its `tabulate + add + reduce .sum`
reference expansion for every `Base` interpretation. -/
@[trust_claim] theorem scatterAdd_evalV_eq_ref (base : Base) {context : Ctx}
    {targetShape updateShape : Shape} {element : Ty}
    (numeric : Numeric element)
    (baseTensor : Val context (.tensor targetShape element))
    (indices : Val context (.tensor updateShape (.index targetShape)))
    (updates : Val context (.tensor updateShape element))
    (environment : Env base context) :
    (Val.scatterAdd numeric baseTensor indices updates).evalV base environment =
      (scatterAddRef numeric baseTensor indices updates).evalV base environment := by
  cases numeric with
  | real d row =>
      funext position
      simp only [Val.scatterAdd, scatterAddRef, phrase_eval, Base.scatterAdd, Base.scatterAddAt,
        Base.reduce, Phrase.weaken, Phrase.evalV_rename, JDen.comap, Renaming.eval_weaken,
        Var.get]
      apply congrArg (BinaryOp.eval base (.add (Domain.numeric_add row)) _)
      apply congrArg (base.reduceAt .sum d row)
      funext updateIdx
      cases Shape.indexEqual targetShape (indices.evalV base environment updateIdx) position <;> rfl

/-- Pure-evaluation equivalence of `Val.scatterAdd` and its reference expansion. -/
@[trust_claim] theorem scatterAdd_eval_eq_ref (base : Base) {context : Ctx}
    {targetShape updateShape : Shape} {element : Ty}
    (numeric : Numeric element)
    (baseTensor : Val context (.tensor targetShape element))
    (indices : Val context (.tensor updateShape (.index targetShape)))
    (updates : Val context (.tensor updateShape element))
    (pure : Pure (Val.scatterAdd numeric baseTensor indices updates))
    (environment : Env base context) :
    (Val.scatterAdd numeric baseTensor indices updates).eval base pure environment =
      (scatterAddRef numeric baseTensor indices updates).eval base
        (scatterAddRef_pure numeric baseTensor indices updates pure) environment := by
  rw [Phrase.eval_eq_evalV, Phrase.eval_eq_evalV]
  exact scatterAdd_evalV_eq_ref base numeric baseTensor indices updates environment

end RePPL.Ch.Surface.Derived.TensorOps
