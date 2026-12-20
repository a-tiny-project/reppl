module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Enumerate.Equality
public import RePPL.Inference.Exact.Enumerate.Form
public import RePPL.Inference.Exact.RuntimeTable
public import RePPL.Ch.Meaning.Measurable.Evidence
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Row lists as a table form

A list of weighted rows over a discrete type stands for the weighted sum of
point masses at its outcomes, with multiplicity, as `RuntimeTable.measure`
reads it. Its integral folds weight times test over the rows and its weight at a
point folds the weights of the rows equal to the point, each in one pass over the
rows, whatever the size of the outcome type. Its draw prepares the rows once and
decodes a categorical position, drawing the form's point from an empty table.
The draw is not one pass: the categorical's scan reverses the weights by repeated
appends, so its work is quadratic in the number of rows. -/

set_option autoImplicit false

namespace RePPL.Inference.Enumerate

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Probability.Measure Probability.Real Probability.Algebra
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Exact.RuntimeTable (Entries Prepared)

end RePPL.Inference.Enumerate

namespace RePPL.Inference.Exact.Enumerate.Listed

open _root_.RePPL.Ch _root_.RePPL.Ch.Syntax.Core _root_.RePPL.Ch.Syntax.Type _root_.RePPL.Ch.Carrier.Base _root_.RePPL.Ch.Syntax _root_.RePPL.Ch.Carrier.Space _root_.Probability.Measure _root_.Probability.Real _root_.Probability.Algebra
open _root_.RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open _root_.RePPL.Inference.Exact.RuntimeTable (Entries Prepared)

variable {ty : Ty} {context : Ctx}

noncomputable def pointWeight (rows : List (ty.denote base × NNReal)) (point : ty.denote base) :
    ENNReal :=
  ENNReal.additiveLaws.listSum (rows.map fun row =>
    ennrealIndicator (Set.singleton row.1) (fun _ => ENNReal.finite row.2) point)

theorem pointWeight_eq_sum (rows : List (ty.denote base × NNReal)) (point : ty.denote base)
    (selects : ty.denote base → Bool)
    (correct : ∀ row ∈ rows, selects row.1 = true ↔ row.1 = point) :
    pointWeight rows point = ENNReal.finite (NNReal.additiveLaws.listSum
      (rows.map fun row => if selects row.1 then row.2 else NNReal.zero)) := by
  rw [pointWeight, NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl
    (fun _ _ => rfl)]
  refine congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun row member => ?_)
  cases h : selects row.1 with
  | true => exact ennrealIndicator_of_mem (region := Set.singleton row.1) ((correct row member).1 h).symm
  | false =>
    apply ennrealIndicator_of_not_mem
    exact fun same => Bool.eq_false_iff.mp h ((correct row member).2 (Eq.symm same))

def _root_.RePPL.Inference.Exact.Enumerate.Equality.readStep (equality : Equality ty) :
    Val (Entries ty :: ty :: context)
      (.arrow (.product ty (.real .nonneg)) (.arrow (.real .nonneg) (.real .nonneg))) :=
  ch% point, rows ⊢ fun row accumulated =>
    if equality.same row.1 point then row.2 + accumulated else accumulated

def _root_.RePPL.Inference.Exact.Enumerate.Equality.readCode (equality : Equality ty) :
    Val (Entries ty :: ty :: context) (.real .nonneg) :=
  ch% point, rows ⊢ foldr equality.readStep 0 rows

private theorem readRow_pure (total : ty.total = true) :
    Core.Pure (.fst (.var (.tail .head)) : Val
      ((.real .nonneg) :: .product ty (.real .nonneg) :: Entries ty :: ty :: context) ty) := by
  simp [Core.Pure, Phrase.admitted, Ty.total_step, total]

private theorem readPoint_pure (total : ty.total = true) :
    Core.Pure (.var (.tail (.tail (.tail .head))) : Val
      ((.real .nonneg) :: .product ty (.real .nonneg) :: Entries ty :: ty :: context) ty) :=
  total

theorem _root_.RePPL.Inference.Exact.Enumerate.Equality.readStep_pure (equality : Equality ty)
    (total : ty.total = true) : Core.Pure (equality.readStep (context := context)) := by
  have equal := equality.pure (readRow_pure (context := context) total)
    (readPoint_pure total)
  simp only [Core.Pure] at equal
  simp [Equality.readStep, Core.Pure, Phrase.admitted, Ty.total_step, total, equal]

theorem _root_.RePPL.Inference.Exact.Enumerate.Equality.readRows_pure (total : ty.total = true) :
    Core.Pure (.var .head : Val (Entries ty :: ty :: context) (Entries ty)) := by
  simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step, total]

theorem _root_.RePPL.Inference.Exact.Enumerate.Equality.readCode_pure (equality : Equality ty)
    (total : ty.total = true) : Core.Pure (equality.readCode (context := context)) :=
  Surface.Derived.List.foldValue_pure (equality.readStep_pure total) rfl
    (Equality.readRows_pure total)

theorem _root_.RePPL.Inference.Exact.Enumerate.Equality.eval_readCode (equality : Equality ty)
    (total : ty.total = true) (rows : (Entries ty).denote base) (point : ty.denote base)
    (input : Env base context) :
    ENNReal.finite ((equality.readCode (context := context)).eval base
        (equality.readCode_pure total) (rows, point, input)) =
      pointWeight (Surface.Derived.ListLaw.denoteDecode base _ rows) point := by
  classical
  refine (congrArg ENNReal.finite (Surface.Derived.ListLaw.eval_foldValue base
    (equality.readStep_pure total) rfl (Equality.readRows_pure total) _)).trans ?_
  simp only [Equality.readStep, phrase_eval, Var.get, BinaryOp.eval, Ty.share]
  have tested (row : ty.denote base × NNReal) (accumulated : NNReal) :
      (equality.same
        (.fst (.var (.tail .head)) : Val
          ((.real .nonneg) :: .product ty (.real .nonneg) :: Entries ty :: ty :: context) ty)
        (.var (.tail (.tail (.tail .head))))).eval base
        (equality.pure (readRow_pure total) total)
        (accumulated, row, rows, point, input) = decide (row.1 = point) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simpa only [phrase_eval, Var.get, Ty.share] using
      equality.sound (readRow_pure (context := context) total) (readPoint_pure total)
        (accumulated, row, rows, point, input)
  simp only [tested]
  induction Surface.Derived.ListLaw.denoteDecode base _ rows with
  | nil => exact congrArg ENNReal.finite NNReal.ofRat_zero
  | cons row rest previous =>
      simp only [List.foldr_cons, pointWeight, List.map_cons, ENNReal.additiveLaws.listSum_cons]
      by_cases same : row.1 = point
      · simp only [same, decide_true, ennrealIndicator_of_mem (region := Set.singleton point) rfl]
        exact congrArg (ENNReal.add (ENNReal.finite row.2)) previous
      · have reverse : point ≠ row.1 := Ne.symm same
        simp only [same, decide_false, ennrealIndicator_of_not_mem (region := Set.singleton row.1) reverse,
          ENNReal.zero_add]
        exact previous

theorem pointWeight_singleton (result : FirstOrder ty) (rows : List (ty.denote base × NNReal))
    (point : ty.denote base) :
    pointWeight rows point = RuntimeTable.measure result.space rows (Set.singleton point) := by
  classical
  let selects := fun value => decide (value = point)
  exact (pointWeight_eq_sum rows point selects (fun _ _ => decide_eq_true_iff)).trans
    (RuntimeTable.measure_apply rows (result.singleton_measurable point) selects
      (fun _ _ _ => decide_eq_true_iff)).symm

end RePPL.Inference.Exact.Enumerate.Listed

namespace RePPL.Inference.Enumerate

open _root_.RePPL.Ch _root_.RePPL.Ch.Syntax.Core _root_.RePPL.Ch.Syntax.Type _root_.RePPL.Ch.Carrier.Base _root_.RePPL.Ch.Syntax _root_.RePPL.Ch.Carrier.Space _root_.Probability.Measure _root_.Probability.Real _root_.Probability.Algebra
open _root_.RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open _root_.RePPL.Inference.Exact.RuntimeTable (Entries Prepared)

namespace Discrete

open Exact.Enumerate.Universe (letIn letIn_pure eval_letIn eval_weaken)

variable {ty : Ty}

/-- The integral of `test` against the rows bound at the head: the test bound
once as a function, then weight times test folded over the rows. -/
def _root_.RePPL.Inference.Exact.Enumerate.Discrete.expectStep {context : Ctx} :
    Val (.arrow ty (.real .nonneg) :: Entries ty :: context)
      (.arrow (.product ty (.real .nonneg)) (.arrow (.real .nonneg) (.real .nonneg))) :=
  ch% rows, test ⊢ fun row accumulated => row.2 * (test row.1) + accumulated

def _root_.RePPL.Inference.Exact.Enumerate.Discrete.expectCode {context : Ctx}
    (test : Val (ty :: context) (.real .nonneg)) : Val (Entries ty :: context) (.real .nonneg) :=
  let function : Val (Entries ty :: context) (.arrow ty (.real .nonneg)) :=
    Phrase.weaken (Entries ty) (ch% fun value => test)
  ch% rows ⊢ let testFunction := function; foldr Exact.Enumerate.Discrete.expectStep 0 rows

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.expectStep_pure {context : Ctx}
    (total : ty.total = true) :
    Core.Pure (Exact.Enumerate.Discrete.expectStep (ty := ty) (context := context)) := by
  simp [Exact.Enumerate.Discrete.expectStep, Core.Pure, Phrase.admitted, Ty.total_step, total]

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.expectRows_pure {context : Ctx}
    (total : ty.total = true) :
    Core.Pure (.var (.tail .head) : Val (.arrow ty (.real .nonneg) :: Entries ty :: context)
      (Entries ty)) := by
  simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step, total]

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.expectFunction_pure {context : Ctx}
    {test : Val (ty :: context) (.real .nonneg)} (total : ty.total = true)
    (testPure : Core.Pure test) :
    Core.Pure (Phrase.weaken (Entries ty) (.lam test : Val context (.arrow ty (.real .nonneg)))) :=
  (Phrase.admitted_rename _ _).trans (by
    simp only [Core.Pure] at testPure
    simp [Phrase.admitted, Ty.total_step, total, testPure])

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.expectFold_pure {context : Ctx}
    (total : ty.total = true) :
    Core.Pure (.listFold Exact.Enumerate.Discrete.expectStep (.rat .nonneg ⟨0,
          by decide⟩) (.var (.tail .head)) :
      Val (.arrow ty (.real .nonneg) :: Entries ty :: context) (.real .nonneg)) :=
  Surface.Derived.List.foldValue_pure (Exact.Enumerate.Discrete.expectStep_pure total) rfl
    (Exact.Enumerate.Discrete.expectRows_pure total)

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.expectCode_pure {context : Ctx}
    {test : Val (ty :: context) (.real .nonneg)} (total : ty.total = true)
    (testPure : Core.Pure test) : Core.Pure (Exact.Enumerate.Discrete.expectCode test) :=
  letIn_pure
    (by simp [Ty.total_step, total]) rfl
    (Exact.Enumerate.Discrete.expectFunction_pure total testPure)
    (Exact.Enumerate.Discrete.expectFold_pure total)

/-- The weight of the rows bound at the head at the point beneath them: the
weights of the rows equal to the point, folded. -/
def _root_.RePPL.Inference.Exact.Enumerate.Discrete.readStep (space : Exact.Enumerate.Discrete ty)
    {context : Ctx} :
    Val (Entries ty :: ty :: context)
      (.arrow (.product ty (.real .nonneg)) (.arrow (.real .nonneg) (.real .nonneg))) :=
  (Exact.Enumerate.Equality.discrete space).readStep

def _root_.RePPL.Inference.Exact.Enumerate.Discrete.readCode (space : Exact.Enumerate.Discrete ty)
    {context : Ctx} : Val (Entries ty :: ty :: context) (.real .nonneg) :=
  (Exact.Enumerate.Equality.discrete space).readCode

/-- The read code's point is pure. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.readCode_point_pure
    (space : Exact.Enumerate.Discrete ty) {context : Ctx} :
    Core.Pure (.var (.tail (.tail (.tail .head))) : Val
      ((.real .nonneg) :: .product ty (.real .nonneg) :: Entries ty :: ty :: context) ty) :=
  space.ty_total

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.readStep_pure (space : Exact.Enumerate.Discrete ty)
    {context : Ctx} : Core.Pure (space.readStep (context := context)) :=
  (Exact.Enumerate.Equality.discrete space).readStep_pure space.ty_total

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.readRows_pure (space : Exact.Enumerate.Discrete ty)
    {context : Ctx} : Core.Pure (.var .head : Val (Entries ty :: ty :: context) (Entries ty)) :=
  Exact.Enumerate.Equality.readRows_pure space.ty_total

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.readCode_pure (space : Exact.Enumerate.Discrete ty)
    {context : Ctx} : Core.Pure (space.readCode (context := context)) :=
  (Exact.Enumerate.Equality.discrete space).readCode_pure space.ty_total

/-- Prepare the rows bound at the head once, then draw a position and decode
it, falling back to the point. -/
def _root_.RePPL.Inference.Exact.Enumerate.Discrete.drawCode (point : Exact.Enumerate.Discrete.Point ty)
    {context : Ctx} : Code (Entries ty :: context) .prob ty :=
  ch% rows ⊢ do
    let preparedRows ← pure (Exact.RuntimeTable.prepareCode rows)
    Exact.RuntimeTable.samplerCode (point.value (context := Entries ty :: context))

/-- The integral code folds weight times test. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.eval_expectCode {context : Ctx}
    {test : Val (ty :: context) (.real .nonneg)} (total : ty.total = true)
    (testPure : Core.Pure test) (rows : (Entries ty).denote base) (input : Env base context) :
    (Exact.Enumerate.Discrete.expectCode test).eval base
        (Exact.Enumerate.Discrete.expectCode_pure total testPure) (rows, input) =
      NNReal.additiveLaws.listSum ((Surface.Derived.ListLaw.denoteDecode base _ rows).map fun row =>
        NNReal.mul row.2 (test.eval base testPure (row.1, input))) := by
  refine (eval_letIn base (Exact.Enumerate.Discrete.expectCode_pure total testPure)
      (Exact.Enumerate.Discrete.expectFunction_pure total testPure)
      (Exact.Enumerate.Discrete.expectFold_pure total) _).trans
    ?_
  refine (Surface.Derived.ListLaw.eval_foldValue base
      (Exact.Enumerate.Discrete.expectStep_pure total) rfl
      (Exact.Enumerate.Discrete.expectRows_pure total) _).trans
    ?_
  simp only [Exact.Enumerate.Discrete.expectStep, phrase_eval, Var.get, BinaryOp.eval, Ty.share,
    eval_weaken]
  rw [NNReal.additiveLaws.listSum_map_eq_foldr]
  change List.foldr _ (NNReal.ofRat 0 (by decide)) _ = _
  rw [NNReal.ofRat_zero]
  rfl

/-- The rows' measure at a point sums the weights of the rows there. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.measure_singleton
    (space : Exact.Enumerate.Discrete ty) (result : FirstOrder ty)
    (rows : List (ty.denote base × NNReal)) (point : ty.denote base) :
    Exact.RuntimeTable.measure result.space rows (Set.singleton point) =
      ENNReal.finite (NNReal.additiveLaws.listSum (rows.map fun row =>
        if space.equal base row.1 point then row.2 else NNReal.additiveLaws.zero)) := by
  exact Exact.RuntimeTable.measure_apply rows (result.singleton_measurable point)
    (fun value => space.equal base value point) fun row _ _ => space.equal_iff base row.1 point

/-- The read code folds the weights of the rows equal to the point. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.eval_readCode (space : Exact.Enumerate.Discrete ty)
    {context : Ctx} (rows : (Entries ty).denote base) (point : ty.denote base)
    (input : Env base context) :
    (space.readCode (context := context)).eval base space.readCode_pure (rows, point, input) =
      NNReal.additiveLaws.listSum ((Surface.Derived.ListLaw.denoteDecode base _ rows).map fun row =>
        if space.equal base row.1 point then row.2 else NNReal.additiveLaws.zero) :=
  ENNReal.finite_injective (((Exact.Enumerate.Equality.discrete space).eval_readCode
    space.ty_total rows point input).trans
    (Exact.Enumerate.Listed.pointWeight_eq_sum _ point (fun value => space.equal base value point)
      fun row _ => space.equal_iff base row.1 point))

/-- The rows' integral reads each row once, at any test. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.lintegral_rows (result : FirstOrder ty)
    (rows : List (ty.denote base × NNReal)) (test : ty.denote base → ENNReal) :
    lintegral (Exact.RuntimeTable.measure result.space rows) test =
      ENNReal.additiveLaws.listSum
        (rows.map fun row => ENNReal.mul (ENNReal.finite row.2) (test row.1)) :=
  Exact.RuntimeTable.integral_of_dirac result.space rows test fun row _ _ =>
    lintegral_dirac_of_measurable_singleton _ _ _ (result.singleton_measurable row.1)

/-- At zero total the rows' measure is zero. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.measure_eq_zero (result : FirstOrder ty)
    (rows : List (ty.denote base × NNReal)) (zero : Exact.RuntimeTable.mass rows = NNReal.zero) :
    Exact.RuntimeTable.measure result.space rows = Measure.zero result.space := by
  apply (Measure.eq_zero_iff_univ_eq_zero _).2
  rw [Exact.RuntimeTable.measure_univ, zero]
  rfl

/-- The rows' first-order type. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.rows_firstOrder (result : FirstOrder ty) :
    FirstOrder (Entries ty) :=
  .list (.product result (.real .nonneg))

/-- The point as a delivered value beneath the rows. Reducible, so the sampler's
code reads as the draw's. -/
abbrev _root_.RePPL.Inference.Exact.Enumerate.Discrete.fallback (result : FirstOrder ty)
    (point : Exact.Enumerate.Discrete.Point ty) {context : Ctx}
    (environment : FirstOrderContext context) :
    Exact.Plan.ChurchValue
      (FirstOrderContext.cons (Exact.Enumerate.Discrete.rows_firstOrder result) environment)
      result where
  value := point.value
  evidence := ⟨point.pure, Meaning.Measurable.Evidence.valueMeasurable _ _ _ point.pure⟩

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.rows_pure {context : Ctx}
    (total : ty.total = true) :
    Core.Pure (.var .head : Val (Entries ty :: context) (Entries ty)) := by
  simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step, total]

theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.prepare_pure {context : Ctx}
    (total : ty.total = true) :
    Core.Pure
      (Exact.RuntimeTable.prepareCode (.var .head : Val (Entries ty :: context) (Entries ty))) :=
  Exact.RuntimeTable.prepareCode_pure total (Exact.Enumerate.Discrete.rows_pure total)

/-- The draw prepares the rows and then samples the preparation. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.drawMeaning (result : FirstOrder ty)
    (point : Exact.Enumerate.Discrete.Point ty) {context : Ctx}
    (environment : FirstOrderContext context) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (Exact.Enumerate.Discrete.rows_firstOrder result) environment) result
      (Exact.Enumerate.Discrete.drawCode point (context := context)) :=
  (FirstOrderInterpretation.ret
      (o := .list (.product (.product result (.real .nonneg)) (.real .nonneg)))
      (Exact.Enumerate.Discrete.prepare_pure result.total)).bind
    (Exact.RuntimeTable.samplerMeaning result
      (Exact.Enumerate.Discrete.fallback result point environment))

/-- The rows are their total times the draw, at zero total too. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.draw_kernel (result : FirstOrder ty)
    (point : Exact.Enumerate.Discrete.Point ty) {context : Ctx}
    (environment : FirstOrderContext context) (rows : (Entries ty).denote base)
    (input : Env base context) :
    Measure.smul
        (Exact.RuntimeTable.measure result.space (Surface.Derived.ListLaw.denoteDecode base _ rows)
          Set.univ)
        ((Exact.Enumerate.Discrete.drawMeaning result point environment).kernel (rows, input)) =
      Exact.RuntimeTable.measure result.space
        (Surface.Derived.ListLaw.denoteDecode base _ rows) := by
  erw [FirstOrderInterpretation.kernel_ret_bind
    (.list (.product (.product result (.real .nonneg)) (.real .nonneg))) (Exact.Enumerate.Discrete.prepare_pure result.total)
    (Exact.Enumerate.Discrete.drawMeaning result point environment)
    (Exact.RuntimeTable.samplerMeaning result (Exact.Enumerate.Discrete.fallback result point environment)) (rows, input),
    Exact.RuntimeTable.prepareCode_eval result.total (Exact.Enumerate.Discrete.rows_pure result.total)]
  simp only [phrase_eval, Var.get]
  rw [Exact.RuntimeTable.measure_univ result.space
      (Surface.Derived.ListLaw.denoteDecode base _ rows)]
  by_cases zero : Exact.RuntimeTable.mass (Surface.Derived.ListLaw.denoteDecode base _ rows) = NNReal.zero
  · rw [zero,
      Exact.Enumerate.Discrete.measure_eq_zero result
        (Surface.Derived.ListLaw.denoteDecode base _ rows) zero]
    exact Measure.zero_smul _
  · rw [Exact.RuntimeTable.sampler_kernel result
      (Exact.Enumerate.Discrete.fallback result point environment) _
      (Surface.Derived.ListLaw.denoteDecode base _ rows) (rows, input) zero]
    exact Exact.RuntimeTable.reconstruct _ _ _ zero

/-- Row lists over any total first-order type, as an integral form. -/
noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Discrete.listIntegrals (result : FirstOrder ty)
    (total : ty.total = true) : Exact.Enumerate.Form.IntegralForm result where
  Table := Entries ty
  table := .list (.product result (.real .nonneg))
  measure := fun rows =>
    Exact.RuntimeTable.measure result.space (Surface.Derived.ListLaw.denoteDecode base _ rows)
  expect := Exact.Enumerate.Discrete.expectCode
  expect_pure := Exact.Enumerate.Discrete.expectCode_pure total
  expect_eval := fun {_} _environment {_} testPure rows input => by
    rw [Exact.Enumerate.Discrete.eval_expectCode total testPure rows input,
      Exact.Enumerate.Discrete.lintegral_rows result
        (Surface.Derived.ListLaw.denoteDecode base _ rows),
      NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl)]
    exact congrArg ENNReal.additiveLaws.listSum
      (List.map_congr_left fun _ _ => (ENNReal.finite_mul_finite _ _).symm)

/-- Row lists over a discrete type, as a density form. -/
noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Discrete.listDensities
    (space : Exact.Enumerate.Discrete ty) : Exact.Enumerate.Form.DensityForm space.firstOrder where
  toIntegralForm := Exact.Enumerate.Discrete.listIntegrals space.firstOrder space.ty_total
  read := space.readCode
  read_pure := space.readCode_pure
  read_eval := fun rows point input =>
    (congrArg ENNReal.finite (space.eval_readCode rows point input)).trans (space.measure_singleton
      space.firstOrder (Surface.Derived.ListLaw.denoteDecode base _ rows) point).symm

/-- Row lists over a total first-order type with a point, as a table form. -/
noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Discrete.listForm (result : FirstOrder ty)
    (point : Exact.Enumerate.Discrete.Point ty) : Exact.Enumerate.Form.TableForm result where
  toIntegralForm := Exact.Enumerate.Discrete.listIntegrals result result.total
  draw := Exact.Enumerate.Discrete.drawCode point
  drawMeaning := Exact.Enumerate.Discrete.drawMeaning result point
  draw_kernel := Exact.Enumerate.Discrete.draw_kernel result point

end Discrete

end RePPL.Inference.Enumerate

namespace RePPL.Inference.Exact.Enumerate.Listed

open _root_.RePPL.Ch _root_.RePPL.Ch.Syntax.Core _root_.RePPL.Ch.Syntax.Type _root_.RePPL.Ch.Carrier.Base _root_.RePPL.Ch.Syntax _root_.RePPL.Ch.Carrier.Space _root_.Probability.Measure _root_.Probability.Real _root_.Probability.Algebra
open _root_.RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open _root_.RePPL.Inference.Exact.RuntimeTable (Entries Prepared)

variable {ty : Ty}

noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Equality.listDensities (equality : Equality ty)
    (result : FirstOrder ty) : Form.DensityForm result where
  toIntegralForm := Discrete.listIntegrals result result.total
  read := equality.readCode
  read_pure := equality.readCode_pure result.total
  read_eval rows point input := (equality.eval_readCode result.total rows point input).trans
    (pointWeight_singleton result _ point)

end RePPL.Inference.Exact.Enumerate.Listed

namespace RePPL.Inference.Enumerate

open _root_.RePPL.Ch _root_.RePPL.Ch.Syntax.Core _root_.RePPL.Ch.Syntax.Type _root_.RePPL.Ch.Carrier.Base _root_.RePPL.Ch.Syntax _root_.RePPL.Ch.Carrier.Space _root_.Probability.Measure _root_.Probability.Real _root_.Probability.Algebra
open _root_.RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open _root_.RePPL.Inference.Exact.RuntimeTable (Entries Prepared)

end RePPL.Inference.Enumerate

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
