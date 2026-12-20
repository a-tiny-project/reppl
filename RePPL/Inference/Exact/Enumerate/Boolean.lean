module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerate.Walk.Basic
public import RePPL.Ch.Syntax.Core
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Boolean

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Probability.Measure Probability.Real

section Boolean

noncomputable def masses : List (Bool × NNReal) → NNReal × NNReal
  | [] => (NNReal.zero, NNReal.zero)
  | (false, weight) :: rest => (NNReal.add weight (masses rest).1, (masses rest).2)
  | (true, weight) :: rest => ((masses rest).1, NNReal.add weight (masses rest).2)

ch def step over context ⊢ (𝔹 × ℝ≥0) → (ℝ≥0 × ℝ≥0) → (ℝ≥0 × ℝ≥0) :=
  fun (row : 𝔹 × ℝ≥0) => fun (masses : ℝ≥0 × ℝ≥0) =>
    if row.1 then (masses.1, row.2 + masses.2)
    else (row.2 + masses.1, masses.2)

theorem step_pure {context : Ctx} : Core.Pure (step (context := context)) := rfl

def readCode (ops : ListOps.Carrier) {context : Ctx} (rows : Val context (ops.Rows .bool)) :
    Val context (.product (.real .nonneg) (.real .nonneg)) :=
  ops.fold step (ch% ((0 : ℝ≥0), (0 : ℝ≥0))) rows

theorem readCode_pure (ops : ListOps.Carrier) {context : Ctx} {rows : Val context (ops.Rows .bool)}
    (pure : Core.Pure rows) : Core.Pure (readCode ops rows) :=
  ops.fold_pure rfl rfl step_pure rfl pure

@[trust_claim] theorem readCode_eval (ops : ListOps.Carrier) {context : Ctx}
    {rows : Val context (ops.Rows .bool)} (pure : Core.Pure rows) (input : Env base context) :
    (readCode ops rows).eval base (readCode_pure ops pure) input =
      masses (ops.read (rows.eval base pure input)) := by
  refine (ops.eval_fold rfl rfl step_pure rfl pure input).trans ?_
  simp only [step, phrase_eval, Var.get, BinaryOp.eval, Ty.share]
  induction ops.read (rows.eval base pure input) with
  | nil => exact Prod.ext NNReal.ofRat_zero NNReal.ofRat_zero
  | cons row rest previous =>
      rw [List.foldr_cons, previous]
      obtain ⟨value, weight⟩ := row
      cases value <;> rfl

@[trust_claim] theorem measure_false (rows : List (Bool × NNReal)) :
    RuntimeTable.measure FirstOrder.bool.space rows (Set.singleton false) =
      ENNReal.finite (masses rows).1 := by
  rw [Discrete.measure_singleton Discrete.bool FirstOrder.bool]
  apply congrArg ENNReal.finite
  induction rows with
  | nil => rfl
  | cons row rest previous =>
      obtain ⟨value, weight⟩ := row
      cases value
      · exact congrArg (NNReal.add weight) previous
      · exact (NNReal.zero_add _).trans previous

@[trust_claim] theorem measure_true (rows : List (Bool × NNReal)) :
    RuntimeTable.measure FirstOrder.bool.space rows (Set.singleton true) =
      ENNReal.finite (masses rows).2 := by
  rw [Discrete.measure_singleton Discrete.bool FirstOrder.bool]
  apply congrArg ENNReal.finite
  induction rows with
  | nil => rfl
  | cons row rest previous =>
      obtain ⟨value, weight⟩ := row
      cases value
      · exact (NNReal.zero_add _).trans previous
      · exact congrArg (NNReal.add weight) previous

def sourceCode (ops : ListOps.Carrier) {context : Ctx} (code : Val context (Walk.Accum ops .bool)) :
    Val context (.product (.real .nonneg) (.real .nonneg)) :=
  readCode ops (Walk.startCode ops code)

theorem sourceCode_pure (ops : ListOps.Carrier) {context : Ctx}
    {code : Val context (Walk.Accum ops .bool)} (pure : Core.Pure code) :
    Core.Pure (sourceCode ops code) :=
  readCode_pure ops (Walk.startCode_pure ops rfl pure)

@[trust_claim] theorem sourceCode_correct (ops : ListOps.Carrier) {context : Ctx} {grade : Grade}
    {source : Code context grade .bool} {code : Val context (Walk.Accum ops .bool)}
    (emits : Walk.Emits ops source code) (environment : FirstOrderContext context) :
    ∃ meaning : FirstOrderInterpretation environment .bool source,
      ∀ input,
        let read := (sourceCode ops code).eval base (sourceCode_pure ops emits.pure) input
        ENNReal.finite read.1 = meaning.kernel input (Set.singleton false) ∧
          ENNReal.finite read.2 = meaning.kernel input (Set.singleton true) := by
  obtain ⟨meaning, law⟩ := emits.sound environment .bool
  refine ⟨meaning, fun input => ?_⟩
  have measures := Walk.measure_start ops rfl emits.pure input (law input)
  dsimp only [sourceCode]
  rw [readCode_eval ops (Walk.startCode_pure ops rfl emits.pure) input]
  exact ⟨(measure_false _).symm.trans
      (congrArg (fun measure => measure (Set.singleton false)) measures),
    (measure_true _).symm.trans (congrArg (fun measure => measure (Set.singleton true)) measures)⟩

end Boolean

end RePPL.Inference.Exact.Enumerate.Boolean

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
