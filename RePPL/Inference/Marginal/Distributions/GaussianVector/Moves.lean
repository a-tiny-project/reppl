module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Marginal.Distributions.GaussianVector.Law
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The Gaussian moves on syntax

Each move on the statistic is a closed function of the rows applied to its
arguments: a row is appended by `snocRowFn` and a block by `appendFn`, and an
observation collapses the rows by `collapseFn` with `evidenceFn` as its weight.
The moves are pure on pure arguments, and evaluate to the functions the law is
stated over (`Law.lean`). The closed functions read no context, so the update
and weight agree with their values at the empty context.
-/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.GaussianVector.Moves

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Distributions.GaussianVector.Update RePPL.Distributions.GaussianVector.Network RePPL.Distributions.GaussianVector.NetworkLaw
open Probability Probability.Real
open RePPL.Distributions.Functions.List (realList_reals appendFn appendFn_eval)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)

/-! ### The functions of values -/

/-- The rows before any draw. -/
noncomputable def emptyFn : (Ty.list RowTy).denote base := denoteEncode base RowTy []

/-- Append a row. -/
noncomputable def extendFn (rows : (Ty.list RowTy).denote base) (row : RowTy.denote base) :
    (Ty.list RowTy).denote base :=
  denoteEncode base RowTy (denoteDecode base RowTy rows ++ [row])

/-- Append a block of rows. -/
noncomputable def entryFn (rows block : (Ty.list RowTy).denote base) :
    (Ty.list RowTy).denote base :=
  denoteEncode base RowTy (denoteDecode base RowTy rows ++ denoteDecode base RowTy block)

/-- Collapse the rows on an observation. -/
noncomputable def updateFn (rows : (Ty.list RowTy).denote base) (seen : Law.Seen) :
    (Ty.list RowTy).denote base :=
  denoteEncode base RowTy (Law.collapse (denoteDecode base RowTy rows) seen)

/-- The observation's evidence. -/
noncomputable def weightFn (rows : (Ty.list RowTy).denote base) (seen : Law.Seen) : NNReal :=
  Law.evidence (denoteDecode base RowTy rows) seen

/-- The observation's evidence and collapsed rows paired together. -/
noncomputable def stepFn (rows : (Ty.list RowTy).denote base) (seen : Law.Seen) :
    NNReal × (Ty.list RowTy).denote base :=
  (weightFn rows seen, updateFn rows seen)

/-! ### The moves -/

variable {context : Ctx}

def emptyRows : Val context (.list RowTy) := ch% []

def extendRows (rows : Val context (.list RowTy)) (row : Val context RowTy) :
    Val context (.list RowTy) :=
  ch% snocRowFn rows row

def entryRows (rows block : Val context (.list RowTy)) : Val context (.list RowTy) :=
  ch% appendFn rows block

def updateRows (rows : Val context (.list RowTy)) (seen : Val context ObservationTy) :
    Val context (.list RowTy) :=
  ch% collapseFn rows seen

def weightRows (rows : Val context (.list RowTy)) (seen : Val context ObservationTy) :
    Val context (.real .nonneg) :=
  ch% toNNReal (evidenceFn rows seen)

def stepRows (rows : Val context (.list RowTy)) (seen : Val context ObservationTy) :
    Val context (.product (.real .nonneg) (.list RowTy)) :=
  ch% RePPL.Distributions.GaussianVector.Update.updateFn rows seen

/-! ### Purity -/

theorem emptyRows_pure : Pure (emptyRows (context := context)) := rfl

theorem extendRows_pure {rows : Val context (.list RowTy)} {row : Val context RowTy}
    (rowsPure : Pure rows) (rowPure : Pure row) : Pure (extendRows rows row) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rowsPure⟩, rowPure⟩

theorem entryRows_pure {rows block : Val context (.list RowTy)} (rowsPure : Pure rows)
    (blockPure : Pure block) : Pure (entryRows rows block) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rowsPure⟩, blockPure⟩

theorem updateRows_pure {rows : Val context (.list RowTy)} {seen : Val context ObservationTy}
    (rowsPure : Pure rows) (seenPure : Pure seen) : Pure (updateRows rows seen) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨collapseFn_pure, rowsPure⟩, seenPure⟩

theorem weightRows_pure {rows : Val context (.list RowTy)} {seen : Val context ObservationTy}
    (rowsPure : Pure rows) (seenPure : Pure seen) : Pure (weightRows rows seen) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨evidenceFn_pure, rowsPure⟩, seenPure⟩

theorem stepRows_pure {rows : Val context (.list RowTy)} {seen : Val context ObservationTy}
    (rowsPure : Pure rows) (seenPure : Pure seen) : Pure (stepRows rows seen) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨RePPL.Distributions.GaussianVector.Update.updateFn_pure, rowsPure⟩, seenPure⟩

/-! ### Evaluation -/

theorem emptyRows_eval (environment : Env base context) :
    (emptyRows (context := context)).eval base emptyRows_pure environment = emptyFn := by
  exact Surface.Derived.ListLaw.eval_nilValue base _ environment

theorem extendRows_eval {rows : Val context (.list RowTy)} {row : Val context RowTy}
    (rowsPure : Pure rows) (rowPure : Pure row) (environment : Env base context) :
    (extendRows rows row).eval base (extendRows_pure rowsPure rowPure) environment =
      extendFn (rows.eval base rowsPure environment) (row.eval base rowPure environment) := by
  simp only [extendRows, phrase_eval]
  rw [extendFn, ← snocRowFn_eval _ environment, denoteEncode_decode]

theorem entryRows_eval {rows block : Val context (.list RowTy)} (rowsPure : Pure rows)
    (blockPure : Pure block) (environment : Env base context) :
    (entryRows rows block).eval base (entryRows_pure rowsPure blockPure) environment =
      entryFn (rows.eval base rowsPure environment) (block.eval base blockPure environment) := by
  simp only [entryRows, phrase_eval]
  rw [entryFn, ← appendFn_eval environment, denoteEncode_decode]

theorem toRow_injective : Function.Injective toRow := by
  intro left right same
  obtain ⟨intercept, coefficients, variance⟩ := left
  obtain ⟨intercept', coefficients', variance'⟩ := right
  simp only [toRow, Probability.Analysis.Gaussian.Row.mk.injEq] at same
  obtain ⟨first, second, third⟩ := same
  rw [Subtype.ext first, ← realList_reals coefficients, second, realList_reals, Subtype.ext third]

/-- `collapseFn` evaluates alike in every context. -/
theorem collapseFn_closed (pure : Pure (collapseFn (c := context))) (environment : Env base context)
    (rows : (Ty.list RowTy).denote base) (seen : Law.Seen) :
    (collapseFn (c := context)).eval base pure environment rows seen = updateFn rows seen := by
  refine (denoteEncode_decode base RowTy _).symm.trans (congrArg (denoteEncode base RowTy) ?_)
  unfold Law.collapse
  rw [denoteEncode_decode]
  exact (List.map_inj_right toRow_injective).mp ((collapseFn_eval environment pure rows seen).trans
    (collapseFn_eval (c := []) () _ rows seen).symm)

/-- `evidenceFn` evaluates alike in every context. -/
theorem evidenceFn_closed (pure : Pure (evidenceFn (c := context))) (environment : Env base context)
    (rows : (Ty.list RowTy).denote base) (seen : Law.Seen) :
    UnaryOp.eval base (.widen (e := .nonneg) rfl)
        ((evidenceFn (c := context)).eval base pure environment rows seen) =
      weightFn rows seen := by
  unfold weightFn Law.evidence
  rw [denoteEncode_decode]
  exact ENNReal.finite_injective ((evidenceFn_eval environment pure rows seen).trans
    (evidenceFn_eval (c := []) () _ rows seen).symm)

theorem updateRows_eval {rows : Val context (.list RowTy)} {seen : Val context ObservationTy}
    (rowsPure : Pure rows) (seenPure : Pure seen) (environment : Env base context) :
    (updateRows rows seen).eval base (updateRows_pure rowsPure seenPure) environment =
      updateFn (rows.eval base rowsPure environment) (seen.eval base seenPure environment) := by
  simp only [updateRows, phrase_eval]
  exact collapseFn_closed _ environment _ _

theorem weightRows_eval {rows : Val context (.list RowTy)} {seen : Val context ObservationTy}
    (rowsPure : Pure rows) (seenPure : Pure seen) (environment : Env base context) :
    (weightRows rows seen).eval base (weightRows_pure rowsPure seenPure) environment =
      weightFn (rows.eval base rowsPure environment) (seen.eval base seenPure environment) := by
  simp only [weightRows, phrase_eval]
  exact evidenceFn_closed _ environment _ _

/-- `Update.updateFn` evaluates alike in every context to `(weightFn, updateFn)`. -/
theorem stepFn_closed (pure : Pure (RePPL.Distributions.GaussianVector.Update.updateFn (c := context)))
    (environment : Env base context) (rows : (Ty.list RowTy).denote base) (seen : Law.Seen) :
    (RePPL.Distributions.GaussianVector.Update.updateFn (c := context)).eval base pure environment
        rows seen =
      stepFn rows seen := by
  refine Prod.ext ?_ ?_
  · unfold stepFn weightFn Law.evidence
    rw [denoteEncode_decode]
    exact ENNReal.finite_injective
      ((RePPL.Distributions.GaussianVector.Update.updateFn_evidence environment pure rows seen).trans
        (evidenceFn_evidence (c := []) () _ rows seen).symm)
  · refine (denoteEncode_decode base RowTy _).symm.trans (congrArg (denoteEncode base RowTy) ?_)
    unfold Law.collapse
    rw [denoteEncode_decode]
    exact (List.map_inj_right toRow_injective).mp
      ((RePPL.Distributions.GaussianVector.Update.updateFn_update environment pure rows seen).trans
        (collapseFn_update (c := []) () _ rows seen).symm)

theorem stepRows_eval {rows : Val context (.list RowTy)} {seen : Val context ObservationTy}
    (rowsPure : Pure rows) (seenPure : Pure seen) (environment : Env base context) :
    (stepRows rows seen).eval base (stepRows_pure rowsPure seenPure) environment =
      stepFn (rows.eval base rowsPure environment) (seen.eval base seenPure environment) := by
  simp only [stepRows, phrase_eval]
  exact stepFn_closed _ environment _ _

end RePPL.Inference.Marginal.Distributions.GaussianVector.Moves

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
