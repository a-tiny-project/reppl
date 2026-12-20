module
public import RePPL.Ch.Surface
public import RePPL.Api
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Measurable.Evidence

public import RePPL.Ch.Meaning.FirstOrder.Fold
public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.FirstOrder.Reads
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import Probability.Analysis.Gaussian.Network.Factor
public import RePPL.Distributions.Functions.List
meta import Trust.Claim

@[expose] public section

/-! # The factorization of a runtime covariance, as a Church program

`factor` reads a mean `m : List ℝ` and a covariance `Σ : List (List ℝ)` from
its context and returns the typed result of Probability's exact factorization
(`Analysis.Gaussian.factor`) as one value of `ResultTy`:

- `inl k`: `shape k`, row `k` is ragged, or `k = n` and the mean is.
- `inr (inl (i, j))`: `asymmetric i j`, `Σᵢⱼ ≠ Σⱼᵢ` with `j < i`.
- `inr (inr (inl (k, v)))`: `pivot k v`, the first Schur complement `v ≤ 0`.
- `inr (inr (inr (inl k)))`: `numerical k`, which only native execution answers.
- `inr (inr (inr (inr rows)))`: `network`, its regression rows in order, each
  an intercept, its coefficients and a positive innovation variance.

The program is one `foldM` over the rows of `Σ` followed by one return. The
fold's state is either the first nonpositive pivot with its row, or the
accepted regression rows, newest first. A step regresses the next row on the
accepted rows, solving through them last row first, and guards the new pivot
with `toPositive?`. Only the positive branch keeps the row, and every division
is by an accepted variance, an `ℝ>0`. After the fold the return checks the
shape, then the symmetry, then reads the fold's state, so its answer is
Probability's at every input. Nothing adds jitter, clamps a pivot or symmetrizes.

λCh reads a list only by folding it, so every index the program needs is the
length of a list it already holds: `entryAlongFn pre vs` is `vs`'s entry at
`pre.length`. Equality of reals is `¬(a < b) ∧ ¬(b < a)`.

Each helper is a closed function whose evaluation is a Lean list function
(`*_eval`). The law (`factor_law`) is the point mass at Probability's answer, read
from the fold's law (`foldM_ret`) and the helpers' evaluations.

A call `call mean covariance` substitutes its arguments. Its first-order kernel
is the point mass at Probability's answer for the arguments' values
(`factor_kernel`). `factorValue` is the same computation as one value, a right
fold of continuations, whose evaluation is the answer (`factorValue_eval`), so
the answer is measurable and `kernel` is its deterministic kernel.
`factor_call_law` gives that kernel at every first-order reading for the
registry. Clients supply `Safe` and the Port first-order reading.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector.Factor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space RePPL.Distributions.Functions.List
open Probability Probability.Real
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul sub div neg lt zero)
open Probability.Analysis.Gaussian (Row Network FieldResult entry dot combine solveReversed
  regressRow raggedFrom shapeFailure asymmetricColumn asymmetricRow asymmetry matrixEntry
  factorStep factorRows)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)
open Carrier.Stock.Real (realLift)

/-! ### Types -/

/-- A regression row: its intercept, its coefficients and its positive
innovation variance. -/
abbrev RowTy : Ty := .product (.real .all) (.product (.list (.real .all)) (.real .positive))

/-- The fold's state: the first nonpositive pivot with its row, or the
accepted rows, newest first. -/
abbrev StateTy : Ty := .sum (.product .nat (.real .all)) (.list RowTy)

/-- The typed result: `shape`, `asymmetric`, `pivot`, `numerical` and
`network`, in that order. -/
abbrev ResultTy : Ty :=
  .sum .nat
    (.sum (.product .nat .nat) (.sum (.product .nat (.real .all)) (.sum .nat (.list RowTy))))

/-- A row as Probability reads it. -/
noncomputable def toRow (row : RowTy.denote base) : Row := ⟨row.1.val, reals row.2.1, row.2.2.val⟩

/-- An option as a sum, with `none` on the left. -/
def optionSum {α : Type} : Option α → Unit ⊕ α
  | none => .inl ()
  | some value => .inr value

/-- Probability's answer as a value of `ResultTy`. -/
noncomputable def encode : FieldResult → ResultTy.denote base
  | .shape row => .inl row
  | .asymmetric row column => .inr (.inl (row, column))
  | .pivot row value => .inr (.inr (.inl (row, realLift value)))
  | .numerical row => .inr (.inr (.inr (.inl row)))
  | .network network =>
      .inr (.inr (.inr (.inr (denoteEncode base RowTy
        (network.rows.attach.map fun (row : { row // row ∈ network.rows }) =>
          (realLift row.1.intercept, realList row.1.coefficients,
            (⟨row.1.variance, network.positive row.1 row.2⟩ : (Ty.real .positive).denote base)))))))

/-! ### Helpers

Each helper is a closed function value, so it can be used at any context. The
list helpers it builds on are in `RePPL.Distributions.Functions.List`. -/

section Helpers

variable {c : Ctx}

/-- One row of the solve, last row first. The state is the rows below this one
and their solution. The new unknown is the value's residual on the row,
divided by the row's variance, and the earlier unknowns lose that multiple of
the row's coefficients. Context: values, then the solve's rows. -/
ch def solveStep over c (values : List ℝ) ⊢
    RowTy → (List RowTy × List ℝ) → (List RowTy × List ℝ) :=
  fun row state =>
    let coefficient := (entryAlongFn state.1 values - dotFn row.2.1 values) / row.2.2
    (row :: state.1, snocFn (combineFn (-coefficient) state.2 row.2.1) coefficient)

ch def solveFn over c ⊢ List RowTy → List ℝ → List ℝ :=
  fun rows values => (foldr solveStep (([], []) : List RowTy × List ℝ) rows).2

ch def stepFn over c ⊢ List ℝ → StateTy → List ℝ → StateTy :=
  fun mean state row =>
    match state with
    | inl failure => inl failure
    | inr rows =>
      let coefficients := solveFn rows row
      let pivot := entryAlongFn rows row - dotFn coefficients row
      match toPositive? pivot with
      | inl failure => inl (lengthFn rows, pivot)
      | inr variance =>
        inr ((entryAlongFn rows mean - dotFn coefficients mean, coefficients, variance) :: rows)

ch def raggedFn over c ⊢ ℕ → List (List ℝ) → List (List ℝ) → (Unit ⊕ ℕ) :=
  fun count rows =>
    foldr (fun row rest passed =>
      if lengthFn row == count then rest (row :: passed) else inr (lengthFn passed))
      (fun passed => inl ()) rows

ch def shapeFn over c ⊢ List ℝ → List (List ℝ) → (Unit ⊕ ℕ) :=
  fun mean covariance =>
    match raggedFn (lengthFn covariance) covariance [] with
    | inl clean =>
      if lengthFn mean == lengthFn covariance then inl () else inr (lengthFn covariance)
    | inr failure => inr failure

abbrev ColumnTy : Ty :=
  .product (.list (.real .all)) (.product (.list (.list (.real .all))) (.sum .unit .nat))

ch def columnStep over c (row : List ℝ) (before : List (List ℝ)) ⊢
    List ℝ → ColumnTy → ColumnTy :=
  fun column state =>
    (tailOf state.1, column :: state.2.1,
      match state.2.2 with
      | inl clean =>
        if realEq (headOf state.1) (entryAlongFn before column)
        then inl () else inr (lengthFn state.2.1)
      | inr failure => inr failure)

ch def columnFn over c ⊢ List ℝ → List (List ℝ) → (Unit ⊕ ℕ) :=
  fun row before => (foldr columnStep ((row, [], inl ()) : ColumnTy) before).2.2

ch def asymmetryFn over c ⊢ List (List ℝ) → (Unit ⊕ (ℕ × ℕ)) :=
  fun covariance =>
    (foldr (fun row rest state =>
      rest (row :: state.1,
        match state.2 with
        | inl clean =>
          match columnFn row state.1 with
          | inl clean => inl ()
          | inr column => inr (lengthFn state.1, column)
        | inr failure => inr failure))
      (fun state => state.2) covariance :
        (List (List ℝ) × (Unit ⊕ (ℕ × ℕ))) → (Unit ⊕ (ℕ × ℕ))) ([], inl ())

ch def finishFn over c ⊢ StateTy → ResultTy :=
  fun state =>
    match state with
    | inl failure => inr (inr (inl failure))
    | inr rows => inr (inr (inr (inr (reverseFn rows))))

ch def assembleFn over c ⊢ List ℝ → List (List ℝ) → StateTy → ResultTy :=
  fun mean covariance state =>
    match shapeFn mean covariance with
    | inl clean =>
      match asymmetryFn covariance with
      | inl clean => finishFn state
      | inr failure => inr (inl failure)
    | inr failure => inl failure

end Helpers

/-! ### The program -/

/-- The context of `factor`: the covariance, then the mean. -/
abbrev FactorCtx : Ctx := [.list (.list (.real .all)), .list (.real .all)]

/-- One step of the fold over the covariance's rows. Context: the row, the
state, the covariance, the mean. -/
ch def stepValue (mean : List ℝ) (covariance : List (List ℝ)) (state : StateTy)
    (row : List ℝ) ⊢ StateTy :=
  stepFn mean state row

ch def answerValue (mean : List ℝ) (covariance : List (List ℝ)) (state : StateTy) ⊢ ResultTy :=
  assembleFn mean covariance state

/-- Converts a multivariate Gaussian specified by a `mean` vector and
`covariance` matrix into a sequential linear-Gaussian belief network (Cholesky
regression rows), allowing sampling and exact Kalman conditioning without
repeated matrix inversions.

Deterministic `λCh` Cholesky-style factorization returning `Prob ResultTy`.

**Obligations.** Succeeds (`inr rows`) when `covariance` is square, symmetric,
positive-definite, and length-matched to `mean`. On invalid inputs it returns
`inl` naming the first failed structural or positivity check without crashing.

**Surface spelling.**
`let res ← RePPL.Distributions.GaussianVector.Factor.factor mean cov`. -/
@[api distributions]
ch def factor (mean : List ℝ) (covariance : List (List ℝ)) ⊢ Prob ResultTy := do
  let mut state : StateTy := inr []
  for row in covariance do
    state := stepValue
  return answerValue

section Evaluation
variable {c : Ctx} (env : Env base c)

/-- A list value of rows, read as Probability's rows. -/
noncomputable def readRows (rows : (Ty.list RowTy).denote base) : List Row :=
  (denoteDecode base RowTy rows).map toRow

theorem foldr_invariant {α β : Type} (step : α → β → β) (initial : β) (holds : List α → β → Prop)
    (nil : holds [] initial)
    (cons : ∀ head tail state, holds tail state → holds (head :: tail) (step head state)) :
    ∀ values : List α, holds values (values.foldr step initial)
  | [] => nil
  | head :: tail => cons head tail _ (foldr_invariant step initial holds nil cons tail)

theorem solveFn_eval (pure : Pure (solveFn (c := c))) (rows : (Ty.list RowTy).denote base)
    (values : (Ty.list (.real .all)).denote base) :
    (solveFn (c := c)).eval base pure env rows values =
      realList (solveReversed (readRows rows) (reals values)) := by
  revert pure
  unfold solveFn solveStep
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (realList_reals _).symm.trans (congrArg realList
    (foldr_invariant _ _
      (fun (list : List (RowTy.denote base)) (state : (Ty.list RowTy).denote base ×
        (Ty.list (.real .all)).denote base) =>
          state.1 = denoteEncode base RowTy list ∧
            reals state.2 = solveReversed (list.map toRow) (reals values))
      ⟨rfl, by unfold reals; rw [denoteDecode_encode]; rfl⟩ ?_ (denoteDecode base RowTy rows)).2)
  intro row list state held
  obtain ⟨rowsHeld, solved⟩ := held
  refine ⟨?_, ?_⟩
  · simp only [rowsHeld, denoteDecode_encode]
  · simp only [snocFn_reals, combineFn_reals, entryAlongFn_reals, dotFn_reals, rowsHeld,
      denoteDecode_encode, solved, UnaryOp.eval, BinaryOp.eval, List.map_cons, solveReversed,
      List.length_map, toRow]
    rfl

/-- One step of the fold, as a Lean function. -/
noncomputable def churchStep (mean : List Carrier) :
    StateTy.denote base → List Carrier → StateTy.denote base
  | .inl failure, _ => .inl failure
  | .inr rows, row =>
      match base.classify .positive (sub (entry row (denoteDecode base RowTy rows).length)
          (dot (solveReversed (readRows rows) row) row)) with
      | .inl _ =>
          .inl ((denoteDecode base RowTy rows).length,
            realLift (sub (entry row (denoteDecode base RowTy rows).length)
              (dot (solveReversed (readRows rows) row) row)))
      | .inr variance =>
          .inr (denoteEncode base RowTy
            ((realLift (sub (entry mean (denoteDecode base RowTy rows).length)
                  (dot (solveReversed (readRows rows) row) mean)),
                realList (solveReversed (readRows rows) row), variance) ::
              denoteDecode base RowTy rows))

theorem stepFn_eval (pure : Pure (stepFn (c := c))) (mean : List Carrier)
    (state : StateTy.denote base) (row : List Carrier) :
    (stepFn (c := c)).eval base pure env (realList mean) state (realList row) =
      churchStep mean state row := by
  revert pure
  unfold stepFn
  intro pure
  cases state with
  | inl failure => simp only [phrase_eval, Var.get, churchStep]
  | inr rows =>
      simp only [phrase_eval, Var.get, solveFn_eval, entryAlongFn_reals, dotFn_reals,
        lengthFn_decode, reals_realList, UnaryOp.eval, BinaryOp.eval, base_sub,
        Surface.Derived.ListLaw.eval_consValue, churchStep]
      split <;> rename_i guard <;> simp only [guard] <;> rfl

/-! #### The shape pass -/

theorem raggedFn_eval (pure : Pure (raggedFn (c := c))) (count : Nat) :
    ∀ (rows passed : List (List Carrier)),
      (raggedFn (c := c)).eval base pure env count (realRows rows) (realRows passed) =
        optionSum (raggedFrom count passed.length rows) := by
  revert pure
  unfold raggedFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  intro rows
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, decode_realRows,
    Surface.Derived.ListLaw.eval_consValue, lengthFn_decode, BinaryOp.eval]
  induction rows with
  | nil => intro _; rfl
  | cons row rows held =>
      intro passed
      by_cases equal : row.length = count
      · simp only [List.map_cons, List.foldr_cons, raggedFrom, decode_realList, decode_realRows,
          List.length_map, natBeq_of_eq equal, ite_eq_left equal]
        exact held (row :: passed)
      · simp only [List.map_cons, List.foldr_cons, raggedFrom, decode_realList, decode_realRows,
          List.length_map, natBeq_of_ne equal, ite_eq_right equal]
        rfl

theorem shapeFn_eval (pure : Pure (shapeFn (c := c))) (mean : List Carrier)
    (covariance : List (List Carrier)) :
    (shapeFn (c := c)).eval base pure env (realList mean) (realRows covariance) =
      optionSum (shapeFailure mean covariance) := by
  revert pure
  unfold shapeFn
  intro pure
  simp only [phrase_eval, Var.get, lengthFn_decode, decode_realRows, decode_realList,
    List.length_map, Surface.Derived.ListLaw.eval_nilValue]
  rw [show denoteEncode base (.list (.real .all)) [] = realRows [] from rfl, raggedFn_eval]
  unfold shapeFailure
  cases raggedFrom covariance.length 0 covariance with
  | some row => rfl
  | none =>
      by_cases equal : mean.length = covariance.length
      · simp only [optionSum, BinaryOp.eval, natBeq_of_eq equal, ite_eq_left equal]
      · simp only [optionSum, BinaryOp.eval, natBeq_of_ne equal, ite_eq_right equal]

/-! #### The symmetry pass -/

/-- A right fold over the reversed prefix of length `j` reaches the `j`-th
state of a sequence that each row advances. -/
theorem foldr_reverse_take {β γ : Type} (step : β → γ → γ) (rows : List β) (fallback : β)
    (state : Nat → γ) {count : Nat} (bounded : count ≤ rows.length)
    (advance : ∀ j, j < count → step (rows.getD j fallback) (state j) = state (j + 1)) :
    ∀ j, j ≤ count → ((rows.take j).reverse).foldr step (state 0) = state j
  | 0, _ => rfl
  | j + 1, below => by
      have inside : j < rows.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldr_cons,
        foldr_reverse_take step rows fallback state bounded advance j (by omega)]
      have moved := advance j (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] at moved

theorem take_add_one_reverse {β : Type} (rows : List β) (fallback : β) {j : Nat}
    (inside : j < rows.length) :
    (rows.take (j + 1)).reverse = rows.getD j fallback :: (rows.take j).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem inside, Option.getD_some]

theorem getD_realList (rows : List (List Carrier)) (index : Nat) :
    (rows.map realList).getD index (realList []) = realList (rows.getD index []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rows[index]? <;> rfl

theorem map_val_realLift (values : List Carrier) :
    (values.map realLift).map Subtype.val = values := by
  rw [List.map_map]
  exact List.map_id values

theorem columnFn_eval (pure : Pure (columnFn (c := c))) (covariance : List (List Carrier))
    {row : Nat} (below : row < covariance.length) :
    (columnFn (c := c)).eval base pure env (realList (covariance.getD row []))
        (realRows (covariance.take row).reverse) =
      optionSum (asymmetricColumn covariance row row) := by
  revert pure
  unfold columnFn columnStep
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, decode_realRows,
    Surface.Derived.ListLaw.eval_consValue, Surface.Derived.ListLaw.eval_nilValue, realEq_eval,
    headOf_eval, tailOf_eval, entryAlongFn_reals, lengthFn_decode, List.map_reverse, List.map_take,
    List.length_reverse, List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt below)]
  refine congrArg (fun state => state.2.2)
    (foldr_reverse_take _ (covariance.map realList) (realList [])
      (fun j =>
        (realList ((covariance.getD row []).drop j), realRows (covariance.take j).reverse,
          optionSum (asymmetricColumn covariance row j)))
      (by rw [List.length_map]; exact Nat.le_of_lt below) ?_ row (Nat.le_refl _))
  intro column before
  have inside : column < covariance.length := by omega
  rw [getD_realList]
  dsimp only
  simp only [decode_realList, decode_realRows, List.length_map, List.length_reverse,
    List.length_take, map_val_realLift]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show denoteEncode base (.real .all) _ = denoteEncode base (.real .all) _
    rw [← List.map_tail, List.tail_drop]
  · show denoteEncode base (.list (.real .all)) _ = denoteEncode base (.list (.real .all)) _
    rw [take_add_one_reverse covariance [] inside, List.map_cons]
  · dsimp only
    rw [Nat.min_eq_left (Nat.le_of_lt inside)]
    cases searched : asymmetricColumn covariance row column with
    | some found => simp only [optionSum, asymmetricColumn, searched]
    | none =>
        by_cases equal : matrixEntry covariance row column = matrixEntry covariance column row
        · have same : realEqual ((covariance.getD row []).drop column |>.headD zero)
                (entry (covariance.getD column []) row) = true :=
            (realEqual_iff _ _).mpr ((entry_eq_headD _ _).symm.trans equal)
          simp only [optionSum, asymmetricColumn, searched, reals_realList, same, ite_eq_left equal]
        · have different : realEqual ((covariance.getD row []).drop column |>.headD zero)
                (entry (covariance.getD column []) row) = false := by
            cases same : realEqual _ _
            · rfl
            · exact absurd ((entry_eq_headD _ _).trans ((realEqual_iff _ _).mp same)) equal
          simp only [optionSum, asymmetricColumn, searched, reals_realList, different,
            ite_eq_right equal]

theorem columnFn_pure : Pure (columnFn (c := [])) := rfl

/-- The column search reads nothing from its context. -/
theorem columnFn_closed (pure : Pure (columnFn (c := c))) :
    (columnFn (c := c)).eval base pure env = (columnFn (c := [])).eval base columnFn_pure () := by
  revert pure
  unfold columnFn columnStep
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  have closed := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right columnFn_pure))))
  unfold columnStep at closed
  funext first second
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2,
    Surface.Derived.ListLaw.eval_foldValue base closed.1 closed.2.1 closed.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, realEq_eval, headOf_eval, tailOf_eval,
    entryAlongFn_reals, lengthFn_decode]

/-- A left fold over the prefix of length `j` reaches the `j`-th state of a
sequence that each row advances. -/
theorem foldl_take {β γ : Type} (step : γ → β → γ) (rows : List β) (fallback : β) (state : Nat → γ)
    (advance : ∀ j, j < rows.length → step (state j) (rows.getD j fallback) = state (j + 1)) :
    ∀ j, j ≤ rows.length → (rows.take j).foldl step (state 0) = state j
  | 0, _ => rfl
  | j + 1, below => by
      have inside : j < rows.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some, List.foldl_append,
        foldl_take step rows fallback state advance j (by omega), List.foldl_cons, List.foldl_nil]
      have moved := advance j inside
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] at moved

theorem asymmetryFn_eval (pure : Pure (asymmetryFn (c := c))) (covariance : List (List Carrier)) :
    (asymmetryFn (c := c)).eval base pure env (realRows covariance) =
      optionSum (asymmetry covariance) := by
  revert pure
  unfold asymmetryFn
  intro pure
  have parts :=
    (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left (Pure.right (Pure.right pure)))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, decode_realRows, lengthFn_decode, columnFn_closed,
    Surface.Derived.ListLaw.eval_consValue, Surface.Derived.ListLaw.eval_nilValue]
  refine (foldr_continue _ _ (covariance.map realList) _).trans ?_
  refine (congrArg Prod.snd
      (?_ : List.foldl _ (realRows [], (Sum.inl () : Unit ⊕ (Nat × Nat)))
          (covariance.map realList) =
        (realRows (covariance.take covariance.length).reverse,
          optionSum (asymmetricRow covariance covariance.length)))).trans
    rfl
  rw [← List.take_length (l := covariance.map realList), List.length_map]
  refine foldl_take _ (covariance.map realList) (realList [])
    (fun j => (realRows (covariance.take j).reverse, optionSum (asymmetricRow covariance j))) ?_
    covariance.length (by rw [List.length_map]; exact Nat.le_refl _)
  intro row inside
  rw [List.length_map] at inside
  rw [getD_realList]
  dsimp only
  rw [columnFn_eval (c := []) () _ covariance inside]
  simp only [decode_realRows, List.length_map, List.length_reverse, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt inside)]
  refine Prod.ext ?_ ?_
  · show denoteEncode base (.list (.real .all)) _ = denoteEncode base (.list (.real .all)) _
    rw [take_add_one_reverse covariance [] inside, List.map_cons]
  · dsimp only
    cases searched : asymmetricRow covariance row with
    | some found => simp only [optionSum, asymmetricRow, searched]
    | none =>
        cases column : asymmetricColumn covariance row row with
        | none => simp only [optionSum, asymmetricRow, searched, column, Option.map]
        | some found => simp only [optionSum, asymmetricRow, searched, column, Option.map]

/-! #### The answer -/

/-- The answer read from the fold's state, once both passes are clean. -/
noncomputable def finishState : StateTy.denote base → ResultTy.denote base
  | .inl failure => .inr (.inr (.inl failure))
  | .inr rows =>
      .inr (.inr (.inr (.inr (denoteEncode base RowTy (denoteDecode base RowTy rows).reverse))))

/-- The answer: the shape pass, then the symmetry pass, then the fold's state. -/
noncomputable def assemble (mean : List Carrier) (covariance : List (List Carrier))
    (state : StateTy.denote base) : ResultTy.denote base :=
  match shapeFailure mean covariance with
  | some row => .inl row
  | none =>
      match asymmetry covariance with
      | some pair => .inr (.inl pair)
      | none => finishState state

theorem finishFn_eval (pure : Pure (finishFn (c := c))) (state : StateTy.denote base) :
    (finishFn (c := c)).eval base pure env state = finishState state := by
  revert pure
  unfold finishFn
  intro pure
  cases state with
  | inl failure => simp only [phrase_eval, Var.get, finishState]
  | inr rows =>
      obtain ⟨list, rfl⟩ : ∃ list, rows = denoteEncode base RowTy list :=
        ⟨_, (denoteEncode_decode base RowTy rows).symm⟩
      simp only [phrase_eval, Var.get, reverseFn_eval, finishState, denoteDecode_encode]

theorem assembleFn_eval (pure : Pure (assembleFn (c := c))) (mean : List Carrier)
    (covariance : List (List Carrier)) (state : StateTy.denote base) :
    (assembleFn (c := c)).eval base pure env (realList mean) (realRows covariance) state =
      assemble mean covariance state := by
  revert pure
  unfold assembleFn
  intro pure
  simp only [phrase_eval, Var.get, shapeFn_eval, asymmetryFn_eval, finishFn_eval]
  unfold assemble
  cases shapeFailure mean covariance with
  | some row => rfl
  | none =>
      cases asymmetry covariance with
      | some pair => rfl
      | none => rfl

theorem stepFn_reals (pure : Pure (stepFn (c := c))) (mean : (Ty.list (.real .all)).denote base)
    (state : StateTy.denote base) (row : (Ty.list (.real .all)).denote base) :
    (stepFn (c := c)).eval base pure env mean state row =
      churchStep (reals mean) state (reals row) := by
  rw [← stepFn_eval env pure, realList_reals, realList_reals]

theorem assembleFn_reals (pure : Pure (assembleFn (c := c)))
    (mean : (Ty.list (.real .all)).denote base)
    (covariance : (Ty.list (.list (.real .all))).denote base) (state : StateTy.denote base) :
    (assembleFn (c := c)).eval base pure env mean covariance state =
      assemble (reals mean) (rowsReals covariance) state := by
  rw [← assembleFn_eval env pure, realList_reals, realRows_rowsReals]

end Evaluation

/-! ### Agreement with Probability's factorization -/

/-- A fold state of the program and one of Probability's fold agree: the same
failure, or the same rows, the program's listed newest first. -/
def Agrees : StateTy.denote base → Except (Nat × Carrier) (List Row) → Prop
  | .inl failure, .error failure' => (failure.1, failure.2.val) = failure'
  | .inr rows, .ok rows' => (denoteDecode base RowTy rows).reverse.map toRow = rows'
  | _, _ => False

theorem churchStep_agrees (mean : List Carrier) (row : List Carrier) :
    ∀ {state : StateTy.denote base} {state' : Except (Nat × Carrier) (List Row)},
      Agrees state state' → Agrees (churchStep mean state row) (factorStep mean state' row)
  | .inl _, .error _, same => same
  | .inr rows, .ok rows', same => by
      have reversed : rows'.reverse = readRows rows := by
        rw [← same, List.map_reverse, List.reverse_reverse]
        rfl
      have counted : rows'.length = (denoteDecode base RowTy rows).length := by
        rw [← same, List.length_map, List.length_reverse]
      have regressed : regressRow mean rows' row =
          ⟨sub (entry mean (denoteDecode base RowTy rows).length)
              (dot (solveReversed (readRows rows) row) mean),
            solveReversed (readRows rows) row,
            sub (entry row (denoteDecode base RowTy rows).length)
              (dot (solveReversed (readRows rows) row) row)⟩ := by
        unfold regressRow Analysis.Gaussian.solve
        rw [reversed, counted]
      by_cases positive : lt zero (sub (entry row (denoteDecode base RowTy rows).length)
          (dot (solveReversed (readRows rows) row) row))
      · have kept :=
          Analysis.Gaussian.factorStep_positive (mean := mean) (rows := rows') (row := row)
            (by rw [regressed]; exact positive)
        rw [kept, regressed]
        show Agrees (match base.classify .positive _ with
          | .inl _ => _
          | .inr variance => _) _
        rw [show base.classify .positive _ = _ from Carrier.Uniform.toPositive_of_positive positive]
        show List.map toRow
            (List.reverse (denoteDecode base RowTy (denoteEncode base RowTy (_ :: _)))) = _
        rw [denoteDecode_encode, List.reverse_cons, List.map_append, same]
        simp only [List.map_cons, List.map_nil, toRow, reals_realList]
        rfl
      · have stopped :=
          Analysis.Gaussian.factorStep_nonpositive (mean := mean) (rows := rows') (row := row)
            (by rw [regressed]; exact positive)
        rw [stopped, regressed]
        show Agrees (match base.classify .positive _ with
          | .inl _ => _
          | .inr variance => _) _
        rw [show base.classify .positive _ = _
            from Carrier.Uniform.toPositive_of_not_positive positive]
        show ((denoteDecode base RowTy rows).length, _) = (rows'.length, _)
        rw [counted]
        rfl
  | .inl _, .ok _, wrong => wrong.elim
  | .inr _, .error _, wrong => wrong.elim

theorem fold_agrees (mean : List Carrier) :
    ∀ (covariance : List (List Carrier)) {state : StateTy.denote base}
      {state' : Except (Nat × Carrier) (List Row)},
      Agrees state state' →
        Agrees (covariance.foldl (churchStep mean) state)
          (covariance.foldl (factorStep mean) state')
  | [], _, _, same => same
  | row :: covariance, _, _, same => fold_agrees mean covariance (churchStep_agrees mean row same)

theorem toRow_injective : Function.Injective toRow := by
  intro left right same
  obtain ⟨intercept, coefficients, variance⟩ := left
  obtain ⟨intercept', coefficients', variance'⟩ := right
  simp only [toRow, Row.mk.injEq] at same
  obtain ⟨first, second, third⟩ := same
  rw [Subtype.ext first, ← realList_reals coefficients, second, realList_reals, Subtype.ext third]

theorem rows_encoded {rows : List (RowTy.denote base)} {network : Network}
    (same : rows.map toRow = network.rows) :
    rows = network.rows.attach.map fun (row : { row // row ∈ network.rows }) =>
      (realLift row.1.intercept, realList row.1.coefficients,
        (⟨row.1.variance, network.positive row.1 row.2⟩ : (Ty.real .positive).denote base)) := by
  refine (List.map_inj_right toRow_injective).mp ?_
  rw [same, List.map_map]
  refine (List.attach_map_subtype_val network.rows).symm.trans (List.map_congr_left fun row _ => ?_)
  simp only [Function.comp, toRow, reals_realList]
  rfl

/-- The program's answer, as a Lean function, is Probability's factorization. -/
theorem assemble_factor (mean : List Carrier) (covariance : List (List Carrier)) :
    assemble mean covariance
        (covariance.foldl (churchStep mean) (.inr (denoteEncode base RowTy []))) =
      encode (Analysis.Gaussian.factor mean covariance) := by
  have agrees : Agrees (covariance.foldl (churchStep mean) (.inr (denoteEncode base RowTy [])))
      (factorRows mean covariance) :=
    fold_agrees mean covariance (state := .inr (denoteEncode base RowTy [])) (state' := .ok []) (by
      show List.map toRow (List.reverse (denoteDecode base RowTy (denoteEncode base RowTy []))) = []
      rw [denoteDecode_encode]; rfl)
  unfold assemble Analysis.Gaussian.factor
  cases shapeFailure mean covariance with
  | some row => rfl
  | none =>
      cases asymmetry covariance with
      | some pair => rfl
      | none =>
          dsimp only
          split
          · rename_i row value folded
            rw [folded] at agrees
            revert agrees
            cases covariance.foldl (churchStep mean) (.inr (denoteEncode base RowTy [])) with
            | inl failure =>
                intro same
                obtain ⟨index, entry⟩ := failure
                simp only [Agrees, Prod.mk.injEq] at same
                obtain ⟨rfl, rfl⟩ := same
                rfl
            | inr rows => intro wrong; exact wrong.elim
          · rename_i rows folded
            rw [folded] at agrees
            revert agrees
            cases covariance.foldl (churchStep mean) (.inr (denoteEncode base RowTy [])) with
            | inl failure => intro wrong; exact wrong.elim
            | inr accepted =>
                intro same
                have regressed := Analysis.Gaussian.factorRows_of_positive (mean := mean)
                  (Analysis.Gaussian.factorRows_ok folded)
                rw [folded, Except.ok.injEq] at regressed
                subst regressed
                show Sum.inr (Sum.inr (Sum.inr (Sum.inr
                    (denoteEncode base RowTy (denoteDecode base RowTy accepted).reverse)))) = _
                rw [rows_encoded
                    (network := Analysis.Gaussian.ofMoments mean covariance
                      (Analysis.Gaussian.factorRows_ok folded))
                    same]
                rfl

/-! ### The law -/

section Law

open Meaning (Safe)
open RePPL.Ch.Meaning.Safe.Meaning (meaning)
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.QuasiBorel Probability.Measure

/-- A safe fold of returns is the point mass at the left fold of its values.
Initial, step and list safety are supplied independently. -/
@[trust_claim] theorem foldM_ret {context : Ctx} {element state : Ty} (initial : Val context state)
    (step : Val (element :: state :: context) state) (ys : Val context (.list element))
    (safe : Safe (Syntax.Core.Code.foldM (.ret initial) (.ret step) ys) Set.univ)
    (initialSafe : Safe (Code.ret initial) Set.univ) (stepSafe : Safe (Code.ret step) Set.univ)
    (ysSafe : Safe ys Set.univ) (input : (Meaning.Space.Types.environment context).Carrier) :
    meaning (Syntax.Core.Code.foldM (.ret initial) (.ret step) ys) safe input =
      Meaning.Space.Monad.Laws.unit .prob (Meaning.Space.Types.space state)
        ((Meaning.FirstOrder.List.decode (meaning ys ysSafe input)).foldl
          (fun current y => meaning step stepSafe.ret_value (y, current, input))
          (meaning initial initialSafe.ret_value input)) := by
  refine Meaning.Space.Monad.Laws.embed_injective .prob _ ?_
  rw [Meaning.Fold.Rule.foldM_embed (.ret initial) (.ret step) ys safe initialSafe stepSafe ysSafe
      input,
    Meaning.Space.Laws.embed_unit]
  have rest : ∀ values point,
      Meaning.Fold.Rule.Fold.rest (.ret step) stepSafe input values point =
        SFinite.pure _
          (values.foldl (fun current y => meaning step stepSafe.ret_value (y, current, input))
            point) := by
    intro values
    induction values with
    | nil => intro point; rfl
    | cons y values held =>
        intro point
        rw [Meaning.Fold.Rule.Fold.rest_cons, Safe.Rules.ret_everywhere_of _ _ stepSafe.ret_value,
          Meaning.Space.Laws.embed_unit, SFinite.pure_bind, held]
        rfl
  rw [Safe.Rules.ret_everywhere_of _ _ initialSafe.ret_value, Meaning.Space.Laws.embed_unit,
    SFinite.pure_bind]
  exact rest _ _

theorem rowFirstOrder : FirstOrder RowTy :=
  .product (.real .all) (.product (.list (.real .all)) (.real .positive))

theorem stateFirstOrder : FirstOrder StateTy :=
  .sum (.product .nat (.real .all)) (.list rowFirstOrder)

theorem resultFirstOrder : FirstOrder ResultTy :=
  .sum .nat
    (.sum (.product .nat .nat)
      (.sum (.product .nat (.real .all)) (.sum .nat (.list rowFirstOrder))))

theorem meanFirstOrder : FirstOrder (.list (.real .all)) := .list (.real .all)

theorem covarianceFirstOrder : FirstOrder (.list (.list (.real .all))) := .list (.list (.real .all))

/-- The program's context: the covariance, then the mean. -/
theorem factorEnvironment : FirstOrderContext FactorCtx :=
  ⟨covarianceFirstOrder, meanFirstOrder, True.intro⟩

theorem stateEnvironment : FirstOrderContext (StateTy :: FactorCtx) :=
  ⟨stateFirstOrder, factorEnvironment⟩

theorem stepEnvironment : FirstOrderContext (.list (.real .all) :: StateTy :: FactorCtx) :=
  ⟨meanFirstOrder, stateEnvironment⟩

/-- Probability's answer at a mean and a covariance, as a point mass. -/
@[trust_claim] noncomputable def value (mean : List Carrier) (covariance : List (List Carrier)) :
    (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space ResultTy)).Carrier :=
  Meaning.Space.Monad.Laws.unit .prob _
    (Meaning.Space.Comparison.ofAtomic resultFirstOrder
      (encode (Analysis.Gaussian.factor mean covariance)))

theorem stepValue_pure : Pure stepValue := rfl

theorem answerValue_pure : Pure answerValue := rfl

theorem initial_pure : Pure (.inr .listNil : Val FactorCtx StateTy) := rfl

/-- One step of the fold, read through the carriers, is `churchStep`. -/
theorem toAtomic_step (input : (Meaning.Space.Types.environment FactorCtx).Carrier)
    (current : (Meaning.Space.Types.space StateTy).Carrier)
    (row : (Meaning.Space.Types.space (.list (.real .all))).Carrier)
    (safe : Safe stepValue Set.univ) :
    Meaning.Space.Comparison.toAtomic stateFirstOrder
        (meaning stepValue safe (row, current, input)) =
      churchStep (reals (Meaning.Space.Comparison.toAtomic meanFirstOrder input.2.1))
        (Meaning.Space.Comparison.toAtomic stateFirstOrder current)
        (reals (Meaning.Space.Comparison.toAtomic meanFirstOrder row)) := by
  rw [Safe.FirstOrder.toAtomic_meaning stepEnvironment stateFirstOrder stepValue stepValue_pure]
  unfold stepValue
  simp only [phrase_eval, Var.get, stepFn_reals]
  rfl

/-- The fold, read through the carriers, is the left fold of `churchStep`. -/
theorem toAtomic_foldl (input : (Meaning.Space.Types.environment FactorCtx).Carrier)
    (safe : Safe stepValue Set.univ) :
    ∀ (rows : List (Meaning.Space.Types.space (.list (.real .all))).Carrier)
      (current : (Meaning.Space.Types.space StateTy).Carrier),
      Meaning.Space.Comparison.toAtomic stateFirstOrder
          (rows.foldl (fun current row => meaning stepValue safe (row, current, input)) current) =
        (rows.map fun row => reals (Meaning.Space.Comparison.toAtomic meanFirstOrder row)).foldl
          (churchStep (reals (Meaning.Space.Comparison.toAtomic meanFirstOrder input.2.1)))
          (Meaning.Space.Comparison.toAtomic stateFirstOrder current)
  | [], _ => rfl
  | row :: rows, current => by
      rw [List.foldl_cons, toAtomic_foldl input safe rows, List.map_cons, List.foldl_cons,
        toAtomic_step]

theorem initial_safe : Safe (.inr .listNil : Val FactorCtx StateTy) Set.univ :=
  Safe.of_pure initial_pure _

theorem stepValue_safe : Safe stepValue Set.univ := Safe.of_pure stepValue_pure _

theorem answerValue_safe : Safe answerValue Set.univ := Safe.of_pure answerValue_pure _

theorem folded_safe :
    Safe
      (Syntax.Core.Code.foldM (.ret (.inr .listNil : Val FactorCtx StateTy)) (.ret stepValue)
        (.var .head))
      Set.univ :=
  Meaning.Fold.Rule.Fold.foldM_safe (Safe.ret initial_safe) (Safe.ret stepValue_safe) (Safe.var _)

/-- The factorization is safe: its finite fold and answer are pure. -/
@[trust_claim] theorem factor_safe : Safe factor Set.univ :=
  Safe.bind folded_safe (Safe.ret answerValue_safe)

/-- The program's meaning is the point mass at the exact factorization. -/
@[trust_claim] theorem factor_law (safe : Safe factor Set.univ)
    (input : (Meaning.Space.Types.environment FactorCtx).Carrier) :
    meaning factor safe input =
      value (reals (Meaning.Space.Comparison.toAtomic meanFirstOrder input.2.1))
        (rowsReals (Meaning.Space.Comparison.toAtomic covarianceFirstOrder input.1)) := by
  unfold factor at safe ⊢
  have folded := foldM_ret (.inr .listNil) stepValue (.var .head) folded_safe
    (Safe.ret initial_safe) (Safe.ret stepValue_safe) (Safe.var _) input
  rw [Safe.Meaning.bind_apply_everywhere _ _ safe folded_safe (Safe.ret answerValue_safe),
    Meaning.Space.Monad.Laws.sequence_apply, folded]
  refine (Meaning.Space.Monad.Laws.pure_bind .prob _ _).trans ?_
  simp only [QuasiBorel.Hom.comp_apply, Safe.Rules.ret_everywhere_of _ _ answerValue_safe]
  show Meaning.Space.Monad.Laws.unit .prob _ (meaning answerValue answerValue_safe _) = _
  refine congrArg (Meaning.Space.Monad.Laws.unit .prob _) ?_
  refine (Meaning.Space.Comparison.ofAtomic_toAtomic resultFirstOrder _).symm.trans
    (congrArg (Meaning.Space.Comparison.ofAtomic resultFirstOrder) ?_)
  refine (Safe.FirstOrder.toAtomic_meaning stateEnvironment resultFirstOrder answerValue
      answerValue_pure answerValue_safe _).trans
    ?_
  unfold answerValue
  simp only [phrase_eval, Var.get, assembleFn_reals]
  show assemble (reals (Meaning.Space.Comparison.toAtomic meanFirstOrder input.2.1))
      (rowsReals (Meaning.Space.Comparison.toAtomic covarianceFirstOrder input.1))
      (Meaning.Space.Comparison.toAtomic stateFirstOrder (List.foldl _ _ _)) = _
  have initial : Meaning.Space.Comparison.toAtomic stateFirstOrder
        (meaning (.inr .listNil : Val FactorCtx StateTy) initial_safe input) =
      .inr (denoteEncode base RowTy []) :=
    (Safe.FirstOrder.toAtomic_meaning factorEnvironment stateFirstOrder _ initial_pure _
        input).trans
      (by simp only [phrase_eval, Surface.Derived.ListLaw.eval_nilValue])
  have rows :
      (Meaning.FirstOrder.List.decode (meaning
              (.var .head : Val FactorCtx (.list (.list (.real .all)))) (Safe.var _) input)).map
            (fun row => reals (Meaning.Space.Comparison.toAtomic meanFirstOrder row)) =
          rowsReals (Meaning.Space.Comparison.toAtomic covarianceFirstOrder input.1) := by
    rw [Safe.Values.var_apply]
    unfold rowsReals
    rw [show covarianceFirstOrder = .list meanFirstOrder from rfl,
      FirstOrderInterpretation.toAtomic_list_decode, List.map_map]
    rfl
  refine (congrArg (assemble _ _) ((toAtomic_foldl input _ _ _).trans ?_)).trans
    (assemble_factor _ _)
  rw [← initial, ← rows]

/-- A first-order interpretation of the program has, at every raw mean and
covariance, the point mass at Probability's answer as its kernel. -/
@[trust_claim] theorem factor_kernel_raw
    (meaning : FirstOrderInterpretation factorEnvironment resultFirstOrder factor)
    (input : Env base FactorCtx) :
    meaning.kernel input =
      Measure.dirac resultFirstOrder.space
        (encode (Analysis.Gaussian.factor (reals input.2.1) (rowsReals input.1))) := by
  rw [FirstOrderInterpretation.kernel_apply, Meaning.FirstOrder.Values.lawMeasure_eq, factor_law,
    value, Meaning.Space.Laws.embed_unit, SFinite.pure_val, Measure.map_dirac,
    Meaning.Space.Comparison.toAtomic_ofAtomic]
  have covarianceRead : (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom factorEnvironment
        input).1 = Meaning.Space.Comparison.ofAtomic covarianceFirstOrder input.1 :=
    Meaning.FirstOrder.Values.lookup_ofAtomicEnvironment factorEnvironment .head input
  have meanRead : (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom factorEnvironment input).2.1 =
      Meaning.Space.Comparison.ofAtomic meanFirstOrder input.2.1 :=
    Meaning.FirstOrder.Values.lookup_ofAtomicEnvironment factorEnvironment (.tail .head) input
  rw [covarianceRead, meanRead, Meaning.Space.Comparison.toAtomic_ofAtomic,
    Meaning.Space.Comparison.toAtomic_ofAtomic]

/-! ### The answer as a value

`factorValue` computes the same answer as one pure value, the fold written as a
right fold of continuations. Its evaluation is measurable, as every pure
value's is, so Probability's answer is a measurable function of the raw mean and
covariance, and the program's kernel is a deterministic kernel. -/

/-- The answer as one pure value. Context: the covariance, then the mean. -/
ch def factorValue (mean : List ℝ) (covariance : List (List ℝ)) ⊢ ResultTy :=
  assembleFn mean covariance
    ((foldr (fun row rest state => rest (stepFn mean state row))
      (fun state => state) covariance : StateTy → StateTy) (inr []))

theorem factorValue_pure : Pure factorValue := rfl

theorem factorValue_eval (input : Env base FactorCtx) :
    factorValue.eval base factorValue_pure input =
      encode (Analysis.Gaussian.factor (reals input.2.1) (rowsReals input.1)) := by
  obtain ⟨covariance, mean, ⟨⟩⟩ := input
  unfold factorValue
  have parts :=
    (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left (Pure.right factorValue_pure))
  simp only [phrase_eval]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, assembleFn_reals, stepFn_reals,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (congrArg (assemble _ _) ((foldr_continue _ (fun state => state) _ _).trans ?_)).trans
    (assemble_factor _ _)
  unfold rowsReals
  rw [List.foldl_map]

/-- Probability's answer is measurable in the raw mean and covariance. -/
theorem answer_measurable :
    MeasurableMap factorEnvironment.space resultFirstOrder.space (fun input : Env base FactorCtx =>
      encode (Analysis.Gaussian.factor (reals input.2.1) (rowsReals input.1))) := by
  have equal : factorValue.eval base factorValue_pure =
      fun input : Env base FactorCtx =>
        encode (Analysis.Gaussian.factor (reals input.2.1) (rowsReals input.1)) :=
    funext factorValue_eval
  rw [← equal]
  exact fun {_} =>
    Evidence.valueMeasurable factorEnvironment resultFirstOrder factorValue factorValue_pure

/-- The program's law as a kernel of the raw mean and covariance: the point
mass at Probability's answer. -/
@[trust_claim] noncomputable def kernel : Kernel factorEnvironment.space resultFirstOrder.space :=
  Kernel.deterministic _ answer_measurable

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- The substitution of a call `factor mean covariance`. -/
def callSubstitution (mean : Val context (.list (.real .all)))
    (covariance : Val context (.list (.list (.real .all)))) :
    RePPL.Ch.Syntax.Binding.Substitution FactorCtx context
  | _, .head => covariance
  | _, .tail .head => mean

/-- A call of the program at a mean and a covariance. -/
abbrev call (mean : Val context (.list (.real .all)))
    (covariance : Val context (.list (.list (.real .all)))) : Code context .prob ResultTy :=
  ch% factor mean covariance

theorem call_subst (mean : Val context (.list (.real .all)))
    (covariance : Val context (.list (.list (.real .all)))) :
    call mean covariance = factor.subst (callSubstitution mean covariance) := by
  unfold call
  apply congrArg (fun substitution : RePPL.Ch.Syntax.Binding.Substitution FactorCtx context =>
    factor.subst substitution)
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      cases boundVar with
      | head => rfl
      | tail boundVar => cases boundVar

theorem callSubstitution_pure {mean : Val context (.list (.real .all))}
    {covariance : Val context (.list (.list (.real .all)))} (meanPure : Pure mean)
    (covariancePure : Pure covariance) :
    ∀ {ty : Ty} (boundVar : Var FactorCtx ty), Pure (callSubstitution mean covariance boundVar)
  | _, .head => covariancePure
  | _, .tail .head => meanPure

/-- A call's first-order kernel is the point mass at Probability's answer for the
call's mean and covariance. -/
@[trust_claim] theorem factor_kernel {environment : FirstOrderContext context}
    {mean : Val context (.list (.real .all))}
    {covariance : Val context (.list (.list (.real .all)))} (meanPure : Pure mean)
    (covariancePure : Pure covariance)
    (meaning : FirstOrderInterpretation environment resultFirstOrder (call mean covariance))
    (input : Env base context) :
    meaning.kernel input =
      Measure.dirac resultFirstOrder.space
        (encode (Analysis.Gaussian.factor (reals (mean.eval base meanPure input))
          (rowsReals (covariance.eval base covariancePure input)))) := by
  have same := call_subst mean covariance
  let named : FirstOrderInterpretation environment resultFirstOrder
      (factor.subst (callSubstitution mean covariance)) :=
    ⟨Eq.mp (congrArg (fun program => Safe program Set.univ) same) meaning.safe⟩
  rw [FirstOrderInterpretation.kernel_congr meaning named same]
  let source : FirstOrderInterpretation factorEnvironment resultFirstOrder factor := ⟨factor_safe⟩
  rw [FirstOrderInterpretation.kernel_subst_apply named source
      (callSubstitution_pure meanPure covariancePure)
      (fun boundVar => Safe.of_pure (callSubstitution_pure meanPure covariancePure boundVar) _),
    factor_kernel_raw]
  rfl

/-- Reading a call's arguments is measurable. -/
theorem callArguments_measurable {environment : FirstOrderContext context}
    {mean : Val context (.list (.real .all))}
    {covariance : Val context (.list (.list (.real .all)))}
    (meanEvidence : ValueEvidence environment meanFirstOrder mean)
    (covarianceEvidence : ValueEvidence environment covarianceFirstOrder covariance) :
    MeasurableMap environment.space factorEnvironment.space (fun input =>
      (covariance.eval base covarianceEvidence.pure input,
        (mean.eval base meanEvidence.pure input, ()))) :=
  Space.pair_measurable covarianceEvidence.measurable
    (Space.pair_measurable meanEvidence.measurable (MeasurableMap.constant _ _ ()))

/-- The kernel of a call at every first-order reading, precomposed with
its mean and covariance arguments. -/
@[trust_claim] theorem factor_call_law {environment : FirstOrderContext context}
    {mean : Val context (.list (.real .all))}
    {covariance : Val context (.list (.list (.real .all)))}
    (meanEvidence : ValueEvidence environment meanFirstOrder mean)
    (covarianceEvidence : ValueEvidence environment covarianceFirstOrder covariance)
    (interpretation : FirstOrderInterpretation environment resultFirstOrder
      (call mean covariance)) :
    interpretation.kernel =
      kernel.precomp _ (callArguments_measurable meanEvidence covarianceEvidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.kernel input = _
  rw [factor_kernel meanEvidence.pure covarianceEvidence.pure]
  rfl

end Call

end Law

end RePPL.Distributions.GaussianVector.Factor
