import RePPL.Ch.HigherOrder.Fold
import RePPL.Ch.HigherOrder.Reads
import RePPL.Ch.Semantics.Build
import RePPL.Ag.Continuous.Registry
import Problib.Analysis.Gaussian.Network.Factor
import RePPL.Functions.List
import Trust.Claim

/-! # The factorization of a runtime covariance, as a Church program

`factor` reads a mean `m : List ℝ` and a covariance `Σ : List (List ℝ)` from
its context and returns the typed result of Problib's exact factorization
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
Problib's at every input. Nothing adds jitter, clamps a pivot or symmetrizes.

λCh reads a list only by folding it, so every index the program needs is the
length of a list it already holds: `entryAlongFn pre vs` is `vs`'s entry at
`pre.length`. Equality of reals is `¬(a < b) ∧ ¬(b < a)`.

Each helper is a closed function whose evaluation is a Lean list function
(`*_eval`). The law (`factor_law`) is the point mass at Problib's answer, read
from the fold's law (`interpret_foldM_ret`) and the helpers' evaluations.

A call `call mean covariance` substitutes its arguments. Its first-order kernel
is the point mass at Problib's answer for the arguments' values
(`factor_kernel`). `factorValue` is the same computation as one value, a right
fold of continuations, whose evaluation is the answer (`factorValue_eval`), so
the answer is measurable and `kernel` is its deterministic kernel.
`factor_call_law` is the registry's form of `factor_kernel`. No rule of
`Semantics.Interpretation` reads `foldM`, so `derive` builds no interpretation
for the adapter to read yet, and clients ask for `Interpretable` and
`FirstOrderInterpretation`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector.Factor

open RePPL.Ch RePPL.Ch.Semantics RePPL.Functions
open Problib Problib.Real
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add mul sub div neg lt zero)
open Problib.Analysis.Gaussian (Row Network FieldResult entry dot combine solveReversed
  regressRow raggedFrom shapeFailure asymmetricColumn asymmetricRow asymmetry matrixEntry
  factorStep factorRows)

/-! ### Types -/

/-- A regression row: its intercept, its coefficients and its positive
innovation variance. -/
abbrev RowTy : Ty := .product .real (.product (.list .real) .positive)

/-- The fold's state: the first nonpositive pivot with its row, or the
accepted rows, newest first. -/
abbrev StateTy : Ty := .sum (.product .nat .real) (.list RowTy)

/-- The typed result: `shape`, `asymmetric`, `pivot`, `numerical` and
`network`, in that order. -/
abbrev ResultTy : Ty :=
  .sum .nat (.sum (.product .nat .nat) (.sum (.product .nat .real) (.sum .nat (.list RowTy))))

/-- A row as Problib reads it. -/
def toRow (row : RowTy.denote base) : Row := ⟨row.1, row.2.1, row.2.2.val⟩

/-- An option as a sum, with `none` on the left. -/
def optionSum {α : Type} : Option α → Unit ⊕ α
  | none => .inl ()
  | some value => .inr value

/-- Problib's answer as a value of `ResultTy`. -/
noncomputable def encode : FieldResult → ResultTy.denote base
  | .shape row => .inl row
  | .asymmetric row column => .inr (.inl (row, column))
  | .pivot row value => .inr (.inr (.inl (row, value)))
  | .numerical row => .inr (.inr (.inr (.inl row)))
  | .network network => .inr (.inr (.inr (.inr
      (network.rows.attach.map fun row =>
        (row.1.intercept, row.1.coefficients, ⟨row.1.variance, network.positive row.1 row.2⟩)))))

/-! ### Helpers

Each helper is a closed function value, so it can be used at any context. The
list helpers it builds on are in `RePPL.Functions.List`. -/

section Helpers

variable {c : Ctx}

/-- One row of the solve, last row first. The state is the rows below this one
and their solution. The new unknown is the value's residual on the row,
divided by the row's variance, and the earlier unknowns lose that multiple of
the row's coefficients. Context: values, then the solve's rows. -/
def solveStep : Val (.list .real :: c)
    (.arrow RowTy (.arrow (.product (.list RowTy) (.list .real))
      (.product (.list RowTy) (.list .real)))) :=
  .lam (.lam (.app (.lam
    (.pair (.listCons (.var (.tail (.tail .head))) (.projectFirst (.var (.tail .head))))
      (.app (.app snocFn (.app (.app (.app combineFn (.realNeg (.var .head)))
          (.projectSecond (.var (.tail .head)))) (.projectFirst (.projectSecond (.var (.tail (.tail .head)))))))
        (.var .head))))
    (.realDivPositive
      (.realSub (.app (.app entryAlongFn (.projectFirst (.var .head))) (.var (.tail (.tail .head))))
        (.app (.app dotFn (.projectFirst (.projectSecond (.var (.tail .head))))) (.var (.tail (.tail .head)))))
      (.projectSecond (.projectSecond (.var (.tail .head)))))))

/-- `solveFn rows values` solves through `rows`, listed newest first. -/
def solveFn : Val c (.arrow (.list RowTy) (.arrow (.list .real) (.list .real))) :=
  .lam (.lam (.projectSecond (.listFold solveStep (.pair .listNil .listNil) (.var (.tail .head)))))

/-- One step of the fold: regress the row on the accepted rows and accept it
only on the positive branch of its pivot. A failure stays. -/
def stepFn : Val c (.arrow (.list .real) (.arrow StateTy (.arrow (.list .real) StateTy))) :=
  .lam (.lam (.lam (.valueSumCases (.var (.tail .head)) (.inl (.var .head))
    -- context: rows, row, state, mean
    (.app (.lam
      -- context: coefficients, rows, row, state, mean
      (.app (.lam
        -- context: pivot, coefficients, rows, row, state, mean
        (.valueSumCases (.toPositive (.var .head))
          (.inl (.pair (.app lengthFn (.var (.tail (.tail (.tail .head))))) (.var (.tail .head))))
          (.inr (.listCons
            (.pair (.realSub
                (.app (.app entryAlongFn (.var (.tail (.tail (.tail .head)))))
                  (.var (.tail (.tail (.tail (.tail (.tail (.tail .head))))))))
                (.app (.app dotFn (.var (.tail (.tail .head))))
                  (.var (.tail (.tail (.tail (.tail (.tail (.tail .head)))))))))
              (.pair (.var (.tail (.tail .head))) (.var .head)))
            (.var (.tail (.tail (.tail .head))))))))
        (.realSub (.app (.app entryAlongFn (.var (.tail .head))) (.var (.tail (.tail .head))))
          (.app (.app dotFn (.var .head)) (.var (.tail (.tail .head)))))))
      (.app (.app solveFn (.var .head)) (.var (.tail .head)))))))

/-- The first ragged row: the rows already passed are listed so their count is
the position. Context-free: count, rows, passed. -/
def raggedFn : Val c (.arrow .nat (.arrow (.list (.list .real))
    (.arrow (.list (.list .real)) (.sum .unit .nat)))) :=
  .lam (.lam (.listFold
    (.lam (.lam (.lam (.ite
      (.natEq (.app lengthFn (.var (.tail (.tail .head)))) (.var (.tail (.tail (.tail (.tail .head))))))
      (.app (.var (.tail .head)) (.listCons (.var (.tail (.tail .head))) (.var .head)))
      (.inr (.app lengthFn (.var .head)))))))
    (.lam (.inl .unit)) (.var .head)))

/-- The shape pass: the first ragged row, else `n` when the mean's length is
wrong. -/
def shapeFn : Val c (.arrow (.list .real) (.arrow (.list (.list .real)) (.sum .unit .nat))) :=
  .lam (.lam (.valueSumCases
    (.app (.app (.app raggedFn (.app lengthFn (.var .head))) (.var .head)) .listNil)
    (.ite (.natEq (.app lengthFn (.var (.tail (.tail .head)))) (.app lengthFn (.var (.tail .head))))
      (.inl .unit) (.inr (.app lengthFn (.var (.tail .head)))))
    (.inr (.var .head))))

/-- The inner state of the column search: the rest of row `i`, the rows `j`
already compared, newest first, and the first disagreement. -/
abbrev ColumnTy : Ty := .product (.list .real) (.product (.list (.list .real)) (.sum .unit .nat))

/-- One column of row `i`'s search, at row `j`. Context: row `i`, then the rows
before it, newest first. -/
def columnStep : Val (.list (.list .real) :: .list .real :: c)
    (.arrow (.list .real) (.arrow ColumnTy ColumnTy)) :=
  .lam (.lam (.pair (tailOf (.projectFirst (.var .head)))
    (.pair (.listCons (.var (.tail .head)) (.projectFirst (.projectSecond (.var .head))))
      (.valueSumCases (.projectSecond (.projectSecond (.var .head)))
        (.ite (realEq (headOf (.projectFirst (.var (.tail .head))))
            (.app (.app entryAlongFn (.var (.tail (.tail (.tail .head))))) (.var (.tail (.tail .head)))))
          (.inl .unit) (.inr (.app lengthFn (.projectFirst (.projectSecond (.var (.tail .head)))))))
        (.inr (.var .head))))))

/-- The first column `j < i` where row `i` disagrees with column `i`, given row
`i` and the rows before it, newest first. -/
def columnFn : Val c (.arrow (.list .real) (.arrow (.list (.list .real)) (.sum .unit .nat))) :=
  .lam (.lam (.projectSecond (.projectSecond (.listFold columnStep
    (.pair (.var (.tail .head)) (.pair .listNil (.inl .unit))) (.var .head)))))

/-- The outer state of the symmetry pass: the rows passed, newest first, and the
first asymmetric pair. -/
abbrev SymmetryTy : Ty := .product (.list (.list .real)) (.sum .unit (.product .nat .nat))

/-- The symmetry pass: the first pair `(i, j)` with `j < i` and `Σᵢⱼ ≠ Σⱼᵢ`, in
row order. -/
def asymmetryFn : Val c (.arrow (.list (.list .real)) (.sum .unit (.product .nat .nat))) :=
  .lam (.app (.listFold
    (.lam (.lam (.lam (.app (.var (.tail .head))
      -- context: state, rest, row
      (.pair (.listCons (.var (.tail (.tail .head))) (.projectFirst (.var .head)))
        (.valueSumCases (.projectSecond (.var .head))
          (.valueSumCases (.app (.app columnFn (.var (.tail (.tail (.tail .head)))))
              (.projectFirst (.var (.tail .head))))
            (.inl .unit)
            (.inr (.pair (.app lengthFn (.projectFirst (.var (.tail (.tail .head))))) (.var .head))))
          (.inr (.var .head))))))))
    (.lam (.projectSecond (.var .head))) (.var .head)) (.pair .listNil (.inl .unit)))

/-- The answer from the fold's state, once both passes are clean. -/
def finishFn : Val c (.arrow StateTy ResultTy) :=
  .lam (.valueSumCases (.var .head) (.inr (.inr (.inl (.var .head))))
    (.inr (.inr (.inr (.inr (.app reverseFn (.var .head)))))))

/-- The answer: the shape pass, then the symmetry pass, then the fold's state. -/
def assembleFn : Val c (.arrow (.list .real) (.arrow (.list (.list .real)) (.arrow StateTy ResultTy))) :=
  .lam (.lam (.lam (.valueSumCases
    (.app (.app shapeFn (.var (.tail (.tail .head)))) (.var (.tail .head)))
    (.valueSumCases (.app asymmetryFn (.var (.tail (.tail .head))))
      (.app finishFn (.var (.tail (.tail .head))))
      (.inr (.inl (.var .head))))
    (.inl (.var .head)))))

end Helpers

/-! ### The program -/

/-- The context of `factor`: the covariance, then the mean. -/
abbrev FactorCtx : Ctx := [.list (.list .real), .list .real]

/-- One step of the fold over the covariance's rows. Context: the row, the
state, the covariance, the mean. -/
def stepValue : Val (.list .real :: StateTy :: FactorCtx) StateTy :=
  .app (.app (.app stepFn (.var (.tail (.tail (.tail .head))))) (.var (.tail .head))) (.var .head)

/-- The answer after the fold. Context: the fold's state, the covariance, the
mean. -/
def answerValue : Val (StateTy :: FactorCtx) ResultTy :=
  .app (.app (.app assembleFn (.var (.tail (.tail .head)))) (.var (.tail .head))) (.var .head)

/-- Factor the mean and covariance in context: fold the rows, then answer. -/
def factor : Code FactorCtx .prob ResultTy :=
  .bind (HigherOrder.foldM (.ret (.inr .listNil)) (.ret stepValue) (.var .head)) (.ret answerValue)

section Evaluation
variable {c : Ctx} (env : Env base c)

theorem solveFn_eval (pure : Pure (solveFn (c := c))) (rows : List (RowTy.denote base))
    (values : List Carrier) :
    (solveFn (c := c)).eval base pure env rows values = solveReversed (rows.map toRow) values := by
  revert pure
  unfold solveFn solveStep
  intro pure
  simp only [Phrase.eval, Var.get, snocFn_eval, combineFn_eval, entryAlongFn_eval, dotFn_eval]
  refine congrArg Prod.snd (?_ : List.foldr _ ([], []) rows = (rows, solveReversed (rows.map toRow) values))
  induction rows with
  | nil => rfl
  | cons row rows held =>
      rw [List.foldr_cons, held]
      simp only [List.map_cons, solveReversed, List.length_map]
      rfl

/-- One step of the fold, as a Lean function. -/
noncomputable def churchStep (mean : List Carrier) :
    StateTy.denote base → List Carrier → StateTy.denote base
  | .inl failure, _ => .inl failure
  | .inr rows, row =>
      match base.toPositive (sub (entry row rows.length)
          (dot (solveReversed (rows.map toRow) row) row)) with
      | .inl _ => .inl (rows.length, sub (entry row rows.length)
          (dot (solveReversed (rows.map toRow) row) row))
      | .inr variance => .inr ((sub (entry mean rows.length)
          (dot (solveReversed (rows.map toRow) row) mean),
          solveReversed (rows.map toRow) row, variance) :: rows)

theorem stepFn_eval (pure : Pure (stepFn (c := c))) (mean : List Carrier)
    (state : StateTy.denote base) (row : List Carrier) :
    (stepFn (c := c)).eval base pure env mean state row = churchStep mean state row := by
  revert pure
  unfold stepFn
  intro pure
  simp only [Phrase.eval, Var.get, solveFn_eval, entryAlongFn_eval, dotFn_eval, lengthFn_eval,
    UnaryOp.eval, BinaryOp.eval, base_realSub]
  cases state with
  | inl failure => rfl
  | inr rows =>
      simp only [churchStep]
      generalize base.toPositive (sub (entry row rows.length)
        (dot (solveReversed (rows.map toRow) row) row)) = guard
      cases guard <;> rfl

/-! #### The shape pass -/

theorem raggedFn_eval (pure : Pure (raggedFn (c := c))) (count : Nat) :
    ∀ (rows passed : List (List Carrier)),
      (raggedFn (c := c)).eval base pure env count rows passed =
        optionSum (raggedFrom count passed.length rows) := by
  revert pure
  unfold raggedFn
  intro pure
  simp only [Phrase.eval, Var.get, lengthFn_eval]
  intro rows
  induction rows with
  | nil => intro _; rfl
  | cons row rows held =>
      intro passed
      by_cases equal : row.length = count
      · simp only [List.foldr_cons, raggedFrom, natBeq_of_eq equal, ite_eq_left equal]
        exact held (row :: passed)
      · simp only [List.foldr_cons, raggedFrom, natBeq_of_ne equal, ite_eq_right equal]
        rfl

theorem shapeFn_eval (pure : Pure (shapeFn (c := c))) (mean : List Carrier)
    (covariance : List (List Carrier)) :
    (shapeFn (c := c)).eval base pure env mean covariance = optionSum (shapeFailure mean covariance) := by
  revert pure
  unfold shapeFn
  intro pure
  simp only [Phrase.eval, Var.get, lengthFn_eval, raggedFn_eval]
  unfold shapeFailure
  cases raggedFrom covariance.length 0 covariance with
  | some row => rfl
  | none =>
      by_cases equal : mean.length = covariance.length
      · simp only [optionSum, natBeq_of_eq equal, ite_eq_left equal]
      · simp only [optionSum, natBeq_of_ne equal, ite_eq_right equal]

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
      rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.foldr_cons,
        foldr_reverse_take step rows fallback state bounded advance j (by omega)]
      have moved := advance j (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] at moved

theorem columnFn_eval (pure : Pure (columnFn (c := c))) (covariance : List (List Carrier))
    {row : Nat} (below : row < covariance.length) :
    (columnFn (c := c)).eval base pure env (covariance.getD row []) (covariance.take row).reverse =
      optionSum (asymmetricColumn covariance row row) := by
  revert pure
  unfold columnFn columnStep
  intro pure
  simp only [Phrase.eval, Var.get, realEq_eval, headOf_eval, tailOf_eval, entryAlongFn_eval,
    lengthFn_eval]
  refine congrArg (fun state => state.2.2) (foldr_reverse_take _ covariance [] (fun j =>
    ((covariance.getD row []).drop j, (covariance.take j).reverse,
      optionSum (asymmetricColumn covariance row j))) (Nat.le_of_lt below) ?_ row (Nat.le_refl _))
  intro column before
  have inside : column < covariance.length := by omega
  have taken : (covariance.take (column + 1)).reverse =
      covariance.getD column [] :: (covariance.take column).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem inside, Option.getD_some]
  have counted : (covariance.take row).reverse.length = row := by
    rw [List.length_reverse, List.length_take]
    omega
  dsimp only
  rw [counted, taken, List.tail_drop]
  cases searched : asymmetricColumn covariance row column with
  | some found =>
      simp only [optionSum, asymmetricColumn, searched]
  | none =>
      by_cases equal : matrixEntry covariance row column = matrixEntry covariance column row
      · have same : realEqual ((covariance.getD row []).drop column |>.headD zero)
            (entry (covariance.getD column []) row) = true :=
          (realEqual_iff _ _).mpr ((entry_eq_headD _ _).symm.trans equal)
        simp only [optionSum, asymmetricColumn, searched, same, ite_eq_left equal]
      · have different : realEqual ((covariance.getD row []).drop column |>.headD zero)
            (entry (covariance.getD column []) row) = false := by
          cases same : realEqual _ _
          · rfl
          · exact absurd ((entry_eq_headD _ _).trans ((realEqual_iff _ _).mp same)) equal
        simp only [optionSum, asymmetricColumn, searched, different, ite_eq_right equal,
          List.length_reverse, List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]

theorem columnFn_pure : Pure (columnFn (c := [])) := rfl

/-- The column search reads nothing from its context. -/
theorem columnFn_closed (pure : Pure (columnFn (c := c))) :
    (columnFn (c := c)).eval base pure env = (columnFn (c := [])).eval base columnFn_pure () := by
  revert pure
  unfold columnFn columnStep
  intro pure
  simp only [Phrase.eval, Var.get, realEq_eval, headOf_eval, tailOf_eval, entryAlongFn_eval,
    lengthFn_eval]

/-- A left fold over the prefix of length `j` reaches the `j`-th state of a
sequence that each row advances. -/
theorem foldl_take {β γ : Type} (step : γ → β → γ) (rows : List β) (fallback : β)
    (state : Nat → γ) (advance : ∀ j, j < rows.length → step (state j) (rows.getD j fallback) = state (j + 1)) :
    ∀ j, j ≤ rows.length → (rows.take j).foldl step (state 0) = state j
  | 0, _ => rfl
  | j + 1, below => by
      have inside : j < rows.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some, List.foldl_append,
        foldl_take step rows fallback state advance j (by omega), List.foldl_cons, List.foldl_nil]
      have moved := advance j inside
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] at moved

theorem take_add_one_reverse {β : Type} (rows : List β) (fallback : β) {j : Nat} (inside : j < rows.length) :
    (rows.take (j + 1)).reverse = rows.getD j fallback :: (rows.take j).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem inside, Option.getD_some]

theorem asymmetryFn_eval (pure : Pure (asymmetryFn (c := c))) (covariance : List (List Carrier)) :
    (asymmetryFn (c := c)).eval base pure env covariance = optionSum (asymmetry covariance) := by
  revert pure
  unfold asymmetryFn
  intro pure
  simp only [Phrase.eval, Var.get, lengthFn_eval, columnFn_closed]
  refine (foldr_continue _ _ covariance _).trans ?_
  refine (congrArg Prod.snd (?_ : List.foldl _ (([] : List (List Carrier)), (Sum.inl () : Unit ⊕ (Nat × Nat)))
    covariance = ((covariance.take covariance.length).reverse,
      optionSum (asymmetricRow covariance covariance.length)))).trans rfl
  refine Eq.trans (congrArg (List.foldl _ _) (List.take_length (l := covariance)).symm) ?_
  refine foldl_take _ covariance [] (fun j => ((covariance.take j).reverse,
    optionSum (asymmetricRow covariance j))) ?_ covariance.length (Nat.le_refl _)
  intro row inside
  dsimp only
  rw [take_add_one_reverse covariance [] inside, columnFn_eval (c := []) () _ covariance inside,
    List.length_reverse, List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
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
  | .inr rows => .inr (.inr (.inr (.inr rows.reverse)))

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
  simp only [Phrase.eval, Var.get, reverseFn_eval]
  cases state <;> rfl

theorem assembleFn_eval (pure : Pure (assembleFn (c := c))) (mean : List Carrier)
    (covariance : List (List Carrier)) (state : StateTy.denote base) :
    (assembleFn (c := c)).eval base pure env mean covariance state = assemble mean covariance state := by
  revert pure
  unfold assembleFn
  intro pure
  simp only [Phrase.eval, Var.get, shapeFn_eval, asymmetryFn_eval, finishFn_eval]
  unfold assemble
  cases shapeFailure mean covariance with
  | some row => rfl
  | none =>
      cases asymmetry covariance with
      | some pair => rfl
      | none => rfl

end Evaluation

/-! ### Agreement with Problib's factorization -/

/-- A fold state of the program and one of Problib's fold agree: the same
failure, or the same rows, the program's listed newest first. -/
def Agrees : StateTy.denote base → Except (Nat × Carrier) (List Row) → Prop
  | .inl failure, .error failure' => failure = failure'
  | .inr rows, .ok rows' => rows.reverse.map toRow = rows'
  | _, _ => False

theorem churchStep_agrees (mean : List Carrier) (row : List Carrier) :
    ∀ {state : StateTy.denote base} {state' : Except (Nat × Carrier) (List Row)},
      Agrees state state' → Agrees (churchStep mean state row) (factorStep mean state' row)
  | .inl _, .error _, same => same
  | .inr rows, .ok rows', same => by
      have reversed : rows'.reverse = rows.map toRow := by
        rw [← same, List.map_reverse, List.reverse_reverse]
      have counted : rows'.length = rows.length := by
        rw [← same, List.length_map, List.length_reverse]
      have regressed : regressRow mean rows' row =
          ⟨sub (entry mean rows.length) (dot (solveReversed (rows.map toRow) row) mean),
            solveReversed (rows.map toRow) row,
            sub (entry row rows.length) (dot (solveReversed (rows.map toRow) row) row)⟩ := by
        unfold regressRow Analysis.Gaussian.solve
        rw [reversed, counted]
      by_cases positive : lt zero (sub (entry row rows.length)
          (dot (solveReversed (rows.map toRow) row) row))
      · have kept := Analysis.Gaussian.factorStep_positive (mean := mean) (rows := rows') (row := row)
          (by rw [regressed]; exact positive)
        rw [kept, regressed]
        show Agrees (match base.toPositive _ with
          | .inl _ => _
          | .inr variance => _) _
        rw [show base.toPositive _ = _ from Semantics.toPositive_of_positive positive]
        show List.map toRow (List.reverse (_ :: rows)) = _
        rw [List.reverse_cons, List.map_append, same]
        rfl
      · have stopped := Analysis.Gaussian.factorStep_nonpositive (mean := mean) (rows := rows')
          (row := row) (by rw [regressed]; exact positive)
        rw [stopped, regressed]
        show Agrees (match base.toPositive _ with
          | .inl _ => _
          | .inr variance => _) _
        rw [show base.toPositive _ = _ from Semantics.toPositive_of_not_positive positive]
        show (rows.length, _) = (rows'.length, _)
        rw [counted]
  | .inl _, .ok _, wrong => wrong.elim
  | .inr _, .error _, wrong => wrong.elim

theorem fold_agrees (mean : List Carrier) :
    ∀ (covariance : List (List Carrier)) {state : StateTy.denote base}
      {state' : Except (Nat × Carrier) (List Row)}, Agrees state state' →
      Agrees (covariance.foldl (churchStep mean) state) (covariance.foldl (factorStep mean) state')
  | [], _, _, same => same
  | row :: covariance, _, _, same => fold_agrees mean covariance (churchStep_agrees mean row same)

theorem toRow_injective : Function.Injective toRow := by
  intro left right same
  obtain ⟨intercept, coefficients, variance⟩ := left
  obtain ⟨intercept', coefficients', variance'⟩ := right
  simp only [toRow, Row.mk.injEq] at same
  obtain ⟨first, second, third⟩ := same
  subst first second
  rw [Subtype.ext third]

theorem rows_encoded {rows : List (RowTy.denote base)} {network : Network}
    (same : rows.map toRow = network.rows) :
    rows = network.rows.attach.map fun row =>
      (row.1.intercept, row.1.coefficients, ⟨row.1.variance, network.positive row.1 row.2⟩) := by
  refine (List.map_inj_right toRow_injective).mp ?_
  rw [same, List.map_map]
  exact (List.attach_map_subtype_val network.rows).symm

/-- The program's answer, as a Lean function, is Problib's factorization. -/
theorem assemble_factor (mean : List Carrier) (covariance : List (List Carrier)) :
    assemble mean covariance (covariance.foldl (churchStep mean) (.inr [])) =
      encode (Analysis.Gaussian.factor mean covariance) := by
  have agrees : Agrees (covariance.foldl (churchStep mean) (.inr [])) (factorRows mean covariance) :=
    fold_agrees mean covariance (state := .inr []) (state' := .ok []) rfl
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
            cases covariance.foldl (churchStep mean) (.inr []) with
            | inl failure => intro same; rw [same]; rfl
            | inr rows => intro wrong; exact wrong.elim
          · rename_i rows folded
            rw [folded] at agrees
            revert agrees
            cases covariance.foldl (churchStep mean) (.inr []) with
            | inl failure => intro wrong; exact wrong.elim
            | inr accepted =>
                intro same
                have regressed := Analysis.Gaussian.factorRows_of_positive
                  (mean := mean) (Analysis.Gaussian.factorRows_ok folded)
                rw [folded, Except.ok.injEq] at regressed
                subst regressed
                show Sum.inr (Sum.inr (Sum.inr (Sum.inr accepted.reverse))) = _
                rw [rows_encoded (network := Analysis.Gaussian.ofMoments mean covariance
                  (Analysis.Gaussian.factorRows_ok folded)) same]
                rfl

/-! ### The law -/

section Law

open RePPL.Ch.HigherOrder (interpret Interpretable FirstOrderInterpretation)
open Problib.QuasiBorel Problib.Measure

/-- A fold of returns is the point mass at the left fold of the steps' values. -/
@[trust_claim] theorem interpret_foldM_ret {context : Ctx} {element state : Ty}
    (initial : Val context state) (step : Val (element :: state :: context) state)
    (ys : Val context (.list element))
    (interpretable : Interpretable (HigherOrder.foldM (.ret initial) (.ret step) ys))
    (initialI : Interpretable (Code.ret initial)) (stepI : Interpretable (Code.ret step))
    (ysI : Interpretable ys) (input : (HigherOrder.environment context).Carrier) :
    interpret (HigherOrder.foldM (.ret initial) (.ret step) ys) interpretable input =
      HigherOrder.Laws.unit .prob (HigherOrder.space state)
        ((interpret ys ysI input).foldl (fun current y => interpret step stepI (y, current, input))
          (interpret initial initialI input)) := by
  refine HigherOrder.Laws.embed_injective .prob _ ?_
  rw [HigherOrder.interpret_foldM (.ret initial) (.ret step) ys initialI stepI ysI interpretable input,
    HigherOrder.Laws.embed_unit]
  have rest : ∀ values point, HigherOrder.Fold.rest (.ret step) stepI input values point =
      SFinite.pure _ (values.foldl (fun current y => interpret step stepI (y, current, input)) point) := by
    intro values
    induction values with
    | nil => intro point; rfl
    | cons y values held =>
        intro point
        rw [HigherOrder.Fold.rest_cons, HigherOrder.interpret_ret_apply, HigherOrder.Laws.embed_unit,
          SFinite.pure_bind, held]
        rfl
  rw [HigherOrder.interpret_ret_apply, HigherOrder.Laws.embed_unit, SFinite.pure_bind]
  exact rest _ _

theorem rowFirstOrder : FirstOrder RowTy := .product .real (.product (.list .real) .positive)

theorem stateFirstOrder : FirstOrder StateTy := .sum (.product .nat .real) (.list rowFirstOrder)

theorem resultFirstOrder : FirstOrder ResultTy :=
  .sum .nat (.sum (.product .nat .nat) (.sum (.product .nat .real) (.sum .nat (.list rowFirstOrder))))

theorem meanFirstOrder : FirstOrder (.list .real) := .list .real

theorem covarianceFirstOrder : FirstOrder (.list (.list .real)) := .list (.list .real)

/-- The program's context: the covariance, then the mean. -/
theorem factorEnvironment : FirstOrderContext FactorCtx :=
  ⟨covarianceFirstOrder, meanFirstOrder, True.intro⟩

theorem stateEnvironment : FirstOrderContext (StateTy :: FactorCtx) :=
  ⟨stateFirstOrder, factorEnvironment⟩

theorem stepEnvironment : FirstOrderContext (.list .real :: StateTy :: FactorCtx) :=
  ⟨meanFirstOrder, stateEnvironment⟩

/-- Problib's answer at a mean and a covariance, as a point mass. -/
@[trust_claim] noncomputable def value (mean : List Carrier) (covariance : List (List Carrier)) :
    (HigherOrder.laws .prob (HigherOrder.space ResultTy)).Carrier :=
  HigherOrder.Laws.unit .prob _
    (HigherOrder.ofAtomic resultFirstOrder (encode (Analysis.Gaussian.factor mean covariance)))

theorem stepValue_pure : Pure stepValue := rfl

theorem answerValue_pure : Pure answerValue := rfl

theorem initial_pure : Pure (.inr .listNil : Val FactorCtx StateTy) := rfl

/-- One step of the fold, read through the carriers, is `churchStep`. -/
theorem toAtomic_step (input : (HigherOrder.environment FactorCtx).Carrier)
    (current : (HigherOrder.space StateTy).Carrier) (row : (HigherOrder.space (.list .real)).Carrier)
    (interpretable : Interpretable stepValue) :
    HigherOrder.toAtomic stateFirstOrder (interpret stepValue interpretable (row, current, input)) =
      churchStep (HigherOrder.toAtomic meanFirstOrder input.2.1)
        (HigherOrder.toAtomic stateFirstOrder current) (HigherOrder.toAtomic meanFirstOrder row) := by
  rw [HigherOrder.toAtomic_interpret stepEnvironment stateFirstOrder stepValue stepValue_pure]
  unfold stepValue
  simp only [Phrase.eval, Var.get, stepFn_eval]
  rfl

/-- The fold, read through the carriers, is the left fold of `churchStep`. -/
theorem toAtomic_foldl (input : (HigherOrder.environment FactorCtx).Carrier)
    (interpretable : Interpretable stepValue) :
    ∀ (rows : List (HigherOrder.space (.list .real)).Carrier) (current : (HigherOrder.space StateTy).Carrier),
      HigherOrder.toAtomic stateFirstOrder
          (rows.foldl (fun current row => interpret stepValue interpretable (row, current, input)) current) =
        (rows.map (HigherOrder.toAtomic meanFirstOrder)).foldl
          (churchStep (HigherOrder.toAtomic meanFirstOrder input.2.1))
          (HigherOrder.toAtomic stateFirstOrder current)
  | [], _ => rfl
  | row :: rows, current => by
      rw [List.foldl_cons, toAtomic_foldl input interpretable rows, List.map_cons, List.foldl_cons,
        toAtomic_step]

/-- The program's meaning at every input is the point mass at Problib's
factorization of the mean and covariance it reads. -/
@[trust_claim] theorem factor_law (interpretable : Interpretable factor)
    (input : (HigherOrder.environment FactorCtx).Carrier) :
    interpret factor interpretable input =
      value (HigherOrder.toAtomic meanFirstOrder input.2.1)
        (HigherOrder.toAtomic covarianceFirstOrder input.1) := by
  revert interpretable
  unfold factor
  intro interpretable
  have folded := interpret_foldM_ret (.inr .listNil) stepValue (.var .head) interpretable.1
    (HigherOrder.Interpretable.of_pure (phrase := (.inr .listNil : Val FactorCtx StateTy)) initial_pure)
    (HigherOrder.Interpretable.of_pure (phrase := stepValue) stepValue_pure) trivial input
  rw [HigherOrder.interpret_bind_apply, folded]
  refine (HigherOrder.Laws.pure_bind .prob _ _).trans ?_
  show HigherOrder.Laws.unit .prob _ (interpret answerValue _ _) = _
  refine congrArg (HigherOrder.Laws.unit .prob _) ?_
  refine (HigherOrder.ofAtomic_toAtomic resultFirstOrder _).symm.trans
    (congrArg (HigherOrder.ofAtomic resultFirstOrder) ?_)
  refine (HigherOrder.toAtomic_interpret stateEnvironment resultFirstOrder answerValue
    answerValue_pure _ _).trans ?_
  unfold answerValue
  simp only [Phrase.eval, Var.get, assembleFn_eval]
  show assemble (HigherOrder.toAtomic meanFirstOrder input.2.1)
    (HigherOrder.toAtomic covarianceFirstOrder input.1)
    (HigherOrder.toAtomic stateFirstOrder (List.foldl _ _ _)) = _
  have initial : HigherOrder.toAtomic stateFirstOrder
      (interpret (.inr .listNil : Val FactorCtx StateTy)
        (HigherOrder.Interpretable.of_pure initial_pure) input) = .inr [] :=
    HigherOrder.toAtomic_interpret factorEnvironment stateFirstOrder _ initial_pure _ input
  have rows : (interpret (.var .head : Val FactorCtx (.list (.list .real))) trivial input).map
      (HigherOrder.toAtomic meanFirstOrder) = HigherOrder.toAtomic covarianceFirstOrder input.1 := rfl
  refine (congrArg (assemble _ _) ((toAtomic_foldl input _ _ _).trans ?_)).trans (assemble_factor _ _)
  rw [← initial, ← rows]

/-- The program has a meaning: it is loop-free and never normalizes. -/
@[trust_claim] theorem factor_interpretable : Interpretable factor :=
  ⟨HigherOrder.Fold.foldM_interpretable
      (HigherOrder.Interpretable.of_pure (phrase := (.inr .listNil : Val FactorCtx StateTy)) initial_pure)
      (HigherOrder.Interpretable.of_pure (phrase := stepValue) stepValue_pure) trivial,
    HigherOrder.Interpretable.of_pure (phrase := answerValue) answerValue_pure⟩

/-- A first-order interpretation of the program has, at every raw mean and
covariance, the point mass at Problib's answer as its kernel. -/
@[trust_claim] theorem factor_kernel_raw
    (meaning : FirstOrderInterpretation factorEnvironment resultFirstOrder factor)
    (input : Env base FactorCtx) :
    meaning.kernel input =
      Measure.dirac resultFirstOrder.space (encode (Analysis.Gaussian.factor input.2.1 input.1)) := by
  rw [FirstOrderInterpretation.kernel_apply, HigherOrder.lawMeasure_eq, factor_law, value,
    HigherOrder.Laws.embed_unit, SFinite.pure_val, Measure.map_dirac, HigherOrder.toAtomic_ofAtomic]
  have covarianceRead : (HigherOrder.ofAtomicEnvironmentHom factorEnvironment input).1 =
      HigherOrder.ofAtomic covarianceFirstOrder input.1 :=
    HigherOrder.lookup_ofAtomicEnvironment factorEnvironment .head input
  have meanRead : (HigherOrder.ofAtomicEnvironmentHom factorEnvironment input).2.1 =
      HigherOrder.ofAtomic meanFirstOrder input.2.1 :=
    HigherOrder.lookup_ofAtomicEnvironment factorEnvironment (.tail .head) input
  rw [covarianceRead, meanRead, HigherOrder.toAtomic_ofAtomic, HigherOrder.toAtomic_ofAtomic]

/-! ### The answer as a value

`factorValue` computes the same answer as one pure value, the fold written as a
right fold of continuations. Its evaluation is measurable, as every pure
value's is, so Problib's answer is a measurable function of the raw mean and
covariance, and the program's kernel is a deterministic kernel. -/

/-- The answer as one pure value. Context: the covariance, then the mean. -/
def factorValue : Val FactorCtx ResultTy :=
  .app (.app (.app assembleFn (.var (.tail .head))) (.var .head))
    (.app (.listFold (.lam (.lam (.lam (.app (.var (.tail .head))
        (.app (.app (.app stepFn (.var (.tail (.tail (.tail (.tail .head))))))
          (.var .head)) (.var (.tail (.tail .head))))))))
      (.lam (.var .head)) (.var .head)) (.inr .listNil))

theorem factorValue_pure : Pure factorValue := rfl

theorem factorValue_eval (input : Env base FactorCtx) :
    factorValue.eval base factorValue_pure input =
      encode (Analysis.Gaussian.factor input.2.1 input.1) := by
  unfold factorValue
  simp only [Phrase.eval, Var.get, assembleFn_eval, stepFn_eval]
  exact (congrArg (assemble _ _) (foldr_continue _ (fun state => state) _ _)).trans
    (assemble_factor _ _)

/-- Problib's answer is measurable in the raw mean and covariance. -/
theorem answer_measurable :
    MeasurableMap factorEnvironment.space resultFirstOrder.space
      (fun input : Env base FactorCtx => encode (Analysis.Gaussian.factor input.2.1 input.1)) := by
  have equal : factorValue.eval base factorValue_pure =
      fun input : Env base FactorCtx => encode (Analysis.Gaussian.factor input.2.1 input.1) :=
    funext factorValue_eval
  rw [← equal]
  exact fun {_} => ValueMeasurable.of_pure factorEnvironment resultFirstOrder factorValue
    factorValue_pure

/-- The program's law as a kernel of the raw mean and covariance: the point
mass at Problib's answer. -/
@[trust_claim] noncomputable def kernel : Kernel factorEnvironment.space resultFirstOrder.space :=
  Kernel.deterministic _ answer_measurable

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- The substitution of a call `factor mean covariance`. -/
def callSubstitution (mean : Val context (.list .real)) (covariance : Val context (.list (.list .real))) :
    RePPL.Ch.Substitution FactorCtx context
  | _, .head => covariance
  | _, .tail .head => mean

/-- A call of the program at a mean and a covariance. -/
abbrev call (mean : Val context (.list .real)) (covariance : Val context (.list (.list .real))) :
    Code context .prob ResultTy :=
  factor.subst (callSubstitution mean covariance)

theorem callSubstitution_pure {mean : Val context (.list .real)}
    {covariance : Val context (.list (.list .real))} (meanPure : Pure mean)
    (covariancePure : Pure covariance) :
    ∀ {ty : Ty} (boundVar : Var FactorCtx ty), Pure (callSubstitution mean covariance boundVar)
  | _, .head => covariancePure
  | _, .tail .head => meanPure

/-- A call's first-order kernel is the point mass at Problib's answer for the
call's mean and covariance. -/
@[trust_claim] theorem factor_kernel {environment : FirstOrderContext context}
    {mean : Val context (.list .real)} {covariance : Val context (.list (.list .real))}
    (meanPure : Pure mean) (covariancePure : Pure covariance)
    (meaning : FirstOrderInterpretation environment resultFirstOrder (call mean covariance))
    (input : Env base context) :
    meaning.kernel input = Measure.dirac resultFirstOrder.space
      (encode (Analysis.Gaussian.factor (mean.eval base meanPure input)
        (covariance.eval base covariancePure input))) := by
  let source : FirstOrderInterpretation factorEnvironment resultFirstOrder factor :=
    ⟨factor_interpretable⟩
  rw [FirstOrderInterpretation.kernel_subst_apply meaning source
    (callSubstitution_pure meanPure covariancePure), factor_kernel_raw]
  rfl

/-- Reading a call's arguments is measurable. -/
theorem callArguments_measurable {environment : FirstOrderContext context}
    {mean : Val context (.list .real)} {covariance : Val context (.list (.list .real))}
    (meanEvidence : ValueEvidence environment meanFirstOrder mean)
    (covarianceEvidence : ValueEvidence environment covarianceFirstOrder covariance) :
    MeasurableMap environment.space factorEnvironment.space
      (fun input => (covariance.eval base covarianceEvidence.pure input,
        (mean.eval base meanEvidence.pure input, ()))) :=
  Space.pair_measurable covarianceEvidence.measurable
    (Space.pair_measurable meanEvidence.measurable (MeasurableMap.constant _ _ ()))

/-- Registry adapter. `@[church]` reads a law only as `⟦i⟧ = K` today, so this
restates `factor_kernel` in that form at every interpretation of a call. It
adds no mathematics. The registry's maintainers own its removal, once the
registry reads the law-native form. -/
@[church, trust_claim] theorem factor_call_law {environment : FirstOrderContext context}
    {mean : Val context (.list .real)} {covariance : Val context (.list (.list .real))}
    (meanEvidence : ValueEvidence environment meanFirstOrder mean)
    (covarianceEvidence : ValueEvidence environment covarianceFirstOrder covariance)
    (interpretation : Interpretation environment resultFirstOrder (call mean covariance)) :
    ⟦interpretation⟧ =
      kernel.precomp _ (callArguments_measurable meanEvidence covarianceEvidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.meaning.kernel input = _
  rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
    factor_kernel meanEvidence.pure covarianceEvidence.pure]
  rfl

end Call

end Law

end RePPL.Distributions.GaussianVector.Factor
