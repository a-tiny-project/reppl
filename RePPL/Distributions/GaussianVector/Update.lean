module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.GaussianVector.ListOps
public import RePPL.Distributions.GaussianVector.Moves
public import RePPL.Distributions.Normal.Formula
public import Probability.Analysis.Gaussian.Network.Collapse
public import Probability.Analysis.Gaussian.Network.Predict
public import Probability.Analysis.Gaussian.Network.Block
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim
meta import RePPL.Meta.Kernel

@[expose] public section

/-! # Updating a network by an observation, as Church code

A linear-Gaussian network is its rows, the list `List RowTy` that `networkDraw`
draws from. The functions here update those rows by one Gaussian observation
and read affine functions of the drawn list, each as a pure λCh function with
its `eval` equation at any rows:

- `canonFn` cuts or pads row `i`'s coefficients to `i` entries (`canonFrom`),
  which is the shape Probability's `Network` asks for. Rows already in that shape
  are unchanged (`canonFrom_of_triangular`).
- `collapseFn rows (row, y)` is the rows after the observation `row` is seen at
  `y`: the observation appended, moved in front by adjacent reversals, and
  fixed at `y` (`Network.update`, `collapseFn_update`).
- `evidenceFn rows (row, y)` is that observation's evidence at `y`: the front
  node's density (`Observation.evidence`, `evidenceFn_evidence`).
- Rows in any shape draw what their canonical shape draws (`canon_law`), so the
  draw over any rows has the law of the rows' network (`toNetwork_law`) and is
  carried by lists of one entry per row (`law_length_null`).
- `addPaddedFn` and `scaleFn` add and scale coefficient lists so that `dot`
  adds and scales (`dot_addPadded`, `dot_scale`). The sum keeps the longer
  list's tail, where `combineFn` would cut it.
- `zerosAlongFn` and `oneHotAlongFn`, with `dropAlongFn` and `takeAlongFn` of
  [Functions/List](../../Functions/List.lean), place a read at the position a
  list has reached, so `dot` against them reads one entry (`dot_oneHot`) or a
  block (`dot_block`) of the drawn list.

Every position is a walk along a runtime list, never a host number.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector.Update

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Distributions.Functions.List
open Probability Probability.Real
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul sub div neg lt zero one)
open Probability.Analysis.Gaussian (Row Network Observation Triangular TriangularFrom entry dot
  reverseRows frontWord resize length_resize resize_of_length dot_nil_left dot_nil_right
  dot_append_append dot_replicate_zero)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)

/-! ### Rows in canonical shape -/

/-- Row `start + i` of the rows cut or padded to `start + i` coefficients. -/
noncomputable def canonFrom : Nat → List Row → List Row
  | _, [] => []
  | start, row :: rows =>
      ⟨row.intercept, resize start row.coefficients, row.variance⟩ :: canonFrom (start + 1) rows

theorem canonFrom_cons (start : Nat) (row : Row) (rows : List Row) :
    canonFrom start (row :: rows) =
      ⟨row.intercept, resize start row.coefficients, row.variance⟩ :: canonFrom (start + 1) rows :=
  rfl

@[simp] theorem length_canonFrom :
    ∀ (rows : List Row) (start : Nat), (canonFrom start rows).length = rows.length
  | [], _ => rfl
  | _ :: rows, start => congrArg Nat.succ (length_canonFrom rows (start + 1))

theorem canonFrom_triangular :
    ∀ (rows : List Row) (start : Nat), TriangularFrom start (canonFrom start rows)
  | [], _ => fun index row found => by simp [canonFrom] at found
  | first :: rows, start =>
      fun index row found => by
        cases index with
        | zero =>
            cases Option.some.inj found
            exact length_resize _ _
        | succ index =>
            have held := canonFrom_triangular rows (start + 1) index row found
            omega

/-- The rows from the first are triangular, as a network's are. -/
theorem canon_triangular (rows : List Row) : Triangular (canonFrom 0 rows) :=
  fun index row found => (canonFrom_triangular rows 0 index row found).trans (Nat.zero_add index)

theorem canonFrom_positive :
    ∀ (rows : List Row) (start : Nat),
      (∀ row ∈ rows, lt zero row.variance) → ∀ row ∈ canonFrom start rows, lt zero row.variance
  | [], _, _ => fun row member => by simp [canonFrom] at member
  | first :: rows, start, positive =>
      fun row member => by
        rw [canonFrom_cons] at member
        rcases List.mem_cons.mp member with rfl | inside
        · exact positive first (List.mem_cons_self ..)
        · exact canonFrom_positive rows (start + 1)
            (fun other inside => positive other (List.mem_cons_of_mem _ inside)) row inside

/-- Rows already in shape are unchanged. -/
theorem canonFrom_of_triangular :
    ∀ (rows : List Row) (start : Nat), TriangularFrom start rows → canonFrom start rows = rows
  | [], _, _ => rfl
  | first :: rows, start, triangular => by
      have counted : first.coefficients.length = start := triangular 0 first rfl
      have later : TriangularFrom (start + 1) rows := fun index row found => by
        have held := triangular (index + 1) row found
        omega
      rw [canonFrom_cons, canonFrom_of_triangular rows (start + 1) later, resize_of_length counted]

section Canon

variable {c : Ctx}

/-- `canonFrom 0` on rows. The fold carries the rows already passed forward
through a continuation, and cuts or pads each row along them. -/
ch def canonFn over c ⊢ List Network.RowTy → List Network.RowTy :=
  fun rows =>
    (foldr
      (fun row rest before =>
        (row.1, resizeAlongFn before row.2.1, row.2.2) :: rest (row :: before))
      (fun before => [])
      rows : List Network.RowTy → List Network.RowTy) []

/-- `rows ++ [row]`. -/
ch def snocRowFn over c ⊢ List Network.RowTy → Network.RowTy → List Network.RowTy :=
  fun rows row => foldr (fun first rest => first :: rest) [row] rows

private theorem canonWalk
    (step : Network.RowTy.denote base →
      ((Ty.list Network.RowTy).denote base → (Ty.list Network.RowTy).denote base) →
      (Ty.list Network.RowTy).denote base →
      (Ty.list Network.RowTy).denote base)
    (stepped : ∀ row rest before,
      (denoteDecode base Network.RowTy (step row rest before)).map NetworkLaw.toRow =
        ⟨row.1.val, resize (denoteDecode base Network.RowTy before).length (reals row.2.1),
            row.2.2.val⟩ ::
          (denoteDecode base Network.RowTy
              (rest (denoteEncode base Network.RowTy
                (row :: denoteDecode base Network.RowTy before)))).map
            NetworkLaw.toRow) :
    ∀ (rows : List (Network.RowTy.denote base)) (before : (Ty.list Network.RowTy).denote base),
      (denoteDecode base Network.RowTy
            (rows.foldr step (fun _ => denoteEncode base Network.RowTy []) before)).map
          NetworkLaw.toRow =
        canonFrom (denoteDecode base Network.RowTy before).length (rows.map NetworkLaw.toRow)
  | [], _ => by
      rw [List.foldr_nil, denoteDecode_encode]
      rfl
  | row :: rows, before => by
      rw [List.foldr_cons, stepped, canonWalk step stepped rows, denoteDecode_encode,
        List.length_cons, List.map_cons, canonFrom_cons]
      rfl

@[trust_claim] theorem canonFn_eval (pure : Pure (canonFn (c := c))) (env : Env base c)
    (rows : (Ty.list Network.RowTy).denote base) :
    (denoteDecode base Network.RowTy ((canonFn (c := c)).eval base pure env rows)).map
        NetworkLaw.toRow =
      canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow) := by
  revert pure
  unfold canonFn
  intro pure
  have parts :=
    (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left (Pure.right (Pure.right pure)))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (canonWalk _ (fun row rest before => ?_) _ _).trans ?_
  · rw [denoteDecode_encode, List.map_cons]
    unfold NetworkLaw.toRow
    rw [resizeAlongFn_eval]
  · rw [denoteDecode_encode]
    rfl

theorem snocRowFn_eval (pure : Pure (snocRowFn (c := c))) (env : Env base c)
    (rows : (Ty.list Network.RowTy).denote base) (row : Network.RowTy.denote base) :
    denoteDecode base Network.RowTy ((snocRowFn (c := c)).eval base pure env rows row) =
      denoteDecode base Network.RowTy rows ++ [row] := by
  revert pure
  unfold snocRowFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  induction denoteDecode base Network.RowTy rows with
  | nil => simp only [List.foldr_nil, denoteDecode_encode, List.nil_append]
  | cons first rows held =>
      rw [List.foldr_cons, denoteDecode_encode, held]
      rfl

end Canon

/-! ### The update on Probability rows -/

/-- The rows with a row appended and moved in front. -/
noncomputable def frontRows (rows : List Row) (row : Row) : List Row :=
  (frontWord rows.length).foldl (fun current place => reverseRows place current) (rows ++ [row])

/-- The first row's density at a point, one at no rows. -/
noncomputable def rootFactor : List Row → Carrier → ENNReal
  | [], _ => ENNReal.one
  | row :: _, point => ENNReal.finite (Analysis.Gaussian.density row.intercept row.variance point)

theorem front_rows {network : Network} (observation : Observation network) :
    observation.front.rows = frontRows network.rows observation.row := by
  unfold Observation.front frontRows
  rw [Moves.reverseAlong_rows]
  rfl

/-- Probability's update on rows: the front rows without their first, fixed at the
observed value. -/
theorem update_rows (network : Network) (observation : Observation network) (observed : Carrier) :
    (network.update observation observed).rows =
      (frontRows network.rows observation.row).tail.map (Row.instantiate observed) := by
  rw [← front_rows]
  rfl

noncomputable def marginalRow (rows : List Row) (row : Row) : Row :=
  rows.foldr
    (fun first current => Analysis.Gaussian.reverseFirst first.coefficients.length first current)
    row

private theorem front_head_reversed :
    ∀ (reversed : List Row),
      Triangular reversed.reverse →
        ∀ (current : Row) (back : List Row),
          ((frontWord reversed.reverse.length).foldl
              (fun current place => reverseRows place current)
              (reversed.reverse ++ current :: back)).head? =
            some (marginalRow reversed.reverse current)
  | [], _, _, _ => rfl
  | last :: reversed, triangular, current, back => by
      have held := front_head_reversed reversed
      rw [List.reverse_cons] at triangular ⊢
      generalize reversed.reverse = init at held triangular ⊢
      have counted : last.coefficients.length = init.length := triangular init.length last (by simp)
      have below : Triangular init := fun index row found => by
        obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
        exact triangular index row (by rw [List.getElem?_append_left bound]; exact found)
      rw [List.length_append, List.length_singleton]
      change ((frontWord init.length).foldl _
        (reverseRows init.length ((init ++ [last]) ++ current :: back))).head? = _
      rw [List.append_assoc, List.singleton_append,
        Analysis.Gaussian.reverseRows_split last current back rfl, held below]
      unfold marginalRow
      rw [List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, counted]

private theorem front_head (front : List Row) (triangular : Triangular front) (current : Row)
    (back : List Row) :
    ((frontWord front.length).foldl (fun current place => reverseRows place current)
        (front ++ current :: back)).head? = some (marginalRow front current) := by
  have reversed := front_head_reversed front.reverse (by rwa [List.reverse_reverse]) current back
  rwa [List.reverse_reverse] at reversed

theorem rootFactor_frontRows {rows : List Row} (triangular : Triangular rows) (row : Row)
    (point : Carrier) :
    rootFactor (frontRows rows row) point =
      ENNReal.finite (Analysis.Gaussian.density (marginalRow rows row).intercept
        (marginalRow rows row).variance point) := by
  have head := front_head rows triangular row []
  unfold frontRows
  generalize (frontWord rows.length).foldl _ _ = front at head
  cases front with
  | nil => cases head
  | cons first _ =>
      cases Option.some.inj head
      rfl

noncomputable def permuteRow (word : List Nat) (row : Row) : Row :=
  ⟨row.intercept, Probability.Analysis.Gaussian.permute word row.coefficients, row.variance⟩

private theorem permuteRow_cons (place : Nat) (word : List Nat) (row : Row) :
    permuteRow (place :: word) row = permuteRow word (Row.swapColumns place row) :=
  rfl

private theorem reverseRows_append_of_le {place : Nat} {front back : List Row}
    (long : place + 1 < front.length) :
    reverseRows place (front ++ back) =
      reverseRows place front ++ back.map (Row.swapColumns place) := by
  obtain ⟨prefixRows, first, second, suffixRows, rfl, counted⟩ := Analysis.Gaussian.rows_split long
  rw [List.append_assoc, List.cons_append, List.cons_append,
    Analysis.Gaussian.reverseRows_split first second (suffixRows ++ back) counted,
    Analysis.Gaussian.reverseRows_split first second suffixRows counted,
    List.map_append]
  simp only [List.append_assoc, List.cons_append]

private theorem foldl_reverseRows_append :
    ∀ (word : List Nat) (front back : List Row),
      (∀ place ∈ word, place + 1 < front.length) →
        word.foldl (fun current place => reverseRows place current) (front ++ back) =
          word.foldl (fun current place => reverseRows place current) front ++
            back.map (permuteRow word)
  | [], front, back, _ => by
      simp only [List.foldl_nil]
      congr 1
      symm
      exact List.map_id'' (fun _ => rfl) back
  | place :: word, front, back, below => by
      have hit : place + 1 < front.length := below place (List.mem_cons_self ..)
      rw [List.foldl_cons, List.foldl_cons, reverseRows_append_of_le hit,
        foldl_reverseRows_append word (reverseRows place front) (back.map (Row.swapColumns place))
          (fun other inside => by
            rw [Moves.length_reverseRows]
            exact below other (List.mem_cons_of_mem _ inside)),
        List.map_map]
      rfl

private theorem frontWord_lt : ∀ (count place : Nat), place ∈ frontWord count → place < count
  | 0, _, inside => by simp [frontWord] at inside
  | count + 1, place, inside => by
      simp only [frontWord, List.mem_cons] at inside
      rcases inside with eq | later
      · subst eq
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (frontWord_lt count place later)

noncomputable def collapseStep (observed : Carrier) (last : Row) (state : Row × List Row) :
    Row × List Row :=
  let index := last.coefficients.length
  let current := state.1
  let slope := Analysis.Gaussian.pairSlope index current
  let first := Analysis.Gaussian.reverseFirst index last current
  let gain := Analysis.Gaussian.pairGain last.variance current.variance slope
  let updated : Row :=
    ⟨add last.intercept (mul gain (sub observed first.intercept)),
      Analysis.Gaussian.combine (neg gain) last.coefficients first.coefficients,
      div (mul last.variance current.variance) first.variance⟩
  (first, updated :: state.2)

private theorem instantiate_permute_reverseSecond (observed : Carrier) {index : Nat}
    {last current : Row} (lastCounted : last.coefficients.length = index)
    (currentLong : index ≤ current.coefficients.length) :
    Row.instantiate observed
        (permuteRow (frontWord index) (Analysis.Gaussian.reverseSecond index last current)) =
      ⟨add last.intercept
          (mul (Analysis.Gaussian.pairGain last.variance current.variance
              (Analysis.Gaussian.pairSlope index current))
            (sub observed (Analysis.Gaussian.reverseFirst index last current).intercept)),
        Analysis.Gaussian.combine
          (neg (Analysis.Gaussian.pairGain last.variance current.variance
            (Analysis.Gaussian.pairSlope index current)))
          last.coefficients (Analysis.Gaussian.reverseFirst index last current).coefficients,
        div (mul last.variance current.variance)
          (Analysis.Gaussian.reverseFirst index last current).variance⟩ := by
  have firstCounted : (Analysis.Gaussian.reverseFirst index last current).coefficients.length =
      index := by
    simp only [Analysis.Gaussian.reverseFirst, Analysis.Gaussian.combine_length, List.length_take,
      lastCounted]
    omega
  have combinedCounted : (Analysis.Gaussian.combine
        (neg (Analysis.Gaussian.pairGain last.variance current.variance
          (Analysis.Gaussian.pairSlope index current)))
        last.coefficients (Analysis.Gaussian.reverseFirst index last current).coefficients).length =
      index := by
    simp only [Analysis.Gaussian.combine_length, lastCounted, firstCounted, Nat.min_self]
  have permuted := Analysis.Gaussian.permute_frontWord
    (Analysis.Gaussian.pairGain last.variance current.variance
      (Analysis.Gaussian.pairSlope index current))
    [] combinedCounted
  rw [List.append_nil] at permuted
  unfold Row.instantiate permuteRow Analysis.Gaussian.reverseSecond
  dsimp only
  rw [permuted]
  simp only [entry, List.getD_cons_zero, List.tail_cons]
  congr 1
  real_grind

private theorem foldr_collapseStep_acc (observed : Carrier) :
    ∀ (rows : List Row) (current : Row) (acc : List Row),
      rows.foldr (collapseStep observed) (current, acc) =
        ((rows.foldr (collapseStep observed) (current, [])).1,
          (rows.foldr (collapseStep observed) (current, [])).2 ++ acc)
  | [], _, _ => rfl
  | row :: rows, current, acc => by
      simp only [List.foldr_cons, foldr_collapseStep_acc observed rows current acc]
      rfl

private theorem collapse_eq_frontRows_reversed (observed : Carrier) :
    ∀ (reversed : List Row),
      Triangular reversed.reverse →
        ∀ (current : Row),
          reversed.reverse.length ≤ current.coefficients.length →
            (reversed.reverse.foldr (collapseStep observed) (current, [])).2 =
              (frontRows reversed.reverse current).tail.map (Row.instantiate observed)
  | [], _, _, _ => rfl
  | last :: reversed, triangular, current, long => by
      have held := collapse_eq_frontRows_reversed observed reversed
      rw [List.reverse_cons] at triangular long ⊢
      generalize reversed.reverse = init at held triangular long ⊢
      have counted : last.coefficients.length = init.length := triangular init.length last (by simp)
      have below : Triangular init := fun index row found => by
        obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
        exact triangular index row (by rw [List.getElem?_append_left bound]; exact found)
      have longInit : init.length ≤
          (Analysis.Gaussian.reverseFirst init.length last current).coefficients.length := by
        simp only [Analysis.Gaussian.reverseFirst, Analysis.Gaussian.combine_length,
          List.length_take, counted]
        simp only [List.length_append, List.length_singleton] at long
        omega
      have frontStep : frontRows (init ++ [last]) current =
          frontRows init (Analysis.Gaussian.reverseFirst init.length last current) ++
            [permuteRow (frontWord init.length)
              (Analysis.Gaussian.reverseSecond init.length last current)] := by
        unfold frontRows
        rw [List.length_append, List.length_singleton]
        change (frontWord init.length).foldl _
          (reverseRows init.length ((init ++ [last]) ++ [current])) = _
        rw [List.append_assoc, List.singleton_append,
          Analysis.Gaussian.reverseRows_split last current [] rfl]
        have split := foldl_reverseRows_append (frontWord init.length)
          (init ++ [Analysis.Gaussian.reverseFirst init.length last current])
          [Analysis.Gaussian.reverseSecond init.length last current]
          (fun place inside => by
            rw [List.length_append, List.length_singleton]
            exact Nat.succ_lt_succ (frontWord_lt init.length place inside))
        simpa [frontRows] using split
      have nonEmpty : frontRows init (Analysis.Gaussian.reverseFirst init.length last current) ≠ [] := by
        intro empty
        have len := congrArg List.length empty
        unfold frontRows at len
        rw [Moves.length_reverseFold, List.length_append, List.length_singleton, List.length_nil] at len
        omega
      rw [frontStep, List.tail_append_of_ne_nil nonEmpty, List.map_append, List.map_singleton,
        ← held below _ longInit, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, collapseStep, counted]
      rw [foldr_collapseStep_acc]
      dsimp only
      congr 2
      exact (instantiate_permute_reverseSecond observed (current := current) counted
        (by simp only [List.length_append, List.length_singleton] at long; omega)).symm

private theorem collapse_eq_frontRows (observed : Carrier) (rows : List Row)
    (triangular : Triangular rows) (current : Row) (long : rows.length ≤ current.coefficients.length) :
    (rows.foldr (collapseStep observed) (current, [])).2 =
      (frontRows rows current).tail.map (Row.instantiate observed) := by
  have reversed := collapse_eq_frontRows_reversed observed rows.reverse
    (by rwa [List.reverse_reverse]) current (by rwa [List.reverse_reverse])
  rwa [List.reverse_reverse] at reversed

private theorem collapseStep_fst_eq_marginalRow (observed : Carrier) :
    ∀ (rows : List Row) (current : Row),
      (rows.foldr (collapseStep observed) (current, [])).1 = marginalRow rows current
  | [], _ => rfl
  | row :: rows, current => by
      simp only [List.foldr_cons, collapseStep, marginalRow]
      exact congrArg (Analysis.Gaussian.reverseFirst row.coefficients.length row)
        (collapseStep_fst_eq_marginalRow observed rows current)

/-- Probability's evidence on rows: the front rows' first density. -/
theorem evidence_rows {network : Network} (observation : Observation network) (observed : Carrier) :
    observation.evidence observed =
      rootFactor (frontRows network.rows observation.row) observed := by
  have rooted : ∀ (rows : List Row) (nonempty : 0 < rows.length),
      ENNReal.finite (Analysis.Gaussian.density (rows[0]'nonempty).intercept
          (rows[0]'nonempty).variance observed) = rootFactor rows observed := by
    intro rows nonempty
    cases rows with
    | nil => simp at nonempty
    | cons first _ => rfl
  rw [← front_rows]
  exact rooted _ _

/-! ### The update as Church code -/

/-- A noisy linear Gaussian observation paired with the observed scalar data
value, specifying how an experimental reading depends on the latent Gaussian
belief state.

Type abbreviation `.product Network.RowTy (.real .all)`. -/
abbrev ObservationTy : Ty := .product Network.RowTy (.real .all)

section Update

variable {c : Ctx}

/-- Reverse the rows along a word of adjacent positions, left to right. -/
ch def reverseAlongFn over c ⊢ List ℕ → List Network.RowTy → List Network.RowTy :=
  fun word rows =>
    (foldr
      (fun place rest current => rest (Moves.reverseAtFn place current))
      (fun current => current)
      word : List Network.RowTy → List Network.RowTy) rows

/-- Conditions a linear-Gaussian belief network on a known value `root` for its
first variable and removes that observed variable from the state, folding its
value into every remaining node's intercept.

Church-code counterpart of Probability's `instantiateFirst`. -/
ch def instantiateFn over c ⊢ ℝ → List Network.RowTy → List Network.RowTy :=
  fun root rows =>
    foldr
      (fun row rest =>
        let step :=
          match listView row.2.1 with
          | inl _ => ((0 : ℝ), row.2.1)
          | inr cell => cell
        (row.1 + step.1 * root, step.2, row.2.2) :: rest)
      []
      (tailOf rows)

/-- The canonical rows with an observation's row appended and moved in front.
The row's coefficients are cut or padded to one per node. -/
ch def frontRowsFn over c ⊢ List Network.RowTy → Network.RowTy → List Network.RowTy :=
  fun rows row =>
    reverseAlongFn (frontWordFn rows)
      (snocRowFn (canonFn rows) (row.1, resizeAlongFn rows row.2.1, row.2.2))

ch def collapseFirstAt over c
    (combine : ℝ → List ℝ → List ℝ → List ℝ)
    (first : Network.RowTy)
    (rest : List Network.RowTy → Network.RowTy × List Network.RowTy)
    (before : List Network.RowTy)
    (state : Network.RowTy × List Network.RowTy)
    (current : Network.RowTy) (coeffs : List ℝ) (split : List ℝ × ℝ) (slope : ℝ) ⊢
    Network.RowTy :=
  (current.1 + slope * first.1,
    combine slope split.1 coeffs,
    match toPositive? (toReal current.2.2 + slope * slope * toReal first.2.2) with
    | inl failed => 1
    | inr variance => variance)

ch def collapseUpdatedAt over c
    (observation : ObservationTy)
    (resize : List Network.RowTy → List ℝ → List ℝ)
    (combine : ℝ → List ℝ → List ℝ → List ℝ)
    (first : Network.RowTy)
    (rest : List Network.RowTy → Network.RowTy × List Network.RowTy)
    (before : List Network.RowTy)
    (state : Network.RowTy × List Network.RowTy)
    (current : Network.RowTy) (coeffs : List ℝ) (split : List ℝ × ℝ) (slope : ℝ)
    (reversed : Network.RowTy) (gain : ℝ) ⊢ Network.RowTy :=
  (first.1 + gain * (observation.2 - reversed.1),
    combine (-gain) coeffs reversed.2.1,
    first.2.2 * current.2.2 / reversed.2.2)

ch def marginalStepAt over c
    (first : Network.RowTy)
    (rest : List Network.RowTy → Network.RowTy)
    (before : List Network.RowTy)
    (current : Network.RowTy) (combined : ℝ × List ℝ) (slope : ℝ) ⊢ Network.RowTy :=
  (current.1 + slope * first.1,
    combined.2,
    match toPositive? (toReal current.2.2 + slope * slope * toReal first.2.2) with
    | inl failed => 1
    | inr variance => variance)

/-- Conditions a Gaussian belief network on a noisy linear observation
(a Bayesian Kalman measurement update), shifting every latent variable's mean,
couplings, and conditional variance to reflect the observed data value.

Church-code realization of Probability's `Network.update`, computed in a single
backward fold over `rows` without explicitly inverting a covariance matrix. -/
ch def collapseFn over c ⊢ List Network.RowTy → ObservationTy → List Network.RowTy :=
  fun rows observation =>
    let resize := resizeAlongFn (β := Network.RowTy)
    let combine := combineFn
    ((foldr
      (fun first rest before =>
        let state := rest (first :: before)
        let current := state.1
        let coeffs := resize before first.2.1
        let split := takeEntryAlongFn before current.2.1
        let slope := split.2
        let reversed := collapseFirstAt
        let gain := toReal first.2.2 * slope / reversed.2.2
        (reversed, collapseUpdatedAt :: state.2))
      (fun before => ((observation.1.1, resize before observation.1.2.1, observation.1.2.2), []))
      rows : List Network.RowTy → Network.RowTy × List Network.RowTy) []).2

theorem collapseFn_pure {c : Ctx} : Pure (collapseFn (c := c)) := by kernel_rfl

/-- Computes the marginal predictive Gaussian distribution `(mean, [], variance)`
of a noisy linear observation by integrating out every latent variable in the
current Gaussian belief network `rows`. -/
ch def marginalRowFn over c ⊢ List Network.RowTy → Network.RowTy → Network.RowTy :=
  fun rows row =>
    (foldr
      (fun first rest before =>
        let current := rest (first :: before)
        let combined := combineAlongFn before current.2.1 first.2.1
        let slope := combined.1
        marginalStepAt)
      (fun before => (row.1, resizeAlongFn before row.2.1, row.2.2))
      rows : List Network.RowTy → Network.RowTy) []

/-- Computes the exact marginal predictive likelihood (Bayesian model evidence)
of observing `observation.2` under the current Gaussian belief network `rows`,
having analytically integrated out all latent Gaussian variables.

Evaluates the univariate Normal density of `observation.2` at the marginal
predictive mean and variance from `marginalRowFn` (Probability's
`Observation.evidence`), returning a strictly positive density in `ℝ>0`. -/
ch def evidenceFn over c ⊢ List Network.RowTy → ObservationTy → ℝ>0 :=
  fun rows observation =>
    let marginal := marginalRowFn rows observation.1
    (fun (point : ℝ) (mean : ℝ) (variance : ℝ>0) => RePPL.Distributions.Normal.Formula.GaussianCode.quotient)
      observation.2 marginal.1 marginal.2.2

theorem evidenceFn_pure {c : Ctx} : Pure (evidenceFn (c := c)) := by kernel_rfl

/-- Performs a complete Kalman measurement update in one pass over the Gaussian
belief network, returning both the marginal predictive distribution of the
observation and the conditioned posterior belief rows. -/
ch def collapsePairFn over c ⊢ List Network.RowTy → ObservationTy → Network.RowTy × List Network.RowTy :=
  fun rows observation =>
    let resize := resizeAlongFn (β := Network.RowTy)
    let combine := combineFn
    (foldr
      (fun first rest before =>
        let state := rest (first :: before)
        let current := state.1
        let coeffs := resize before first.2.1
        let split := takeEntryAlongFn before current.2.1
        let slope := split.2
        let reversed := collapseFirstAt
        let gain := toReal first.2.2 * slope / reversed.2.2
        (reversed, collapseUpdatedAt :: state.2))
      (fun before => ((observation.1.1, resize before observation.1.2.1, observation.1.2.2), []))
      rows : List Network.RowTy → Network.RowTy × List Network.RowTy) []

theorem collapsePairFn_pure {c : Ctx} : Pure (collapsePairFn (c := c)) := by kernel_rfl

/-- Executes a fused Bayesian Kalman conditioning step on a Gaussian belief
network: returns `(evidence, updatedRows)`, pairing the exact marginal
predictive likelihood weight (`ℝ≥0`) for `score` with the conditioned posterior
belief network for subsequent time steps.

Evaluated in a single pass via `collapsePairFn`, so a marginalized residual
program computes both the observation weight and posterior belief update
without traversing the network twice. -/
ch def updateFn over c ⊢ List Network.RowTy → ObservationTy → ℝ≥0 × List Network.RowTy :=
  fun rows observation =>
    let state := collapsePairFn rows observation
    (toNNReal
        ((fun (point : ℝ) (mean : ℝ) (variance : ℝ>0) => RePPL.Distributions.Normal.Formula.GaussianCode.quotient)
          observation.2 state.1.1 state.1.2.2),
      state.2)

theorem updateFn_pure {c : Ctx} : Pure (updateFn (c := c)) := by kernel_rfl

end Update

/-- An observation's row over `rows`, its coefficients cut or padded to one per
node. -/
noncomputable def observationRow (rows : List (Network.RowTy.denote base))
    (row : Network.RowTy.denote base) : Row :=
  ⟨row.1.val, resize rows.length (reals row.2.1), row.2.2.val⟩

section UpdateEval

variable {c : Ctx} (env : Env base c)

private theorem foldr_reverse_along {L : Type} (read : L → List Row)
    (reverseOf : Nat → (L → L) → L → L)
    (read_reverse : ∀ place rest current,
      read (reverseOf place rest current) = reverseRows place (read current)) :
    ∀ (word : List Nat) (current : L),
      read (word.foldr (fun place rest current => rest (reverseOf place rest current))
          (fun current => current) current) =
        word.foldl (fun current place => reverseRows place current) (read current)
  | [], _ => rfl
  | place :: word, current => by
      rw [List.foldr_cons, List.foldl_cons, ← read_reverse place _ current]
      exact foldr_reverse_along read reverseOf read_reverse word _

theorem reverseAlongFn_eval (pure : Pure (reverseAlongFn (c := c)))
    (word : (Ty.list .nat).denote base) (rows : (Ty.list Network.RowTy).denote base) :
    (denoteDecode base Network.RowTy ((reverseAlongFn (c := c)).eval base pure env word rows)).map
        NetworkLaw.toRow =
      (denoteDecode base .nat word).foldl (fun current place => reverseRows place current)
        ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow) := by
  revert pure
  unfold reverseAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share]
  exact foldr_reverse_along
    (fun current => (denoteDecode base Network.RowTy current).map NetworkLaw.toRow) _
    (fun place _ current => Moves.reverseAtFn_eval _ _ place current) _ rows

theorem instantiateFn_eval (pure : Pure (instantiateFn (c := c)))
    (root : (Ty.real .all).denote base) (rows : (Ty.list Network.RowTy).denote base) :
    (denoteDecode base Network.RowTy ((instantiateFn (c := c)).eval base pure env root rows)).map
        NetworkLaw.toRow =
      ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow).tail.map
        (Row.instantiate root.val) := by
  revert pure
  unfold instantiateFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, tailOf_eval, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue, denoteDecode_encode]
  rw [← List.map_tail]
  generalize (denoteDecode base Network.RowTy rows).tail = rest
  induction rest with
  | nil => simp only [List.foldr_nil, denoteDecode_encode, List.map_nil]
  | cons row rest held =>
      rw [List.foldr_cons, denoteDecode_encode, List.map_cons, held, List.map_cons, List.map_cons]
      congr 1
      unfold Row.instantiate NetworkLaw.toRow
      cases listed : denoteDecode base (.real .all) row.2.1 with
      | nil =>
          simp only [reals, listed, List.map_nil, entry, List.getD_nil,
            List.tail_nil, LiteralForm.denote]
          rw [rat_zero]
          rfl
      | cons coeff more =>
          simp only [reals, listed, denoteDecode_encode, List.map_cons, entry,
            List.getD_cons_zero, List.tail_cons]
          rfl

theorem frontRowsFn_eval (pure : Pure (frontRowsFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (row : Network.RowTy.denote base) :
    (denoteDecode base Network.RowTy ((frontRowsFn (c := c)).eval base pure env rows row)).map
        NetworkLaw.toRow =
      frontRows (canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow))
        (observationRow (denoteDecode base Network.RowTy rows) row) := by
  revert pure
  unfold frontRowsFn
  intro pure
  simp only [phrase_eval, Var.get]
  rw [reverseAlongFn_eval, frontWordFn_eval, snocRowFn_eval, List.map_append, canonFn_eval]
  unfold frontRows
  rw [length_canonFrom, List.length_map, List.map_cons, List.map_nil]
  unfold observationRow NetworkLaw.toRow
  rw [resizeAlongFn_eval]

private theorem collapseWalk (observed : Carrier)
    (step : Network.RowTy.denote base →
      ((Ty.list Network.RowTy).denote base →
        Network.RowTy.denote base × (Ty.list Network.RowTy).denote base) →
      (Ty.list Network.RowTy).denote base →
      Network.RowTy.denote base × (Ty.list Network.RowTy).denote base)
    (finish : (Ty.list Network.RowTy).denote base →
      Network.RowTy.denote base × (Ty.list Network.RowTy).denote base)
    (obsRow : Network.RowTy.denote base)
    (stepped : ∀ first rest before,
      let state := rest (denoteEncode base Network.RowTy (first :: denoteDecode base Network.RowTy before))
      let canonFirst : Row :=
        ⟨first.1.val, resize (denoteDecode base Network.RowTy before).length (reals first.2.1),
          first.2.2.val⟩
      (NetworkLaw.toRow (step first rest before).1,
        (denoteDecode base Network.RowTy (step first rest before).2).map NetworkLaw.toRow) =
        collapseStep observed canonFirst
          (NetworkLaw.toRow state.1, (denoteDecode base Network.RowTy state.2).map NetworkLaw.toRow))
    (finished : ∀ before,
      (NetworkLaw.toRow (finish before).1,
        (denoteDecode base Network.RowTy (finish before).2).map NetworkLaw.toRow) =
        (⟨obsRow.1.val, resize (denoteDecode base Network.RowTy before).length (reals obsRow.2.1),
          obsRow.2.2.val⟩, [])) :
    ∀ (rows : List (Network.RowTy.denote base)) (before : (Ty.list Network.RowTy).denote base),
      (NetworkLaw.toRow (rows.foldr step finish before).1,
        (denoteDecode base Network.RowTy (rows.foldr step finish before).2).map NetworkLaw.toRow) =
        (canonFrom (denoteDecode base Network.RowTy before).length
            (rows.map NetworkLaw.toRow)).foldr
          (collapseStep observed)
          (⟨obsRow.1.val,
            resize ((denoteDecode base Network.RowTy before).length + rows.length)
              (reals obsRow.2.1),
            obsRow.2.2.val⟩, [])
  | [], before => by
      rw [List.foldr_nil, List.map_nil, canonFrom, List.foldr_nil, List.length_nil, Nat.add_zero]
      exact finished before
  | first :: rows, before => by
      rw [List.foldr_cons, stepped, collapseWalk observed step finish obsRow stepped finished rows,
        denoteDecode_encode, List.length_cons, List.map_cons, canonFrom_cons, List.foldr_cons]
      have addEq : (denoteDecode base Network.RowTy before).length + 1 + rows.length =
          (denoteDecode base Network.RowTy before).length + (rows.length + 1) := by omega
      rw [addEq]
      rfl

private theorem collapseFirstAt_eval (pure : Pure (collapseFirstAt (c := c)))
    (env : Env base
      (.real .all :: .product (.list (.real .all)) (.real .all) :: .list (.real .all) ::
        Network.RowTy :: .product Network.RowTy (.list Network.RowTy) :: .list Network.RowTy ::
        .arrow (.list Network.RowTy) (.product Network.RowTy (.list Network.RowTy)) ::
        Network.RowTy ::
        .arrow (.real .all) (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.list (.real .all)))) :: c))
    (combineEq : ∀ scalar left right,
      reals (env.2.2.2.2.2.2.2.2.1 scalar left right) =
        Analysis.Gaussian.combine scalar.val (reals left) (reals right))
    (coeffsEq : reals env.2.2.1 =
      resize (denoteDecode base Network.RowTy env.2.2.2.2.2.1).length (reals env.2.2.2.2.2.2.2.1.2.1))
    (takenEq : reals env.2.1.1 =
      (reals env.2.2.2.1.2.1).take (denoteDecode base Network.RowTy env.2.2.2.2.2.1).length)
    (slopeEq : env.1.val =
      entry (reals env.2.2.2.1.2.1) (denoteDecode base Network.RowTy env.2.2.2.2.2.1).length) :
    NetworkLaw.toRow ((collapseFirstAt (c := c)).eval base pure env) =
      Analysis.Gaussian.reverseFirst (denoteDecode base Network.RowTy env.2.2.2.2.2.1).length
        ⟨env.2.2.2.2.2.2.2.1.1.val,
          resize (denoteDecode base Network.RowTy env.2.2.2.2.2.1).length (reals env.2.2.2.2.2.2.2.1.2.1),
          env.2.2.2.2.2.2.2.1.2.2.val⟩
        (NetworkLaw.toRow env.2.2.2.1) := by
  revert pure
  unfold collapseFirstAt
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  have positive := Analysis.Gaussian.pairVariance_positive env.2.2.2.2.2.2.2.1.2.2.property
    env.2.2.2.1.2.2.property
    (entry (reals env.2.2.2.1.2.1) (denoteDecode base Network.RowTy env.2.2.2.2.2.1).length)
  split
  · rename_i refused
    rw [slopeEq] at refused
    cases (Carrier.Uniform.toPositive_of_positive positive).symm.trans refused
  · rename_i read equal
    rw [slopeEq] at equal
    have readValue : read = ⟨_, positive⟩ := Subtype.ext (Carrier.Base.classify_inr_val equal)
    subst readValue
    simp only [NetworkLaw.toRow, Analysis.Gaussian.reverseFirst, Analysis.Gaussian.pairSlope,
      Analysis.Gaussian.pairVariance]
    rw [combineEq, takenEq, coeffsEq, slopeEq]
    rfl

private theorem collapseUpdatedAt_eval (pure : Pure (collapseUpdatedAt (c := c)))
    (env : Env base
      (.real .all :: Network.RowTy :: .real .all :: .product (.list (.real .all)) (.real .all) ::
        .list (.real .all) :: Network.RowTy :: .product Network.RowTy (.list Network.RowTy) ::
        .list Network.RowTy ::
        .arrow (.list Network.RowTy) (.product Network.RowTy (.list Network.RowTy)) ::
        Network.RowTy ::
        .arrow (.real .all) (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.list (.real .all)))) ::
        .arrow (.list Network.RowTy) (.arrow (.list (.real .all)) (.list (.real .all))) ::
        ObservationTy :: c))
    (combineEq : ∀ scalar left right,
      reals (env.2.2.2.2.2.2.2.2.2.2.1 scalar left right) =
        Analysis.Gaussian.combine scalar.val (reals left) (reals right))
    (coeffsEq : reals env.2.2.2.2.1 =
      resize (denoteDecode base Network.RowTy env.2.2.2.2.2.2.2.1).length
        (reals env.2.2.2.2.2.2.2.2.2.1.2.1))
    (slopeEq : env.2.2.1.val =
      entry (reals env.2.2.2.2.2.1.2.1) (denoteDecode base Network.RowTy env.2.2.2.2.2.2.2.1).length)
    (revEq : NetworkLaw.toRow env.2.1 =
      Analysis.Gaussian.reverseFirst (denoteDecode base Network.RowTy env.2.2.2.2.2.2.2.1).length
        ⟨env.2.2.2.2.2.2.2.2.2.1.1.val,
          resize (denoteDecode base Network.RowTy env.2.2.2.2.2.2.2.1).length
            (reals env.2.2.2.2.2.2.2.2.2.1.2.1),
          env.2.2.2.2.2.2.2.2.2.1.2.2.val⟩
        (NetworkLaw.toRow env.2.2.2.2.2.1))
    (gainEq : env.1.val = div (mul env.2.2.2.2.2.2.2.2.2.1.2.2.val env.2.2.1.val) env.2.1.2.2.val) :
    NetworkLaw.toRow ((collapseUpdatedAt (c := c)).eval base pure env) =
      let index := (denoteDecode base Network.RowTy env.2.2.2.2.2.2.2.1).length
      let canonFirst : Row :=
        ⟨env.2.2.2.2.2.2.2.2.2.1.1.val, resize index (reals env.2.2.2.2.2.2.2.2.2.1.2.1),
          env.2.2.2.2.2.2.2.2.2.1.2.2.val⟩
      let cur := NetworkLaw.toRow env.2.2.2.2.2.1
      let first := Analysis.Gaussian.reverseFirst index canonFirst cur
      let gain := Analysis.Gaussian.pairGain canonFirst.variance cur.variance
        (Analysis.Gaussian.pairSlope index cur)
      ⟨add canonFirst.intercept (mul gain (sub env.2.2.2.2.2.2.2.2.2.2.2.2.1.2.val first.intercept)),
        Analysis.Gaussian.combine (neg gain) canonFirst.coefficients first.coefficients,
        div (mul canonFirst.variance cur.variance) first.variance⟩ := by
  have hRevI : env.2.1.1.val = (Analysis.Gaussian.reverseFirst _ _ _).intercept :=
    congrArg Row.intercept revEq
  have hRevC : reals env.2.1.2.1 = (Analysis.Gaussian.reverseFirst _ _ _).coefficients :=
    congrArg Row.coefficients revEq
  have hRevV : env.2.1.2.2.val = (Analysis.Gaussian.reverseFirst _ _ _).variance :=
    congrArg Row.variance revEq
  have hGain : env.1.val =
      Analysis.Gaussian.pairGain env.2.2.2.2.2.2.2.2.2.1.2.2.val env.2.2.2.2.2.1.2.2.val
        (Analysis.Gaussian.pairSlope (denoteDecode base Network.RowTy env.2.2.2.2.2.2.2.1).length
          (NetworkLaw.toRow env.2.2.2.2.2.1)) := by
    rw [gainEq, slopeEq, hRevV]
    rfl
  revert pure
  unfold collapseUpdatedAt
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval, NetworkLaw.toRow]
  congr 1
  · rw [hGain, hRevI]
    rfl
  · rw [combineEq, coeffsEq, hRevC]
    change Analysis.Gaussian.combine (neg env.1.val) _ _ = _
    rw [hGain]
    rfl
  · change div (mul _ _) env.2.1.2.2.val = _
    rw [hRevV]
    rfl

/-- At any rows, `collapseFn` is the front rows without their first, fixed at
the value seen. -/
theorem collapseFn_eval (pure : Pure (collapseFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (observation : ObservationTy.denote base) :
    (denoteDecode base Network.RowTy
          ((collapseFn (c := c)).eval base pure env rows observation)).map
        NetworkLaw.toRow =
      (frontRows (canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow))
          (observationRow (denoteDecode base Network.RowTy rows) observation.1)).tail.map
        (Row.instantiate observation.2.val) := by
  revert pure
  unfold collapseFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right (Pure.left (Pure.right (Pure.right
      (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))))))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (congrArg Prod.snd (collapseWalk observation.2.val _ _ observation.1
    (fun first rest before => by
      let res := (resizeAlongFn (c := ObservationTy :: .list Network.RowTy :: c)
        (β := Network.RowTy)).eval base rfl (observation, rows, env)
      let comb := (combineFn
        (c := .arrow (.list Network.RowTy) (.arrow (.list (.real .all)) (.list (.real .all))) ::
          ObservationTy :: .list Network.RowTy :: c)).eval base rfl
        (res, observation, rows, env)
      let st := rest (denoteEncode base Network.RowTy
        (first :: denoteDecode base Network.RowTy before))
      let cf := res before first.2.1
      let sp := (takeEntryAlongFn
        (c := .list (.real .all) :: Network.RowTy :: .product Network.RowTy (.list Network.RowTy) ::
          .list Network.RowTy ::
          .arrow (.list Network.RowTy) (.product Network.RowTy (.list Network.RowTy)) ::
          Network.RowTy ::
          .arrow (.real .all) (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.list (.real .all)))) ::
          .arrow (.list Network.RowTy) (.arrow (.list (.real .all)) (.list (.real .all))) ::
          ObservationTy :: .list Network.RowTy :: c)
        (β := Network.RowTy)).eval base rfl
        (cf, st.1, st, before, rest, first, comb, res, observation, rows, env) before st.1.2.1
      have hCombine : ∀ scalar left right,
          reals (comb scalar left right) =
            Analysis.Gaussian.combine scalar.val (reals left) (reals right) :=
        fun scalar left right => combineFn_reals _ rfl scalar left right
      have hCoeffs : reals cf =
          resize (denoteDecode base Network.RowTy before).length (reals first.2.1) :=
        resizeAlongFn_eval (c := ObservationTy :: .list Network.RowTy :: c)
          (observation, rows, env) rfl before first.2.1
      have hTaken : reals sp.1 =
          (reals st.1.2.1).take (denoteDecode base Network.RowTy before).length :=
        takeEntryAlongFn_fst_eval _ rfl before st.1.2.1
      have hSlope : sp.2.val =
          entry (reals st.1.2.1) (denoteDecode base Network.RowTy before).length :=
        takeEntryAlongFn_snd_eval _ rfl before st.1.2.1
      have hRev := collapseFirstAt_eval
        (c := .arrow (.list Network.RowTy) (.arrow (.list (.real .all)) (.list (.real .all))) ::
          ObservationTy :: .list Network.RowTy :: c) rfl
        (sp.2, sp, cf, st.1, st, before, rest, first, comb, res, observation, rows, env)
        hCombine hCoeffs hTaken hSlope
      simp only [collapseStep, length_resize, denoteDecode_encode, List.map_cons]
      refine Prod.ext hRev (congrArg (· :: _) ?_)
      exact collapseUpdatedAt_eval (c := .list Network.RowTy :: c) _ _
        hCombine hCoeffs hSlope hRev rfl)
    (fun before => by
      simp only [NetworkLaw.toRow, denoteDecode_encode, List.map_nil, resizeAlongFn_eval])
    (denoteDecode base Network.RowTy rows) (denoteEncode base Network.RowTy []))).trans ?_
  simp only [denoteDecode_encode, List.length_nil, Nat.zero_add]
  exact collapse_eq_frontRows observation.2.val _ (canon_triangular _)
    (observationRow (denoteDecode base Network.RowTy rows) observation.1)
    (by
      rw [length_canonFrom, List.length_map]
      simp only [observationRow, length_resize, Nat.le_refl])

private theorem marginalStepAt_eval (pure : Pure (marginalStepAt (c := c)))
    (env : Env base
      (.real .all :: .product (.real .all) (.list (.real .all)) :: Network.RowTy ::
        .list Network.RowTy :: .arrow (.list Network.RowTy) Network.RowTy :: Network.RowTy :: c))
    (slopeEq : env.1.val =
      entry (reals env.2.2.1.2.1) (denoteDecode base Network.RowTy env.2.2.2.1).length)
    (listEq : reals env.2.1.2 =
      Analysis.Gaussian.combine
        (entry (reals env.2.2.1.2.1) (denoteDecode base Network.RowTy env.2.2.2.1).length)
        ((reals env.2.2.1.2.1).take (denoteDecode base Network.RowTy env.2.2.2.1).length)
        (resize (denoteDecode base Network.RowTy env.2.2.2.1).length (reals env.2.2.2.2.2.1.2.1))) :
    NetworkLaw.toRow ((marginalStepAt (c := c)).eval base pure env) =
      Analysis.Gaussian.reverseFirst (denoteDecode base Network.RowTy env.2.2.2.1).length
        ⟨env.2.2.2.2.2.1.1.val,
          resize (denoteDecode base Network.RowTy env.2.2.2.1).length (reals env.2.2.2.2.2.1.2.1),
          env.2.2.2.2.2.1.2.2.val⟩
        (NetworkLaw.toRow env.2.2.1) := by
  revert pure
  unfold marginalStepAt
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  have positive := Analysis.Gaussian.pairVariance_positive env.2.2.2.2.2.1.2.2.property
    env.2.2.1.2.2.property
    (entry (reals env.2.2.1.2.1) (denoteDecode base Network.RowTy env.2.2.2.1).length)
  split
  · rename_i refused
    rw [slopeEq] at refused
    cases (Carrier.Uniform.toPositive_of_positive positive).symm.trans refused
  · rename_i read equal
    rw [slopeEq] at equal
    have readValue : read = ⟨_, positive⟩ := Subtype.ext (Carrier.Base.classify_inr_val equal)
    subst readValue
    simp only [NetworkLaw.toRow, Analysis.Gaussian.reverseFirst, Analysis.Gaussian.pairSlope,
      Analysis.Gaussian.pairVariance]
    rw [slopeEq, listEq]
    rfl

private theorem marginalWalk
    (step : Network.RowTy.denote base →
      ((Ty.list Network.RowTy).denote base → Network.RowTy.denote base) →
      (Ty.list Network.RowTy).denote base → Network.RowTy.denote base)
    (finish : (Ty.list Network.RowTy).denote base → Network.RowTy.denote base)
    (obsRow : Network.RowTy.denote base)
    (stepped : ∀ first rest before,
      let canonFirst : Row :=
        ⟨first.1.val, resize (denoteDecode base Network.RowTy before).length (reals first.2.1),
          first.2.2.val⟩
      NetworkLaw.toRow (step first rest before) =
        Analysis.Gaussian.reverseFirst canonFirst.coefficients.length canonFirst
          (NetworkLaw.toRow (rest (denoteEncode base Network.RowTy
            (first :: denoteDecode base Network.RowTy before)))))
    (finished : ∀ before,
      NetworkLaw.toRow (finish before) =
        ⟨obsRow.1.val, resize (denoteDecode base Network.RowTy before).length (reals obsRow.2.1),
          obsRow.2.2.val⟩) :
    ∀ (rows : List (Network.RowTy.denote base)) (before : (Ty.list Network.RowTy).denote base),
      NetworkLaw.toRow (rows.foldr step finish before) =
        marginalRow
          (canonFrom (denoteDecode base Network.RowTy before).length
            (rows.map NetworkLaw.toRow))
          ⟨obsRow.1.val,
            resize ((denoteDecode base Network.RowTy before).length + rows.length)
              (reals obsRow.2.1),
            obsRow.2.2.val⟩
  | [], before => by
      rw [List.foldr_nil, List.map_nil, canonFrom, List.length_nil, Nat.add_zero]
      exact finished before
  | first :: rows, before => by
      rw [List.foldr_cons, stepped, marginalWalk step finish obsRow stepped finished rows,
        denoteDecode_encode, List.length_cons, List.map_cons, canonFrom_cons]
      have addEq : (denoteDecode base Network.RowTy before).length + 1 + rows.length =
          (denoteDecode base Network.RowTy before).length + (rows.length + 1) := by omega
      rw [addEq]
      rfl

theorem marginalRowFn_eval (pure : Pure (marginalRowFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (row : Network.RowTy.denote base) :
    NetworkLaw.toRow ((marginalRowFn (c := c)).eval base pure env rows row) =
      marginalRow (canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow))
        (observationRow (denoteDecode base Network.RowTy rows) row) := by
  revert pure
  unfold marginalRowFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (marginalWalk _ _ row
    (fun first rest before => by
      dsimp only
      rw [length_resize]
      let cur := rest (denoteEncode base Network.RowTy
        (first :: denoteDecode base Network.RowTy before))
      let comb := (combineAlongFn (c := Network.RowTy :: .list Network.RowTy ::
        .arrow (.list Network.RowTy) Network.RowTy :: Network.RowTy :: Network.RowTy ::
        .list Network.RowTy :: c) (β := Network.RowTy)).eval base rfl
        (cur, before, rest, first, row, rows, env) before cur.2.1 first.2.1
      exact marginalStepAt_eval (c := Network.RowTy :: .list Network.RowTy :: c) rfl
        (comb.1, comb, cur, before, rest, first, row, rows, env)
        (combineAlongFn_fst_eval _ rfl before cur.2.1 first.2.1)
        (combineAlongFn_snd_eval _ rfl before cur.2.1 first.2.1))
    (fun before => by
      unfold NetworkLaw.toRow
      rw [resizeAlongFn_eval])
    (denoteDecode base Network.RowTy rows) (denoteEncode base Network.RowTy [])).trans ?_
  simp only [denoteDecode_encode, List.length_nil, Nat.zero_add, observationRow]

/-- At any rows, `evidenceFn` is the front rows' first density at the value
seen. -/
theorem evidenceFn_eval (pure : Pure (evidenceFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (observation : ObservationTy.denote base) :
    ENNReal.finite (UnaryOp.eval base (.widen (e := .nonneg) rfl)
        ((evidenceFn (c := c)).eval base pure env rows observation)) =
      rootFactor
        (frontRows (canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow))
          (observationRow (denoteDecode base Network.RowTy rows) observation.1))
        observation.2.val := by
  revert pure
  unfold evidenceFn
  intro pure
  simp only [phrase_eval, Var.get, Ty.share]
  rw [rootFactor_frontRows (canon_triangular _),
    ← marginalRowFn_eval (c := ObservationTy :: .list Network.RowTy :: c) (observation, rows, env)
      rfl rows observation.1,
    RePPL.Distributions.Normal.Formula.GaussianCode.quotient_eval]
  rfl

theorem collapsePairFn_eval (pure : Pure (collapsePairFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (observation : ObservationTy.denote base) :
    (NetworkLaw.toRow ((collapsePairFn (c := c)).eval base pure env rows observation).1,
      (denoteDecode base Network.RowTy
          ((collapsePairFn (c := c)).eval base pure env rows observation).2).map
        NetworkLaw.toRow) =
      (canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow)).foldr
        (collapseStep observation.2.val)
        (observationRow (denoteDecode base Network.RowTy rows) observation.1, []) := by
  revert pure
  unfold collapsePairFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.left (Pure.right (Pure.right
      (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (collapseWalk observation.2.val _ _ observation.1
    (fun first rest before => by
      let res := (resizeAlongFn (c := ObservationTy :: .list Network.RowTy :: c)
        (β := Network.RowTy)).eval base rfl (observation, rows, env)
      let comb := (combineFn
        (c := .arrow (.list Network.RowTy) (.arrow (.list (.real .all)) (.list (.real .all))) ::
          ObservationTy :: .list Network.RowTy :: c)).eval base rfl
        (res, observation, rows, env)
      let st := rest (denoteEncode base Network.RowTy
        (first :: denoteDecode base Network.RowTy before))
      let cf := res before first.2.1
      let sp := (takeEntryAlongFn
        (c := .list (.real .all) :: Network.RowTy :: .product Network.RowTy (.list Network.RowTy) ::
          .list Network.RowTy ::
          .arrow (.list Network.RowTy) (.product Network.RowTy (.list Network.RowTy)) ::
          Network.RowTy ::
          .arrow (.real .all) (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.list (.real .all)))) ::
          .arrow (.list Network.RowTy) (.arrow (.list (.real .all)) (.list (.real .all))) ::
          ObservationTy :: .list Network.RowTy :: c)
        (β := Network.RowTy)).eval base rfl
        (cf, st.1, st, before, rest, first, comb, res, observation, rows, env) before st.1.2.1
      have hCombine : ∀ scalar left right,
          reals (comb scalar left right) =
            Analysis.Gaussian.combine scalar.val (reals left) (reals right) :=
        fun scalar left right => combineFn_reals _ rfl scalar left right
      have hCoeffs : reals cf =
          resize (denoteDecode base Network.RowTy before).length (reals first.2.1) :=
        resizeAlongFn_eval (c := ObservationTy :: .list Network.RowTy :: c)
          (observation, rows, env) rfl before first.2.1
      have hTaken : reals sp.1 =
          (reals st.1.2.1).take (denoteDecode base Network.RowTy before).length :=
        takeEntryAlongFn_fst_eval _ rfl before st.1.2.1
      have hSlope : sp.2.val =
          entry (reals st.1.2.1) (denoteDecode base Network.RowTy before).length :=
        takeEntryAlongFn_snd_eval _ rfl before st.1.2.1
      have hRev := collapseFirstAt_eval
        (c := .arrow (.list Network.RowTy) (.arrow (.list (.real .all)) (.list (.real .all))) ::
          ObservationTy :: .list Network.RowTy :: c) rfl
        (sp.2, sp, cf, st.1, st, before, rest, first, comb, res, observation, rows, env)
        hCombine hCoeffs hTaken hSlope
      simp only [collapseStep, length_resize, denoteDecode_encode, List.map_cons]
      refine Prod.ext hRev (congrArg (· :: _) ?_)
      exact collapseUpdatedAt_eval (c := .list Network.RowTy :: c) _ _
        hCombine hCoeffs hSlope hRev rfl)
    (fun before => by
      simp only [NetworkLaw.toRow, denoteDecode_encode, List.map_nil, resizeAlongFn_eval])
    (denoteDecode base Network.RowTy rows) (denoteEncode base Network.RowTy [])).trans ?_
  simp only [denoteDecode_encode, List.length_nil, Nat.zero_add, observationRow]

theorem updateFn_eval (pure : Pure (updateFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (observation : ObservationTy.denote base) :
    ENNReal.finite ((updateFn (c := c)).eval base pure env rows observation).1 =
      rootFactor
        (frontRows (canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow))
          (observationRow (denoteDecode base Network.RowTy rows) observation.1))
        observation.2.val ∧
    (denoteDecode base Network.RowTy
          ((updateFn (c := c)).eval base pure env rows observation).2).map
        NetworkLaw.toRow =
      (frontRows (canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow))
          (observationRow (denoteDecode base Network.RowTy rows) observation.1)).tail.map
        (Row.instantiate observation.2.val) := by
  revert pure
  unfold updateFn
  intro pure
  simp only [phrase_eval, Var.get, Ty.share]
  have walked := collapsePairFn_eval (c := ObservationTy :: .list Network.RowTy :: c)
    (observation, rows, env) collapsePairFn_pure rows observation
  constructor
  · have hFst : NetworkLaw.toRow _ = marginalRow
        (canonFrom 0 ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow))
        (observationRow (denoteDecode base Network.RowTy rows) observation.1) :=
      (congrArg Prod.fst walked).trans (collapseStep_fst_eq_marginalRow observation.2.val _ _)
    rw [rootFactor_frontRows (canon_triangular _), ← hFst,
      RePPL.Distributions.Normal.Formula.GaussianCode.quotient_eval]
    rfl
  · refine (congrArg Prod.snd walked).trans ?_
    exact collapse_eq_frontRows observation.2.val _ (canon_triangular _)
      (observationRow (denoteDecode base Network.RowTy rows) observation.1)
      (by
        rw [length_canonFrom, List.length_map]
        simp only [observationRow, length_resize, Nat.le_refl])

end UpdateEval

/-! ### The update is Probability's -/

theorem toRow_positive (rows : List (Network.RowTy.denote base)) :
    ∀ row ∈ rows.map NetworkLaw.toRow, lt zero row.variance := fun row member => by
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp member
  exact source.2.2.property

/-- Any rows as a network: their canonical shape. Every variance is positive by
its type. -/
noncomputable def toNetwork (rows : List (Network.RowTy.denote base)) : Network where
  rows := canonFrom 0 (rows.map NetworkLaw.toRow)
  triangular := canon_triangular _
  positive := canonFrom_positive _ 0 (toRow_positive rows)

@[simp] theorem length_toNetwork (rows : List (Network.RowTy.denote base)) :
    (toNetwork rows).length = rows.length :=
  (length_canonFrom _ _).trans (List.length_map _)

/-- A row as an observation of the rows' network, its coefficients cut or
padded to one per node. -/
noncomputable def toObservation (rows : List (Network.RowTy.denote base))
    (row : Network.RowTy.denote base) : Observation (toNetwork rows) where
  intercept := row.1.val
  coefficients := resize rows.length (reals row.2.1)
  shaped := (length_resize _ _).trans (length_toNetwork rows).symm
  variance := row.2.2.val
  positive := row.2.2.property

section Agreement

variable {c : Ctx} (env : Env base c)

/-- `collapseFn` is Probability's update of the rows' network. -/
@[trust_claim] theorem collapseFn_update (pure : Pure (collapseFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (observation : ObservationTy.denote base) :
    (denoteDecode base Network.RowTy
          ((collapseFn (c := c)).eval base pure env rows observation)).map
        NetworkLaw.toRow =
      ((toNetwork (denoteDecode base Network.RowTy rows)).update
        (toObservation (denoteDecode base Network.RowTy rows) observation.1)
        observation.2.val).rows := by
  rw [collapseFn_eval, update_rows]
  rfl

/-- `evidenceFn` is Probability's evidence of the observation. -/
@[trust_claim] theorem evidenceFn_evidence (pure : Pure (evidenceFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (observation : ObservationTy.denote base) :
    ENNReal.finite (UnaryOp.eval base (.widen (e := .nonneg) rfl)
        ((evidenceFn (c := c)).eval base pure env rows observation)) =
      (toObservation (denoteDecode base Network.RowTy rows) observation.1).evidence
        observation.2.val := by
  rw [evidenceFn_eval, evidence_rows]
  rfl

/-- `updateFn`'s first component is Probability's evidence of the observation. -/
@[trust_claim] theorem updateFn_evidence (pure : Pure (updateFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (observation : ObservationTy.denote base) :
    ENNReal.finite ((updateFn (c := c)).eval base pure env rows observation).1 =
      (toObservation (denoteDecode base Network.RowTy rows) observation.1).evidence
        observation.2.val := by
  rw [(updateFn_eval env pure rows observation).1, evidence_rows]
  rfl

/-- `updateFn`'s second component is Probability's update of the rows' network. -/
@[trust_claim] theorem updateFn_update (pure : Pure (updateFn (c := c)))
    (rows : (Ty.list Network.RowTy).denote base) (observation : ObservationTy.denote base) :
    (denoteDecode base Network.RowTy
          ((updateFn (c := c)).eval base pure env rows observation).2).map
        NetworkLaw.toRow =
      ((toNetwork (denoteDecode base Network.RowTy rows)).update
        (toObservation (denoteDecode base Network.RowTy rows) observation.1)
        observation.2.val).rows := by
  rw [(updateFn_eval env pure rows observation).2, update_rows]
  rfl

end Agreement

/-! ### The law of rows in any shape -/

section Law

open Probability.Measure
open Probability.Analysis.Gaussian (appendLaw appendLaw_eq_bind)

/-- Against a list of `count` entries, coefficients cut or padded to `count`
read what the coefficients read. -/
theorem dot_resize {count : Nat} (coefficients : List Carrier) {values : List Carrier}
    (counted : values.length = count) :
    dot (resize count coefficients) values = dot coefficients values :=
  calc
    dot (coefficients.take count ++ List.replicate (count - coefficients.length) zero) values =
      dot (coefficients.take count ++ List.replicate (count - coefficients.length) zero)
        (values.take (coefficients.take count).length ++
          values.drop (coefficients.take count).length) := by rw [List.take_append_drop]
    _ = add (dot (coefficients.take count) (values.take (coefficients.take count).length))
        (dot (List.replicate (count - coefficients.length) zero)
          (values.drop (coefficients.take count).length)) :=
      dot_append_append (by rw [List.length_take, List.length_take]; omega)
    _ = dot (coefficients.take count) (values.take (coefficients.take count).length) := by
      rw [dot_replicate_zero]
      real_grind
    _ = dot ((coefficients.take count).take (coefficients.take count).length) values :=
      dot_take _ _ _
    _ = dot (coefficients.take count) values := by rw [List.take_of_length_le (Nat.le_refl _)]
    _ = dot coefficients (values.take count) := (dot_take _ _ _).symm
    _ = dot coefficients values := by rw [List.take_of_length_le (Nat.le_of_eq counted)]

/-- A network's next node reads only the network's own nodes, so its
coefficients cut or padded to one per node draw the same node. -/
theorem appendLaw_resize (front : Network) (intercept : Carrier) (coefficients : List Carrier)
    (variance : Carrier) :
    appendLaw front.law ⟨intercept, resize front.length coefficients, variance⟩ =
      appendLaw front.law ⟨intercept, coefficients, variance⟩ := by
  rw [appendLaw_eq_bind, appendLaw_eq_bind]
  apply Measure.bind_congr_ae
  apply Measure.AE.mono front.law_length_null
  intro values counted
  have counted : values.length = front.length := counted
  change Row.appendKernel _ values = Row.appendKernel _ values
  rw [Row.appendKernel_apply, Row.appendKernel_apply]
  have kernels : (⟨intercept, resize front.length coefficients, variance⟩ : Row).kernel values =
      (⟨intercept, coefficients, variance⟩ : Row).kernel values := by
    rw [Row.kernel_apply, Row.kernel_apply]
    change Analysis.Gaussian.law (add intercept (dot (resize front.length coefficients) values))
        variance = Analysis.Gaussian.law (add intercept (dot coefficients values)) variance
    rw [dot_resize _ counted]
  rw [kernels]

/-- Rows drawn after a network draw what their canonical shape draws. -/
theorem foldl_appendLaw_canonFrom :
    ∀ (more : List Row) (front : Network),
      (∀ row ∈ more, lt zero row.variance) →
        (canonFrom front.length more).foldl appendLaw front.law = more.foldl appendLaw front.law
  | [], _, _ => rfl
  | row :: more, front, positive => by
      have next := foldl_appendLaw_canonFrom more
        (front.append ⟨row.intercept, resize front.length row.coefficients, row.variance⟩
          (length_resize _ _) (positive row (List.mem_cons_self ..)))
        (fun other inside => positive other (List.mem_cons_of_mem _ inside))
      rw [Network.length_append, Network.law_append, appendLaw_resize] at next
      rw [canonFrom_cons, List.foldl_cons, List.foldl_cons, appendLaw_resize]
      exact next

/-- The network of no nodes. -/
noncomputable def emptyNetwork : Network where
  rows := []
  triangular := fun _ _ found => by simp at found
  positive := fun _ member => by simp at member

/-- Rows in any shape draw what their canonical shape draws. -/
theorem canon_law (rows : List Row) (positive : ∀ row ∈ rows, lt zero row.variance) :
    (canonFrom 0 rows).foldl appendLaw (Measure.dirac _ []) =
      rows.foldl appendLaw (Measure.dirac _ []) :=
  foldl_appendLaw_canonFrom rows emptyNetwork positive

/-- The draw over any rows has the law of the rows' network. -/
@[trust_claim] theorem toNetwork_law (rows : List (Network.RowTy.denote base)) :
    (toNetwork rows).law = (rows.map NetworkLaw.toRow).foldl appendLaw (Measure.dirac _ []) :=
  canon_law _ (toRow_positive rows)

/-- The draw over any rows is carried by lists of one entry per row. -/
@[trust_claim] theorem law_length_null (rows : List (Network.RowTy.denote base)) :
    ((rows.map NetworkLaw.toRow).foldl appendLaw (Measure.dirac _ []))
        (fun values => values.length ≠ rows.length) = ENNReal.zero := by
  have null := (toNetwork rows).law_length_null
  rw [length_toNetwork, toNetwork_law] at null
  exact null

end Law

end RePPL.Distributions.GaussianVector.Update
