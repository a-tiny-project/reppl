import RePPL.Distributions.GaussianVector.Moves
import Problib.Analysis.Gaussian.Network.Collapse
import Problib.Analysis.Gaussian.Network.Predict
import Problib.Analysis.Gaussian.Network.Block
import Problib.Real.Grind
import Trust.Claim

/-! # Updating a network by an observation, as Church code

A linear-Gaussian network is its rows, the list `List RowTy` that `networkDraw`
draws from. The functions here update those rows by one Gaussian observation
and read affine functions of the drawn list, each as a pure λCh function with
its `eval` equation at any rows:

- `canonFn` cuts or pads row `i`'s coefficients to `i` entries (`canonFrom`),
  which is the shape Problib's `Network` asks for. Rows already in that shape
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
- `zerosAlongFn`, `oneHotAlongFn`, `dropAlongFn` and `takeAlongFn` place a read
  at the position a list has reached, so `dot` against them reads one entry
  (`dot_oneHot`) or a block (`dot_block`) of the drawn list.

Every position is a walk along a runtime list, never a host number.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Functions
open Problib Problib.Real
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add mul sub div neg lt zero one)
open Problib.Analysis.Gaussian (Row Network Observation Triangular TriangularFrom entry dot
  reverseRows frontWord resize length_resize resize_of_length dot_nil_left dot_nil_right
  dot_append_append dot_replicate_zero)

/-! ### Lists -/

section Lists

variable {c : Ctx}

/-- `front ++ back`. -/
def appendFn {α : Ty} : Val c (.arrow (.list α) (.arrow (.list α) (.list α))) :=
  .lam (.lam
    -- context: back, front
    (.listFold (.lam (.lam (.listCons (.var (.tail .head)) (.var .head))))
      (.var .head) (.var (.tail .head))))

/-- `values.take budget.length`: one entry kept per entry of the budget. -/
def takeAlongFn {α β : Ty} : Val c (.arrow (.list β) (.arrow (.list α) (.list α))) :=
  .lam (.lam
    -- context: values, budget
    (.app (.listFold
      (.lam (.lam (.lam
        -- context: left, rest, value, values, budget
        (.valueSumCases (.listView (.var .head)) .listNil
          -- context: (spent, left'), left, rest, value, values, budget
          (.listCons (.var (.tail (.tail (.tail .head))))
            (.app (.var (.tail (.tail .head))) (.projectSecond (.var .head))))))))
      (.lam .listNil) (.var .head)) (.var (.tail .head))))

/-- `values.drop budget.length`: one entry dropped per entry of the budget. -/
def dropAlongFn {α β : Ty} : Val c (.arrow (.list β) (.arrow (.list α) (.list α))) :=
  .lam (.lam
    -- context: values, budget
    (.listFold (.lam (.lam (tailOf (.var .head)))) (.var .head) (.var (.tail .head))))

/-- One zero per entry of the budget. -/
def zerosAlongFn {β : Ty} : Val c (.arrow (.list β) (.list .real)) :=
  .lam (.listFold (.lam (.lam (.listCons (.real 0) (.var .head)))) .listNil (.var .head))

/-- The coefficients that read the entry at `budget.length`: one zero per entry
of the budget, then a one. -/
def oneHotAlongFn {β : Ty} : Val c (.arrow (.list β) (.list .real)) :=
  .lam (.app (.app snocFn (.app zerosAlongFn (.var .head))) (.real 1))

/-- `values` cut or padded with zeros to `budget.length` entries (Problib's
`resize`). The fold carries the unread values forward through a continuation. -/
def resizeAlongFn {β : Ty} : Val c (.arrow (.list β) (.arrow (.list .real) (.list .real))) :=
  .lam (.lam
    -- context: values, budget
    (.app (.listFold
      (.lam (.lam (.lam
        -- context: left, rest, spent, values, budget
        (.listCons (headOf (.var .head)) (.app (.var (.tail .head)) (tailOf (.var .head)))))))
      (.lam .listNil) (.var (.tail .head))) (.var .head)))

/-- `left + right` entrywise, the shorter list read as zeros past its end. -/
def addPaddedFn : Val c (.arrow (.list .real) (.arrow (.list .real) (.list .real))) :=
  .lam (.lam
    -- context: right, left
    (.app (.listFold
      (.lam (.lam (.lam
        -- context: unread, rest, value, right, left
        (.valueSumCases (.listView (.var .head))
          -- context: (), unread, rest, value, right, left
          (.listCons (.var (.tail (.tail (.tail .head))))
            (.app (.var (.tail (.tail .head))) .listNil))
          -- context: (other, more), unread, rest, value, right, left
          (.listCons (.realAdd (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var .head)))
            (.app (.var (.tail (.tail .head))) (.projectSecond (.var .head))))))))
      (.lam (.var .head)) (.var (.tail .head))) (.var .head)))

/-- Every entry times `scalar`. -/
def scaleFn : Val c (.arrow .real (.arrow (.list .real) (.list .real))) :=
  .lam (.lam
    -- context: values, scalar
    (.listFold
      (.lam (.lam
        -- context: rest, value, values, scalar
        (.listCons (.realMul (.var (.tail (.tail (.tail .head)))) (.var (.tail .head)))
          (.var .head))))
      .listNil (.var .head)))

/-- `frontWord values.length`: the positions `n - 1, …, 0`. -/
def frontWordFn {α : Ty} : Val c (.arrow (.list α) (.list .nat)) :=
  .lam (.projectSecond (.listFold
    (.lam (.lam
      -- context: state, value, values
      (.pair (next (.projectFirst (.var .head)))
        (.listCons (.projectFirst (.var .head)) (.projectSecond (.var .head))))))
    (.pair (.nat 0) .listNil) (.var .head)))

end Lists

/-- `left + right` entrywise, the shorter list read as zeros past its end. -/
noncomputable def addPadded : List Carrier → List Carrier → List Carrier
  | [], right => right
  | value :: left, [] => value :: addPadded left []
  | value :: left, other :: right => add value other :: addPadded left right

section ListEval

variable {c : Ctx} (env : Env base c)

theorem realLiteral_one : base.realLiteral 1 = one := Construction.Dedekind.ofRat_one

theorem appendFn_eval {α : Ty} (pure : Pure (appendFn (c := c) (α := α)))
    (front back : List (α.denote base)) :
    (appendFn (c := c) (α := α)).eval base pure env front back = front ++ back := by
  revert pure
  unfold appendFn
  intro pure
  simp only [Phrase.eval, Var.get]
  induction front with
  | nil => rfl
  | cons first front held => exact congrArg (List.cons first) held

theorem takeAlongFn_eval {α β : Ty} (pure : Pure (takeAlongFn (c := c) (α := α) (β := β)))
    (budget : List (β.denote base)) (values : List (α.denote base)) :
    (takeAlongFn (c := c) (α := α) (β := β)).eval base pure env budget values =
      values.take budget.length := by
  revert pure
  unfold takeAlongFn
  intro pure
  simp only [Phrase.eval, Var.get]
  induction values generalizing budget with
  | nil => cases budget <;> rfl
  | cons value values held =>
      cases budget with
      | nil => rfl
      | cons spent budget => exact congrArg (List.cons value) (held budget)

theorem dropAlongFn_eval {α β : Ty} (pure : Pure (dropAlongFn (c := c) (α := α) (β := β)))
    (budget : List (β.denote base)) (values : List (α.denote base)) :
    (dropAlongFn (c := c) (α := α) (β := β)).eval base pure env budget values =
      values.drop budget.length := by
  revert pure
  unfold dropAlongFn
  intro pure
  simp only [Phrase.eval, Var.get, tailOf_eval]
  exact foldr_tail values budget

theorem zerosAlongFn_eval {β : Ty} (pure : Pure (zerosAlongFn (c := c) (β := β)))
    (budget : List (β.denote base)) :
    (zerosAlongFn (c := c) (β := β)).eval base pure env budget =
      List.replicate budget.length zero := by
  revert pure
  unfold zerosAlongFn
  intro pure
  simp only [Phrase.eval, Var.get, realLiteral_zero]
  induction budget with
  | nil => rfl
  | cons spent budget held => exact congrArg (List.cons zero) held

theorem oneHotAlongFn_eval {β : Ty} (pure : Pure (oneHotAlongFn (c := c) (β := β)))
    (budget : List (β.denote base)) :
    (oneHotAlongFn (c := c) (β := β)).eval base pure env budget =
      List.replicate budget.length zero ++ [one] := by
  revert pure
  unfold oneHotAlongFn
  intro pure
  simp only [Phrase.eval, Var.get, snocFn_eval, zerosAlongFn_eval, realLiteral_one]

private theorem resizeWalk {β : Type} :
    ∀ (budget : List β) (values : List Carrier),
      budget.foldr (fun _ rest left => left.headD zero :: rest left.tail) (fun _ => []) values =
        resize budget.length values
  | [], values => by simp [resize]
  | _ :: budget, values => by
      refine (congrArg (List.cons (values.headD zero)) (resizeWalk budget values.tail)).trans ?_
      cases values with
      | nil => simp [resize, List.replicate_succ]
      | cons value values => simp [resize]

theorem resizeAlongFn_eval {β : Ty} (pure : Pure (resizeAlongFn (c := c) (β := β)))
    (budget : List (β.denote base)) (values : List Carrier) :
    (resizeAlongFn (c := c) (β := β)).eval base pure env budget values =
      resize budget.length values := by
  revert pure
  unfold resizeAlongFn
  intro pure
  simp only [Phrase.eval, Var.get, headOf_eval, tailOf_eval]
  exact resizeWalk budget values

theorem addPaddedFn_eval (pure : Pure (addPaddedFn (c := c))) (left right : List Carrier) :
    (addPaddedFn (c := c)).eval base pure env left right = addPadded left right := by
  revert pure
  unfold addPaddedFn
  intro pure
  simp only [Phrase.eval, Var.get]
  induction left generalizing right with
  | nil => rfl
  | cons value left held =>
      cases right with
      | nil => exact congrArg (List.cons value) (held [])
      | cons other right => exact congrArg (List.cons (add value other)) (held right)

theorem scaleFn_eval (pure : Pure (scaleFn (c := c))) (scalar : Carrier) (values : List Carrier) :
    (scaleFn (c := c)).eval base pure env scalar values = values.map (mul scalar) := by
  revert pure
  unfold scaleFn
  intro pure
  simp only [Phrase.eval, Var.get]
  induction values with
  | nil => rfl
  | cons value values held => exact congrArg (List.cons (mul scalar value)) held

private theorem foldr_frontWord {β : Type} :
    ∀ values : List β,
      values.foldr (fun _ state => (Nat.succ state.1, state.1 :: state.2)) (0, []) =
        (values.length, frontWord values.length)
  | [] => rfl
  | _ :: values => by
      rw [List.foldr_cons, foldr_frontWord values]
      rfl

theorem frontWordFn_eval {α : Ty} (pure : Pure (frontWordFn (c := c) (α := α)))
    (values : List (α.denote base)) :
    (frontWordFn (c := c) (α := α)).eval base pure env values = frontWord values.length := by
  revert pure
  unfold frontWordFn
  intro pure
  simp only [Phrase.eval, Var.get]
  exact congrArg Prod.snd (foldr_frontWord values)

end ListEval

/-! ### Reading through padded coefficients -/

section Reads

/-- The sum of two coefficient lists reads the sum of their reads, at any
list: an entry past a list's end is a zero coefficient. -/
@[trust_claim] theorem dot_addPadded :
    ∀ left right values : List Carrier,
      dot (addPadded left right) values = add (dot left values) (dot right values)
  | [], right, values => by
      change dot right values = add (dot [] values) (dot right values)
      rw [dot_nil_left]
      real_grind
  | value :: left, [], [] => by
      change zero = add zero zero
      real_grind
  | value :: left, [], point :: values => by
      change add (mul value point) (dot (addPadded left []) values) =
        add (add (mul value point) (dot left values)) zero
      rw [dot_addPadded left [] values, dot_nil_left]
      real_grind
  | value :: left, other :: right, [] => by
      change zero = add zero zero
      real_grind
  | value :: left, other :: right, point :: values => by
      change add (mul (add value other) point) (dot (addPadded left right) values) =
        add (add (mul value point) (dot left values)) (add (mul other point) (dot right values))
      rw [dot_addPadded left right values]
      real_grind

/-- Scaled coefficients read the scaled read. -/
theorem dot_scale (scalar : Carrier) :
    ∀ coefficients values : List Carrier,
      dot (coefficients.map (mul scalar)) values = mul scalar (dot coefficients values)
  | [], values => by
      change dot [] values = mul scalar (dot [] values)
      rw [dot_nil_left]
      real_grind
  | coefficient :: coefficients, [] => by
      change zero = mul scalar zero
      real_grind
  | coefficient :: coefficients, value :: values => by
      change add (mul (mul scalar coefficient) value) (dot (coefficients.map (mul scalar)) values) =
        mul scalar (add (mul coefficient value) (dot coefficients values))
      rw [dot_scale scalar coefficients values]
      real_grind

/-- Coefficients behind `count` zeros read the list past its first `count`
entries. -/
theorem dot_zeros_append (coefficients : List Carrier) :
    ∀ (count : Nat) (values : List Carrier),
      dot (List.replicate count zero ++ coefficients) values = dot coefficients (values.drop count)
  | 0, _ => rfl
  | count + 1, [] => by
      rw [List.drop_nil, dot_nil_right, dot_nil_right]
  | count + 1, value :: values => by
      change add (mul zero value) (dot (List.replicate count zero ++ coefficients) values) =
        dot coefficients (values.drop count)
      rw [dot_zeros_append coefficients count values]
      real_grind

/-- The one-hot coefficients at `count` read the entry at `count`, zero past
the list's end. -/
@[trust_claim] theorem dot_oneHot (count : Nat) (values : List Carrier) :
    dot (List.replicate count zero ++ [one]) values = entry values count := by
  rw [dot_zeros_append, entry_eq_headD]
  cases values.drop count with
  | nil => rfl
  | cons value rest =>
      change add (mul one value) (dot [] rest) = value
      rw [dot_nil_left]
      real_grind

/-- Cutting the values is cutting the coefficients. -/
theorem dot_take :
    ∀ (count : Nat) (coefficients values : List Carrier),
      dot coefficients (values.take count) = dot (coefficients.take count) values
  | 0, coefficients, values => by
      rw [List.take_zero, List.take_zero, dot_nil_right, dot_nil_left]
  | count + 1, [], values => by
      rw [List.take_nil, dot_nil_left, dot_nil_left]
  | count + 1, coefficient :: coefficients, [] => by
      rw [List.take_nil, dot_nil_right, dot_nil_right]
  | count + 1, coefficient :: coefficients, value :: values =>
      congrArg (add (mul coefficient value)) (dot_take count coefficients values)

/-- Coefficients against the block of `size` entries after the first `start`
are the cut coefficients, behind `start` zeros, against the whole list. -/
@[trust_claim] theorem dot_block (start size : Nat) (coefficients values : List Carrier) :
    dot coefficients ((values.drop start).take size) =
      dot (List.replicate start zero ++ coefficients.take size) values := by
  rw [dot_zeros_append, dot_take]

end Reads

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
  | first :: rows, start => fun index row found => by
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
    ∀ (rows : List Row) (start : Nat), (∀ row ∈ rows, lt zero row.variance) →
      ∀ row ∈ canonFrom start rows, lt zero row.variance
  | [], _, _ => fun row member => by simp [canonFrom] at member
  | first :: rows, start, positive => fun row member => by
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
def canonFn : Val c (.arrow (.list RowTy) (.list RowTy)) :=
  .lam (.app (.listFold
    (.lam (.lam (.lam
      -- context: before, rest, row, rows
      (.listCons
        (.pair (.projectFirst (.var (.tail (.tail .head))))
          (.pair
            (.app (.app resizeAlongFn (.var .head))
              (.projectFirst (.projectSecond (.var (.tail (.tail .head))))))
            (.projectSecond (.projectSecond (.var (.tail (.tail .head)))))))
        (.app (.var (.tail .head)) (.listCons (.var (.tail (.tail .head))) (.var .head)))))))
    (.lam .listNil) (.var .head)) .listNil)

/-- `rows ++ [row]`. -/
def snocRowFn : Val c (.arrow (.list RowTy) (.arrow RowTy (.list RowTy))) :=
  .lam (.lam (.listFold (.lam (.lam (.listCons (.var (.tail .head)) (.var .head))))
    (.listCons (.var .head) .listNil) (.var (.tail .head))))

private theorem canonWalk :
    ∀ (rows before : List (RowTy.denote base)),
      (rows.foldr (fun row rest before =>
          (row.1, resize before.length row.2.1, row.2.2) :: rest (row :: before))
        (fun _ => []) before).map toRow = canonFrom before.length (rows.map toRow)
  | [], _ => rfl
  | row :: rows, before =>
      congrArg (List.cons (toRow (row.1, resize before.length row.2.1, row.2.2)))
        (canonWalk rows (row :: before))

@[trust_claim] theorem canonFn_eval (pure : Pure (canonFn (c := c))) (env : Env base c)
    (rows : List (RowTy.denote base)) :
    ((canonFn (c := c)).eval base pure env rows).map toRow = canonFrom 0 (rows.map toRow) := by
  revert pure
  unfold canonFn
  intro pure
  simp only [Phrase.eval, Var.get, resizeAlongFn_eval]
  exact canonWalk rows []

theorem snocRowFn_eval (pure : Pure (snocRowFn (c := c))) (env : Env base c)
    (rows : List (RowTy.denote base)) (row : RowTy.denote base) :
    (snocRowFn (c := c)).eval base pure env rows row = rows ++ [row] := by
  revert pure
  unfold snocRowFn
  intro pure
  simp only [Phrase.eval, Var.get]
  induction rows with
  | nil => rfl
  | cons first rows held => exact congrArg (List.cons first) held

end Canon

/-! ### The update on Problib rows -/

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
  rw [reverseAlong_rows]
  rfl

/-- Problib's update on rows: the front rows without their first, fixed at the
observed value. -/
theorem update_rows (network : Network) (observation : Observation network) (observed : Carrier) :
    (network.update observation observed).rows =
      (frontRows network.rows observation.row).tail.map (Row.instantiate observed) := by
  rw [← front_rows]
  rfl

/-- Problib's evidence on rows: the front rows' first density. -/
theorem evidence_rows {network : Network} (observation : Observation network) (observed : Carrier) :
    observation.evidence observed = rootFactor (frontRows network.rows observation.row) observed := by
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

/-- An observation: its row over the nodes, and the value seen. -/
abbrev ObservationTy : Ty := .product RowTy .real

section Update

variable {c : Ctx}

/-- Reverse the rows along a word of adjacent positions, left to right. -/
def reverseAlongFn : Val c (.arrow (.list .nat) (.arrow (.list RowTy) (.list RowTy))) :=
  .lam (.lam
    -- context: rows, word
    (.app (.listFold (.lam (.lam (.lam
        -- context: current, rest, place, rows, word
        (.app (.var (.tail .head))
          (.app (.app reverseAtFn (.var (.tail (.tail .head)))) (.var .head))))))
      (.lam (.var .head)) (.var (.tail .head))) (.var .head)))

/-- Fix the first node at `root` and drop it (Problib's `instantiateFirst`). -/
def instantiateFn : Val c (.arrow .real (.arrow (.list RowTy) (.list RowTy))) :=
  .lam (.lam
    -- context: rows, root
    (.listFold (.lam (.lam
        -- context: rest, row, rows, root
        (.listCons
          (.pair
            (.realAdd (.projectFirst (.var (.tail .head)))
              (.realMul (headOf (.projectFirst (.projectSecond (.var (.tail .head)))))
                (.var (.tail (.tail (.tail .head))))))
            (.pair (tailOf (.projectFirst (.projectSecond (.var (.tail .head)))))
              (.projectSecond (.projectSecond (.var (.tail .head))))))
          (.var .head))))
      .listNil (tailOf (.var .head))))

/-- The first row's Gaussian density at a point, one at no rows. The first row
of a network has no coefficients, so its mean is its intercept. -/
def rootDensityFn : Val c (.arrow .real (.arrow (.list RowTy) .positive)) :=
  .lam (.lam
    -- context: rows, point
    (.valueSumCases (.listView (.var .head)) positiveOne
      -- context: (row, more), rows, point
      (.app (.app (.app (.lam (.lam (.lam RePPL.Ag.Continuous.GaussianCode.quotient)))
        (.var (.tail (.tail .head))))
        (.projectFirst (.projectFirst (.var .head))))
        (.projectSecond (.projectSecond (.projectFirst (.var .head)))))))

/-- The canonical rows with an observation's row appended and moved in front.
The row's coefficients are cut or padded to one per node. -/
def frontRowsFn : Val c (.arrow (.list RowTy) (.arrow RowTy (.list RowTy))) :=
  .lam (.lam
    -- context: row, rows
    (.app (.app reverseAlongFn (.app frontWordFn (.var (.tail .head))))
      (.app (.app snocRowFn (.app canonFn (.var (.tail .head))))
        (.pair (.projectFirst (.var .head))
          (.pair
            (.app (.app resizeAlongFn (.var (.tail .head)))
              (.projectFirst (.projectSecond (.var .head))))
            (.projectSecond (.projectSecond (.var .head))))))))

/-- The rows after an observation is seen (Problib's `Network.update`). -/
def collapseFn : Val c (.arrow (.list RowTy) (.arrow ObservationTy (.list RowTy))) :=
  .lam (.lam
    -- context: observation, rows
    (.app (.app instantiateFn (.projectSecond (.var .head)))
      (.app (.app frontRowsFn (.var (.tail .head))) (.projectFirst (.var .head)))))

/-- An observation's evidence at the value seen (Problib's
`Observation.evidence`). -/
def evidenceFn : Val c (.arrow (.list RowTy) (.arrow ObservationTy .positive)) :=
  .lam (.lam
    -- context: observation, rows
    (.app (.app rootDensityFn (.projectSecond (.var .head)))
      (.app (.app frontRowsFn (.var (.tail .head))) (.projectFirst (.var .head)))))

end Update

/-- An observation's row over `rows`, its coefficients cut or padded to one per
node. -/
noncomputable def observationRow (rows : List (RowTy.denote base)) (row : RowTy.denote base) :
    Row :=
  ⟨row.1, resize rows.length row.2.1, row.2.2.val⟩

section UpdateEval

variable {c : Ctx} (env : Env base c)

private theorem foldr_reverse_along
    (step : Nat → (List (RowTy.denote base) → List (RowTy.denote base)) →
      List (RowTy.denote base) → List (RowTy.denote base))
    (reversed : ∀ place rest current, (step place rest current).map toRow =
      reverseRows place (current.map toRow)) :
    ∀ (word : List Nat) (current : List (RowTy.denote base)),
      (word.foldr (fun place rest current => rest (step place rest current)) (fun current => current)
          current).map toRow =
        word.foldl (fun current place => reverseRows place current) (current.map toRow)
  | [], _ => rfl
  | place :: word, current => by
      rw [List.foldr_cons, List.foldl_cons, ← reversed place _ current]
      exact foldr_reverse_along step reversed word _

theorem reverseAlongFn_eval (pure : Pure (reverseAlongFn (c := c))) (word : List Nat)
    (rows : List (RowTy.denote base)) :
    ((reverseAlongFn (c := c)).eval base pure env word rows).map toRow =
      word.foldl (fun current place => reverseRows place current) (rows.map toRow) := by
  revert pure
  unfold reverseAlongFn
  intro pure
  simp only [Phrase.eval, Var.get]
  exact foldr_reverse_along _ (fun place rest current => reverseAtFn_eval _ _ place current) word rows

theorem instantiateFn_eval (pure : Pure (instantiateFn (c := c))) (root : Carrier)
    (rows : List (RowTy.denote base)) :
    ((instantiateFn (c := c)).eval base pure env root rows).map toRow =
      (rows.map toRow).tail.map (Row.instantiate root) := by
  revert pure
  unfold instantiateFn
  intro pure
  simp only [Phrase.eval, Var.get, headOf_eval, tailOf_eval]
  rw [← List.map_tail]
  generalize rows.tail = rest
  induction rest with
  | nil => rfl
  | cons row rest held =>
      rw [List.foldr_cons, List.map_cons, held, List.map_cons, List.map_cons]
      congr 1
      unfold Row.instantiate toRow
      rw [entry_eq_headD, List.drop_zero]
      rfl

private theorem one_read (pure : Pure (positiveOne (c := c))) :
    ENNReal.finite (base.positiveToNNReal ((positiveOne (c := c)).eval base pure env)) =
      ENNReal.one := by
  unfold positiveOne
  simp only [Phrase.eval]
  refine congrArg ENNReal.finite (Subtype.ext ?_)
  exact Problib.Real.Construction.Dedekind.ofRat_one

theorem rootDensityFn_eval (pure : Pure (rootDensityFn (c := c))) (point : Carrier)
    (rows : List (RowTy.denote base)) :
    ENNReal.finite (base.positiveToNNReal ((rootDensityFn (c := c)).eval base pure env point rows)) =
      rootFactor (rows.map toRow) point := by
  revert pure
  unfold rootDensityFn
  intro pure
  simp only [Phrase.eval, Var.get]
  cases rows with
  | nil => exact one_read _ rfl
  | cons row more =>
      simp only [List.map_cons, rootFactor]
      rw [RePPL.Ag.Continuous.GaussianCode.quotient_eval]
      rfl

theorem frontRowsFn_eval (pure : Pure (frontRowsFn (c := c))) (rows : List (RowTy.denote base))
    (row : RowTy.denote base) :
    ((frontRowsFn (c := c)).eval base pure env rows row).map toRow =
      frontRows (canonFrom 0 (rows.map toRow)) (observationRow rows row) := by
  revert pure
  unfold frontRowsFn
  intro pure
  simp only [Phrase.eval, Var.get, frontWordFn_eval, snocRowFn_eval, resizeAlongFn_eval]
  rw [reverseAlongFn_eval, List.map_append, canonFn_eval]
  unfold frontRows
  rw [length_canonFrom, List.length_map]
  rfl

/-- At any rows, `collapseFn` is the front rows without their first, fixed at
the value seen. -/
theorem collapseFn_eval (pure : Pure (collapseFn (c := c))) (rows : List (RowTy.denote base))
    (observation : ObservationTy.denote base) :
    ((collapseFn (c := c)).eval base pure env rows observation).map toRow =
      (frontRows (canonFrom 0 (rows.map toRow)) (observationRow rows observation.1)).tail.map
        (Row.instantiate observation.2) := by
  revert pure
  unfold collapseFn
  intro pure
  simp only [Phrase.eval, Var.get]
  rw [instantiateFn_eval, frontRowsFn_eval]

/-- At any rows, `evidenceFn` is the front rows' first density at the value
seen. -/
theorem evidenceFn_eval (pure : Pure (evidenceFn (c := c))) (rows : List (RowTy.denote base))
    (observation : ObservationTy.denote base) :
    ENNReal.finite (base.positiveToNNReal
        ((evidenceFn (c := c)).eval base pure env rows observation)) =
      rootFactor (frontRows (canonFrom 0 (rows.map toRow)) (observationRow rows observation.1))
        observation.2 := by
  revert pure
  unfold evidenceFn
  intro pure
  simp only [Phrase.eval, Var.get]
  rw [rootDensityFn_eval, frontRowsFn_eval]

end UpdateEval

/-! ### The update is Problib's -/

theorem toRow_positive (rows : List (RowTy.denote base)) :
    ∀ row ∈ rows.map toRow, lt zero row.variance := fun row member => by
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp member
  exact source.2.2.property

/-- Any rows as a network: their canonical shape. Every variance is positive by
its type. -/
noncomputable def toNetwork (rows : List (RowTy.denote base)) : Network where
  rows := canonFrom 0 (rows.map toRow)
  triangular := canon_triangular _
  positive := canonFrom_positive _ 0 (toRow_positive rows)

@[simp] theorem length_toNetwork (rows : List (RowTy.denote base)) :
    (toNetwork rows).length = rows.length :=
  (length_canonFrom _ _).trans (List.length_map _)

/-- A row as an observation of the rows' network, its coefficients cut or
padded to one per node. -/
noncomputable def toObservation (rows : List (RowTy.denote base)) (row : RowTy.denote base) :
    Observation (toNetwork rows) where
  intercept := row.1
  coefficients := resize rows.length row.2.1
  shaped := (length_resize _ _).trans (length_toNetwork rows).symm
  variance := row.2.2.val
  positive := row.2.2.property

section Agreement

variable {c : Ctx} (env : Env base c)

/-- `collapseFn` is Problib's update of the rows' network. -/
@[trust_claim] theorem collapseFn_update (pure : Pure (collapseFn (c := c))) (rows : List (RowTy.denote base))
    (observation : ObservationTy.denote base) :
    ((collapseFn (c := c)).eval base pure env rows observation).map toRow =
      ((toNetwork rows).update (toObservation rows observation.1) observation.2).rows := by
  rw [collapseFn_eval, update_rows]
  rfl

/-- `evidenceFn` is Problib's evidence of the observation. -/
@[trust_claim] theorem evidenceFn_evidence (pure : Pure (evidenceFn (c := c))) (rows : List (RowTy.denote base))
    (observation : ObservationTy.denote base) :
    ENNReal.finite (base.positiveToNNReal
        ((evidenceFn (c := c)).eval base pure env rows observation)) =
      (toObservation rows observation.1).evidence observation.2 := by
  rw [evidenceFn_eval, evidence_rows]
  rfl

end Agreement

/-! ### The law of rows in any shape -/

section Law

open Problib.Measure
open Problib.Analysis.Gaussian (appendLaw appendLaw_eq_bind)

/-- Against a list of `count` entries, coefficients cut or padded to `count`
read what the coefficients read. -/
theorem dot_resize {count : Nat} (coefficients : List Carrier) {values : List Carrier}
    (counted : values.length = count) :
    dot (resize count coefficients) values = dot coefficients values :=
  calc dot (coefficients.take count ++ List.replicate (count - coefficients.length) zero) values
      = dot (coefficients.take count ++ List.replicate (count - coefficients.length) zero)
          (values.take (coefficients.take count).length ++
            values.drop (coefficients.take count).length) := by
        rw [List.take_append_drop]
    _ = add (dot (coefficients.take count) (values.take (coefficients.take count).length))
          (dot (List.replicate (count - coefficients.length) zero)
            (values.drop (coefficients.take count).length)) :=
        dot_append_append (by rw [List.length_take, List.length_take]; omega)
    _ = dot (coefficients.take count) (values.take (coefficients.take count).length) := by
        rw [dot_replicate_zero]
        real_grind
    _ = dot ((coefficients.take count).take (coefficients.take count).length) values :=
        dot_take _ _ _
    _ = dot (coefficients.take count) values := by
        rw [List.take_of_length_le (Nat.le_refl _)]
    _ = dot coefficients (values.take count) := (dot_take _ _ _).symm
    _ = dot coefficients values := by
        rw [List.take_of_length_le (Nat.le_of_eq counted)]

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
    ∀ (more : List Row) (front : Network), (∀ row ∈ more, lt zero row.variance) →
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
@[trust_claim] theorem toNetwork_law (rows : List (RowTy.denote base)) :
    (toNetwork rows).law = (rows.map toRow).foldl appendLaw (Measure.dirac _ []) :=
  canon_law _ (toRow_positive rows)

/-- The draw over any rows is carried by lists of one entry per row. -/
@[trust_claim] theorem law_length_null (rows : List (RowTy.denote base)) :
    ((rows.map toRow).foldl appendLaw (Measure.dirac _ []))
      (fun values => values.length ≠ rows.length) = ENNReal.zero := by
  have null := (toNetwork rows).law_length_null
  rw [length_toNetwork, toNetwork_law] at null
  exact null

end Law

end RePPL.Distributions.GaussianVector
